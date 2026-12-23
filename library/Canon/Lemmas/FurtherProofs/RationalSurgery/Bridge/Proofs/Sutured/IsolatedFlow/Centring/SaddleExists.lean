/-
A flow along a sheet of positive genus has a saddle.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Reciprocity
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Surface
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.CircleSwap
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.PairedCurves.Proofs.DualLoops

/-!
# A saddle on a sheet of positive genus

Without saddles every point of the open sheet of a flow along it leaves through the rim, so a map
to the circle that is one off a compact part of the open sheet has degree zero along every loop in
it.  A sheet of positive genus with one boundary circle has paired loops with maps of non-zero
degrees, so a flow along it has a saddle.

## Main results

* `Canon.Sutured.SheetFlow.size_pos_of_genus_pos`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured.SheetFlow

open _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {P : Piece N} {s : N → ℝ} {φ : N → ℂ}

/-- **A flow along a sheet of positive genus with one boundary circle has a saddle.** -/
theorem size_pos_of_genus_pos [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)]
    [IsManifold (𝓡∂ 2) ∞ (P.sheet φ)] (G : SheetFlow o P.height s φ) (hφ : P.IsSheet φ)
    (hsurf : P.IsSheetSurface φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (o₂ : Manifold.Orientation (𝓡∂ 2) (P.sheet φ)) {g : ℕ}
    (hg : _root_.Surface.IsOfType (P.sheet φ) g 1 0) (hpos : 0 < g) : 0 < G.size := by
  classical
  by_contra hsize
  have : IsEmpty (Fin G.size) := ⟨fun k => hsize k.pos⟩
  -- the sheet in a closed Riemann surface
  obtain ⟨j, hj, hje, hjd, hrange, hbd⟩ := Surface.exists_embedding_standardCut o₂ hg
  obtain ⟨c, hc, hoff⟩ := Surface.exists_pairedLoops o₂ hg
  obtain ⟨S, _, _, _, _, _, _, _, -, Φ, -⟩ := FloerAnalysis.Diag.exists_generic_complexStructure
    (_root_.Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (_root_.Surface.standard g)))
    (_root_.Surface.standardOrientation g) Set.finite_empty
  let f : P.sheet φ → S := Φ.symm ∘ j
  have hfd : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f x) := fun x => by
    rw [mfderiv_comp x (Φ.symm.mdifferentiable (by simp) _) (hj.mdifferentiable (by simp) x)]
    exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (j x)).injective.comp (hjd x).1
  have hfe : IsEmbedding f := Φ.symm.toHomeomorph.isEmbedding.comp hje
  -- the open sheet in it
  set O : Set N := {x | 0 < P.height x ∧ φ x = 1}
  obtain ⟨p₀⟩ : Nonempty (P.sheet φ) := hg.connectedSpace.toNonempty
  let e : N → S := fun x => if hx : x ∈ P.sheet φ then f ⟨x, hx⟩ else f p₀
  have hef : ∀ x : P.sheet φ, e x = f x := fun x => dif_pos x.2
  have hOsheet : O ⊆ P.sheet φ := fun x hx => ⟨hx.1.le, hx.2⟩
  have himage : e '' O =
      Φ ⁻¹' {q | (q : EuclideanSpace ℝ (Fin 3)) 0 < _root_.Surface.StandardCut.level g} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxj : j ⟨x, hOsheet hx⟩ ∈ range j := mem_range_self _
      rw [hrange] at hxj
      rw [hef ⟨x, hOsheet hx⟩]
      show (Φ (f ⟨x, hOsheet hx⟩) : EuclideanSpace ℝ (Fin 3)) 0 < _
      refine lt_of_le_of_ne ?_ fun h => hx.1.ne' ?_
      · simpa [f] using hxj
      · have hm : j ⟨x, hOsheet hx⟩ ∈ j '' (𝓡∂ 2).boundary (P.sheet φ) := by
          rw [hbd]
          simpa [f] using h
        exact (hsurf.mem_boundary _).1 (hje.injective.mem_set_image.1 hm)
    · intro (hy : (Φ y : EuclideanSpace ℝ (Fin 3)) 0 < _root_.Surface.StandardCut.level g)
      obtain ⟨x, hx⟩ : Φ y ∈ range j := by
        rw [hrange]
        exact le_of_lt hy
      refine ⟨x, ⟨lt_of_le_of_ne x.2.1 fun h => hy.ne ?_, x.2.2⟩,
        (hef x).trans (by simp [f, hx])⟩
      have hm : Φ y ∈ j '' (𝓡∂ 2).boundary (P.sheet φ) :=
        hx ▸ mem_image_of_mem j ((hsurf.mem_boundary x).2 h.symm)
      rwa [hbd] at hm
  have hopen : IsOpen (e '' O) := by
    rw [himage]
    exact (isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
      continuous_const).preimage Φ.continuous
  have he : IsOpenEmbedding fun x : O => e x := by
    refine ⟨?_, by simpa [range_comp, image_eq_range] using hopen⟩
    have : (fun x : O => e x) = f ∘ Set.inclusion hOsheet := funext fun x => hef ⟨x, hOsheet x.2⟩
    rw [this]
    exact hfe.comp (IsEmbedding.inclusion hOsheet)
  -- loops of the open sheet and maps with non-zero degrees
  have hin : ∀ i z, 0 < P.height (c i z) := fun i z =>
    lt_of_le_of_ne (c i z).2.1 fun h => hoff i z ((hsurf.mem_boundary _).2 h.symm)
  let c' : Fin g ⊕ Fin g → C(Circle, S) := fun i =>
    ⟨fun z => f (c i z), hfe.continuous.comp (c i).continuous⟩
  have hc' : _root_.Surface.IsPairedCurves 𝓘(ℝ, ℂ) c' :=
    hc.mapOn (U := univ) (fun _ _ => mem_univ _) (fun x _ => (Φ.symm.contMDiff.comp hj) x)
      hfe.injective.injOn (fun x _ => hfd x) fun _ _ => rfl
  have hcU : ∀ i, range (c' i) ⊆ e '' O := by
    rintro i _ ⟨z, rfl⟩
    exact ⟨c i z, ⟨hin i z, (c i z).2.2⟩, hef _⟩
  obtain ⟨p, W, hp, hW, -, hdet, -⟩ :=
    FloerAnalysis.GenusDetection.exists_transverse_dualLoops hc' hopen hcU
      (b := fun k : Fin 0 => k.elim0) fun k => k.elim0
  -- without saddles the degrees are zero
  refine hdet ?_
  have : Nonempty (Fin g ⊕ Fin g) := ⟨.inl ⟨0, hpos⟩⟩
  convert Matrix.det_zero (n := Fin g ⊕ Fin g) (R := ℤ)
  ext i k
  obtain ⟨C', hC', hC'U, hW1⟩ := hW i
  rw [Matrix.of_apply, Matrix.zero_apply]
  refine (G.degree_comp_eq_neg_sum hφ hs he (α := isEmptyElim) isEmptyElim (w := isEmptyElim)
    (ν := isEmptyElim) isEmptyElim isEmptyElim isEmptyElim
    ((he.isInducing.isCompact_preimage' hC' fun y hy => ?_).image continuous_subtype_val)
    (by rintro _ ⟨x, -, rfl⟩; exact x.2) (fun y hy => hW1 y fun hyC => ?_) (p k) (hp k)).trans
    (by simp)
  · obtain ⟨x, hx, hxy⟩ := hC'U hy
    exact ⟨⟨x, hx⟩, hxy⟩
  · obtain ⟨x, hx, hxy⟩ := hC'U hyC
    exact hy ⟨x, ⟨⟨x, hx⟩, show e x ∈ C' from hxy.symm ▸ hyC, rfl⟩, hxy⟩

end FurtherProofs.RationalSurgery.Canon.Sutured.SheetFlow

end
