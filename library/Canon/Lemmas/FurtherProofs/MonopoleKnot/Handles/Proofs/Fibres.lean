/-
Surfaces in a closure of a knot with handles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.HandledTorusCut
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.ConnectedFibre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Collapse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Visible.Proofs.CrossedSurfaces

/-!
# Surfaces in a closure with handles

A set in the closure of a knot that lies over a curve of slope one in the torus part is pulled back
to the closure with handles.  It stays connected, and a surface gets all the handles.

## Main results

* `MonopoleKnot.IsCollapse.isPreconnected_preimage`
* `MonopoleKnot.IsCollapse.genus_preimage`
-/

noncomputable section

open Set Function Topology Filter
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis.KnotClosure
open Manifold (FlatTorus)
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

attribute [local instance] finrank_real_complex_fact'

variable {φ : SphereThree → ℂ} {L : _root_.Knot.Link (𝓡 3) SphereThree 1}
  {T : _root_.Knot.Tube L} {S W Z : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] {n : ℕ}
  {N : Set (Circle × Circle)} {J : Circle × Circle → S} {Q : S × Circle → W} {Ψ : Closed T ⊕ W ≃ Z}
  {x : S → Circle} {C : Z → Closed T} {A : Z → ℂ} {oY : Manifold.Orientation (𝓡 3) (Closed T)}
  {oW : Manifold.Orientation (𝓡 3) W} {oZ : Manifold.Orientation (𝓡 3) Z}
  {v₁ v₂ : FlatTorus 2 × ℝ → Z}

private theorem add_nonneg_torusBand (p : FlatTorus 2 × ℝ) :
    0 ≤ ((torusBand 0 (1 / 4) p).1.2 : ℂ).re + ((torusBand 0 (1 / 4) p).1.2 : ℂ).im := by
  have h2 := lt_re_torusBand p
  have h3 := Circle.normSq_coe (torusBand 0 (1 / 4) p).1.2
  rw [Complex.normSq_apply] at h3
  nlinarith

/-- A connected set that meets the torus part over a curve of slope one stays so when the handles
are put in. -/
theorem IsCollapse.isPreconnected_preimage (c : IsCollapse T φ N J Q Ψ x C A)
    (hJ : IsHandledTorus n N J) (hQ : Bijective Q) (hQ' : Continuous Q)
    (X : IsCrossGluing oY oW oZ (middleCollar T) (handleCollar J Q) v₁ v₂ Ψ) {B : Set (Closed T)}
    {ζ : Circle} (hB : IsPreconnected B) (hζ : ∀ q : piece, (torusCoord 1 q.1 : ℂ).re ≤ 0 →
      ((gluing T).inr q ∈ B ↔ torusCoord 0 q.1 * torusCoord 2 q.1 = ζ)) :
    IsPreconnected (C ⁻¹' B) := by
  have hr (y b) : C (Ψ (.inr (Q (y, b)))) ∈ B ↔ x y * b = ζ := by
    obtain ⟨q, h1, h2, h3, h4⟩ := c.apply_inr y b
    rw [h1, hζ q h3, h2, h4]
  have h1 := X.isReglued.isPreconnected_fibre thickness_pos (A := B)
    (B := {p | C (Ψ (.inr p)) ∈ B}) (C := {p | FlatTorus.piCircle p 0 * FlatTorus.piCircle p 1 = ζ})
    (fun p t ht => ?_) (fun p t ht => ?_) hB ⟨FlatTorus.piCircle.symm ![ζ, 1], ?_⟩ ?_
  · convert h1 using 1
    ext z
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z
    · simp [(c.apply_inl y).1]
    · simp
  · have h2 : |Real.arctan t| ≤ 2 * Real.pi / 5 := by
      rw [← arctan_thickness, abs_le, ← Real.arctan_neg]
      exact ⟨Real.arctan_strictMono.monotone ht.1, Real.arctan_strictMono.monotone ht.2⟩
    refine (hζ _ ?_).trans (iff_of_eq ?_)
    · rw [torusCoord_one, re_torusBand, neg_nonpos]
      exact Real.cos_nonneg_of_mem_Icc (abs_le.1 (by rw [abs_mul, abs_of_pos] <;> linarith))
    · rw [torusCoord_zero, torusCoord_two]
      rfl
  · refine (hr _ _).trans (iff_of_eq ?_)
    rw [c.first_eq _ (add_nonneg_torusBand _)]
    rfl
  · simp
  · have h2 : IsPreconnected (handleBand J)ᶜ :=
      have := hJ.isOfType_compl_handleBand.1.connectedSpace
      isPreconnected_iff_preconnectedSpace.2 inferInstance
    convert h2.image (fun y => Q (y, (x y)⁻¹ * ζ)) (hQ'.comp (continuous_id.prodMk
      (c.continuous.inv.mul continuous_const))).continuousOn using 1
    ext p
    obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective p
    rw [Set.mem_sdiff, apply_mem_image_handleCollar hQ.injective, mem_ofPred_eq, hr]
    constructor
    · rintro ⟨rfl, hy⟩
      exact ⟨y, hy, by simp⟩
    · rintro ⟨y', hy, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hQ.injective e)
      exact ⟨mul_inv_cancel_left _ _, hy⟩

/-- The genus of a surface that meets the torus part over a curve of slope one and gets the
handles. -/
theorem IsCollapse.genus_preimage [T2Space W] [T2Space Z] (c : IsCollapse T φ N J Q Ψ x C A)
    (hJ : IsHandledTorus n N J) (hQ : Bijective Q) (hQ' : Continuous Q)
    (X : IsCrossGluing oY oW oZ (middleCollar T) (handleCollar J Q) v₁ v₂ Ψ) {B : Set (Closed T)}
    (hB : ∀ p, middleCollar T p ∈ B ↔ FlatTorus.piCircle p.1 0 * FlatTorus.piCircle p.1 1 = 1)
    (hB' : ∀ q : piece, (torusCoord 1 q.1 : ℂ).re ≤ 0 →
      ((gluing T).inr q ∈ B ↔ torusCoord 0 q.1 * torusCoord 2 q.1 = 1)) {a b : ℕ}
    (ha : Surface.IsOfType B a 0 0) (hb : Surface.IsOfType (C ⁻¹' B) b 0 0) : b = a + n := by
  have hr (y b) : C (Ψ (.inr (Q (y, b)))) ∈ B ↔ x y * b = 1 := by
    obtain ⟨q, h1, h2, h3, h4⟩ := c.apply_inr y b
    rw [h1, hB' q h3, h2, h4]
  have hS := hJ.isOfType
  have := hS.compactSpace
  have h1 : IsEmbedding fun y => Q (y, (x y)⁻¹) := Continuous.isClosedEmbedding
    (hQ'.comp (continuous_id.prodMk c.continuous.inv))
    (fun y y' h => congrArg Prod.fst (hQ.injective h)) |>.isEmbedding
  have h2 : range (fun y => Q (y, (x y)⁻¹)) = {p | C (Ψ (.inr p)) ∈ B} := by
    ext p
    obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective p
    rw [mem_ofPred_eq, hr]
    constructor
    · rintro ⟨y', e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hQ.injective e)
      exact mul_inv_cancel _
    · exact fun h => ⟨y, by rw [eq_inv_of_mul_eq_one_right h]⟩
  let d (z : Circle) : FlatTorus 2 := FlatTorus.piCircle.symm ![z, z⁻¹]
  have hd0 (z) : FlatTorus.piCircle (d z) = ![z, z⁻¹] := FlatTorus.piCircle.apply_symm_apply _
  have hd : IsEmbedding d := Continuous.isClosedEmbedding
    (FlatTorus.piCircle.symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      exacts [continuous_id, continuous_inv])) (fun z w h => by
      simpa [hd0] using congrFun (congrArg FlatTorus.piCircle h) 0) |>.isEmbedding
  have hd' (p : FlatTorus 2) :
      p ∈ range d ↔ FlatTorus.piCircle p 0 * FlatTorus.piCircle p 1 = 1 := by
    refine ⟨?_, fun h => ⟨FlatTorus.piCircle p 0, FlatTorus.piCircle.injective ?_⟩⟩
    · rintro ⟨z, rfl⟩
      simp [hd0]
    · exact (hd0 _).trans (funext (Fin.forall_fin_two.2 ⟨rfl, (eq_inv_of_mul_eq_one_right h).symm⟩))
  have h3 := X.isReglued.genus_fibre (A := B) (B := {p | C (Ψ (.inr p)) ∈ B}) hd
    (fun p => (hB p).trans (hd' _).symm) (fun p => ?_) ha
    (hS.of_homeomorph (h1.toHomeomorph.trans (.setCongr h2))) (n := b) ?_
  · omega
  · refine (hr _ _).trans ((iff_of_eq ?_).trans (hd' _).symm)
    rw [c.first_eq _ (add_nonneg_torusBand p)]
    rfl
  · refine hb.of_homeomorph (.setCongr (Set.ext fun z => ?_))
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z
    · simp [(c.apply_inl y).1]
    · simp

end FurtherProofs.MonopoleKnot
