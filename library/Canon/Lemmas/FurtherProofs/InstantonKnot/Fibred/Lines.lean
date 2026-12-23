/-
Lines in the instanton homology of closed three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Duality

/-!
# Lines in instanton homology

The part of the instanton homology of a closed three-manifold in which the operator of a surface has
a given value can be a line.  Then it belongs to one weight.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLine`: the part has dimension at most one.

## Main results

* `FurtherProofs.InstantonKnot.IsLine.eq_of_isWeight`: there is only one weight.
* `FurtherProofs.InstantonKnot.IsLine.of_imp`: smaller parts.
-/

noncomputable section

open Set Function Module
open InstantonFloer.Admissible
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP AdmissibleFloer

/-- The part of the instanton homology of a closed manifold in which the operator of a point has the
eigenvalue `2` and that of the surface dual to `E` the eigenvalue `n` has dimension at most one. -/
def IsLine (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) (w : Set N) (E : N → ℂ) (n : ℤ) :
    Prop :=
  ∀ θ g, IsOddSurface w θ g → ∀ [T2Space N] [CompactSpace N] {a : FloerData o w}
    (d : OrientationData a),
    finrank ℂ ↥(End.maxGenEigenspace (d.muOfMap E) n ⊓ End.maxGenEigenspace d.muPoint 2) ≤ 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {w : Set N} {E E' : N → ℂ} {n n' : ℤ}

variable (L : Laws)
include L

/-- Diffeomorphisms that keep the orientation and the curve are isomorphisms of the homologies. -/
theorem Laws.exists_equiv_of_image_eq [T2Space N] [CompactSpace N] {v : Set N} {θ θ' : N → ℂ}
    {g g' : ℕ} (h : IsOddSurface v θ g) (h' : IsOddSurface w θ' g') {f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hf : o.Preserves o f) (hv : f '' v = w) {a : FloerData o v} (d : OrientationData a)
    {b : FloerData o w} (d' : OrientationData b) :
    ∃ e : d.homology ≃ₗ[ℂ] d'.homology,
      (∀ θ, IsCircleMap θ → ∀ x, e (d.muOfMap (θ ∘ f) x) = d'.muOfMap θ (e x)) ∧
      ∀ x, e (d.muPoint x) = d'.muPoint (e x) := by
  obtain ⟨e, he, hp, -⟩ := L.exists_equiv_of_diffeomorph (A := h.marked o) (B := h'.marked o) f hf
    ((congrArg (fun v => BoundsModTwo (symmDiff v w)) hv).mpr (boundsModTwo_symmDiff_self w)) d d'
  exact ⟨e, he, hp⟩

/-- **A line belongs to one weight.** -/
theorem IsLine.eq_of_isWeight (h : IsLine N o w E n) (hE : IsCircleMap E) {K K' : (N → ℂ) → ℂ}
    (hK : IsWeight N o w K) (hK' : IsWeight N o w K') (hn : K E = n) (hn' : K' E = n) {F : N → ℂ}
    (hF : IsCircleMap F) : K F = K' F := by
  obtain ⟨⟨θ, g, hθ⟩, _, _, a, d, x, hx0, hx2, hx⟩ := hK
  obtain ⟨-, _, _, a', d', x', hx0', hx2', hx'⟩ := hK'
  obtain ⟨e, he, hp⟩ := L.exists_equiv_of_image_eq hθ hθ (f := .refl _ N ∞)
    (fun x => o.preservesAt_id x) (image_id w) d' d
  have he' {F : N → ℂ} (hF : IsCircleMap F) : e x' ∈ End.maxGenEigenspace (d.muOfMap F) (K' F) :=
    apply_mem_maxGenEigenspace (a := e.toLinearMap) (he F hF) (hx' F hF)
  let U := End.maxGenEigenspace (d.muOfMap E) n ⊓ End.maxGenEigenspace d.muPoint 2
  have hU : x ∈ U := ⟨hn ▸ hx E hE, hx2⟩
  have : FiniteDimensional ℂ d.homology := Marked.finiteDimensional_homology (A := hθ.marked o) d
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (K := ℂ) (V := U) ((h θ g hθ d).antisymm
    (Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨x, hU, hx0⟩))) (x := ⟨x, hU⟩)
    (fun h => hx0 (congrArg Subtype.val h)) ⟨e x', hn' ▸ he' hE,
      apply_mem_maxGenEigenspace (a := e.toLinearMap) hp hx2'⟩
  have hc' : c • x = e x' := congrArg Subtype.val hc
  exact eq_of_mem_maxGenEigenspace (e.map_ne_zero_iff.2 hx0')
    (hc' ▸ Submodule.smul_mem _ c (hx F hF)) (he' hF)

/-- **Smaller parts** are lines too. -/
theorem IsLine.of_imp (h : IsLine N o w E n) (hE : IsCircleMap E) (hE' : IsCircleMap E')
    (himp : ∀ K, IsWeight N o w K → K E' = n' → K E = n) : IsLine N o w E' n' := by
  intro θ g hθ _ _ a d
  have : FiniteDimensional ℂ d.homology := Marked.finiteDimensional_homology (A := hθ.marked o) d
  have hc {F F' : N → ℂ} (hF : IsCircleMap F) (hF' : IsCircleMap F') (z : ℂ) {x : d.homology}
      (hx : x ∈ End.maxGenEigenspace (d.muOfMap F) z) : d.muOfMap F' x ∈
          End.maxGenEigenspace (d.muOfMap F) z :=
    End.mapsTo_maxGenEigenspace_of_comm (L.commute_mu (A := hθ.marked o) d hF hF') z hx
  let W := End.maxGenEigenspace (d.muOfMap E') n' ⊓ End.maxGenEigenspace d.muPoint 2
  have hW : ∀ F, IsCircleMap F → ∀ x ∈ W, d.muOfMap F x ∈ W := fun F hF x hx => ⟨hc hE' hF _ hx.1,
    End.mapsTo_maxGenEigenspace_of_comm (L.commute_muPoint (A := hθ.marked o) d hF).symm 2 hx.2⟩
  refine (Submodule.finrank_mono (s := W) (le_inf ?_ inf_le_right)).trans (h θ g hθ d)
  rw [Submodule.eq_iSup_inf_genEigenspace ⊤ (hW E hE) (End.iSup_maxGenEigenspace_eq_top _)]
  refine iSup_le fun z => ?_
  by_cases h0 : W ⊓ End.maxGenEigenspace (d.muOfMap E) z = ⊥
  · exact h0.le.trans bot_le
  obtain ⟨K, hK, hz⟩ := L.exists_isWeight_of_le hθ d (W := W ⊓ End.maxGenEigenspace (d.muOfMap E) z)
    (fun F hF x hx => ⟨hW F hF x hx.1, hc hE hF z hx.2⟩) (inf_le_left.trans inf_le_right) h0
  rw [← hz E hE z inf_le_right, himp K hK (hz E' hE' _ (inf_le_left.trans inf_le_left))]
  exact inf_le_right

/-- **Diffeomorphisms** that keep the class of a surface respect the eigenvalues of its operator. -/
theorem Laws.exists_equiv_of_preimage [T2Space N] [CompactSpace N] (hE : IsCircleMap E)
    {f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hf : o.Preserves o f) {φ : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ)
    (hfE : ∀ x, E (f x) = E x * Complex.exp (φ x * Complex.I)) {θ θ' : N → ℂ} {g g' : ℕ}
    (h : IsOddSurface (f ⁻¹' w) θ g) (h' : IsOddSurface w θ' g') {a : FloerData o (f ⁻¹' w)}
    (d : OrientationData a) {b : FloerData o w} (d' : OrientationData b) (z p : ℂ) :
    ∃ e : d.homology ≃ₗ[ℂ] d'.homology,
      ∀ x ∈ End.maxGenEigenspace (d.muOfMap E) z ⊓ End.maxGenEigenspace d.muPoint p,
        e x ∈ End.maxGenEigenspace (d'.muOfMap E) z ⊓ End.maxGenEigenspace d'.muPoint p := by
  obtain ⟨e, he, hp⟩ := L.exists_equiv_of_image_eq h h' hf (image_preimage_eq w f.surjective) d d'
  have h1 : d.muOfMap (E ∘ f) = d.muOfMap E := by
    have h2 := L.isAdditive_mu (A := h.marked o) d
    exact (congrArg d.muOfMap (funext hfE)).trans ((h2.mul hE (.exp hφ)).trans
      ((congrArg (d.muOfMap E + ·) (h2.exp hφ)).trans (add_zero _)))
  exact ⟨e, fun x hx => ⟨apply_mem_maxGenEigenspace (a := e.toLinearMap)
    (fun y => h1 ▸ he E hE y) hx.1, apply_mem_maxGenEigenspace (a := e.toLinearMap) hp hx.2⟩⟩

/-- They carry lines to lines. -/
theorem IsLine.of_diffeomorph (h : IsLine N o w E n) (hE : IsCircleMap E) {f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hf : o.Preserves o f) {φ : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ)
    (hfE : ∀ x, E (f x) = E x * Complex.exp (φ x * Complex.I)) {θ : N → ℂ} {g : ℕ}
    (hθ : IsOddSurface w θ g) : IsLine N o (f ⁻¹' w) E n := by
  intro θ' g' hθ' _ _ a d
  obtain ⟨b, ⟨d'⟩⟩ : ∃ b : FloerData o w, Nonempty (OrientationData b) :=
    L.exists_data (hθ.marked o)
  obtain ⟨e, he⟩ := L.exists_equiv_of_preimage hE hf hφ hfE hθ' hθ d d' n 2
  have : FiniteDimensional ℂ d'.homology := Marked.finiteDimensional_homology (A := hθ.marked o) d'
  exact (e.finrank_map_eq _).symm.le.trans
    ((Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 he)).trans (h θ g hθ d'))

end FurtherProofs.InstantonKnot

end
