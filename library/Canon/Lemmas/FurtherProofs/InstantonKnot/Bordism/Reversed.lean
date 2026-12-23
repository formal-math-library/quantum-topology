/-
The instanton homology of a three-manifold with the other orientation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Duality
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Duality

/-!
# Instanton homology and orientations

The instanton homologies of a closed three-manifold with both orientations are dual to each other.
So the homologies of diffeomorphic manifolds with the same orientation are isomorphic.

## Main results

* `FurtherProofs.InstantonKnot.Values.dualityLaw`: diffeomorphisms which reverse the orientation.
* `FurtherProofs.InstantonKnot.Values.exists_equiv`: those which keep it.
-/

open scoped Manifold ContDiff
open Set Module Manifold InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}

theorem exists_equiv_dual [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hP : P.Nondegenerate) :
    ∃ Φ : V ≃ₗ[ℂ] Dual ℂ W, ∀ x, Φ x = P x :=
  ⟨.ofInjectiveOfFinrankEq P (injective_of_separatingLeft hP.1)
    (((finrank_le_of_separatingLeft hP.1).antisymm (finrank_le_of_separatingLeft (P := P.flip)
      (LinearMap.flip_separatingLeft.2 hP.2))).trans Subspace.dual_finrank_eq.symm), fun _ => rfl⟩

/-- For a perfect pairing with a degree, the vectors of one degree are those which are orthogonal to
the vectors of the other one. -/
theorem mem_part_of_pairing {A : ZMod 2 → Submodule ℂ V} {C : ZMod 2 → Submodule ℂ W}
    (hA : ∀ p, A p ⊔ A (p + 1) = ⊤) (hC : ∀ p, C p ⊔ C (p + 1) = ⊤) (hP : P.SeparatingLeft)
    {s : ZMod 2} (hs : ∀ p q, ∀ x ∈ A p, ∀ y ∈ C q, P x y ≠ 0 → p + q = s) {t : ZMod 2} {z : V}
    (hz : ∀ y ∈ C (s - t + 1), P z y = 0) : z ∈ A t := by
  obtain ⟨z₀, h₀, z₁, h₁, rfl⟩ := Submodule.mem_sup.1 ((hA t).ge trivial : z ∈ _)
  have h2 : z₁ = 0 := hP _ fun y => by
    obtain ⟨y₀, k₀, y₁, k₁, rfl⟩ := Submodule.mem_sup.1 ((hC (s - t)).ge trivial : y ∈ _)
    have h3 : P z₁ y₀ = 0 := not_not.1 fun h => by
      have h4 := hs _ _ z₁ h₁ y₀ k₀ h
      rw [add_right_comm, add_sub_cancel] at h4
      simp at h4
    have h4 : P z₀ y₁ = 0 := not_not.1 fun h => by
      simpa [← add_assoc] using hs _ _ z₀ h₀ y₁ k₁ h
    have h5 := hz y₁ k₁
    rw [map_add, LinearMap.add_apply, h4, zero_add] at h5
    rw [map_add, h3, h5, add_zero]
  rwa [h2, add_zero]

end Algebra

namespace Values

variable (V : Values)
include V

/-- **The orientation reversed**: the homologies are dual to each other. -/
theorem dualityLaw
    (hF : ∀ A : Marked, Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation)) :
    DualityLaw := by
  intro A A' f hf h a d a' d'
  obtain ⟨ε, hε⟩ := d.exists_isParity A.isTransverseCurve
  obtain ⟨ε', hε'⟩ := d'.exists_isParity A'.isTransverseCurve
  obtain ⟨e, rfl⟩ := exists_sliceIso (K := .ofData d hε (hF _)) (N := .ofData d' hε' (hF _)) f h
  have he := e.hasSign_false hf
  refine ⟨(V.pairing e he).flip, ?_, fun θ hθ x y => ?_, fun x y => ?_⟩
  · exact LinearMap.flip_nondegenerate.2 (V.nondegenerate_pairing e he)
  · exact (neg_eq_iff_eq_neg.2 (V.pairing_mu e he hθ y x)).symm
  · exact (V.pairing_muPoint e he y x).symm

/-- **The orientation kept**: the homologies are isomorphic.  The degree of the isomorphism is the
difference of those of the pairings with the homology of the other orientation. -/
theorem exists_equiv {N N' K : FloerSlice} (e : SliceIso N N') (he : e.HasSign true)
    (r : SliceIso K N) (hr : r.HasSign false) : ∃ L : N.homology ≃ₗ[ℂ] N'.homology,
      (∀ θ, IsCircleMap θ → ∀ x,
        L (N.orientation.muOfMap (θ ∘ e.map) x) = N'.orientation.muOfMap θ (L x)) ∧
      (∀ x, L (N.orientation.muPoint x) = N'.orientation.muPoint (L x)) ∧
        ∀ s s', (∀ p q, ∀ x ∈ N.part p, ∀ y ∈ K.part q, V.pairing r hr x y ≠ 0 → p + q = s) →
          (∀ p q, ∀ x ∈ N'.part p, ∀ y ∈ K.part q, V.pairing (r.trans e) (hr.trans he) x y ≠ 0 →
            p + q = s') → ∀ q, ∀ x ∈ N.part q, L x ∈ N'.part (q + (s' - s)) := by
  let P := V.pairing r hr
  let P' := V.pairing (r.trans e) (hr.trans he)
  have hP : P.Nondegenerate := V.nondegenerate_pairing r hr
  have hP' : P'.Nondegenerate := V.nondegenerate_pairing _ _
  obtain ⟨Φ, hΦ⟩ := exists_equiv_dual hP
  obtain ⟨Φ', hΦ'⟩ := exists_equiv_dual hP'
  obtain ⟨L, hL⟩ : ∃ L : N.homology ≃ₗ[ℂ] N'.homology, ∀ x y, P' (L x) y = P x y :=
    ⟨Φ.trans Φ'.symm, fun x y => by
      rw [← hΦ', ← hΦ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]⟩
  have hinj {z z' : N'.homology} (h : ∀ y, P' z y = P' z' y) : z = z' :=
    sub_eq_zero.1 (hP'.1 _ fun y => by rw [map_sub, LinearMap.sub_apply, h, sub_self])
  refine ⟨L, fun θ hθ x => hinj fun y => ?_, fun x => hinj fun y => ?_,
    fun s s' hs hs' q x hx => ?_⟩
  · exact (hL _ y).trans ((V.pairing_mu r hr ⟨hθ.contMDiff.comp e.map.contMDiff,
      fun x => hθ.norm_eq_one _⟩ x y).trans ((congrArg Neg.neg (hL x _).symm).trans
        (V.pairing_mu _ _ hθ (L x) y).symm))
  · exact (hL _ y).trans ((V.pairing_muPoint r hr x y).trans ((hL x _).symm.trans
      (V.pairing_muPoint _ _ (L x) y).symm))
  · refine mem_part_of_pairing (fun p => (N'.isCompl_part p).sup_eq_top)
      (fun p => (K.isCompl_part p).sup_eq_top) hP'.1 hs' fun y hy => ?_
    rw [hL]
    refine not_not.1 fun h => ?_
    have h1 := hs _ _ x hx y hy h
    rw [show q + (s' - (q + (s' - s)) + 1) = s + 1 by ring] at h1
    simp at h1

end Values

end FurtherProofs.InstantonKnot
