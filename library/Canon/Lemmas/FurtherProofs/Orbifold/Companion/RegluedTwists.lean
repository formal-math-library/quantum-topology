/-
Twists of twists of bundles over a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.LocalIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Reglued
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.TwistSections

/-!
# Twists of twists

A twist of a twist of a bundle is a twist of this bundle.  So a twist which is changed in small
holes remains a twist.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTwist.trans`: twists of twists.
* `FurtherProofs.Orbifold.QuaternionBundle.IsReglued.exists_isTwist`: **changed twists**.
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' T'' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {α β : Type*} {s : α → Set M}
  {v : α → M → ℍ[ℝ]}

/-- Members of the cover may be repeated. -/
theorem IsTwist.comp_surjective (h : F'.IsTwist F s v) {f : β → α} (hf : f.Surjective) :
    F'.IsTwist F (s ∘ f) (v ∘ f) where
  isOpen i := h.isOpen (f i)
  exists_mem x := hf.exists.1 (h.exists_mem x)
  norm_eq i := h.norm_eq (f i)
  isSmoothAt hi hj := h.isSmoothAt hi hj
  exists_isBundleMap i := h.exists_isBundleMap (f i)

variable [I.Boundaryless]

/-- **Twists of twists.** -/
theorem IsTwist.trans {s' : β → Set M} {v' : β → M → ℍ[ℝ]} (h' : F''.IsTwist F' s' v')
    (h : F'.IsTwist F s v) :
    F''.IsTwist F (fun p : β × α => s' p.1 ∩ s p.2) fun p x => v p.2 x * v' p.1 x where
  isOpen p := (h'.isOpen p.1).inter (h.isOpen p.2)
  exists_mem x :=
    let ⟨i, hi⟩ := h'.exists_mem x
    let ⟨j, hj⟩ := h.exists_mem x
    ⟨(i, j), hi, hj⟩
  norm_eq p x := by rw [norm_mul, h.norm_eq, h'.norm_eq, one_mul]
  isSmoothAt {p q x} hp hq := by
    obtain ⟨U, b, hU, hb⟩ := h.exists_isBundleMap p.2
    refine (isSmoothAt_mul (IsIsoOver.isSmoothAt ⟨h.isOpen p.2, b, hb⟩ hp.2
      (h'.isSmoothAt hp.1 hq.1)) (h.isSmoothAt hp.2 hq.2)).congr_of_eventuallyEq
        (.of_forall fun y => ?_)
    have h0 : v p.2 y ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq])
    simp [hU, mul_assoc, h0]
  exists_isBundleMap p := by
    obtain ⟨U, b, hU, hb⟩ := h.exists_isBundleMap p.2
    obtain ⟨U', b', hU', hb'⟩ := h'.exists_isBundleMap p.1
    obtain ⟨_, c, hc⟩ := IsIsoOver.trans ⟨h'.isOpen p.1, b', hb'⟩ ⟨h.isOpen p.2, b, hb⟩
    exact ⟨_, c, fun x q => by simp [hU, hU', mul_assoc], hc⟩

/-- **Changed twists**: if the bundle `F''` arises from a twist of `F` by a change in the hole `B`,
then it is a twist of `F` as well.  Off the hole the twist is not changed. -/
theorem IsReglued.exists_isTwist {N B C : Set M} (h : F''.IsReglued F' N B) (hB : Disjoint B C)
    {κ : Type} {s : Option κ → Set M} {v : Option κ → M → ℍ[ℝ]} (hF : F'.IsTwist F s v)
    (hv : ∀ x, v none x = 1) (hC : C ⊆ s none) :
    ∃ (κ' : Type) (s' : Option κ' → Set M) (v' : Option κ' → M → ℍ[ℝ]), C ⊆ s' none ∧
      F''.IsTwist F s' v' ∧ ∀ x, v' none x = 1 := by
  obtain ⟨Q, w, U, b, b', hQ, hw, h⟩ := h
  obtain ⟨u, hu, hu0⟩ := h.exists_isTwist hw
  refine ⟨Option Unit × Option κ, _, _, ?_,
    (hu.trans hF).comp_surjective (f := fun i => i.getD (none, none)) fun p => ⟨some p, rfl⟩,
    fun x => by simp [hu0, hv]⟩
  exact fun x hx => ⟨not_not.1 fun h => disjoint_left.1 hB (hQ h) hx, hC hx⟩

end FurtherProofs.Orbifold.QuaternionBundle
