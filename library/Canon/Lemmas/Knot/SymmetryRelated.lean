/-
Knots up to mirror image and reversal.
-/
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Topology.Knot.Invariant.Symmetry

/-!
# Knots up to mirror image and reversal

A knot, its inverse, its mirror image and the inverse of its mirror image are related, and this is
an equivalence relation: `KnotType.isSymmetryRelated_equivalence`.
-/

namespace ParametrizedKnot

/-- The periodic curve of the inverse of a knot is the reverse of its periodic curve. -/
theorem toLink_inverse (f : ParametrizedKnot) : f.inverse.toLink = f.toLink.reverse :=
  Knot.Link.ext fun _ t => congrArg f (Circle.exp_neg t).symm

/-- The periodic curve of the mirror image of a knot is the mirror image of its periodic curve. -/
theorem toLink_mirror (f : ParametrizedKnot) : f.mirror.toLink = f.toLink.mirror :=
  Knot.Link.ext fun _ t => by
    show mirrorMap (f (Circle.exp t)) = Knot.mirrorMap (f (Circle.exp t))
    ext j
    fin_cases j <;> simp [mirrorMap, Knot.mirrorMap_apply]
    ring

end ParametrizedKnot

namespace KnotType

/-- The inverse and the mirror image as commuting involutions of the set of knot types. -/
theorem exists_inverse_mirror : ∃ i m : KnotType → KnotType,
    (∀ f, i (mk f) = mk f.inverse) ∧ (∀ f, m (mk f) = mk f.mirror) ∧ i.Involutive ∧
      m.Involutive ∧ ∀ K, m (i K) = i (m K) := by
  have key : ∀ a : ParametrizedKnot → ParametrizedKnot,
      (∀ f g, f.Isotopic g → (a f).Isotopic (a g)) →
        ∃ b : KnotType → KnotType, ∀ f, b (mk f) = mk (a f) := fun a ha =>
    ⟨fun K => mk (a (Function.surjInv mk_surjective K)), fun f => mk_eq_mk_iff.2
      (ha _ _ (mk_eq_mk_iff.1 (Function.surjInv_eq mk_surjective _)))⟩
  obtain ⟨i, hi⟩ := key ParametrizedKnot.inverse fun f g h => by
    rw [← ParametrizedKnot.toLink_isotopicB_iff] at h ⊢
    rw [f.toLink_inverse, g.toLink_inverse]
    exact h.reverse
  obtain ⟨m, hm⟩ := key ParametrizedKnot.mirror fun f g h => by
    rw [← ParametrizedKnot.toLink_isotopicB_iff] at h ⊢
    rw [f.toLink_mirror, g.toLink_mirror]
    exact h.mirror
  refine ⟨i, m, hi, hm, fun K => ?_, fun K => ?_, fun K => ?_⟩ <;>
    obtain ⟨f, rfl⟩ := mk_surjective K
  · rw [hi, hi]
    exact congrArg mk (DFunLike.ext _ _ fun z => congrArg f (inv_inv z))
  · rw [hm, hm]
    refine congrArg mk (DFunLike.ext _ _ fun z => ?_)
    show ParametrizedKnot.mirrorMap (ParametrizedKnot.mirrorMap (f z)) = f z
    ext j
    fin_cases j <;> simp [ParametrizedKnot.mirrorMap]
    ring
  · rw [hi, hm, hm, hi]
    rfl

/-- Being related by mirror image and reversal is an equivalence relation. -/
theorem isSymmetryRelated_equivalence : Equivalence IsSymmetryRelated := by
  obtain ⟨i, m, hi, hm, hii, hmm, hmi⟩ := exists_inverse_mirror
  have h : ∀ K L, IsSymmetryRelated K L ↔ L = K ∨ L = i K ∨ L = m K ∨ L = i (m K) := fun K L => by
    constructor
    · rintro ⟨f, rfl, hL⟩
      simpa [hi, hm] using hL
    · intro hL
      obtain ⟨f, rfl⟩ := mk_surjective K
      exact ⟨f, rfl, by simpa [hi, hm] using hL⟩
  refine ⟨fun K => (h _ _).2 (.inl rfl), fun {K L} hL => ?_, fun {K L M} hL hM => ?_⟩
  · rw [h] at hL ⊢
    obtain rfl | rfl | rfl | rfl := hL <;> simp [hii _, hmm _, hmi]
  · rw [h] at hL hM ⊢
    obtain rfl | rfl | rfl | rfl := hL <;> obtain rfl | rfl | rfl | rfl := hM <;>
      simp [hii _, hmm _, hmi]

end KnotType
