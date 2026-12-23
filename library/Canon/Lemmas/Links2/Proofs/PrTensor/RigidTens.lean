import Canon.Lemmas.PrTensor.RigidTensClosure

/-!
# The sub-3-category of cp-rigid tensor categories

Let `k` be a field. The closure theorem for cp-rigid tensor categories builds a sub-3-category of
the Morita 3-category of tensor categories over `k`: its objects are the cp-rigid tensor
categories, its 1-morphisms the bimodule categories with enough compact projectives between them,
and its 2-morphisms all cocontinuous bimodule functors between those. It is the only sub-3-category
that is `RigidTens` in the official sense.

## Main statement

* `Published2.Links.RigidTens.isRigidTens_iff_eq_rigidTens`: the two agree.
-/

universe u

open PrTensor

namespace Published2.Links.RigidTens

variable {k : Type u} [Field k]

/-- A sub-3-category is determined by its objects, 1-morphisms and 2-morphisms. -/
theorem subTens_ext {S T : SubTens k} (h₀ : ∀ C, S.obj C ↔ T.obj C)
    (h₁ : ∀ {C D : TensCat k} (M : BimodCatB C D), S.one M ↔ T.one M)
    (h₂ : ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), S.two f ↔ T.two f) : S = T := by
  obtain ⟨o, a, b, _⟩ := S
  obtain ⟨o', a', b', _⟩ := T
  obtain rfl : o = o' := funext fun C => propext (h₀ C)
  obtain rfl : @a = @a' := by
    funext C D M
    exact propext (h₁ M)
  obtain rfl : @b = @b' := by
    funext C D M N f
    exact propext (h₂ f)
  rfl

/-- **The sub-3-category of cp-rigid tensor categories.** A sub-3-category of the Morita 3-category
of tensor categories is `RigidTens` in the official sense exactly when it is the one that the
closure theorem builds. -/
theorem isRigidTens_iff_eq_rigidTens {S : SubTens k} :
    S.IsRigidTens ↔ S = PrTensorLemmas.rigidTens k := by
  refine ⟨fun ⟨h₀, h₁, h₂⟩ => ?_, fun h => h ▸ PrTensorLemmas.isRigidTens_rigidTens k⟩
  have e₁ : ∀ {C D : TensCat k} (M : BimodCatB C D),
      S.one M ↔ PrTensorLemmas.IsRigidTensOneCell M := fun {C D} M =>
    ⟨fun h => ⟨(h₀ C).1 (S.obj_source h), (h₀ D).1 (S.obj_target h),
      (h₁ M (S.obj_source h) (S.obj_target h)).1 h⟩,
      fun h => (h₁ M ((h₀ C).2 h.1) ((h₀ D).2 h.2.1)).2 h.2.2⟩
  exact subTens_ext h₀ e₁ fun {C D M N} f =>
    ⟨fun h => ⟨(e₁ M).1 (S.one_source h), (e₁ N).1 (S.one_target h)⟩,
      fun h => h₂ f ((e₁ M).2 h.1) ((e₁ N).2 h.2)⟩

end Published2.Links.RigidTens
