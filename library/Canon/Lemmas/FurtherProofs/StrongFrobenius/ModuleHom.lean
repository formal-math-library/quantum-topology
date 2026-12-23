/-
Dimensions of spaces of morphisms of a semisimple module category.
-/
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.FreeFunctorFPdim
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.TensorCat.ModuleCategory

/-!
# Counting morphisms of a semisimple module category

Let `M` be a semisimple module category over a fusion category `C`, over an algebraically closed
field `k`.

* `finrank_hom_action_eq_sum`: `dim Hom(Q ⊙ m, n) = ∑ i, dim Hom(i, Q) * dim Hom(i ⊙ m, n)`, the
  sum over the classes `i` of simple objects of `C`.
* `finrank_hom_action_right`: `dim Hom(m, c ⊙ n) = dim Hom(c' ⊙ m, n)` for a right dual `c'`
  of `c`.
* `finrank_hom_action_eq_sum_right`: `dim Hom(Q ⊙ m, n) = ∑ j, dim Hom(m, j) * dim Hom(Q ⊙ j, n)`,
  the sum over the classes `j` of simple objects of `M`.
* `moduleWeight k C m n = ∑ i, FPdim i * dim Hom(i ⊙ m, n)`, the Frobenius–Perron dimension of the
  object of morphisms from `m` to `n`.
-/

namespace FurtherProofs.StrongFrobenius

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
  CategoryTheory.Semisimple Module TensorCat

universe w v₁ u₁ v₂ u₂

section Action

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- Acting on `m` carries a decomposition of an object `Q` of the acting category into members
of a family to a decomposition of `Q ⊙ m`. -/
def decompositionAction {I : Type*} {S : I → C} {Q : C} (D : Decomposition S Q) (m : M) :
    Decomposition (fun i => S i ⊙ₗ m) (Q ⊙ₗ m) where
  n := D.n
  idx := D.idx
  ι j := D.ι j ⊵ₗ m
  π j := D.π j ⊵ₗ m
  ι_π j := by rw [← comp_actionHomLeft, D.ι_π, id_actionHomLeft]
  ι_π_ne j j' h := by
    rw [← comp_actionHomLeft, D.ι_π_ne j j' h, ActionLinear.zero_actionHomLeft k]
  total := by
    simp_rw [← comp_actionHomLeft]
    let F : (Q ⟶ Q) →+ (Q ⊙ₗ m ⟶ Q ⊙ₗ m) :=
      AddMonoidHom.mk' (fun f => f ⊵ₗ m) fun f g => ActionLinear.add_actionHomLeft (k := k) f g m
    exact (map_sum F (fun j => D.π j ≫ D.ι j) Finset.univ).symm.trans
      ((congrArg F D.total).trans (id_actionHomLeft Q m))

end Action

section Module

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]

/-- Acting by an object `c` with a right dual `c'`: `dim Hom(m, c ⊙ n) = dim Hom(c' ⊙ m, n)`. -/
theorem finrank_hom_action_right (c c' : C) [ExactPairing c c'] (m n : M) :
    finrank k (m ⟶ c ⊙ₗ n) = finrank k (c' ⊙ₗ m ⟶ n) := by
  let e : (c' ⊙ₗ m ⟶ n) ≃ (m ⟶ c ⊙ₗ n) := (actionLeftAdjunction M c c').homEquiv m n
  let η : m ⟶ c ⊙ₗ c' ⊙ₗ m := (actionLeftAdjunction M c c').unit.app m
  have h : ∀ x : c' ⊙ₗ m ⟶ n, e x = η ≫ c ⊴ₗ x :=
    fun x => (actionLeftAdjunction M c c').homEquiv_unit m n x
  refine (LinearEquiv.finrank_eq
    { e with map_add' := fun f g => ?_, map_smul' := fun r f => ?_ }).symm
  · change e (f + g) = e f + e g
    rw [h, h, h, ActionLinear.actionHomRight_add (k := k)]
    exact Preadditive.comp_add _ _ _ _ _ _
  · change e (r • f) = r • e f
    rw [h, h, ActionLinear.actionHomRight_smul (k := k)]
    exact Linear.comp_smul _ _ _ _ _ _

variable [IsAlgClosed k] [IsFusion k C] [IsLocallyFinite k M]

/-- The morphisms out of `Q ⊙ m` are counted by the simple constituents of `Q`:
`dim Hom(Q ⊙ m, n) = ∑ i, dim Hom(i, Q) * dim Hom(i ⊙ m, n)`. -/
theorem finrank_hom_action_eq_sum [Fintype (SimpleClass C)] (Q : C) (m n : M) :
    finrank k (Q ⊙ₗ m ⟶ n) =
      ∑ i : SimpleClass C, finrank k (i.out ⟶ Q) * finrank k (i.out ⊙ₗ m ⟶ n) := by
  have := fun X Y : M => IsLocallyFinite.finite_hom (k := k) X Y
  let := IsLocallyFinite.toAbelian k C
  obtain ⟨D⟩ := nonempty_decomposition_out k Q
  rw [(decompositionAction k D m).finrank_hom_eq_sum (k := k) n]
  exact D.sum_idx (k := k) SimpleClass.homOrthogonal_out
    (fun a => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance)
    SimpleClass.id_out_ne_zero (fun i : SimpleClass C => finrank k (i.out ⊙ₗ m ⟶ n))

/-- The morphisms out of `Q ⊙ m` are counted by the simple constituents of `m`:
`dim Hom(Q ⊙ m, n) = ∑ j, dim Hom(m, j) * dim Hom(Q ⊙ j, n)`. -/
theorem finrank_hom_action_eq_sum_right [IsSemisimple M] [Fintype (SimpleClass M)] (Q : C)
    (m n : M) : finrank k (Q ⊙ₗ m ⟶ n) =
      ∑ j : SimpleClass M, finrank k (m ⟶ j.out) * finrank k (Q ⊙ₗ j.out ⟶ n) := by
  obtain ⟨Q', ⟨p⟩⟩ := IsMultitensor.exists_leftDual k Q
  rw [← finrank_hom_action_right k Q' Q m n,
    finrank_hom_eq_sum_simpleClass k (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M))]
  exact Finset.sum_congr rfl fun j _ => by rw [finrank_hom_action_right k Q' Q j.out n]

end Module

section Weight

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M]

/-- The **weight** of an object `n` of a module category over a fusion category `C`, seen from an
object `m`: the sum of `FPdim i * dim Hom(i ⊙ m, n)` over the classes `i` of simple objects
of `C`. It is the Frobenius–Perron dimension of the internal morphisms from `m` to `n`. -/
noncomputable def moduleWeight (m n : M) : ℝ :=
  ∑ᶠ i : SimpleClass C, FPdim i.out * (finrank k (i.out ⊙ₗ m ⟶ n) : ℝ)

/-- The weight is the same at isomorphic objects. -/
theorem moduleWeight_eq_of_iso {m m' n n' : M} (e : m ≅ m') (f : n ≅ n') :
    moduleWeight k C m n = moduleWeight k C m' n' :=
  finsum_congr fun i => congrArg (fun d : ℕ => FPdim i.out * (d : ℝ))
    (Linear.homCongr k ((actionLeft M i.out).mapIso e) f).finrank_eq

end Weight

end FurtherProofs.StrongFrobenius
