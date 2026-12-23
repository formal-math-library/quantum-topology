import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.SSet.HomSpaceNerveSmall
import Canon.Lemmas.SSet.NerveColimitExists

/-!
# Presentable nerves of preorders with prime elements

Let `P` be a small preorder in which every set has a least upper bound and each element that
lies under the least upper bound of a nonempty set lies under a member of it.  The two truth
values and the finite chains are of this kind.  Every object of the nerve of `P` is then
`ℵ₀`-compact, so the nerve is presentable.

## Main results

* `InfinityCat.isPresentable_nerve_of_forall_exists_le`: the criterion.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open scoped Cardinal

namespace InfinityCat

variable {P : Type u} [Preorder P]

/-- An element that lies under a member of every nonempty set under whose least upper bound it
lies is `κ`-compact in the nerve, for every infinite `κ`. -/
theorem isCardinalCompact_nerve_of_exists_le (x : P)
    (h : ∀ (S : Set P) (b : P), S.Nonempty → IsLUB S b → x ≤ b → ∃ y ∈ S, x ≤ y)
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) :
    SSet.IsCardinalCompact.{w} κ (X := nerve P) (nerveEquiv.symm x) := by
  intro K _ p c hfil hcol
  have hnull : ∀ (S : SSet.{u}) [S.Finite] (s : S ⟶ K),
      ∃ (a : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const a := fun S _ s => by
    have := Finite.of_surjective (fun t : S.N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ m : ℕ, S.nonDegenerate m))
        fun t => ⟨SSet.N.mk t.2.1 t.2.2, rfl⟩
    obtain ⟨d⟩ := hfil.2 S s (lt_of_lt_of_le
      (Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite _))
      (Cardinal.aleph0_le_lift.2 hκ))
    exact ⟨coconeApex d, coconeCylinder d, ι₀_coconeCylinder d, ι₁_coconeCylinder d⟩
  have hne : Nonempty (K _⦋0⦌) := by
    obtain ⟨d⟩ := hfil.2 (DiscreteDiagram.sset PEmpty.{u + 1})
      (DiscreteDiagram.hom fun e => e.elim) (by
        have : IsEmpty (Σ m : ℕ, (DiscreteDiagram.sset PEmpty.{u + 1}).nonDegenerate m) :=
          ⟨fun t => (show PEmpty.{u + 1} from t.2.1).elim⟩
        rw [Cardinal.mk_eq_zero, Cardinal.lift_zero]
        exact (zero_lt_one.trans Cardinal.one_lt_aleph0).trans_le (Cardinal.aleph0_le_lift.2 hκ))
    exact ⟨coconeApex d⟩
  obtain ⟨a, α, ha, hα, -⟩ := InfinityCat.exists_legs_of_cocone (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  refine CommaNerveCat.isWeakEquivalence_fst x (coconeHomotopy c) ?_ hnull p ?_ α (fun k => ?_)
    (fun g => ?_) fun k g g' _ => ⟨k, Edge.id k, congrArg (· ≫ _) (Subsingleton.elim g g')⟩
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans ((ι₁_coconeCylinder c).trans (congrArg const ha))
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans (ι₀_coconeCylinder c)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder]
    exact hα k
  · obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h _ _ (Set.range_nonempty _)
      ((isColimitCocone_nerve_iff_isLUB p c).1 hcol)
      ((leOfHom g).trans_eq ((congrArg nerveEquiv ha).trans (Equiv.apply_symm_apply _ _)).symm)
    exact ⟨k, homOfLE hk, Subsingleton.elim _ _⟩

/-- The nerve of a small preorder with least upper bounds of all sets, in which each element
under the least upper bound of a nonempty set lies under a member of it, is presentable. -/
theorem isPresentable_nerve_of_forall_exists_le [Small.{w} P]
    (hlub : ∀ S : Set P, ∃ b, IsLUB S b)
    (h : ∀ (x : P) (S : Set P) (b : P), S.Nonempty → IsLUB S b → x ≤ b → ∃ y ∈ S, x ≤ y) :
    IsPresentable.{w} (nerve P) := by
  refine ⟨fun K _ p => (NerveColimit.exists_isColimitCocone_iff p).2 (hlub _),
    fun a b => exists_small_isWeakEquivalence_homSpace_nerve a b, ℵ₀, Set.univ,
    Cardinal.isRegular_aleph0, small_of_injective (β := P)
      (f := fun s : (Set.univ : Set ((nerve P) _⦋0⦌)) => nerveEquiv s.1)
      (nerveEquiv.injective.comp Subtype.val_injective), fun s _ => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective s
    exact isCardinalCompact_nerve_of_exists_le y (h y) le_rfl
  · let q : (Δ[0] : SSet.{u}) ⟶ nerve P := const x
    have hr : (Set.range fun k : (Δ[0] : SSet.{u}) _⦋0⦌ => nerveEquiv (q.app _ k)) =
        {nerveEquiv x} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact congrArg nerveEquiv (InitialVertex.const_app_zero x k)
      · rintro rfl
        exact ⟨stdSimplex.obj₀Equiv.symm 0,
          congrArg nerveEquiv (InitialVertex.const_app_zero x _)⟩
    obtain ⟨c, hc⟩ := (exists_coconeApex_eq_nerve_iff q (nerveEquiv x)).2
      (by rw [hr]; exact isLUB_singleton.1)
    exact ⟨Δ[0], fun _ => Countable.toSmall _, q, c, isCardinalFiltered_point _,
      fun _ => trivial,
      (isColimitCocone_nerve_iff_isLUB q c).2 (by rw [hr, hc]; exact isLUB_singleton),
      nerveEquiv.injective hc⟩

end InfinityCat
