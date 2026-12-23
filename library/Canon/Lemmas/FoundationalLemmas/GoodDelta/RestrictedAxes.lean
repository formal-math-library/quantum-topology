import Canon.InfinityCat.DeltaRestriction
import Canon.Lemmas.FoundationalLemmas.GoodDelta.PairAxes
import Canon.Lemmas.InfinityCat.AxisCut
import Canon.Lemmas.InfinityCat.DeltaBaseChange

/-!
# Restrictions of compatible tensor products

A restriction to some axes of an infinity-category with compatible tensor products has compatible
tensor products, and a restriction of a restriction is a restriction.

## Main results

* `FoundationalLemmas.GoodDelta.isDeltaMonoidal_restriction`
* `FoundationalLemmas.GoodDelta.isDeltaRestriction_comp`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FoundationalLemmas.GoodDelta

variable {n N M : ℕ} {C C' C'' : SSet.{u}}

/-- A restriction to the axes `σ` of a `Δᴺ`-monoidal infinity-category is a `Δⁿ`-monoidal one. -/
theorem isDeltaMonoidal_restriction {σ : Fin n ↪ Fin N} {p' : C' ⟶ NDelta.{u} N}
    {p : C ⟶ NDelta.{u} n} (hp' : IsDeltaMonoidal N p') (h : IsDeltaRestriction σ p' p) :
    IsDeltaMonoidal n p := by
  obtain ⟨t, sq⟩ := h
  refine isDeltaMonoidal_of_isPullback_nerveMap (DeltaN.axes.{u} σ) sq hp'
    (DeltaN.axes_obj_corolla_eq σ) fun I => ?_
  have hσ := DeltaN.len_axes_obj_apply σ (DeltaN.of.{u} I)
  have hne := fun {j} (hj : ∀ i, σ i ≠ j) =>
    DeltaN.len_axes_obj_of_forall_ne σ (DeltaN.of.{u} I) hj
  have hlt : ∀ (c : DeltaN.Cell I) (j : Fin N),
      Function.extend σ (fun i => (c i : ℕ)) 0 j <
        (((DeltaN.axes.{u} σ).obj (DeltaN.of I)).shape j).len := fun c j => by
    by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [σ.injective.extend_apply, hσ]
      exact (c i).2
    · rw [Function.extend_apply' _ _ _ hj, hne fun i hi => hj ⟨i, hi⟩]
      exact Nat.one_pos
  refine ⟨{ toFun := fun c j => ⟨_, hlt c j⟩
            invFun := fun c i => ⟨c (σ i), lt_of_lt_of_eq (c (σ i)).2 (hσ i)⟩
            left_inv := fun c => funext fun i => Fin.ext ?_
            right_inv := fun c => funext fun j => Fin.ext ?_ }, fun c j x => ?_⟩
  · exact σ.injective.extend_apply (fun i => (c i : ℕ)) 0 i
  · show Function.extend σ (fun i => (c (σ i) : ℕ)) 0 j = c j
    by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      exact σ.injective.extend_apply _ _ i
    · rw [Function.extend_apply' _ _ _ hj]
      have := lt_of_lt_of_eq (c j).2 (hne fun i hi => hj ⟨i, hi⟩)
      simp
      omega
  · show _ = Function.extend σ (fun i => (c i : ℕ)) 0 j + x
    by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      have h1 : (((DeltaN.axes.{u} σ).obj (DeltaN.corolla n)).shape (σ i)).len = 1 :=
        DeltaN.len_axes_obj_apply σ (DeltaN.corolla n) i
      rw [σ.injective.extend_apply]
      refine (DeltaN.val_axes_map_apply σ i _ x ⟨x, by
        change (x : ℕ) < 2
        omega⟩ rfl).trans ?_
      have : ∀ y : Fin 2, ((SimplexCategory.mkOfSucc (c i)).toOrderHom y : ℕ) = c i + y := by
        intro y
        fin_cases y <;> rfl
      exact this _
    · rw [Function.extend_apply' _ _ _ hj,
        DeltaN.val_axes_map_of_forall_ne σ (fun i hi => hj ⟨i, hi⟩)]
      simp

/-- The inclusion of the axes `σ` followed by that of the axes `τ` is that of `τ ∘ σ`. -/
theorem axes_comp (σ : Fin n ↪ Fin N) (τ : Fin N ↪ Fin M) :
    DeltaN.axes.{u} σ ⋙ DeltaN.axes τ = DeltaN.axes (σ.trans τ) := by
  have out : ∀ {j : Fin M}, (¬ ∃ i, (σ.trans τ) i = j) →
      ∀ {k : Fin N}, τ k = j → ∀ i, σ i ≠ k := fun hj _ hk i hi =>
    hj ⟨i, by rw [Function.Embedding.trans_apply, hi, hk]⟩
  refine functor_ext_of_val (fun X => congrArg DeltaN.of (funext fun j => SimplexCategory.ext ?_))
    fun {X Y} f j x x' hx => ?_
  · by_cases hj : ∃ i, (σ.trans τ) i = j
    · obtain ⟨i, rfl⟩ := hj
      exact ((DeltaN.len_axes_obj_apply τ ((DeltaN.axes.{u} σ).obj X) (σ i)).trans
        (DeltaN.len_axes_obj_apply σ X i)).trans
        (DeltaN.len_axes_obj_apply (σ.trans τ) X i).symm
    · refine Eq.trans ?_ (DeltaN.len_axes_obj_of_forall_ne (σ.trans τ) X
        fun i hi => hj ⟨i, hi⟩).symm
      by_cases hk : ∃ k, τ k = j
      · obtain ⟨k, rfl⟩ := hk
        exact (DeltaN.len_axes_obj_apply τ _ k).trans
          (DeltaN.len_axes_obj_of_forall_ne σ X (out hj rfl))
      · exact DeltaN.len_axes_obj_of_forall_ne τ ((DeltaN.axes.{u} σ).obj X)
          fun k h => hk ⟨k, h⟩
  · by_cases hj : ∃ i, (σ.trans τ) i = j
    · obtain ⟨i, rfl⟩ := hj
      have l1 := DeltaN.len_axes_obj_apply τ ((DeltaN.axes.{u} σ).obj X) (σ i)
      have l2 := DeltaN.len_axes_obj_apply σ X i
      refine (DeltaN.val_axes_map_apply τ (σ i) _ x ⟨x, by
        have := x.2
        simp only [Functor.comp_obj, Function.Embedding.trans_apply] at this ⊢
        omega⟩ rfl).trans ?_
      refine (DeltaN.val_axes_map_apply σ i f _ ⟨x, by
        have := x.2
        simp only [Functor.comp_obj, Function.Embedding.trans_apply] at this ⊢
        omega⟩ rfl).trans ?_
      exact (DeltaN.val_axes_map_apply (σ.trans τ) i f x' ⟨x, by
        have := x.2
        simp only [Functor.comp_obj, Function.Embedding.trans_apply] at this ⊢
        omega⟩ hx.symm).symm
    · rw [DeltaN.val_axes_map_of_forall_ne (σ.trans τ) (fun i hi => hj ⟨i, hi⟩) f x', ← hx]
      by_cases hk : ∃ k, τ k = j
      · obtain ⟨k, rfl⟩ := hk
        have l1 := DeltaN.len_axes_obj_apply τ ((DeltaN.axes.{u} σ).obj X) k
        refine (DeltaN.val_axes_map_apply τ k _ x ⟨x, by
          have := x.2
          simp only [Functor.comp_obj] at this ⊢
          omega⟩ rfl).trans ?_
        exact DeltaN.val_axes_map_of_forall_ne σ (out hj rfl) f _
      · exact DeltaN.val_axes_map_of_forall_ne τ (fun k h => hk ⟨k, h⟩) _ x

/-- A restriction of a restriction is a restriction. -/
theorem isDeltaRestriction_comp {σ : Fin n ↪ Fin N} {τ : Fin N ↪ Fin M}
    {p'' : C'' ⟶ NDelta.{u} M} {p' : C' ⟶ NDelta.{u} N} {p : C ⟶ NDelta.{u} n}
    (h' : IsDeltaRestriction τ p'' p') (h : IsDeltaRestriction σ p' p) :
    IsDeltaRestriction (σ.trans τ) p'' p := by
  obtain ⟨t', sq'⟩ := h'
  obtain ⟨t, sq⟩ := h
  refine ⟨t ≫ t', ?_⟩
  have e : NDelta.axes.{u} σ ≫ NDelta.axes τ = NDelta.axes (σ.trans τ) := by
    unfold NDelta.axes
    rw [← axes_comp]
    rfl
  rw [← e]
  exact sq.paste_horiz sq'

end FoundationalLemmas.GoodDelta
