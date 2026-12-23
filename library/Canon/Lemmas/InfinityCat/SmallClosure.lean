import Canon.Lemmas.InfinityCat.SmallModelSubcomplex
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered

/-!
# Small simplicial subsets closed under operations on diagrams with fewer than `κ` cells

For a regular cardinal `κ`, an operation that assigns a small simplicial subset to each
simplicial subset with fewer than `κ` nondegenerate simplices has a small closed one above every
small simplicial subset: apply it `κ` times.  A simplicial subset of the union with fewer than
`κ` nondegenerate simplices lies in a stage.

## Main results

* `InfinityCat.exists_closed_of_hasCardinalLT`: the small closed simplicial subset.
* `InfinityCat.small_obj_of_hasCardinalLT`: fewer than `κ` nondegenerate simplices give small
  sets of simplices.
* `InfinityCat.hasCardinalLT_nonDegenerate_range`: the image of a simplicial set with fewer than
  `κ` nondegenerate simplices has fewer than `κ` of them.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A finite simplicial set has fewer than `κ` nondegenerate simplices. -/
theorem hasCardinalLT_nonDegenerate_of_finite {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    [X.Finite] : HasCardinalLT (Σ n, X.nonDegenerate n) κ :=
  have : _root_.Finite (Σ n, X.nonDegenerate n) :=
    Finite.of_surjective (fun s : X.N => (⟨s.dim, s.simplex, s.nonDegenerate⟩ :
      Σ n, X.nonDegenerate n)) fun ⟨_, x, hx⟩ => ⟨N.mk x hx, rfl⟩
  hasCardinalLT_of_finite _ κ hκ.aleph0_le

/-- A simplicial set with fewer than `κ` nondegenerate simplices has small sets of simplices. -/
theorem small_obj_of_hasCardinalLT {κ : Cardinal.{w}}
    (h : HasCardinalLT (Σ n, X.nonDegenerate n) κ) (d : SimplexCategoryᵒᵖ) :
    Small.{w} (X.obj d) := by
  obtain ⟨⟨n⟩⟩ := d
  have := h.small
  have : ∀ m : ℕ, Small.{w} (⦋n⦌ ⟶ ⦋m⦌) := fun m => Countable.toSmall _
  refine small_of_surjective
    (f := fun t : Σ s : Σ m, X.nonDegenerate m, (⦋n⦌ ⟶ ⦋s.1⦌) => X.map t.2.op t.1.2.1) fun x => ?_
  obtain ⟨m, φ, -, y, rfl⟩ := X.exists_nonDegenerate (n := n) x
  exact ⟨⟨⟨m, y⟩, φ⟩, rfl⟩

/-- The image of a simplicial set with fewer than `κ` nondegenerate simplices has fewer than `κ`
nondegenerate simplices. -/
theorem hasCardinalLT_nonDegenerate_range {κ : Cardinal.{w}} (f : Y ⟶ X)
    (hY : HasCardinalLT (Σ n, Y.nonDegenerate n) κ) :
    HasCardinalLT (Σ n, (Subcomplex.range f : SSet.{u}).nonDegenerate n) κ := by
  have key : ∀ s : Σ n, (Subcomplex.range f : SSet.{u}).nonDegenerate n,
      ∃ t : Σ n, Y.nonDegenerate n, t.1 = s.1 ∧ f.app _ t.2.1 ≍ s.2.1.1 := by
    rintro ⟨n, ⟨x, y, rfl⟩, hx⟩
    refine ⟨⟨n, y, fun hy => ?_⟩, rfl, HEq.rfl⟩
    exact hx (degenerate_app_apply hy (Subcomplex.toRange f))
  choose t ht₁ ht₂ using key
  refine hY.of_injective t fun s s' h => ?_
  obtain ⟨n, x⟩ := s
  obtain ⟨n', x'⟩ := s'
  obtain rfl : n = n' := (ht₁ _).symm.trans ((congrArg Sigma.fst h).trans (ht₁ _))
  have h' := ht₂ ⟨n, x'⟩
  rw [← h] at h'
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext (eq_of_heq ((ht₂ _).symm.trans h')))))

/-- A small simplicial subset is contained in a small one closed under a given operation on the
simplicial subsets with fewer than `κ` nondegenerate simplices. -/
theorem exists_closed_of_hasCardinalLT {κ : Cardinal.{w}} (hκ : κ.IsRegular) (J₀ : X.Subcomplex)
    (h₀ : ∀ d, Small.{w} (J₀.obj d)) (Φ : X.Subcomplex → X.Subcomplex)
    (hΦ : ∀ B : X.Subcomplex, HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ →
      ∀ d, Small.{w} ((Φ B).obj d)) :
    ∃ J : X.Subcomplex, J₀ ≤ J ∧ (∀ d, Small.{w} (J.obj d)) ∧
      ∀ B : X.Subcomplex, B ≤ J → HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ →
        Φ B ≤ J := by
  let Q (K : X.Subcomplex) := {B : X.Subcomplex //
    B ≤ K ∧ HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ}
  let step (K : X.Subcomplex) : X.Subcomplex := K ⊔ ⨆ B : Q K, Φ B.1
  have hstep : ∀ K : X.Subcomplex, (∀ d, Small.{w} (K.obj d)) →
      ∀ d, Small.{w} ((step K).obj d) := fun K hK d => by
    have := fun n : ℕ => hK (op ⦋n⦌)
    have : Small.{w} (Q K) := small_of_injective
      (f := fun B : Q K => {s : Σ n : ℕ, K.obj (op ⦋n⦌) | s.2.1 ∈ B.1.obj (op ⦋s.1⦌)})
      fun B B' h => Subtype.ext (Subfunctor.ext (funext fun ⟨⟨n⟩⟩ => Set.ext fun x =>
        ⟨fun hx => (Set.ext_iff.1 h ⟨n, x, B.2.1 _ hx⟩).1 hx,
          fun hx => (Set.ext_iff.1 h ⟨n, x, B'.2.1 _ hx⟩).2 hx⟩))
    have := hK d
    have := small_iSup_obj.{w} (fun B : Q K => Φ B.1) (fun B d => hΦ B.1 B.2.2 d) d
    exact small_union _ _
  let ι := κ.ord.ToType
  let stage : ι → X.Subcomplex := wellFounded_lt.fix fun i S =>
    J₀ ⊔ ⨆ j : Set.Iio i, step (S j.1 j.2)
  have hfix : ∀ i, stage i = J₀ ⊔ ⨆ j : Set.Iio i, step (stage j.1) := fun i =>
    wellFounded_lt.fix_eq _ i
  have hsmall : ∀ i d, Small.{w} ((stage i).obj d) := fun i =>
    wellFounded_lt.induction (C := fun i => ∀ d, Small.{w} ((stage i).obj d)) i fun i ih d => by
      rw [hfix]
      have := h₀ d
      have := small_iSup_obj.{w} (fun j : Set.Iio i => step (stage j.1))
        (fun j => hstep _ (ih j.1 j.2)) d
      exact small_union _ _
  refine ⟨J₀ ⊔ ⨆ i, step (stage i), le_sup_left, fun d => ?_, fun B hB hBκ => ?_⟩
  · have := h₀ d
    have := small_iSup_obj.{w} (fun i => step (stage i)) (fun i => hstep _ (hsmall i)) d
    exact small_union _ _
  have := Fact.mk hκ
  have := Cardinal.noMaxOrder hκ.aleph0_le
  have : Nonempty ι := Ordinal.nonempty_toType_iff.2 fun h => hκ.pos.ne' (Cardinal.ord_eq_zero.1 h)
  have hmem : ∀ s : Σ n, (B : SSet.{u}).nonDegenerate n,
      ∃ i : ι, s.2.1.1 ∈ (J₀ ⊔ step (stage i)).obj (op ⦋s.1⦌) := fun s => by
    have h := hB _ s.2.1.2
    obtain h | h := h
    · exact ⟨Classical.arbitrary ι, Or.inl h⟩
    · rw [Subfunctor.iSup_obj] at h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      exact ⟨i, Or.inr hi⟩
  choose i hi using hmem
  let m := IsCardinalFiltered.max i hBκ
  obtain ⟨l, hl⟩ := exists_gt m
  have hBl : B ≤ stage l := by
    rw [Subcomplex.le_iff_contains_nonDegenerate]
    intro n x hx
    let s : Σ n, (B : SSet.{u}).nonDegenerate n :=
      ⟨n, ⟨x.1, hx⟩, (Subcomplex.mem_nonDegenerate_iff B _).2 x.2⟩
    rw [hfix]
    obtain h | h := hi s
    · exact Or.inl h
    · refine Or.inr ?_
      rw [Subfunctor.iSup_obj]
      exact Set.mem_iUnion.2 ⟨⟨i s, ((leOfHom (IsCardinalFiltered.toMax i hBκ s)).trans_lt hl)⟩, h⟩
  exact le_sup_of_le_right (le_iSup_of_le l (le_sup_of_le_right
    (le_iSup (fun B : Q (stage l) => Φ B.1) ⟨B, hBl, hBκ⟩)))

end InfinityCat
