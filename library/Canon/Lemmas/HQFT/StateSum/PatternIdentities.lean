/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.MoveIdentities
import Canon.Lemmas.StateSum.Graded.PatternFlip

/-!
# The five-vertex identities of the representatives of a graded category

The representatives of a spherical fusion graded category satisfy the identity of every pattern
of a simplex on five vertices: the sum of one to four of its facets is that of the others, a side
with an inner vertex being divided by the dimension of the neutral component
(`HQFT.StateSum.Reps.isPatternIdentity`).
-/

open CategoryTheory MonoidalCategory TensorCat Finset

universe w w' v₁ u₁

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- The labels of one degree. -/
def Reps.labelsOfDegree (g : G) : Finset R.Label :=
  Finset.univ.map (Function.Embedding.sigmaMk (β := fun g => Fin (R.n g)) g)

/-- A label lies in the set of its degree only. -/
theorem Reps.mem_labelsOfDegree {g : G} {j : R.Label} : j ∈ R.labelsOfDegree g ↔ j.1 = g := by
  simp only [Reps.labelsOfDegree, mem_map, mem_univ, true_and, Function.Embedding.sigmaMk_apply]
  exact ⟨fun ⟨i, h⟩ => h ▸ rfl, fun h => by subst h; exact ⟨j.2, rfl⟩⟩

variable {F : Finset G} {N : ℕ}
  (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)

/-- The weight of a facet of the model is that of the representatives. -/
theorem Reps.facetWeight_model (σ : Bool) (p : Fin 5) (l : Fin 5 × Fin 5 → R.FinLabel F)
    (r : Fin 5 × Fin 5 → Fin N) :
    _root_.StateSum.facetWeight (R.model hN).gp (R.model hN).gn σ p l r =
      _root_.StateSum.facetWeight R.gp R.gn σ p (R.incl F ∘ l) (fun x => (r x : ℕ)) := by
  unfold _root_.StateSum.facetWeight
  dsimp only [Function.comp_apply]
  split_ifs
  · exact R.model_gp hN _ _ _ _ _ _ _ _ _ _
  · exact R.model_gn hN _ _ _ _ _ _ _ _ _ _

/-- A facet weight vanishes when an inner triangle has a state beyond the rank. -/
theorem Reps.prod_facetWeight_eq_zero {P : Finset (Fin 5)} {σ : Bool}
    {L : Fin 5 × Fin 5 → R.Label} {r : Fin 5 × Fin 5 → ℕ} {x : Fin 5 × Fin 5}
    (hx : x ∈ _root_.StateSum.sideTriangles P)
    (hr : R.rank (L (_root_.StateSum.triangleVertex x 1, _root_.StateSum.triangleVertex x 2))
      (L (_root_.StateSum.triangleVertex x 0, _root_.StateSum.triangleVertex x 2))
      (L (_root_.StateSum.triangleVertex x 0, _root_.StateSum.triangleVertex x 1)) ≤ r x) :
    ∏ p ∈ P, _root_.StateSum.facetWeight R.gp R.gn σ p L r = 0 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨-, hlt, ha, -⟩ := mem_filter.1 hx
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (show b ≠ a from (ne_of_gt hlt))
  dsimp only at hlt ha
  have hxi : (a, b) = (min a (a.succAbove i), max a (a.succAbove i)) := by
    rw [hi, min_eq_left hlt.le, max_eq_right hlt.le]
  rw [hxi] at hr
  simp only [_root_.StateSum.triangleVertex_pair] at hr
  refine prod_eq_zero ha ?_
  unfold _root_.StateSum.facetWeight
  dsimp only
  split_ifs
  · refine R.gp_eq_zero_of_rank_le ?_
    fin_cases i
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr hr))
  · refine R.gn_eq_zero_of_rank_le ?_
    fin_cases i
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr hr))

/-- The sum of a side for the representatives is that of their model, when the degrees of the
inner edges lie in the finite set. -/
theorem Reps.sideSum_eq_model [DecidableEq G] (P : Finset (Fin 5)) (σ : Bool) (c : k)
    (g : Fin 5 → Fin 5 → G) (ℓ : Fin 5 × Fin 5 → R.FinLabel F) (s : Fin 5 × Fin 5 → Fin N)
    (hg : ∀ x ∈ _root_.StateSum.sideEdges P, g x.1 x.2 ∈ F) :
    _root_.StateSum.sideSum R.gp R.gn R.labelsOfDegree
        (fun a b e => range (R.rank a b e)) R.weight c σ g P (R.incl F ∘ ℓ)
        (fun x => (s x : ℕ)) =
      _root_.StateSum.sideSum (R.model hN).gp (R.model hN).gn
        (fun h => univ.filter fun j : R.FinLabel F => (R.incl F j).1 = h)
        (fun _ _ _ => univ) (fun j => R.weight (R.incl F j)) c σ g P ℓ s := by
  classical
  unfold _root_.StateSum.sideSum
  congr 1
  symm
  refine sum_bij (fun l _ => R.incl F ∘ l) (fun l hl => ?_)
    (fun l _ l' _ h => (R.incl_injective F).comp_left h) (fun L hL => ?_) fun l hl => ?_
  · rw [Fintype.mem_piFinset] at hl ⊢
    intro x
    have h := hl x
    by_cases hx : x ∈ _root_.StateSum.sideEdges P
    · rw [if_pos hx, mem_filter] at h
      rw [if_pos hx, R.mem_labelsOfDegree]
      exact h.2
    · rw [if_neg hx, mem_singleton] at h
      rw [if_neg hx, mem_singleton]
      exact congrArg (R.incl F) h
  · rw [Fintype.mem_piFinset] at hL
    have hmem : ∀ x, ∃ j : R.FinLabel F, R.incl F j = L x ∧
        (x ∉ _root_.StateSum.sideEdges P → j = ℓ x) := by
      intro x
      have h := hL x
      by_cases hx : x ∈ _root_.StateSum.sideEdges P
      · rw [if_pos hx, R.mem_labelsOfDegree] at h
        obtain ⟨j, hj⟩ := R.exists_incl_eq F (h ▸ hg x hx : (L x).1 ∈ F)
        exact ⟨j, hj, fun h' => absurd hx h'⟩
      · rw [if_neg hx, mem_singleton] at h
        exact ⟨ℓ x, h.symm, fun _ => rfl⟩
    choose j hj hj' using hmem
    refine ⟨j, Fintype.mem_piFinset.2 fun x => ?_, funext hj⟩
    by_cases hx : x ∈ _root_.StateSum.sideEdges P
    · rw [if_pos hx, mem_filter]
      have h := hL x
      rw [if_pos hx, R.mem_labelsOfDegree] at h
      exact ⟨mem_univ _, by rw [hj x]; exact h⟩
    · rw [if_neg hx, mem_singleton]
      exact hj' x hx
  -- the states of the inner triangles
  simp only [Function.comp_apply]
  congr 1
  set T := _root_.StateSum.sideTriangles P
  set rk : Fin 5 × Fin 5 → ℕ := fun x =>
    R.rank (R.incl F (l (_root_.StateSum.triangleVertex x 1, _root_.StateSum.triangleVertex x 2)))
      (R.incl F (l (_root_.StateSum.triangleVertex x 0, _root_.StateSum.triangleVertex x 2)))
      (R.incl F (l (_root_.StateSum.triangleVertex x 0, _root_.StateSum.triangleVertex x 1)))
  calc ∑ r ∈ Fintype.piFinset (fun x => if x ∈ T then univ else {s x}),
        ∏ p ∈ P, _root_.StateSum.facetWeight (R.model hN).gp (R.model hN).gn σ p l r
      = ∑ r ∈ Fintype.piFinset (fun x => if x ∈ T then range N else {(s x : ℕ)}),
          ∏ p ∈ P, _root_.StateSum.facetWeight R.gp R.gn σ p (R.incl F ∘ l) r := by
        refine sum_bij (fun r _ x => (r x : ℕ)) (fun r hr => ?_)
          (fun r _ r' _ h => funext fun x => Fin.ext (congrFun h x)) (fun r hr => ?_)
          fun r _ => Finset.prod_congr rfl fun p _ => R.facetWeight_model hN σ p l r
        · rw [Fintype.mem_piFinset] at hr ⊢
          intro x
          have h := hr x
          by_cases hx : x ∈ T
          · rw [if_pos hx]
            exact mem_range.2 (r x).isLt
          · rw [if_neg hx, mem_singleton] at h
            rw [if_neg hx, mem_singleton, h]
        · rw [Fintype.mem_piFinset] at hr
          have hlt : ∀ x, r x < N := fun x => by
            have h := hr x
            by_cases hx : x ∈ T
            · rw [if_pos hx] at h
              exact mem_range.1 h
            · rw [if_neg hx, mem_singleton] at h
              exact h ▸ (s x).isLt
          refine ⟨fun x => ⟨r x, hlt x⟩, Fintype.mem_piFinset.2 fun x => ?_, rfl⟩
          have h := hr x
          by_cases hx : x ∈ T
          · simp [hx]
          · rw [if_neg hx, mem_singleton] at h
            simp [hx, h]
    _ = ∑ r ∈ Fintype.piFinset (fun x => if x ∈ T then range (rk x) else {(s x : ℕ)}),
          ∏ p ∈ P, _root_.StateSum.facetWeight R.gp R.gn σ p (R.incl F ∘ l) r := by
        symm
        refine sum_subset (Fintype.piFinset_subset _ _ fun x => ?_) fun r hr hr' => ?_
        · by_cases hx : x ∈ T
          · rw [if_pos hx, if_pos hx]
            exact range_mono (hN _ _ _)
          · rw [if_neg hx, if_neg hx]
        · simp only [Fintype.mem_piFinset, not_forall] at hr'
          obtain ⟨x, hx⟩ := hr'
          have h := Fintype.mem_piFinset.1 hr x
          by_cases hxT : x ∈ T
          · rw [if_pos hxT, mem_range, not_lt] at hx
            exact R.prod_facetWeight_eq_zero hxT hx
          · rw [if_neg hxT] at h hx
            exact absurd h hx
    _ = _ := rfl

omit hN in
/-- Degrees that multiply along the increasing triples of five vertices extend to flat degrees of
all pairs of numbers. -/
theorem exists_flat_degrees (g : Fin 5 → Fin 5 → G)
    (hg : ∀ a b e, a < b → b < e → g a e = g b e * g a b) :
    ∃ H : ℕ → ℕ → G, (∀ a b : Fin 5, a < b → H a b = g a b) ∧
      ∀ a b e, H a e = H b e * H a b := by
  let pot : ℕ → G := fun n => if h : 0 < n ∧ n < 5 then g 0 ⟨n, h.2⟩ else 1
  refine ⟨fun a b => pot b * (pot a)⁻¹, fun a b hab => ?_, fun a b e => by simp [mul_assoc]⟩
  have hb : 0 < (b : ℕ) ∧ (b : ℕ) < 5 :=
    ⟨lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hab), b.isLt⟩
  simp only [pot, dif_pos hb]
  by_cases ha : 0 < (a : ℕ)
  · rw [dif_pos ⟨ha, a.isLt⟩, mul_inv_eq_iff_eq_mul]
    exact hg 0 a b (Fin.lt_def.2 ha) hab
  · obtain rfl : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero (not_lt.1 ha))
    simp

omit hN in
/-- The side of a pattern with the signs of the standard orientation and the opposite side have
one sum. -/
theorem Reps.sideSum_false_eq_sideSum_true (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {A : Finset (Fin 5)} (hA : A.Nonempty)
    (hA' : Aᶜ.Nonempty) (g : Fin 5 → Fin 5 → G) (ℓ : Fin 5 × Fin 5 → R.Label)
    (s : Fin 5 × Fin 5 → ℕ) (hg : ∀ a b e, a < b → b < e → g a e = g b e * g a b)
    (hℓ : ∀ a b, a < b → ℓ (a, b) ∈ R.labelsOfDegree (g a b)) :
    _root_.StateSum.sideSum R.gp R.gn R.labelsOfDegree (fun a b e => range (R.rank a b e))
        R.weight (PivotalCategoryB.categoryDim k (R.S 1)) false g A ℓ s =
      _root_.StateSum.sideSum R.gp R.gn R.labelsOfDegree (fun a b e => range (R.rank a b e))
        R.weight (PivotalCategoryB.categoryDim k (R.S 1)) true g Aᶜ ℓ s := by
  classical
  obtain ⟨H, hH, hflat⟩ := exists_flat_degrees g hg
  let S : Finset G := (univ.image fun x : Fin 5 × Fin 5 => H x.1 x.2) ∪
    univ.image fun x => (ℓ x).1
  let F : Finset G := insert 1 (S ∪ S.image (·⁻¹))
  have hSF : ∀ a ∈ S, a ∈ F := fun a ha => mem_insert_of_mem (mem_union_left _ ha)
  have hFinv : ∀ a ∈ F, a⁻¹ ∈ F := by
    intro a ha
    simp only [F, mem_insert, mem_union, mem_image] at ha ⊢
    rcases ha with rfl | ha | ⟨b, hb, rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inl (by rwa [inv_inv]))
  choose ℓ' hℓ' using fun x => R.exists_incl_eq F (j := ℓ x)
    (hSF _ (mem_union_right _ (mem_image_of_mem _ (mem_univ x))))
  obtain ⟨N₀, hN₀⟩ := R.exists_rank_le F
  let N := N₀ + univ.sup (fun x => s x + 1)
  have hN : ∀ a b e : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F e) ≤ N :=
    fun a b e => (hN₀ a b e).trans (Nat.le_add_right _ _)
  have hs : ∀ x, s x < N := fun x =>
    lt_of_lt_of_le (Nat.lt_succ_self _) ((le_sup (f := fun x => s x + 1) (mem_univ x)).trans
      (Nat.le_add_left _ _))
  let s' : Fin 5 × Fin 5 → Fin N := fun x => ⟨s x, hs x⟩
  obtain ⟨D, hD⟩ := R.exists_swapData hN hFinv
  have hgF : ∀ (B : Finset (Fin 5)), ∀ x ∈ _root_.StateSum.sideEdges B, g x.1 x.2 ∈ F :=
    fun B x hx => hH x.1 x.2 (mem_filter.1 hx).2.1 ▸
      hSF _ (mem_union_left _ (mem_image_of_mem (fun x : Fin 5 × Fin 5 => H x.1 x.2) (mem_univ x)))
  rw [show ℓ = R.incl F ∘ ℓ' from (funext hℓ').symm,
    show s = fun x => ((s' x : Fin N) : ℕ) from rfl, R.sideSum_eq_model hN A false _ g ℓ' s'
    (hgF A), R.sideSum_eq_model hN Aᶜ true _ g ℓ' s' (hgF Aᶜ)]
  -- the weights of the edges
  obtain ⟨de, hde⟩ : ∃ de : ℕ → ℕ → R.FinLabel F → k, ∀ (x : Fin 5 × Fin 5) j, de x.1 x.2 j =
      if x ∈ _root_.StateSum.sideEdges A ∨ x ∈ _root_.StateSum.sideEdges Aᶜ then
        (if j ∈ univ.filter (fun j : R.FinLabel F => (R.incl F j).1 = g x.1 x.2) then
          R.weight (R.incl F j) else 0)
      else if j = ℓ' x then 1 else 0 := by
    refine ⟨fun a b j => if h : a < 5 ∧ b < 5 then
      (fun x : Fin 5 × Fin 5 =>
        if x ∈ _root_.StateSum.sideEdges A ∨ x ∈ _root_.StateSum.sideEdges Aᶜ then
          (if j ∈ univ.filter (fun j : R.FinLabel F => (R.incl F j).1 = g x.1 x.2) then
            R.weight (R.incl F j) else 0)
        else if j = ℓ' x then 1 else 0) (⟨a, h.1⟩, ⟨b, h.2⟩) else 0, fun x j => ?_⟩
    beta_reduce
    rw [dif_pos (And.intro x.1.isLt x.2.isLt)]
  refine _root_.StateSum.LabelModel.sideSum_eq_sideSum_compl D
    (fun j => R.incl_injective F (by rw [hD, hD, R.star_star])) hA hA' _ _ hc g ℓ' s' (de := de)
    (fun x _ j => hde x j)
    (R.hasMoveIdentities hN hγ hD (mem_insert_self _ _) (H := H)
      (fun a _ b _ e _ => hflat a b e) (fun a ha b hb _ => ?_) (fun a ha b hb hab j hj => ?_)
      fun a ha b hb hab hst j => ?_)
  · rw [_root_.StateSum.vertexSet_union_compl, mem_range] at ha hb
    exact hSF _ (mem_union_left _ (mem_image.2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), mem_univ _, rfl⟩))
  · rw [_root_.StateSum.vertexSet_union_compl, mem_range] at ha hb
    rw [show H a b = g ⟨a, ha⟩ ⟨b, hb⟩ from hH ⟨a, ha⟩ ⟨b, hb⟩ hab]
    rw [hde (⟨a, ha⟩, ⟨b, hb⟩) j] at hj
    split_ifs at hj with hin hcol hout
    · simp only [mem_filter, mem_univ, true_and] at hcol
      exact hcol
    · exact absurd rfl hj
    · subst hout
      rw [hℓ']
      exact R.mem_labelsOfDegree.1 (hℓ ⟨a, ha⟩ ⟨b, hb⟩ hab)
    · exact absurd rfl hj
  · rw [_root_.StateSum.vertexSet_union_compl, mem_range] at ha hb
    rw [show H a b = g ⟨a, ha⟩ ⟨b, hb⟩ from hH ⟨a, ha⟩ ⟨b, hb⟩ hab]
    have hin : ((⟨a, ha⟩ : Fin 5), (⟨b, hb⟩ : Fin 5)) ∈ _root_.StateSum.sideEdges A ∨
        ((⟨a, ha⟩ : Fin 5), (⟨b, hb⟩ : Fin 5)) ∈ _root_.StateSum.sideEdges Aᶜ := by
      have hmap : ({a, b} : Finset ℕ) =
          ({⟨a, ha⟩, ⟨b, hb⟩} : Finset (Fin 5)).map Fin.valEmbedding := by simp
      rw [hmap] at hst
      rcases hst with h | h
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, hab, Finset.map_subset_map.1 h⟩)
      · exact Or.inr (mem_filter.2
          ⟨mem_univ _, hab, by rw [compl_compl]; exact Finset.map_subset_map.1 h⟩)
    rw [hde (⟨a, ha⟩, ⟨b, hb⟩) j, if_pos hin]
    simp only [mem_filter, mem_univ, true_and]

omit hN in
/-- **The identity of a pattern for the representatives**: a side of one to four facets and
the side of the others have one sum, the constant of an inner vertex being the dimension of the
neutral component. -/
theorem Reps.isPatternIdentity (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {P : Finset (Fin 5)} (hP : P.Nonempty)
    (hP' : Pᶜ.Nonempty) :
    _root_.StateSum.IsPatternIdentity R.gp R.gn R.labelsOfDegree
      (fun a b e => range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1)) P := by
  intro σ g ℓ s hg hℓ
  cases σ
  · exact R.sideSum_false_eq_sideSum_true hγ hc hP hP' g ℓ s hg hℓ
  · have h := R.sideSum_false_eq_sideSum_true hγ hc hP' (by rwa [compl_compl]) g ℓ s hg hℓ
    rw [compl_compl] at h
    exact h.symm

end HQFT.StateSum
