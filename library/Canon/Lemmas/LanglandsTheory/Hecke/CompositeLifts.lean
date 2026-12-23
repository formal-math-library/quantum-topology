import Canon.Lemmas.InfinityCat.LocallyCoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate

/-!
# CoCartesian edges from composites with one given edge

Let `p : X ⟶ S` be an inner fibration and `L` a class of edges that fill horns over their images,
with enough lifts of edges of `S`.  An edge `e` of `L` is coCartesian as soon as the composites of
`e` with edges of `L` lie in `L`; nothing is asked of composites of other edges.

A horn on `e` is filled as in `InfinityCat.isCoCartesianEdge_of_locally`, but the edge of `L` is
always pushed out at the last place where the base simplex moves.  Then the horns that start at the
pushed edge lie over its image, and the first edge changes only once, to a composite with `e`.

Over the nerve of a category it follows that `p` is a coCartesian fibration if composites are
asked for the edges over a class of arrows that generates all arrows.

## Main results

* `LanglandsTheory.CompositeLifts.isCoCartesianEdge_of_comp`: the criterion for one edge.
* `LanglandsTheory.CompositeLifts.isCoCartesianFibration_of_generators`: the criterion over a
  generating class of arrows.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

namespace LanglandsTheory.CompositeLifts

open InfinityCat InfinityCat.LocallyCoCartesian InfinityCat.CoCartesianCancel
  InfinityCat.InsertedVertex SSet.stdSimplex

variable {X S : SSet.{u}} {p : X ⟶ S} {L : X _⦋1⦌ → Prop}

/-- A base simplex that is constant after the first vertex is the image of the first edge,
collapsed. -/
theorem map_comp_eq_collapse {n d : ℕ} (φ : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋d⦌)
    (hconst : ∀ k : Fin (n + 3), k ≠ 0 → φ.toOrderHom k = φ.toOrderHom 1)
    (τ : (Δ[d] : SSet.{u}) ⟶ S) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (hσ₀ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.map φ ≫ τ) :
    stdSimplex.map φ ≫ τ = stdSimplex.map (collapseFirst n) ≫
      SSet.yonedaEquiv.symm (p.app _ (σ₀.app _ (hornInitialEdge n))) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  rw [h]
  have : SSet.yonedaEquiv.symm ((Λ[n + 2, 0].ι ≫ stdSimplex.map φ ≫ τ).app _
      (hornInitialEdge n)) = SSet.yonedaEquiv.symm ((stdSimplex.map φ).app _
        (hornInitialEdge.{u} n).1) ≫ τ := by
    rw [yonedaEquiv_symm_comp]
    rfl
  rw [this, ← Category.assoc]
  congr 1
  ext j y
  refine stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
  show φ.toOrderHom (asOrderHom y k) = φ.toOrderHom
    (![0, 1] (if asOrderHom y k = 0 then (0 : Fin 2) else 1))
  split_ifs with h0
  · rw [h0]; rfl
  · exact hconst _ h0

variable {n d : ℕ} (i : Fin (n + 3)) (hi : 2 ≤ i.val)

include hi in
/-- The faces on the pushed edge and some other vertices are filled by inner horns and by horns
over the image of that edge, if the base is constant from the pushed vertex on. -/
theorem exists_extend_tail (hp : InnerFibration p) (θ : (⦋n + 3⦌ : SimplexCategory) ⟶ ⦋d⦌)
    (hθ : ∀ k, newVertex i ≤ k → θ.toOrderHom k = θ.toOrderHom (newVertex i))
    (τ : (Δ[d] : SSet.{u}) ⟶ S) (t : X _⦋2⦌) (hfill : FillsHornsOverEdge p (X.δ 0 t))
    (φ : (facesIn.{u} (given i hi) : SSet.{u}) ⟶ X)
    (ht : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
      φ.app j ⟨(faceMap.{u} (triangle i hi)).app j y, hy⟩ = (SSet.yonedaEquiv.symm t).app j y)
    (w : φ ≫ p = (facesIn (given i hi)).ι ≫ stdSimplex.map θ ≫ τ) :
    ∃ ψ : (facesIn.{u} (given i hi ⊔
        stars {srcVertex i, newVertex i} (partTail (srcVertex i) (newVertex i))) : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ ψ = φ ∧
        ψ ≫ p = (facesIn (given i hi ⊔ stars {srcVertex i, newVertex i}
          (partTail (srcVertex i) (newVertex i)))).ι ≫ stdSimplex.map θ ≫ τ := by
  have hab : srcVertex i < newVertex i := srcVertex_lt_newVertex i hi
  refine exists_extend_stars (p := p) (given i hi) _ (srcVertex i) (Finset.mem_insert_self _ _)
    (partTail _ _) (isLowerSet_partTail _ _) (fun Q hQ => disjoint_partTail hQ) ?_ ?_ φ _ w ?_
  · intro Q hQ f hf hfa
    obtain rfl : f = newVertex i := by simpa [hfa] using hf
    exact Or.inl (erase_mem_hornWithout hQ)
  · intro Q hQ hA h
    refine hA (Or.inr ?_)
    rw [image_triangle]
    intro x hx
    by_cases hxa : x = srcVertex i
    · simp [hxa]
    · exact subset_of_mem_given i hi h
        (Finset.mem_erase.2 ⟨hab.ne', by simp⟩) (Finset.mem_erase.2 ⟨hxa, hx⟩)
  · intro Q hQ hA m e i₀ hi₀ he σ hσ hσφ
    by_cases hlow : ∃ q ∈ Q, q < srcVertex i
    · obtain ⟨q, hq, hqa⟩ := hlow
      obtain ⟨h₀, h₁⟩ := inner_index e (i₀ := i₀) (a := q) (b := newVertex i)
        (by rw [he]; exact Finset.mem_union_right _ hq) (by rw [he]; simp)
        (hi₀ ▸ hqa) (hi₀ ▸ hab)
      exact exists_fill_innerFibration i₀ h₀ h₁ σ _ hσ
    · simp only [not_exists, not_and, not_lt] at hlow
      have hmem : ∀ k, e k ∈ ({srcVertex i, newVertex i} : Finset _) ∪ Q := fun k => by
        rw [← he]; simp
      have hge : ∀ k, srcVertex i ≤ e k := fun k => by
        rcases Finset.mem_union.1 (hmem k) with h | h
        · rcases Finset.mem_insert.1 h with h | h
          · exact h.ge
          · exact (Finset.mem_singleton.1 h) ▸ hab.le
        · exact hlow _ h
      obtain rfl : i₀ = 0 :=
        le_antisymm (e.le_iff_le.1 (by rw [hi₀]; exact hge 0)) (Fin.zero_le _)
      obtain ⟨⟨haQ, hbQ⟩, -⟩ := mem_partTail.1 hQ
      obtain ⟨q, hq⟩ : Q.Nonempty := by
        refine Finset.nonempty_iff_ne_empty.2 fun hQ0 => hA (Or.inr ?_)
        rw [image_triangle, hQ0, Finset.union_empty]
        exact Finset.subset_insert _ _
      obtain ⟨m, rfl⟩ : ∃ l, m = l + 2 := by
        refine ⟨m - 2, ?_⟩
        have hcard := congrArg Finset.card he
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint (by simp [Finset.disjoint_left, haQ, hbQ]),
          Finset.card_pair hab.ne] at hcard
        have := Finset.card_pos.2 ⟨q, hq⟩
        omega
      have hafter : ∀ k : Fin (m + 3), k ≠ 0 → newVertex i ≤ e k := fun k hk => by
        have h0k : srcVertex i < e k := hi₀ ▸ e.lt_iff_lt.2 (Fin.pos_iff_ne_zero.2 hk)
        simp only [Fin.lt_def, Fin.le_def, srcVertex, Fin.val_castSucc] at h0k ⊢
        omega
      have he1 : e 1 = newVertex i := by
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (show newVertex i ∈ Finset.univ.image e by
          rw [he]; simp)
        exact le_antisymm (hk ▸ e.le_iff_le.2 (Fin.one_le_of_ne_zero
          (fun h => hab.ne (by rw [← hk, h, hi₀])))) (hafter 1 Fin.zero_lt_one.ne')
      let η : (⦋m + 2⦌ : SimplexCategory) ⟶ ⦋n + 3⦌ := SimplexCategory.Hom.mk e.toOrderHom
      have hη : faceMap.{u} e = stdSimplex.map η := rfl
      have hσ' : σ ≫ p = Λ[m + 2, 0].ι ≫ stdSimplex.map (η ≫ θ) ≫ τ := by
        rw [hσ, hη]
        erw [Functor.map_comp, Category.assoc]
      have hbase := map_comp_eq_collapse (η ≫ θ) (fun k hk => by
        show θ.toOrderHom (e k) = θ.toOrderHom (e 1)
        rw [hθ _ (hafter k hk), hθ _ (hafter 1 Fin.zero_lt_one.ne')]) τ σ hσ'
      have hz : (faceMap.{u} e).app _ (hornInitialEdge.{u} m).1 ∈
          (facesIn.{u} (given i hi)).obj _ := Or.inr fun x hx => by
        rw [image_triangle]
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        rw [asOrderHom_faceMap]
        fin_cases k
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.2 (Or.inl hi₀))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.2 he1))
      have hedge : σ.app _ (hornInitialEdge m) = X.δ 0 t := by
        rw [hσφ _ _ hz, app_edge i hi t φ ht le_rfl φ rfl 0 _ hz hi₀ he1]
      obtain ⟨ρ, hρ, hρp⟩ := hfill m σ (by rw [hσ', hbase, hedge]) hedge
      refine ⟨ρ, hρ, ?_⟩
      rw [hρp, ← hedge, ← hbase, hη]
      erw [Functor.map_comp, Category.assoc]

include hi in
/-- The first edge of the facet without the pushed vertex is the long edge of the triangle if
that vertex is the second, and the first edge of the horn otherwise. -/
theorem app_first_edge (t : X _⦋2⦌) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (φ : (facesIn.{u} (given i hi) : SSet.{u}) ⟶ X)
    (hh : ∀ (j : SimplexCategoryᵒᵖ) (y : (Λ[n + 2, 0] : SSet.{u}).obj j) (hy),
      φ.app j ⟨(stdSimplex.δ.{u} (newVertex i)).app j y.1, hy⟩ = σ₀.app j y)
    (ht : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
      φ.app j ⟨(faceMap.{u} (triangle i hi)).app j y, hy⟩ = (SSet.yonedaEquiv.symm t).app j y) :
    ∃ hz, φ.app _ ⟨(faceMap.{u} (Fin.succAboveOrderEmb (srcVertex i))).app _
        (hornInitialEdge.{u} n).1, hz⟩ =
      if i.val = 2 then X.δ 1 t else σ₀.app _ (hornInitialEdge n) := by
  have ha0 : (srcVertex i).succAbove 0 = 0 :=
    Fin.succAbove_ne_zero_zero (srcVertex_ne_zero i hi)
  by_cases h : i.val = 2
  · have ha : (srcVertex i).succAbove 1 = newVertex i :=
      (Fin.succAbove_of_le_castSucc _ _ (by simp [srcVertex, h])).trans
        (Fin.ext (by simp [h]))
    have hz : (faceMap.{u} (Fin.succAboveOrderEmb (srcVertex i))).app _
        (hornInitialEdge.{u} n).1 ∈ (facesIn.{u} (given i hi)).obj _ := Or.inr fun x hx => by
      rw [image_triangle]
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      rw [asOrderHom_faceMap]
      fin_cases k
      · exact Finset.mem_insert.2 (Or.inl ha0)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.2 ha))
    exact ⟨hz, by rw [if_pos h]; exact app_edge i hi t φ ht le_rfl φ rfl 1 _ hz ha0 ha⟩
  · have ha : (srcVertex i).succAbove 1 = 1 :=
      (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, srcVertex]; omega)).trans
        (Fin.ext (by simp))
    have heq : (faceMap.{u} (Fin.succAboveOrderEmb (srcVertex i))).app _
        (hornInitialEdge.{u} n).1 =
        (stdSimplex.δ.{u} (newVertex i)).app _ (hornInitialEdge.{u} n).1 := by
      refine edge_ext (ha0.trans ?_) (ha.trans ?_)
      · exact (Fin.succAbove_ne_zero_zero (newVertex_ne_zero i hi)).symm
      · refine ((Fin.succAbove_of_castSucc_lt _ _ ?_).trans (Fin.ext ?_)).symm
        · show ((1 : Fin (n + 3)) : ℕ) < i.val
          rw [Fin.val_one]
          omega
        · show ((1 : Fin (n + 3)) : ℕ) = ((1 : Fin (n + 4)) : ℕ)
          rw [Fin.val_one, Fin.val_one]
    refine ⟨heq ▸ Or.inl (δ_mem_hornWithout i (newVertex_ne_zero i hi) _), ?_⟩
    rw [if_neg h]
    simp only [heq]
    exact hh _ (hornInitialEdge n) _

/-- Horns on `e` over a simplex that factors through `φ` have fillers. -/
theorem exists_fill (hp : InnerFibration p) (hloc : ∀ e, L e → FillsHornsOverEdge p e)
    (lift : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ L e)
    {e : X _⦋1⦌} (he : L e) (comp : ∀ t : X _⦋2⦌, X.δ 2 t = e → L (X.δ 0 t) → L (X.δ 1 t))
    {n d : ℕ} (φ : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋d⦌)
    (τ : (Δ[d] : SSet.{u}) ⟶ S) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (hσ₀ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.map φ ≫ τ)
    (hd : σ₀.app _ (hornInitialEdge n) = e) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = stdSimplex.map φ ≫ τ := by
  by_cases hstep : ∃ i : Fin (n + 3), 2 ≤ i.val ∧
      φ.toOrderHom ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ < φ.toOrderHom i
  · obtain ⟨i, ⟨hi, hlt⟩, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun i : Fin (n + 3) => 2 ≤ i.val ∧
        φ.toOrderHom ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ < φ.toOrderHom i) id
      (by obtain ⟨i, h⟩ := hstep; exact ⟨i, by simpa using h⟩) |>.imp fun i h =>
        And.intro (Finset.mem_filter.1 h.1).2 h.2
    have hlast : ∀ k : Fin (n + 3), i ≤ k → φ.toOrderHom k = φ.toOrderHom i := fun k hk => by
      induction k using Fin.induction with
      | zero =>
        rw [le_antisymm hk (Fin.zero_le _)]
      | succ k ih =>
        rcases eq_or_lt_of_le hk with rfl | hlt'
        · rfl
        have hik : i ≤ k.castSucc := by
          simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hlt' ⊢
          omega
        refine le_antisymm (le_of_not_gt fun hgt => ?_) (φ.toOrderHom.monotone hk)
        refine absurd (hmax k.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)) (not_le.2 hlt')
        · simp only [Fin.lt_def, Fin.val_succ] at hlt' ⊢
          omega
        · refine lt_of_eq_of_lt ?_ hgt
          exact (congrArg φ.toOrderHom (Fin.ext (by simp))).trans (ih hik)
    let θ : (⦋n + 3⦌ : SimplexCategory) ⟶ ⦋d⦌ := SimplexCategory.σ i ≫ φ
    have hθ : ∀ k, newVertex i ≤ k → θ.toOrderHom k = θ.toOrderHom (newVertex i) := fun k hk => by
      show φ.toOrderHom (i.predAbove k) = φ.toOrderHom (i.predAbove i.castSucc)
      rw [Fin.predAbove_castSucc_self]
      refine hlast _ ?_
      exact (Fin.predAbove_castSucc_self i).symm.le.trans (Fin.predAbove_right_monotone i hk)
    let v : (Δ[n + 3] : SSet.{u}) ⟶ S := stdSimplex.map θ ≫ τ
    have hδv : stdSimplex.δ (newVertex i) ≫ v = stdSimplex.map φ ≫ τ := by
      show stdSimplex.map (SimplexCategory.δ i.castSucc) ≫ stdSimplex.map θ ≫ τ = _
      have h : SimplexCategory.δ i.castSucc ≫ θ = φ := SimplexCategory.δ_comp_σ_self_assoc φ
      conv_rhs => rw [← h]
      erw [Functor.map_comp, Category.assoc]
      rfl
    -- the triangle on the pushed edge
    let base : S _⦋2⦌ := SSet.yonedaEquiv (faceMap (triangle i hi) ≫ v)
    have hsrc : p.app _ (σ₀.app _ (srcEdge i)) = S.δ 2 base := by
      rw [show p.app _ (σ₀.app _ (srcEdge i)) = _ from
          ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (srcEdge i),
        ← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
      simp only [v, θ, NatTrans.comp_app, ConcreteCategory.comp_apply]
      erw [Functor.map_comp]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      refine congrArg (fun z => τ.app _ ((stdSimplex.map φ).app _ z)) ?_
      refine stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
      fin_cases k
      · exact (Fin.predAbove_of_le_castSucc i 0 (Fin.zero_le _)).symm
      · refine (Fin.predAbove_of_le_castSucc i (srcVertex i) ?_).symm
        simp only [Fin.le_def, srcVertex, Fin.val_castSucc]
        omega
    obtain ⟨e₂, he₂s, he₂p, he₂L⟩ := lift (X.δ 0 (σ₀.app _ (srcEdge i))) (S.δ 0 base) (by
      exact ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) base).symm.trans (congrArg (fun z => S.δ 0 z) hsrc.symm)).trans
        (δ_naturality_apply p 0 _).symm)
    obtain ⟨t, ht₂, ht₀, htp⟩ := exists_triangle_over p (σ₀.app _ (srcEdge i)) e₂ he₂s.symm base
      hsrc.symm he₂p.symm
    have ht : SSet.yonedaEquiv.symm t ≫ p = faceMap (triangle i hi) ≫ v := by
      rw [yonedaEquiv_symm_comp, htp, Equiv.symm_apply_apply]
    obtain ⟨φ₀, w₀, hφh, hφt⟩ :=
      exists_start i hi t σ₀ v (by rw [hσ₀, hδv]) ht₂.symm ht
    obtain ⟨φ₁, hφ₁, w₁⟩ :=
      exists_extend_tail i hi hp θ hθ τ t (hloc _ (ht₀ ▸ he₂L)) φ₀ hφt w₀
    let g : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
      SimplexCategory.δ (srcVertex i) ≫ SimplexCategory.σ i
    obtain ⟨ψ, hψp, hψ⟩ := exists_extend_top (srcVertex_ne_zero i hi)
      (srcVertex_lt_newVertex i hi).ne (show 1 < i.val by omega) (show i.val < n + 3 from i.isLt)
      le_sup_left (fun V => notMem_given i hi) v φ₁ w₁ fun σ hσ hσφ => by
      have hbase : faceMap (Fin.succAboveOrderEmb (srcVertex i)) ≫ v =
          stdSimplex.map (g ≫ φ) ≫ τ := by
        show faceMap (Fin.succAboveOrderEmb (srcVertex i)) ≫ stdSimplex.map θ ≫ τ = _
        erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
          Category.assoc]
        rfl
      rw [hbase] at hσ ⊢
      obtain ⟨hz, hedge⟩ := app_first_edge i hi t σ₀ φ₀ hφh hφt
      rw [← (hσφ _ _ (facesIn_mono le_sup_left _ hz)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ _) ⟨_, hz⟩)] at hedge
      by_cases h : i.val = 2
      · rw [if_pos h] at hedge
        have hL : L (X.δ 1 t) := by
          refine comp t ?_ (ht₀ ▸ he₂L)
          rw [ht₂, show srcEdge.{u} i = hornInitialEdge n from Subtype.ext (edge_ext rfl
            (Fin.ext (show i.val - 1 = ((1 : Fin (n + 3)) : ℕ) by rw [Fin.val_one]; omega)))]
          exact hd
        have hconst : ∀ k : Fin (n + 3), k ≠ 0 →
            (g ≫ φ).toOrderHom k = (g ≫ φ).toOrderHom 1 := fun k hk => by
          have key : ∀ l : Fin (n + 3), l ≠ 0 →
              φ.toOrderHom (i.predAbove ((srcVertex i).succAbove l)) = φ.toOrderHom i := by
            intro l hl
            refine hlast _ ?_
            refine (Fin.predAbove_castSucc_self i).symm.le.trans (Fin.predAbove_right_monotone i ?_)
            have hl' : l.val ≠ 0 := fun h0 => hl (Fin.ext h0)
            rw [Fin.succAbove_of_le_castSucc _ _ (show i.val - 1 ≤ l.val by omega)]
            exact show i.val ≤ l.val + 1 by omega
          exact (key k hk).trans (key 1 Fin.zero_lt_one.ne').symm
        have hb := map_comp_eq_collapse (g ≫ φ) hconst τ σ hσ
        rw [hb] at hσ ⊢
        exact hloc _ (hedge ▸ hL) n σ hσ rfl
      · rw [if_neg h] at hedge
        exact exists_fill hp hloc lift he comp (g ≫ φ) τ σ hσ (hedge.trans hd)
    refine ⟨stdSimplex.δ (newVertex i) ≫ ψ, ?_, by rw [Category.assoc, hψp, hδv]⟩
    ext j y
    have hy : (stdSimplex.δ.{u} (newVertex i)).app j y.1 ∈ (facesIn.{u} (given i hi)).obj j :=
      Or.inl (δ_mem_hornWithout i (newVertex_ne_zero i hi) y)
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hψ j)
      ⟨_, facesIn_mono le_sup_left _ hy⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ j) ⟨_, hy⟩)).trans (hφh j y hy)
  · simp only [not_exists, not_and, not_lt] at hstep
    have hconst : ∀ k : Fin (n + 3), k ≠ 0 → φ.toOrderHom k = φ.toOrderHom 1 := fun k hk => by
      induction k using Fin.induction with
      | zero => exact absurd rfl hk
      | succ k ih =>
        by_cases hk1 : k = 0
        · rw [hk1]; rfl
        have h2 : 2 ≤ (k.succ : Fin (n + 3)).val := by
          have : k.val ≠ 0 := fun h => hk1 (Fin.ext h)
          simp
          omega
        refine le_antisymm ((hstep k.succ h2).trans (le_of_eq ?_))
          (φ.toOrderHom.monotone (Fin.one_le_of_ne_zero hk))
        refine (congrArg φ.toOrderHom (Fin.ext ?_)).trans (ih ?_)
        · simp
        · exact fun h => hk1 (Fin.ext (show k.val = 0 from congrArg Fin.val h))
    have hb := map_comp_eq_collapse φ hconst τ σ₀ hσ₀
    rw [hb] at hσ₀ ⊢
    exact hloc _ (hd.symm ▸ he) n σ₀ hσ₀ rfl
termination_by ∑ k : Fin (n + 3), (d - (φ.toOrderHom k).val)
decreasing_by
  have hle : ∀ k, (φ.toOrderHom k).val ≤ (φ.toOrderHom (i.predAbove
      ((srcVertex i).succAbove k))).val := fun k => by
    refine φ.toOrderHom.monotone ?_
    rcases lt_or_ge k.castSucc (srcVertex i) with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      refine le_of_eq (Fin.predAbove_of_le_castSucc i k.castSucc ?_).symm
      simp only [Fin.lt_def, Fin.le_def, srcVertex, Fin.val_castSucc] at h ⊢
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ h]
      rcases lt_or_ge i.castSucc k.succ with h' | h'
      · rw [Fin.predAbove_of_castSucc_lt i _ h']
        simp
      · rw [Fin.predAbove_of_le_castSucc i _ h']
        simp [Fin.le_def]
  have hsrc' : i.predAbove
      ((srcVertex i).succAbove ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) = i := by
    refine (congrArg i.predAbove
      (Fin.succAbove_of_le_castSucc (srcVertex i) _ le_rfl)).trans ?_
    refine (Fin.predAbove_of_le_castSucc i _ ?_).trans (Fin.ext ?_)
    · exact show i.val - 1 + 1 ≤ i.val by omega
    · exact show i.val - 1 + 1 = i.val by omega
  refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_left (hle k) _)
    ⟨⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩, Finset.mem_univ _, ?_⟩
  show d - (φ.toOrderHom (i.predAbove ((srcVertex i).succAbove _))).val < _
  rw [hsrc']
  have := (φ.toOrderHom i).isLt
  simp only [Fin.lt_def, SimplexCategory.len_mk] at hlt this ⊢
  omega

/-- **An edge that fills horns over its image, whose composites with such edges do so again, is
coCartesian**, for an inner fibration with such lifts of all edges of the base. -/
theorem isCoCartesianEdge_of_comp (hp : InnerFibration p)
    (hloc : ∀ e, L e → FillsHornsOverEdge p e)
    (lift : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ L e)
    {e : X _⦋1⦌} (he : L e) (comp : ∀ t : X _⦋2⦌, X.δ 2 t = e → L (X.δ 0 t) → L (X.δ 1 t)) :
    IsCoCartesianEdge p e := by
  intro n σ₀ τ hσ₀ hd
  have hid : stdSimplex.{u}.map (𝟙 ⦋n + 2⦌) ≫ τ = τ :=
    (congrArg (· ≫ τ) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp τ)
  obtain ⟨σ, hσ, hσp⟩ := exists_fill hp hloc lift he comp (𝟙 _) τ σ₀
    (hσ₀.trans (congrArg (_ ≫ ·) hid.symm)) hd
  exact ⟨σ, hσ, hσp.trans hid⟩

/-- **An inner fibration over the nerve of a category is a coCartesian fibration** if it has
lifts of all arrows that fill horns over their images, and the composites of such lifts with
those of the arrows in a class that generates all arrows do so again. -/
theorem isCoCartesianFibration_of_generators {D : Type u} [Category.{0} D] {X : SSet.{u}}
    {p : X ⟶ nerve D} (hp : InnerFibration p) {L : X _⦋1⦌ → Prop}
    (hloc : ∀ e, L e → FillsHornsOverEdge p e)
    (lift : ∀ (x : X _⦋0⦌) (f : (nerve D) _⦋1⦌), (nerve D).δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ L e)
    (G : MorphismProperty D) (gen : ∀ ⦃a b : D⦄ (f : a ⟶ b), G.multiplicativeClosure f)
    (comp : ∀ (t : X _⦋2⦌) ⦃a b : D⦄ (f : a ⟶ b), G f →
      p.app _ (X.δ 2 t) = ComposableArrows.mk₁ f → L (X.δ 2 t) → L (X.δ 0 t) → L (X.δ 1 t)) :
    IsCoCartesianFibration p := by
  refine ⟨hp, fun x f hf => ?_⟩
  have src : ∀ {a b : D} (g : a ⟶ b),
      (nerve D).δ 1 (ComposableArrows.mk₁ g) = ComposableArrows.mk₀ a :=
    fun g => ComposableArrows.ext₀ rfl
  have tgt : ∀ {a b : D} (g : a ⟶ b),
      (nerve D).δ 0 (ComposableArrows.mk₁ g) = ComposableArrows.mk₀ b :=
    fun g => ComposableArrows.ext₀ rfl
  obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective f
  induction gen g generalizing x with
  | @of a b g hg =>
    obtain ⟨e, he₁, he₂, he⟩ := lift x _ hf
    exact ⟨e, he₁, he₂, isCoCartesianEdge_of_comp hp hloc lift he fun t ht ht₀ =>
      comp t g hg (by rw [ht, he₂]) (ht.symm ▸ he) ht₀⟩
  | id a =>
    refine ⟨X.σ 0 x, δ_comp_σ_succ_apply (i := 0) x, ?_, isCoCartesianEdge_σ_zero hp x⟩
    rw [σ_naturality_apply, ← hf, src, nerve.σ₀_mk₀_eq]
  | @comp_of a b c g h _ hh ih =>
    obtain ⟨e, he₁, he₂, he⟩ := ih x (((src g).trans (src (g ≫ h)).symm).trans hf)
    have hy : (nerve D).δ 1 (ComposableArrows.mk₁ h) = p.app _ (X.δ 0 e) := by
      refine Eq.trans ?_ (δ_naturality_apply p 0 e).symm
      rw [he₂]
      exact (src h).trans (tgt g).symm
    obtain ⟨e', he'₁, he'₂, he'⟩ := lift _ _ hy
    have he'c : IsCoCartesianEdge p e' := isCoCartesianEdge_of_comp hp hloc lift he'
      fun t ht ht₀ => comp t h hh (by rw [ht, he'₂]) (ht.symm ▸ he') ht₀
    obtain ⟨t, ht₂, ht₀, htp⟩ := exists_triangle_over p e e' he'₁.symm
      (ComposableArrows.mk₂ g h) (by rw [nerve.δ₂_mk₂_eq, he₂]) (by rw [nerve.δ₀_mk₂_eq, he'₂])
    refine ⟨X.δ 1 t, ?_, ?_, IsCoCartesianEdge.comp_triangle hp t (ht₂ ▸ he) (ht₀ ▸ he'c)⟩
    · exact ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm.trans
        (congrArg (fun z => X.δ 1 z) ht₂)).trans he₁
    · exact (δ_naturality_apply p 1 t).trans
        ((congrArg (fun z => (nerve D).δ 1 z) htp).trans (nerve.δ₁_mk₂_eq g h))

end LanglandsTheory.CompositeLifts
