import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.InsertedVertex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Composable locally coCartesian edges are coCartesian

Let `p : X ⟶ S` be an inner fibration and `L` a class of edges of `X` that fill horns over their
images, with enough lifts of edges of `S`, and closed under composition.  Then the edges in `L`
are coCartesian and `p` is a coCartesian fibration (Lurie, *Higher topos theory*, Proposition
2.4.2.8).  No condition is put on `S`.

A horn on an edge of `L` is filled by induction on its dimension and, within a dimension, on how
far its base simplex is from being degenerate after the first vertex.  If two successive vertices
`a`, `a + 1` after the first lie over different vertices, an edge of `L` is pushed out of the
vertex `a` to a new vertex `b` over that of `a + 1`.  The faces on `a`, `b` and some of the other
vertices are filled by inner horns and horns of lower dimension, the facet without `a` by a horn
whose base is more degenerate, and the two last faces by inner horns at `b`.

## Main results

* `InfinityCat.isCoCartesianEdge_of_locally`: the edges in the class are coCartesian.
* `InfinityCat.isCoCartesianFibration_of_locally`: the map is a coCartesian fibration.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

namespace InfinityCat

/-- An edge fills the horns over its image if it is coCartesian for the part of the map over its
image: horns with this initial edge whose base is its image collapsed have fillers. -/
def FillsHornsOverEdge {X S : SSet.{u}} (p : X ⟶ S) (e : X _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X),
    σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.map (collapseFirst n) ≫
      SSet.yonedaEquiv.symm (p.app _ e) →
    σ₀.app _ (hornInitialEdge n) = e →
      ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧
        σ ≫ p = stdSimplex.map (collapseFirst n) ≫ SSet.yonedaEquiv.symm (p.app _ e)

/-- A coCartesian edge fills the horns over its image. -/
theorem IsCoCartesianEdge.fillsHornsOverEdge {X S : SSet.{u}} {p : X ⟶ S} {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) : FillsHornsOverEdge p e :=
  fun n σ₀ hσ₀ hd => he n σ₀ _ hσ₀ hd

/-- An edge that is coCartesian for the base change of the map along its image fills the horns
over its image. -/
theorem fillsHornsOverEdge_of_isPullback {X X' S : SSet.{u}} {p : X ⟶ S} {t : X' ⟶ X}
    {p' : X' ⟶ Δ[1]} {e : X _⦋1⦌} {e' : X' _⦋1⦌}
    (sq : IsPullback t p' p (SSet.yonedaEquiv.symm (p.app _ e))) (ht : t.app _ e' = e)
    (hp' : p'.app _ e' = SSet.yonedaEquiv (𝟙 Δ[1])) (he : IsCoCartesianEdge p' e') :
    FillsHornsOverEdge p e := by
  intro n σ₀ hσ₀ hd
  let σ₁ := sq.lift σ₀ (Λ[n + 2, 0].ι ≫ stdSimplex.map (collapseFirst n))
    (hσ₀.trans (Category.assoc _ _ _).symm)
  obtain ⟨τ, hτ, hτp⟩ := he n σ₁ (stdSimplex.map (collapseFirst n)) (sq.lift_snd _ _ _)
    (app_ext_of_isPullback sq
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ _) _) _).trans
        (hd.trans ht.symm))
      (by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_snd _ _ _) _) _).trans ?_
        rw [hp']
        exact CoCartesianCancel.edge_ext rfl rfl))
  exact ⟨τ ≫ t, by rw [← Category.assoc, hτ]; exact sq.lift_fst _ _ _,
    by rw [Category.assoc, sq.w, ← Category.assoc, hτp]⟩

namespace LocallyCoCartesian

open CoCartesianCancel InsertedVertex SSet.stdSimplex

variable {n : ℕ}

variable (i : Fin (n + 3))

/-- The vertex pushed out, before the inserted one. -/
def srcVertex : Fin (n + 4) := ⟨i.val - 1, by omega⟩

/-- The inserted vertex. -/
abbrev newVertex : Fin (n + 4) := i.castSucc

/-- The edge from the first vertex to the vertex pushed out, in the horn. -/
def srcEdge : (Λ[n + 2, 0] : SSet.{u}) _⦋1⦌ :=
  horn.edge (n + 2) 0 0 ⟨i.val - 1, by omega⟩ (Fin.zero_le _) (by
    refine (Finset.card_le_two (a := (0 : Fin (n + 3)))
      (b := ⟨i.val - 1, by omega⟩)).trans' ?_ |>.trans (by omega)
    simp)

variable (hi : 2 ≤ i.val)

include hi in
/-- The vertex pushed out is not the first. -/
theorem srcVertex_ne_zero : srcVertex i ≠ 0 := fun h => by
  have h' := congrArg Fin.val h
  rw [Fin.val_zero] at h'
  change i.val - 1 = 0 at h'
  omega

include hi in
/-- The inserted vertex is not the first. -/
theorem newVertex_ne_zero : newVertex i ≠ 0 := fun h => by
  have h' := congrArg Fin.val h
  rw [Fin.val_zero] at h'
  change i.val = 0 at h'
  omega

include hi in
/-- The vertex pushed out comes before the inserted one. -/
theorem srcVertex_lt_newVertex : srcVertex i < newVertex i :=
  show i.val - 1 < i.val by omega

/-- The triangle on the first vertex, the vertex pushed out and the inserted one. -/
def triangle : Fin 3 ↪o Fin (n + 4) :=
  OrderEmbedding.ofStrictMono ![0, srcVertex i, newVertex i] (by
    refine Fin.strictMono_iff_lt_succ.2 fun k => ?_
    fin_cases k
    · show (0 : Fin (n + 4)) < srcVertex i
      simp only [Fin.lt_def, Fin.val_zero, srcVertex]
      omega
    · show srcVertex i < newVertex i
      simp only [Fin.lt_def, srcVertex, Fin.val_castSucc]
      omega)

theorem image_triangle :
    Finset.univ.image (triangle i hi) = {0, srcVertex i, newVertex i} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The faces given at the start. -/
def given : LowerSet (Finset (Fin (n + 4))) :=
  hornWithout (newVertex i) ⊔ LowerSet.Iic (Finset.univ.image (triangle i hi))

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A horn, moved to the vertices other than the inserted one, and a triangle that agrees with
it are glued. -/
theorem exists_start (t : X _⦋2⦌) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (v : (Δ[n + 3] : SSet.{u}) ⟶ S)
    (hσ₀ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.δ (newVertex i) ≫ v)
    (hd : σ₀.app _ (srcEdge i) = X.δ 2 t)
    (ht : SSet.yonedaEquiv.symm t ≫ p = faceMap (triangle i hi) ≫ v) :
    ∃ φ : (facesIn.{u} (given i hi) : SSet.{u}) ⟶ X, φ ≫ p = (facesIn (given i hi)).ι ≫ v ∧
      (∀ (j : SimplexCategoryᵒᵖ) (y : (Λ[n + 2, 0] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(stdSimplex.δ.{u} (newVertex i)).app j y.1, hy⟩ = σ₀.app j y) ∧
      ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
        φ.app j ⟨(faceMap.{u} (triangle i hi)).app j y, hy⟩ =
          (SSet.yonedaEquiv.symm t).app j y := by
  have hb0 : newVertex i ≠ 0 := newVertex_ne_zero i hi
  obtain ⟨φA, wA, hφA⟩ := exists_hornWithout i hb0 σ₀ v hσ₀
  have hedge : SSet.yonedaEquiv.symm (srcEdge i) ≫ σ₀ =
      stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm t := by
    rw [yonedaEquiv_symm_comp, hd, stdSimplex.δ_comp_yonedaEquiv_symm]
  have hagree : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j)
      (hy : (faceMap.{u} (triangle i hi)).app j y ∈
        (facesIn.{u} (hornWithout (newVertex i))).obj j),
      φA.app j ⟨_, hy⟩ = (SSet.yonedaEquiv.symm t).app j y := by
    intro j y hy
    have h2 : ∀ k, asOrderHom y k ≠ (1 : Fin 2).succ := fun k h =>
      hy.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [asOrderHom_faceMap, h]; rfl⟩)
    let y' := (stdSimplex.σ.{u} (1 : Fin 2)).app j y
    have hy' : (stdSimplex.δ.{u} (2 : Fin 3)).app j y' = y := by
      refine stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
      exact Fin.succ_succAbove_predAbove (h2 k)
    rw [hφA j ((SSet.yonedaEquiv.symm (srcEdge.{u} i)).app j y') _ hy ?_]
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hedge j) y'
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      rw [h, hy']
    · refine stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
      show triangle i hi (asOrderHom y k) = (newVertex i).succAbove
        ((![0, ⟨i.val - 1, by omega⟩] : Fin 2 → Fin (n + 3))
          ((1 : Fin 2).predAbove (asOrderHom y k)))
      have hy2 := h2 k
      generalize asOrderHom y k = c at hy2 ⊢
      fin_cases c
      · exact (Fin.succAbove_ne_zero_zero hb0).symm
      · refine (Fin.succAbove_of_castSucc_lt (newVertex i) ⟨i.val - 1, by omega⟩ ?_).symm
        exact show i.val - 1 < i.val by omega
      · exact absurd rfl hy2
  obtain ⟨φ, hφ₀, w, hφt⟩ := exists_extend p (hornWithout (newVertex i)) (triangle i hi)
    φA v wA (SSet.yonedaEquiv.symm t) ht hagree
  refine ⟨φ, w, fun j y hy => ?_, hφt⟩
  have hy' := δ_mem_hornWithout.{u} i hb0 y
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₀ j) ⟨_, hy'⟩).trans
    (hφA j y _ hy' rfl)

/-- A member of the given faces with the inserted vertex lies in the triangle. -/
theorem subset_of_mem_given {V : Finset (Fin (n + 4))} (hV : V ∈ given i hi)
    (hb : newVertex i ∈ V) : V ⊆ {0, srcVertex i, newVertex i} := by
  rcases hV with hV | hV
  · exact absurd hb hV.1
  · exact (image_triangle i hi) ▸ hV

/-- The edges of the triangle, as edges of the given faces. -/
theorem app_edge (t : X _⦋2⦌) (φ : (facesIn.{u} (given i hi) : SSet.{u}) ⟶ X)
    (ht : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
      φ.app j ⟨(faceMap.{u} (triangle i hi)).app j y, hy⟩ = (SSet.yonedaEquiv.symm t).app j y)
    {𝓐 : LowerSet (Finset (Fin (n + 4)))} (h : given i hi ≤ 𝓐)
    (ψ : (facesIn.{u} 𝓐 : SSet.{u}) ⟶ X) (hψ : Subcomplex.homOfLE (facesIn_mono h) ≫ ψ = φ)
    (c : Fin 3) (z : (Δ[n + 3] : SSet.{u}) _⦋1⦌) (hz : z ∈ (facesIn.{u} 𝓐).obj _)
    (h0 : asOrderHom z 0 = triangle i hi (c.succAbove 0))
    (h1 : asOrderHom z 1 = triangle i hi (c.succAbove 1)) :
    ψ.app _ ⟨z, hz⟩ = X.δ c t := by
  obtain rfl : z = (faceMap.{u} (triangle i hi)).app _
      ((Δ[2] : SSet.{u}).δ c (SSet.yonedaEquiv (𝟙 _))) := edge_ext h0 h1
  have h3 : (faceMap.{u} (triangle i hi)).app _
      ((Δ[2] : SSet.{u}).δ c (SSet.yonedaEquiv (𝟙 _))) ∈ (facesIn.{u} (given i hi)).obj _ :=
    Or.inr fun l hl => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hψ _) ⟨_, h3⟩).trans
    ((ht _ _ h3).trans ?_)
  refine (δ_naturality_apply (SSet.yonedaEquiv.symm t) c _).trans ?_
  exact congrArg (fun z => X.δ c z) (yonedaEquiv_symm_app_id t)

/-- The horns of dimension lower than `n + 2` on the edges in `L` have fillers. -/
def FillsBelow (p : X ⟶ S) (L : X _⦋1⦌ → Prop) (n : ℕ) : Prop :=
  ∀ m < n, ∀ (σ₀ : (Λ[m + 2, 0] : SSet.{u}) ⟶ X) (τ : Δ[m + 2] ⟶ S),
    σ₀ ≫ p = Λ[m + 2, 0].ι ≫ τ → L (σ₀.app _ (hornInitialEdge m)) →
      ∃ σ : Δ[m + 2] ⟶ X, Λ[m + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ

/-- The faces on the pushed edge and some other vertices are filled by inner horns and by horns
of lower dimension. -/
theorem exists_extend_partTail {L : X _⦋1⦌ → Prop} (hp : InnerFibration p)
    (hrec : FillsBelow p L n) (t : X _⦋2⦌) (hL : L (X.δ 0 t))
    (φ : (facesIn.{u} (given i hi) : SSet.{u}) ⟶ X) (v : (Δ[n + 3] : SSet.{u}) ⟶ S)
    (ht : ∀ (j : SimplexCategoryᵒᵖ) (y : (Δ[2] : SSet.{u}).obj j) (hy),
      φ.app j ⟨(faceMap.{u} (triangle i hi)).app j y, hy⟩ = (SSet.yonedaEquiv.symm t).app j y)
    (w : φ ≫ p = (facesIn (given i hi)).ι ≫ v) :
    ∃ ψ : (facesIn.{u} (given i hi ⊔ stars {srcVertex i, newVertex i} (partTail (srcVertex i) (newVertex i))) : SSet.{u})
        ⟶ X,
      Subcomplex.homOfLE (facesIn_mono le_sup_left) ≫ ψ = φ ∧
        ψ ≫ p = (facesIn (given i hi ⊔ stars {srcVertex i, newVertex i} (partTail (srcVertex i) (newVertex i)))).ι ≫ v := by
  have hab : srcVertex i < newVertex i := srcVertex_lt_newVertex i hi
  refine exists_extend_stars (p := p) (given i hi) _ (srcVertex i) (Finset.mem_insert_self _ _)
    (partTail _ _) (isLowerSet_partTail _ _) (fun Q hQ => disjoint_partTail hQ) ?_ ?_ φ v w ?_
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
  · intro Q hQ hA d e i₀ hi₀ he σ hσ hσφ
    have hmem : ∀ x, x ∈ ({srcVertex i, newVertex i} : Finset _) ∪ Q → ∃ k, e k = x :=
      fun x hx => by
        rw [← he] at hx
        simpa using hx
    by_cases hlow : ∃ q ∈ Q, q < srcVertex i
    · obtain ⟨q, hq, hqa⟩ := hlow
      obtain ⟨h₀, h₁⟩ := inner_index e (i₀ := i₀) (a := q) (b := newVertex i)
        (by rw [he]; exact Finset.mem_union_right _ hq) (by rw [he]; simp)
        (hi₀ ▸ hqa) (hi₀ ▸ hab)
      exact exists_fill_innerFibration i₀ h₀ h₁ σ _ hσ
    · simp only [not_exists, not_and, not_lt] at hlow
      have hge : ∀ k, srcVertex i ≤ e k := fun k => by
        have : e k ∈ ({srcVertex i, newVertex i} : Finset _) ∪ Q := by rw [← he]; simp
        rcases Finset.mem_union.1 this with h | h
        · rcases Finset.mem_insert.1 h with h | h
          · exact h.ge
          · exact (Finset.mem_singleton.1 h) ▸ hab.le
        · exact hlow _ h
      obtain rfl : i₀ = 0 :=
        le_antisymm (e.le_iff_le.1 (by rw [hi₀]; exact hge 0)) (Fin.zero_le _)
      have hcard : (({srcVertex i, newVertex i} : Finset _) ∪ Q).card = d + 1 := by
        rw [← he, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
      obtain ⟨⟨haQ, hbQ⟩, j, hj0, hja, hjb, hjQ⟩ := mem_partTail.1 hQ
      obtain ⟨q, hq⟩ : Q.Nonempty := by
        refine Finset.nonempty_iff_ne_empty.2 fun hQ0 => hA (Or.inr ?_)
        rw [image_triangle, hQ0, Finset.union_empty]
        exact Finset.subset_insert _ _
      have h3 : 3 ≤ d + 1 := by
        rw [← hcard, Finset.card_union_of_disjoint (by simp [Finset.disjoint_left, haQ, hbQ]),
          Finset.card_pair hab.ne]
        have := Finset.card_pos.2 ⟨q, hq⟩
        omega
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
      have hm : m < n := by
        have h0Q : (0 : Fin (n + 4)) ∉ Q := fun h => by
          have := hlow 0 h
          simp only [Fin.le_def, srcVertex, Fin.val_zero] at this
          omega
        have hsub : ({srcVertex i, newVertex i} : Finset _) ∪ Q ⊆
            (Finset.univ.erase 0).erase j := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          rcases hx with (rfl | rfl) | hx
          · exact ⟨hja.symm, srcVertex_ne_zero i hi⟩
          · exact ⟨hjb.symm, newVertex_ne_zero i hi⟩
          · exact ⟨fun h => hjQ (h ▸ hx), fun h => h0Q (h ▸ hx)⟩
        have := Finset.card_le_card hsub
        rw [hcard, Finset.card_erase_of_mem (by simp [hj0]),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
        omega
      refine hrec m hm σ _ hσ ?_
      obtain ⟨k, hk⟩ := hmem (newVertex i) (by simp)
      have hk1 : (1 : Fin (m + 3)) ≤ k :=
        Fin.one_le_of_ne_zero (fun h => hab.ne (by rw [← hk, h, hi₀]))
      have he1 : e 1 = newVertex i := by
        refine le_antisymm (hk ▸ e.le_iff_le.2 hk1) ?_
        have h01 : e 0 < e 1 := e.lt_iff_lt.2 ((Fin.zero_lt_one : (0 : Fin (m + 3)) < 1))
        rw [hi₀] at h01
        simp only [Fin.lt_def, Fin.le_def, srcVertex, Fin.val_castSucc] at h01 ⊢
        omega
      have hz : (faceMap.{u} e).app _ (hornInitialEdge.{u} m).1 ∈
          (facesIn.{u} (given i hi)).obj _ := Or.inr fun x hx => by
        rw [image_triangle]
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        rw [asOrderHom_faceMap]
        fin_cases k
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.2 (Or.inl hi₀))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.2 he1))
      rw [hσφ _ _ hz, app_edge i hi t φ ht le_rfl φ rfl 0 _ hz hi₀ he1]
      exact hL

include hi in
/-- Sets with all but three vertices are not among the given faces. -/
theorem notMem_given {V : Finset (Fin (n + 4))}
    (hV : ∀ j, j ≠ 0 → j ≠ srcVertex i → j ≠ newVertex i → j ∈ V)
    (hab : srcVertex i ∈ V ∨ newVertex i ∈ V) : V ∉ given i hi := by
  rintro (⟨hb, j, hj0, hjb, hj⟩ | h)
  · exact hj (hV j hj0 (fun h => hj (h ▸ hab.resolve_right hb)) hjb)
  · obtain ⟨c, hc0, hca, hcb⟩ : ∃ c : Fin (n + 4),
        c ≠ 0 ∧ c ≠ srcVertex i ∧ c ≠ newVertex i := by
      by_cases h : i.val = 2
      · exact ⟨Fin.last _, fun h' => absurd (show n + 3 = 0 from congrArg Fin.val h') (by omega),
          fun h' => absurd (show n + 3 = i.val - 1 from congrArg Fin.val h') (by omega),
          fun h' => absurd (show n + 3 = i.val from congrArg Fin.val h') (by omega)⟩
      · exact ⟨⟨1, by omega⟩, fun h' => absurd (show 1 = 0 from congrArg Fin.val h') (by omega),
          fun h' => absurd (show 1 = i.val - 1 from congrArg Fin.val h') (by omega),
          fun h' => absurd (show 1 = i.val from congrArg Fin.val h') (by omega)⟩
    have := h (hV c hc0 hca hcb)
    rw [image_triangle] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim hc0 (fun h => h.elim hca hcb)

end LocallyCoCartesian

open LocallyCoCartesian CoCartesianCancel InsertedVertex stdSimplex

variable {X S : SSet.{u}} {p : X ⟶ S} {L : X _⦋1⦌ → Prop}

/-- One step of the main induction: horns over a simplex that is degenerate after the first
vertex are filled by hypothesis, and the others are reduced to a more degenerate one. -/
theorem LocallyCoCartesian.exists_fill (hp : InnerFibration p)
    (hloc : ∀ e, L e → FillsHornsOverEdge p e)
    (lift : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ L e)
    (comp : ∀ t : X _⦋2⦌, L (X.δ 2 t) → L (X.δ 0 t) → L (X.δ 1 t))
    {n : ℕ} (hrec : FillsBelow p L n) {d : ℕ} (φ : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋d⦌)
    (τ : (Δ[d] : SSet.{u}) ⟶ S) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (hσ₀ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ stdSimplex.map φ ≫ τ)
    (hd : L (σ₀.app _ (hornInitialEdge n))) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = stdSimplex.map φ ≫ τ := by
  by_cases hstep : ∃ i : Fin (n + 3), 2 ≤ i.val ∧
      φ.toOrderHom ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ < φ.toOrderHom i
  · obtain ⟨i, hi, hlt⟩ := hstep
    let v : (Δ[n + 3] : SSet.{u}) ⟶ S := stdSimplex.σ i ≫ stdSimplex.map φ ≫ τ
    have hδv : stdSimplex.δ (newVertex i) ≫ v = stdSimplex.map φ ≫ τ := by
      rw [← Category.assoc, show (stdSimplex.δ (newVertex i) : (Δ[n + 2] : SSet.{u}) ⟶ _) ≫
        stdSimplex.σ i = 𝟙 _ from CosimplicialObject.δ_comp_σ_self _, Category.id_comp]
    -- the triangle on the pushed edge
    let base : S _⦋2⦌ := SSet.yonedaEquiv (faceMap (triangle i hi) ≫ v)
    obtain ⟨e₂, he₂s, he₂p, he₂L⟩ := lift (X.δ 0 (σ₀.app _ (srcEdge i))) (S.δ 0 base) (by
      rw [δ_naturality_apply p, ← stdSimplex.yonedaEquiv_δ_comp,
        show p.app _ (σ₀.app _ (srcEdge i)) = _ from
          ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (srcEdge i)]
      rw [SSet.yonedaEquiv_comp]
      simp only [← δ_naturality_apply, NatTrans.comp_app, ConcreteCategory.comp_apply]
      refine congrArg (fun z => τ.app _ ((stdSimplex.map φ).app _ z)) ?_
      refine stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
      refine Fin.predAbove_of_le_castSucc i (srcVertex i) ?_
      simp only [Fin.le_def, srcVertex, Fin.val_castSucc]
      omega)
    obtain ⟨t, ht₂, ht₀, htp⟩ := exists_triangle_over p (σ₀.app _ (srcEdge i)) e₂ he₂s.symm base
      (by
        rw [show p.app _ (σ₀.app _ (srcEdge i)) = _ from
          ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (srcEdge i),
          ← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
        refine congrArg (fun z => τ.app _ ((stdSimplex.map φ).app _ z)) ?_
        refine stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
        fin_cases k
        · exact Fin.predAbove_of_le_castSucc i 0 (Fin.zero_le _)
        · refine Fin.predAbove_of_le_castSucc i (srcVertex i) ?_
          simp only [Fin.le_def, srcVertex, Fin.val_castSucc]
          omega)
      he₂p.symm
    have ht : SSet.yonedaEquiv.symm t ≫ p = faceMap (triangle i hi) ≫ v := by
      rw [yonedaEquiv_symm_comp, htp, Equiv.symm_apply_apply]
    obtain ⟨φ₀, w₀, hφh, hφt⟩ :=
      exists_start i hi t σ₀ v (by rw [hσ₀, hδv]) ht₂.symm ht
    obtain ⟨φ₁, hφ₁, w₁⟩ :=
      exists_extend_partTail i hi hp hrec t (ht₀ ▸ he₂L) φ₀ v hφt w₀
    let g : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
      SimplexCategory.δ (srcVertex i) ≫ SimplexCategory.σ i
    obtain ⟨ψ, hψp, hψ⟩ := exists_extend_top (srcVertex_ne_zero i hi)
      (srcVertex_lt_newVertex i hi).ne (show 1 < i.val by omega) (show i.val < n + 3 from i.isLt)
      le_sup_left (fun V => notMem_given i hi) v φ₁ w₁ fun σ hσ hσφ => by
      have hbase : faceMap (Fin.succAboveOrderEmb (srcVertex i)) ≫ v =
          stdSimplex.map (g ≫ φ) ≫ τ := by
        show faceMap (Fin.succAboveOrderEmb (srcVertex i)) ≫ stdSimplex.σ i ≫ stdSimplex.map φ ≫ τ = _
        erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
        rfl
      rw [hbase] at hσ ⊢
      refine LocallyCoCartesian.exists_fill hp hloc lift comp hrec (g ≫ φ) τ σ hσ ?_
      have ha : (srcVertex i).succAbove 1 = if i.val = 2 then newVertex i else (1 : Fin (n + 4)) := by
        split_ifs with h
        · refine (Fin.succAbove_of_le_castSucc _ _ ?_).trans (Fin.ext ?_)
          · show i.val - 1 ≤ (1 : Fin (n + 3)).val
            rw [Fin.val_one]
            omega
          · show (1 : Fin (n + 3)).val + 1 = i.val
            rw [Fin.val_one]
            omega
        · refine (Fin.succAbove_of_castSucc_lt _ _ ?_).trans (Fin.ext ?_)
          · show (1 : Fin (n + 3)).val < i.val - 1
            rw [Fin.val_one]
            omega
          · simp
      have ha0 : (srcVertex i).succAbove 0 = 0 :=
        Fin.succAbove_ne_zero_zero (srcVertex_ne_zero i hi)
      have hzmem : (faceMap.{u} (Fin.succAboveOrderEmb (srcVertex i))).app _
          (hornInitialEdge.{u} n).1 ∈ (facesIn.{u} (given i hi)).obj _ := by
        by_cases h : i.val = 2
        · refine Or.inr fun x hx => ?_
          rw [image_triangle]
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
          rw [asOrderHom_faceMap]
          fin_cases k
          · exact Finset.mem_insert.2 (Or.inl ha0)
          · rw [if_pos h] at ha
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.2 ha))
        · refine Or.inl ⟨fun hx => ?_, srcVertex i, ?_, ?_, fun hx => ?_⟩
          · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hx
            rw [asOrderHom_faceMap] at hk
            fin_cases k
            · exact newVertex_ne_zero i hi (hk.symm.trans ha0)
            · rw [if_neg h] at ha
              have h' := congrArg Fin.val (ha.symm.trans hk)
              rw [Fin.val_one] at h'
              change 1 = i.val at h'
              omega
          · exact srcVertex_ne_zero i hi
          · exact (srcVertex_lt_newVertex i hi).ne
          · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hx
            exact Fin.succAbove_ne _ _ hk
      rw [hσφ _ _ (facesIn_mono le_sup_left _ hzmem)]
      refine (congrArg L ((ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ _) ⟨_, hzmem⟩) :)).mpr ?_
      by_cases h : i.val = 2
      · rw [if_pos h] at ha
        rw [app_edge i hi t φ₀ hφt le_rfl φ₀ rfl 1 _ hzmem ha0 ha]
        refine comp t ?_ (ht₀ ▸ he₂L)
        rw [ht₂, show srcEdge.{u} i = hornInitialEdge n from Subtype.ext (edge_ext rfl
          (Fin.ext (show i.val - 1 = ((1 : Fin (n + 3)) : ℕ) by rw [Fin.val_one]; omega)))]
        exact hd
      · rw [if_neg h] at ha
        have hz : (faceMap.{u} (Fin.succAboveOrderEmb (srcVertex i))).app _
            (hornInitialEdge.{u} n).1 =
            (stdSimplex.δ.{u} (newVertex i)).app _ (hornInitialEdge.{u} n).1 := by
          refine edge_ext (ha0.trans ?_) (ha.trans ?_)
          · exact (Fin.succAbove_ne_zero_zero (newVertex_ne_zero i hi)).symm
          · refine ((Fin.succAbove_of_castSucc_lt _ _ ?_).trans (Fin.ext ?_)).symm
            · show (1 : Fin (n + 3)).val < i.val
              rw [Fin.val_one]
              omega
            · show (1 : Fin (n + 3)).val = (1 : Fin (n + 4)).val
              rw [Fin.val_one, Fin.val_one]
        rw [show (⟨_, hzmem⟩ : (facesIn.{u} (given i hi) : SSet.{u}) _⦋1⦌) =
          ⟨_, hz ▸ hzmem⟩ from Subtype.ext hz, hφh _ (hornInitialEdge n) (hz ▸ hzmem)]
        exact hd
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
    have hbase : stdSimplex.map φ ≫ τ = stdSimplex.map (collapseFirst n) ≫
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
    rw [hbase] at hσ₀ ⊢
    exact hloc _ hd n σ₀ hσ₀ rfl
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
  have hsrc : i.predAbove ((srcVertex i).succAbove ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) = i := by
    refine (congrArg i.predAbove (Fin.succAbove_of_le_castSucc (srcVertex i) _ le_rfl)).trans ?_
    refine (Fin.predAbove_of_le_castSucc i _ ?_).trans (Fin.ext ?_)
    · exact show i.val - 1 + 1 ≤ i.val by omega
    · exact show i.val - 1 + 1 = i.val by omega
  refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_left (hle k) _)
    ⟨⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩, Finset.mem_univ _, ?_⟩
  show d - (φ.toOrderHom (i.predAbove ((srcVertex i).succAbove _))).val < _
  rw [hsrc]
  have := (φ.toOrderHom i).isLt
  simp only [Fin.lt_def, SimplexCategory.len_mk] at hlt this ⊢
  omega

/-- **Edges closed under composition that fill horns over their images are coCartesian**, for an
inner fibration with such lifts of all edges of the base (Lurie, *Higher topos theory*,
Proposition 2.4.2.8). -/
theorem isCoCartesianEdge_of_locally (hp : InnerFibration p)
    (hloc : ∀ e, L e → FillsHornsOverEdge p e)
    (lift : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ L e)
    (comp : ∀ t : X _⦋2⦌, L (X.δ 2 t) → L (X.δ 0 t) → L (X.δ 1 t))
    {e : X _⦋1⦌} (he : L e) : IsCoCartesianEdge p e := by
  have key : ∀ (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S),
      σ₀ ≫ p = Λ[n + 2, 0].ι ≫ τ → L (σ₀.app _ (hornInitialEdge n)) →
        ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ₀ τ hσ₀ hd
      have hid : stdSimplex.{u}.map (𝟙 ⦋n + 2⦌) ≫ τ = τ :=
        (congrArg (· ≫ τ) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp τ)
      obtain ⟨σ, hσ, hσp⟩ := LocallyCoCartesian.exists_fill hp hloc lift comp ih (𝟙 _) τ σ₀
        (hσ₀.trans (congrArg (_ ≫ ·) hid.symm)) hd
      exact ⟨σ, hσ, hσp.trans hid⟩
  exact fun n σ₀ τ hσ₀ hd => key n σ₀ τ hσ₀ (hd ▸ he)

/-- **An inner fibration with locally coCartesian lifts closed under composition is a coCartesian
fibration**. -/
theorem isCoCartesianFibration_of_locally (hp : InnerFibration p)
    (hloc : ∀ e, L e → FillsHornsOverEdge p e)
    (lift : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ L e)
    (comp : ∀ t : X _⦋2⦌, L (X.δ 2 t) → L (X.δ 0 t) → L (X.δ 1 t)) :
    IsCoCartesianFibration p :=
  ⟨hp, fun x f hf =>
    let ⟨e, h₁, h₂, h₃⟩ := lift x f hf
    ⟨e, h₁, h₂, isCoCartesianEdge_of_locally hp hloc lift comp h₃⟩⟩

end InfinityCat
