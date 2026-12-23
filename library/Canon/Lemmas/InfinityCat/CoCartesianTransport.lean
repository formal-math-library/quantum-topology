import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Transport along edges for coCartesian fibrations

For a coCartesian fibration `p : X ⟶ S` every edge `f : s ⟶ t` of the base has an associated
functor from the fibre over `s` to the fibre over `t`.

## Lifting cell by cell

* `SSet.Subcomplex.Pairing.RankFunction.exists_lift_of_cells`: for a subcomplex with a proper
  pairing in the sense of Moss and a rank function with values in `ℕ`, a lifting problem is
  solved by filling, stage by stage, the horns of the cells of the relative cell complex.
* `SSet.prodStdSimplex.cell_index_ne_last`, `SSet.prodStdSimplex.cell_map_app_of_index_eq_zero`:
  in the pairing for `(Λ[1, 0] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])` no horn has the last index, and the
  horns of index `0` have an edge `Δ[1] ⊗ {k}` as their edge from the vertex `0` to the
  vertex `1`.

## CoCartesian fibrations

* `InfinityCat.IsCoCartesianFibration.exists_horn_filler`: the horns that a coCartesian
  fibration can fill.
* `InfinityCat.IsCoCartesianFibration.exists_lift_unionProd_boundary`: lifting along the
  inclusion of `(Λ[1, 0] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])` into `Δ[1] ⊗ Δ[n]`, with coCartesian edges
  over the vertices.
* `InfinityCat.coCartesianArrows`, `InfinityCat.IsCoCartesianFibration.exists_lift_boundary`:
  the simplicial set of `p`-coCartesian edges, inside the internal hom from `Δ[1]` to `X`, has
  the right lifting property against boundary inclusions over the pairs of a vertex of `X` and
  an edge of `S` starting at its image.
* `InfinityCat.IsCoCartesianFibration.exists_transport_homotopy`,
  `InfinityCat.IsCoCartesianFibration.exists_coCartesian_homotopy`: a map `K ⟶ X` over the
  start of a homotopy of maps `K ⟶ S` extends to a homotopy over it with coCartesian
  components.
* `InfinityCat.IsCoCartesianFibration.exists_transport`: a map `K ⟶ X` over the source of an
  edge of `S` extends to a map `Δ[1] ⊗ K ⟶ X` over the edge with coCartesian components.
* `InfinityCat.IsCoCartesianFibration.exists_isAssociatedFunctor`: every edge of the base has
  an associated functor between the fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HomotopicalAlgebra

namespace SSet.Subcomplex.Pairing.RankFunction

variable {B : SSet.{u}} {A : B.Subcomplex} {P : A.Pairing} [P.IsProper] (f : P.RankFunction ℕ)

/-- One step of the cell-by-cell construction of a lift: a partial lift on a stage of the
filtration extends to the next stage once the horns of all cells of that rank can be filled. -/
lemma exists_lift_succ {E S : SSet.{u}} (p : E ⟶ S) (v : B ⟶ S) (j : ℕ)
    (l : (f.filtration j : SSet.{u}) ⟶ E) (hl : l ≫ p = (f.filtration j).ι ≫ v)
    (H : ∀ c : f.Cell j, ∃ σ : Δ[c.dim + 1] ⟶ E,
      c.horn.ι ≫ σ = c.mapHorn ≫ l ∧ σ ≫ p = c.map ≫ v) :
    ∃ l' : (f.filtration (Order.succ j) : SSet.{u}) ⟶ E,
      Subcomplex.homOfLE (f.filtration_monotone (Order.le_succ j)) ≫ l' = l ∧
        l' ≫ p = (f.filtration (Order.succ j)).ι ≫ v := by
  choose σ hσ₁ hσ₂ using H
  have hw : f.t j ≫ l = f.m j ≫ Sigma.desc σ := by
    refine Sigma.hom_ext _ _ fun c ↦ ?_
    rw [Cell.ι_t_assoc, Cell.ι_m_assoc, Sigma.ι_desc, hσ₁]
  refine ⟨(f.isPushout j).desc l (Sigma.desc σ) hw, (f.isPushout j).inl_desc _ _ _, ?_⟩
  apply (f.isPushout j).hom_ext
  · rw [(f.isPushout j).inl_desc_assoc, hl, Subcomplex.homOfLE_ι_assoc]
  · rw [(f.isPushout j).inr_desc_assoc]
    refine Sigma.hom_ext _ _ fun c ↦ ?_
    rw [Sigma.ι_desc_assoc, hσ₂, Cell.ι_b_assoc, Cell.mapToSucc_ι_assoc]

/-- Cell-by-cell construction of a lift along the inclusion of a subcomplex with a proper
pairing and a rank function with values in `ℕ`: a lifting problem against `p : E ⟶ S` has a
solution as soon as, for every partial solution on a stage of the filtration, the horns of all
cells attached at that stage can be filled compatibly. -/
theorem exists_lift_of_cells {E S : SSet.{u}} (p : E ⟶ S) (u : (A : SSet.{u}) ⟶ E) (v : B ⟶ S)
    (huv : u ≫ p = A.ι ≫ v)
    (H : ∀ (j : ℕ) (c : f.Cell j) (l : (f.filtration j : SSet.{u}) ⟶ E),
      Subcomplex.homOfLE (f.le_filtration j) ≫ l = u → l ≫ p = (f.filtration j).ι ≫ v →
        ∃ σ : Δ[c.dim + 1] ⟶ E, c.horn.ι ≫ σ = c.mapHorn ≫ l ∧ σ ≫ p = c.map ≫ v) :
    ∃ l : B ⟶ E, A.ι ≫ l = u ∧ l ≫ p = v := by
  -- the stages of the construction
  let Stage : ℕ → Type u := fun j ↦ {l : (f.filtration j : SSet.{u}) ⟶ E //
    Subcomplex.homOfLE (f.le_filtration j) ≫ l = u ∧ l ≫ p = (f.filtration j).ι ≫ v}
  have h0 : f.filtration 0 ≤ A := (f.filtration_bot).le
  let l₀ : Stage 0 := ⟨Subcomplex.homOfLE h0 ≫ u, by
    constructor
    · rw [← Category.assoc]
      exact Category.id_comp u
    · rw [Category.assoc, huv, Subcomplex.homOfLE_ι_assoc]⟩
  have step : ∀ (j : ℕ) (l : Stage j), ∃ l' : Stage (j + 1),
      Subcomplex.homOfLE (f.filtration_monotone (Nat.le_succ j)) ≫ l'.1 = l.1 := by
    intro j l
    obtain ⟨l', h₁, h₂⟩ := f.exists_lift_succ p v j l.1 l.2.2 (fun c ↦ H j c l.1 l.2.1 l.2.2)
    refine ⟨⟨l', ?_, h₂⟩, h₁⟩
    rw [← l.2.1, ← h₁, ← Category.assoc, Subcomplex.homOfLE_comp]
    rfl
  choose next hnext using step
  let seq : ∀ j, Stage j := fun j ↦ Nat.rec l₀ (fun j l ↦ next j l) j
  have hseq : ∀ i j (hij : i ≤ j),
      Subcomplex.homOfLE (f.filtration_monotone hij) ≫ (seq j).1 = (seq i).1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Category.id_comp _
    | succ j hij ih =>
      rw [← ih, ← hnext j (seq j), ← Category.assoc, Subcomplex.homOfLE_comp]
  let c := f.relativeCellComplex
  let s : Cocone c.F :=
    { pt := E
      ι :=
        { app := fun j ↦ (seq j).1
          naturality := fun i j φ ↦ by
            refine (hseq i j (leOfHom φ)).trans (Category.comp_id _).symm } }
  refine ⟨c.isColimit.desc s, ?_, ?_⟩
  · have h := c.isColimit.fac s 0
    calc A.ι ≫ c.isColimit.desc s
        = (Subcomplex.homOfLE (f.le_filtration 0) ≫ (f.filtration 0).ι) ≫
            c.isColimit.desc s := rfl
      _ = Subcomplex.homOfLE (f.le_filtration 0) ≫ (f.filtration 0).ι ≫ c.isColimit.desc s :=
          Category.assoc _ _ _
      _ = Subcomplex.homOfLE (f.le_filtration 0) ≫ (seq 0).1 := congrArg _ h
      _ = u := (seq 0).2.1
  · refine c.isColimit.hom_ext fun j ↦ ?_
    have h := c.isColimit.fac s j
    exact (congrArg (fun g ↦ g ≫ p) h).trans (seq j).2.2

end SSet.Subcomplex.Pairing.RankFunction

namespace SSet.Subcomplex.PairingCore

variable {X : SSet.{u}} {A : X.Subcomplex} (h : A.PairingCore)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- In the pairing of a pairing core, the index of the type (II) simplex of `s` as a face of its
type (I) simplex is the index recorded in the core. -/
lemma pairing_index_equivII [h.IsProper] (s : h.ι) :
    (h.pairing.isUniquelyCodimOneFace (h.equivII s)).index rfl = h.index s := by
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- In the pairing of a pairing core, the type (I) simplex paired with the type (II) simplex of
`s` is the simplex recorded in the core. -/
lemma pairing_simplex_equivII [h.IsProper] (s : h.ι) :
    ((h.pairing.p (h.equivII s)).val.cast
      (h.pairing.isUniquelyCodimOneFace (h.equivII s)).dim_eq).simplex = h.simplex s := by
  have key : ∀ (y : h.pairing.I) (_ : y = h.equivI s) (hd : y.val.dim = h.dim s + 1),
      (y.val.cast hd).simplex = h.simplex s := by
    rintro _ rfl hd
    rfl
  exact key _ (h.pairing_p_equivII s) _

end SSet.Subcomplex.PairingCore

namespace SSet.prodStdSimplex

open Subcomplex pairingCore

variable (n : ℕ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- In the pairing for `(Λ[1, 0] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])`, no cell is attached along a horn
whose missing face is the last one. -/
lemma cell_index_ne_last (f : (pairingCore.{u} (0 : Fin 1) n).pairing.RankFunction ℕ)
    {j : ℕ} (c : f.Cell j) : c.index ≠ Fin.last _ := by
  obtain ⟨y, hy⟩ := c
  obtain ⟨s, rfl⟩ := (pairingCore.{u} (0 : Fin 1) n).equivII.surjective y
  intro hc
  have h := ((pairingCore.{u} (0 : Fin 1) n).pairing_index_equivII s).symm.trans hc
  exact Fin.castSucc_ne_last _ h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- In the pairing for `(Λ[1, 0] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])`, a cell attached along a horn whose
missing face is the face of index `0` has, as its edge from the vertex `0` to the vertex `1`,
an edge of the form `Δ[1] ⊗ {k}`: the first coordinate goes from `0` to `1` and the second is
constant. -/
lemma cell_map_app_of_index_eq_zero (f : (pairingCore.{u} (0 : Fin 1) n).pairing.RankFunction ℕ)
    {j : ℕ} (c : f.Cell j) (hc : c.index = 0) (x : (Δ[c.dim + 1] : SSet.{u}) _⦋1⦌)
    (h0 : x 0 = 0) (h1 : x 1 = 1) :
    (c.map.app _ x).1 0 = 0 ∧ (c.map.app _ x).1 1 = 1 ∧
      (c.map.app _ x).2 0 = (c.map.app _ x).2 1 := by
  obtain ⟨y, hy⟩ := c
  obtain ⟨s, rfl⟩ := (pairingCore.{u} (0 : Fin 1) n).equivII.surjective y
  have hs : s.index = 0 := by
    have h := ((pairingCore.{u} (0 : Fin 1) n).pairing_index_equivII s).symm.trans hc
    exact Fin.castSucc_eq_zero_iff.1 h
  have hI := s.isIndex
  rw [hs] at hI
  obtain ⟨i1, i2, i3⟩ := (isIndex_succ _ _ 0).1 hI
  have hm := (pairingCore.{u} (0 : Fin 1) n).pairing_simplex_equivII s
  have hmap : Pairing.RankFunction.Cell.map (f := f) ⟨(pairingCore 0 n).equivII s, hy⟩ =
      yonedaEquiv.symm ((pairingCore 0 n).simplex s) := congrArg yonedaEquiv.symm hm
  rw [hmap]
  refine ⟨?_, ?_, ?_⟩
  · change ((pairingCore.{u} (0 : Fin 1) n).simplex s).1 (x 0) = 0
    rw [h0]
    exact i1
  · change ((pairingCore.{u} (0 : Fin 1) n).simplex s).1 (x 1) = 1
    rw [h1]
    exact i2
  · change ((pairingCore.{u} (0 : Fin 1) n).simplex s).2 (x 0) =
      ((pairingCore.{u} (0 : Fin 1) n).simplex s).2 (x 1)
    rw [h0, h1]
    exact i3.symm

end SSet.prodStdSimplex

namespace InfinityCat

section

variable {X S Y : SSet.{u}}

/-- The horn `Λ[1, 0]` consists of the vertex `0` of `Δ[1]` and its degeneracies. -/
lemma horn_one_zero_ι :
    (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι = const (stdSimplex.obj₀Equiv.symm 0) := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  obtain ⟨x, hx⟩ := x
  refine stdSimplex.ext _ _ fun j ↦ ?_
  change x j = 0
  have h2 : ∀ y : Fin (1 + 1), y = 0 ∨ y = 1 := by decide
  obtain h0 | h1 := h2 (x j)
  · exact h0
  · refine absurd ?_ hx
    rw [Set.eq_univ_iff_forall]
    intro k
    obtain rfl | rfl := h2 k
    · exact Or.inr rfl
    · exact Or.inl ⟨j, h1⟩

/-- The vertex `0` of `Δ[1]`, as a vertex of the horn `Λ[1, 0]`. -/
def hornZeroVertex : (Λ[1, 0] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff]
    intro h
    have h1 : (1 : Fin 2) ∈ Set.range (stdSimplex.asOrderHom
        (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))) ∪ {0} := h ▸ Set.mem_univ _
    obtain ⟨j, hj⟩ | h1 := h1
    · exact absurd (show (0 : Fin 2) = 1 from hj) (by decide)
    · exact absurd h1 (by decide)⟩

/-- Every simplex of the horn `Λ[1, 0]` is a degeneracy of its vertex. -/
lemma horn_one_zero_eq {n : SimplexCategoryᵒᵖ} (x : (Λ[1, 0] : SSet.{u}).obj n) :
    x = (Λ[1, 0] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op hornZeroVertex := by
  apply Subtype.ext
  exact (congrFun (congrArg (fun f : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] ↦ (f.app n : _ → _))
    horn_one_zero_ι) x)

/-- Two maps out of the horn `Λ[1, 0]` that agree on its vertex are equal. -/
lemma horn_one_zero_hom_ext {σ σ' : (Λ[1, 0] : SSet.{u}) ⟶ Y}
    (h : σ.app _ hornZeroVertex = σ'.app _ hornZeroVertex) : σ = σ' := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [horn_one_zero_eq x]
  exact (NatTrans.naturality_apply σ _ _).trans
    ((congrArg _ h).trans (NatTrans.naturality_apply σ' _ _).symm)

/-- Horn filling for a coCartesian fibration `p`: a horn `Λ[d + 1, i] ⟶ X` over a simplex of the
base, with `i` not the last vertex, can be filled if `i` is an inner vertex, or if `i = 0` and
either `d = 0` or the edge of the horn from the vertex `0` to the vertex `1` is sent to a
`p`-coCartesian edge. -/
lemma IsCoCartesianFibration.exists_horn_filler {p : X ⟶ S} (hp : IsCoCartesianFibration p)
    (d : ℕ) (i : Fin (d + 2)) (hi : i ≠ Fin.last _) (σ₀ : (Λ[d + 1, i] : SSet.{u}) ⟶ X)
    (τ : Δ[d + 1] ⟶ S) (h : σ₀ ≫ p = Λ[d + 1, i].ι ≫ τ)
    (hedge : i = 0 → ∀ x : (Λ[d + 1, i] : SSet.{u}) _⦋1⦌, x.1 0 = 0 → x.1 1 = 1 →
      IsCoCartesianEdge p (σ₀.app _ x)) :
    ∃ σ : Δ[d + 1] ⟶ X, Λ[d + 1, i].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  by_cases h0 : i = 0
  · subst h0
    obtain _ | m := d
    · obtain ⟨e, he₁, he₂, -⟩ := hp.2 (σ₀.app _ hornZeroVertex) (SSet.yonedaEquiv τ) (by
        rw [δ_one_yonedaEquiv]
        exact congrFun (congrArg (fun g : (Λ[1, 0] : SSet.{u}) ⟶ S ↦ (g.app (op ⦋0⦌) : _ → _))
          h.symm) hornZeroVertex)
      refine ⟨SSet.yonedaEquiv.symm e, horn_one_zero_hom_ext ?_, ?_⟩
      · exact (yonedaEquiv_symm_app_zero e).trans he₁
      · rw [SSet.yonedaEquiv_symm_comp, he₂, Equiv.symm_apply_apply]
    · exact hedge rfl (hornInitialEdge m) rfl rfl m σ₀ τ h rfl
  · have : HasLiftingProperty (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι p :=
      hp.1.mem _ (horn_ι_mem_innerHornInclusions (Fin.pos_of_ne_zero h0)
        (Fin.lt_last_iff_ne_last.2 hi))
    have sq : CommSq σ₀ Λ[d + 1, i].ι p τ := ⟨h⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end

section

variable {X S Y : SSet.{u}}

open SSet.Subcomplex in
/-- Lifting against a coCartesian fibration `p` along the inclusion of
`(Λ[1, 0] ⊗ Δ[n + 1]) ∪ (Δ[1] ⊗ ∂Δ[n + 1])` into `Δ[1] ⊗ Δ[n + 1]`: a lifting problem has a
solution as soon as the edges `Δ[1] ⊗ {k}`, for the vertices `k` of `∂Δ[n + 1]`, are sent to
`p`-coCartesian edges. -/
theorem IsCoCartesianFibration.exists_lift_unionProd {p : X ⟶ S} (hp : IsCoCartesianFibration p)
    (n : ℕ) (u : (unionProd.{u} Λ[1, 0] ∂Δ[n + 1] : SSet.{u}) ⟶ X) (v : Δ[1] ⊗ Δ[n + 1] ⟶ S)
    (huv : u ≫ p = (unionProd.{u} Λ[1, 0] ∂Δ[n + 1]).ι ≫ v)
    (hedge : ∀ k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1] ≫ u))) :
    ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ X, (unionProd.{u} Λ[1, 0] ∂Δ[n + 1]).ι ≫ l = u ∧ l ≫ p = v := by
  let f := (prodStdSimplex.pairingCore.{u} (0 : Fin 1) (n + 1)).pairing.rankFunction
  refine f.exists_lift_of_cells p u v huv fun j c l hl₁ hl₂ ↦ ?_
  refine hp.exists_horn_filler c.dim c.index (prodStdSimplex.cell_index_ne_last (n + 1) f c)
    (c.mapHorn ≫ l) (c.map ≫ v) ?_ ?_
  · rw [Category.assoc, hl₂, Pairing.RankFunction.Cell.mapHorn_ι_assoc]
  · intro hc x hx0 hx1
    obtain ⟨w1, w2, w3⟩ := prodStdSimplex.cell_map_app_of_index_eq_zero (n + 1) f c hc x.1 hx0 hx1
    let k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n ((c.map.app _ x.1).2 0)
    have key : (c.mapHorn ≫ l).app _ x = SSet.yonedaEquiv
        (lift (𝟙 Δ[1]) (const k) ≫ unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1] ≫ u) := by
      rw [← hl₁, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, NatTrans.comp_app,
        ConcreteCategory.comp_apply]
      refine congrArg (l.app _) (Subtype.ext ?_)
      change c.map.app _ x.1 = ((lift (𝟙 Δ[1]) (const k) ≫ unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1]) ≫
        (unionProd.{u} Λ[1, 0] ∂Δ[n + 1]).ι).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))
      refine Prod.ext (stdSimplex.ext _ _ fun i ↦ ?_) (stdSimplex.ext _ _ fun i ↦ ?_)
      · fin_cases i
        · exact w1
        · exact w2
      · fin_cases i
        · rfl
        · exact w3.symm
    rw [key]
    exact hedge k

end

section

variable {X S Y : SSet.{u}}

/-- The identity of `Z ⊗ Δ[0]` factors through the first projection. -/
lemma fst_lift_id_const (Z : SSet.{u}) (pt : (Δ[0] : SSet.{u}) _⦋0⦌) :
    fst Z Δ[0] ≫ lift (𝟙 Z) (const pt) = 𝟙 (Z ⊗ Δ[0]) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

open SSet.Subcomplex in
/-- Lifting against a coCartesian fibration `p` along the inclusion of `Λ[1, 0] ⊗ Δ[0]` into
`Δ[1] ⊗ Δ[0]`: every lifting problem has a solution that is a `p`-coCartesian edge. -/
theorem IsCoCartesianFibration.exists_lift_unionProd_zero {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) (u : (unionProd.{u} Λ[1, 0] ∂Δ[0] : SSet.{u}) ⟶ X)
    (v : Δ[1] ⊗ Δ[0] ⟶ S) (huv : u ≫ p = (unionProd.{u} Λ[1, 0] ∂Δ[0]).ι ≫ v) :
    ∃ l : Δ[1] ⊗ Δ[0] ⟶ X, (unionProd.{u} Λ[1, 0] ∂Δ[0]).ι ≫ l = u ∧ l ≫ p = v ∧
      ∀ k : (Δ[0] : SSet.{u}) _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ l)) := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g : (Λ[1, 0] : SSet.{u}) ⟶ X := lift (𝟙 _) (const pt) ≫ unionProd.ι₂ Λ[1, 0] ∂Δ[0] ≫ u
  have hg : g ≫ p = Λ[1, 0].ι ≫ lift (𝟙 Δ[1]) (const pt) ≫ v := by
    have h1 : lift (𝟙 (Λ[1, 0] : SSet.{u})) (const pt) ≫ (Λ[1, 0].ι ▷ Δ[0]) =
        Λ[1, 0].ι ≫ lift (𝟙 Δ[1]) (const pt) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp, Category.assoc,
          lift_fst, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    change (lift (𝟙 _) (const pt) ≫ unionProd.ι₂ Λ[1, 0] ∂Δ[0] ≫ u) ≫ p = _
    rw [Category.assoc, Category.assoc, huv, unionProd.ι₂_ι_assoc, reassoc_of% h1]
  obtain ⟨e, he₁, he₂, he₃⟩ := hp.2 (g.app _ hornZeroVertex)
    (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const pt) ≫ v)) (by
      rw [δ_one_yonedaEquiv]
      exact (congrFun (congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ S ↦ (φ.app (op ⦋0⦌) : _ → _))
        hg) hornZeroVertex).symm)
  refine ⟨fst _ _ ≫ SSet.yonedaEquiv.symm e, ?_, ?_, fun k ↦ ?_⟩
  · apply (unionProd.isPushout Λ[1, 0] ∂Δ[0]).hom_ext
    · refine hom_ext_of_forall_isEmpty (fun Δ ↦ ⟨fun x ↦ ?_⟩) _ _
      have h3 : ∀ B : (Δ[0] : SSet.{u}).Subcomplex, B = ⊥ → (B : SSet.{u}).obj Δ → False := by
        rintro _ rfl y
        exact y.2
      exact h3 _ boundary_zero x.2
    · rw [← Category.id_comp (unionProd.ι₂ Λ[1, 0] ∂Δ[0]), ← fst_lift_id_const _ pt]
      simp only [Category.assoc]
      congr 1
      refine horn_one_zero_hom_ext ?_
      refine Eq.trans ?_ he₁
      rw [unionProd.ι₂_ι_assoc]
      have : lift (𝟙 (Λ[1, 0] : SSet.{u})) (const pt) ≫ (Λ[1, 0].ι ▷ Δ[0]) ≫
          fst Δ[1] Δ[0] ≫ SSet.yonedaEquiv.symm e = Λ[1, 0].ι ≫ SSet.yonedaEquiv.symm e := by
        rw [whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]
      rw [this]
      exact yonedaEquiv_symm_app_zero e
  · rw [Category.assoc, SSet.yonedaEquiv_symm_comp, he₂, Equiv.symm_apply_apply,
      ← Category.assoc, fst_lift_id_const, Category.id_comp]
  · rw [lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
    exact he₃

end

section

variable {X S Y : SSet.{u}}

open SSet.Subcomplex in
/-- Lifting against a coCartesian fibration `p` along the inclusion of
`(Λ[1, 0] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])` into `Δ[1] ⊗ Δ[n]`: if the edges `Δ[1] ⊗ {k}`, for the
vertices `k` of `∂Δ[n]`, are sent to `p`-coCartesian edges, then a lifting problem has a
solution that sends the edges `Δ[1] ⊗ {k}`, for all vertices `k` of `Δ[n]`, to `p`-coCartesian
edges. -/
theorem IsCoCartesianFibration.exists_lift_unionProd_boundary {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) (n : ℕ)
    (u : (unionProd.{u} Λ[1, 0] ∂Δ[n] : SSet.{u}) ⟶ X) (v : Δ[1] ⊗ Δ[n] ⟶ S)
    (huv : u ≫ p = (unionProd.{u} Λ[1, 0] ∂Δ[n]).ι ≫ v)
    (hedge : ∀ k : (∂Δ[n] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ unionProd.ι₁ Λ[1, 0] ∂Δ[n] ≫ u))) :
    ∃ l : Δ[1] ⊗ Δ[n] ⟶ X, (unionProd.{u} Λ[1, 0] ∂Δ[n]).ι ≫ l = u ∧ l ≫ p = v ∧
      ∀ k : (Δ[n] : SSet.{u}) _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ l)) := by
  obtain _ | m := n
  · exact hp.exists_lift_unionProd_zero u v huv
  · obtain ⟨l, hl₁, hl₂⟩ := hp.exists_lift_unionProd m u v huv hedge
    refine ⟨l, hl₁, hl₂, fun k ↦ ?_⟩
    let k' : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ := ⟨k, by simp [boundary_obj_eq_univ]⟩
    have h : lift (𝟙 Δ[1]) (const k) ≫ l =
        lift (𝟙 Δ[1]) (const k') ≫ unionProd.ι₁ Λ[1, 0] ∂Δ[m + 1] ≫ u := by
      rw [← hl₁, unionProd.ι₁_ι_assoc, lift_whiskerLeft_assoc, const_comp]
      rfl
    rw [h]
    exact hedge k'

end

section

open MonoidalClosed

variable {X S : SSet.{u}}

/-- The edge of `X` classified by a vertex of the internal hom from `Δ[1]` to `X`. -/
noncomputable def ihomEdge (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const v) ≫ (ihom.ev Δ[1]).app X)

/-- The edge classified by the image of a vertex `k` under a map `g` into the internal hom
from `Δ[1]` is the restriction of the uncurried map to `Δ[1] ⊗ {k}`. -/
lemma ihomEdge_app {K : SSet.{u}} (g : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (k : K _⦋0⦌) :
    ihomEdge (g.app _ k) =
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ MonoidalClosed.uncurry g) := by
  rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, const_comp]
  rfl

variable (p : X ⟶ S)

/-- The simplicial subset of the internal hom from `Δ[1]` to `X` spanned by the vertices that
classify `p`-coCartesian edges. -/
noncomputable def coCartesianArrows : ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex :=
  fullSubcomplex _ {v | IsCoCartesianEdge p (ihomEdge v)}

end

section

open MonoidalClosed

variable {X S : SSet.{u}} {p : X ⟶ S}

open SSet.Subcomplex in
/-- For a coCartesian fibration `p : X ⟶ S`, the simplicial set of `p`-coCartesian edges has the
right lifting property against the boundary inclusions over the simplicial set of pairs of a
vertex of `X` and an edge of `S` starting at its image. -/
theorem IsCoCartesianFibration.exists_lift_boundary (hp : IsCoCartesianFibration p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι p)
    (n : ℕ) (t : (∂Δ[n] : SSet.{u}) ⟶ (coCartesianArrows p : SSet.{u})) (b : Δ[n] ⟶ sq₁₃.pt)
    (h : t ≫ (coCartesianArrows p).ι ≫ sq₁₃.π = ∂Δ[n].ι ≫ b) :
    ∃ l : Δ[n] ⟶ (coCartesianArrows p : SSet.{u}),
      ∂Δ[n].ι ≫ l = t ∧ l ≫ (coCartesianArrows p).ι ≫ sq₁₃.π = b := by
  suffices H : ∃ l : Δ[n] ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      ∂Δ[n].ι ≫ l = t ≫ (coCartesianArrows p).ι ∧ l ≫ sq₁₃.π = b ∧
        ∀ k : (Δ[n] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p (ihomEdge (l.app _ k)) by
    obtain ⟨l, h₁, h₂, h₃⟩ := H
    refine ⟨Subcomplex.lift l (range_le_fullSubcomplex l h₃), ?_, ?_⟩
    · apply (cancel_mono (coCartesianArrows p).ι).1
      exact (Category.assoc _ _ _).trans h₁
    · exact (Category.assoc _ _ _).symm.trans h₂
  let sq₁₂ := Subcomplex.unionProd.pushoutObjObj.{u} Λ[1, 0] ∂Δ[n]
  let adj := MonoidalClosed.internalHomAdjunction₂ (C := SSet.{u})
  let Q : (Δ[1] ⊗ Δ[n] ⟶ X) → Prop := fun l' ↦ ∀ k : (Δ[n] : SSet.{u}) _⦋0⦌,
    IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ l'))
  have key : ∀ β : Arrow.mk (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ⟶ Arrow.mk sq₁₃.π,
      (∃ l' : Δ[1] ⊗ Δ[n] ⟶ X, sq₁₂.ι ≫ l' = ((adj.arrowHomEquiv sq₁₂ sq₁₃).symm β).left ∧
        l' ≫ p = ((adj.arrowHomEquiv sq₁₂ sq₁₃).symm β).right ∧ Q l') →
      ∃ l : Δ[n] ⟶ (ihom (Δ[1] : SSet.{u})).obj X, ∂Δ[n].ι ≫ l = β.left ∧
        l ≫ sq₁₃.π = β.right ∧ Q (MonoidalClosed.uncurry l) := by
    rintro β ⟨l', h₁, h₂, hQ⟩
    obtain ⟨α, rfl⟩ := (adj.arrowHomEquiv sq₁₂ sq₁₃).surjective β
    rw [Equiv.symm_apply_apply] at h₁ h₂
    let ls := adj.liftStructEquiv sq₁₂ sq₁₃ α ⟨l', h₁, h₂⟩
    refine ⟨ls.l, ls.fac_left, ls.fac_right, ?_⟩
    have : MonoidalClosed.uncurry ls.l = l' := MonoidalClosed.uncurry_curry l'
    rw [this]
    exact hQ
  have hw : (t ≫ (coCartesianArrows p).ι) ≫ sq₁₃.π = ∂Δ[n].ι ≫ b :=
    (Category.assoc _ _ _).trans h
  let β : Arrow.mk (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ⟶ Arrow.mk sq₁₃.π :=
    Arrow.homMk (t ≫ (coCartesianArrows p).ι) b hw
  let α := (adj.arrowHomEquiv sq₁₂ sq₁₃).symm β
  have hα : α.left ≫ p = sq₁₂.ι ≫ α.right := Arrow.w α
  have hinl : unionProd.ι₁ Λ[1, 0] ∂Δ[n] ≫ α.left =
      MonoidalClosed.uncurry (t ≫ (coCartesianArrows p).ι) :=
    adj.inl_arrowHomEquiv_symm_apply_left sq₁₂ sq₁₃ β
  obtain ⟨l', hl₁, hl₂, hl₃⟩ := hp.exists_lift_unionProd_boundary n α.left α.right hα (by
    intro k
    rw [hinl, ← ihomEdge_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 (t.app _ k).2)
  obtain ⟨l, h₁, h₂, h₃⟩ := key β ⟨l', hl₁, hl₂, hl₃⟩
  refine ⟨l, h₁, h₂, fun k ↦ ?_⟩
  rw [ihomEdge_app]
  exact h₃ k

end

section

open MonoidalClosed MorphismProperty

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- Transport along a homotopy for a coCartesian fibration `p : X ⟶ S`: a map `a : K ⟶ X` lying
over the restriction to the vertex `0` of a map `H : Δ[1] ⊗ K ⟶ S` extends to a map
`Δ[1] ⊗ K ⟶ X` lying over `H` whose restrictions to the edges `Δ[1] ⊗ {k}` are
`p`-coCartesian. -/
theorem IsCoCartesianFibration.exists_transport_homotopy (hp : IsCoCartesianFibration p)
    {K : SSet.{u}} (a : K ⟶ X) (H : Δ[1] ⊗ K ⟶ S)
    (hH : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ H = a ≫ p) :
    ∃ l : Δ[1] ⊗ K ⟶ X, l ≫ p = H ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ l = a ∧
        ∀ k : K _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ l)) := by
  let i₀ := (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i₀ p
  have hq : (monomorphisms SSet.{u}).rlp ((coCartesianArrows p).ι ≫ sq₁₃.π) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨l, h₁, h₂⟩ := hp.exists_lift_boundary sq₁₃ n t b sq.w
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩
  have hcompat : MonoidalClosed.curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) ≫
      (ihom (Λ[1, 0] : SSet.{u})).map p =
      MonoidalClosed.curry H ≫ (MonoidalClosed.pre i₀).app S := by
    have e : (snd (Λ[1, 0] : SSet.{u}) K ≫ a) ≫ p = (i₀ ▷ K) ≫ H := by
      have hi₀ : i₀ = const (stdSimplex.obj₀Equiv.symm 0) := horn_one_zero_ι
      have hw : i₀ ▷ K = snd (Λ[1, 0] : SSet.{u}) K ≫
          lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [whiskerRight_fst, hi₀, comp_const, Category.assoc, lift_fst, comp_const]
        · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
      rw [Category.assoc, ← hH, hw, Category.assoc]
    exact (MonoidalClosed.curry_natural_right _ p).symm.trans
      ((congrArg MonoidalClosed.curry e).trans (MonoidalClosed.curry_pre_app i₀ _).symm)
  let bK : K ⟶ sq₁₃.pt := sq₁₃.isPullback.lift _ _ hcompat
  have hb₁ : bK ≫ sq₁₃.fst = MonoidalClosed.curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) :=
    sq₁₃.isPullback.lift_fst _ _ _
  have hb₂ : bK ≫ sq₁₃.snd = MonoidalClosed.curry H :=
    sq₁₃.isPullback.lift_snd _ _ _
  have : HasLiftingProperty (initial.to K) ((coCartesianArrows p).ι ≫ sq₁₃.π) :=
    hq _ (monomorphisms.infer_property _)
  have sq : CommSq (initial.to (coCartesianArrows p : SSet.{u})) (initial.to K)
      ((coCartesianArrows p).ι ≫ sq₁₃.π) bK := ⟨initialIsInitial.hom_ext _ _⟩
  let l : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X := sq.lift ≫ (coCartesianArrows p).ι
  have hl : l ≫ sq₁₃.π = bK := (Category.assoc _ _ _).trans sq.fac_right
  refine ⟨MonoidalClosed.uncurry l, ?_, ?_, fun k ↦ ?_⟩
  · have e₂ : l ≫ (ihom (Δ[1] : SSet.{u})).map p = MonoidalClosed.curry H :=
      (congrArg (l ≫ ·) sq₁₃.π_snd.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ sq₁₃.snd) hl).trans hb₂))
    exact (MonoidalClosed.uncurry_natural_right l p).symm.trans
      ((congrArg MonoidalClosed.uncurry e₂).trans (MonoidalClosed.uncurry_curry _))
  · have e₁ : l ≫ (MonoidalClosed.pre i₀).app X =
        MonoidalClosed.curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) :=
      (congrArg (l ≫ ·) sq₁₃.π_fst.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ sq₁₃.fst) hl).trans hb₁))
    have h' : (i₀ ▷ K) ≫ MonoidalClosed.uncurry l = snd (Λ[1, 0] : SSet.{u}) K ≫ a :=
      (MonoidalClosed.uncurry_pre_app X l i₀).symm.trans
        ((congrArg MonoidalClosed.uncurry e₁).trans (MonoidalClosed.uncurry_curry _))
    have h'' : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) =
        lift (const hornZeroVertex) (𝟙 K) ≫ (i₀ ▷ K) := by
      rw [lift_whiskerRight, const_comp]
      rfl
    rw [h'', Category.assoc, h', lift_snd_assoc, Category.id_comp]
  · rw [← ihomEdge_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 (sq.lift.app _ k).2

/-- Transport along an edge for a coCartesian fibration `p : X ⟶ S`: a map `a : K ⟶ X` lying
over the source of an edge `g` of `S` extends to a map `Δ[1] ⊗ K ⟶ X` lying over `g` whose
restrictions to the edges `Δ[1] ⊗ {k}` are `p`-coCartesian. -/
theorem IsCoCartesianFibration.exists_transport (hp : IsCoCartesianFibration p) {K : SSet.{u}}
    (a : K ⟶ X) (g : Δ[1] ⟶ S) (hag : a ≫ p = const (g.app _ (stdSimplex.obj₀Equiv.symm 0))) :
    ∃ l : Δ[1] ⊗ K ⟶ X, l ≫ p = fst Δ[1] K ≫ g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ l = a ∧
        ∀ k : K _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ l)) :=
  hp.exists_transport_homotopy a (fst Δ[1] K ≫ g) (by rw [lift_fst_assoc, const_comp, hag])

/-- Transport along a homotopy for a coCartesian fibration `p : X ⟶ S`, with the cylinder
written as `K ⊗ Δ[1]`: a map `a : K ⟶ X` lying over the restriction to the vertex `0` of a
map `H : K ⊗ Δ[1] ⟶ S` extends to a map `K ⊗ Δ[1] ⟶ X` lying over `H` whose restrictions to
the edges `{k} ⊗ Δ[1]` are `p`-coCartesian. -/
theorem IsCoCartesianFibration.exists_coCartesian_homotopy (hp : IsCoCartesianFibration p)
    {K : SSet.{u}} (a : K ⟶ X) (H : K ⊗ Δ[1] ⟶ S) (hH : ι₀ ≫ H = a ≫ p) :
    ∃ G : K ⊗ Δ[1] ⟶ X, G ≫ p = H ∧ ι₀ ≫ G = a ∧
      ∀ k : K _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G)) := by
  have hswap : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
      lift (snd Δ[1] K) (fst Δ[1] K) = ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_snd, ι₀_fst]
    · rw [Category.assoc, lift_snd, lift_fst, ι₀_snd]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := hp.exists_transport_homotopy a
    (lift (snd Δ[1] K) (fst Δ[1] K) ≫ H)
    (by rw [← Category.assoc, hswap, hH])
  refine ⟨lift (snd _ _) (fst _ _) ≫ l, ?_, ?_, fun k ↦ ?_⟩
  · rw [Category.assoc, hl₁, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
      Category.id_comp]
  · rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
    exact hl₂
  · have hk : lift (const k) (𝟙 Δ[1]) ≫ lift (snd _ _) (fst _ _) ≫ l =
        lift (𝟙 Δ[1]) (const k) ≫ l := by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
    rw [hk]
    exact hl₃ k

end

section

variable {X S : SSet.{u}}

/-- For a coCartesian fibration `p : X ⟶ S`, every edge `f : s ⟶ t` of the base has an
associated functor from the fibre over `s` to the fibre over `t`. -/
theorem IsCoCartesianFibration.exists_isAssociatedFunctor {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) {s t : S _⦋0⦌} (f : Edge s t) :
    ∃ F : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u}), IsAssociatedFunctor p f F := by
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := hp.exists_transport (fibre p s).ι (SSet.yonedaEquiv.symm f.edge)
    (by rw [yonedaEquiv_symm_app_zero, f.src_eq, fibre_ι_comp])
  let h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ l
  have h₁ : (ι₁ ≫ h) ≫ p = const t := by
    change (ι₁ ≫ lift (snd _ _) (fst _ _) ≫ l) ≫ p = const t
    rw [Category.assoc, Category.assoc, hl₁, lift_fst_assoc, ← Category.assoc, ι₁_snd,
      const_comp, yonedaEquiv_symm_app_one, f.tgt_eq]
  refine ⟨Subcomplex.lift (ι₁ ≫ h) (range_le_fibre p t _ h₁), h, ⟨?_, fun k ↦ ?_⟩, ?_, rfl⟩
  · change (lift (snd _ _) (fst _ _) ≫ l) ≫ p = _
    rw [Category.assoc, hl₁, lift_fst_assoc]
  · have hk : lift (const k) (𝟙 Δ[1]) ≫ h = lift (𝟙 Δ[1]) (const k) ≫ l := by
      change lift (const k) (𝟙 Δ[1]) ≫ lift (snd _ _) (fst _ _) ≫ l = _
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
    rw [hk]
    exact hl₃ k
  · change ι₀ ≫ lift (snd _ _) (fst _ _) ≫ l = _
    rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
    exact hl₂

end

end InfinityCat
