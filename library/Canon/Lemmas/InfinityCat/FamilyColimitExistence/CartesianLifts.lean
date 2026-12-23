import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport
import Canon.Lemmas.InfinityCat.TerminalArrowHorn

/-!
# Cartesian lifts from right adjoints of transport

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory, `T` a functor associated to an
edge `f : s ⟶ t` and `α : T x ⟶ y` a terminal arrow.  The composite of the coCartesian edge
`x ⟶ T x` with `α` is then a Cartesian edge over `f`, so `p` is a Cartesian fibration as soon as
all transports have right adjoints (Lurie, *Higher topos theory*, Corollary 5.2.2.5).

A horn on such an edge is first pushed onto the image of its last edge, then, along the edge
`f`, into the fibre over `t`, where it is filled by the terminal arrow; both cylinders are
constant or invertible at the last vertices, so the fillers are carried back.

## Main results

* `InfinityCat.CartesianLifts.isCartesianEdge_of_isTerminalArrow`: the criterion.
* `InfinityCat.HasRightAdjointTransport`: transports have right adjoints.
* `InfinityCat.exists_isCartesianEdge_of_adjunction`: the Cartesian lift.
* `InfinityCat.isCoCartesianFibration_op_of_adjunctions`: the Cartesian fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

namespace CartesianLifts

variable {n : ℕ}

/-- The vertices from the start to the end of the last edge of a simplex. -/
def lastEdgeVertices (n : ℕ) : Fin 2 →o Fin (n + 3) where
  toFun i := if i = 0 then (Fin.last (n + 1)).castSucc else Fin.last (n + 2)
  monotone' i j h := by
    dsimp only
    split_ifs with hi hj
    · exact le_rfl
    · exact Fin.le_last _
    · exact absurd (le_antisymm (by assumption ▸ h) (Fin.zero_le _)) hi
    · exact le_rfl

/-- The collapse of a simplex onto its last edge. -/
def lastCollapse (n : ℕ) : Fin (n + 3) →o Fin 2 where
  toFun i := if i = Fin.last (n + 2) then 1 else 0
  monotone' i j h := by
    dsimp only
    split_ifs with hi hj
    · exact le_rfl
    · exact absurd (le_antisymm (Fin.le_last _) (hi ▸ h)) hj
    · exact Fin.zero_le _
    · exact le_rfl

/-- The push of a simplex onto its last edge, that fixes this edge. -/
def lastEdgePush (n : ℕ) : Fin 2 × Fin (n + 3) →o Fin (n + 3) where
  toFun x := if x.1 = 0 then x.2 else max x.2 (Fin.last (n + 1)).castSucc
  monotone' x y h := by
    dsimp only
    split_ifs with hx hy hy
    · exact h.2
    · exact le_max_of_le_left h.2
    · exact absurd (le_antisymm (hy ▸ h.1) (Fin.zero_le _)) hx
    · exact max_le_max h.2 le_rfl

/-- The maximum of the time and the collapse onto the last edge. -/
def collapseTime (n : ℕ) : Fin 2 × Fin (n + 3) →o Fin 2 where
  toFun x := max x.1 (lastCollapse n x.2)
  monotone' _ _ h := max_le_max h.1 ((lastCollapse n).monotone h.2)

/-- The collapse, as a map of simplices. -/
noncomputable abbrev collapse (n : ℕ) : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk (lastCollapse n))

/-- The inclusion of the last edge. -/
noncomputable abbrev lastEdgeIncl (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2] :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk (lastEdgeVertices n))

/-- The last edge, in the horn of last index. -/
noncomputable abbrev lastEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Λ[n + 2, Fin.last (n + 2)] :=
  SSet.yonedaEquiv.symm (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
    (Fin.last (n + 2)) (Fin.le_last _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      exact Finset.card_le_two.trans (by omega)))

/-- The last edge of the horn is the last edge of the simplex. -/
theorem lastEdge_ι :
    lastEdge n ≫ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι =
      lastEdgeIncl n := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  fin_cases i <;> rfl

/-- The last edge is a section of the collapse. -/
theorem lastEdgeIncl_collapse : lastEdgeIncl.{u} n ≫ collapse n = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  change lastCollapse n (lastEdgeVertices n (stdSimplex.asOrderHom x l)) =
    stdSimplex.asOrderHom x l
  generalize stdSimplex.asOrderHom x l = v
  fin_cases v
  · exact if_neg (Fin.castSucc_lt_last _).ne
  · exact if_pos rfl

/-- The push starts at the identity. -/
theorem endIncl_zero_push : endIncl 0 Δ[n + 2] ≫ mapOfPair.{u} (lastEdgePush n) = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  change (if (0 : Fin 2) = 0 then stdSimplex.asOrderHom x l
    else max (stdSimplex.asOrderHom x l) (Fin.last (n + 1)).castSucc) = stdSimplex.asOrderHom x l
  exact if_pos rfl

/-- The push ends on the last edge, at the collapse. -/
theorem endIncl_one_push :
    endIncl 1 Δ[n + 2] ≫ mapOfPair.{u} (lastEdgePush n) = collapse n ≫ lastEdgeIncl n := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  change (if (1 : Fin 2) = 0 then stdSimplex.asOrderHom x l
      else max (stdSimplex.asOrderHom x l) (Fin.last (n + 1)).castSucc) =
    lastEdgeVertices n (lastCollapse n (stdSimplex.asOrderHom x l))
  rw [if_neg (by decide)]
  generalize stdSimplex.asOrderHom x l = v
  change _ = lastEdgeVertices n (if v = Fin.last (n + 2) then 1 else 0)
  split_ifs with hv
  · subst hv
    exact max_eq_left (Fin.le_last _)
  · refine max_eq_right ?_
    have := Fin.val_lt_last hv
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]
    omega

/-- The push fixes the last edge. -/
theorem whiskerLeft_lastEdgeIncl_push :
    (Δ[1] : SSet.{u}) ◁ lastEdgeIncl n ≫ mapOfPair (lastEdgePush n) =
      snd _ _ ≫ lastEdgeIncl n := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  change lastEdgePush n (stdSimplex.asOrderHom x.1 l,
    lastEdgeVertices n (stdSimplex.asOrderHom x.2 l)) =
      lastEdgeVertices n (stdSimplex.asOrderHom x.2 l)
  generalize stdSimplex.asOrderHom x.1 l = a
  generalize stdSimplex.asOrderHom x.2 l = b
  change (if a = 0 then lastEdgeVertices n b
    else max (lastEdgeVertices n b) (Fin.last (n + 1)).castSucc) = lastEdgeVertices n b
  split_ifs
  · rfl
  · fin_cases b
    · exact max_eq_left le_rfl
    · exact max_eq_left (Fin.le_last _)

/-- The maximum starts at the collapse. -/
theorem endIncl_zero_collapseTime :
    endIncl 0 Δ[n + 2] ≫ mapOfPair.{u} (collapseTime n) = collapse n := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  exact max_eq_right (Fin.zero_le _)

/-- The maximum ends at the vertex `1`. -/
theorem endIncl_one_collapseTime :
    endIncl 1 Δ[n + 2] ≫ mapOfPair.{u} (collapseTime n) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  exact max_eq_left (Fin.le_last _)

/-- On the last face the maximum is the time. -/
theorem whiskerLeft_δ_last_collapseTime :
    (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (Fin.last (n + 2)) ≫ mapOfPair (collapseTime n) =
      fst _ _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  change max (stdSimplex.asOrderHom x.1 l) (lastCollapse n
    (stdSimplex.asOrderHom ((stdSimplex.δ (Fin.last (n + 2))).app d x.2) l)) = _
  rw [asOrderHom_δ_last_app]
  refine max_eq_left (le_of_eq_of_le (if_neg (Fin.castSucc_lt_last _).ne) (Fin.zero_le _))

/-- On the last edge the maximum is the square onto the triangle, collapsed. -/
theorem whiskerLeft_lastEdgeIncl_collapseTime :
    (Δ[1] : SSet.{u}) ◁ lastEdgeIncl n ≫ mapOfPair (collapseTime n) =
      squareOntoTriangle ≫ stdSimplex.σ 1 := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  change max (stdSimplex.asOrderHom x.1 l) (lastCollapse n
    (lastEdgeVertices n (stdSimplex.asOrderHom x.2 l))) =
      Fin.predAbove 1 (if stdSimplex.asOrderHom x.2 l = 1 then (2 : Fin 3)
        else (stdSimplex.asOrderHom x.1 l).castSucc)
  generalize stdSimplex.asOrderHom x.1 l = a
  generalize stdSimplex.asOrderHom x.2 l = b
  fin_cases b
  · rw [show lastCollapse n (lastEdgeVertices n (⟨0, by omega⟩ : Fin 2)) = 0 from
      if_neg (Fin.castSucc_lt_last _).ne]
    fin_cases a <;> rfl
  · rw [show lastCollapse n (lastEdgeVertices n (⟨1, by omega⟩ : Fin 2)) = 1 from if_pos rfl]
    fin_cases a <;> rfl

/-- A map that meets the last face only in its boundary. -/
theorem last_le_of_notMem_horn {k : ℕ} (b : (Δ[n + 2] : SSet.{u}) _⦋k⦌)
    (hb : b ∉ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋k⦌)) :
    ((Fin.last (n + 1)).castSucc : Fin (n + 3)) ≤ stdSimplex.asOrderHom b (Fin.last k) := by
  have h : Set.range (stdSimplex.asOrderHom b) ∪ {Fin.last (n + 2)} = Set.univ :=
    not_not.1 fun h => hb ((mem_horn_iff _ _).2 h)
  rcases (h ▸ Set.mem_univ (Fin.last (n + 1)).castSucc :
    (Fin.last (n + 1)).castSucc ∈ Set.range (stdSimplex.asOrderHom b) ∪ {Fin.last (n + 2)})
      with ⟨l, hl⟩ | hl
  · exact hl.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last l))
  · exact absurd (Set.mem_singleton_iff.1 hl) (Fin.castSucc_lt_last _).ne

/-- The boundary of the missing face is a simplicial subset of the horn. -/
instance mono_faceBoundary (n : ℕ) : Mono (faceBoundary.{u} n) := by
  have h : faceBoundary.{u} n ≫ (Λ[n + 2, Fin.last (n + 2)] :
      (Δ[n + 2] : SSet.{u}).Subcomplex).ι = ∂Δ[n + 1].ι ≫ stdSimplex.δ (Fin.last (n + 2)) :=
    Subcomplex.lift_ι _ _
  have : Mono (faceBoundary.{u} n ≫ (Λ[n + 2, Fin.last (n + 2)] :
      (Δ[n + 2] : SSet.{u}).Subcomplex).ι) := by rw [h]; infer_instance
  exact mono_of_mono (faceBoundary n) (Λ[n + 2, Fin.last (n + 2)] :
    (Δ[n + 2] : SSet.{u}).Subcomplex).ι

/-- The boundary of the missing face and the last edge, in the horn. -/
noncomputable def faceEdge (n : ℕ) : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).Subcomplex :=
  Subfunctor.range (faceBoundary n) ⊔ Subfunctor.range (lastEdge n)

/-- The boundary of the missing face, in the union with the last edge. -/
noncomputable def faceIn (n : ℕ) : (∂Δ[n + 1] : SSet.{u}) ⟶ faceEdge n :=
  Subcomplex.lift (faceBoundary n) le_sup_left

/-- The last edge, in the union with the boundary of the missing face. -/
noncomputable def edgeIn (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ faceEdge n :=
  Subcomplex.lift (lastEdge n) le_sup_right

/-- The inclusion of the boundary of the missing face into the horn. -/
@[reassoc]
theorem faceIn_ι : faceIn.{u} n ≫ (faceEdge n).ι = faceBoundary n :=
  Subcomplex.lift_ι _ _

/-- The inclusion of the last edge into the horn. -/
@[reassoc]
theorem edgeIn_ι : edgeIn.{u} n ≫ (faceEdge n).ι = lastEdge n :=
  Subcomplex.lift_ι _ _

/-- A simplex of the union lies in one of the two parts. -/
theorem exists_eq_faceIn_or_edgeIn {d : SimplexCategoryᵒᵖ}
    (z : (faceEdge.{u} n : SSet.{u}).obj d) :
    (∃ y, (faceIn n).app d y = z) ∨ ∃ y, (edgeIn n).app d y = z := by
  obtain ⟨z, hz⟩ := z
  rw [faceEdge, Subfunctor.max_obj] at hz
  rcases hz with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-- Maps on the union are determined by their two parts. -/
theorem faceEdge_hom_ext {W : SSet.{u}} {g g' : (faceEdge.{u} n : SSet.{u}) ⟶ W}
    (h₁ : faceIn n ≫ g = faceIn n ≫ g') (h₂ : edgeIn n ≫ g = edgeIn n ≫ g') : g = g' := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  rcases exists_eq_faceIn_or_edgeIn z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have e := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ W => φ.app d y) h₁
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using e
  · have e := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ W => φ.app d y) h₂
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using e

/-- The vertex before the last lies in both parts. -/
theorem faceBoundary_app_last :
    (faceBoundary.{u} n).app _ (boundaryVertex n (Fin.last (n + 1))) =
      (lastEdge n).app _ (stdSimplex.obj₀Equiv.symm 0) := by
  refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
  fin_cases i
  refine Eq.trans (b := (stdSimplex.asOrderHom (boundaryVertex.{u} n (Fin.last (n + 1))).1
    (0 : Fin 1)).castSucc) ?_ ?_
  · exact asOrderHom_δ_last_app (op ⦋0⦌) (boundaryVertex.{u} n (Fin.last (n + 1))).1 0
  · rfl

/-- The two parts meet at the vertex before the last only. -/
theorem eq_of_faceBoundary_eq_lastEdge {d : SimplexCategoryᵒᵖ}
    {y : (∂Δ[n + 1] : SSet.{u}).obj d} {z : (Δ[1] : SSet.{u}).obj d}
    (hyz : (faceBoundary n).app d y = (lastEdge n).app d z) :
    y = (∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (boundaryVertex n (Fin.last (n + 1))) ∧
      z = (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0) := by
  have hl : ((lastEdge n).app d z).1 = (lastEdgeIncl n).app d z := by
    rw [← lastEdge_ι]
    rfl
  have hv : ∀ l, stdSimplex.asOrderHom y.1 l = Fin.last (n + 1) ∧
      stdSimplex.asOrderHom z l = 0 := fun l => by
    have e₀ : stdSimplex.asOrderHom ((stdSimplex.δ (Fin.last (n + 2))).app d y.1) l =
        lastEdgeVertices n (stdSimplex.asOrderHom z l) := by
      have e₁ := congrArg (fun q => stdSimplex.asOrderHom q l) ((congrArg Subtype.val hyz).trans hl)
      exact e₁
    rw [asOrderHom_δ_last_app] at e₀
    by_cases h0 : stdSimplex.asOrderHom z l = 0
    · rw [h0] at e₀
      exact ⟨Fin.castSucc_injective _ (e₀.trans rfl), h0⟩
    · exact absurd (e₀.trans (if_neg h0)) (Fin.castSucc_lt_last _).ne
  exact ⟨Subtype.ext (asOrderHom_injective fun l => (hv l).1),
    asOrderHom_injective fun l => (hv l).2⟩

/-- The inverse of a map onto its range undoes it. -/
theorem inv_toRange_comp_app {A B W : SSet.{u}} (i : A ⟶ B) [Mono i] (c : A ⟶ W)
    (d : SimplexCategoryᵒᵖ) (z : A.obj d) :
    (inv (Subcomplex.toRange i) ≫ c).app d ((Subcomplex.toRange i).app d z) = c.app d z := by
  rw [← NatTrans.comp_app_apply, IsIso.hom_inv_id_assoc]

/-- A retraction of a map onto the range restores a map. -/
theorem range_ι_comp_app {A B W : SSet.{u}} (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A) (c : A ⟶ W)
    (d : SimplexCategoryᵒᵖ) (z : A.obj d) :
    ((Subfunctor.range i : B.Subcomplex).ι ≫ r ≫ c).app d ((Subcomplex.toRange i).app d z) =
      c.app d z := by
  rw [← NatTrans.comp_app_apply, ← Category.assoc, Subcomplex.toRange_ι, reassoc_of% h]

/-- Maps on the two parts that agree at their common vertex glue. -/
theorem exists_faceEdge_desc {W : SSet.{u}} (c₁ : (∂Δ[n + 1] : SSet.{u}) ⟶ W) (c₂ : Δ[1] ⟶ W)
    (h : c₁.app _ (boundaryVertex n (Fin.last (n + 1))) =
      c₂.app _ (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ c : (faceEdge.{u} n : SSet.{u}) ⟶ W, faceIn n ≫ c = c₁ ∧ edgeIn n ≫ c = c₂ := by
  let r : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ Δ[1] :=
    (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ collapse n
  have hr : lastEdge n ≫ r = 𝟙 _ := by
    rw [reassoc_of% lastEdge_ι (n := n), lastEdgeIncl_collapse]
  clear_value r
  obtain ⟨G, hG₁, hG₂⟩ := exists_glue (Subfunctor.range (faceBoundary n))
    (Subfunctor.range (lastEdge n)) (faceEdge n) (by rw [faceEdge])
    (inv (Subcomplex.toRange (faceBoundary n)) ≫ c₁)
    ((Subfunctor.range (lastEdge n) : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).Subcomplex).ι ≫
      r ≫ c₂)
    (by
      rintro d _ ⟨y, rfl⟩ ⟨z, hz⟩
      refine (inv_toRange_comp_app (faceBoundary n) c₁ d y).trans (Eq.trans ?_
        ((range_ι_comp_app (lastEdge n) r hr c₂ d z).symm.trans
          (congrArg (((Subfunctor.range (lastEdge n) :
            (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).Subcomplex).ι ≫ r ≫ c₂).app d)
              (Subtype.ext hz))))
      obtain ⟨rfl, rfl⟩ := eq_of_faceBoundary_eq_lastEdge hz.symm
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h])
  refine ⟨G, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  · exact (hG₁ d ((faceBoundary n).app d z) ((faceIn n).app d z).2 ⟨z, rfl⟩).trans
      (inv_toRange_comp_app (faceBoundary n) c₁ d z)
  · exact (hG₂ d ((lastEdge n).app d z) ((edgeIn n).app d z).2 ⟨z, rfl⟩).trans
      (range_ι_comp_app (lastEdge n) r hr c₂ d z)

/-- The product of the interval with a vertex. -/
theorem whiskerLeft_const_eq_lift {L W : SSet.{u}} (z : W _⦋0⦌) :
    (Δ[1] : SSet.{u}) ◁ (SSet.const z : L ⟶ W) = lift (fst _ _) (SSet.const z) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The boundary of the missing face of a horn over the collapse lies in the fibre over the
source. -/
theorem exists_faceBoundary_fibre {s t : S _⦋0⦌} (f : Edge s t)
    (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X)
    (w : σ ≫ p = (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫
      collapse n ≫ SSet.yonedaEquiv.symm f.edge) :
    ∃ s₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ fibre p s, s₀ ≫ (fibre p s).ι = faceBoundary n ≫ σ := by
  have hfb : faceBoundary n ≫ (Λ[n + 2, Fin.last (n + 2)] :
      (Δ[n + 2] : SSet.{u}).Subcomplex).ι = ∂Δ[n + 1].ι ≫ stdSimplex.δ (Fin.last (n + 2)) :=
    Subcomplex.lift_ι _ _
  have hδc : (stdSimplex.δ (Fin.last (n + 2)) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 2]) ≫ collapse n =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      asOrderHom_injective fun l => ?_
    change lastCollapse n (stdSimplex.asOrderHom
      ((stdSimplex.δ (Fin.last (n + 2))).app d z) l) = 0
    rw [asOrderHom_δ_last_app]
    exact if_neg (Fin.castSucc_lt_last _).ne
  exact ⟨Subcomplex.lift (faceBoundary n ≫ σ) (range_le_fibre _ _ _ (by
    rw [Category.assoc, w, reassoc_of% hfb, reassoc_of% hδc, const_comp, comp_const,
      yonedaEquiv_symm_app_zero, f.src_eq])), Subcomplex.lift_ι _ _⟩

/-- A horn over the collapse is transported to the fibre over the target by a cylinder that is
the given transformation on the boundary of the missing face and the triangle on the last
edge. -/
theorem exists_horn_cylinder [Quasicategory S] (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} (f : Edge s t) (h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hh : IsCoCartesianTransformation p f.edge h) (hh₀ : ι₀ ≫ h = (fibre p s).ι)
    (x : (fibre p s : SSet.{u}) _⦋0⦌) (τ₂ : (Δ[2] : SSet.{u}) ⟶ X)
    (hτ₂ : stdSimplex.δ 2 ≫ τ₂ = lift (SSet.const x) (𝟙 Δ[1]) ≫ h)
    (hτp : τ₂ ≫ p = stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm f.edge)
    (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X)
    (w : σ ≫ p = (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫
      collapse n ≫ SSet.yonedaEquiv.symm f.edge)
    (hlast : lastEdge n ≫ σ = stdSimplex.δ 1 ≫ τ₂)
    (s₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ fibre p s) (hs₀ : s₀ ≫ (fibre p s).ι = faceBoundary n ≫ σ) :
    s₀.app _ (boundaryVertex n (Fin.last (n + 1))) = x ∧
    ∃ l : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X,
      l ≫ p = Δ[1] ◁ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫
        mapOfPair (collapseTime n) ≫ SSet.yonedaEquiv.symm f.edge ∧
      endIncl 0 _ ≫ l = σ ∧
      Δ[1] ◁ faceBoundary n ≫ l = Δ[1] ◁ s₀ ≫ lift (snd _ _) (fst _ _) ≫ h ∧
      Δ[1] ◁ lastEdge n ≫ l = squareOntoTriangle ≫ τ₂ := by
  have := hp.1
  let H₁ : (Δ[1] : SSet.{u}) ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X :=
    Δ[1] ◁ s₀ ≫ lift (snd _ _) (fst _ _) ≫ h
  let H₂ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X := squareOntoTriangle ≫ τ₂
  have hxv : s₀.app _ (boundaryVertex n (Fin.last (n + 1))) = x := by
    refine Subtype.ext (((ConcreteCategory.congr_hom (NatTrans.congr_app hs₀ _) _).trans ?_))
    refine (congrArg (σ.app _) faceBoundary_app_last).trans ?_
    rw [← NatTrans.comp_app_apply, hlast, NatTrans.comp_app_apply,
      show (stdSimplex.δ (1 : Fin 3)).app _ (stdSimplex.obj₀Equiv.symm 0) =
        (stdSimplex.δ (2 : Fin 3)).app _ (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) from
          SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl,
      ← NatTrans.comp_app_apply, hτ₂]
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hh₀ (op ⦋0⦌)) x))
    exact congrArg (h.app _) (Prod.ext
      (const_app_zero (X := (Δ[1] : SSet.{u})) x (stdSimplex.obj₀Equiv.symm 0))
      (const_app_zero (stdSimplex.obj₀Equiv.symm 0) x).symm)
  have key : (SSet.const (boundaryVertex n (Fin.last (n + 1))) :
        (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1]) ≫ curry H₁ =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ curry H₂ := by
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      ← MonoidalCategory.whiskerLeft_comp_assoc, const_comp, hxv, whiskerLeft_const_eq_lift,
      whiskerLeft_const_eq_lift, ← Category.assoc, comp_lift, lift_snd, lift_fst,
      squareOntoTriangle_ι₀_assoc, hτ₂, ← Category.assoc (fst _ _), comp_lift, comp_const,
      Category.comp_id]
  have hk := congrArg SSet.yonedaEquiv key
  rw [const_comp, const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hk
  obtain ⟨G, hi₁, hi₂⟩ := exists_faceEdge_desc (curry H₁) (curry H₂) hk
  let g : (Δ[1] : SSet.{u}) ⊗ (faceEdge n : SSet.{u}) ⟶ X := uncurry G
  have hg₁ : Δ[1] ◁ faceIn n ≫ g = H₁ := by rw [← uncurry_natural_left, hi₁, uncurry_curry]
  have hg₂ : Δ[1] ◁ edgeIn n ≫ g = H₂ := by rw [← uncurry_natural_left, hi₂, uncurry_curry]
  have hi₁ι : faceIn n ≫ (faceEdge.{u} n).ι = faceBoundary n := faceIn_ι
  have hi₂ι : edgeIn n ≫ (faceEdge.{u} n).ι = lastEdge n := edgeIn_ι
  obtain ⟨l, hlp, hlg, hl₀, -⟩ := hp.hasForwardTransport (faceEdge n).ι σ
    (Δ[1] ◁ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫
      mapOfPair (collapseTime n) ≫ SSet.yonedaEquiv.symm f.edge) g
    (by rw [← endIncl_naturality_assoc, reassoc_of% endIncl_zero_collapseTime (n := n), w])
    (curry_injective (faceEdge_hom_ext
      (by
        rw [← curry_natural_left, ← curry_natural_left, reassoc_of% hg₁,
          ← MonoidalCategory.whiskerLeft_comp_assoc, hi₁ι,
          ← MonoidalCategory.whiskerLeft_comp_assoc,
          show faceBoundary n ≫ (Λ[n + 2, Fin.last (n + 2)] :
              (Δ[n + 2] : SSet.{u}).Subcomplex).ι =
            ∂Δ[n + 1].ι ≫ stdSimplex.δ (Fin.last (n + 2)) from Subcomplex.lift_ι _ _,
          MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [reassoc_of% whiskerLeft_δ_last_collapseTime (n := n), whiskerLeft_fst_assoc]
        simp only [H₁, Category.assoc, hh.1, lift_snd_assoc, whiskerLeft_fst_assoc])
      (by
        rw [← curry_natural_left, ← curry_natural_left, reassoc_of% hg₂,
          ← MonoidalCategory.whiskerLeft_comp_assoc, hi₂ι,
          ← MonoidalCategory.whiskerLeft_comp_assoc, lastEdge_ι,
          reassoc_of% whiskerLeft_lastEdgeIncl_collapseTime (n := n)]
        simp only [H₂, Category.assoc, hτp])))
    (faceEdge_hom_ext
      (by
        rw [endIncl_naturality_assoc, hg₁, reassoc_of% hi₁ι, ← hs₀, ← endIncl_naturality_assoc,
          ← Category.assoc (endIncl 0 _), comp_lift, lift_snd, lift_fst]
        exact congrArg (s₀ ≫ ·) hh₀)
      (by
        rw [endIncl_naturality_assoc, hg₂, reassoc_of% hi₂ι, ι₀_squareOntoTriangle_assoc,
          Category.id_comp, hlast]))
    (fun k => by
      rcases exists_eq_faceIn_or_edgeIn k with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [← cylinderEdge_whiskerLeft, hg₁, cylinderEdge_whiskerLeft, cylinderEdge,
          ← Category.assoc, comp_lift, lift_snd, lift_fst]
        exact hh.2 _
      · rw [← cylinderEdge_whiskerLeft, hg₂]
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
        rw [cylinderEdge]
        fin_cases i
        · change IsCoCartesianEdge p (SSet.yonedaEquiv
            (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ squareOntoTriangle ≫ τ₂))
          rw [squareOntoTriangle_ι₀_assoc, Category.id_comp, hτ₂]
          exact hh.2 _
        · change IsCoCartesianEdge p (SSet.yonedaEquiv
            (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ squareOntoTriangle ≫ τ₂))
          rw [squareOntoTriangle_ι₁_assoc, const_comp, yonedaEquiv_const_one]
          exact isCoCartesianEdge_σ_zero' hp.1 _)
  refine ⟨hxv, l, hlp, hl₀, ?_, ?_⟩
  · rw [← hi₁ι, MonoidalCategory.whiskerLeft_comp, Category.assoc, hlg, hg₁]
  · rw [← hi₂ι, MonoidalCategory.whiskerLeft_comp, Category.assoc, hlg, hg₂]

/-- **A horn over the collapse onto the last edge fills.**  Here the last edge is the long side of
a triangle of a coCartesian edge and a terminal arrow. -/
theorem exists_lift_horn_of_collapse [Quasicategory S] (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} (f : Edge s t) [Quasicategory (fibre p t : SSet.{u})]
    {T : (fibre p s : SSet.{u}) ⟶ fibre p t} (h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hh : IsCoCartesianTransformation p f.edge h) (hh₀ : ι₀ ≫ h = (fibre p s).ι)
    (hh₁ : ι₁ ≫ h = T ≫ (fibre p t).ι)
    (x : (fibre p s : SSet.{u}) _⦋0⦌) (α : (fibre p t : SSet.{u}) _⦋1⦌)
    (hα : IsTerminalArrow T x α) (τ₂ : (Δ[2] : SSet.{u}) ⟶ X)
    (hτ₂ : stdSimplex.δ 2 ≫ τ₂ = lift (SSet.const x) (𝟙 Δ[1]) ≫ h)
    (hτ₀ : stdSimplex.δ 0 ≫ τ₂ = SSet.yonedaEquiv.symm α ≫ (fibre p t).ι)
    (hτp : τ₂ ≫ p = stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm f.edge)
    (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X)
    (w : σ ≫ p = (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫
      collapse n ≫ SSet.yonedaEquiv.symm f.edge)
    (hlast : lastEdge n ≫ σ = stdSimplex.δ 1 ≫ τ₂) :
    ∃ L : Δ[n + 2] ⟶ X,
      (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ L = σ ∧
        L ≫ p = collapse n ≫ SSet.yonedaEquiv.symm f.edge := by
  have := hp.1
  let b : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm f.edge
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hbv₁ : b.app _ v₁ = t := (yonedaEquiv_symm_app_one _).trans f.tgt_eq
  obtain ⟨s₀, hs₀⟩ := exists_faceBoundary_fibre f σ w
  obtain ⟨hxv, l, hlp, hl₀, hl₁, hl₂⟩ :=
    exists_horn_cylinder hp f h hh hh₀ x τ₂ hτ₂ hτp σ w hlast s₀ hs₀
  let h' : (Δ[1] : SSet.{u}) ⊗ (fibre p s : SSet.{u}) ⟶ X := lift (snd _ _) (fst _ _) ≫ h
  have hh'₁ : endIncl 1 _ ≫ h' = T ≫ (fibre p t).ι := by
    rw [← Category.assoc (endIncl 1 _), comp_lift, lift_snd, lift_fst, ← hh₁]
    rfl
  -- the horn in the fibre over `t`, filled by the terminal arrow
  let t₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ fibre p t :=
    Subcomplex.lift (endIncl 1 _ ≫ l) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hlp, ← endIncl_naturality_assoc,
        reassoc_of% endIncl_one_collapseTime (n := n), const_comp, comp_const, hbv₁]))
  have ht₀ : t₀ ≫ (fibre p t).ι = endIncl 1 _ ≫ l := Subcomplex.lift_ι _ _
  have hface : faceBoundary n ≫ t₀ = s₀ ≫ T := by
    refine (cancel_mono (fibre p t).ι).1 ?_
    rw [Category.assoc, ht₀, endIncl_naturality_assoc, hl₁, ← endIncl_naturality_assoc, hh'₁,
      Category.assoc]
  have hedge : lastEdge n ≫ t₀ = SSet.yonedaEquiv.symm α := by
    refine (cancel_mono (fibre p t).ι).1 ?_
    rw [Category.assoc, ht₀, endIncl_naturality_assoc, hl₂, ι₁_squareOntoTriangle_assoc,
      Category.id_comp, hτ₀]
  obtain ⟨z, zt, hz, hzt, hzf⟩ := IsTerminalArrow.exists_horn_last_extension (F := T) s₀ t₀ hface
    fun a ha₀ ha₁ => by
      have ea : (lastEdge n).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = a := by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => Fin.ext ?_)
        fin_cases i
        · exact ha₀.symm
        · exact ha₁.symm
      rw [hxv, ← ea, ← NatTrans.comp_app_apply, hedge, ← SSet.yonedaEquiv_comp, Category.id_comp,
        Equiv.apply_symm_apply]
      exact hα
  -- the cylinder on the whole boundary, and its extension
  obtain ⟨K, hKΛ, hKF⟩ := IsTerminalArrow.exists_boundary_glue (curry l)
    (curry ((Δ[1] : SSet.{u}) ◁ z ≫ h')) (by
      rw [← curry_natural_left, ← curry_natural_left, hl₁,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hz])
  let gB : (Δ[1] : SSet.{u}) ⊗ (∂Δ[n + 2] : SSet.{u}) ⟶ X := uncurry K
  have hBΛ : Δ[1] ◁ Subcomplex.homOfLE horn_last_le_boundary ≫ gB = l := by
    rw [← uncurry_natural_left, hKΛ, uncurry_curry]
  have hBF : Δ[1] ◁ boundary.ι (Fin.last (n + 2)) ≫ gB = Δ[1] ◁ z ≫ h' := by
    rw [← uncurry_natural_left, hKF, uncurry_curry]
  have hsplit : ∀ (j : Fin (n + 3)) (hj : j ≠ Fin.last (n + 2)), boundary.ι.{u} j =
      horn.ι _ j hj ≫ Subcomplex.homOfLE horn_last_le_boundary := fun j hj =>
    (cancel_mono ∂Δ[n + 2].ι).1 (by
      rw [boundary.ι_ι, Category.assoc]
      exact (horn.ι_ι _ j hj).symm)
  have hgBend : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (∂Δ[n + 2] : SSet.{u})) ≫ gB =
      ∂Δ[n + 2].ι ≫ zt ≫ (fibre p t).ι := by
    refine boundary.hom_ext fun j => ?_
    change boundary.ι j ≫ endIncl 1 _ ≫ gB = _
    rw [endIncl_naturality_assoc, boundary.ι_ι_assoc]
    by_cases hj : j = Fin.last (n + 2)
    · subst hj
      rw [hBF, reassoc_of% hzf, ← endIncl_naturality_assoc, hh'₁]
    · rw [hsplit j hj, MonoidalCategory.whiskerLeft_comp, Category.assoc, hBΛ,
        ← endIncl_naturality_assoc, ← ht₀, ← hzt, Category.assoc, horn.ι_ι_assoc]
  have hgBp : gB ≫ p = Δ[1] ◁ ∂Δ[n + 2].ι ≫ mapOfPair (collapseTime n) ≫ b := by
    refine curry_injective (boundary.hom_ext fun j => ?_)
    rw [← curry_natural_left, ← curry_natural_left,
      ← MonoidalCategory.whiskerLeft_comp_assoc, boundary.ι_ι]
    by_cases hj : j = Fin.last (n + 2)
    · subst hj
      rw [reassoc_of% hBF, reassoc_of% whiskerLeft_δ_last_collapseTime (n := n)]
      simp only [h', Category.assoc, hh.1, lift_snd_assoc, whiskerLeft_fst_assoc, b]
    · rw [hsplit j hj, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hBΛ, hlp,
        ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι]
  obtain ⟨L, hLg, -, hLp⟩ := exists_lift_homotopy_one (p := p) ∂Δ[n + 2]
    (fun v => by simp [boundary_obj_eq_univ]) gB (zt ≫ (fibre p t).ι)
    (mapOfPair (collapseTime n) ≫ b) hgBend hgBp
    (by
      rw [Category.assoc, fibre_ι_comp, comp_const]
      change _ = endIncl 1 _ ≫ _
      rw [reassoc_of% endIncl_one_collapseTime (n := n), const_comp, hbv₁])
    fun m c _ hc => by
      have hv : (⟨(Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op c,
          (by simp [boundary_obj_eq_univ])⟩ : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌) =
          (lastEdge n ≫ Subcomplex.homOfLE horn_last_le_boundary).app _ v₁ := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
        fin_cases i
        have hs : Function.Surjective (stdSimplex.asOrderHom c) := by
          by_contra hs
          exact hc hs
        obtain ⟨k, hk⟩ := hs (Fin.last (n + 2))
        exact (le_antisymm (Fin.le_last _)
          (hk.ge.trans ((stdSimplex.asOrderHom c).monotone (Fin.le_last k)))).trans rfl
      rw [hv]
      change Nonempty (Edge.mk' (cylinderEdge gB _)).InvStruct
      rw [← cylinderEdge_whiskerLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc, hBΛ, hl₂,
        cylinderEdge]
      change Nonempty (Edge.mk' (SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.const v₁) ≫ squareOntoTriangle ≫ τ₂))).InvStruct
      rw [squareOntoTriangle_ι₁_assoc, const_comp, yonedaEquiv_const_one]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  refine ⟨endIncl 0 _ ≫ L, ?_, ?_⟩
  · rw [endIncl_naturality_assoc, ← Subcomplex.homOfLE_ι horn_last_le_boundary,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hLg, hBΛ, hl₀]
  · rw [Category.assoc, hLp, reassoc_of% endIncl_zero_collapseTime (n := n)]

/-- **The long side of a triangle of a coCartesian edge and a terminal arrow is Cartesian.** -/
theorem isCartesianEdge_of_isTerminalArrow [Quasicategory S] (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} (f : Edge s t) [Quasicategory (fibre p t : SSet.{u})]
    {T : (fibre p s : SSet.{u}) ⟶ fibre p t} (h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hh : IsCoCartesianTransformation p f.edge h) (hh₀ : ι₀ ≫ h = (fibre p s).ι)
    (hh₁ : ι₁ ≫ h = T ≫ (fibre p t).ι)
    (x : (fibre p s : SSet.{u}) _⦋0⦌) (α : (fibre p t : SSet.{u}) _⦋1⦌)
    (hα : IsTerminalArrow T x α) (τ₂ : (Δ[2] : SSet.{u}) ⟶ X)
    (hτ₂ : stdSimplex.δ 2 ≫ τ₂ = lift (SSet.const x) (𝟙 Δ[1]) ≫ h)
    (hτ₀ : stdSimplex.δ 0 ≫ τ₂ = SSet.yonedaEquiv.symm α ≫ (fibre p t).ι)
    (hτp : τ₂ ≫ p = stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm f.edge) :
    SSet.IsCartesianEdge p (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ τ₂)) := by
  have := hp.1
  intro n σ τ hd sq
  let Λι := (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
  have hlast : lastEdge n ≫ σ = stdSimplex.δ 1 ≫ τ₂ := by
    rw [SSet.yonedaEquiv_symm_comp, hd, Equiv.symm_apply_apply]
  have hτf : lastEdgeIncl n ≫ τ = SSet.yonedaEquiv.symm f.edge := by
    rw [← lastEdge_ι, Category.assoc, ← sq.w, reassoc_of% hlast, hτp,
      reassoc_of% edge_δ_one_σ_one]
  -- push the horn onto the image of its last edge, keeping this edge
  have : Mono (lastEdge.{u} n) := by
    have : Mono (lastEdge.{u} n ≫ Λι ≫ collapse n) := by
      rw [reassoc_of% lastEdge_ι (n := n), lastEdgeIncl_collapse]
      infer_instance
    exact mono_of_mono (lastEdge n) (Λι ≫ collapse n)
  obtain ⟨l, hlp, hlg, hl₀, -⟩ := hp.hasForwardTransport (lastEdge n) σ
    (Δ[1] ◁ Λι ≫ mapOfPair (lastEdgePush n) ≫ τ) (snd _ _ ≫ lastEdge n ≫ σ)
    (by rw [← endIncl_naturality_assoc, reassoc_of% endIncl_zero_push (n := n), sq.w])
    (by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, lastEdge_ι,
        reassoc_of% whiskerLeft_lastEdgeIncl_push (n := n)]
      simp only [Category.assoc, sq.w]
      rw [reassoc_of% lastEdge_ι (n := n)])
    (by rw [lift_snd_assoc, Category.id_comp])
    (fun k => by rw [cylinderEdge_snd]; exact isCoCartesianEdge_σ_zero' hp.1 _)
  obtain ⟨L₁, hL₁, hL₁p⟩ := exists_lift_horn_of_collapse hp f h hh hh₀ hh₁ x α hα τ₂ hτ₂ hτ₀ hτp
    (endIncl 1 _ ≫ l)
    (by
      rw [Category.assoc, hlp, ← endIncl_naturality_assoc,
        reassoc_of% endIncl_one_push (n := n), hτf])
    (by rw [endIncl_naturality_assoc, hlg, lift_snd_assoc, Category.id_comp, hlast])
  -- and come back
  obtain ⟨L, hLg, -, hLp⟩ := exists_lift_homotopy_one (p := p)
    (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex)
    (fun v => by simp [horn_obj_zero]) l L₁ (mapOfPair (lastEdgePush n) ≫ τ) hL₁.symm
    hlp
    (by
      change _ = endIncl 1 _ ≫ _
      rw [reassoc_of% endIncl_one_push (n := n), hτf, hL₁p])
    fun m c _ hc => by
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, lastEdgeVertices n i =
          stdSimplex.asOrderHom c (Fin.last (m + 1)) := by
        by_cases he : stdSimplex.asOrderHom c (Fin.last (m + 1)) = Fin.last (n + 2)
        · exact ⟨1, he.symm⟩
        · refine ⟨0, le_antisymm (last_le_of_notMem_horn c hc) ?_⟩
          have := Fin.val_lt_last he
          simp only [Fin.le_def] at this ⊢
          change _ ≤ n + 1
          omega
      have hv : (⟨(Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op c,
          (by simp [horn_obj_zero])⟩ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌) =
          (lastEdge n).app _ (stdSimplex.obj₀Equiv.symm i) := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)
        fin_cases j
        refine hi.symm.trans ?_
        fin_cases i <;> rfl
      rw [hv]
      change Nonempty (Edge.mk' (cylinderEdge l _)).InvStruct
      rw [← cylinderEdge_whiskerLeft, hlg, cylinderEdge_snd]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  refine ⟨⟨⟨endIncl 0 _ ≫ L, ?_, ?_⟩⟩⟩
  · rw [endIncl_naturality_assoc, hLg, hl₀]
  · rw [Category.assoc, hLp, reassoc_of% endIncl_zero_push (n := n)]

end CartesianLifts

open CartesianLifts

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- **A Cartesian lift from terminal arrows of a transport.** -/
theorem exists_isCartesianEdge_of_hasTerminalArrows [Quasicategory S]
    (hp : IsCoCartesianFibration p) {s t : S _⦋0⦌} (f : Edge s t)
    [Quasicategory (fibre p t : SSet.{u})] {T : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hT : IsAssociatedFunctor p f T) (hterm : HasTerminalArrows T) (y : X _⦋0⦌)
    (hy : p.app _ y = t) :
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ p.app _ e = f.edge ∧ SSet.IsCartesianEdge p e := by
  have := hp.1
  obtain ⟨h, hh, hh₀, hh₁⟩ := hT
  obtain ⟨x, α, hα₁, hα₀, hα⟩ := hterm ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  let a := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)
  let b := SSet.yonedaEquiv (SSet.yonedaEquiv.symm α ≫ (fibre p t).ι)
  have hh₁x : X.δ 0 a = (T.app _ x).1 := by
    rw [δ_zero_yonedaEquiv, NatTrans.comp_app_apply]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hh₁ (op ⦋0⦌)) x)
    exact congrArg (h.app _) (Prod.ext (const_app_zero (X := (Δ[1] : SSet.{u})) x
      (stdSimplex.obj₀Equiv.symm 1)) (const_app_zero (stdSimplex.obj₀Equiv.symm 1) x).symm)
  have hb : b = α.1 := by
    change SSet.yonedaEquiv _ = _
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_triangle_over p a b
    (by rw [hh₁x, hb]; exact (congrArg Subtype.val hα₁).symm)
    (SSet.yonedaEquiv (stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm f.edge))
    (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hh.1, ← Category.assoc, lift_snd,
        Category.id_comp, ← yonedaEquiv_δ_comp, ← Category.assoc, edge_δ_two_σ_one,
        Category.id_comp])
    (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, fibre_ι_comp, comp_const,
        ← yonedaEquiv_δ_comp, ← Category.assoc, edge_δ_zero_σ_one, const_comp,
        yonedaEquiv_symm_app_one, f.tgt_eq])
  refine ⟨X.δ 1 σ, ?_, ?_, ?_⟩
  · refine ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans ?_)
    change X.δ 0 (X.δ 0 σ) = y
    rw [hσ₀, hb]
    exact congrArg Subtype.val hα₀
  · rw [δ_naturality_apply, hσp, ← yonedaEquiv_δ_comp, ← Category.assoc, edge_δ_one_σ_one,
      Category.id_comp, Equiv.apply_symm_apply]
  · have e : X.δ 1 σ = SSet.yonedaEquiv (stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm σ) := by
      rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    rw [e]
    exact isCartesianEdge_of_isTerminalArrow hp f h hh hh₀ hh₁ x α hα _
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, hσ₂, Equiv.symm_apply_apply])
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, hσ₀, Equiv.symm_apply_apply])
      (by rw [yonedaEquiv_symm_app p, hσp, Equiv.symm_apply_apply])

/-- The transport of `p` along every edge has a right adjoint. -/
def HasRightAdjointTransport (p : X ⟶ S) : Prop :=
  ∀ ⦃s t : S _⦋0⦌⦄ (f : Edge s t), ∃ (hC : Quasicategory (fibre p s : SSet.{u}))
    (hD : Quasicategory (fibre p t : SSet.{u})) (T : (fibre p s : SSet.{u}) ⟶ fibre p t)
    (G : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hC⟩), IsAssociatedFunctor p f T ∧
      Nonempty (Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk T) G)

/-- Cartesian lifts when the transports have right adjoints. -/
theorem exists_isCartesianEdge_of_adjunction [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hadj : HasRightAdjointTransport p) {s t : S _⦋0⦌} (f : Edge s t) (y : X _⦋0⦌)
    (hy : p.app _ y = t) :
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ p.app _ e = f.edge ∧ SSet.IsCartesianEdge p e := by
  obtain ⟨_, _, T, G, hT, ⟨a⟩⟩ := hadj f
  exact exists_isCartesianEdge_of_hasTerminalArrows hp f hT
    (hasTerminalArrows_of_isStronglyFinal a.exists_isStronglyFinal_overObjects) y hy

/-- **A coCartesian fibration whose transports have right adjoints is a Cartesian fibration.** -/
theorem isCoCartesianFibration_op_of_adjunctions [Quasicategory S]
    (hp : IsCoCartesianFibration p) (hadj : HasRightAdjointTransport p) :
    IsCoCartesianFibration (opFunctor.map p) := by
  have := hp.1
  refine ⟨SSet.JoyalHorn.innerFibration_op, fun z g hg => ?_⟩
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
  obtain ⟨g, rfl⟩ := opObjEquiv.symm.surjective g
  have hz : p.app _ z = S.δ 0 g := by
    have h := congrArg opObjEquiv hg
    rw [op_δ] at h
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  obtain ⟨e, he₀, hep, he⟩ :=
    exists_isCartesianEdge_of_adjunction hp hadj (Edge.mk' g) z hz
  refine ⟨opObjEquiv.symm e, ?_, congrArg opObjEquiv.symm hep,
    isCoCartesianEdge_op_of_isCartesianEdge he⟩
  rw [op_δ]
  exact congrArg opObjEquiv.symm he₀

end InfinityCat
