import Canon.Lemmas.InfinityCat.CoherentCoproductPreservation
import Canon.Lemmas.InfinityCat.FreeSections.DiscreteRim
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Coproduct cones in coherent nerves

Let `inc j : m j ⟶ m'` be a strict coproduct in a simplicial category whose coherent nerve is a
quasicategory.  A cone on a category with no arrows but identities whose legs are the edges of
the `inc j` is a colimit cone: the horns at the `m j` pair to one horn at `m'` with a degenerate
first edge, which has a filler by Joyal's extension theorem, and the restrictions of the filler
fill the horns compatibly (compare Lurie, *Higher topos theory*, Theorem 4.2.4.1).

## Main results

* `CoherentNerve.Coproduct.exists_fillers`: compatible fillers of a family of horns.
* `CoherentNerve.Coproduct.isColimitOver_of_legs`: the colimit cone.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet InfinityCat
open InfinityCat.NerveCone InfinityCat.FreeSections

noncomputable section

namespace CoherentNerve.Coproduct

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A simplicial category's map, as an edge of the coherent nerve. -/
abbrev mapEdge {X Y : C} (g : X ⟶ Y) : (Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C :=
  SSet.yonedaEquiv.symm ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g))

/-- The edge of a map starts at the vertex of its source. -/
theorem mapEdge_app_zero {X Y : C} (g : X ⟶ Y) :
    (mapEdge g).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = vertexOf X := by
  change (SimplicialNerve C).map _ ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = _
  exact (NatTrans.naturality_apply (ofNerve C) _ _).symm.trans
    (congrArg ((ofNerve C).app _) (ComposableArrows.ext₀ rfl))

/-- The edge of a map ends at the vertex of its target. -/
theorem mapEdge_app_one {X Y : C} (g : X ⟶ Y) :
    (mapEdge g).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = vertexOf Y := by
  change (SimplicialNerve C).map _ ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = _
  exact (NatTrans.naturality_apply (ofNerve C) _ _).symm.trans
    (congrArg ((ofNerve C).app _) (ComposableArrows.ext₀ rfl))

/-- A simplex all of whose vertices are one vertex `i` of `Δ[1]`. -/
theorem eq_map_const {d : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{max u v}).obj d) (i : Fin 2)
    (hx : ∀ a, thr.{v, max u v} (𝟙 (Δ[1] : SSet.{max u v})) x a = i) :
    x = (Δ[1] : SSet.{max u v}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm i) :=
  SSet.stdSimplex.ext _ _ fun a => hx ⟨a⟩

variable {J : Type (max u v)} {m : J → C} {m' : C} (inc : ∀ j, m j ⟶ m')
  (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
    Function.Bijective fun (x : (sHom m' y).obj d) j => sComp (constSimplex (inc j) d) x)

/-- Restriction undoes pairing, for maps out of any simplicial set over `Δ[1]`. -/
theorem nerveMap_restrict_nerveMap_pairing {L : SSet.{max u v}} {τ : L ⟶ Δ[1]} {j₀ : J}
    {h : J → (L ⟶ SimplicialNerve C)} (H : BottomTransfer.IsConstantAtZero m j₀ h τ) (j : J)
    (H' : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{max u v + 1} => m') PUnit.unit
      (fun _ => (pairing inc hinc).nerveMap H) τ) :
    (restrict inc j).nerveMap H' = h j := by
  refine (restrict inc j).nerveMap_eq H' _ (fun d x hx => H.bot j d x hx) (fun d x hx => ?_) ?_
  · exact ((pairing inc hinc).nerveMap_app_of_one H x hx).trans (H.top j d x hx).symm
  · intro d x a b ha hb d' w
    let s := (H.isBottomed x).leg ha hb w
    have hy : (((pairing inc hinc).nerveMap H).app d x).obj ⟨b⟩ = ((h j₀).app d x).obj ⟨b⟩ :=
      congrArg (fun s : Σ A B : C, (sHom A B).obj d' => s.2.1)
        (((pairing inc hinc).functor_sigma (H.isBottomed x) a b
          (ha ▸ Fin.zero_le _) w).trans ((pairing inc hinc).sigma_bottomApp_zero_one ha hb _ _ _))
    refine ((restrict inc j).sigma_map_eq hy _ (fun _ => (pairing inc hinc).map s)
      fun _ => BottomTransfer.leg_eq_map H' PUnit.unit (pairing inc hinc) H rfl x ha hb w).trans ?_
    rw [restrict_pairing]
    exact mk_sCast _ _ _

/-- The pairing of the edges of the `inc j` is the degenerate edge. -/
theorem nerveMap_pairing_mapEdge {j₀ : J}
    (H : BottomTransfer.IsConstantAtZero m j₀ (fun j => mapEdge (inc j)) (𝟙 Δ[1])) :
    (pairing inc hinc).nerveMap H = SSet.const (vertexOf m') := by
  refine (pairing inc hinc).nerveMap_eq H _ (fun _ _ _ => rfl) (fun d x hx => ?_) ?_
  · rw [eq_map_const x 1 hx, NatTrans.naturality_apply, mapEdge_app_one]
    rfl
  · intro d x a b ha hb d' w
    have hleg : ∀ j, (⟨m j, _, (H.isBottomed x).leg ha hb w j⟩ : Σ A B : C, (sHom A B).obj d') =
        ⟨m j, m', constSimplex (inc j) d'⟩ := fun j => by
      refine (mk_sCast _ _ _).trans ?_
      have e := edgeCylinder_sigma (inc j) (𝟙 Δ[1]) x a b w
      rw [Category.id_comp] at e
      refine e.trans ?_
      generalize (thr (𝟙 (Δ[1] : SSet.{max u v})) x).monotone
        (SimplicialThickening.Path.le (w.obj 0)) = hab
      revert hab
      rw [ha, hb]
      intro hab
      rfl
    refine ((pairing inc hinc).sigma_map_eq
      (congrArg (fun s : Σ A B : C, (sHom A B).obj d' => s.2.1) (hleg j₀))
      _ (fun j => (restrict inc j).map fun _ => sId m' d') fun j => (hleg j).trans
        (congrArg (fun s => (⟨m j, m', s⟩ : Σ A B : C, (sHom A B).obj d'))
          (sComp_id _).symm)).trans ?_
    rw [pairing_restrict]
    exact (vertexOf_sigma m' _ _ (Chains.push _ w)).symm

/-- The map that sends the vertex `0` to `0` and the others to `1`. -/
def splitZero (n : ℕ) : (⦋n⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then 0 else 1, fun i j h => by
    by_cases hj : j = 0
    · obtain rfl : i = 0 := le_antisymm (hj ▸ h) (Fin.zero_le i)
      simp [hj]
    · simp only [if_neg hj]
      exact Fin.le_last _⟩

variable (r : ℕ)

/-- The horn at `0` over `Δ[1]`, the vertex `0` over `0`. -/
def hornSplit.{w} : (Λ[r + 2, 0] : SSet.{w}) ⟶ Δ[1] :=
  (Λ[r + 2, 0] : (Δ[r + 2] : SSet.{w}).Subcomplex).ι ≫ SSet.stdSimplex.map (splitZero (r + 2))

/-- The simplices over `1` avoid the vertex `0`. -/
theorem ne_zero_of_thr {d : SimplexCategoryᵒᵖ} (x : (Δ[r + 2] : SSet.{max u v}).obj d)
    (hx : ∀ a, thr.{v, max u v} (SSet.stdSimplex.map (splitZero (r + 2))) x a = 1)
    (i : Fin (d.unop.len + 1)) : SSet.stdSimplex.asOrderHom x i ≠ 0 := fun h => by
  have e : (splitZero (r + 2)).toOrderHom (SSet.stdSimplex.asOrderHom x i) = 1 := hx ⟨i⟩
  rw [h] at e
  exact absurd e (show ¬(if (0 : Fin (r + 3)) = 0 then (0 : Fin 2) else 1) = 1 by simp)

/-- The simplices over `0` are the degeneracies of the vertex `0`. -/
theorem eq_zero_of_thr {d : SimplexCategoryᵒᵖ} (x : (Δ[r + 2] : SSet.{max u v}).obj d)
    (hx : ∀ a, thr.{v, max u v} (SSet.stdSimplex.map (splitZero (r + 2))) x a = 0)
    (i : Fin (d.unop.len + 1)) : SSet.stdSimplex.asOrderHom x i = 0 := by
  have e : (splitZero (r + 2)).toOrderHom (SSet.stdSimplex.asOrderHom x i) = 0 := hx ⟨i⟩
  by_contra h
  exact absurd e (show ¬(if SSet.stdSimplex.asOrderHom x i = 0 then (0 : Fin 2) else 1) = 0 by simp [h])

/-- The edge from `0` to `1` of the horn at `0`. -/
def firstEdge.{w} : (Δ[1] : SSet.{w}) ⟶ (Λ[r + 2, 0] : SSet.{w}) :=
  Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (r + 3)) 1 (Fin.zero_le _))) (by
    rintro d _ ⟨y, rfl⟩
    obtain ⟨⟨p⟩⟩ := d
    refine (mem_horn_iff_notMem_range _ _).2 ⟨Fin.last _, by simp [Fin.ext_iff], ?_⟩
    rintro ⟨i, hi⟩
    change (SimplexCategory.mkOfLe (0 : Fin (r + 3)) 1 (Fin.zero_le _)).toOrderHom
      (SSet.stdSimplex.asOrderHom y i) = Fin.last _ at hi
    revert hi
    generalize SSet.stdSimplex.asOrderHom y i = t
    fin_cases t <;> intro ht <;> have := congrArg Fin.val ht
    · change 0 = r + 2 at this
      omega
    · change 1 % (r + 3) = r + 2 at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega)

theorem firstEdge_hornSplit.{w} : firstEdge r ≫ hornSplit r = 𝟙 (Δ[1] : SSet.{w}) := by
  refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
  fin_cases i <;> rfl

include hinc in
/-- **Compatible fillers of a family of horns at the members of a coproduct**, whose first edges
are the edges of the inclusions. -/
theorem exists_fillers [Quasicategory (SimplicialNerve C)] (j₀ : J)
    (h : J → ((Λ[r + 2, 0] : SSet.{max u v}) ⟶ SimplicialNerve C))
    (hfree : ∀ j j' (d : SimplexCategoryᵒᵖ) (x : (Λ[r + 2, 0] : SSet.{max u v}).obj d),
      (∀ i, SSet.stdSimplex.asOrderHom x.1 i ≠ 0) → (h j).app d x = (h j').app d x)
    (hedge : ∀ j, firstEdge r ≫ h j = mapEdge (inc j)) :
    ∃ g : J → ((Δ[r + 2] : SSet.{max u v}) ⟶ SimplicialNerve C),
      (∀ j, (Λ[r + 2, 0] : (Δ[r + 2] : SSet.{max u v}).Subcomplex).ι ≫ g j = h j) ∧
        ∀ j j', SSet.stdSimplex.δ 0 ≫ g j = SSet.stdSimplex.δ 0 ≫ g j' := by
  let E := firstEdge.{max u v} r
  have hv : ∀ j, (h j).app _ (E.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) = vertexOf (m j) := fun j =>
    (congrArg (fun φ : (Δ[1] : SSet.{max u v}) ⟶ _ =>
      φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) (hedge j)).trans (mapEdge_app_zero _)
  have H : BottomTransfer.IsConstantAtZero m j₀ h (hornSplit r) := by
    refine ⟨fun j d x hx => ?_, fun j d x hx =>
      hfree j j₀ d x (ne_zero_of_thr r x.1 hx)⟩
    have hx' : x = (Λ[r + 2, 0] : SSet.{max u v}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (E.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) := Subtype.ext (SSet.stdSimplex.ext _ _ fun i =>
      (eq_zero_of_thr r x.1 hx i).trans rfl)
    rw [hx', NatTrans.naturality_apply, hv]
  let P := pairing inc hinc
  -- the first edge of the paired horn is degenerate
  have hP : E ≫ P.nerveMap H = SSet.const (vertexOf m') := by
    have H₁ : BottomTransfer.IsConstantAtZero m j₀ (fun j => mapEdge (inc j)) (𝟙 Δ[1]) := by
      rw [← firstEdge_hornSplit r, ← funext hedge]
      exact H.comp E
    rw [P.comp_nerveMap]
    exact (P.nerveMap_eq_of_eq _ H₁ hedge (firstEdge_hornSplit r)).trans
      (nerveMap_pairing_mapEdge inc hinc H₁)
  have := (quasicategory_iff_of_isTerminal
    (SSet.stdSimplex.isTerminalObj₀.from (SimplicialNerve C : SSet.{max u v}))
    SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  have := HomInitial.quasicategory_point.{max u v}
  let e := SSet.yonedaEquiv E
  have he : (P.nerveMap H).app _ e = (SimplicialNerve C).σ 0 (vertexOf m') := by
    rw [← SSet.yonedaEquiv_comp, hP]
    rfl
  obtain ⟨K, hK, -⟩ := JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge
    (F := SSet.stdSimplex.isTerminalObj₀.from (SimplicialNerve C : SSet.{max u v}))
    (P.nerveMap H) (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    e rfl rfl ⟨(Edge.InvStruct.invStructId (vertexOf m')).ofEq he.symm⟩
  let τ := (SSet.stdSimplex.{max u v}).map (splitZero (r + 2))
  have HK : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{max u v + 1} => m') PUnit.unit
      (fun _ => K) τ := by
    refine ⟨fun _ d x hx => ?_, fun _ _ _ _ => rfl⟩
    let z : (Λ[r + 2, 0] : SSet.{max u v}) _⦋0⦌ := E.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
    have hx' : x = (Δ[r + 2] : SSet.{max u v}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z.1 :=
      SSet.stdSimplex.ext _ _ fun i => (eq_zero_of_thr r x hx i).trans rfl
    rw [hx', NatTrans.naturality_apply]
    refine congrArg _ ?_
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) z) hK).trans ?_
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hP).trans
      (SSet.const_app_vertex _ _)
  refine ⟨fun j => (restrict inc j).nerveMap HK, fun j => ?_, fun j j' => ?_⟩
  · rw [(restrict inc j).comp_nerveMap]
    have H' : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{max u v + 1} => m') PUnit.unit
        (fun _ => P.nerveMap H) (hornSplit r) :=
      ⟨fun _ d x hx => P.nerveMap_app_of_zero H x hx, fun _ _ _ _ => rfl⟩
    exact ((restrict inc j).nerveMap_eq_of_eq _ H' (fun _ => hK) rfl).trans
      (nerveMap_restrict_nerveMap_pairing inc hinc H j H')
  · ext d x
    have hx : ∀ a, thr.{v, max u v} τ ((SSet.stdSimplex.δ (0 : Fin (r + 3))).app d x) a = 1 := fun a => by
      change (splitZero (r + 2)).toOrderHom
        ((0 : Fin (r + 3)).succAbove (SSet.stdSimplex.asOrderHom x a.down)) = 1
      rw [Fin.succAbove_zero]
      exact (show (if (SSet.stdSimplex.asOrderHom x a.down).succ = 0 then (0 : Fin 2) else 1) = 1
        by simp)
    exact ((restrict inc j).nerveMap_app_of_one HK _ hx).trans
      ((restrict inc j').nerveMap_app_of_one HK _ hx).symm

variable {K : Type (max u v)} [Category.{max u v} K] [Quiver.IsThin K] [Nonempty K]
  (hK : ∀ {k k' : K}, (k ⟶ k') → k = k')

include hK in
/-- **A strict coproduct gives a colimit cone** on a category with no arrows but identities. -/
theorem isColimitOver_of_legs [Quasicategory (SimplicialNerve C)] {n : K → C} {n' : C}
    (ι : ∀ k, n k ⟶ n')
    (hι : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom n' y).obj d) k => sComp (constSimplex (ι k) d) x)
    {F : nerve (Join K (Fin 1)) ⟶ SimplicialNerve C}
    (hF : ∀ k, F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge k (0 : Fin 1))) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (ι k))) :
    IsColimitOver (Limits.terminal.from _) F := by
  intro r f w _ hf
  let h : K → ((Λ[r + 2, 0] : SSet.{max u v}) ⟶ SimplicialNerve C) :=
    fun k => rimPart k (r + 1) ≫ f
  have hfree : ∀ (k k' : K) (d : SimplexCategoryᵒᵖ) (x : (Λ[r + 2, 0] : SSet.{max u v}).obj d),
      (∀ i, SSet.stdSimplex.asOrderHom x.1 i ≠ 0) → (h k).app d x = (h k').app d x :=
    fun k k' d x hx =>
      congrArg (f.app d) (Subtype.ext (coneSimplex_app_eq_of_ne_zero k k' x.1 hx))
  have hedge : ∀ k, firstEdge r ≫ h k = mapEdge (ι k) := fun k => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← hF, ← hf]
    change f.app _ ((rimPart k (r + 1)).app _ (SSet.yonedaEquiv (firstEdge r))) =
      f.app _ ((toRim r).app _ _)
    refine congrArg (f.app _) (Subtype.ext (ComposableArrows.ext₁ rfl rfl ?_))
    have := hom_right_subsingleton (Join.left k : Join K (Fin (r + 2))) 0
    exact Subsingleton.elim (α := (Join.left k : Join K (Fin (r + 2))) ⟶ Join.right 0) _ _
  obtain ⟨g, hg, hg₀⟩ := exists_fillers ι hι r (Classical.arbitrary K) h hfree hedge
  obtain ⟨G, hG⟩ := exists_join_desc hK g hg₀
  refine ⟨G, rim_hom_ext hK fun k => ?_, Limits.terminal.hom_ext _ _⟩
  rw [← Category.assoc, rimPart_ι, Category.assoc, hG, hg]

end CoherentNerve.Coproduct

end
