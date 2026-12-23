import Canon.Lemmas.InfinityCat.CatColimits.CoconeOfMap
import Canon.Lemmas.InfinityCat.CatElements.ElementValues
import Canon.Lemmas.InfinityCat.CatElements.StagePairings

/-!
# Values of elements at edges of stages

## Main results

* `InfinityCat.CatObj.isInvertibleEdge_act`: an invertible edge of a value, acted on by an edge
  of a mapping space, is invertible.
* `InfinityCat.isInvertibleEdge_catValue_edge`: over the first two vertices of an edge the
  values of an element at edges of stages are invertible when it is a transport edge.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

/-- An invertible edge of an infinity-category is carried to an invertible edge by an edge of a
mapping space. -/
theorem CatObj.isInvertibleEdge_act {X Y : CatObj.{u}} (w : (sHom X Y) _⦋1⦌)
    {z : X.carrier _⦋1⦌} (hz : X.carrier.IsInvertibleEdge z) :
    Y.carrier.IsInvertibleEdge (CatObj.act w z) := by
  obtain ⟨I⟩ := hz
  obtain ⟨J⟩ := (w.2 (𝟙 _)).nonempty_invStruct
  have h := (IsInvertibleEdge.of_prod
    (e := Edge.mk' (X := (X.carrier ⊗ sHom X.carrier Y.carrier : SSet.{u})) (z, w.1))
    (isInvertibleEdge_of_edge_eq rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩)
    (isInvertibleEdge_of_edge_eq (Functor.map_id_apply _ _ _)
      ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩)).map ((ihom.ev X.carrier).app Y.carrier)
  have : ((𝟭 SSet.{u}).obj Y.carrier).Quasicategory := inferInstanceAs Y.carrier.Quasicategory
  obtain ⟨L⟩ := h.nonempty_invStruct
  exact ⟨L.ofEq rfl⟩

/-- Invertibility respects equality with the infinity-category. -/
theorem CatObj.isInvertibleEdge_congr {X Y : CatObj.{u}} {x : X.carrier _⦋1⦌}
    {y : Y.carrier _⦋1⦌}
    (h : (⟨X, x⟩ : Σ Z : CatObj.{u}, Z.carrier.obj (op ⦋1⦌)) = ⟨Y, y⟩)
    (hx : X.carrier.IsInvertibleEdge x) : Y.carrier.IsInvertibleEdge y := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  exact hx

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}

/-- A constant chain of stages has a degenerate value. -/
theorem isInvertibleEdge_catValue_of_eq {e : SimplexCategoryᵒᵖ} (x : (catElements p).obj e)
    {j : Idx.{u} e} (v : (StageChains j).obj (op ⦋1⦌)) (hv : v.obj 0 = v.obj 1) :
    ((simplexValue p x.1).obj ⟨j⟩).carrier.IsInvertibleEdge (catValue x j v) := by
  obtain ⟨a, rfl⟩ : v ∈ Set.range ⇑(ConcreteCategory.hom ((StageChains j).σ (n := 0) 0)) :=
    (PartialOrder.mem_range_nerve_σ_iff (X := Stage (SimplicialThickening.mk j)) v 0).2 hv
  have h : catValue x j ((StageChains j).σ 0 a) =
      ((simplexValue p x.1).obj ⟨j⟩).carrier.σ 0 (catValue x j a) :=
    catValue_map x j (SimplexCategory.σ 0).op a
  rw [h]
  exact ⟨(Edge.InvStruct.invStructId (catValue x j a)).ofEq rfl⟩

/-- At the start of an edge all stages are the trivial one, and at its end the only edge of
stages that is not constant is the step that defines transport edges. -/
theorem isInvertibleEdge_catValue_edge {c : (catElements p) _⦋1⦌}
    (hc : IsTransportEdge CatObj.forget p c) {j : Idx.{u} (op ⦋1⦌)}
    (v : (StageChains j).obj (op ⦋1⦌)) :
    ((simplexValue p c.1).obj ⟨j⟩).carrier.IsInvertibleEdge (catValue c j v) := by
  have hsub : ∀ {a b : Stage (SimplicialThickening.mk j)}, a.start.as = b.start.as → a = b := by
    intro a b h
    refine stage_ext h (Set.ext fun t => ?_)
    have key : ∀ {a b : Stage (SimplicialThickening.mk j)}, a.start.as = b.start.as →
        t ∈ a.path.I → t ∈ b.path.I := fun {a b} h ht => by
      have h2 : t = b.start.as ∨ t = j := by
        have h₁ := h ▸ a.path.left_le t ht
        have h₂ : t ≤ j := a.path.le_right t ht
        rcases h₁.lt_or_eq with hlt | heq
        · refine Or.inr (ULift.ext _ _ (Fin.ext ?_))
          have hlt' : (b.start.as.down : ℕ) < (t.down : ℕ) := hlt
          have h₂' : (t.down : ℕ) ≤ (j.down : ℕ) := h₂
          have : (j.down : ℕ) < 2 := j.down.isLt
          omega
        · exact Or.inl heq.symm
      rcases h2 with rfl | rfl
      · exact b.path.left
      · exact b.path.right
    exact ⟨key h, key h.symm⟩
  by_cases hv : v.obj 0 = v.obj 1
  · exact isInvertibleEdge_catValue_of_eq c v hv
  · have hlt : ((v.obj 0).start.as.down : ℕ) < ((v.obj 1).start.as.down : ℕ) :=
      show (v.obj 0).start.as < (v.obj 1).start.as from
        lt_of_le_of_ne (leOfHom (v.map (homOfLE (Fin.zero_le (1 : Fin 2))))).1 fun e => hv (hsub e)
    have h₁ : ((v.obj 1).start.as.down : ℕ) ≤ (j.down : ℕ) :=
      (SimplicialThickening.Path.le (v.obj 1).path : (v.obj 1).start.as ≤ j)
    have hj2 : (j.down : ℕ) < 2 := j.down.isLt
    obtain rfl : j = edgeEnd.{u}.as := ULift.ext _ _ (Fin.ext (show (j.down : ℕ) = 1 by omega))
    have h1 : (v.obj 1).start.as.down.val = 1 := by omega
    have h0 : (v.obj 0).start.as.down.val = 0 := by omega
    obtain rfl : v = transportStep.{u} := by
      refine CategoryTheory.Functor.ext (fun l => ?_) fun _ _ _ => Subsingleton.elim _ _
      fin_cases l
      · exact hsub (ULift.ext _ _ (Fin.ext h0))
      · exact hsub (ULift.ext _ _ (Fin.ext h1))
    exact hc

end InfinityCat
