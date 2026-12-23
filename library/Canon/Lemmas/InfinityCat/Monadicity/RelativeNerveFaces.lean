import Canon.Lemmas.InfinityCat.Monadicity.FinalSection
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian

/-!
# Faces of last values in relative nerves

The last value of a simplex of a relative nerve has as faces the last values of the faces, pushed
along the chain.  So triangles of the relative nerve give triangles of the value at the last
object, and maps of relative nerves of transformations preserve coCartesian edges.

## Main results

* `InfinityCat.Monadicity.δ_lastValue`, `InfinityCat.Monadicity.lastValue_nerveMapNat`.
* `InfinityCat.Monadicity.eq_valueIncl`: vertices are included values.
* `InfinityCat.Monadicity.mapsCoCartesianEdges_nerveMapNat`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}

/-- A face of the last value is the last value of the face, pushed along the chain. -/
theorem δ_lastValue {n : ℕ} (s : RelativeNerveSimplex F ⦋n + 1⦌) (i : Fin (n + 2)) {a b : I}
    (f : a ⟶ b) (h : s.chain.obj (Fin.last (n + 1)) = b)
    (h' : s.chain.obj ((SimplexCategory.δ i).toOrderHom (Fin.last n)) = a)
    (hf : s.chain.map (homOfLE (Fin.le_last ((SimplexCategory.δ i).toOrderHom (Fin.last n)))) =
      eqToHom h' ≫ f ≫ eqToHom h.symm) :
    (F.obj b).δ i (lastValue s h) = (F.map f).app _
      (lastValue (show RelativeNerveSimplex F ⦋n⦌ from (relativeNerve F).δ i s) h') := by
  refine (map_lastValue s (SimplexCategory.δ i) h h').trans ?_
  refine congrArg (fun g => (F.map g).app (op ⦋n⦌) _) ?_
  refine (congrArg (fun g => eqToHom h'.symm ≫ g ≫ eqToHom h) hf).trans ?_
  simp

/-- Last values commute with transformations. -/
theorem lastValue_nerveMapNat (α : F ⟶ G) {k : SimplexCategory} (s : RelativeNerveSimplex F k)
    {i : I} (h : s.chain.obj (Fin.last k.len) = i) :
    lastValue (show RelativeNerveSimplex G k from (nerveMapNat α).app (op k) s) h =
      (α.app i).app (op k) (lastValue s h) := by
  subst h
  refine (lastValue_rfl (mapSimplex α s)).trans ?_
  rw [lastValue_rfl]
  rfl

/-- A vertex is the inclusion of its last value. -/
theorem eq_valueIncl {s : (relativeNerve F) _⦋0⦌} {i : I}
    (h : (show RelativeNerveSimplex F ⦋0⦌ from s).chain.obj (Fin.last 0) = i) :
    s = (valueIncl F i).app _ (lastValue (show RelativeNerveSimplex F ⦋0⦌ from s) h) := by
  let e : nerve I ⟶ nerve I := 𝟙 _
  let w : (fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex i)) : SSet.{u}) _⦋0⦌ :=
    ⟨s, (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ h)⟩
  have hw : (valueIncl F i).app _ ((fibreValueIso F e i).inv.app _ w) = s :=
    congrArg Subtype.val (congr($(NatTrans.congr_app (fibreValueIso F e i).inv_hom_id _) w))
  refine hw.symm.trans (congrArg ((valueIncl F i).app _) ?_)
  exact (lastValue_valueIncl i _).symm.trans (lastValue_congr hw _ h)

/-- The map of relative nerves of a transformation of diagrams of quasicategories preserves
coCartesian edges. -/
theorem mapsCoCartesianEdges_nerveMapNat (hF : ∀ i, Quasicategory (F.obj i))
    (hG : ∀ i, Quasicategory (G.obj i)) (α : F ⟶ G) (e : (relativeNerve F) _⦋1⦌)
    (he : IsCoCartesianEdge (Export.relativeNerve.proj F) e) :
    IsCoCartesianEdge (Export.relativeNerve.proj G) ((nerveMapNat α).app _ e) := by
  refine isCoCartesianEdge_proj hG _ ?_
  obtain ⟨J⟩ := isInvertibleEdge_lastValue hF he
    (Y := (show RelativeNerveSimplex F ⦋1⦌ from e).chain.obj (Fin.last 1)) rfl
  exact SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := (Edge.mk' _).map (α.app _))
    (lastValue_nerveMapNat α (show RelativeNerveSimplex F ⦋1⦌ from e) rfl).symm
    ⟨J.map (α.app _)⟩

end

end InfinityCat.Monadicity
