/-
Two objects of the envelope of the little cubes that no equivalence identifies.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion

/-!
# Two objects of the envelope of the little cubes

Over the pointed set `⟨1⟩` the symmetric monoidal envelope of the little cubes has the objects one
cube and no cube.  They are not equivalent, because a cube does not embed in the empty union.

## Main result

* `FurtherNotions.exists_objects_envelope`: the two objects.
-/

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat FactorizationHomology

noncomputable section

namespace FurtherNotions

variable {n : ℕ}

/-- The union of `k` cubes over `⟨1⟩`. -/
abbrev unionVertex (n k : ℕ) : (OperadicNerve (CubeObj.points n) CubeObj.continuous_comp) _⦋0⦌ :=
  OperadicNerve.vertex (CubeObj.family fun _ : Fin 1 => k)

/-- One cube and the empty union are not equivalent. -/
theorem not_isInvertibleEdge_unionVertex (e : Edge (unionVertex n 1) (unionVertex n 0)) :
    ¬ IsInvertibleEdge e := by
  intro h
  obtain ⟨X, Y, F, hF⟩ := OperadicNerve.exists_edge_eq e.edge
  obtain rfl : X = CubeObj.family fun _ : Fin 1 => 1 := OperadicNerve.vertex_injective
    ((OperadicNerve.δ_one_edge F).symm.trans (hF ▸ e.src_eq))
  obtain rfl : Y = CubeObj.family fun _ : Fin 1 => 0 := OperadicNerve.vertex_injective
    ((OperadicNerve.δ_zero_edge F).symm.trans (hF ▸ e.tgt_eq))
  let α : FinPtd.of.{1} 1 ⟶ FinPtd.of.{1} 1 := OperadicNerve.Fam.Hom.index F
  have hα : (e.map (OperadicNerve.proj _ _)).edge = (nerve.edgeMk α).edge :=
    (congrArg ((OperadicNerve.proj _ _).app _) hF).trans (OperadicNerve.proj_app_edge F)
  have : IsIso α := isIso_of_isInvertibleEdge_edgeMk _ (isInvertibleEdge_of_edge_eq hα (h.map _))
  have h0 : α (0 : Fin 1) ≠ none := fun h0 => by
    have h1 := congrFun (IsIso.hom_inv_id α) (0 : Fin 1)
    change Option.bind (α (0 : Fin 1)) (inv α) = some (0 : Fin 1) at h1
    rw [h0] at h1
    exact Option.some_ne_none _ h1.symm
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨g, -⟩ := OperadicNerve.Fam.Hom.exists_of_index_eq_some F hj
  exact (g.1.map ((0 : Fin 1), cubeCentre n)).1.elim0

/-- The unions of cubes lie over `⟨1⟩`. -/
theorem proj_unionVertex (k : ℕ) : (cubeEnvelope n).2.app _
    ((Checks.CubeEnvelope.familiesIso n).hom.app _ (unionVertex n k)) = NFin.pt 1 := by
  refine Eq.trans ?_ (OperadicNerve.proj_app_vertex (U := CubeObj.points n)
    (hC := CubeObj.continuous_comp) (CubeObj.family fun _ : Fin 1 => k))
  rw [← Checks.CubeEnvelope.familiesIso_hom_proj]
  rfl

/-- Over `⟨1⟩` the envelope of the little cubes has two objects, one cube and no cube, that no
equivalence identifies. -/
theorem exists_objects_envelope (n : ℕ) :
    ∃ a b : (Checks.CubeEnvelope.envelope n) _⦋0⦌,
      (symmetricMonoidalEnvelope.proj _).app _ a = nfinIso.hom.app _ (NFin.pt 1) ∧
        (symmetricMonoidalEnvelope.proj _).app _ b = nfinIso.hom.app _ (NFin.pt 1) ∧
          ∀ {Y : SSet.{1}} (Φ : Checks.CubeEnvelope.envelope n ⟶ Y), IsEquivalence Φ →
            Φ.app _ a ≠ Φ.app _ b := by
  have key : ∀ k, ∃ a : (Checks.CubeEnvelope.envelope n) _⦋0⦌,
      (Checks.CubeEnvelope.comparison n).app _ a =
        (Checks.CubeEnvelope.familiesIso n).hom.app _ (unionVertex n k) := fun k => by
    obtain ⟨P, hP⟩ := Checks.CubeEnvelope.surjective_family
      (CubeObj.family (n := n) fun _ : Fin 1 => k)
    let T := (CoherentNerve.ofNerve (Checks.CubeEnvelope.Pair n)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ P)
    refine ⟨(Checks.CubeEnvelope.envelopeIso n).hom.app _ T, ?_⟩
    refine (congrArg ((CoherentNerve.mapOfEnriched (Checks.CubeEnvelope.toFamilies n) ≫
      (Checks.CubeEnvelope.familiesIso n).hom).app (op ⦋0⦌))
        ((Checks.CubeEnvelope.envelopeIso n).hom_inv_id_app_apply (op ⦋0⦌) T)).trans ?_
    exact congrArg ((Checks.CubeEnvelope.familiesIso n).hom.app (op ⦋0⦌))
      (CoherentNerve.vertex_ext hP)
  have hproj : ∀ {k a}, (Checks.CubeEnvelope.comparison n).app _ a =
      (Checks.CubeEnvelope.familiesIso n).hom.app _ (unionVertex n k) →
        (symmetricMonoidalEnvelope.proj _).app _ a = nfinIso.hom.app _ (NFin.pt 1) := by
    intro k a h
    rw [← Checks.CubeEnvelope.comparison_proj]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [h, proj_unionVertex]
  obtain ⟨a, ha⟩ := key 1
  obtain ⟨b, hb⟩ := key 0
  refine ⟨a, b, hproj ha, hproj hb, fun Φ hΦ h => ?_⟩
  have := hΦ.1
  have := isEquivalence_hoFunctor_map hΦ
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso ((hoFunctor.map Φ).toFunctor.preimageIso
    (X := Truncated.HomotopyCategory.mk a) (Y := Truncated.HomotopyCategory.mk b)
    (eqToIso (congrArg Truncated.HomotopyCategory.mk h)))
  let G := Checks.CubeEnvelope.comparison n ≫ (Checks.CubeEnvelope.familiesIso n).inv
  have hG : ∀ {c k}, (Checks.CubeEnvelope.comparison n).app _ c =
      (Checks.CubeEnvelope.familiesIso n).hom.app _ (unionVertex n k) →
        G.app _ c = unionVertex n k := fun h =>
    (congrArg ((Checks.CubeEnvelope.familiesIso n).inv.app _) h).trans
      ((Checks.CubeEnvelope.familiesIso n).hom_inv_id_app_apply _ _)
  exact not_isInvertibleEdge_unionVertex
    (Edge.mk (e.map G).edge ((e.map G).src_eq.trans (hG ha)) ((e.map G).tgt_eq.trans (hG hb)))
    (isInvertibleEdge_of_edge_eq (f := e.map G) rfl (he.map G))

/-- The active arrow of an object of the envelope is that of its cubes with their map. -/
theorem envelopeIso_inv_comp_toPointedArrows :
    (Checks.CubeEnvelope.envelopeIso n).inv ≫ Checks.CubeEnvelope.toPointedArrows n =
      pullback.snd (LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom)
        ((activeArrowCategory (𝟙 finPointedNerve.{1})).ι ≫ evalArrow _ 0) ≫ Subcomplex.ι _ := by
  have h : Checks.CubeEnvelope.toPointedArrows n =
      Checks.CubeEnvelope.toActive n ≫ (activeArrowCategory (𝟙 finPointedNerve.{1})).ι :=
    (Subcomplex.lift_ι _ _).symm
  rw [h]
  exact (Checks.CubeEnvelope.isPullback_toActive n).isoPullback_inv_snd_assoc _

/-- The object of the envelope with the active map `α` from `⟨l⟩` to `⟨m⟩` goes to the family of
unions of cubes whose member `j` has the cubes that `α` sends to `j`. -/
theorem comparison_app_of_arrow {v : (Checks.CubeEnvelope.envelope n) _⦋0⦌} {l m : ℕ}
    (α : Fin l → Fin m)
    (h : edgeOfArrowVertex ((pullback.snd (LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom)
        ((activeArrowCategory (𝟙 finPointedNerve.{1})).ι ≫ evalArrow _ 0) ≫
          Subcomplex.ι _).app _ v) =
      nfinIso.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} l)
        (X₁ := FinPtd.of.{1} m) fun c => some (α c))) :
    (Checks.CubeEnvelope.comparison n).app _ v = (Checks.CubeEnvelope.familiesIso n).hom.app _
      (OperadicNerve.vertex (CubeObj.family fun j => Fintype.card {c // α c = j})) := by
  let T := (Checks.CubeEnvelope.envelopeIso n).inv.app (op ⦋0⦌) v
  rw [← envelopeIso_inv_comp_toPointedArrows] at h
  have hT : nfinIso.hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Checks.CubeEnvelope.Pair.arrow (T.obj ⟨⟨0⟩⟩))) = _ :=
    (Checks.CubeEnvelope.edgeOfArrowVertex_toPointedArrows T).symm.trans h
  have hX : T.obj ⟨⟨0⟩⟩ = Checks.CubeEnvelope.Pair.mk m l α :=
    Checks.CubeEnvelope.arrow_obj_injective (congrArg ComposableArrows.arrowEquiv
      (((isIso_iff_bijective (nfinIso.{1}.hom.app (op ⦋1⦌))).1 inferInstance).1 hT))
  have hF : (CoherentNerve.mapOfEnriched (Checks.CubeEnvelope.toFamilies n)).app (op ⦋0⦌) T =
      OperadicNerve.vertex (CubeObj.family fun j => Fintype.card {c // α c = j}) :=
    CoherentNerve.vertex_ext (congrArg Checks.CubeEnvelope.Pair.family hX)
  exact congrArg ((Checks.CubeEnvelope.familiesIso n).hom.app (op ⦋0⦌)) hF

end FurtherNotions
