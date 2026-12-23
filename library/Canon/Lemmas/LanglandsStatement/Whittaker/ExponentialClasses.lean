import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LevelZero
import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialLaws

/-!
# The classes of the frames of the exponential crystal

The exponential crystal has, at a semifree algebra with a class, for each lift of the class a basis
of the classes of degree zero of its module. Bases of two lifts differ by the exponential of the
difference, and maps take the basis of a lift to that of its image.

## Main definitions and results

* `LanglandsStatement.ClassLift p`: the lifts of the class of a semifree algebra with a class.
* `LanglandsStatement.IsExponentialDModule.exists_classes`: the bases.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry InfinityCat CommDGAlgCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- The lifts of the class of a semifree algebra with a class to cycles. -/
abbrev ClassLift (p : (semifreeClasses k).Elements) : Type u :=
  {a : zeroCycles p.1.1 //
    ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 a) = p.2}

variable [Algebra ℚ k]
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The classes of the frames of the exponential crystal.** -/
theorem IsExponentialDModule.exists_classes (he : IsExponentialDModule e) :
    ∃ v : ∀ p : (semifreeClasses k).Elements, ClassLift p →
        (classesPair e p).module.toDGModule.homology 0,
      (∀ p a, Function.Bijective fun r : p.1.1.zeroHomology => r • v p a) ∧
      (∀ p (a b : ClassLift p), IsNilpotent (toZeroHomology p.1.1 (b.1 - a.1)) →
        v p b = nilpotentExp (k := k) (toZeroHomology p.1.1 (b.1 - a.1)) • v p a) ∧
      ∀ {p q : (semifreeClasses k).Elements} (φ : p ⟶ q) (a : ClassLift p) (b : ClassLift q),
        zeroCyclesMap (underlyingAlgMap φ.val) a.1 = b.1 → classesPush e φ (v p a) = v q b := by
  obtain ⟨s, hs, hc⟩ := he
  let β (p : (semifreeClasses k).Elements) := DGModule.homologyMapAlong
    (levelConstants (classesPair e p).tuple) (toLevel (classesPair e p).tuple (0 : Fin 1)) 0
  have hβ (p) : Function.Bijective (β p) :=
    SemifreePair.homologyMapAlong_toLevel_bijective (classesPair e p).module 0
  let w (p : (semifreeClasses k).Elements) (a : ClassLift p) :
      (levelModule (classesPair e p).tuple (0 : Fin 1)).cycles 0 :=
    s _ _ (tupleOf_classesFamily e p) (0 : Fin 1)
      ⟨a.1, (reducedClass_linePoints p a.1).trans a.2⟩
  have hu (p) (a : ClassLift p) :
      ∃ u, levelCycle (classesPair e p).tuple (0 : Fin 1) u = w p a := by
    obtain ⟨u, hu⟩ := DGModule.toLevel_bijective_zero.2 (w p a).1
    exact ⟨⟨u, SemifreePair.mem_cycles_toLevel_zero_iff.1 (hu.symm ▸ (w p a).2)⟩, Subtype.ext hu⟩
  choose u hu using hu
  have hv (p) (a : ClassLift p) :
      β p (QuotientAddGroup.mk (u p a)) = QuotientAddGroup.mk (w p a) :=
    congrArg QuotientAddGroup.mk (Subtype.ext (congrArg Subtype.val (hu p a)))
  refine ⟨fun p a => QuotientAddGroup.mk (u p a), fun p a => ?_, fun p a b hn => ?_,
    fun {p q} φ a b hab => ?_⟩
  · have hκ := zeroHomologyMap_constIncl_bijective p.1.1
    have h := ((hs _ _ (tupleOf_classesFamily e p) (0 : Fin 1)).1
      ⟨a.1, (reducedClass_linePoints p a.1).trans a.2⟩).bijective_smul_class
    refine ((hβ p).of_comp_iff' _).1 ?_
    refine (congrArg Function.Bijective (funext fun r => ?_)).mpr (h.comp hκ)
    exact ((β p).map_smulₛₗ r _).trans (congrArg (_ • ·) (hv p a))
  · refine (hβ p).1 ((hv p b).trans (Eq.trans ?_ ((β p).map_smulₛₗ _ _).symm))
    refine ((hs _ _ (tupleOf_classesFamily e p) (0 : Fin 1)).2
      ⟨a.1, (reducedClass_linePoints p a.1).trans a.2⟩
      ⟨b.1, (reducedClass_linePoints p b.1).trans b.2⟩ hn).trans ?_
    refine congrArg₂ (· • ·) ?_ (hv p a).symm
    exact (map_nilpotentExp (zeroHomologyMap (levelConstants (classesPair e p).tuple)) hn).symm
  · let Y : SSet.{u + 1} := Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham
    let f := classesEdge e φ
    let ε : Y _⦋1⦌ := (linePoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)
    have hp : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) = Y.δ 1 ε :=
      (congrArg ((linePoints k).app _) (ComposableArrows.ext₀ rfl :
        nerveEquiv.symm p = (nerve _).δ 1 (ComposableArrows.mk₁ φ))).trans
          (SSet.δ_naturality_apply (linePoints k) 1 _)
    have hq : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm q) = Y.δ 0 ε :=
      (congrArg ((linePoints k).app _) (ComposableArrows.ext₀ rfl :
        nerveEquiv.symm q = (nerve _).δ 0 (ComposableArrows.mk₁ φ))).trans
          (SSet.δ_naturality_apply (linePoints k) 0 _)
    have key : ∀ S, (Prestack.sectionMap _ e).app _ ε = S → ∀ g, moduleEdgeMap S = g → ∀
        (hM : tupleOf ((Prestack.sectionMap _ e).app _ (Y.δ 1 ε)) =
          tupleOf ((moduleFamily k).δ 1 S))
        (hM' : tupleOf ((Prestack.sectionMap _ e).app _ (Y.δ 0 ε)) =
          tupleOf ((moduleFamily k).δ 0 S)) i j, g.indexHom i = some j → ∀ a b,
          ((degreeZeroCycles (k := k)).map ((constIncl
              (tupleOf ((moduleFamily k).δ 0 S)).alg.1).app (op ⦋0⦌))).hom b.1 =
            ((degreeZeroCycles (k := k)).map g.algHom).hom
              (((degreeZeroCycles (k := k)).map ((constIncl
                (tupleOf ((moduleFamily k).δ 1 S)).alg.1).app (op ⦋0⦌))).hom a.1) →
          (g.maps j).single i 0 (s _ _ hM i a).1 (s _ _ hM i a).2.1 -
              (s _ _ hM' j b).1 ∈
            (levelModule (tupleOf ((moduleFamily k).δ 0 S)) j).boundaries 0 := by
      rintro _ rfl _ rfl
      exact hc ε
    have hw (p) (a : ClassLift p) {y : Y _⦋0⦌} (h : (linePoints k).app (op ⦋0⦌)
        (nerveEquiv.symm p) = y) (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) =
          (classesPair e p).tuple) : ∃ ha, s y _ hM (0 : Fin 1) ⟨a.1, ha⟩ = w p a := by
      subst h
      exact ⟨_, rfl⟩
    have hM : tupleOf ((Prestack.sectionMap _ e).app _ (Y.δ 1 ε)) = (classesPair e p).tuple :=
      hp ▸ tupleOf_classesFamily e p
    have hM' : tupleOf ((Prestack.sectionMap _ e).app _ (Y.δ 0 ε)) = (classesPair e q).tuple :=
      hq ▸ tupleOf_classesFamily e q
    obtain ⟨ha, ea⟩ := hw p a hp hM
    obtain ⟨hb, eb⟩ := hw q b hq hM'
    have h := key (SemifreePair.edge f) (edge_classesEdge e φ).symm _
      (SemifreePair.moduleEdgeMap_edge f) hM hM' (0 : Fin 1) (0 : Fin 1)
      (congrArg (fun g => g (0 : Fin 1)) (tupleExtension_indexHom (SemifreePair.tupleHom f) _))
      ⟨a.1, ha⟩ ⟨b.1, hb⟩ (Subtype.ext ?_)
    · refine (classesPush_mk e φ _).trans ((DGModule.mk_eq_mk_iff_sub_mem _ _ _).2
        (SemifreePair.mem_boundaries_toLevel_zero_iff.1 ?_))
      have hx : ∀ x, x = levelCycle (classesPair e p).tuple (0 : Fin 1) (u p a) →
          ((tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌)).maps (0 : Fin 1)).single (0 : Fin 1)
              0 x.1 x.2.1 =
            (levelCycle (classesPair e q).tuple (0 : Fin 1) (pushCycle f (u p a))).1 := by
        rintro _ rfl
        exact single_moduleEdgeMap_levelCycle f (u p a)
      refine (congrArg (· ∈ _) ((map_sub _ _ _).trans (congrArg₂ (· - ·) ?_ ?_))).mpr h
      · exact (hx _ (ea.trans (hu p a).symm)).symm
      · exact congrArg Subtype.val ((hu q b).trans eb.symm)
    · have h₁ : ((tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌)).algHom :
          (tensorForms p.1.1).obj (op ⦋0⦌) ⟶ (tensorForms q.1.1).obj (op ⦋0⦌)) =
          formsMap (underlyingAlgMap φ.val) (op ⦋0⦌) :=
        (tupleExtension_algHom _ _).trans
          (congrArg (formsMap · (op ⦋0⦌)) (algMap_classesEdge e φ))
      refine Eq.trans ?_ (congrArg (fun h : (tensorForms p.1.1).obj (op ⦋0⦌) ⟶
        (tensorForms q.1.1).obj (op ⦋0⦌) => h.hom.toAlgHom
          (((constIncl p.1.1).app (op ⦋0⦌)).hom.toAlgHom a.1.1)) h₁).symm
      refine (congrArg (fun x : zeroCycles q.1.1 =>
        ((constIncl q.1.1).app (op ⦋0⦌)).hom.toAlgHom x.1) hab).symm.trans ?_
      exact (congrArg (fun h => h.hom.toAlgHom a.1.1)
        (constIncl_formsMap (underlyingAlgMap φ.val) (op ⦋0⦌))).symm

end LanglandsStatement

end
