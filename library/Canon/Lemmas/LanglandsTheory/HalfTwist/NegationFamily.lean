import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.LanglandsTheory.HalfTwist.SignTwist

/-!
# Negation of every sheaf, naturally

Negation at the crossing of the interval is a family of endomorphisms of all quasi-coherent
sheaves on a prestack.  It is the twist of the family of their modules by the sign of the
crossing, so it commutes with pullback on the nose and is negation of the module at every dg
point.

## Main definitions and results

* `LanglandsTheory.SignTwist.negFamily Y`: the family, with its two ends the identity.
* `LanglandsTheory.SignTwist.negFamily_pullback`: it commutes with pullback.
* `LanglandsTheory.SignTwist.qcohFamily_negFamily`: its values.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack SSet

noncomputable section

namespace LanglandsTheory.SignTwist

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Equal maps and signs have equal twists. -/
theorem twist_congr {A : SSet.{u + 1}} {s s' : A ⟶ moduleFamily k}
    {hs : s ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1)}
    {hs' : s' ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1)}
    {ε ε' : A ⟶ nerve Signs.{u}} (h : s = s') (h' : ε = ε') :
    twist s hs ε = twist s' hs' ε' := by
  subst h h'
  rfl

/-- The sign minus one of the crossing of the interval. -/
def crossingSigns : (Δ[1] : SSet.{u + 1}) ⟶ nerve Signs.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
    (show (SingleObj.star _ : Signs.{u}) ⟶ SingleObj.star _ from ULift.up (-1)))

/-- A constant chain of the interval has signs one. -/
theorem signOf_crossingSigns_const {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (i j : ULift.{u} (Fin (d.unop.len + 1))) (h : i ≤ j) :
    signOf (CoherentNerve.down.{u} _ ⋙ (show ComposableArrows Signs.{u} d.unop.len from
      crossingSigns.app d ((Δ[1] : SSet.{u + 1}).map (d.unop.const ⦋0⦌ 0).op t))) h = 1 := by
  have e := NatTrans.naturality_apply crossingSigns.{u} (d.unop.const ⦋0⦌ 0).op t
  change signOf (CoherentNerve.down.{u} _ ⋙ (show ComposableArrows Signs.{u} d.unop.len from
    crossingSigns.app d _)) h = 1
  rw [e]
  exact congrArg ULift.down ((show ComposableArrows Signs.{u} 0 from
    crossingSigns.app _ t).map_id 0)

/-- The whole interval has the sign minus one. -/
theorem signOf_crossingSigns_id :
    signOf (CoherentNerve.down.{u} 1 ⋙ (show ComposableArrows Signs.{u} 1 from
      crossingSigns.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))))
      (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le (1 : Fin 2)) = -1 := by
  rw [show crossingSigns.{u}.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = _ from
    (SSet.yonedaEquiv_comp (𝟙 _) crossingSigns.{u}).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (Equiv.apply_symm_apply _ _))]
  rfl

variable (Y : Prestack k)

/-- The family of the modules of the sheaves, read along the crossing, has one position. -/
theorem nfin_crossing_qcohFamily :
    ((dgPoints Y : SSet.{u + 1}) ◁ snd (Δ[1] : SSet.{u + 1}) (QCoh Y : SSet.{u + 1}) ≫
        qcohFamily Y) ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  have h := qcohFamily_comp_proj Y =≫ snd _ _
  rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_snd, lift_snd, SSet.comp_const] at h
  rw [Category.assoc, h, SSet.comp_const]

/-- The family of modules of the negations. -/
def negModules : (dgPoints Y : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1})) ⟶
    moduleFamily k :=
  twist ((dgPoints Y : SSet.{u + 1}) ◁ snd _ _ ≫ qcohFamily Y) (nfin_crossing_qcohFamily Y)
    (snd _ _ ≫ fst _ _ ≫ crossingSigns)

/-- The negations are sheaves. -/
theorem exists_negFamily : ∃ Ψ : (Δ[1] : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ QCoh Y,
    (dgPoints Y : SSet.{u + 1}) ◁ Ψ ≫ qcohFamily Y = negModules Y := by
  refine MarkedPair.exists_hom_sectionsAt (negModules Y) ?_ fun e z => ?_
  · have h := qcohFamily_comp_proj Y
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have h₁ := h =≫ fst _ _
      rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_fst, lift_fst] at h₁
      rw [negModules, moduleFamilyProj, Category.assoc, lift_fst, twist_comp_algebra,
        Category.assoc, h₁, whiskerLeft_fst_assoc]
      simp only [MarkedPair.baseAt, Category.assoc, whiskerRight_fst, lift_fst_assoc,
        Category.id_comp]
    · rw [negModules, moduleFamilyProj, Category.assoc, lift_snd, twist_comp_nFin]
      simp only [MarkedPair.baseAt, Category.assoc, whiskerRight_snd, lift_snd, SSet.comp_const]
  · exact isCoCartesianEdge_twist _ _ _ _ (MarkedPair.isCoCartesianEdge_sectionFamily e z.2)

/-- **Negation of all sheaves, as a family over the interval.** -/
def negFamily : (Δ[1] : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ QCoh Y :=
  (exists_negFamily Y).choose

/-- The modules of the negations. -/
theorem whiskerLeft_negFamily :
    (dgPoints Y : SSet.{u + 1}) ◁ negFamily Y ≫ qcohFamily Y = negModules Y :=
  (exists_negFamily Y).choose_spec

/-- At a constant parameter the negation is the identity. -/
theorem lift_const_negFamily (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    lift (SSet.const t) (𝟙 (QCoh Y : SSet.{u + 1})) ≫ negFamily Y = 𝟙 _ := by
  refine qcoh_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_negFamily,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, negModules,
    ← comp_twist _ _ _ _ (by rw [Category.assoc, nfin_crossing_qcohFamily, SSet.comp_const])]
  ext d a
  refine (twist_app_of_forall _ _ _ a fun i j h => signOf_crossingSigns_const t i j h).trans ?_
  rfl

/-- **Negation commutes with pullback.** -/
theorem negFamily_pullback {X : Prestack k} (f : X ⟶ Y) :
    (Δ[1] : SSet.{u + 1}) ◁ underlyingPullback f ≫ negFamily X =
      negFamily Y ≫ underlyingPullback f := by
  refine qcoh_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_negFamily,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_underlyingPullback,
    whisker_exchange_assoc, whiskerLeft_negFamily, negModules, negModules,
    ← comp_twist _ _ _ _ (by rw [Category.assoc, nfin_crossing_qcohFamily, SSet.comp_const]),
    ← comp_twist _ _ _ _ (by rw [Category.assoc, nfin_crossing_qcohFamily, SSet.comp_const])]
  refine twist_congr ?_ ?_
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_snd,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_underlyingPullback,
      whisker_exchange_assoc, ← whisker_exchange_assoc]
  · simp

/-- **At a dg point the negation of a sheaf is negation of its module.** -/
theorem qcohFamily_negFamily (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (qcohFamily Y).app _ ((dgPoints Y : SSet.{u + 1}).σ 0 y,
        (negFamily Y).app _ (SSet.yonedaEquiv (𝟙 Δ[1]), (QCoh Y : SSet.{u + 1}).σ 0 F)) =
      SemifreeTuple.negEdge (((qcohFamily Y).app _ (y, F)).obj ⟨⟨0⟩⟩) := by
  let x : ((dgPoints Y : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗
      (QCoh Y : SSet.{u + 1}))).obj (op ⦋1⦌) :=
    ((dgPoints Y : SSet.{u + 1}).σ 0 y,
      (SSet.yonedaEquiv (𝟙 Δ[1]), (QCoh Y : SSet.{u + 1}).σ 0 F))
  have e : (qcohFamily Y).app _ (((dgPoints Y : SSet.{u + 1}) ◁ negFamily Y).app _ x) =
      (negModules Y).app _ x := by
    rw [← NatTrans.comp_app_apply, whiskerLeft_negFamily]
  refine Eq.trans e ?_
  refine twist_app_of_eq_σ _ _ _ _ _ ?_ signOf_crossingSigns_id
  exact SSet.σ_naturality_apply (qcohFamily Y) (0 : Fin 1) (y, F)

end LanglandsTheory.SignTwist

end
