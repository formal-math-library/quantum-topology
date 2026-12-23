/-
The free category on a Habiro Hopf algebra is the quotient by (f) and (n).
-/
import Canon.Lemmas.CategoryTheory.BPHopf.FactorizableUniversal
import Canon.Lemmas.FurtherTheory.HabiroHopf.OfBP
import Canon.Lemmas.FurtherTheory.HabiroHopf.ToBP
import Canon.StatementNotions.HabiroHopf.Functor

/-!
# The free category on a Habiro Hopf algebra and the quotient by `(f)` and `(n)`

A Habiro Hopf algebra and a factorizable anomaly-free BP Hopf algebra are the same structure, and
braided functors carry one as they carry the other.  So the free categories on them have the same
universal property.

## Main results

* `StatementNotions.exists_isEquivalence_isMappedToBP`: the equivalence of the two free categories.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory BPHopfObj.Transfer
open scoped MonObj ComonObj HopfObj

noncomputable section

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} [F.Braided] {X : C} {Y : D} {e : F.obj X ≅ Y}

/-- A functor carries the Habiro Hopf algebras of BP Hopf algebras as these. -/
theorem CarriesBP.ofBP {H : BPHopfObj X} {K : BPHopfObj Y} (h : CarriesBP F e H K)
    (hf : H.IsFactorizable) (hn : H.IsAnomalyFree) (kf : K.IsFactorizable)
    (kn : K.IsAnomalyFree) :
    CarriesHabiro F e (HabiroHopfObj.ofBP H hf hn) (HabiroHopfObj.ofBP K kf kn) :=
  letI := H.hopf
  letI := K.hopf
  ⟨h.hopf, h.copairing, Sq.comp F h.hopf.one (Sq.symm F h.ribbon)⟩

/-- A functor carries the BP Hopf algebras of Habiro Hopf algebras as these. -/
theorem CarriesHabiro.toBP {A : HabiroHopfObj X} {B : HabiroHopfObj Y}
    (h : CarriesHabiro F e A B) : CarriesBP F e A.toBP B.toBP := by
  let := A.hopf
  let := B.hopf
  have hi : Sq F e (unitIso F) A.integral B.integral :=
    Sq.comp F (Sq.comp F (Sq.leftUnitorInv F) (Sq.comp F (Sq.whiskerRight F h.ribbon) h.hopf.mul))
      (Sq.comp F (Sq.rightUnitorInv F) (Sq.comp F (Sq.whiskerLeft F h.ribbon) h.pairing))
  exact ⟨h.hopf, Sq.comp F (Sq.leftUnitorInv F) (Sq.comp F (Sq.whiskerRight F h.ribbonInv)
    h.hopf.mul), hi, Sq.comp F h.copairing (Sq.comp F (Sq.whiskerRight F hi) (Sq.leftUnitor F)),
    h.copairing⟩

/-- A functor that carries `A` to the Habiro Hopf algebra of the BP Hopf algebra of `B` carries it
to `B`. -/
theorem CarriesHabiro.of_ofBP_toBP {A : HabiroHopfObj X} {B : HabiroHopfObj Y}
    (h : CarriesHabiro F e A (.ofBP B.toBP B.isFactorizable_toBP B.isAnomalyFree_toBP)) :
    CarriesHabiro F e A B := by
  let := B.hopf
  have hr : η[Y] ≫ B.ribbonIso.inv = B.ribbon := one_comp_mulL _
  exact ⟨h.hopf, h.copairing, hr ▸ h.ribbon⟩

/-- A functor that carries `H` to the BP Hopf algebra of the Habiro Hopf algebra of `K` carries it
to `K`. -/
theorem CarriesBP.of_toBP_ofBP {H : BPHopfObj X} {K : BPHopfObj Y} (hf : K.IsFactorizable)
    (hn : K.IsAnomalyFree) (h : CarriesBP F e H (HabiroHopfObj.ofBP K hf hn).toBP) :
    CarriesBP F e H K := by
  let := K.hopf
  have hr : (HabiroHopfObj.ofBP K hf hn).ribbonIso.hom = K.ribbon.hom :=
    mulL_one_comp K.ribbon_mul
  have hi : (HabiroHopfObj.ofBP K hf hn).integral = K.integral := by
    have h' : (HabiroHopfObj.ofBP K hf hn).ribbonForm = K.ribbon.hom ≫ K.integral :=
      pairingOfBP_ribbon hf hn
    rw [HabiroHopfObj.integral, h', ← hr, Iso.inv_hom_id_assoc]
  have hc : (HabiroHopfObj.ofBP K hf hn).cointegral = K.cointegral := by
    rw [HabiroHopfObj.cointegral, hi]
    exact hf
  exact ⟨h.hopf, hr ▸ h.ribbon, hi ▸ h.integral, hc ▸ h.cointegral, h.copairing⟩

/-- A functor that carries the generating Habiro Hopf algebra to the one of the generating BP Hopf
algebra, in terms of squares, carries it to this BP Hopf algebra. -/
theorem CarriesHabiro.isMappedToBP {Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat} [Γ.Braided]
    {e : Γ.obj FreeHabiroHopfCat.gen ≅ FreeFactorizableBPHopfCat.gen}
    {K : BPHopfObj FreeFactorizableBPHopfCat.gen} {hf : K.IsFactorizable} {hn : K.IsAnomalyFree}
    (hK : FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K)
    (h : CarriesHabiro Γ e FreeHabiroHopfCat.habiroHopfObj (.ofBP K hf hn)) :
    FreeHabiroHopfCat.habiroHopfObj.IsMappedToBP Γ K :=
  letI := FreeHabiroHopfCat.habiroHopfObj.hopf
  letI := K.hopf
  ⟨rfl, hK, e, _, sq_tensorIso'_iff.1 h.hopf.mul, sq_unitIso_iff.1 h.hopf.one, h.hopf.comul,
    h.hopf.counit, h.hopf.antipode, sq_unitIso_iff.1 h.copairing, copairing_pairing_ofBP hf,
    pairing_copairing_ofBP hf, sq_tensorIso'_iff.1 h.pairing, sq_unitIso_iff.1 h.ribbon,
    sq_unitIso_iff.1 h.ribbonInv⟩

/-- The identity functor carries a Habiro Hopf algebra to itself. -/
theorem CarriesHabiro.refl (A : HabiroHopfObj X) : CarriesHabiro (𝟭 C) (Iso.refl X) A A := by
  let := A.hopf
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [Sq, tensorIso', unitIso]

/-- The free category on a Habiro Hopf algebra is equivalent to the free category on a factorizable
anomaly-free BP Hopf algebra, the generating Habiro Hopf algebra going to the generating BP Hopf
algebra. -/
theorem exists_isEquivalence_isMappedToBP {K : BPHopfObj FreeFactorizableBPHopfCat.gen}
    (hf : K.IsFactorizable) (hn : K.IsAnomalyFree)
    (hK : FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K) :
    ∃ (Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat) (_ : Γ.Braided),
      FreeHabiroHopfCat.habiroHopfObj.IsMappedToBP Γ K ∧ Γ.IsEquivalence := by
  let A := FreeHabiroHopfCat.habiroHopfObj
  let B := HabiroHopfObj.ofBP K hf hn
  let Γ := PROB.Presented.liftOfInterp B.interp_relation
  have hΓ := carriesHabiro_liftOfInterp B
  obtain ⟨Ψ, _, hΨ⟩ := FreeFactorizableBPHopfCat.exists_isMappedTo A.toBP A.isFactorizable_toBP
    A.isAnomalyFree_toBP
  obtain ⟨e₁, h₁⟩ := (isMappedTo_iff _).1 hK
  obtain ⟨e₂, h₂⟩ := (isMappedTo_iff _).1 hΨ
  have h₃ := h₁.of_comp h₂
  refine ⟨Γ, inferInstance, hΓ.isMappedToBP hK, ?_⟩
  obtain ⟨φ, -⟩ := (hΓ.comp (h₃.ofBP hf hn A.isFactorizable_toBP
    A.isAnomalyFree_toBP)).of_ofBP_toBP.exists_iso
  obtain ⟨ψ, -⟩ := (CarriesHabiro.refl A).exists_iso
  have h₄ := (h₂.comp hΓ.toBP).of_toBP_ofBP hf hn
  obtain ⟨χ, -⟩ := FreeBPHopfCat.exists_iso_of_isMappedTo K _ _ ((isMappedTo_iff _).2 ⟨_, h₄⟩) hK
  exact (CategoryTheory.Equivalence.mk Γ Ψ (ψ.symm ≪≫ φ)
    (Quotient.natIsoLift _ χ)).isEquivalence_functor

end StatementNotions
