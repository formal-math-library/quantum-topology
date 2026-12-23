import Canon.Lemmas.FoundationalLemmas.GoodTypes.InvolColimits
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete

/-!
# The inverse of the Segal equivalence is an inverse up to invertible transformations

A tensor product uses an inverse of the Segal equivalence up to invertible natural
transformations.  For the types with an involution without fixed point and disjoint union, a
functor with natural transformations in the two directions that are not invertible, the inverse
followed by the doubling of each member, gives a composite that is not a tensor product.

## Main results

* `FoundationalLemmas.MonoidalTensor.exists_transformations_not_isMonoidalProduct`.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open FoundationalLemmas.GoodTypes

namespace FoundationalLemmas.MonoidalTensor

/-- A natural transformation of functors gives a natural transformation of the maps obtained
from their nerves by composition with fixed maps. -/
theorem exists_transformation_comp_nerveMap {X Y : SSet.{1}} {J D : Type 1} [Category.{0} J]
    [Category.{0} D] (a : X ⟶ nerve J) (b : nerve D ⟶ Y) {F F' : J ⥤ D} (θ : F ⟶ F') :
    ∃ h : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ h = a ≫ nerveMap F ≫ b ∧ ι₁ ≫ h = a ≫ nerveMap F' ≫ b := by
  refine ⟨a ▷ Δ[1] ≫ nerveHomotopy θ ≫ b, ?_, ?_⟩
  · rw [← Category.assoc ι₀, ι₀_comp, Category.assoc, ι₀_nerveHomotopy_assoc]
  · rw [← Category.assoc ι₁, ι₁_comp, Category.assoc, ι₁_nerveHomotopy_assoc]

/-- Two nerves of functors are the components of the nerve of the functor of pairs. -/
theorem lift_nerveMap_comp_nerveProdIso_inv {J A B : Type 1} [Category.{0} J] [Category.{0} A]
    [Category.{0} B] (F : J ⥤ A) (G : J ⥤ B) :
    lift (nerveMap F) (nerveMap G) ≫ (nerveProdIso A B).inv = nerveMap (Functor.prod' F G) :=
  rfl

/-- The doubling of an object. -/
def double : FreeInvol ⥤ FreeInvol := Functor.diag FreeInvol ⋙ FreeInvol.sum

/-- An object goes to the first copy of its double. -/
def doubleUnit : 𝟭 FreeInvol ⟶ double where
  app _ := ⟨Sum.inl, fun _ => rfl⟩
  naturality _ _ _ := rfl

/-- The double goes back onto the object. -/
def doubleFold : double ⟶ 𝟭 FreeInvol where
  app X := ⟨Sum.elim id id, fun x => by cases x <;> rfl⟩
  naturality X Y f := Subtype.ext (funext fun x => by cases x <;> rfl)

/-- In a pair of one free involution on one generator and the empty one, doubling the members
changes the disjoint union. -/
theorem not_nonempty_double_sigma_iso {m : ℕ} {i₀ : Fin m}
    (Γ : FreeInvol × FreeInvol ⥤ (Fin m → FreeInvol))
    (a : Γ ⋙ Pi.eval (fun _ : Fin m => FreeInvol) i₀ ≅
      CategoryTheory.Prod.fst FreeInvol FreeInvol) :
    ¬ Nonempty ((Γ ⋙ Functor.pi fun _ => double) ⋙ InvolFam.sigmaFunctor m ≅ FreeInvol.sum) := by
  rintro ⟨e⟩
  let P : FreeInvol × FreeInvol := (InvolShape.incl.obj (.of 1), InvolShape.incl.obj (.of 0))
  let c : (Γ.obj P i₀).carrier := (a.inv.app P).1 ((0 : Fin 1), false)
  have hinv : ∀ z, (e.inv.app P).1 ((e.hom.app P).1 z) = z := fun z =>
    congrFun (congrArg Subtype.val (e.hom_inv_id_app P)) z
  let g : Fin 3 → (Γ.obj P i₀).carrier ⊕ (Γ.obj P i₀).carrier :=
    ![Sum.inl c, Sum.inl ((Γ.obj P i₀).flip c), Sum.inr c]
  have hg : Function.Injective g := by
    intro k l h
    fin_cases k <;> fin_cases l <;> try rfl
    all_goals simp [g, (Γ.obj P i₀).flip_ne, ((Γ.obj P i₀).flip_ne c).symm] at h
  let f : Fin 3 → (((Γ ⋙ Functor.pi fun _ => double) ⋙ InvolFam.sigmaFunctor m).obj P).carrier :=
    fun k => ⟨i₀, g k⟩
  have hf : Function.Injective f := fun k l h => hg (eq_of_heq (Sigma.ext_iff.1 h).2)
  let val : (FreeInvol.sum.obj P).carrier → Bool := Sum.elim (fun z => z.2) fun z => z.1.elim0
  have hval : Function.Injective val := by
    rintro (⟨i, b⟩ | ⟨i, b⟩) (⟨j, b'⟩ | ⟨j, b'⟩) h
    · exact congrArg Sum.inl (Prod.ext (Subsingleton.elim (α := Fin 1) i j) h)
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  have := Fintype.card_le_of_injective _ (hval.comp ((Function.LeftInverse.injective hinv).comp hf))
  simp at this

/-- In the types with an involution without fixed point with disjoint union there are functors
associated to the three edges and a functor with natural transformations, not both invertible,
from the identity and to the identity, whose composite with the functor of the active edge is
not a tensor product. -/
theorem exists_transformations_not_isMonoidalProduct {V : SSet.{1}} {p : V ⟶ NDelta.{1} 1}
    (h : IsDeltaOfSymmetric InvolFam.proj p) :
    ∃ (F₀ F₁ D : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{1}) ⟶
        (deltaUnderlying 1 p : SSet.{1}))
      (G : (deltaUnderlying 1 p : SSet.{1}) ⊗ (deltaUnderlying 1 p : SSet.{1}) ⟶
        (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{1})),
      IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) F₀ ∧
        IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F₁ ∧
        IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.δ 1)) D ∧
        (∃ H, ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = lift F₀ F₁ ≫ G) ∧
        (∃ H, ι₀ ≫ H = G ≫ lift F₀ F₁ ∧ ι₁ ≫ H = 𝟙 _) ∧ ¬ IsMonoidalProduct p (G ≫ D) := by
  obtain ⟨t, sq⟩ := h
  have hp := isDeltaMonoidal_of_isPullback_cut sq InvolFam.isSymmetricMonoidal_proj
  have := hp.isCoCartesianFibration.1
  have hg := NDelta.cutsTwo_cut.{1}
  revert sq hg
  generalize NDelta.cut.{1} 1 = g
  generalize (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2)) = i₀
  generalize (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => (1 : Fin 2)) = i₁
  intro sq hg
  obtain ⟨T, hT⟩ := hp.exists_isMonoidalProduct
  have hne : i₀ ≠ i₁ := by
    rintro rfl
    obtain ⟨-, Γ, -, ⟨a⟩, ⟨b⟩, -, -⟩ := exists_functor_of_isMonoidalProduct
      (π := InvolFam.index) InvolFam.isCoCartesianFibration_proj InvolFam.underlyingIso
      (InvolFam.fibreIso _) (fun i _ => InvolFam.exists_iso_eval_of_isAssociatedFunctor _ i)
      (fun {_} => InvolFam.exists_iso_sigma_of_isAssociatedFunctor _) sq hg hT
    exact FreeInvol.not_nonempty_fst_iso_snd ⟨a.symm ≪≫ b⟩
  obtain ⟨-, F₀, F₁, D, -, h₀, h₁, hD, -, -, -⟩ := hT
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq hg.app_corolla
  obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback sq hg.app_pt
  have hdesc : ∀ c : V _⦋1⦌, IsCoCartesianEdge p c →
      IsCoCartesianEdge InvolFam.proj (t.app _ c) := fun c hc =>
    isCoCartesianEdge_app_of_isPullback InvolFam.index sq InvolFam.isCoCartesianFibration_proj hc
  obtain ⟨Φ₀, ⟨a₀⟩, k₀⟩ := InvolFam.exists_iso_eval_of_isAssociatedFunctor _ i₀
    (h₀.of_isPullback_of_forall_of_eq sq hdesc _ (NFin.rho _ i₀) hg.app_pt hg.app_corolla
      hg.app_cellEdge_zero e₂ he₂ e₁ he₁)
  obtain ⟨Φ₁, ⟨a₁⟩, k₁⟩ := InvolFam.exists_iso_eval_of_isAssociatedFunctor _ i₁
    (h₁.of_isPullback_of_forall_of_eq sq hdesc _ (NFin.rho _ i₁) hg.app_pt hg.app_corolla
      hg.app_cellEdge_one e₂ he₂ e₁ he₁)
  obtain ⟨ΦD, ⟨aD⟩, kD⟩ := InvolFam.exists_iso_sigma_of_isAssociatedFunctor _
    (hD.of_isPullback_of_forall_of_eq sq hdesc _ (NFin.fold _) hg.app_pt hg.app_corolla
      hg.app_edgeMk e₂ he₂ e₁ he₁)
  let u := e₁ ≪≫ InvolFam.underlyingIso.symm
  let w := e₂ ≪≫ (InvolFam.fibreIso _).symm
  let P := (u ⊗ᵢ u) ≪≫ (nerveProdIso FreeInvol FreeInvol).symm
  have hF : ∀ {F : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{1}) ⟶
      (deltaUnderlying 1 p : SSet.{1})} {Φ},
      e₂.inv ≫ F ≫ e₁.hom = (InvolFam.fibreIso _).inv ≫ nerveMap Φ ≫ InvolFam.underlyingIso.hom →
      F = w.hom ≫ nerveMap Φ ≫ u.inv := fun {F Φ} hk => by
    change F = (e₂.hom ≫ (InvolFam.fibreIso _).inv) ≫ _ ≫ InvolFam.underlyingIso.hom ≫ e₁.inv
    rw [← cancel_mono e₁.hom, (Iso.inv_comp_eq _).1 hk]
    simp
  obtain rfl := hF k₀
  obtain rfl := hF k₁
  obtain rfl := hF kD
  have hlift : lift (w.hom ≫ nerveMap Φ₀ ≫ u.inv) (w.hom ≫ nerveMap Φ₁ ≫ u.inv) =
      w.hom ≫ nerveMap (Functor.prod' Φ₀ Φ₁) ≫ P.inv := by
    rw [← lift_nerveMap_comp_nerveProdIso_inv]
    simp only [P, Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Category.assoc,
      Iso.inv_hom_id_assoc, lift_map, comp_lift]
  let Γ : FreeInvol × FreeInvol ⥤ (Fin _ → FreeInvol) := Functor.pi' fun i =>
    if i = i₀ then CategoryTheory.Prod.fst _ _ else CategoryTheory.Prod.snd _ _
  let a : Γ ⋙ Pi.eval (fun _ => FreeInvol) i₀ ≅ CategoryTheory.Prod.fst _ _ :=
    eqToIso ((Functor.pi'_eval _ _).trans (if_pos rfl))
  let b : Γ ⋙ Pi.eval (fun _ => FreeInvol) i₁ ≅ CategoryTheory.Prod.snd _ _ :=
    eqToIso ((Functor.pi'_eval _ _).trans (if_neg hne.symm))
  have hone : ∀ i, Nonempty (Pi.eval (fun _ => FreeInvol) i ≅
      Functor.prod' Φ₀ Φ₁ ⋙ Γ ⋙ Pi.eval (fun _ => FreeInvol) i) := fun i => by
    obtain rfl | rfl := hg.eq_or_eq i
    · exact ⟨a₀.symm ≪≫ (Functor.prod'CompFst Φ₀ Φ₁).symm ≪≫
        Functor.isoWhiskerLeft (Functor.prod' Φ₀ Φ₁) a.symm⟩
    · exact ⟨a₁.symm ≪≫ (Functor.prod'CompSnd Φ₀ Φ₁).symm ≪≫
        Functor.isoWhiskerLeft (Functor.prod' Φ₀ Φ₁) b.symm⟩
  let one := fun i => (hone i).some
  let Γ₂ := Γ ⋙ Functor.pi fun _ => double
  let θ : 𝟭 _ ⟶ Functor.prod' Φ₀ Φ₁ ⋙ Γ₂ :=
    { app := fun X i => (one i).hom.app X ≫ doubleUnit.app _
      naturality := fun X Y f => funext fun i =>
        ((one i).hom ≫ Functor.whiskerLeft (Functor.prod' Φ₀ Φ₁ ⋙ Γ ⋙ Pi.eval _ i)
          doubleUnit).naturality f }
  let ε₀ : Γ₂ ⋙ Φ₀ ⟶ CategoryTheory.Prod.fst _ _ :=
    Functor.whiskerLeft Γ₂ a₀.hom ≫ Functor.whiskerLeft (Γ ⋙ Pi.eval _ i₀) doubleFold ≫ a.hom
  let ε₁ : Γ₂ ⋙ Φ₁ ⟶ CategoryTheory.Prod.snd _ _ :=
    Functor.whiskerLeft Γ₂ a₁.hom ≫ Functor.whiskerLeft (Γ ⋙ Pi.eval _ i₁) doubleFold ≫ b.hom
  let ε : Γ₂ ⋙ Functor.prod' Φ₀ Φ₁ ⟶ 𝟭 _ :=
    { app := fun X => (ε₀.app X, ε₁.app X)
      naturality := fun X Y f => Prod.ext (ε₀.naturality f) (ε₁.naturality f) }
  refine ⟨_, _, _, P.hom ≫ nerveMap Γ₂ ≫ w.inv, h₀, h₁, hD, ?_, ?_, fun hG => ?_⟩
  · obtain ⟨H, H₀, H₁⟩ := exists_transformation_comp_nerveMap w.hom w.inv θ
    refine ⟨H, H₀.trans w.hom_inv_id, H₁.trans ?_⟩
    rw [hlift, nerveMap_comp']
    simp
  · obtain ⟨H, H₀, H₁⟩ := exists_transformation_comp_nerveMap P.hom P.inv ε
    refine ⟨H, H₀.trans ?_, H₁.trans P.hom_inv_id⟩
    rw [hlift, nerveMap_comp']
    simp
  let η : 𝟭 _ ≅ Functor.prod' Φ₀ Φ₁ ⋙ Γ :=
    NatIso.ofComponents (fun X => Pi.isoMk fun i => (one i).app X) fun f => funext fun i =>
      (one i).hom.naturality f
  let η₀ : Γ ⋙ Φ₀ ≅ CategoryTheory.Prod.fst _ _ := Functor.isoWhiskerLeft Γ a₀ ≪≫ a
  let η₁ : Γ ⋙ Φ₁ ≅ CategoryTheory.Prod.snd _ _ := Functor.isoWhiskerLeft Γ a₁ ≪≫ b
  let η' : Γ ⋙ Functor.prod' Φ₀ Φ₁ ≅ 𝟭 _ :=
    NatIso.ofComponents (fun X => (η₀.app X).prod (η₁.app X)) fun f =>
      Prod.ext (η₀.hom.naturality f) (η₁.hom.naturality f)
  have hT₀ : IsMonoidalProduct p (P.hom ≫ nerveMap (Γ ⋙ ΦD) ≫ u.inv) := by
    refine ⟨hp, _, _, _, P.hom ≫ nerveMap Γ ≫ w.inv, h₀, h₁, hD, ?_, ?_, ?_⟩
    · have e := ((CoherentNerve.areNaturallyEquivalent_nerveMap η).comp_left w.hom).comp_right w.inv
      rw [hlift]
      erw [show nerveMap (𝟭 (Fin _ → FreeInvol)) = 𝟙 _ from rfl, Category.comp_id,
        Iso.hom_inv_id] at e
      simpa [nerveMap_comp'] using e
    · have e := ((CoherentNerve.areNaturallyEquivalent_nerveMap η').comp_left P.hom).comp_right
        P.inv
      rw [hlift]
      erw [show nerveMap (𝟭 (FreeInvol × FreeInvol)) = 𝟙 _ from rfl, Category.comp_id,
        Iso.hom_inv_id] at e
      simpa [nerveMap_comp'] using e
    · rw [nerveMap_comp']
      simpa using areNaturallyEquivalent_refl _
  have e := ((areNaturallyEquivalent_of_isMonoidalProduct hG hT₀).comp_left P.inv).comp_right u.hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at e
  obtain ⟨k⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap (A := Γ₂ ⋙ ΦD) (A' := Γ ⋙ ΦD)
    (by simpa [nerveMap_comp'] using e)
  obtain ⟨c⟩ := FreeInvol.nonempty_comp_sigma_iso hne hg.eq_or_eq Γ a b
  exact not_nonempty_double_sigma_iso Γ a ⟨(Functor.isoWhiskerLeft Γ₂ aD).symm ≪≫ k ≪≫
    Functor.isoWhiskerLeft Γ aD ≪≫ c⟩

end FoundationalLemmas.MonoidalTensor
