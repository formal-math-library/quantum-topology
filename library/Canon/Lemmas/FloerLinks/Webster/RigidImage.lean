/-
The value of an equivalence at a rigid module that is alone among those killed by some elements.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.ShiftPast
import Canon.Lemmas.FloerLinks.Webster.CrossedBox
import Canon.Lemmas.FloerLinks.Webster.ShiftCompose

/-!
# Equivalences between modules alone off some idempotents

Let `S` be elements of degree zero of a block and `L` a module such that every nonzero module
killed by `S` has a nonzero map to a shift of every other and is a shift of `L` as soon as it has
no nonzero maps to its own other shifts and only two idempotent endomorphisms.  If a derived
tensor product is an equivalence to another block, `L'` is a module there with these two
properties, and `S` kills all maps from the images of the regular module to `L'`, then the
equivalence sends a shift of `L` to `L'`.  For the modules of boxes this is how crossing the two
ends of a cup gives the reversed cup (Webster, Proposition 7.11).

## Main definitions

* `FloerLinks.Webster.HasNoShiftedEnd`, `FloerLinks.Webster.HasNoIdempotent`: rigidity of a
  module.

## Main results

* `FloerLinks.Webster.exists_iso_shift_of_rigid`
-/

universe u v

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- A module whose only maps to its own shifts are zero, except for the shift by `0`. -/
def HasNoShiftedEnd (M : Mod C Q D ls ν) : Prop :=
  ∀ a : ℤ, a ≠ 0 → ∀ f : M ⟶ (gradingShift C Q D ls ν (-a)).obj M, f = 0

/-- A module with no idempotent endomorphism besides `0` and `1`. -/
def HasNoIdempotent (M : Mod C Q D ls ν) : Prop :=
  ∀ f : M ⟶ M, f ≫ f = f → f = 0 ∨ f = 𝟙 M

variable {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
  {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}

/-- Placing a module in one degree commutes with applying a functor termwise. -/
theorem nonempty_termwise_moduleAt_iso (i : ℤ) (M : Mod C Q D ls ν) :
    ∃ e : (termwise F hF).obj (moduleAt i M) ≅ moduleAt i (F.obj M),
      e.hom.hom.f i = F.map (singleObjXSelf (ComplexShape.up ℤ) i M).hom ≫
        (singleObjXSelf (ComplexShape.up ℤ) i (F.obj M)).inv :=
  ⟨ObjectProperty.isoMk _
    ((singleMapHomologicalComplex F (ComplexShape.up ℤ) i).app M),
    singleMapHomologicalComplex_hom_app_self F (ComplexShape.up ℤ) i M⟩

/-- A composite, placed in one degree. -/
theorem moduleAtMap_comp (n : ℤ) {L M N : Mod C Q D ls ν} (f : L ⟶ M) (g : M ⟶ N) :
    moduleAtMap n (f ≫ g) = moduleAtMap n f ≫ moduleAtMap n g :=
  ObjectProperty.hom_ext _ (Functor.map_comp (single _ (ComplexShape.up ℤ) n) f g)

/-- The identity, placed in one degree. -/
theorem moduleAtMap_id (n : ℤ) (M : Mod C Q D ls ν) : moduleAtMap n (𝟙 M) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (CategoryTheory.Functor.map_id (single _ (ComplexShape.up ℤ) n) M)

/-- **An equivalence sends a shift of `L` to `L'`.** -/
theorem exists_iso_shift_of_rigid (h : HasUpperResolutions C Q D ls ν)
    (h' : HasUpperResolutions C Q D ls' ν')
    (hΦ : IsLeftDerived F hF Φ) [Φ.IsEquivalence]
    (hshift : ∀ a t : ℤ, Nonempty (shift C Q D ls ν a t ⋙ Φ ≅ Φ ⋙ shift C Q D ls' ν' a t))
    (S : Set (TensorProductAlgebra Q ls ν)) (L : Mod C Q D ls ν) (L' : Mod C Q D ls' ν')
    (hmaps : ∀ M N : Mod C Q D ls ν, IsKilledBy S M → IsKilledBy S N → ¬ IsZero M → ¬ IsZero N →
      ∃ (a : ℤ) (f : M ⟶ (gradingShift C Q D ls ν (-a)).obj N), f ≠ 0)
    (halone : ∀ M : Mod C Q D ls ν, IsKilledBy S M → ¬ IsZero M → HasNoShiftedEnd M →
      HasNoIdempotent M → ∃ a : ℤ, Nonempty (M ≅ (gradingShift C Q D ls ν (-a)).obj L))
    (hne : ¬ IsZero L') (hend : HasNoShiftedEnd L') (hidem : HasNoIdempotent L')
    (hkills : KillsMaps S F L') :
    ∃ a t : ℤ, Nonempty (Φ.obj ((scaledQuasiIso C Q D ls ν).Q.obj (moduleAt 0 L)) ≅
      (shift C Q D ls' ν' a t).obj ((scaledQuasiIso C Q D ls' ν').Q.obj (moduleAt 0 L'))) := by
  classical
  let W := scaledQuasiIso C Q D ls ν
  let W' := scaledQuasiIso C Q D ls' ν'
  let Y' := W'.Q.obj (moduleAt 0 L')
  obtain ⟨K, hK⟩ := (Localization.Construction.objEquiv W).surjective (Φ.objPreimage Y')
  let eY : Φ.obj (W.Q.obj K) ≅ Y' :=
    eqToIso (congrArg Φ.obj hK) ≪≫ Φ.objObjPreimageIso Y'
  obtain ⟨α, hα⟩ := hΦ
  -- the images of the shifts of the regular module
  have hP : ∀ i n : ℤ, IsProjectiveCplx (moduleAt i (regularShift C Q D ls ν n)) :=
    fun i n => isProjectiveCplx_regularAt i n
  let β : ∀ i n : ℤ, Φ.obj (W.Q.obj (moduleAt i (regularShift C Q D ls ν n))) ≅
      W'.Q.obj (moduleAt i (F.obj (regularShift C Q D ls ν n))) := fun i n =>
    haveI := isIso_counit_app h α _ (hP i n)
    asIso (α.app (moduleAt i (regularShift C Q D ls ν n))) ≪≫
      W'.Q.mapIso (nonempty_termwise_moduleAt_iso i _).choose
  -- what kills the cohomology of a model of the preimage
  have hkill : ∀ (K₀ : Cplx C Q D ls ν) (e : Φ.obj (W.Q.obj K₀) ≅ Y') (i : ℤ)
      (c : TensorProductAlgebra Q ls ν) (hc : c ∈ grading C Q D ls ν 0),
      (∀ (n : ℤ) (f g : W'.Q.obj (moduleAt i (F.obj (regularShift C Q D ls ν n))) ⟶ Y'),
        W'.Q.map (moduleAtMap i (F.map (regularMul n c hc))) ≫ f =
          W'.Q.map (moduleAtMap i (F.map (regularMul n c hc))) ≫ g) →
      ∀ x : (K₀.obj.homology i).obj, c • x = 0 := fun K₀ e i c hc hfg x => by
    refine smul_homology_eq_zero K₀ i c hc (fun n φ => Φ.map_injective ?_) x
    have hnat : Φ.map (W.Q.map (moduleAtMap i (regularMul n c hc))) ≫ (β i n).hom =
        (β i n).hom ≫ W'.Q.map (moduleAtMap i (F.map (regularMul n c hc))) := by
      have h1 := α.naturality (moduleAtMap i (regularMul n c hc))
      have h2 : (termwise F hF).map (moduleAtMap i (regularMul n c hc)) ≫
          (nonempty_termwise_moduleAt_iso (F := F) (hF := hF) i _).choose.hom =
          (nonempty_termwise_moduleAt_iso (F := F) (hF := hF) i _).choose.hom ≫
            moduleAtMap i (F.map (regularMul n c hc)) := by
        refine ObjectProperty.hom_ext _ (to_single_hom_ext ?_)
        show F.map (((single _ (ComplexShape.up ℤ) i).map (regularMul n c hc)).f i) ≫
            (nonempty_termwise_moduleAt_iso (F := F) (hF := hF) i _).choose.hom.hom.f i =
          (nonempty_termwise_moduleAt_iso (F := F) (hF := hF) i _).choose.hom.hom.f i ≫
            ((single _ (ComplexShape.up ℤ) i).map (F.map (regularMul n c hc))).f i
        rw [(nonempty_termwise_moduleAt_iso (F := F) (hF := hF) i _).choose_spec,
          single_map_f_self, single_map_f_self]
        simp only [Functor.map_comp, Category.assoc]
        have hid : F.map (singleObjXSelf (ComplexShape.up ℤ) i (regularShift C Q D ls ν n)).inv ≫
            F.map (singleObjXSelf (ComplexShape.up ℤ) i (regularShift C Q D ls ν n)).hom = 𝟙 _ :=
          (F.map_comp _ _).symm.trans
            ((congrArg F.map (Iso.inv_hom_id _)).trans (F.map_id _))
        exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hid).trans (Category.id_comp _))))).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))).symm
      show _ ≫ α.app _ ≫ W'.Q.map _ = (α.app _ ≫ W'.Q.map _) ≫ _
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
      refine ((Category.assoc _ _ _).trans ?_).trans (Category.assoc _ _ _).symm
      exact congrArg (α.app _ ≫ ·) ((W'.Q.map_comp _ _).symm.trans
        ((congrArg W'.Q.map h2).trans (W'.Q.map_comp _ _)))
    have hzero : W.Q.map (0 : moduleAt i (regularShift C Q D ls ν n) ⟶ K₀) =
        W.Q.map (moduleAtMap i (regularMul n c hc)) ≫
          W.Q.map (0 : moduleAt i (regularShift C Q D ls ν n) ⟶ K₀) := by
      rw [← W.Q.map_comp, comp_zero]
    rw [hzero, W.Q.map_comp, Φ.map_comp, Φ.map_comp, ← cancel_mono e.hom, Category.assoc,
      Category.assoc]
    have := hfg n ((β i n).inv ≫ Φ.map (W.Q.map φ) ≫ e.hom)
      ((β i n).inv ≫ Φ.map (W.Q.map 0) ≫ e.hom)
    rw [← cancel_epi (β i n).hom, ← Category.assoc (β i n).hom, ← Category.assoc (β i n).hom,
      ← hnat] at this
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using this
  -- no cohomology below degree zero
  have hlow : ∀ i, i < 0 → K.obj.ExactAt i := fun i hi => by
    rw [exactAt_iff_isZero_homology]
    refine isZero_of_deg_eq_bot C Q D ls ν _ fun j => (AddSubgroup.eq_bot_iff_forall _).2
      fun x _ => ?_
    have := hkill K eY i 1 (SetLike.GradedOne.one_mem (A := grading C Q D ls ν))
      (fun n f g => by
        congr 1
        exact map_eq_of_isZero h' i
          (fun j hj => isZero_single_obj_X (ComplexShape.up ℤ) i _ j (by omega))
          (fun j hj => isZero_single_obj_X (ComplexShape.up ℤ) 0 _ j (by omega)) f g) x
    rwa [one_smul] at this
  have hS : ∀ (K₀ : Cplx C Q D ls ν) (_ : Φ.obj (W.Q.obj K₀) ≅ Y') (i : ℤ),
      IsKilledBy S (K₀.obj.homology i) := fun K₀ e i c hc x => by
    obtain ⟨hc', hfg⟩ := hkills c hc
    exact hkill K₀ e i c hc' (hfg i) x
  -- maps of the preimage are maps of `L'`
  let γ := fun a t => (hshift a t).some
  have hpull : ∀ (K₀ : Cplx C Q D ls ν) (_ : Φ.obj (W.Q.obj K₀) ≅ Y') (a t : ℤ),
      (∀ f g : Y' ⟶ (shift C Q D ls' ν' a t).obj Y', f = g) →
      ∀ f g : W.Q.obj K₀ ⟶ (shift C Q D ls ν a t).obj (W.Q.obj K₀), f = g :=
    fun K₀ e a t hL f g => Φ.map_injective (by
      have := hL (e.inv ≫ Φ.map f ≫ (γ a t).hom.app _ ≫ (shift C Q D ls' ν' a t).map e.hom)
        (e.inv ≫ Φ.map g ≫ (γ a t).hom.app _ ≫ (shift C Q D ls' ν' a t).map e.hom)
      rw [cancel_epi] at this
      exact (cancel_mono ((γ a t).hom.app _ ≫ (shift C Q D ls' ν' a t).map e.hom)).1 this)
  obtain ⟨n, M, ⟨eM⟩⟩ := exists_iso_moduleAt_of_rigid K 0 hlow
    (fun p q hp hq => hmaps _ _ (hS K eY q) (hS K eY p) hq hp)
    fun a t ht => hpull K eY a t fun f g => map_eq_of_isZero h' 0
      (fun j hj => isZero_single_obj_X (ComplexShape.up ℤ) 0 L' j (by omega))
      (fun j hj => (gradingShift C Q D ls' ν' (-a)).map_isZero
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 L' (j + t) (by omega))) f g
  let eK : Φ.obj (W.Q.obj (moduleAt n M)) ≅ Y' := (Φ.mapIso eM).symm ≪≫ eY
  have hMS : IsKilledBy S M := fun c hc x => by
    let e' := (homologyFunctorSingleIso (Mod C Q D ls ν) (ComplexShape.up ℤ) n).app M
    have hx := hS (moduleAt n M) eK n c hc (e'.inv.hom.1 x)
    have hc' := congrArg (fun y => e'.hom.hom.1 y) hx
    have hround : e'.hom.hom.1 (e'.inv.hom.1 x) = x :=
      congrArg (fun m : M ⟶ M => m.hom.1 x) e'.inv_hom_id
    exact (congrArg (c • ·) hround).symm.trans
      ((e'.hom.hom.1.map_smul c _).symm.trans (hc'.trans (map_zero e'.hom.hom.1)))
  -- the idempotents of `M`
  let E : (M ⟶ M) → (L' ⟶ L') := fun f =>
    (exists_map_moduleAt_eq h' 0 (eK.inv ≫ Φ.map (W.Q.map (moduleAtMap n f)) ≫ eK.hom)).choose
  have hE : ∀ f, W'.Q.map (moduleAtMap 0 (E f)) =
      eK.inv ≫ Φ.map (W.Q.map (moduleAtMap n f)) ≫ eK.hom := fun f =>
    (exists_map_moduleAt_eq h' 0 _).choose_spec
  have hEinj : Function.Injective E := fun f g hfg => by
    have := congrArg (fun x => W'.Q.map (moduleAtMap 0 x)) hfg
    simp only [hE] at this
    rw [cancel_epi, cancel_mono] at this
    exact moduleAt_hom_eq_of_Q_map_eq n (Φ.map_injective this)
  have hEcomp : ∀ f g, E (f ≫ g) = E f ≫ E g := fun f g => by
    refine moduleAt_hom_eq_of_Q_map_eq 0 ?_
    rw [moduleAtMap_comp, W'.Q.map_comp, hE, hE, hE, moduleAtMap_comp, W.Q.map_comp, Φ.map_comp]
    simp
  have hEone : E (𝟙 M) = 𝟙 L' := by
    refine moduleAt_hom_eq_of_Q_map_eq 0 ?_
    rw [hE, moduleAtMap_id, moduleAtMap_id]
    simp
    rfl
  have hEsurj : Function.Surjective E := fun u => by
    obtain ⟨f, hf⟩ := exists_map_moduleAt_eq h n
      (Φ.preimage (eK.hom ≫ W'.Q.map (moduleAtMap 0 u) ≫ eK.inv))
    refine ⟨f, moduleAt_hom_eq_of_Q_map_eq 0 ?_⟩
    rw [hE, hf, Φ.map_preimage]
    simp
    rfl
  have hM : ¬ IsZero M := fun hz => hne ((IsZero.iff_id_eq_zero _).2 (by
    obtain ⟨f, hf⟩ := hEsurj (0 : L' ⟶ L')
    rw [← hEone, ← hf, hz.eq_of_src (𝟙 M) f]))
  have hidemM : HasNoIdempotent M := fun f hf => by
    rcases hidem (E f) (by rw [← hEcomp, hf]) with h0 | h0
    · refine Or.inl (hEinj ?_)
      rcases hidem (E 0) (by rw [← hEcomp, comp_zero]) with h1 | h1
      · rw [h0, h1]
      · exact absurd ((IsZero.iff_id_eq_zero _).2 (hEinj (hEone.trans h1.symm))) hM
    · exact Or.inr (hEinj (h0.trans hEone.symm))
  have hendM : HasNoShiftedEnd M := fun a ha f => by
    obtain ⟨M', ⟨eM'⟩, ⟨es⟩⟩ := exists_shift_moduleAt_iso n a 0 M
    obtain ⟨L₁, ⟨eL₁⟩, ⟨es'⟩⟩ := exists_shift_moduleAt_iso 0 a 0 L'
    let ψ : W.Q.obj (moduleAt n M') ≅ (shift C Q D ls ν a 0).obj (W.Q.obj (moduleAt n M)) :=
      W.Q.mapIso (eqToIso (by rw [sub_zero]) ≪≫ es.symm)
    let Ψ : (M ⟶ (gradingShift C Q D ls ν (-a)).obj M) →
        (W.Q.obj (moduleAt n M) ⟶ (shift C Q D ls ν a 0).obj (W.Q.obj (moduleAt n M))) := fun f =>
      W.Q.map (moduleAtMap n (f ≫ eM'.hom)) ≫ ψ.hom
    have key := hpull (moduleAt n M) eK a 0 (fun f g => by
      obtain ⟨u, hu⟩ := exists_map_moduleAt_eq h' 0 (f ≫ W'.Q.map es'.hom)
      obtain ⟨v, hv⟩ := exists_map_moduleAt_eq h' 0 (g ≫ W'.Q.map es'.hom)
      have huv : u = v := (cancel_mono eL₁.inv).1
        ((hend a ha _).trans (hend a ha (v ≫ eL₁.inv)).symm)
      exact (cancel_mono (W'.Q.map es'.hom)).1 (hu.symm.trans ((congrArg (fun z => W'.Q.map (moduleAtMap 0 z)) huv).trans hv))) (Ψ f) (Ψ 0)
    simp only [Ψ] at key
    rw [cancel_mono] at key
    exact (cancel_mono eM'.hom).1 ((moduleAt_hom_eq_of_Q_map_eq n key).trans
      (zero_comp.trans zero_comp.symm))
  obtain ⟨a, ⟨eL⟩⟩ := halone M hMS hM hendM hidemM
  obtain ⟨L₁, ⟨eL₁⟩, ⟨es⟩⟩ := exists_shift_moduleAt_iso 0 a (-n) L
  refine ⟨-a, n, ⟨?_⟩⟩
  let eS : (shift C Q D ls ν a (-n)).obj (W.Q.obj (moduleAt 0 L)) ≅ W.Q.obj (moduleAt n M) :=
    W.Q.mapIso (es ≪≫ eqToIso (by rw [zero_sub, neg_neg]) ≪≫
      ObjectProperty.isoMk _ ((single _ (ComplexShape.up ℤ) n).mapIso (eL₁.symm ≪≫ eL.symm)))
  let X := Φ.obj (W.Q.obj (moduleAt 0 L))
  exact (derivedShiftZero C Q D ls' ν').symm.app X ≪≫
    eqToIso (by rw [add_neg_cancel, neg_add_cancel]) ≪≫
    (derivedShiftAdd C Q D ls' ν' a (-n) (-a) n).symm.app X ≪≫
    (shift C Q D ls' ν' (-a) n).mapIso (((γ a (-n)).app _).symm ≪≫ Φ.mapIso eS ≪≫ eK)

end FloerLinks.Webster

end
