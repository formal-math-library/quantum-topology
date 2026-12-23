import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Pushforward
import Canon.Lemmas.DerivedGeometry.DGModule.UnitShiftScalars
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.SupportConditions.ConeResolution
import Canon.Lemmas.LanglandsTheory.CurveLine.IdempotentDescent
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.IdempotentModule

/-!
# An idempotent module which is the unit on a flat covering is the unit

Let a semifree module over a semifree algebra, possibly with higher homology, be its own square and
become the algebra along a finite family of flat maps whose spectra cover that of `H₀`.  Its
homology vanishes in negative degrees, `H₀` is free on one class, and the map from the algebra at
that class is bijective on homology after each base change, hence before.

## Main results

* `DerivedGeometry.bijective_smul_gen_unit`: the homology of the algebra in degree zero.
* `DerivedGeometry.nonempty_iso_unit_of_idempotent_cover`.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat InfinityCat.Operators
open DerivedGeometry.DGModule (homClass homCycleOfHom homologyMapDegree)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

attribute [local instance] DivisionRing.toRatAlgebra

open SemifreeModule in
/-- The classes in degree zero of the algebra are the multiples of that of the generator, each by
one class. -/
theorem bijective_smul_gen_unit (i : ((SemifreeModule.unit R.1.obj).shift 0).basis) :
    Function.Bijective fun t : R.1.zeroHomology =>
      t • (QuotientAddGroup.mk ⟨_, gen_mem_cycles_unitShift (A := R.1.obj) (n := 0) i⟩ :
        ((SemifreeModule.unit R.1.obj).shift 0).toDGModule.homology 0) := by
  let U := (SemifreeModule.unit R.1.obj).shift 0
  have hgen : ∀ z : U.basis →₀ R.1.obj.carrier, z = z i • (U.gen i).val := fun z => by
    refine Finsupp.ext fun (j : PUnit.{u + 1}) => ?_
    obtain rfl : j = i := Subsingleton.elim (α := PUnit.{u + 1}) j i
    show z j = z j * Finsupp.single j (1 : R.1.obj.carrier) j
    rw [Finsupp.single_eq_same, mul_one]
  have hval : ∀ c : R.1.obj.carrier,
      (show U.basis →₀ R.1.obj.carrier from c • (U.gen i).val) i = c := fun c => by
    show c * Finsupp.single i (1 : R.1.obj.carrier) i = c
    rw [Finsupp.single_eq_same, mul_one]
  have hdeg : ∀ {m : ℤ} {z : U.basis →₀ R.1.obj.carrier}, z ∈ U.degSubgroup m →
      z i ∈ R.1.obj.deg m := fun {m z} hz => by
    simpa [degree_unitShift, U] using hz i
  have hd : ∀ {m : ℤ} {z : U.basis →₀ R.1.obj.carrier}, z ∈ U.degSubgroup m →
      (show U.basis →₀ R.1.obj.carrier from U.toDGModule.d z) i = R.1.obj.d (z i) :=
    fun {m z} hz => by
    conv_lhs => rw [hgen z]
    refine (congrArg (fun w : U.basis →₀ R.1.obj.carrier => w i)
      ((U.toDGModule.d_smul (U.gen i).val (hdeg hz)).trans ?_)).trans (hval _)
    rw [show U.toDGModule.d (U.gen i).val = 0 from
      (gen_mem_cycles_unitShift (A := R.1.obj) (n := 0) i).2, smul_zero, smul_zero, add_zero]
  refine ⟨fun s t h => sub_eq_zero.1 ?_, fun y => ?_⟩
  · have h0 : (s - t) • (QuotientAddGroup.mk
        ⟨_, gen_mem_cycles_unitShift (A := R.1.obj) (n := 0) i⟩ : U.toDGModule.homology 0) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact h
    obtain ⟨a, ha⟩ := DG.toZeroHomology_surjective (s - t)
    rw [← ha] at h0 ⊢
    obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.1 ((DGModule.mk_eq_zero_iff _).1 h0)
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨_, hdeg hz, (hd hz).symm.trans
      ((congrArg (fun w : U.basis →₀ R.1.obj.carrier => w i) e).trans (hval a.1))⟩
  · obtain ⟨⟨z, hz, hz'⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨CommDGAlgCat.toZeroHomology R.1 ⟨_, hdeg hz, (hd hz).symm.trans
      ((congrArg (fun w : U.basis →₀ R.1.obj.carrier => w i) hz').trans rfl)⟩,
      congrArg QuotientAddGroup.mk (Subtype.ext (hgen z).symm)⟩

variable {M N : SemifreeModule R.1.obj}

/-- A map with invertible class is bijective on homology. -/
theorem bijective_homologyMapDegree_of_isIso (g : M.toDGModule ⟶ N.toDGModule)
    [IsIso (chainColourHom (R := R) g)] (n : ℤ) : Function.Bijective (homologyMapDegree g n) := by
  obtain ⟨h, hh⟩ := exists_chainColourHom_eq (inv (chainColourHom (R := R) g))
  have h₁ : homClass (homCycleOfHom (g ≫ h)) = homClass (homCycleOfHom (𝟙 M.toDGModule)) :=
    (chainColourHom_eq_iff (R := R) _ _).1 (by
      rw [chainColourHom_comp, chainColourHom_id, hh, IsIso.hom_inv_id])
  have h₂ : homClass (homCycleOfHom (h ≫ g)) = homClass (homCycleOfHom (𝟙 N.toDGModule)) :=
    (chainColourHom_eq_iff (R := R) _ _).1 (by
      rw [chainColourHom_comp, chainColourHom_id, hh, IsIso.inv_hom_id])
  have hid : ∀ P : SemifreeModule R.1.obj,
      DGModule.quasiIsomorphisms R.1.obj (𝟙 P.toDGModule) := fun P =>
    DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩
  have q₁ := (DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree _).1
    (DGModule.quasiIsomorphisms_of_homotopic (hid M) h₁.symm) n
  have q₂ := (DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree _).1
    (DGModule.quasiIsomorphisms_of_homotopic (hid N) h₂.symm) n
  have e₁ : ⇑(homologyMapDegree (g ≫ h) n) = homologyMapDegree h n ∘ homologyMapDegree g n :=
    funext (DGModule.homologyMapDegree_comp g h n)
  have e₂ : ⇑(homologyMapDegree (h ≫ g) n) = homologyMapDegree g n ∘ homologyMapDegree h n :=
    funext (DGModule.homologyMapDegree_comp h g n)
  rw [e₁] at q₁
  rw [e₂] at q₂
  exact ⟨q₁.1.of_comp, q₂.2.of_comp⟩

/-- A map bijective on homology has invertible class. -/
theorem isIso_chainColourHom_of_bijective (g : M.toDGModule ⟶ N.toDGModule)
    (hg : ∀ n, Function.Bijective (homologyMapDegree g n)) :
    IsIso (chainColourHom (R := R) g) := by
  have := quasicategory_moduleCategory R
  have : IsIso (moduleClass (R := R) g) :=
    (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_chainMapEdge
      ((DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree g).2 hg))
  rw [chainColourHom_eq]
  infer_instance

open SemifreeModule in
/-- **An idempotent module which is the algebra on a finite flat covering is the algebra.** -/
theorem nonempty_iso_unit_of_idempotent_cover {ι : Type*} [Finite ι]
    {T : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}} (f : ∀ i, R.1 ⟶ (T i).1)
    (hf : ∀ i, CommDGAlgCat.IsFlatMap (f i))
    (hcover : ∀ p : PrimeSpectrum R.1.zeroHomology, ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (f i)).toRingHom))
    (M : SemifreeModule R.1.obj)
    (hM : ∀ i, Nonempty (moduleColour (T i) (M.baseChange (f i).hom) ≅ 𝟙_ (HomotopyMod (T i))))
    (φ : moduleColour R M ⊗ moduleColour R M ≅ moduleColour R M) :
    Nonempty (moduleColour R M ≅ 𝟙_ (HomotopyMod R)) := by
  let U := fun S : {R : CommDGAlgCat.{u} k // IsSemifree R} =>
    (SemifreeModule.unit S.1.obj).shift 0
  let j := fun i => (hM i).some ≪≫ (nonempty_unitShift_iso_unit (T i)).some.symm
  choose p hp using fun i => exists_chainColourHom_eq (j i).hom
  have hpb : ∀ i n, Function.Bijective (homologyMapDegree (p i) n) := fun i n => by
    have : IsIso (chainColourHom (R := T i) (p i)) := by rw [hp]; infer_instance
    exact bijective_homologyMapDegree_of_isIso (p i) n
  -- connectivity
  have hneg : ∀ m < 0, M.toDGModule.HomologyVanishes m := fun m hm =>
    homologyVanishes_of_baseChange f hf hcover M fun i x hx => by
      have h₀ : ∀ z ∈ (U (T i)).toDGModule.cycles m, z = 0 := fun z hz =>
        Finsupp.ext fun (q : PUnit.{u + 1}) => (Submodule.mem_bot k).1
          (IsSemifree.deg_eq_bot (T i).2 m hm ▸ by
            have h := hz.1 q
            rwa [show (U (T i)).degree q = 0 from degree_unitShift q, sub_zero] at h)
      refine AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ :
        (M.baseChange (f i).hom).toDGModule.cycles m)).1 ((hpb i m).1 ?_))
      rw [map_zero]
      exact (QuotientAddGroup.eq_zero_iff _).2
        (AddSubgroup.mem_addSubgroupOf.2 (by rw [h₀ _ (DGModule.cyclesMap _ m ⟨x, hx⟩).2]
                                             exact zero_mem _))
  -- the generator of homology in degree zero
  obtain ⟨μ, hμ⟩ := exists_spanning_product_of_iso hneg hneg φ
  have hbc := fun n i => isSemilinearBaseChange_baseChangeHomology (hf i) M n
  have hflat := fun i => (hf i).flat_zeroHomologyMap
  let γ := fun S : {R : CommDGAlgCat.{u} k // IsSemifree R} => (QuotientAddGroup.mk
    ⟨_, gen_mem_cycles_unitShift (A := S.1.obj) (n := 0) PUnit.unit⟩ :
      (U S).toDGModule.homology 0)
  obtain ⟨c, hc⟩ := LanglandsTheory.exists_bijective_smul_of_baseChange (hbc 0) hflat hcover hμ
    fun i => by
      obtain ⟨e, he⟩ := (hpb i 0).2 (γ (T i))
      refine ⟨e, (Function.Bijective.of_comp_iff' (hpb i 0) _).1 ?_⟩
      rw [show homologyMapDegree (p i) 0 ∘ (fun b => b • e) = fun b => b • γ (T i) from
        funext fun b => by rw [Function.comp_apply, map_smul, he]]
      exact bijective_smul_gen_unit _
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨F, hF⟩ := exists_hom_unitShift (A := R.1.obj) z.2
  have hFb : ∀ n, Function.Bijective (homologyMapDegree F n) := fun n =>
    LanglandsTheory.bijective_of_forall_baseChange
      (fun i => isSemilinearBaseChange_baseChangeHomology (hf i) (U R) n) hflat hcover
      (fun i => hbc n i) _ (fun i => homologyMapDegree (SemifreeModule.baseChangeHom (f i).hom F) n)
      (fun i x => baseChangeHomology_naturality (f i) F n x) fun i => by
    let to' := toUnitShiftBaseChange 0 (f i)
    have : IsIso (chainColourHom (R := T i) to') :=
      ⟨chainColourHom (ofUnitShiftBaseChange 0 (f i)),
        by rw [← chainColourHom_comp, toUnitShiftBaseChange_comp_of, chainColourHom_id],
        by rw [← chainColourHom_comp, ofUnitShiftBaseChange_comp_to, chainColourHom_id]⟩
    have hto := bijective_homologyMapDegree_of_isIso (R := T i) to'
    let q := to' ≫ SemifreeModule.baseChangeHom (f i).hom F ≫ p i
    have hγ : homologyMapDegree q 0 (γ (T i)) =
        homologyMapDegree (p i) 0 (baseChangeHomology (f i) M 0 (QuotientAddGroup.mk z)) := by
      refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
      show (p i).toLinearMap ((SemifreeModule.baseChangeHom (f i).hom F).toLinearMap
        (to'.toLinearMap ((U (T i)).gen PUnit.unit).val)) =
          (p i).toLinearMap (M.toBaseChange (f i).hom z.1)
      refine congrArg (p i).toLinearMap ?_
      refine (congrArg (SemifreeModule.baseChangeHom (f i).hom F).toLinearMap
        (toUnitShiftBaseChange_gen 0 (f i) PUnit.unit)).trans ?_
      exact (SemifreeModule.baseChangeHom_gen (f i).hom F PUnit.unit).trans
        (congrArg (M.toBaseChange (f i).hom) (hF PUnit.unit))
    obtain ⟨t, ht⟩ := (bijective_smul_gen_unit (R := T i) PUnit.unit).2 (homologyMapDegree q 0
      (γ (T i)))
    have hspan : ∀ y, y ∈ Submodule.span (T i).1.zeroHomology
        {baseChangeHomology (f i) M 0 (QuotientAddGroup.mk z)} := fun y =>
      (hbc 0 i).induction (p := fun y => y ∈ Submodule.span _ _) y (zero_mem _)
        (fun _ _ ha hb => add_mem ha hb) fun s x => Submodule.smul_mem _ s (by
          obtain ⟨a, rfl⟩ := hc.2 x
          rw [LinearMap.map_smulₛₗ]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have htu : IsUnit t := by
      obtain ⟨y, hy⟩ := (hpb i 0).2 (γ (T i))
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hspan y)
      refine IsUnit.of_mul_eq_one_right b ((bijective_smul_gen_unit (R := T i) PUnit.unit).1 ?_)
      exact ((mul_smul b t (γ (T i))).trans ((congrArg (b • ·) (ht.trans hγ)).trans
        ((map_smul (homologyMapDegree (p i) 0) b _).symm.trans hy))).trans (one_smul _ _).symm
    obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective t
    have hqa : chainColourHom (R := T i) q = chainColourHom (unitShiftScalar 0 a) := by
      refine (chainColourHom_eq_iff _ _).2 ((homClass_eq_iff_unitShift _ _ PUnit.unit).2 ?_)
      refine (congrArg (fun w => q.toLinearMap _ - w ∈ _)
        (unitShiftScalar_gen (A := (T i).1) 0 a PUnit.unit)).mpr ?_
      exact AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 ht.symm)
    have : IsIso (chainColourHom (R := T i) q) := by
      have := isIso_moduleClass_unitShiftScalar (R := T i) (n := 0) htu
      rw [hqa, chainColourHom_eq]
      infer_instance
    have hq := bijective_homologyMapDegree_of_isIso (R := T i) q n
    have e : ⇑(homologyMapDegree q n) = homologyMapDegree (p i) n ∘
        homologyMapDegree (SemifreeModule.baseChangeHom (f i).hom F) n ∘ homologyMapDegree to' n :=
      funext fun x => by simp [q, DGModule.homologyMapDegree_comp]
    rw [e] at hq
    exact (Function.Bijective.of_comp_iff _ (hto n)).1
      ((Function.Bijective.of_comp_iff' (hpb i n) _).1 hq)
  have := isIso_chainColourHom_of_bijective (R := R) F hFb
  exact ⟨(asIso (chainColourHom (R := R) F)).symm ≪≫ (nonempty_unitShift_iso_unit R).some⟩

end DerivedGeometry

end
