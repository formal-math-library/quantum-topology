import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.FurtherNotions.MappingSpectrum.RelativeInnerHom
import Canon.Lemmas.FurtherNotions.MappingSpectrum.TensorAdjoint

/-!
# Relative inner Homs: underlying spaces and adjoints

Let `m` be the relative inner Hom of an action of `U` on `C` with unit `S`.  If `S` corepresents the
functor `G : U ⟶ Spaces`, then `G` of `m` is a mapping space functor of `C`.  For a fixed object `x`
the functor `y ↦ m (x, y)` has a left adjoint.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 3.6.1.

## Main results

* `FurtherNotions.MappingSpectrum.isClassifiedBySpaces_of_isRelativeInnerHom`
* `FurtherNotions.MappingSpectrum.exists_isLeftAdjoint_of_isRelativeInnerHom`
-/

universe v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityFoundations SatakeTheory.ClassifiedFibration

noncomputable section

namespace FurtherNotions.MappingSpectrum

/-- A base change along a composite is an iterated base change. -/
theorem exists_isPullback_of_comp {E : Type u} [Category.{v} E] {M M' X K T S : E} {θ : M ⟶ X}
    {q : M ⟶ K} {p : X ⟶ S} {c : K ⟶ S} (h : IsPullback θ q p c) {g : T ⟶ K} {θ' : M' ⟶ X}
    {q' : M' ⟶ T} (h' : IsPullback θ' q' p (g ≫ c)) : ∃ i : M' ⟶ M, IsPullback i q' q g :=
  ⟨h.lift θ' (q' ≫ g) (by rw [h'.w, Category.assoc]),
    IsPullback.of_right (by rwa [h.lift_fst]) (h.lift_snd _ _ _) h⟩

variable {U C : SSet.{w + 1}} [Quasicategory U]

/-- Twisted arrows with ends in a family of objects form a left fibration over the family. -/
theorem leftFibrations_of_isPullback {T Z : SSet.{w + 1}} {i : Z ⟶ edgewiseSubdivision.obj U}
    {t : Z ⟶ T} {g : T ⟶ U.op ⊗ U} (h : IsPullback i t U.twistedDiagonal g) : leftFibrations t :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h
    (SatakeTheory.leftFibrations_twistedDiagonal U)

/-- A functor with a universal arrow from the point to its value at `S` classifies the maps out of
`S`. -/
theorem isClassifiedBySpaces_of_isUniversalArrow {G : U ⟶ kanComplexNerve.{w}} {S : U _⦋0⦌}
    {e : Edge kanComplexNerve.point.{w} (G.app _ S)} (he : IsUniversalArrow G e) {Z : SSet.{w + 1}}
    {i : Z ⟶ edgewiseSubdivision.obj U} {t : Z ⟶ U}
    (h : IsPullback i t U.twistedDiagonal (lift (SSet.const (opObjEquiv.symm S)) (𝟙 U))) :
    IsClassifiedBySpaces t G := by
  have ht := leftFibrations_of_isPullback h
  obtain ⟨v, hv, hv'⟩ := exists_isStronglyInitial_source _ h
  obtain ⟨y, hy, hy'⟩ := exists_isStronglyInitial_of_isUniversalArrow he
  exact ⟨ht, (exists_isEquivalenceOver_iff ht (leftFibrations_proj G) hv').2
    ⟨y, hy.trans hv.symm, hy'⟩⟩

variable [Quasicategory C] {a : U ⊗ C ⟶ C} {m : C.op ⊗ C ⟶ U}

/-- The comparison of a relative inner Hom on a family of objects. -/
theorem exists_isEquivalenceOver_of_isRelativeInnerHom (hm : IsRelativeInnerHom a m)
    {T M M' : SSet.{w + 1}} (g : T ⟶ (U ⊗ C).op ⊗ C) {θ : M ⟶ edgewiseSubdivision.obj C}
    {q : M ⟶ T} (h : IsPullback θ q C.twistedDiagonal (g ≫ opFunctor.map a ▷ C))
    {θ' : M' ⟶ edgewiseSubdivision.obj U} {q' : M' ⟶ T}
    (h' : IsPullback θ' q' U.twistedDiagonal (g ≫ relativeHomEnds m)) :
    ∃ e : M ⟶ M', IsEquivalenceOver q q' e := by
  obtain ⟨χ, hχ⟩ := hm
  have hC := IsPullback.of_hasPullback C.twistedDiagonal (opFunctor.map a ▷ C)
  have hU := IsPullback.of_hasPullback U.twistedDiagonal (relativeHomEnds m)
  obtain ⟨i, hi⟩ := exists_isPullback_of_comp hC h
  obtain ⟨i', hi'⟩ := exists_isPullback_of_comp hU h'
  obtain ⟨e, -, he⟩ := hχ.exists_baseChange (leftFibrations_of_isPullback hC).isCoCartesianFibration
    (leftFibrations_of_isPullback hU).isCoCartesianFibration hi hi'
  exact ⟨e, he⟩

/-- **The spaces underlying a relative inner Hom.**  If `S` is the unit of the action and
corepresents `G : U ⟶ Spaces`, then `G` of the relative inner Hom is a mapping space functor. -/
theorem isClassifiedBySpaces_of_isRelativeInnerHom (hm : IsRelativeInnerHom a m) {S : U _⦋0⦌}
    {η : C ⊗ Δ[1] ⟶ C} (hη : IsUnitConstraint S a η) {G : U ⟶ kanComplexNerve.{w}}
    {e : Edge kanComplexNerve.point.{w} (G.app _ S)} (he : IsUniversalArrow G e) :
    IsClassifiedBySpaces C.twistedDiagonal (m ≫ G) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have := quasicategory_tensorObj C.op C
  have hC := SatakeTheory.leftFibrations_twistedDiagonal C
  let i : C ⟶ U ⊗ C := lift (SSet.const S) (𝟙 C)
  have h₁ : AreNaturallyEquivalent (𝟙 (C.op ⊗ C)) (opFunctor.map i ▷ C ≫ opFunctor.map a ▷ C) := by
    have h : AreNaturallyEquivalent (i ≫ a) (𝟙 C) := ⟨η, hη⟩
    simpa using h.op.whiskerRight C
  have h₂ : opFunctor.map i ▷ C ≫ relativeHomEnds m =
      m ≫ lift (SSet.const (opObjEquiv.symm S)) (𝟙 U) := by
    rw [relativeHomEnds, comp_lift, whiskerRight_fst_assoc, ← Functor.map_comp, lift_fst,
      ← comp_whiskerRight_assoc, ← Functor.map_comp, lift_snd, opFunctor.map_id, id_whiskerRight,
      Category.id_comp, comp_lift, Category.comp_id, SSet.comp_const]
    rfl
  obtain ⟨e₁, he₁, -⟩ :=
    hC.isCoCartesianFibration.exists_isEquivalenceOver_of_areNaturallyEquivalent h₁
      (IsPullback.of_horiz_isIso (fst := 𝟙 _) (snd := C.twistedDiagonal) ⟨by simp⟩)
      (IsPullback.of_hasPullback _ _)
  have hU := IsPullback.of_hasPullback U.twistedDiagonal
    (m ≫ lift (SSet.const (opObjEquiv.symm S)) (𝟙 U))
  obtain ⟨e₂, he₂⟩ := exists_isEquivalenceOver_of_isRelativeInnerHom hm (opFunctor.map i ▷ C)
    (IsPullback.of_hasPullback _ _) ((congrArg (IsPullback _ _ U.twistedDiagonal) h₂).mpr hU)
  obtain ⟨j, hj⟩ := exists_isPullback_of_comp (IsPullback.of_hasPullback U.twistedDiagonal _) hU
  obtain ⟨-, e₃, he₃⟩ := isClassifiedBySpaces_comp
    (isClassifiedBySpaces_of_isUniversalArrow he (IsPullback.of_hasPullback _ _)) hj
  exact ⟨hC, _, (he₁.comp he₂ hC.isCoCartesianFibration).comp he₃ hC.isCoCartesianFibration⟩

/-- An initial object among the maps `N ⟶ R c` gives one of the objects under `N` along `R`. -/
theorem exists_isStronglyInitial_underObjects {R : C ⟶ U} {N : U _⦋0⦌} {M : SSet.{w + 1}}
    {θ : M ⟶ edgewiseSubdivision.obj U} {q : M ⟶ C}
    (h : IsPullback θ q U.twistedDiagonal (R ≫ lift (SSet.const (opObjEquiv.symm N)) (𝟙 U)))
    {v : M _⦋0⦌} (hv : IsStronglyInitial v) :
    ∃ z : (underObjects R N) _⦋0⦌, IsStronglyInitial z := by
  have hN := IsPullback.of_hasPullback U.twistedDiagonal
    (lift (SSet.const (opObjEquiv.symm N)) (𝟙 U))
  let n : (Δ[0] : SSet.{w + 1}) ⟶ U := SSet.const N
  have hs := altSlice.leftFibrations_forget n
  have hs' := IsPullback.of_hasPullback (altSlice.forget n) R
  obtain ⟨z, hz, hz'⟩ := exists_isStronglyInitial_source _ hN
  obtain ⟨e, he⟩ := (exists_isEquivalenceOver_iff (leftFibrations_of_isPullback hN) hs hz').2
    ⟨altSliceUnder.id N, (isStronglyInitial_id N).1.trans hz.symm, (isStronglyInitial_id N).2⟩
  obtain ⟨j, hj⟩ := exists_isPullback_of_comp hN h
  obtain ⟨e', -, he'⟩ := he.exists_baseChange
    (leftFibrations_of_isPullback hN).isCoCartesianFibration hs.isCoCartesianFibration hj hs'
  obtain ⟨Φ, hΦ, -⟩ := underObjects.exists_isIso_pullback_altSlice R N
  obtain ⟨y, -, hy⟩ := (exists_isEquivalenceOver_iff (leftFibrations_of_isPullback h)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hs' hs) hv).1 ⟨e', he'⟩
  exact ⟨(inv Φ).app _ y, (isStronglyInitial_app_iff_of_isIso (inv Φ) _).2 hy⟩

/-- **A relative inner Hom has left adjoints in the second variable.** -/
theorem exists_isLeftAdjoint_of_isRelativeInnerHom (hm : IsRelativeInnerHom a m) (x : C.op _⦋0⦌) :
    ∃ L : U ⟶ C, IsLeftAdjoint L (lift (SSet.const x) (𝟙 C) ≫ m) := by
  let R : C ⟶ U := lift (SSet.const x) (𝟙 C) ≫ m
  let U' : SSet.QCat.{w + 1} := ⟨U, inferInstance⟩
  let C' : SSet.QCat.{w + 1} := ⟨C, inferInstance⟩
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_of_underObjects (ObjectProperty.homMk R : C' ⟶ U')
    fun N => by
      let N : U _⦋0⦌ := N
      let u : (U ⊗ C).op _⦋0⦌ := opObjEquiv.symm (N, opObjEquiv x)
      have hC : lift (SSet.const u) (𝟙 C) ≫ opFunctor.map a ▷ C =
          lift (SSet.const ((opFunctor.map a).app _ u)) (𝟙 C) := by
        rw [lift_whiskerRight, SSet.const_comp]
      have hU : lift (SSet.const u) (𝟙 C) ≫ relativeHomEnds m =
          R ≫ lift (SSet.const (opObjEquiv.symm N)) (𝟙 U) := by
        rw [relativeHomEnds, comp_lift, lift_fst_assoc, SSet.const_comp, lift_whiskerRight_assoc,
          SSet.const_comp, comp_lift, SSet.comp_const, Category.comp_id]
        rfl
      have hC' := IsPullback.of_hasPullback C.twistedDiagonal
        (lift (SSet.const ((opFunctor.map a).app _ u)) (𝟙 C))
      have hU' := IsPullback.of_hasPullback U.twistedDiagonal
        (R ≫ lift (SSet.const (opObjEquiv.symm N)) (𝟙 U))
      have he := exists_isEquivalenceOver_of_isRelativeInnerHom hm _
        ((congrArg (IsPullback _ _ C.twistedDiagonal) hC).mpr hC')
        ((congrArg (IsPullback _ _ U.twistedDiagonal) hU).mpr hU')
      obtain ⟨v, -, hv⟩ := exists_isStronglyInitial_source _ hC'
      obtain ⟨y, -, hy⟩ := (exists_isEquivalenceOver_iff (leftFibrations_of_isPullback hC')
        (leftFibrations_of_isPullback hU') hv).1 he
      exact exists_isStronglyInitial_underObjects hU' hy
  exact ⟨L.hom, hL⟩

end FurtherNotions.MappingSpectrum
