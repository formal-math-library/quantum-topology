import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleFunctor
import Canon.Lemmas.GeometricCanonicalBasis.FrameTransport
import Canon.Lemmas.GeometricCanonicalBasis.MonomialSpan
import Canon.Lemmas.GeometricCanonicalBasis.Sink.StoutStep

/-!
# Functors between the complexes on two spaces of representations

Let two graphs with the same vertices be given. A functor that takes the complexes `L_ν` for the
first graph to the complexes `L_ν` for the second graph also takes frames to frames. We prove this
in a form that applies to the Fourier transform: both kinds of complexes are first sent to a third
category, and one of these two functors has a left inverse.

## Main results

* `IsFrame.exists_iso_flagComplex`: every member of a frame is a summand of some `L_ν`.
* `IsFrame.exists_of_functor`: the transport of frames.
-/

universe u

open CategoryTheory CategoryTheory.Limits QuantumGroup LusztigAlgebraB FurtherTheorems.CanonicalBasis

namespace ComparisonTheorems.GeometricCanonicalBasis

section FullSubcategory

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] {P : ObjectProperty C}
  [P.IsStableUnderShift ℤ]

/-- The shifts of a full subcategory are linear. -/
instance linear_shiftFunctor_fullSubcategory (k : Type*) [Semiring k] [Linear k C] (n : ℤ)
    [(shiftFunctor C n).Linear k] : (shiftFunctor P.FullSubcategory n).Linear k where
  map_smul f r := by
    have := Functor.linear_of_iso k (P.ι.commShiftIso n).symm
    exact P.ι.map_injective ((shiftFunctor P.FullSubcategory n ⋙ P.ι).map_smul r f)

/-- A full subcategory has the same families of objects with only scalar morphisms. -/
theorem hasScalarMorphisms_fullSubcategory_iff {k B : Type*} [Field k] [Linear k C]
    {M : B → P.FullSubcategory} :
    HasScalarMorphisms k M ↔ HasScalarMorphisms k fun b => (M b).obj := by
  constructor
  · intro h
    refine ⟨fun {b b' n} f hn => ?_, fun {b} f => ?_, fun b hb => h.not_isZero b ?_⟩
    · have h₁ := h.eq_zero (P.homMk (f ≫ (P.ι.commShiftIso n).inv.app (M b'))) hn
      have h₂ : f ≫ (P.ι.commShiftIso n).inv.app (M b') = 0 := congrArg (·.hom) h₁
      exact (cancel_mono _).1 (h₂.trans zero_comp.symm)
    · obtain ⟨c, hc⟩ := h.exists_eq_smul (P.homMk f)
      exact ⟨c, congrArg (·.hom) hc⟩
    · exact (IsZero.iff_id_eq_zero _).2 (P.hom_ext (hb.eq_of_src _ _))
  · intro h
    refine ⟨fun {b b' n} f hn => ?_, fun {b} f => ?_, fun b hb => h.not_isZero b ?_⟩
    · have h₁ := h.eq_zero (f.hom ≫ (P.ι.commShiftIso n).hom.app (M b')) hn
      exact P.hom_ext ((cancel_mono ((P.ι.commShiftIso n).hom.app (M b'))).1
        (h₁.trans zero_comp.symm))
    · obtain ⟨c, hc⟩ := h.exists_eq_smul f.hom
      exact ⟨c, P.hom_ext hc⟩
    · exact P.ι.map_isZero hb

variable [HasFiniteBiproducts C] [HasFiniteBiproducts P.FullSubcategory]

/-- A full subcategory has the same decompositions into direct sums of shifts. -/
theorem nonempty_iso_biproduct_iff {J : Type} [Finite J] {X : P.FullSubcategory}
    {Y : J → P.FullSubcategory} {s : J → ℤ} : Nonempty (X ≅ ⨁ fun j => (Y j)⟦s j⟧) ↔
      Nonempty (X.obj ≅ ⨁ fun j => (Y j).obj⟦s j⟧) := by
  have e : (⨁ fun j => (Y j)⟦s j⟧).obj ≅ ⨁ fun j => (Y j).obj⟦s j⟧ :=
    P.ι.mapBiproduct _ ≪≫ biproduct.mapIso fun j => (P.ι.commShiftIso (s j)).app (Y j)
  exact ⟨fun ⟨i⟩ => ⟨P.ι.mapIso i ≪≫ e⟩, fun ⟨i⟩ => ⟨P.isoMk (i ≪≫ e.symm)⟩⟩

end FullSubcategory

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime] {C : CartanDatum I} {d : I → ℕ}
  {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)}

/-- Every member of a frame is one of the summands of some complex `L_ν`. -/
theorem IsFrame.exists_iso_flagComplex (hM : IsFrame C M) (b : CanonicalMember C d) :
    ∃ (m : ℕ) (ν : Fin m → I × ℕ) (n : ℕ) (b' : Fin n → CanonicalMember C d) (s : Fin n → ℤ)
      (r : Fin n), ∑ r, flagType ν r = d ∧ b' r = b ∧
        Nonempty (flagComplex out inn k ℓ d ν ≅ ⨁ fun r => (M (b' r))⟦s r⟧) := by
  let φ := (basis C).coord ⟨b.1, b.2.1⟩
  obtain ⟨ν, hν⟩ : ∃ ν : FlagSequence d, φ (dividedMonomial C ν.2.1) ≠ 0 := by
    by_contra! h
    have h₁ : b.1 ∈ LinearMap.ker φ := (Submodule.span_le.2 (by
      rintro _ ⟨ν, rfl⟩
      exact h ν)) (mem_span_dividedMonomial b.2.2)
    have h₂ : φ b.1 = 1 := coord_self (C := C) ⟨b.1, b.2.1⟩
    exact one_ne_zero (h₂.symm.trans h₁)
  obtain ⟨n, b', s, e, h⟩ := hM.exists_iso ν.2.1 ν.2.2
  rw [h, map_sum] at hν
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  rw [map_smul] at hr
  have hb : (⟨(b' r).1, (b' r).2.1⟩ : canonicalBasis C) = ⟨b.1, b.2.1⟩ :=
    eq_of_coord_ne_zero (right_ne_zero_of_smul hr)
  exact ⟨_, ν.2.1, n, b', s, r, ν.2.2, Subtype.ext
    (congrArg (fun x : canonicalBasis C => x.1) hb), e⟩

section Functor

variable {Ω' : Type u} {out' inn' : Ω' → I}
  [TopologicalSpace.NoetherianSpace (repSpace out inn k d)]
  [TopologicalSpace.NoetherianSpace (repSpace out' inn' k d)]

/-- Let `J` be a functor with a left inverse `R`. If a functor `F` sends the complexes `L_ν` for one
graph, up to a fixed shift, to the images under `J` of the complexes `L_ν` for another graph, then
`R` and `F` send a frame for the first graph to a frame for the second graph. -/
theorem IsFrame.exists_of_functor (hM : IsFrame C M)
    (hc : ∀ {m : ℕ} (ν : Fin m → I × ℕ), (flagComplex out inn k ℓ d ν).IsConstructible)
    (hc' : ∀ {m : ℕ} (ν : Fin m → I × ℕ), (flagComplex out' inn' k ℓ d ν).IsConstructible)
    {E : Type*} [Category* E] [Preadditive E] [Linear (PadicAlgCl ℓ) E] [HasShift E ℤ]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [HasFiniteBiproducts E] {t : ℤ}
    [(shiftFunctor E t).Linear (PadicAlgCl ℓ)]
    {F : ConstructibleComplex ℓ (repSpace out inn k d) ⥤ E} [F.CommShift ℤ] [F.Additive]
    [F.Linear (PadicAlgCl ℓ)] (hF : IsFullFrom F) (hF₀ : ∀ K, IsZero (F.obj K) → IsZero K)
    {J : ConstructibleComplex ℓ (repSpace out' inn' k d) ⥤ E} [J.CommShift ℤ] [J.Additive]
    (hJ : IsFullFrom J) {R : E ⥤ ConstructibleComplex ℓ (repSpace out' inn' k d)} [R.CommShift ℤ]
    [R.Additive] [R.Linear (PadicAlgCl ℓ)] (e : J ⋙ R ≅ 𝟭 _)
    (h : ∀ {m : ℕ} (ν : Fin m → I × ℕ), ∑ r, flagType ν r = d →
      Nonempty ((F.obj ⟨_, hc ν⟩)⟦t⟧ ≅ J.obj ⟨_, hc' ν⟩)) :
    ∃ M' : CanonicalMember C d → AdicComplex ℓ (repSpace out' inn' k d), IsFrame C M' ∧
      ∀ b, ∃ (hb : (M b).IsConstructible) (hb' : (M' b).IsConstructible),
        Nonempty ((F.obj ⟨_, hb⟩)⟦t⟧ ≅ J.obj ⟨_, hb'⟩) := by
  have hMc (b : CanonicalMember C d) : (M b).IsConstructible := by
    obtain ⟨m, ν, n, b', s, r, -, rfl, ⟨i⟩⟩ := hM.exists_iso_flagComplex b
    refine (ObjectProperty.prop_shift_iff_of_isStableUnderShift
      AdicComplex.IsConstructible _ (s r)).1 (ObjectProperty.prop_of_retract _ ?_ (hc ν))
    exact (⟨biproduct.ι (fun r => (M (b' r))⟦s r⟧) r,
      biproduct.π (fun r => (M (b' r))⟦s r⟧) r, by simp⟩ : Retract _ _).trans (.ofIso i.symm)
  let N (b : CanonicalMember C d) : ConstructibleComplex ℓ (repSpace out inn k d) := ⟨M b, hMc b⟩
  have hN : HasScalarMorphisms (PadicAlgCl ℓ) N :=
    hasScalarMorphisms_fullSubcategory_iff.2 ⟨hM.eq_zero, hM.exists_eq_smul, hM.not_isZero⟩
  have hL {m : ℕ} (ν : Fin m → I × ℕ) (hν : ∑ r, flagType ν r = d) {n : ℕ}
      {b : Fin n → CanonicalMember C d} {s : Fin n → ℤ}
      (i : Nonempty (flagComplex out inn k ℓ d ν ≅ ⨁ fun r => (M (b r))⟦s r⟧)) :
      Nonempty (J.obj ⟨_, hc' ν⟩ ≅ ⨁ fun r => ((F.obj (N (b r)))⟦t⟧)⟦s r⟧) := by
    obtain ⟨i⟩ := (nonempty_iso_biproduct_iff (X := ⟨_, hc ν⟩) (Y := fun r => N (b r))).2 i
    obtain ⟨i'⟩ := h ν hν
    exact ⟨i'.symm ≪≫ (F ⋙ shiftFunctor E t).mapIso i ≪≫ (F ⋙ shiftFunctor E t).mapBiproduct _ ≪≫
      biproduct.mapIso fun r => (shiftFunctor E t).mapIso ((F.commShiftIso (s r)).app (N (b r))) ≪≫
        shiftComm _ _ _⟩
  have hX := (hN.map hF fun b h => hN.not_isZero b (hF₀ _ h)).shift t
  obtain ⟨hR, hR'⟩ := hX.of_leftInverse e hJ fun b => by
    obtain ⟨m, ν, n, b', s, r, hν, hb, i⟩ := hM.exists_iso_flagComplex b
    exact ⟨n, b', s, _, r, hb, hL ν hν i⟩
  have hR := hasScalarMorphisms_fullSubcategory_iff.1 hR
  refine ⟨fun b => (R.obj ((F.obj (N b))⟦t⟧)).obj, ⟨fun ν hν => ?_, hR.eq_zero, hR.exists_eq_smul,
    hR.not_isZero⟩, fun b => ⟨hMc b, (R.obj ((F.obj (N b))⟦t⟧)).property, hR' b⟩⟩
  obtain ⟨n, b, s, i, h'⟩ := hM.exists_iso ν hν
  obtain ⟨i⟩ := hL ν hν i
  exact ⟨n, b, s, nonempty_iso_biproduct_iff.1 (nonempty_iso_biproduct_of_leftInverse e i), h'⟩

end Functor

end ComparisonTheorems.GeometricCanonicalBasis
