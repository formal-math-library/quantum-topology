import Canon.Lemmas.CategoryTheory.KrullSchmidt.Summand
import Canon.Lemmas.GeometricCanonicalBasis.BasisEquiv
import Canon.Lemmas.GeometricCanonicalBasis.ConstantSheaf
import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleComplex
import Canon.Lemmas.GeometricCanonicalBasis.Frame
import Canon.Lemmas.GeometricCanonicalBasis.OccursUpToShift
import Canon.Lemmas.GeometricCanonicalBasis.OrthogonalFamily
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Expansion

/-!
# The simple perverse sheaves of a frame

Let the members of a frame for the dimension vector `d` be simple perverse sheaves. Then the set
`P_V` consists of the complexes that are isomorphic to a member of the frame.
-/

universe v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Pretriangulated QuantumGroup
  LusztigAlgebraB

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard hasBinaryBiproducts_of_finite_biproducts

section Summands

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

open Classical in
/-- One summand of a finite direct sum splits off. -/
theorem nonempty_biprod_biproduct_iso {J : Type} [Fintype J] (S : J → C) (j₀ : J) :
    Nonempty (S j₀ ⊞ (⨁ fun j : {j // ¬ j = j₀} => S j) ≅ ⨁ S) := by
  obtain ⟨e⟩ := nonempty_biprod_iso_biproduct_sum fun x => S (Equiv.sumCompl (· = j₀) x)
  exact ⟨biprod.mapIso (biproductUniqueIso fun j : {j // j = j₀} => S j).symm (Iso.refl _) ≪≫ e ≪≫
    biproduct.whiskerEquiv (f := fun x => S (Equiv.sumCompl (· = j₀) x)) (g := S)
      (Equiv.sumCompl (· = j₀)) fun x => Iso.refl _⟩

variable [HasShift C ℤ]

/-- Every summand of a finite direct sum of shifts occurs in it. -/
theorem occursUpToShift_biproduct {J : Type} [Fintype J] (L : J → C) (n : J → ℤ) (j : J) :
    OccursUpToShift (L j) (⨁ fun j => (L j)⟦n j⟧) := by
  classical
  obtain ⟨e⟩ := nonempty_biprod_biproduct_iso (fun j => (L j)⟦n j⟧) j
  exact ⟨n j, _, ⟨e.symm⟩⟩

variable [∀ n : ℤ, (shiftFunctor C n).Additive] {P : ObjectProperty C}

/-- Let the members of `P` have local endomorphism rings. What occurs up to shift in a finite direct
sum of shifts of members of `P` is such a sum. -/
theorem shiftSums_of_occursUpToShift (hP : ∀ X, P X → IsLocalRing (End X)) {X Y : C}
    (h : OccursUpToShift X Y) (hY : shiftSums P Y) : shiftSums P X := by
  obtain ⟨n, N, ⟨e⟩⟩ := h
  obtain ⟨m, L, s, hL, ⟨f⟩⟩ := hY
  obtain ⟨J, _, g, ⟨e'⟩⟩ := exists_iso_biproduct_of_biprod_iso (fun r => (L r)⟦s r⟧)
    (fun r => have := hP _ (hL r); isLocalRing_end_shift _ _) (e.symm ≪≫ f)
  exact (shiftSums P).prop_of_iso (shiftShiftNeg X n) ((shiftSums P).le_shift (-n) _
    (shiftSums_of_iso P (fun j => L (g j)) (fun j => s (g j)) (fun j => hL _) e'))

end Summands

section Perverse

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {K P : AdicComplex ℓ X}

/-- If a shift of a nonzero perverse sheaf is a direct summand of a perverse sheaf, it is a shift by
zero. -/
theorem eq_zero_of_retract_shift {n : ℤ} (r : Retract (K⟦n⟧) P) (hP : P.IsPerverse)
    (hK : K.IsPerverse) (h0 : ¬ IsZero K) : n = 0 := by
  have hn := isPerverse_of_retract hP (isConstructible_shift hK.isConstructible n) r
  rcases lt_trichotomy n 0 with h | h | h
  · exact (h0 ((IsZero.iff_id_eq_zero _).2 (hK.eq_zero K _ hK.isConstructible
      (supportLE_mono (by lia) (supportLE_shift_iff.1 hn.supportLE))))).elim
  · exact h
  · refine (h0 ((IsZero.iff_id_eq_zero _).2 ((shiftFunctor _ n).map_injective ?_))).elim
    exact (hn.eq_zero _ _ hn.isConstructible (supportLE_shift_iff.2
      (supportLE_mono (by lia) hK.supportLE))).trans (Functor.map_zero _ _ _).symm

/-- A simple perverse sheaf that is a finite direct sum of shifts of nonzero perverse sheaves is
isomorphic to one of these. -/
theorem exists_iso_of_isSimplePerverse
    (hP : P.IsSimplePerverse) {J : Type} [Fintype J] {L : J → AdicComplex ℓ X} {n : J → ℤ}
    (hL : ∀ j, (L j).IsPerverse) (hL' : ∀ j, ¬ IsZero (L j)) (e : P ≅ ⨁ fun j => (L j)⟦n j⟧) :
    ∃ j, Nonempty (P ≅ L j) := by
  classical
  obtain ⟨j₀⟩ : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hP.not_isZero (((IsZero.iff_id_eq_zero _).2
      (biproduct.hom_ext _ _ fun j => isEmptyElim j)).of_iso e)
  obtain ⟨e'⟩ := nonempty_biprod_biproduct_iso (fun j => (L j)⟦n j⟧) j₀
  let R := ⨁ fun j : {j // ¬ j = j₀} => (L j)⟦n j⟧
  have hR : R.IsConstructible := ObjectProperty.prop_of_isLimit _ (biproduct.isLimit _) fun j =>
    isConstructible_shift (hL j.as).isConstructible _
  have h := isSimplePerverse_of_iso (e ≪≫ e'.symm) hP
  rcases h.isZero_or_isZero _ _ _ (binaryBiproductTriangle_distinguished ((L j₀)⟦n j₀⟧) R)
    (isPerverse_of_retract h.isPerverse (isConstructible_shift (hL j₀).isConstructible _)
      ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩)
    (isPerverse_of_retract h.isPerverse hR ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩) with h₀ | h₀
  · exact (hL' j₀ ((IsZero.iff_id_eq_zero _).2 ((shiftFunctor _ (n j₀)).map_injective
      (h₀.eq_of_src _ _)))).elim
  · have e₁ : (L j₀)⟦n j₀⟧ ≅ P := isoBiprodZero h₀ ≪≫ e' ≪≫ e.symm
    have hn := eq_zero_of_retract_shift (.ofIso e₁) hP.isPerverse (hL j₀) (hL' j₀)
    exact ⟨j₀, ⟨e₁.symm ≪≫ eqToIso (by rw [hn]) ≪≫ (shiftFunctorZero _ ℤ).app (L j₀)⟩⟩

end Perverse

section Frame

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime] {C : CartanDatum I}

namespace IsFrame

variable {d : I → ℕ} {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)}
  (hM : IsFrame C M)

include hM

/-- The members of a frame have local endomorphism rings. -/
theorem isLocalRing_end (b : CanonicalMember C d) : IsLocalRing (End (M b)) :=
  isLocalRing_end_of_forall_eq_smul (PadicAlgCl ℓ) (hM.not_isZero b) hM.exists_eq_smul

/-- No member of a frame is isomorphic to a shift of another one. -/
theorem eq_of_iso {b b' : CanonicalMember C d} {n : ℤ} (e : M b ≅ (M b')⟦n⟧) : b = b' ∧ n = 0 :=
  eq_of_iso_shift hM.not_isZero hM.eq_zero e

end IsFrame

variable {M : ∀ d : I → ℕ, CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)}
  (hM : ∀ d, IsFrame C (M d))

include hM

open FurtherTheorems.CanonicalBasis in
/-- Every member of a frame is one of the summands of some complex `L_ν`. -/
theorem exists_iso_flagComplex_of_isFrame {d : I → ℕ} (b : CanonicalMember C d) :
    ∃ (m : ℕ) (ν : Fin m → I × ℕ) (n : ℕ) (b' : Fin n → CanonicalMember C d) (s : Fin n → ℤ)
      (r : Fin n), ∑ r, flagType ν r = d ∧ b' r = b ∧
        Nonempty (flagComplex out inn k ℓ d ν ≅ ⨁ fun r => (M d (b' r))⟦s r⟧) := by
  obtain ⟨l, hl⟩ := exists_coord_prod_dividedPower_ne_zero ⟨b.1, b.2.1⟩
  obtain ⟨n, b', s, e, h⟩ := (hM _).exists_iso l.get rfl
  rw [← List.ofFn_get l, ← dividedMonomial_eq, h, map_sum] at hl
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  rw [map_smul] at hr
  have hb : (b' r).1 = b.1 := congrArg Subtype.val
    (eq_of_coord_ne_zero (c := ⟨(b' r).1, (b' r).2.1⟩) (right_ne_zero_of_smul hr))
  have h0 : b.1 ≠ 0 := fun h0 => right_ne_zero_of_smul hr
    ((congrArg _ (hb.trans h0)).trans (map_zero _))
  obtain rfl : ∑ r, flagType l.get r = d := Finsupp.equivFunOnFinite.symm.injective
    (eq_of_mem_weightSpace h0 (hb ▸ (b' r).2.2) b.2.2)
  exact ⟨_, l.get, n, b', s, r, rfl, Subtype.ext hb, e⟩

/-- Let the members of the frames be simple perverse sheaves. Then the set `P_V` consists of the
complexes that are isomorphic to a member. -/
theorem lusztigSheaves_iff_of_isFrame {d : I → ℕ}
    (hP : ∀ b, (M d b).IsSimplePerverse) {P : AdicComplex ℓ (repSpace out inn k d)} :
    lusztigSheaves out inn k ℓ d P ↔ ∃ b, Nonempty (P ≅ M d b) := by
  rw [lusztigSheaves_iff]
  constructor
  · rintro ⟨hP', m, ν, hν, h⟩
    have h₁ : shiftSums (fun P => ∃ b, P = M d b) P := by
      refine shiftSums_of_occursUpToShift (fun _ ⟨b, hb⟩ => hb ▸ (hM d).isLocalRing_end b) h ?_
      obtain ⟨n, b, s, e, -⟩ := (hM d).exists_iso ν hν
      exact ⟨n, fun r => M d (b r), s, fun r => ⟨b r, rfl⟩, e⟩
    obtain ⟨n, L, s, hL, ⟨e⟩⟩ := h₁
    choose b hb using hL
    obtain rfl : L = fun r => M d (b r) := funext hb
    obtain ⟨r, e'⟩ := exists_iso_of_isSimplePerverse hP' (fun r => (hP (b r)).isPerverse)
      (fun r => (hP (b r)).not_isZero) e
    exact ⟨b r, e'⟩
  · rintro ⟨b, ⟨e⟩⟩
    obtain ⟨m, ν, n, b', s, r, hν, rfl, ⟨f⟩⟩ := exists_iso_flagComplex_of_isFrame hM b
    exact ⟨isSimplePerverse_of_iso e.symm (hP _), m, ν, hν,
      (occursUpToShift_biproduct (fun r => M d (b' r)) s r).of_iso e.symm f.symm⟩

end Frame

end ComparisonTheorems.GeometricCanonicalBasis
