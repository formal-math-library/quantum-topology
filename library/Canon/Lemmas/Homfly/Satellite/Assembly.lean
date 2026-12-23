/-
Coloured quantum invariants of links as specialised skein values of satellites.
-/
import Canon.Homfly.Satellite
import Canon.Knot.SelfLinking
import Canon.Lemmas.Braid.FramedClosureVertical
import Canon.Lemmas.Homfly.PlaneValue.Closure
import Canon.Lemmas.Homfly.Satellite.BlockIdempotent
import Canon.Lemmas.Homfly.Satellite.SpecialCable
import Canon.Lemmas.Homfly.Satellite.SpecialScalar
import Canon.Lemmas.Homfly.Satellite.SpecialTrace
import Canon.Lemmas.Homfly.Satellite.TubeExistence
import Canon.Lemmas.Homfly.Satellite.UprightCompanion
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.TypeACabling.ColouredValue
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Satellites and coloured invariants: the assembly

Let the plane value be a linear equivalence of the skein of the plane with the field that takes
the class of a framed link to `Homfly.planeInvariant`.  The satellite of a framed link by closed
braids then has the value of a cable, and the coloured invariant of `SU(N)` is the specialised
value of the satellite by the normalised elements of Aiston and Morton.

## Main results

* `Homfly.apply_satellite_eq_skeinTrace`: the value in the plane of a satellite of a framed link
  isotopic to a closed braid.
* `Homfly.exists_specialisation`: the local ring of the substitution.
* `Homfly.exists_map_eq_satellite`: a satellite and its specialisation.
* `Homfly.exists_satellite_eq_linkValue_typeA`: the comparison with the coloured invariant.
-/

noncomputable section

namespace Homfly

open MvPolynomial Set QuantumGroup
open HeckeAlgebraB.ContentRep (Admissible UAdm)
open Braid (BraidGroup strandPerm cableOffset cableBraid)
open ReshetikhinTuraev (Component)
open scoped Manifold

section Values

variable {K : Type*} [Field K] (x v s : Kˣ)

/-- **The value in the plane of a satellite** of a framed link isotopic to a closed braid is the
value of the product in the cables times the cabled braid. -/
theorem apply_satellite_eq_skeinTrace {z : K} (hz : IsUnit z) (hzs : z = (s : K) - (s : K)⁻¹)
    (hv : (v : K) ^ 2 ≠ 1) (H : ClosedSkein (univ : Set ℂ) x v z →ₗ[K] K)
    (hH : ∀ L, H (ClosedSkein.mk x v z L) = planeInvariant x v hz L) {p n : ℕ}
    {Γ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    {E : Fin p → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hE : IsTubularFamily Γ E)
    {w : List (Fin (n - 1) × Bool)} {f : Fin p → Fin n}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p}
    (h₀ : Braid.IsClosedBraidFrom w f L₀)
    (hΓ : Γ.IsotopicB (Braid.upright L₀ (Braid.IsClosedBraid.isBraided ⟨f, h₀⟩)))
    {M : ℕ} (e : Fin n → ℕ) (he : ∀ a, e (strandPerm w a) = e a) (hM : ∑ a, e a = M)
    (m : Fin p → ℕ) (hm : ∀ c, e (f c) = m c) (a : ∀ c, MonoidAlgebra K (BraidGroup (m c)))
    (ho : ∀ c, cableOffset e (Equiv.refl _) (f c) + m c ≤ M) :
    H (ClosedSkein.pushMap hE.isEmbeddingFamily x v z fun c => Annulus.closureLin x v z _ (a c)) =
      skeinTrace x v s M
        ((List.ofFn fun c => SkeinAlgebra.shiftAlg _ _ (cableOffset e (Equiv.refl _) (f c)) (ho c)
            (braidSkeinClass _ _ (m c) (a c))).prod *
          SkeinAlgebra.ofBraid _ _ (cableBraid e hM w (Equiv.refl _))) := by
  obtain rfl : m = fun c => e (f c) := funext fun c => (hm c).symm
  rw [exists_pushMap_closureLin_of_isotopicB_upright x v z hE h₀ hΓ e he hM a,
    apply_pushMap_closureLin_eq_skeinTrace x v s hz hzs hv hH isEmbeddingFamily_id_univ,
    braidSkeinClass_cableProd]

end Values

/-- The quasi-idempotent law of the element of Aiston and Morton, for any way of writing the
parameters. -/
theorem braidSkeinClass_mul_self_of_eq {K : Type*} [Field K] {n : ℕ}
    (a : MonoidAlgebra K (BraidGroup n)) {t t' z z' α : K} (ht : t' = t) (hz : z' = z)
    (h : braidSkeinClass t z n a * braidSkeinClass t z n a = α • braidSkeinClass t z n a) :
    braidSkeinClass t' z' n a * braidSkeinClass t' z' n a = α • braidSkeinClass t' z' n a := by
  subst ht hz
  exact h

/-- A homomorphism of the coefficients on a scalar multiple. -/
theorem mapRingHom_smul_eq {R S M : Type*} [CommRing R] [CommRing S] [Monoid M] (f : R →+* S)
    (r : R) (a : MonoidAlgebra R M) :
    MonoidAlgebra.mapRingHom M f (r • a) = f r • MonoidAlgebra.mapRingHom M f a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (· * _) (RingHom.congr_fun (MonoidAlgebra.mapRingHom_comp_algebraMap f) r)

/-- The class of a multiple of a combination. -/
theorem braidSkeinClass_smul {K : Type*} [Field K] (t z : K) {n : ℕ} (r : K)
    (a : MonoidAlgebra K (BraidGroup n)) :
    braidSkeinClass t z n (r • a) = r • braidSkeinClass t z n a :=
  map_smul _ r a

/-- The image of the indeterminate under an injective homomorphism from `ℚ[X]` is transcendental
over `ℤ`. -/
theorem transcendental_int_map_X {K : Type*} [CommRing K] {f : Polynomial ℚ →+* K}
    (hf : Function.Injective f) : Transcendental ℤ (f Polynomial.X) := by
  rw [transcendental_iff]
  intro p hp
  refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
  rw [Polynomial.map_zero]
  refine hf ?_
  rw [map_zero, ← hp, Polynomial.aeval_def, ← Polynomial.eval₂_C_X (p := p.map (Int.castRingHom ℚ)),
    Polynomial.eval₂_map, Polynomial.hom_eval₂]
  exact congrArg (fun g => Polynomial.eval₂ g (f Polynomial.X) p) (RingHom.ext_int _ _)

/-- The powers of a unit that is transcendental over `ℤ`. -/
theorem transcendental_int_unit_pow {K : Type*} [Field K] {u : Kˣ}
    (h : Transcendental ℤ (u : K)) :
    (∀ j : ℕ, 0 < j → Transcendental ℤ ((u ^ j : Kˣ) : K)) ∧
      ∀ j : ℕ, j ≠ 0 → (u : K) ^ j ≠ 1 :=
  ⟨fun j hj => by rw [Units.val_pow_eq_pow_val]; exact h.pow hj, fun j hj e =>
    h ⟨Polynomial.X ^ j - 1, Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hj) 1, by
      rw [map_sub, map_pow, Polynomial.aeval_X, map_one, e, sub_self]⟩⟩

section Assembly

variable (F : Type*) [Field F] [Algebra (MvPolynomial (Fin 3) ℤ) F]
  [IsFractionRing (MvPolynomial (Fin 3) ℤ) F]

/-- A ring `Λ` between `ℤ[x, v, s]` and its field of fractions to which a homomorphism `φ` into a
field extends: every element is a fraction with a denominator that `φ` does not kill, and the
elements that `φ` does not kill are units. -/
structure Specialisation {K : Type*} [Field K] (φ : MvPolynomial (Fin 3) ℤ →+* K) (Λ : Type*)
    [CommRing Λ] where
  /-- The map from polynomials. -/
  incl : MvPolynomial (Fin 3) ℤ →+* Λ
  /-- The map to the fractions. -/
  toFractions : Λ →+* F
  /-- The extension of `φ`. -/
  eval : Λ →+* K
  toFractions_incl : ∀ p, toFractions (incl p) = algebraMap _ F p
  eval_incl : ∀ p, eval (incl p) = φ p
  exists_eq : ∀ c, ∃ p q, φ q ≠ 0 ∧ c * incl q = incl p
  isUnit : ∀ c, eval c ≠ 0 → IsUnit c

variable {F}

/-- The local ring at the kernel of `φ` is such a ring. -/
theorem exists_specialisation {K : Type*} [Field K] (φ : MvPolynomial (Fin 3) ℤ →+* K) :
    ∃ (Λ : Type) (_ : CommRing Λ), Nonempty (Specialisation F φ Λ) := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let Λ := Localization.AtPrime (RingHom.ker φ)
  have hφ : ∀ q : (RingHom.ker φ).primeCompl, φ q ≠ 0 := fun q h =>
    q.2 (RingHom.mem_ker.2 h)
  have hF : ∀ q : (RingHom.ker φ).primeCompl,
      IsUnit (algebraMap (MvPolynomial (Fin 3) ℤ) F q) :=
    fun q => isUnit_iff_ne_zero.2 fun h => hφ q (by
      rw [(map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) F)).1 h,
        map_zero])
  refine ⟨Λ, inferInstance, ⟨{
    incl := algebraMap _ Λ
    toFractions := IsLocalization.lift hF
    eval := IsLocalization.lift (g := φ) fun q => isUnit_iff_ne_zero.2 (hφ q)
    toFractions_incl := IsLocalization.lift_eq _
    eval_incl := IsLocalization.lift_eq _
    exists_eq := fun c => ?_
    isUnit := fun c hc => ?_ }⟩⟩
  · obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (RingHom.ker φ).primeCompl c
    exact ⟨p, q, hφ q, h⟩
  · obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (RingHom.ker φ).primeCompl c
    have hp : φ p ≠ 0 := fun hp => hc (by
      have h' := congrArg (IsLocalization.lift (g := φ) fun q => isUnit_iff_ne_zero.2 (hφ q)) h
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, hp] at h'
      exact (mul_eq_zero.1 h').resolve_right (hφ q))
    exact isUnit_of_mul_isUnit_left (h ▸ IsLocalization.map_units Λ
      (⟨p, fun hm => hp (RingHom.mem_ker.1 hm)⟩ : (RingHom.ker φ).primeCompl) :
        IsUnit (c * algebraMap _ Λ (q : MvPolynomial (Fin 3) ℤ)))

namespace Specialisation

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 3) ℤ →+* K} {Λ : Type*} [CommRing Λ]
  (S : Specialisation F φ Λ)

/-- An element of the ring is a fraction in both fields. -/
theorem exists_frac (c : Λ) :
    ∃ p q, φ q ≠ 0 ∧ algebraMap (MvPolynomial (Fin 3) ℤ) F q ≠ 0 ∧
      S.toFractions c * algebraMap _ F q = algebraMap _ F p ∧ S.eval c * φ q = φ p := by
  obtain ⟨p, q, hq, hpq⟩ := S.exists_eq c
  refine ⟨p, q, hq, fun h => hq ?_, ?_, ?_⟩
  · rw [(map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) F)).1 h, map_zero]
  · have := congrArg S.toFractions hpq
    rwa [map_mul, S.toFractions_incl, S.toFractions_incl] at this
  · have := congrArg S.eval hpq
    rwa [map_mul, S.eval_incl, S.eval_incl] at this

omit [IsFractionRing (MvPolynomial (Fin 3) ℤ) F] in
/-- The scalar of a diagram is a unit of the ring; its images are the scalars in both fields. -/
theorem exists_unit_mul_self_eq [CharZero F] [CharZero K] (x : Fˣ) (y : Kˣ) (sΛ : Λˣ) {s : Fˣ}
    {r : Kˣ} (hsF : Units.map (S.toFractions : Λ →* F) sΛ = s)
    (hsK : Units.map (S.eval : Λ →* K) sΛ = r) (hs : Transcendental ℤ (s : F))
    (hr : Transcendental ℤ (r : K)) (μ : YoungDiagram) :
    ∃ a : Λˣ, aistonMortonElement x s μ ≠ 0 ∧
      aistonMortonElement x s μ * aistonMortonElement x s μ =
        S.toFractions a • aistonMortonElement x s μ ∧
      braidSkeinClass (y : K)⁻¹ ((r : K) - (r : K)⁻¹) _ (aistonMortonSum y r μ) *
          braidSkeinClass (y : K)⁻¹ ((r : K) - (r : K)⁻¹) _ (aistonMortonSum y r μ) =
        S.eval a • braidSkeinClass (y : K)⁻¹ ((r : K) - (r : K)⁻¹) _ (aistonMortonSum y r μ) := by
  obtain ⟨hadF, -⟩ := admissible_and_injective_eval₂ hs
  obtain ⟨hadK, -⟩ := admissible_and_injective_eval₂ hr
  have htΛ : Admissible (sΛ * sΛ) := fun j => S.isUnit _ (by
    rw [HeckeAlgebraB.ContentRep.map_qnum, map_mul, hsK]
    exact (hadK j).ne_zero)
  obtain ⟨a, -, hK, eF, eK⟩ := exists_mul_self_eq_lift x s y r
    (z := (s : F) - ((s⁻¹ : Fˣ) : F)) (w := (r : K) - ((r⁻¹ : Kˣ) : K))
    rfl rfl hs hr hadF hadK μ rfl
  rw [aistonMortonAt_self] at eF eK
  have ea : S.toFractions (UAdm.lift htΛ a) = UAdm.lift hadF a :=
    UAdm.map_lift S.toFractions htΛ hadF (by rw [← hsF, ← map_mul]; rfl) a
  have eb : S.eval (UAdm.lift htΛ a) = UAdm.lift hadK a :=
    UAdm.map_lift S.eval htΛ hadK (by rw [← hsK, ← map_mul]; rfl) a
  have hu : IsUnit (UAdm.lift htΛ a) := S.isUnit _ (by rw [eb]; exact hK)
  refine ⟨hu.unit, ?_, ?_, ?_⟩
  · rw [aistonMortonElement_eq_skeinClass]
    exact (exists_smul_mul_self x s rfl hs μ).1
  · rw [aistonMortonElement_eq_skeinClass, IsUnit.unit_spec, ea]
    exact eF
  · rw [IsUnit.unit_spec, eb]
    exact braidSkeinClass_mul_self_of_eq _ (Units.val_inv_eq_inv_val _).symm
      (by rw [Units.val_inv_eq_inv_val]) eK

end Specialisation

/-- Sizes of the cables that are constant on the cycles of a closed braid. -/
theorem exists_cableSizes {n p : ℕ} (π : Equiv.Perm (Fin n)) {b : Fin p → Fin n}
    (hb : ∀ j, ∃! c, π.SameCycle (b c) j) (l : Fin p → ℕ) :
    ∃ sz : Fin n → ℕ, (∀ c j, π.SameCycle (b c) j → sz j = l c) ∧ ∀ j, sz (π j) = sz j := by
  have h : ∀ c j, π.SameCycle (b c) j → (hb j).choose = c := fun c j h =>
    ((hb j).choose_spec.2 c h).symm
  refine ⟨fun j => l (hb j).choose, fun c j hc => congrArg l (h c j hc), fun j => congrArg l ?_⟩
  exact h _ _ (Equiv.Perm.sameCycle_apply_right.2 (hb j).choose_spec.1)

/-- **A satellite and its specialisation**: one element of the ring of coefficients gives the value
of the satellite and the value of the cable at the images of the parameters. -/
theorem exists_map_eq_satellite {Λ K G : Type*} [CommRing Λ] [Field K] [Field G] (f : Λ →+* G)
    (g : Λ →+* K) (xΛ vΛ sΛ : Λˣ) (hzΛ : IsUnit ((sΛ : Λ) - ↑sΛ⁻¹))
    (hvΛ : IsUnit (1 - (vΛ : Λ) ^ 2)) {x v s : Gˣ} (hxG : Units.map (f : Λ →* G) xΛ = x)
    (hvG : Units.map (f : Λ →* G) vΛ = v) (hsG : Units.map (f : Λ →* G) sΛ = s) {y u r : Kˣ}
    (hyK : Units.map (g : Λ →* K) xΛ = y) (huK : Units.map (g : Λ →* K) vΛ = u)
    (hrK : Units.map (g : Λ →* K) sΛ = r) (hz : IsUnit ((s : G) - ((s⁻¹ : Gˣ) : G)))
    (H : ClosedSkein (univ : Set ℂ) x v ((s : G) - ((s⁻¹ : Gˣ) : G)) →ₗ[G] G)
    (hH : ∀ L, H (ClosedSkein.mk x v _ L) = planeInvariant x v hz L) {p n : ℕ}
    {Γ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    {E : Fin p → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hE : IsTubularFamily Γ E)
    {w : List (Fin (n - 1) × Bool)} {b : Fin p → Fin n}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p}
    (h₀ : Braid.IsClosedBraidFrom w b L₀)
    (hΓ : Γ.IsotopicB (Braid.upright L₀ (Braid.IsClosedBraid.isBraided ⟨b, h₀⟩)))
    {M : ℕ} (sz : Fin n → ℕ) (hinv : ∀ a, sz (strandPerm w a) = sz a) (hM : ∑ a, sz a = M)
    (lam : Fin p → YoungDiagram) (hm : ∀ c, sz (b c) = (lam c).cells.card)
    (ho : ∀ c, cableOffset sz (Equiv.refl _) (b c) + (lam c).cells.card ≤ M) (a : Fin p → Λˣ) :
    ∃ cv : Λ,
      H (ClosedSkein.pushMap hE.isEmbeddingFamily x v _ fun c =>
          Annulus.closure x v _ (lam c).cells.card
            ((f (a c))⁻¹ • aistonMortonElement x s (lam c))) = f cv ∧
      g cv = skeinTrace y u r M
        ((List.ofFn fun c => SkeinAlgebra.shiftAlg _ _ (cableOffset sz (Equiv.refl _) (b c)) (ho c)
            ((g (a c))⁻¹ • braidSkeinClass (y : K)⁻¹ ((r : K) - (r : K)⁻¹) _
              (aistonMortonSum y r (lam c)))).prod *
          SkeinAlgebra.ofBraid _ _ (cableBraid sz hM w (Equiv.refl _))) := by
  have hv1 : (v : G) ^ 2 ≠ 1 := fun h => by
    have := hvΛ.map f
    rw [map_sub, map_one, map_pow, show f (vΛ : Λ) = v from congrArg Units.val hvG, h,
      sub_self] at this
    exact not_isUnit_zero this
  let T : MonoidAlgebra Λ (BraidGroup M) :=
    (List.ofFn fun c => MonoidAlgebra.mapDomainAlgHom Λ Λ
      (BraidGroup.shiftHom (cableOffset sz (Equiv.refl _) (b c)) (ho c))
      ((↑(a c)⁻¹ : Λ) • aistonMortonSum xΛ sΛ (lam c))).prod *
    MonoidAlgebra.single (cableBraid sz hM w (Equiv.refl _)) 1
  obtain ⟨cv, hcF, hcK⟩ := exists_map_eq_skeinTrace f g xΛ vΛ sΛ hzΛ hvΛ M T
  rw [hxG, hvG, hsG, mapRingHom_cableProd] at hcF
  rw [hyK, huK, hrK, mapRingHom_cableProd] at hcK
  simp only [mapRingHom_smul_eq, mapRingHom_aistonMortonSum, hxG, hsG, map_units_inv] at hcF
  simp only [mapRingHom_smul_eq, mapRingHom_aistonMortonSum, hyK, hrK, map_units_inv] at hcK
  refine ⟨cv, ?_, ?_⟩
  · have hcl : ∀ c, Annulus.closure x v ((s : G) - ((s⁻¹ : Gˣ) : G)) (lam c).cells.card
        ((f (a c))⁻¹ • aistonMortonElement x s (lam c)) =
        Annulus.closureLin x v _ _ ((f (a c))⁻¹ • aistonMortonSum x s (lam c)) :=
      fun c => by rw [map_smul, map_smul, aistonMortonElement, Annulus.closure_mk]
    simp only [hcl]
    refine (apply_satellite_eq_skeinTrace x v s hz (by rw [Units.val_inv_eq_inv_val]) hv1
      H hH hE h₀ hΓ sz hinv hM (fun c => (lam c).cells.card) hm _ ho).trans ?_
    rw [hcF, braidSkeinClass_cableProd]
  · rw [hcK, braidSkeinClass_cableProd]
    simp only [braidSkeinClass_smul]

/-- The theorem for `N = n + 1` and the Cartan datum of type `A_n`. -/
theorem exists_satellite_eq_linkValue_typeA (x v s : Fˣ)
    (hx : (x : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 0))
    (hv : (v : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 1))
    (hs : (s : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 2)) (n : ℕ)
    (hplane : ∀ hz : IsUnit ((s : F) - ((s⁻¹ : Fˣ) : F)),
      ∃ H : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F)) ≃ₗ[F] F,
        (∀ L, H (ClosedSkein.mk x v _ L) = planeInvariant x v hz L) ∧
        ∀ L, H (ClosedSkein.mk x v _ L) ∈ Subring.closure
          ({(x : F), ↑x⁻¹, (v : F), ↑v⁻¹, (s : F) - ((s⁻¹ : Fˣ) : F),
            ((s : F) - ((s⁻¹ : Fˣ) : F))⁻¹} : Set F)) :
    let t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let φ : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] RatFunc ℚ :=
      aeval ![(↑t⁻¹ : RatFunc ℚ), ↑(t ^ ((n + 1) * (n + 1)))⁻¹, ↑(t ^ (n + 1))]
    ∃ H : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F)) ≃ₗ[F] F,
      H (ClosedSkein.mk x v _ (ClosedLink.empty univ)) = 1 ∧
      (∀ L : ClosedLink univ, H (ClosedSkein.mk x v _ L) ∈ Subring.closure
        ({(x : F), ↑x⁻¹, (v : F), ↑v⁻¹, (s : F), ↑s⁻¹, ((s : F) - ((s⁻¹ : Fˣ) : F))⁻¹} : Set F)) ∧
      (∀ μ : YoungDiagram, aistonMortonElement x s μ ≠ 0 ∧
        (∃ p q : MvPolynomial (Fin 3) ℤ, φ p ≠ 0 ∧ φ q ≠ 0 ∧
          aistonMortonElement x s μ * aistonMortonElement x s μ =
            (algebraMap (MvPolynomial (Fin 3) ℤ) F p / algebraMap (MvPolynomial (Fin 3) ℤ) F q) •
              aistonMortonElement x s μ) ∧
        ∀ (α : F) (u : SkeinAlgebra F (↑x⁻¹ : F) ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card),
          aistonMortonElement x s μ * aistonMortonElement x s μ =
              α • aistonMortonElement x s μ →
            u ≠ 0 → u * u = u →
            (∀ a b, a * a = a → b * b = b → a * b = 0 → b * a = 0 → a + b = u → a = 0 ∨ b = 0) →
            u ∈ TwoSidedIdeal.span {aistonMortonElement x s μ} →
              Annulus.closure x v _ μ.cells.card u =
                Annulus.closure x v _ μ.cells.card (α⁻¹ • aistonMortonElement x s μ)) ∧
      ∀ (k : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k),
        (∃ E, IsTubularFamily L E) ∧
        ∀ f : Fin k → ℤ,
          (∀ (i : Fin k) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
            K.toFun 0 = L.toFun i → K.framing 0 = L.framing i → K.IsSelfLinkingNumber (f i)) →
          ∀ lam : Fin k → YoungDiagram, (∀ i, (lam i).colLen 0 ≤ n + 1) →
            (∃ y, QuantumInvariant.IsLinkValue (CartanDatum.typeA n) t ⟨L.toLink.toSphere, f⟩
              (fun i j => ((lam i).rowLen j : ℤ) - (lam i).rowLen ((j : ℕ) + 1)) y) ∧
            ∀ y, QuantumInvariant.IsLinkValue (CartanDatum.typeA n) t ⟨L.toLink.toSphere, f⟩
                (fun i j => ((lam i).rowLen j : ℤ) - (lam i).rowLen ((j : ℕ) + 1)) y →
              ∀ (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
                (hE : IsTubularFamily L E) (α : Fin k → F),
                (∀ i, α i ≠ 0 ∧
                  aistonMortonElement x s (lam i) * aistonMortonElement x s (lam i) =
                    α i • aistonMortonElement x s (lam i)) →
                ∃ p q : MvPolynomial (Fin 3) ℤ, φ q ≠ 0 ∧
                  H (ClosedSkein.pushMap hE.isEmbeddingFamily x v _ fun i =>
                      Annulus.closure x v _ (lam i).cells.card
                        ((α i)⁻¹ • aistonMortonElement x s (lam i))) *
                    algebraMap (MvPolynomial (Fin 3) ℤ) F q =
                      algebraMap (MvPolynomial (Fin 3) ℤ) F p ∧
                  φ p / φ q = y := by
  intro t φ
  -- the parameters on both sides
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) F
  have : CharZero F := charZero_of_injective_ringHom
    (f := algebraMap (MvPolynomial (Fin 3) ℤ) F) hinj
  have hsF : Transcendental ℤ (s : F) := by
    rw [hs]
    exact (transcendental_algebraMap_iff hinj).2 (transcendental_X ℤ 2)
  have ht : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (t : RatFunc ℚ) := by
    show @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) RatFunc.X
    rw [← RatFunc.algebraMap_X]
    exact transcendental_int_map_X (RatFunc.algebraMap_injective ℚ)
  obtain ⟨hpow, hne⟩ := transcendental_int_unit_pow ht
  -- the local ring
  obtain ⟨Λ, _, ⟨S⟩⟩ := exists_specialisation (F := F) φ.toRingHom
  have hgX : ∀ i, S.eval (S.incl (X i)) =
      ![(↑t⁻¹ : RatFunc ℚ), ↑(t ^ ((n + 1) * (n + 1)))⁻¹, ↑(t ^ (n + 1))] i := fun i =>
    (S.eval_incl (X i)).trans (aeval_X _ i)
  have hunit : ∀ i, IsUnit (S.incl (X i)) := fun i => S.isUnit _ (by
    rw [hgX]; fin_cases i <;> exact Units.ne_zero _)
  let xΛ : Λˣ := (hunit 0).unit
  let vΛ : Λˣ := (hunit 1).unit
  let sΛ : Λˣ := (hunit 2).unit
  have hxF : Units.map (S.toFractions : Λ →* F) xΛ = x :=
    Units.ext ((S.toFractions_incl _).trans hx.symm)
  have hvF : Units.map (S.toFractions : Λ →* F) vΛ = v :=
    Units.ext ((S.toFractions_incl _).trans hv.symm)
  have hsF' : Units.map (S.toFractions : Λ →* F) sΛ = s :=
    Units.ext ((S.toFractions_incl _).trans hs.symm)
  have hxK : Units.map (S.eval : Λ →* RatFunc ℚ) xΛ = QuantumInvariant.hX t := Units.ext (hgX 0)
  have hvK : Units.map (S.eval : Λ →* RatFunc ℚ) vΛ = QuantumInvariant.hV t n :=
    Units.ext ((hgX 1).trans (by rw [QuantumInvariant.hV, sq]; rfl))
  have hsK : Units.map (S.eval : Λ →* RatFunc ℚ) sΛ = QuantumInvariant.hS t n :=
    Units.ext (hgX 2)
  have hzΛ : IsUnit ((sΛ : Λ) - ↑sΛ⁻¹) := S.isUnit _ (by
    have e1 : S.eval (sΛ : Λ) = (t : RatFunc ℚ) ^ (n + 1) :=
      (hgX 2).trans (Units.val_pow_eq_pow_val _ _)
    rw [map_sub, map_units_inv S.eval sΛ, e1, sub_ne_zero]
    intro h
    refine hne ((n + 1) * 2) (by omega) ?_
    rw [pow_mul, pow_two]
    nth_rw 1 [h]
    exact inv_mul_cancel₀ (pow_ne_zero _ t.ne_zero))
  have hvΛ : IsUnit (1 - (vΛ : Λ) ^ 2) := S.isUnit _ (by
    have e1 : S.eval (vΛ : Λ) = ((t : RatFunc ℚ) ^ ((n + 1) * (n + 1)))⁻¹ :=
      (hgX 1).trans (by simp [Units.val_inv_eq_inv_val])
    rw [map_sub, map_one, map_pow, e1, inv_pow, ← pow_mul, sub_ne_zero]
    intro h
    exact hne ((n + 1) * (n + 1) * 2) (by positivity) (inv_eq_one.1 h.symm))
  choose a ha0 haF haK using fun μ =>
    S.exists_unit_mul_self_eq x (QuantumInvariant.hX t) sΛ hsF' hsK hsF
      (hpow (n + 1) (Nat.succ_pos n)) μ
  have hz : IsUnit ((s : F) - ((s⁻¹ : Fˣ) : F)) := by
    have := hzΛ.map S.toFractions
    rwa [map_sub, show S.toFractions (sΛ : Λ) = s from congrArg Units.val hsF',
      show S.toFractions ((sΛ⁻¹ : Λˣ) : Λ) = ((s⁻¹ : Fˣ) : F) by rw [← hsF', ← map_inv]; rfl]
      at this
  obtain ⟨H, hH, hHmem⟩ := hplane hz
  refine ⟨H, ?_, fun L => ?_, fun μ => ⟨ha0 μ, ?_, fun α u hα hu huu hprim hmem => ?_⟩, fun k Γ =>
    ⟨exists_isTubularFamily Γ, fun fr hfr lam hlam => ?_⟩⟩
  · rw [hH, planeInvariant_empty]
  · refine (Subring.closure_le.2 ?_) (hHmem L)
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Subring.subset_closure (by simp)
    · exact Subring.subset_closure (by simp)
    · exact Subring.subset_closure (by simp)
    · exact Subring.subset_closure (by simp)
    · exact sub_mem (Subring.subset_closure (by simp)) (Subring.subset_closure (by simp))
    · exact Subring.subset_closure (by simp)
  · obtain ⟨p, q, hq, hqF, h2, h1⟩ := S.exists_frac (a μ : Λ)
    refine ⟨p, q, ?_, hq, ?_⟩
    · show φ.toRingHom p ≠ 0
      rw [← h1]
      exact mul_ne_zero ((a μ).isUnit.map S.eval).ne_zero hq
    · rw [← h2, mul_div_cancel_right₀ _ hqF]
      exact haF μ
  · have hα0 : α ≠ 0 := by
      rw [smul_left_injective F (ha0 μ) (hα.symm.trans (haF μ))]
      exact ((a μ).isUnit.map S.toFractions).ne_zero
    refine map_eq_of_primitive_of_mem_span (Annulus.closure x v _ μ.cells.card)
      (Annulus.closure_mul_comm x v _) hα0 hα (fun y => ?_) hu huu hprim hmem
    rw [aistonMortonElement_eq_skeinClass, ← aistonMortonAt_self]
    exact exists_mul_mul_eq_smul x s rfl (admissible_and_injective_eval₂ hsF).1 μ rfl y
  · -- the invariant exists; its value
    have ht0 := QuantumInvariant.not_isOfFinOrder_of_transcendental t ht
    have hdom : ∀ c, (CartanDatum.typeA n).IsDominant
        fun j : Fin n => ((lam c).rowLen j : ℤ) - (lam c).rowLen ((j : ℕ) + 1) := fun c i => by
      have := (lam c).rowLen_anti i ((i : ℕ) + 1) (Nat.le_succ _)
      simp only
      omega
    refine ⟨QuantumInvariant.exists_isLinkValue _ t (CartanDatum.isFiniteType_typeA n) ht0 _ _ hdom,
      fun y hy E hE α hα => ?_⟩
    obtain ⟨-, r, w, e, hfc, d, ρ, col, hρ, hcol, w₀, hw₀, hyv⟩ := hy
    obtain ⟨b, L₀, h₀, he, hΓ⟩ := hfc.exists_isotopicB_upright (K := Γ) rfl
      fun c => hfr c (Γ.component c) rfl rfl
    obtain ⟨sz, hsz, hinv⟩ := exists_cableSizes _ h₀.1 fun c => (lam c).cells.card
    have hm : ∀ c, sz (b c) = (lam c).cells.card := fun c =>
      hsz c _ (Equiv.Perm.SameCycle.refl _ _)
    have hαa : ∀ c, α c = S.toFractions (a (lam c) : Λ) := fun c =>
      smul_left_injective F (ha0 (lam c)) ((hα c).2.symm.trans (haF (lam c)))
    obtain ⟨cv, hleft, hright⟩ := exists_map_eq_satellite S.toFractions S.eval xΛ vΛ sΛ hzΛ hvΛ
      hxF hvF hsF' hxK hvK hsK hz H.toLinearMap hH hE h₀ hΓ sz hinv rfl lam hm
      (fun c => hm c ▸ Braid.cableOffset_add_le rfl _ _) fun c => a (lam c)
    simp only [← hαa] at hleft
    have hy : y = S.eval cv := by
      rw [hright, hyv, ← QuantumInvariant.braidValue_eq_skeinTrace_aistonMorton t ht hρ hw₀ w lam
        hlam hcol b h₀.1 sz hsz rfl (fun c => S.eval (a (lam c) : Λ)) fun c => haK (lam c)]
      simp only [he]
    obtain ⟨p, q, hq, -, h2, h1⟩ := S.exists_frac cv
    refine ⟨p, q, hq, (congrArg (· * _) hleft).trans h2, ?_⟩
    show φ.toRingHom p / φ.toRingHom q = y
    rw [hy, ← h1, mul_div_cancel_right₀ _ hq]

end Assembly

end Homfly
