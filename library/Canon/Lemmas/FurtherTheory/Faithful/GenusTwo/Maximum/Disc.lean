/-
Discs in homogeneous coordinates around the reducible classes of the moduli space of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Kink
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveTwist

/-!
# Discs around the reducible classes

The absolute value of a homogeneous polynomial at the centre of a disc is at most its maximum on the
boundary.  So its product with the exponential of a multiple of `Tip.kink` has no maximum at a
class around which there are discs whose boundaries are longer than the growth of `Tip.kink` allows.
If there are such discs around the reducible classes off the zeros of one of the coordinates, there
are such discs around all reducible classes: a twist moves a class off these zeros.

## Main definitions and results

* `FurtherTheory.Faithful.HasDisc`
* `FurtherTheory.Faithful.hasDisc_of_projectiveFrame`
-/

open FlatConnection QuantumRep.SUn Filter Topology Matrix
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

namespace Tip

/-- A twist multiplies the members of the quadruple of a representation by signs. -/
theorem exists_quad_eq_smul_of_isTwist {χ : Fin 2 × Fin 2 → ZMod 2} {ρ ρ' : Rep}
    (h : ∀ x, ρ'.1 (some x) = (specialUnitaryCentre 2 (χ x)).1 * ρ.1 (some x)) (x : Fin 2 × Fin 2) :
    ∃ e : ℝ, ‖e‖ = 1 ∧ quad ρ' x = e • quad ρ x := by
  have h1 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h1 (χ x) with h0 | h0
  · refine ⟨1, norm_one, Quaternion.toMatrix_injective ?_⟩
    rw [one_smul, quad, quad, toMatrix_quat, toMatrix_quat, h, h0, Submonoid.coe_mul,
      specialUnitaryCentre_two_zero, one_mul]
  · refine ⟨-1, by simp, Quaternion.toMatrix_injective ?_⟩
    rw [neg_one_smul, map_neg, quad, quad, toMatrix_quat, toMatrix_quat, h, h0, Submonoid.coe_mul,
      specialUnitaryCentre_two_one, neg_one_mul]

/-- The twists do not change `Tip.kink`. -/
theorem kink_eq_of_isTwist {χ : Fin 2 × Fin 2 → ZMod 2} {m m' : SpecialUnitaryModuli 2 2 0}
    (h : QuantumModuli.IsTwist χ m m') : kink m' = kink m := by
  obtain ⟨ρ, ρ', rfl, rfl, hχ⟩ := h
  choose e he h1 using exists_quad_eq_smul_of_isTwist hχ
  simp only [kink_mk, quadKink, PiLp.norm_eq_of_L2, commutators, imaginaryParts, h1,
    smul_mul_smul_comm, mul_comm (e _) (e _), Quaternion.star_smul, ← smul_sub, norm_smul, norm_mul,
    he, one_mul]

end Tip

variable {Q : QuantumModuli 2 2 0}

/-- Around the point `p₀` there are discs in the homogeneous coordinates `f`, with boundaries that
are longer than the growth of `Tip.kink` allows. -/
def HasDisc (Q : QuantumModuli 2 2 0) (f : Q.Total → Fin 4 → ℂ) (p₀ : Q.Total) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ v : Fin 4 → ℂ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s : ℂ, ‖s‖ = r → ∀ (a : ℂ) p,
    f p₀ + s • v = a • f p →
      ‖a‖ < Real.exp (ζ * (Tip.kink (Q.proj p) - Tip.kink (Q.proj p₀)))

/-- Discs are discs in other coordinates. -/
theorem HasDisc.mulVec {f : Q.Total → Fin 4 → ℂ} {p₀ : Q.Total} (hf : HasDisc Q f p₀)
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : IsUnit A) : HasDisc Q (fun p => A *ᵥ f p) p₀ := by
  intro ζ hζ
  obtain ⟨v, hv⟩ := hf ζ hζ
  refine ⟨A *ᵥ v, hv.mono fun r hr s hs a p hp => hr s hs a p (mulVec_injective_iff_isUnit.2 hA ?_)⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul, hp]

/-- The lifts of the twists move discs to discs. -/
theorem HasDisc.of_twist {f : Q.Total → Fin 4 → ℂ} {χ : Fin 2 × Fin 2 → ZMod 2}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : IsUnit A)
    (h : ∀ p, f (Ψ.toHomeomorph p) = A *ᵥ f p) {p₀ : Q.Total}
    (hf : HasDisc Q f (Ψ.toHomeomorph p₀)) : HasDisc Q f p₀ := by
  intro ζ hζ
  obtain ⟨v, hv⟩ := hf ζ hζ
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 hA v
  refine ⟨w, hv.mono fun r hr s hs a p hp => ?_⟩
  have h1 := hr s hs a (Ψ.toHomeomorph p) (by
    rw [h, h, ← mulVec_smul, ← mulVec_add, hp, mulVec_smul])
  rwa [Tip.kink_eq_of_isTwist (Ψ.rel_proj p), Tip.kink_eq_of_isTwist (Ψ.rel_proj p₀)] at h1

variable {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

/-- Holomorphic sections are linear combinations of homogeneous coordinates. -/
theorem ProjectiveFrame.exists_matrix_of_continuous [Nonempty (IrrTotal Q)]
    (P : ProjectiveFrame Q h hh 4) {f : Q.Total → Fin 4 → ℂ} (hf : Continuous f)
    (hfs : ∀ i, (fun p : IrrTotal Q => f p.1 i) ∈ Q.verlindeFibre 1 h hh) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℂ, ∀ p, f p = A *ᵥ P.toFun p := by
  choose T hT hTf using fun i => P.exists_isHomogeneous rfl (hfs i)
  choose a ha using fun i => exists_eq_sum_of_isHomogeneous_one (hT i)
  refine ⟨Matrix.of a, congrFun (Continuous.ext_on (P.dense_irreducible rfl) hf
    (Continuous.matrix_mulVec continuous_const P.continuous_toFun) fun p hp => funext fun i => ?_)⟩
  exact (hTf i ⟨p, hp⟩).trans (ha i _)

/-- **Discs around all reducible classes**, from discs around those off the zeros of one of the
homogeneous coordinates. -/
theorem hasDisc_of_projectiveFrame [Nonempty (IrrTotal Q)]
    (hΨ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)))
    {P : ProjectiveFrame Q h hh 4} {j : Fin 4}
    (hP : ∀ p, Q.proj p ∉ irreducibleModuli 2 2 0 → P.toFun p j ≠ 0 → HasDisc Q P.toFun p)
    {f : Q.Total → Fin 4 → ℂ} (hf : Continuous f)
    (hfs : ∀ i, (fun p : IrrTotal Q => f p.1 i) ∈ Q.verlindeFibre 1 h hh) (hf0 : ∀ p, f p ≠ 0)
    {p : Q.Total} (hp : Q.proj p ∉ irreducibleModuli 2 2 0) : HasDisc Q f p := by
  choose A hA using fun χ => P.exists_twistMatrix rfl (hΨ χ).some
  obtain ⟨χ, hχ⟩ := P.exists_twist_ne_zero hA p j
  have h1 : Q.proj ((hΨ χ).some.toHomeomorph p) ∉ irreducibleModuli 2 2 0 := fun h1 => by
    obtain ⟨q, hq⟩ := (hΨ χ).some.restrict.surjective ⟨_, h1⟩
    have h2 := congrArg Subtype.val hq
    rw [(hΨ χ).some.restrict_apply] at h2
    exact hp ((hΨ χ).some.toHomeomorph.injective h2 ▸ q.2)
  obtain ⟨B, hB⟩ := P.exists_matrix_of_continuous hf hfs
  have hBu : IsUnit B := by
    refine mulVec_injective_iff_isUnit.1
      ((injective_iff_map_eq_zero B.mulVecLin).2 fun z hz => ?_)
    obtain ⟨a, q, rfl⟩ := P.exists_eq_smul rfl z
    rw [mulVecLin_apply, mulVec_smul, ← hB, smul_eq_zero] at hz
    rw [hz.resolve_right (hf0 q), zero_smul]
  rw [show f = fun p => B *ᵥ P.toFun p from funext hB]
  exact (HasDisc.of_twist (hΨ χ).some (P.isUnit_twistMatrix hA χ) (hA χ)
    (hP _ h1 (by rwa [hA]))).mulVec hBu

end FurtherTheory.Faithful
