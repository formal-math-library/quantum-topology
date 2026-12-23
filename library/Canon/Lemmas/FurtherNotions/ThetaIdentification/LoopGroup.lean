/-
The identification of theta functions with vacua is the pull back to the loop group.
-/
import Canon.Lemmas.FurtherNotions.ThetaIdentification

/-!
# Theta functions pulled back to the loop group

Pulled back to the products of loops, the line bundle over the moduli space is trivial: a number
`κ p w` compares the point `p` of its circle bundle with the image of the product `w` that glues the
bundle below `p`.  One family of these numbers serves all levels, and it is unique up to one factor.
An isomorphism of sections with vacua is an identification exactly when it takes the sections to
their pull backs, up to one number for the whole moduli space.

## Main definitions

* `FurtherNotions.ThetaIdentification.IsPullback`: the vacua are the pull backs of the sections.

## Main results

* `FurtherNotions.ThetaIdentification.exists_pullback`: the identifications are the multiples of the
  pull back.
* `FurtherNotions.ThetaIdentification.exists_eq_mul_of_pullback`: the numbers `κ p w` are unique up to
  one factor.
-/

noncomputable section

open scoped MatrixGroups
open FurtherTheory.Faithful FlatConnection LaszloRoute QuantumRep.SUn FurtherProofs.LaszloSection

namespace FurtherNotions.ThetaIdentification

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

/-- The isomorphism `e` takes every section `s` to `a` times its pull back: if the product `w` of
loops glues the bundle below `p`, the vacuum of `s` has at `w` the value `a * s p`, the point `p`
of the line bundle being measured by `κ p w`. -/
def IsPullback (κ : Q.Total → List (RootFactor N) → ℂ) (k : ℕ+)
    (e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)) (a : ℂ) : Prop :=
  ∀ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)),
    IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w →
      ∀ p : IrrTotal Q, Q.projIrr p = ρ.toModuli → ∀ s : Q.verlindeFibre k h hh,
        κ p.1 w ^ (k : ℕ) * vacuaForm hN k (mirrorMarking h) (e s) (loopOrbitVector hN k w) =
          a * s.1 p

/-- Two numbers with the same powers of two consecutive exponents are equal. -/
theorem eq_of_pow_eq_pow {x y : ℂ} {n : ℕ} (hy : y ≠ 0) (h1 : x ^ n = y ^ n)
    (h2 : x ^ (n + 1) = y ^ (n + 1)) : x = y := by
  rw [pow_succ, pow_succ, h1] at h2
  exact mul_left_cancel₀ (pow_ne_zero n hy) h2

variable (Q hN hh)

/-- **Theta functions pulled back to the loop group**, after Beauville and Laszlo: there are numbers
`κ p w`, the same for all levels, that turn with the point `p` of the fibre and measure it against
the product `w` of loops.  An isomorphism of the sections with the vacua is an identification
exactly when, up to one number, it takes every section to its pull back. -/
theorem exists_pullback : ∃ κ : Q.Total → List (RootFactor N) → ℂ,
    (∀ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)),
      IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w →
        ∀ p : IrrTotal Q, Q.projIrr p = ρ.toModuli →
          κ p.1 w ≠ 0 ∧ ∀ c : Circle, κ (c • p.1) w * c = κ p.1 w) ∧
    ∀ (k : ℕ+) (e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)),
      Q.IsThetaIdentification hN k h hh e ↔ ∃ a : ℂˣ, IsPullback κ k e a := by
  obtain ⟨W, κ, h0, hκ'⟩ := exists_comparisonFamily Q hN (h := fun _ : ℝ => h) (fun _ => hh)
    (fun _ _ _ => contDiff_const) 0
  have hκ := hκ'.isComparison (fun _ _ _ => contDiff_const) h0
  refine ⟨κ 0, fun ρ w hw p hp => ?_, fun k e => ⟨fun he => ?_, ?_⟩⟩
  · rw [holonomy_of_eq_value] at hw
    have hp' : Q.proj p.1 = Rep.toModuli ρ.1 := congrArg Subtype.val hp
    have hne := hκ.ne_zero ρ.1 w p.1 hw hp'
    refine ⟨hne, fun c => ?_⟩
    have hc : Q.proj (c • p.1) = Q.proj p.1 := ((Q.proj_eq_iff p.1 (c • p.1)).2 ⟨c, rfl⟩).symm
    obtain ⟨K, hK⟩ := exists_forall_vacuum_ne_zero Q.two_le_genus hN hh
    have key : ∀ m > K, (κ 0 (c • p.1) w * c) ^ m = κ 0 p.1 w ^ m := fun m hm => by
      obtain ⟨φ, hφ, h1⟩ := hK m hm ρ.1 w hw
      obtain ⟨F, hF, hFφ⟩ := hκ.exists_section ⟨m, by omega⟩ φ hφ
      have h2 : F p.1 = κ 0 p.1 w ^ m * φ (loopOrbitVector hN m w) := hFφ ρ.1 w p.1 hw hp'
      have h3 : F (c • p.1) = κ 0 (c • p.1) w ^ m * φ (loopOrbitVector hN m w) :=
        hFφ ρ.1 w (c • p.1) hw (hc.trans hp')
      have h4 : F (c • p.1) * (c : ℂ) ^ m = F p.1 :=
        hF.2.1.2 c p ⟨c • p.1, by rw [hc]; exact p.2⟩ rfl
      rw [h2, h3, mul_right_comm, ← mul_pow] at h4
      exact mul_right_cancel₀ h1 h4
    exact eq_of_pow_eq_pow hne (key (K + 1) K.lt_succ_self) (key (K + 1 + 1) (by omega))
  · obtain ⟨e₀, he₀, hs⟩ := hκ.exists_isThetaIdentification k
    obtain ⟨e₁, -, he₁⟩ := exists_forall_iff Q hN k hh
    obtain ⟨a, rfl⟩ := (he₁ e).1 he
    obtain ⟨b, rfl⟩ := (he₁ e₀).1 he₀
    refine ⟨a * b⁻¹, fun ρ w hw p hp s => ?_⟩
    rw [holonomy_of_eq_value] at hw
    rw [hs s ρ.1 w p hw (congrArg Subtype.val hp)]
    change _ * vacuaForm hN k _ ((a : ℂ) • e₁ s) _ =
      _ * (_ * vacuaForm hN k _ ((b : ℂ) • e₁ s) _)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Units.val_mul]
    have hb : ((b⁻¹ : ℂˣ) : ℂ) * b = 1 := b.inv_mul
    linear_combination (-(a : ℂ) * κ 0 p.1 w ^ (k : ℕ) *
      vacuaForm hN k (mirrorMarking h) (e₁ s) (loopOrbitVector hN k w)) * hb
  · rintro ⟨a, ha⟩ ρ w hw p hp s
    have h1 := ha ρ w hw p hp s
    rw [holonomy_of_eq_value] at hw
    have hne := hκ.ne_zero ρ.1 w p.1 hw (congrArg Subtype.val hp)
    change s.1 p = 0 ↔ vacuaForm hN k (mirrorMarking h) (e s) (loopOrbitVector hN k w) = 0
    rw [← mul_eq_zero_iff_left a.ne_zero, ← h1, mul_eq_zero_iff_left (pow_ne_zero _ hne)]

variable {Q hN hh}

/-- **The trivialisation of the pull back is unique** up to one factor: two families of numbers by
which the identifications of all levels are multiples of the pull back are proportional. -/
theorem exists_eq_mul_of_pullback {κ κ' : Q.Total → List (RootFactor N) → ℂ}
    (hκ : ∀ (k : ℕ+) (e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)),
      Q.IsThetaIdentification hN k h hh e → ∃ a : ℂˣ, IsPullback κ k e a)
    (hκ' : ∀ (k : ℕ+) (e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)),
      Q.IsThetaIdentification hN k h hh e → ∃ a : ℂˣ, IsPullback κ' k e a) :
    ∃ c : ℂˣ, ∀ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)),
      IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w →
        ∀ p : IrrTotal Q, Q.projIrr p = ρ.toModuli → κ' p.1 w = c * κ p.1 w := by
  obtain ⟨K, hK⟩ := exists_forall_vacuum_ne_zero Q.two_le_genus hN hh
  have key : ∀ m > K, ∃ b : ℂˣ, ∀ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)),
      IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w →
        ∀ p : IrrTotal Q, Q.projIrr p = ρ.toModuli →
          κ' p.1 w ^ m = b * κ p.1 w ^ m ∧ κ p.1 w ^ m ≠ 0 := fun m hm => by
    obtain ⟨e, he, -⟩ := exists_forall_iff Q hN ⟨m, by omega⟩ hh
    obtain ⟨a, ha⟩ := hκ _ e he
    obtain ⟨a', ha'⟩ := hκ' _ e he
    refine ⟨a' * a⁻¹, fun ρ w hw p hp => ?_⟩
    obtain ⟨φ, hφ, h1⟩ := hK m hm ρ.1 w (by rwa [holonomy_of_eq_value] at hw)
    obtain ⟨s, hs⟩ := e.surjective ⟨φ, hφ⟩
    have h2 : κ p.1 w ^ m * φ (loopOrbitVector hN m w) = a * s.1 p := by
      have := ha ρ w hw p hp s
      rwa [hs] at this
    have h3 : κ' p.1 w ^ m * φ (loopOrbitVector hN m w) = a' * s.1 p := by
      have := ha' ρ w hw p hp s
      rwa [hs] at this
    have h4 : s.1 p ≠ 0 := fun h4 => h1 (by
      have : vacuaForm hN _ (mirrorMarking h) (e s) (loopOrbitVector hN _ w) = 0 :=
        (he ρ w hw p hp s).1 h4
      rwa [hs] at this)
    refine ⟨mul_right_cancel₀ h1 ?_, fun h5 => ?_⟩
    · have h6 : ((a⁻¹ : ℂˣ) : ℂ) * a = 1 := a.inv_mul
      rw [h3, mul_assoc, h2, Units.val_mul]
      linear_combination (-(a' : ℂ) * s.1 p) * h6
    · rw [h5, zero_mul] at h2
      exact mul_ne_zero a.ne_zero h4 h2.symm
  obtain ⟨b, hb⟩ := key (K + 1) K.lt_succ_self
  obtain ⟨b', hb'⟩ := key (K + 1 + 1) (by omega)
  refine ⟨b' * b⁻¹, fun ρ w hw p hp => ?_⟩
  obtain ⟨h1, h0⟩ := hb ρ w hw p hp
  obtain ⟨h2, -⟩ := hb' ρ w hw p hp
  have h6 : ((b⁻¹ : ℂˣ) : ℂ) * b = 1 := b.inv_mul
  rw [pow_succ (κ' p.1 w) (K + 1), pow_succ (κ p.1 w) (K + 1), h1] at h2
  refine mul_left_cancel₀ (mul_ne_zero b.ne_zero h0) (h2.trans ?_)
  rw [Units.val_mul]
  linear_combination (-(b' : ℂ) * κ p.1 w ^ (K + 1) * κ p.1 w) * h6

end FurtherNotions.ThetaIdentification

end
