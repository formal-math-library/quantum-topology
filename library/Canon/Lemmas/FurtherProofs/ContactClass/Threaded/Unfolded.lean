/-
Subsets that a page turn does not fold, and how they pass through a half twist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.TurningField
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Unfolded sets

Let `Γ` be a compact set, for instance a knot, on which the angle of an open book is `± exp (i φ)`
for a small phase `φ`.  The part with the sign `+` is unfolded if a turning field carries no point
of it to another one within a short time.  Then it can be pushed to one page.

A half twist along an arc of the part with the sign `-` gives this arc the other sign.  If the twist
takes place near the arc, the larger part is unfolded again, for a suitable turning field of the new
open book.

## Main definitions

* `ContactClass.positivePart B π φ Γ`: the points of `Γ` off `B` whose angle is `exp (i φ)`.
* `ContactClass.IsUnfolded v P`: the field `v` carries no point of `P` to another one.

## Main results

* `ContactClass.IsUnfolded.exists_nhds`: changes of the open book near an arc keep the positive part
  unfolded.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {B : Set M} {π : M → ℂ} {v : (x : M) → TangentSpace (𝓡 3) x} {φ : M → ℝ} {Γ c : Set M} {τ : ℝ}

/-- The points of `Γ` off `B` whose angle is `exp (i φ)`. -/
def positivePart (B : Set M) (π : M → ℂ) (φ : M → ℝ) (Γ : Set M) : Set M :=
  {q ∈ Γ | q ∉ B ∧ π q = Complex.exp (φ q * Complex.I)}

/-- The field `v` carries no point of the set `P` to another one in a time of at most one. -/
def IsUnfolded (v : (x : M) → TangentSpace (𝓡 3) x) (P : Set M) : Prop :=
  ∀ γ : ℝ → M, IsMIntegralCurve γ v → γ 0 ∈ P → ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ P → γ t = γ 0

/-- Small angles with one exponential are equal. -/
theorem eq_of_exp_mul_I_eq {a b : ℝ} (h : |a - b| < 2 * Real.pi)
    (he : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I)) : a = b := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hm' : a = b + m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa using this
  have hpi := Real.pi_pos
  have h1 : |(m : ℝ)| < 1 := by
    rw [hm', add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
    nlinarith
  have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simpa [h2] using hm'

/-- Exponentials of small angles are not opposite. -/
theorem exp_mul_I_ne_neg {a b : ℝ} (h : |a - b| < Real.pi) :
    Complex.exp (a * Complex.I) ≠ -Complex.exp (b * Complex.I) := by
  intro he
  have hpi := Real.pi_pos
  have h1 : Complex.exp (a * Complex.I) = Complex.exp ((b + Real.pi : ℝ) * Complex.I) := by
    rw [he, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h2 := abs_lt.1 h
  have h3 := eq_of_exp_mul_I_eq (abs_lt.2 ⟨by linarith, by linarith⟩) h1
  rw [h3, add_sub_cancel_left, abs_of_pos hpi] at h
  exact lt_irrefl _ h

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Unfolded sets pass through half twists.**  Let `c` be a part of the compact set `Γ` near which
the phase is constant, on the binding and where the angle is opposite to the phase.  If the open
book and its turning field are changed only near `c`, then the new positive part of `Γ` is unfolded
if the old one is. -/
theorem IsUnfolded.exists_nhds (hv : IsTurningField B π v) (hΓ : IsCompact Γ)
    (hφ : ContinuousOn φ Γ) (hφ1 : ∀ q ∈ Γ, |φ q| < 1 / 2)
    (hP : IsUnfolded v (positivePart B π φ Γ)) (hcΓ : c ⊆ Γ) (hτ : ∀ᶠ q in 𝓝ˢ c, q ∈ Γ → φ q = τ)
    (hcπ : ∀ q ∈ c, q ∈ B ∨ π q = -Complex.exp (τ * Complex.I)) :
    ∃ W : Set M, IsOpen W ∧ c ⊆ W ∧ ∀ (B' : Set M) (π' : M → ℂ)
      (v' : (x : M) → TangentSpace (𝓡 3) x), IsTurningField B' π' v' →
      (∀ x ∉ W, (x ∈ B' ↔ x ∈ B) ∧ π' x = π x ∧ v' x = v x) →
      IsUnfolded v' (positivePart B' π' φ Γ) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, hΘB, hΘπ⟩ := hv.exists_flow
  -- the points of other phases and their orbits
  let K : Set M := closure {q ∈ positivePart B π φ Γ | φ q ≠ τ}
  have hKΓ : K ⊆ Γ := closure_minimal (fun q hq => hq.1.1) hΓ.isClosed
  have hK : IsCompact K := hΓ.of_isClosed_subset isClosed_closure hKΓ
  let S : Set M := (fun p : ℝ × M => Θ p.1 p.2) '' (Icc (-(3 / 2)) (3 / 2) ×ˢ K)
  have hS : IsCompact S := (isCompact_Icc.prod hK).image hΘ.continuous
  have hKc : Disjoint K c := by
    rw [Set.disjoint_left]
    intro q hq hqc
    obtain ⟨U, hU, hcU, hUτ⟩ := eventually_nhdsSet_iff_exists.1 hτ
    obtain ⟨x, hxU, hx, hxτ⟩ := mem_closure_iff.1 hq U hU (hcU hqc)
    exact hxτ (hUτ x hxU hx.1)
  have hSc : Disjoint S c := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩ hqc
    by_cases hqB : q ∈ B
    · exact (Set.disjoint_left.1 hKc hq) (by simpa [hΘB t q hqB] using hqc)
    have hπq : π q = Complex.exp (φ q * Complex.I) := by
      have hne := mem_closure_iff_nhdsWithin_neBot.1 hq
      have h1 : Tendsto π (𝓝[{q ∈ positivePart B π φ Γ | φ q ≠ τ}] q) (𝓝 (π q)) :=
        (hv.contMDiffAt q hqB).continuousAt.continuousWithinAt
      have h2 : ContinuousWithinAt (fun x => Complex.exp (φ x * Complex.I))
          {q ∈ positivePart B π φ Γ | φ q ≠ τ} q :=
        Complex.continuous_exp.continuousAt.comp_continuousWithinAt
          (((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            (hφ q (hKΓ hq))).mul continuousWithinAt_const).mono fun x hx => hx.1.1)
      exact tendsto_nhds_unique_of_eventuallyEq h1 h2
        (eventually_of_mem self_mem_nhdsWithin fun x hx => hx.1.2.2)
    obtain ⟨hoff, hturn⟩ := hΘπ t q hqB
    have h1 := (hcπ _ hqc).resolve_left hoff
    have h2 := hφ1 q (hKΓ hq)
    have h3 := hφ1 _ (hcΓ hqc)
    rw [hτ.self_of_nhdsSet _ hqc (hcΓ hqc)] at h3
    refine exp_mul_I_ne_neg (a := t + φ q) (b := τ) ?_ ?_
    · have h4 := abs_lt.1 h2
      have h5 := abs_lt.1 h3
      have h6 := Real.pi_gt_three
      exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [← h1, hturn, hπq, ← Complex.exp_add, Complex.ofReal_add, add_mul]
  obtain ⟨U, hU, hcU, hUτ⟩ := eventually_nhdsSet_iff_exists.1 hτ
  refine ⟨Sᶜ ∩ U, hS.isClosed.isOpen_compl.inter hU,
    subset_inter (Set.disjoint_left.1 hSc.symm) hcU, fun B' π' v' hv' hW => ?_⟩
  obtain ⟨Θ', -, hΘ'0, -, -, hΘ'u, -, hΘ'π⟩ := hv'.exists_flow
  have huniq : ∀ δ : ℝ → M, IsMIntegralCurve δ v' → ∀ s, δ s = Θ' s (δ 0) := fun δ hδ s =>
    hΘ'u δ (-(|s| + 1)) (|s| + 1) ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩
      (hδ.isMIntegralCurveOn _) s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  -- orbits that start at another phase do not meet the change
  have key : ∀ δ : ℝ → M, IsMIntegralCurve δ v' → δ 0 ∈ positivePart B' π' φ Γ → φ (δ 0) ≠ τ →
      ∀ s ∈ Icc (-1 : ℝ) 1, δ s ∈ positivePart B' π' φ Γ → δ s = δ 0 := by
    intro δ hδ h0 h0τ s hs h1
    have hold : ∀ x ∉ Sᶜ ∩ U, x ∈ positivePart B' π' φ Γ → x ∈ positivePart B π φ Γ :=
      fun x hx hx' => ⟨hx'.1, fun h => hx'.2.1 ((hW x hx).1.2 h), (hW x hx).2.1 ▸ hx'.2.2⟩
    have h0' := hold _ (fun h => h0τ (hUτ _ h.2 h0.1)) h0
    have hS' : ∀ r ∈ Ioo (-(3 / 2) : ℝ) (3 / 2), Θ r (δ 0) ∈ S := fun r hr =>
      ⟨(r, δ 0), ⟨Ioo_subset_Icc_self hr, subset_closure ⟨h0', h0τ⟩⟩, rfl⟩
    have heq : ∀ r ∈ Ioo (-(3 / 2) : ℝ) (3 / 2), Θ r (δ 0) = δ r := fun r hr => by
      rw [huniq δ hδ r]
      refine (hΘ'u (fun r => Θ r (δ 0)) _ _ ⟨by norm_num, by norm_num⟩ (fun u hu => ?_) r
        hr).trans (by rw [hΘ0])
      refine ((hΘc (δ 0) u).hasMFDerivWithinAt).congr_mfderiv ?_
      rw [(hW _ fun h => h.1 (hS' u hu)).2.2]
    have hs' : s ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := hP (fun r => Θ r (δ 0)) (hΘc _) (by simpa [hΘ0] using h0') s hs
      (heq s hs' ▸ hold _ (fun h => h.1 (heq s hs' ▸ hS' s hs')) h1)
    simpa [hΘ0, heq s hs'] using h2
  intro γ hγ h0 t ht h1
  have hphase : φ (γ t) = t + φ (γ 0) := by
    have h2 := abs_lt.1 (hφ1 _ h0.1)
    have h3 := abs_lt.1 (hφ1 _ h1.1)
    refine eq_of_exp_mul_I_eq ?_ ?_
    · have h6 := Real.pi_gt_three
      exact abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [← h1.2.2, huniq γ hγ t, (hΘ'π t _ h0.2.1).2, h0.2.2, ← Complex.exp_add,
        Complex.ofReal_add, add_mul]
  rcases eq_or_ne (φ (γ 0)) τ with h2 | h2
  · rcases eq_or_ne t 0 with rfl | ht0
    · rfl
    have h3 := key (fun s => γ (s + t)) (hγ.comp_add t) (by simpa using h1)
      (by simpa [hphase, h2] using ht0) (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (by simpa using h0)
    simpa using h3.symm
  · exact key γ hγ h0 h2 t ht h1

end FurtherProofs.ContactClass
