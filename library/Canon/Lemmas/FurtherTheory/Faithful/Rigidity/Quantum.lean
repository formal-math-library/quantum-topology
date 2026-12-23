/-
The powers of the prequantum line bundle as holomorphic line bundles over the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coefficient
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.FirstOrder

/-!
# The powers of the prequantum line bundle

For every point `h` of Teichmüller space the `k`-th power of the prequantum line bundle is a
holomorphic line bundle over the irreducible locus of the moduli space.

## Main results

* `FurtherTheory.Faithful.exists_frame`: local holomorphic frames among the smooth sections;
* `FurtherTheory.Faithful.moduliLine`: the holomorphic line bundle.
-/

open Filter FlatConnection Function QuantumRep.SUn Disproofs Set
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- Every class of irreducible representations has points of the circle bundle over it. -/
theorem surjective_projIrr : Surjective Q.projIrr := fun m => by
  obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective m.1
  exact ⟨⟨p, hp ▸ m.2⟩, Subtype.ext hp⟩

/-- The set below an open set of the circle bundle is open. -/
theorem exists_projIrr_eq_mem_nhds {U : Set (IrrTotal Q)} (hU : IsOpen U) {p : IrrTotal Q}
    (hp : p ∈ U) : {x | ∃ q ∈ U, Q.projIrr q = x} ∈ 𝓝 (Q.projIrr p) := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨σ, hσp, hσ, hσπ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    Q.contMDiff_proj (Q.surjective_mfderiv_proj p)
  have hc : ContinuousAt σ (Q.projIrr p) := hσ.self_of_nhds.continuousAt
  have hU' : U ∈ 𝓝 (σ (Q.projIrr p)) := by
    rw [show σ (Q.projIrr p) = p from hσp]
    exact hU.mem_nhds hp
  filter_upwards [hc.eventually hU', hσπ] with x hx hx'
  exact ⟨σ x, hx, hx'⟩

/-- Near every class there is a smooth section without zeros that is holomorphic. -/
theorem exists_frame (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) (k : ℕ+)
    (m : irreducibleModuli g n d) : ∃ e ∈ Q.smoothSections k,
      ∀ᶠ p in (𝓝 m).comap Q.projIrr, e p ≠ 0 ∧ Q.IsHolomorphicAt h hh k e p := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨p₀, rfl⟩ := surjective_projIrr Q m
  obtain ⟨U, f, hU, hp₀, hf, hrot, hol⟩ := Q.exists_holomorphic_frame h hh p₀
  have hsat : ∀ p q : IrrTotal Q, Q.projIrr p = Q.projIrr q → p ∈ U → q ∈ U := fun p q hpq hp => by
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
    exact (hrot c p q hp hc).1
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 (moduliDim g n))
    (Q.projIrr p₀)).mem_iff.1 (exists_projIrr_eq_mem_nhds Q hU hp₀)
  have hρU : ∀ p, Q.projIrr p ∈ tsupport ρ → p ∈ U := fun p hp => by
    obtain ⟨q, hq, hqp⟩ := hρ hp
    exact hsat q p hqp hq
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  refine ⟨fun q => (ρ (Q.projIrr q) : ℂ) * f q ^ (k : ℕ), ⟨fun q => ?_, fun c p q hpq => ?_⟩, ?_⟩
  · by_cases hq : Q.projIrr q ∈ tsupport ρ
    · have h1 : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q => (ρ (Q.projIrr q) : ℂ)) q :=
        Complex.ofRealCLM.contMDiff.contMDiffAt.comp q (ρ.contMDiffAt.comp q (hπ q))
      have h2 : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q => f q ^ (k : ℕ)) q :=
        (contDiff_id.pow _).contMDiff.contMDiffAt.comp q (hf.contMDiffAt (hU.mem_nhds (hρU q hq)))
      exact contDiff_mul.contMDiff.contMDiffAt.comp q (h1.prodMk_space h2)
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hπ.continuous.continuousAt.eventually
        ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hq)] with x hx
      rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]
  · have h1 : Q.projIrr p = Q.projIrr q := Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨c, hpq⟩)
    change (ρ (Q.projIrr q) : ℂ) * f q ^ (k : ℕ) * (c : ℂ) ^ (k : ℕ) =
      (ρ (Q.projIrr p) : ℂ) * f p ^ (k : ℕ)
    by_cases hp : p ∈ U
    · rw [← (hrot c p q hp hpq).2, h1]
      ring
    · rw [← h1, image_eq_zero_of_notMem_tsupport fun h => hp (hρU p h), Complex.ofReal_zero,
        zero_mul, zero_mul, zero_mul]
  · refine eventually_comap.2 ?_
    filter_upwards [ρ.eventuallyEq_one.eventuallyEq_nhds] with x hx p hp
    subst hp
    have hpU : p ∈ U := hρU p (subset_tsupport _ (by simp [hx.self_of_nhds]))
    have h1 : (fun q => (ρ (Q.projIrr q) : ℂ) * f q ^ (k : ℕ)) =ᶠ[𝓝 p] f ^ (k : ℕ) := by
      filter_upwards [hπ.continuous.continuousAt.eventually hx] with q hq
      rw [hq, Pi.one_apply, Complex.ofReal_one, one_mul, Pi.pow_apply]
    refine ⟨fun h0 => pow_ne_zero _ (hol p hpU).1 (h1.self_of_nhds.symm.trans h0), ?_⟩
    exact (isHolomorphicSectionAt_congr h1).2 (isHolomorphicSectionAt_pow
      ((hf.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)) (hol p hpU).2 k).2

/-- The product of a smooth section with a smooth function on the irreducible locus is a smooth
section. -/
theorem complex_mul_mem_smoothSections {k : ℕ+} {f : irreducibleModuli g n d → ℂ}
    (hf : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) : (fun p => f (Q.projIrr p) * s p) ∈ Q.smoothSections k := by
  let := Q.charted
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  refine ⟨contDiff_mul.contMDiff.comp ((hf.comp hπ).prodMk_space hs.1), fun c p q hpq => ?_⟩
  have h1 : Q.projIrr p = Q.projIrr q := Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨c, hpq⟩)
  change f (Q.projIrr q) * s q * (c : ℂ) ^ (k : ℕ) = f (Q.projIrr p) * s p
  rw [← hs.2 c p q hpq, h1, mul_assoc]

/-- The `k`-th power of the prequantum line bundle with the holomorphic structure of the point `h`
of Teichmüller space. -/
def moduliLine (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) (k : ℕ+) :
    letI := Q.charted
    HolomorphicLine (𝓡 (moduliDim g n)) (Q.complexStructure h hh) (IrrTotal Q) :=
  letI := Q.charted
  { proj := Q.projIrr
    surjective_proj := surjective_projIrr Q
    sections := Q.smoothSections k
    IsHolomorphicAt := fun s x => ∀ p, Q.projIrr p = x → Q.IsHolomorphicAt h hh k s p
    mul_mem := fun hf _ hs => complex_mul_mem_smoothSections Q hf hs
    exists_frame := fun m => by
      have := Q.isManifold
      have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
      obtain ⟨e, he, hev⟩ := exists_frame Q h hh k m
      refine ⟨e, he, hev.mono fun p hp => hp.1, fun s hs => ?_⟩
      have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr :=
        Q.contMDiff_proj
      have hse : ∀ p q, Q.projIrr p = Q.projIrr q → s p * e q = s q * e p := fun p q hpq => by
        obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
        rw [← hs.2 c p q hc, ← he.2 c p q hc]
        ring
      obtain ⟨φ, hφ, hφs⟩ := exists_coefficient hπ Q.surjective_mfderiv_proj
        (surjective_projIrr Q) hs.1 he.1 hse (hev.mono fun p hp => hp.1)
      refine ⟨φ, hφ, hφs, ?_⟩
      filter_upwards [(eventually_comap.1 hφs).eventually_nhds, eventually_comap.1 hev]
        with x h1 h2
      have h3 : ∀ p, Q.projIrr p = x → (Q.IsHolomorphicAt h hh k s p ↔
          IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) φ x) := by
        rintro p rfl
        have h4 : s =ᶠ[𝓝 p] fun q => φ (Q.projIrr q) * e q :=
          (hπ.continuous.continuousAt.eventually h1).mono fun q hq => hq q rfl
        exact (isHolomorphicSectionAt_congr h4).trans (isHolomorphicSectionAt_mul_iff Q.θ k
          ((hπ p).mdifferentiableAt (by simp)) (Q.surjective_mfderiv_proj p) (hφ _)
          ((he.1 p).mdifferentiableAt (by simp)) (h2 p rfl).1 (h2 p rfl).2)
      obtain ⟨p, hp⟩ := surjective_projIrr Q x
      exact ⟨fun h => (h3 p hp).1 (h p hp), fun h q hq => (h3 q hq).2 h⟩ }

end FurtherTheory.Faithful

end
