/-
Functions without zeros on the two sides of a level with a given quotient on it.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.ClassCount

/-!
# Two sides of a level

Let a function without zeros on the common level of two handlebodies be split, as a class of maps
to the circle, into a map of degree zero along the circles of the one side and one of degree zero
along those of the other.  Then it is the quotient of functions without zeros on the two
handlebodies, the first of them with the direction of the first map on the level.

## Main results

* `FarFloer.Cosmetic.exists_extensions_quotient`: the two functions.
-/

open scoped Manifold ContDiff Topology
open Set Function EulerVect FloerAnalysis.SpinClass
  FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g g' : ℕ}
  {w w' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Quotients on the level.**  A function `φ` without zeros on the level with the direction `u`
is the quotient of functions without zeros on the two sides when `u` differs from a map `v` of
degree zero on the circles of the one side by one of degree zero on those of the other; the first
function then has the direction `v` on the level. -/
theorem exists_extensions_quotient (F : LowerFlow w g) (G : LowerFlow w' g')
    (hlev : G.level = F.level) {a : Fin g → C(Circle, F.level)}
    {b : Fin g' → C(Circle, F.level)} (ha : ∀ i, Injective (a i)) (hb : ∀ j, Injective (b j))
    (har : ∀ i, range (Subtype.val ∘ a i) = F.circle i)
    (hbr : ∀ j, range (Subtype.val ∘ b j) = G.circle j) {z : M} (hz : z ∈ F.level)
    (hza : ∀ i, z ∉ F.circle i) (hzb : ∀ j, z ∉ G.circle j) {φ : M → ℂ}
    (hφ : ContinuousOn φ F.level) (hφ0 : ∀ p ∈ F.level, φ p ≠ 0) {u v : C(F.level, Circle)}
    (hu : ∀ p : F.level, φ p = ‖φ p‖ * u p) (hv : Bruschlinsky.cls v ∈ degreeKer a)
    (huv : Bruschlinsky.cls v - Bruschlinsky.cls u ∈ degreeKer b) :
    ∃ A B : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
      ContinuousOn B G.below ∧ (∀ p ∈ G.below, B p ≠ 0) ∧ (∀ p ∈ F.level, A p = φ p * B p) ∧
      ∀ p : F.level, A p = ‖A p‖ * v p := by
  obtain ⟨A₀, hA, hA0, hAe⟩ := F.exists_extension_of_degree ha har hz hza (mem_degreeKer.1 hv)
  let j : C(G.level, F.level) := ⟨fun p => ⟨p, hlev ▸ p.2⟩, by fun_prop⟩
  let b' : Fin g' → C(Circle, G.level) := fun i =>
    ⟨fun r => ⟨b i r, hlev.symm ▸ (b i r).2⟩, by fun_prop⟩
  rw [← Bruschlinsky.cls_div] at huv
  obtain ⟨B, hB, hB0, hBe⟩ := G.exists_extension_of_degree (a := b')
    (fun i r r' h => hb i (Subtype.ext (congrArg (fun x : G.level => (x : M)) h :)))
    (fun i => hbr i) (hlev.symm ▸ hz) hzb (u := (v / u).comp j)
    fun i => mem_degreeKer.1 huv i
  have : CompactSpace F.level := isCompact_iff_compactSpace.1 F.isClosed_level.isCompact
  obtain ⟨R, hR⟩ := ContinuousMap.exists_restrict_eq F.isClosed_level
    (⟨fun p => Real.log ‖φ p‖,
      hφ.domRestrict.norm.log fun p => norm_ne_zero_iff.2 (hφ0 p p.2)⟩ : C(F.level, ℝ))
  have hval : ∀ p : F.level, A₀ p * (Real.exp (R p) : ℂ) = (‖φ p‖ : ℂ) * v p := fun p => by
    have e : R p = Real.log ‖φ p‖ := DFunLike.congr_fun hR p
    rw [hAe p p.2, e, Real.exp_log (norm_pos_iff.2 (hφ0 p p.2)), mul_comm]
  refine ⟨fun p => A₀ p * (Real.exp (R p) : ℂ), B, hA.mul (by fun_prop),
    fun p hp => mul_ne_zero (hA0 p hp) (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)), hB, hB0,
    fun p hp => ?_, fun p => ?_⟩
  · rw [hBe p (hlev.symm ▸ hp)]
    refine (hval ⟨p, hp⟩).trans ?_
    conv_rhs => rw [hu ⟨p, hp⟩]
    rw [mul_assoc, ← Circle.coe_mul]
    congr 2
    show v ⟨p, hp⟩ = u ⟨p, hp⟩ * (v / u) ⟨p, hp⟩
    rw [ContinuousMap.div_apply, mul_div_cancel]
  · show A₀ p * (Real.exp (R p) : ℂ) = (‖A₀ p * (Real.exp (R p) : ℂ)‖ : ℂ) * v p
    rw [hval p, norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
