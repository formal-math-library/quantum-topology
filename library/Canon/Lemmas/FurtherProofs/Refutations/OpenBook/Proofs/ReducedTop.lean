/-
A top class over the integers reduces to the top class modulo two.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TopLevels
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedTopCorner
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.TopStrips

/-!
# Reduction of the highest class

Let a cycle over the integers span the homology of its degree freely, with no homology in higher
degrees.  If the complex modulo two has a highest class too, then the reduction of the cycle
represents it.

## Main results

* `FurtherProofs.OpenBook.isTopCycle_reduceTwo`: the statement above.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower
  FurtherTheory.FloerNaturality
open FloerTheory.CorrectionTerm (reduceTwo reduceTwo_apply exists_eq_two_smul exists_reduceTwo_eq)
open FurtherProofs.ContactClass (levelDifferential_reduceTwo discCount)
open FurtherProofs.FloerNaturality (IsTopCycle.shift)
open FarFloer.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OpenBook

variable {G : Type*} {M : G → ℤ} {L : Set ℤ} {e e₂ : ℤ}

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite {c : G → G → ℤ → ℤ} (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (L : Set ℤ) (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- Half of a chain of one degree has this degree. -/
theorem mem_degreeChains_of_two_smul {k : ℤ} {v : G × L →₀ ℤ}
    (h : (2 : ℤ) • v ∈ degreeChains ℤ L M k) : v ∈ degreeChains ℤ L M k :=
  (Finsupp.mem_supported' ℤ v).2 fun p hp => by
    simpa using (Finsupp.mem_supported' ℤ _).1 h p hp

/-- **A top class over the integers reduces** to the top class modulo two. -/
theorem isTopCycle_reduceTwo [Finite G] [L.OrdConnected] {c : G → G → ℤ → ℤ}
    {c₂ : G → G → ℤ → ZMod 2} (H : IsGradedBy c M) (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n)
    (hcc : convolve c c = 0) {θ : G × L →₀ ℤ} (h : IsTopCycle c M L e θ)
    (hk : ∀ k : ℤ, k • θ ∈ LinearMap.range (levelDifferential c L) → k = 0)
    {θ₂ : G × L →₀ ZMod 2} (h₂ : IsTopCycle c₂ M L e₂ θ₂) :
    IsTopCycle c₂ M L e (reduceTwo _ θ) := by
  have hs : IsSummable c L := fun x y i _ => finite_of_finite H.finite _ x y i
  have hred := levelDifferential_reduceTwo hs hc
  have hsq : ∀ v, levelDifferential c L (levelDifferential c L v) = 0 := LinearMap.congr_fun
    (f := levelDifferential c L ∘ₗ levelDifferential c L) (g := 0) <| by
      refine (levelMap_comp H.eq_zero_of_neg H.eq_zero_of_neg hs hs ?_).trans ?_ <;> rw [hcc]
      · exact fun y y' i _ => (finite_empty (α := ℤ)).subset fun k hk => hk.2 rfl
      · exact Finsupp.lhom_ext fun p r => by simp [levelMap]
  have H₂ : IsGradedBy c₂ M := {
    eq_zero_of_neg := fun x y n hn => by rw [← hc, H.eq_zero_of_neg x y n hn, Int.cast_zero]
    degree_eq := fun x y n hne => H.degree_eq x y n fun h0 =>
      hne (by rw [← hc, h0, Int.cast_zero]) }
  have hdeg : ∀ {k v}, v ∈ degreeChains ℤ L M k → reduceTwo _ v ∈ degreeChains (ZMod 2) L M k :=
    fun {k v} hv => (Finsupp.mem_supported' _ _).2 fun p hp => by
      rw [reduceTwo_apply, (Finsupp.mem_supported' ℤ _).1 hv p hp, Int.cast_zero]
  have htwo : ∀ v : G × L →₀ ℤ, reduceTwo _ ((2 : ℤ) • v) = 0 := fun v => Finsupp.ext fun p => by
    rw [reduceTwo_apply, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
    exact mul_eq_zero_of_left (by decide) _
  have hcyc : reduceTwo _ θ ∈ degreeChains (ZMod 2) L M e ∧
      levelDifferential c₂ L (reduceTwo _ θ) = 0 :=
    ⟨hdeg h.mem_degreeChains, by rw [hred, h.differential_eq_zero, map_zero]⟩
  -- the reduction is no boundary
  have hno : reduceTwo _ θ ∉ LinearMap.range (levelDifferential c₂ L) := fun hr => by
    obtain ⟨u₂, hu₂, hur⟩ := exists_mem_degreeChains H₂ hcyc.1 hr
    obtain ⟨u, hu, rfl⟩ := exists_reduceTwo_eq _ u₂ hu₂
    obtain ⟨η, hη⟩ := exists_eq_two_smul (v := θ - levelDifferential c L u)
      (by rw [map_sub, ← hred, hur, sub_self])
    have hη0 : levelDifferential c L η = 0 := by
      have : (2 : ℤ) • levelDifferential c L η = 0 := by
        rw [← map_smul, ← hη, map_sub, h.differential_eq_zero, hsq, sub_zero]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have hηe : η ∈ degreeChains ℤ L M e := mem_degreeChains_of_two_smul (hη ▸ sub_mem
      h.mem_degreeChains (by simpa using levelDifferential_mem_degreeChains H hu))
    obtain ⟨r, w, hw⟩ := h.exists_sub_mem_range η hηe hη0
    have := hk (1 - 2 * r) ⟨u + (2 : ℤ) • w, by
      rw [map_add, map_smul, hw, smul_sub, ← hη, sub_smul, one_smul, mul_smul]
      abel⟩
    omega
  -- the classes of higher degrees
  have habove : ∀ k, e < k → ∀ v ∈ degreeChains (ZMod 2) L M k, levelDifferential c₂ L v = 0 →
      v ∈ LinearMap.range (levelDifferential c₂ L) := by
    intro k hek v hv hv0
    obtain ⟨w, hw, rfl⟩ := exists_reduceTwo_eq _ v hv
    obtain ⟨ζ, hζ⟩ := exists_eq_two_smul ((hred w).symm.trans hv0)
    have hζ0 : levelDifferential c L ζ = 0 := by
      have : (2 : ℤ) • levelDifferential c L ζ = 0 := by rw [← map_smul, ← hζ, hsq]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have hζe : ζ ∈ degreeChains ℤ L M (k - 1) :=
      mem_degreeChains_of_two_smul (hζ ▸ levelDifferential_mem_degreeChains H hw)
    obtain ⟨x, hx, hxζ⟩ : ∃ x ∈ degreeChains ℤ L M (k - 1 + 1), levelDifferential c L x = ζ := by
      refine exists_mem_degreeChains H hζe ?_
      rcases (Int.le_sub_one_of_lt hek).eq_or_lt with rfl | hlt
      · obtain ⟨r, x, hx⟩ := h.exists_sub_mem_range ζ hζe hζ0
        have := hk (2 * r) ⟨w - (2 : ℤ) • x, by
          rw [map_sub, map_smul, hx, hζ, mul_smul]
          module⟩
        obtain rfl : r = 0 := by omega
        exact ⟨x, by rw [hx, zero_smul, sub_zero]⟩
      · exact h.mem_range_of_lt _ hlt ζ hζe hζ0
    obtain ⟨y, hy⟩ := h.mem_range_of_lt k hek (w - (2 : ℤ) • x)
      (sub_mem hw (Submodule.smul_mem _ _ (by simpa using hx)))
      (by rw [map_sub, map_smul, hxζ, hζ, sub_self])
    exact ⟨reduceTwo _ y, by rw [hred, hy, map_sub, htwo, sub_zero]⟩
  obtain rfl : e₂ = e := by
    rcases lt_trichotomy e₂ e with hlt | rfl | hlt
    · exact absurd (h₂.mem_range_of_lt _ hlt _ hcyc.1 hcyc.2) hno
    · rfl
    · exact absurd (habove _ hlt _ h₂.mem_degreeChains h₂.differential_eq_zero) h₂.notMem_range
  refine ⟨hcyc.1, hcyc.2, hno, fun v hv hv0 => ?_, habove⟩
  obtain ⟨r, hr⟩ := h₂.exists_sub_mem_range v hv hv0
  obtain ⟨r', hr'⟩ := h₂.exists_sub_mem_range _ hcyc.1 hcyc.2
  obtain rfl : r' = 1 := by
    refine (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r' |>.resolve_left fun h0 => hno ?_
    rwa [h0, zero_smul, sub_zero] at hr'
  exact ⟨r, by
    convert sub_mem hr (Submodule.smul_mem _ r hr') using 1
    module⟩

section Top

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The top generator is the highest class** of the complex on the levels `i ≤ 0`, when all
generators are torsion. -/
theorem isTopGenerator_iff_of_torsion (ht : ∀ y, IsTorsionGenerator a b z y)
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2} :
    IsTopGenerator a b z J θ ↔ (∀ y y', AreInOneSpinClass a b z y y') ∧
      ∃ (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ), IsTorsionDegree a b z M ∧
        IsTopCycle (fun x y : ↥(torus a ∩ torus b) =>
          levelCount SymmetricProductSpace.mk a b z J x.1 y.1) M (Iic 0) e θ := by
  have h0 : ∀ {M : ↥(torus a ∩ torus b) → ℤ} {e : ℤ}
      {v : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2},
      IsHomogeneousTorsion a b z M e v ↔ v ∈ degreeChains (ZMod 2) (Iic 0) M e := fun {M e v} =>
    ⟨fun h p hp => (h p hp).2, fun h p hp => ⟨ht _, h hp⟩⟩
  refine and_congr ⟨fun h y y' => h y y' (ht y) (ht y'), fun h y y' _ _ => h y y'⟩
    (exists₂_congr fun M e => and_congr_right fun hM => ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ =>
      ⟨h0.1 h₁, h₂, h₃, fun v hv hv0 => (h₄ v (h0.2 hv) hv0).elim
        (fun h => ⟨0, by rwa [zero_smul, sub_zero]⟩) fun h => ⟨1, by rwa [one_smul]⟩,
        fun k hk v hv => h₅ k v hk (h0.2 hv)⟩, fun h => ⟨h0.2 h.1, h.2, h.3, fun v hv hv0 => ?_,
          fun k v hk hv => h.5 k hk v (h0.1 hv)⟩⟩)
  obtain ⟨r, hr⟩ := h.4 v (h0.1 hv) hv0
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
  · exact .inl (by rwa [zero_smul, sub_zero] at hr)
  · exact .inr (by rwa [one_smul] at hr)

/-- **A top generator over the integers reduces** to the top generator modulo two, when all
generators are torsion and the signed counts of discs, which square to zero, reduce to the counts
modulo two. -/
theorem isTopGenerator_reduceTwo [Finite ↥(torus a ∩ torus b)] {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
    (ht : ∀ y, IsTorsionGenerator a b z y)
    (hmod : ∀ (x y : ↥(torus a ∩ torus b)) n, (discCount a b z o J x y n : ZMod 2) =
      levelCount SymmetricProductSpace.mk a b z J x.1 y.1 n)
    (hsq : convolve (discCount a b z o J) (discCount a b z o J) = 0)
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ} (hθ : IsIntegralTopGenerator a b z B o J θ)
    {θ₂ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (h₂ : IsTopGenerator a b z J θ₂) :
    IsTopGenerator a b z J (reduceTwo _ θ) := by
  obtain ⟨-, -, M, e, hM, h₁, h0, hk, hgen, hhigh⟩ := hθ
  obtain ⟨hone, M₂, e₂, hM₂, h₂⟩ := (isTopGenerator_iff_of_torsion ht).1 h₂
  have hdeg : ∀ {e v}, v ∈ degreeChains ℤ (Iic 0) M e → IsHomogeneousTorsionChain a b z M e v :=
    fun hv p hp => ⟨ht _, hv hp⟩
  have H : IsGradedBy (discCount a b z o J) M := {
    eq_zero_of_neg := fun x y n hn => if_pos hn
    degree_eq := fun x y n hne => by
      unfold discCount AnalyticDiagram.integralHomology.count at hne
      split_ifs at hne with hn
      · exact absurd rfl hne
      obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
      split_ifs at hφ with hc
      · have := hM x y (ht x) (ht y) φ 1 n ((hc.1 1).2 rfl) ((hc.2 n).2 rfl)
        omega
      · exact absurd rfl hφ }
  obtain ⟨a, ha⟩ : ∃ a, ∀ x, M x = M₂ x + a := by
    rcases isEmpty_or_nonempty ↥(torus a ∩ torus b) with h | ⟨⟨x⟩⟩
    · exact ⟨0, fun x => h.elim x⟩
    · refine ⟨M x - M₂ x, fun y => ?_⟩
      obtain ⟨φ, μ, n, hμ, hn⟩ := hone x y
      have := hM x y (ht x) (ht y) φ μ n hμ hn
      have := hM₂ x y (ht x) (ht y) φ μ n hμ hn
      omega
  refine (isTopGenerator_iff_of_torsion ht).2 ⟨hone, M, e, hM,
    isTopCycle_reduceTwo H hmod hsq ⟨fun p hp => (h₁ p hp).2, h0,
      fun h => one_ne_zero (hk 1 (by rwa [one_smul])), fun v hv => hgen v (hdeg hv),
      fun k hek v hv => hhigh k v hek (hdeg hv)⟩ hk (IsTopCycle.shift h₂ ha)⟩

end Top

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
