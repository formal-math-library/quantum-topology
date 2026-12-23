/-
A generator of highest degree that is a signed cycle represents the top class over the integers.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.Lemmas.FloerTheory.CorrectionTerm.ReductionModTwo
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.TopCorner

/-!
# The top class over the integers from one generator

Let a generator of highest degree represent the top class of two families of circles modulo two.  If
the signed counts of discs reduce to the counts modulo two and vanish from this
generator, then it represents a top class over the integers.

## Main definitions

* `FurtherProofs.ContactClass.discCount a b z o J`: the signed numbers of discs.

## Main results

* `FurtherProofs.ContactClass.eq_smul_single_of_cast`: cycles of the top degree are multiples.
* `FurtherProofs.ContactClass.isIntegralTopGenerator_single`: the generator.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open FloerTheory.CorrectionTerm (reduceTwo reduceTwo_apply exists_eq_two_smul)
open FarFloer.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Algebra

variable {G : Type*} [Finite G] {L : Set ℤ} {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2}

omit [Finite G] in
/-- The coefficients of the boundaries at a generator that no discs reach. -/
private theorem levelDifferential_apply_eq_zero [Finite G] {R : Type*} [CommRing R]
    {c : G → G → ℤ → R} (hs : IsSummable c L) {q : G × L}
    (h : ∀ p : G × L, c p.1 q.1 ((p.2 : ℤ) - q.2) = 0) (v : G × L →₀ R) :
    levelDifferential c L v q = 0 :=
  (levelMap_apply hs v q.1 q.2).trans (Finset.sum_eq_zero fun p _ => by simp only [h, mul_zero])

/-- Reduction modulo two commutes with the differentials. -/
theorem levelDifferential_reduceTwo (hs : IsSummable c L)
    (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n) (v : G × L →₀ ℤ) :
    levelDifferential c₂ L (reduceTwo _ v) = reduceTwo _ (levelDifferential c L v) := by
  have hs₂ : IsSummable c₂ L := fun x y i hi => (hs x y i hi).subset fun k hk => ⟨hk.1, fun h0 =>
    hk.2 (by rw [← hc, h0, Int.cast_zero])⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p r =>
    ext q
    have h : reduceTwo (G × L) (Finsupp.single p r) = Finsupp.single p (r : ZMod 2) := by
      simp [reduceTwo]
    rw [h, reduceTwo_apply]
    refine (levelMap_single_apply hs₂ p.1 p.2 _ q.1 q.2).trans ?_
    refine Eq.trans ?_ (congrArg Int.cast (levelMap_single_apply hs p.1 p.2 r q.1 q.2).symm)
    rw [Int.cast_mul, hc]

/-- **Cycles of the top degree are multiples** of a generator when this holds modulo two. -/
theorem eq_smul_single_of_cast (hs : IsSummable c L) (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n)
    {t : G × L} {P : G × L → Prop} (ht : P t)
    (hcyc : levelDifferential c L (Finsupp.single t 1) = 0)
    (h₂ : ∀ w : G × L →₀ ZMod 2, (∀ p ∈ w.support, P p) → levelDifferential c₂ L w = 0 →
      w = 0 ∨ w = Finsupp.single t 1)
    {v : G × L →₀ ℤ} (hv : ∀ p ∈ v.support, P p) (h0 : levelDifferential c L v = 0) :
    v = v t • Finsupp.single t 1 := by
  have key : ∀ (n : ℕ) (w : G × L →₀ ℤ), (∀ p ∈ w.support, P p) → levelDifferential c L w = 0 →
      w t = 0 → ∀ p, (2 : ℤ) ^ n ∣ w p := by
    intro n
    induction n with
    | zero => exact fun w _ _ _ p => by simp
    | succ n ih =>
      intro w hw h0 hwt p
      have hr : reduceTwo _ w = 0 := (h₂ _ (fun q hq => hw q (Finsupp.mem_support_iff.2 fun h =>
          Finsupp.mem_support_iff.1 hq (by rw [reduceTwo_apply, h, Int.cast_zero])))
        (by rw [levelDifferential_reduceTwo hs hc, h0, map_zero])).resolve_right fun h => by
          have := DFunLike.congr_fun h t
          rw [reduceTwo_apply, hwt, Finsupp.single_eq_same] at this
          simp at this
      obtain ⟨u, rfl⟩ := exists_eq_two_smul hr
      have hu : levelDifferential c L u = 0 := (smul_eq_zero.1 ((map_smul _ (2 : ℤ) u).symm.trans
        h0)).resolve_left two_ne_zero
      have hval : ∀ q, ((2 : ℤ) • u) q = 2 * u q := fun q => by simp
      rw [hval, pow_succ']
      refine mul_dvd_mul_left 2 (ih u (fun q hq => hw q ?_) hu ?_ p)
      · rw [Finsupp.mem_support_iff, hval]
        exact mul_ne_zero two_ne_zero (Finsupp.mem_support_iff.1 hq)
      · rw [hval] at hwt
        omega
  have h := fun p n => key n (v - v t • Finsupp.single t 1) (fun q hq => by
      by_cases hqt : q = t
      · exact hqt ▸ ht
      · refine hv q (Finsupp.mem_support_iff.2 fun h => Finsupp.mem_support_iff.1 hq ?_)
        simp [h, Finsupp.single_eq_of_ne hqt])
    (by rw [map_sub, map_smul, h0, hcyc, smul_zero, sub_zero]) (by simp) p
  refine sub_eq_zero.1 (Finsupp.ext fun p => ?_)
  exact Int.eq_zero_of_abs_lt_dvd (h p _) (by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_two_pow_self)

end Algebra

section Top

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- The signed numbers of discs between two generators. -/
abbrev discCount (a b : Fin d → Set S) (z : S)
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x y : ↥(torus a ∩ torus b)) : ℤ → ℤ :=
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk a b z J x.1 y.1
    fun φ O => o.diskSign (x := x) (y := y) J φ O

variable {o : CoherentOrientation 𝒥 (torus a) (torus b)}

/-- A signed count that is not zero comes from a class of index one. -/
private theorem exists_class_of_discCount {x y : ↥(torus a ∩ torus b)} {n : ℤ}
    (h : discCount a b z o J x y n ≠ 0) :
    0 ≤ n ∧ ∃ φ : WhitneyClass (torus a) (torus b) x.1 y.1, IsMaslovIndex a b φ 1 ∧
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ n := by
  unfold discCount AnalyticDiagram.integralHomology.count at h
  split_ifs at h with hn
  · exact absurd rfl h
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  split_ifs at hφ with hc
  · exact ⟨not_lt.1 hn, φ, (hc.1 1).2 rfl, (hc.2 n).2 rfl⟩
  · exact absurd rfl hφ

/-- **The top class over the integers from one generator** of highest degree that is a cycle. -/
theorem isIntegralTopGenerator_single [Finite ↥(torus a ∩ torus b)] {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
    (hJ : Published2.RegularPath.IsRegular a b B V g J)
    {x : ↥(torus a ∩ torus b)} (ht : ∀ y, IsTorsionGenerator a b z y)
    (htop : ∀ y : ↥(torus a ∩ torus b), ∃ (φ : WhitneyClass (torus a) (torus b) x.1 y.1) (μ : ℤ),
      IsMaslovIndex a b φ μ ∧ HasClassMultiplicity SymmetricProductSpace.mk a b z φ 0 ∧ 0 ≤ μ)
    (hcyc : ∀ (y : ↥(torus a ∩ torus b)) n, discCount a b z o J x y n = 0)
    (hmod : ∀ (x y : ↥(torus a ∩ torus b)) n, (discCount a b z o J x y n : ZMod 2) =
      levelCount SymmetricProductSpace.mk a b z J x.1 y.1 n)
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (h : IsTopGenerator a b z J θ) :
    IsIntegralTopGenerator a b z B o J (Finsupp.single (x, ⟨0, mem_Iic.2 le_rfl⟩) 1) := by
  obtain ⟨h₁, M, e, hM, hθ, -, hθb, hu, -⟩ := isTopGenerator_single ht htop (fun y n => by
    rw [← hmod, hcyc, Int.cast_zero]) h
  set c := discCount a b z o J
  set t : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) := (x, ⟨0, mem_Iic.2 le_rfl⟩)
  obtain rfl : M x = e := by simpa [t] using (hθ t (by simp)).2
  have hmax : ∀ y, M y ≤ M x := fun y => by
    obtain ⟨φ, μ, hμ, hn, h0⟩ := htop y
    have := hM x y (ht x) (ht y) φ μ 0 hμ hn
    omega
  have hdeg : ∀ y y' n, c y y' n ≠ 0 → M y - M y' = 1 - 2 * n := fun y y' n h =>
    let ⟨_, φ, hμ, hn⟩ := exists_class_of_discCount h
    hM y y' (ht y) (ht y') φ 1 n hμ hn
  have hs : IsSummable c (Iic 0) := fun y y' i _ => Set.Subsingleton.finite fun k hk k' hk' => by
    have := hdeg _ _ _ hk.2
    have := hdeg _ _ _ hk'.2
    omega
  have hs₂ : IsSummable (fun y y' : ↥(torus a ∩ torus b) =>
      levelCount SymmetricProductSpace.mk a b z J y.1 y'.1) (Iic 0) := fun y y' i hi =>
    (hs y y' i hi).subset fun k hk => ⟨hk.1, fun h0 => hk.2 ((hmod y y' _).symm.trans
      ((congrArg _ h0).trans Int.cast_zero))⟩
  -- no discs reach the highest degree
  have hreach : ∀ q : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)), M q.1 + 2 * (q.2 : ℤ) = M x →
      ∀ p : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)), c p.1 q.1 ((p.2 : ℤ) - q.2) = 0 := by
    intro q hq p
    by_contra h
    have h₁ := hdeg _ _ _ h
    have h₂ := hmax p.1
    have h₃ : (p.2 : ℤ) ≤ 0 := p.2.2
    omega
  have hrange : ∀ w : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2,
      IsHomogeneousTorsion a b z M (M x) w →
      w ∈ LinearMap.range (nonPositiveDifferential a b z J) → w = 0 := by
    rintro _ hw ⟨v, rfl⟩
    refine Finsupp.ext fun q => ?_
    by_contra hne
    exact hne (levelDifferential_apply_eq_zero hs₂ (fun p => (hmod _ _ _).symm.trans ((congrArg _
      (hreach q (hw q (Finsupp.mem_support_iff.2 hne)).2 p)).trans Int.cast_zero)) v)
  have h0 : signedNonPositiveDifferential a b z o J (Finsupp.single t 1) = 0 :=
    levelDifferential_single_of_forall_eq_zero _ _ _ _ fun p => hcyc p.1 _
  refine ⟨hJ, h₁, M, M x, hM, fun p hp => ?_, h0, fun k hk => ?_, fun v hv hv0 => ⟨v t, ?_⟩,
    fun e' v he hv _ => ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
    exact ⟨ht x, by simp [t]⟩
  · obtain ⟨v, hv⟩ := hk
    have := (DFunLike.congr_fun hv t).symm.trans
      (levelDifferential_apply_eq_zero hs (hreach t (by simp [t])) v)
    simpa using this
  · rw [← eq_smul_single_of_cast hs (c₂ := fun y y' => levelCount SymmetricProductSpace.mk a b z J
        y.1 y'.1) hmod (P := fun p => M p.1 + 2 * (p.2 : ℤ) = M x) (by simp [t]) h0
      (fun w hw hw0 => ?_) (fun p hp => (hv p hp).2) hv0, sub_self]
    · exact zero_mem _
    · have hw' : IsHomogeneousTorsion a b z M (M x) w := fun p hp => ⟨ht _, hw p hp⟩
      refine (hu w hw' hw0).imp (hrange w hw') fun h => sub_eq_zero.1 (hrange _ (fun p hp => ?_) h)
      refine ⟨ht _, ?_⟩
      by_cases hpt : p = t
      · simp [hpt, t]
      · exact hw p (by simpa [Finsupp.single_eq_of_ne hpt] using hp)
  · obtain rfl : v = 0 := Finsupp.ext fun p => by
      by_contra hne
      have h₁ := (hv p (Finsupp.mem_support_iff.2 hne)).2
      have h₂ := hmax p.1
      have h₃ : (p.2 : ℤ) ≤ 0 := p.2.2
      omega
    exact zero_mem _

end Top

end FurtherProofs.ContactClass

end
