/-
The boundary operator on a boundary of dimension zero squares to zero.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.PointOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualSquareKernel

/-!
# `Ω ∘ Ω = 0` on a boundary of points

The states with test coordinates are killed by the square of the boundary operator.  By induction
on the list of composite fields the collapses of an image of a collapse to one field, and the sum of
those to constants, kill these states, which separate them; taking the fields off one point
separates the constants.

## Main results

* `FurtherTheorems.BVBFVGluing.coeff_boundaryOperator_boundaryOperator_withTests_of_dim_zero`: on states
  with test coordinates.
* `FurtherTheorems.BVBFVGluing.boundaryOperator_boundaryOperator_of_dim_zero`: **the square is zero.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type} [Fintype ι]
  [DecidableEq ι] {V : Interaction n P.M ι}

variable (V) in
/-- The image of a collapse of `U` collapses to nothing up to the order `K`. -/
def NestedVanish (K : ℕ) (U : List ((boundaryFieldData W).variables ι).Point) : Prop :=
  (∀ g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing,
      IsWordSymmetric (boundaryFieldData W) g → ∀ i ≤ K, PowerSeries.coeff i
        (nestedValue (wordKernel V (boundaryFieldData W) P.boundaryOrientation K) U g) = 0) ∧
    ∀ y, ∀ i ≤ K, PowerSeries.coeff i
      (nestedConstant (wordKernel V (boundaryFieldData W) P.boundaryOrientation K)
        (pointConstant V (boundaryFieldData W) P.boundaryOrientation K) U y) = 0

variable (hn : n = 0) (hcme : V.SatisfiesCME)
  (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)

section Tests

variable {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)

include hn hcme hV hhidden hβ hβ0

/-- **`Ω` squares to zero on the state with test coordinates**, to every order. -/
theorem coeff_boundaryOperator_boundaryOperator_withTests_of_dim_zero (j : ℕ)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    PowerSeries.coeff j (boundaryOperator V (withTests W inA hp β) P.boundaryOrientation
      (boundaryOperator V (withTests W inA hp β) P.boundaryOrientation
        (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation)) l) = 0 := by
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  have := finite_of_dim_zero (N := P.N) hn
  have := Fintype.ofFinite P.N
  revert l
  set G := withTests W inA hp β
  set oN := P.boundaryOrientation
  set ψ := feynmanState V G P.orientation oN
  have hψ : ψ ∈ formalFunctionals (G.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  have hψ0 := killsZeros_of_mem_formalFunctionals hψ
  set a := constantCoefficient 1 2
  set b := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := testsDifferential W inA hp β ι
  set Ω := pointOperator G V oN j
  have hΩ : ∀ f, KillsZeros f → ∀ m, AgreeUpTo j (boundaryOperator V G oN f m) (Ω f m) :=
    fun f hf => agreeUpTo_boundaryOperator_of_dim_zero V oN hn hf j
  intro l
  -- `E ψ` is minus `Ω ψ` to the order
  have hmaster : ∀ m, AgreeUpTo j (boundaryOperator V G oN ψ m)
      (((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) m) := fun m i _ => by
    have h := coeff_master_withTests_add_derivation_eq_zero W (hp := hp) hcme hV hhidden hβ hβ0 i m
    simp only [masterOperator, Pi.add_apply, map_add] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, map_add, map_neg]
    linear_combination h
  have h₁ : AgreeUpTo j (boundaryOperator V G oN (boundaryOperator V G oN ψ) l)
      ((-a) * Ω (residualLaplacian G ψ) l + (-b) * Ω (derivation D ψ) l) := fun i hi => by
    rw [hΩ _ (KillsZeros.boundaryOperator V oN hn hψ0) l i hi,
      agreeUpTo_pointOperator V oN j hmaster l i hi, map_add, map_smul, map_smul]
    rfl
  have hE₁ : AgreeUpTo j (residualLaplacian G (Ω ψ) l)
      (residualLaplacian G ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l) :=
    agreeUpTo_residualLaplacian
      (fun m i hi => ((hΩ ψ hψ0 m i hi).symm.trans (hmaster m i hi))) l
  have hE₂ : AgreeUpTo j (derivation D (Ω ψ) l)
      (derivation D ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l) :=
    AgreeUpTo.derivation D (fun m i hi => ((hΩ ψ hψ0 m i hi).symm.trans (hmaster m i hi))) l
  have hpair : residualLaplacian G (derivation D ψ) l = -derivation D (residualLaplacian G ψ) l :=
    residualLaplacian_testsDifferential_feynmanState W hβ V l
  have hsq : SquaresToZero D StateRing := squaresToZero_testsDifferential W
  have hLap : Ω (residualLaplacian G ψ) l = -residualLaplacian G (Ω ψ) l :=
    eq_neg_of_add_eq_zero_left (pointOperator_residualLaplacian hψ l)
  have hDer : Ω (derivation D ψ) l = -derivation D (Ω ψ) l :=
    eq_neg_of_add_eq_zero_left (pointOperator_derivation hψ
      (isResidualField_testsDifferential W inA hp β) l)
  have hflat : a * residualLaplacian G ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l +
      b * derivation D ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l = 0 := by
    simp only [residualLaplacian_add, residualLaplacian_smul, derivation_add, derivation_smul,
      residualLaplacian_residualLaplacian hψ,
      derivation_derivation_eq_zero odd_neg_one hsq hψ, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination (-(a * b)) * hpair
  rw [h₁ j le_rfl, hLap, hDer, neg_mul_neg, neg_mul_neg, map_add, hE₁.mul_left a j le_rfl,
    hE₂.mul_left b j le_rfl, ← map_add, hflat, map_zero]

/-- If the proper sublists collapse to nothing, the collapses of a list to one field and the sum of
those to constants kill the states with test coordinates. -/
theorem coeff_nested_testsState {K : ℕ} [Fintype P.N]
    {U : List ((boundaryFieldData W).variables ι).Point}
    (ih : ∀ U' : List ((boundaryFieldData W).variables ι).Point, U'.Sublist U → U' ≠ U →
      NestedVanish W V K U')
    {L : List ((withTests W inA hp β).variables ι).Point}
    (hL : ∀ x ∈ L, CompositeIndex.block? x.1 = none) {i : ℕ} (hi : i ≤ K) :
    PowerSeries.coeff i
      (nestedValue (wordKernel V (boundaryFieldData W) P.boundaryOrientation K) U
          (testsState W V L) +
        (∑ y, nestedConstant (wordKernel V (boundaryFieldData W) P.boundaryOrientation K)
          (pointConstant V (boundaryFieldData W) P.boundaryOrientation K) U y) *
            testsState W V L []) = 0 := by
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  have hψ : feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation ∈
      formalFunctionals ((withTests W inA hp β).variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  let G := withTests W inA hp β
  let incl := boundaryInclusion (ι := ι) G G.eta
  let ψ := feynmanState V G P.orientation P.boundaryOrientation
  let κ := wordKernel V G P.boundaryOrientation K
  let C := pointConstant V G P.boundaryOrientation K
  let Φ : List (G.variables ι).Point → List (G.variables ι).Point → StateRing := fun S T =>
    nestedValue κ S (fun m => ψ (m ++ T)) + ∑ y, nestedConstant κ C S y * ψ (T.map (offPoint G y))
  have hpow : ∀ {f : StateRing}, (∀ i ≤ K, PowerSeries.coeff i f = 0) →
      (PowerSeries.X : StateRing) ^ (K + 1) ∣ f := fun h =>
    PowerSeries.X_pow_dvd_iff.2 fun i hi => h i (Nat.le_of_lt_succ hi)
  have hdvd := dvd_splitSum_append_sub (a := (PowerSeries.X : StateRing) ^ (K + 1))
    (A := U.map incl) (B := L) (Φ := Φ)
    (p := fun x : (G.variables ι).Point => CompositeIndex.block? x.1 = none) hL
    (fun S T hS => by
      obtain ⟨h₁, h₂⟩ := nested_eq_zero_of_residual (V := V) (oN := P.boundaryOrientation) (K := K)
        hS fun m => ψ (m ++ T)
      simp [Φ, κ, C, h₁, h₂])
    (fun S T hS hne => ?_)
  · have htop : (PowerSeries.X : StateRing) ^ (K + 1) ∣ splitSum Φ (U.map incl ++ L) :=
      hpow fun j hj => by
        rw [← coeff_boundaryOperator_boundaryOperator_of_dim_zero hn hψ hj]
        exact coeff_boundaryOperator_boundaryOperator_withTests_of_dim_zero W hn hcme hV hhidden
          hβ hβ0 j _
    have h := PowerSeries.X_pow_dvd_iff.1 ((dvd_sub_right htop).1 hdvd) i (Nat.lt_succ_of_le hi)
    have hoff : ∀ y, L.map (offPoint G y) = L := fun y =>
      (List.map_congr_left fun z hz => offPoint_of_block_eq_none y (hL z hz)).trans (List.map_id _)
    have e₁ := nestedValue_wordKernel_inclusion G (V := V) (oN := P.boundaryOrientation) (K := K) U
      fun m => ψ (m ++ L)
    have e₂ := nestedConstant_inclusion G (V := V) (oN := P.boundaryOrientation) (K := K) U
    simp only [Φ, κ, C, hoff, ← Finset.sum_mul] at h
    rw [e₁, Finset.sum_congr rfl fun y _ => e₂ y] at h
    exact h
  · obtain ⟨U', hU', rfl⟩ := List.sublist_map_iff.1 hS
    obtain ⟨h₁, h₂⟩ := ih U' hU' fun e => hne (e ▸ rfl)
    have e₁ := nestedValue_wordKernel_inclusion G (V := V) (oN := P.boundaryOrientation) (K := K)
      U' fun m => ψ (m ++ T)
    have e₂ := nestedConstant_inclusion G (V := V) (oN := P.boundaryOrientation) (K := K) U'
    refine dvd_add (hpow fun j hj => ?_)
      (Finset.dvd_sum fun y _ => dvd_mul_of_dvd_left (hpow fun j hj => ?_) _)
    · rw [show nestedValue κ (U'.map incl) (fun m => ψ (m ++ T)) = _ from e₁]
      exact h₁ _ (mem_formalFunctionals_inclusion_append G hψ T) (isWordSymmetric_inclusion_append G
        (isWordSymmetric_feynmanState V G hG.deg_le P.orientation P.boundaryOrientation) T) j hj
    · rw [show nestedConstant κ C (U'.map incl) y = _ from e₂ y]
      exact h₂ y j hj

end Tests

omit [Fintype ι] [DecidableEq ι] in
/-- The collapses of an image and a constant as a combination. -/
theorem exists_combination_nested (K : ℕ) (U : List ((boundaryFieldData W).variables ι).Point)
    (a : StateRing) :
    ∃ p : List (StateRing × List ((boundaryFieldData W).variables ι).Point),
      (∀ e ∈ p, e.2 = [] ∨ ∃ inA J q α, e.2 = [wordPoint inA J q α]) ∧
      ∀ g, nestedValue (wordKernel V (boundaryFieldData W) P.boundaryOrientation K) U g +
        a * g [] = listKernelValue p g := by
  let Q : List ((boundaryFieldData W).variables ι).Point → Prop :=
    fun m => m = [] ∨ ∃ inA J q α, m = [wordPoint inA J q α]
  have hκ : ∀ S, ∀ c ∈ wordKernel V (boundaryFieldData W) P.boundaryOrientation K S, Q c.2 :=
    fun S c hc => shape_of_mem_operatorKernel V (boundaryFieldData W) P.boundaryOrientation K
      (List.mem_filter.1 hc).1
  have hN : IsCombination Q fun g =>
      nestedValue (wordKernel V (boundaryFieldData W) P.boundaryOrientation K) U g := by
    simp only [nestedValue, splitSum]
    refine IsCombination.list_sum _ fun t _ =>
      (IsCombination.listKernelValue _ fun c hc => ?_).const_mul t.2.2
    rcases hκ _ c hc with h | ⟨inA, J, q, α, h⟩ <;> simp only [h]
    · exact ⟨[], by simp, fun g => by simp⟩
    · exact ⟨_, hκ _, fun g => rfl⟩
  exact hN.add ⟨[(a, [])], by simp [Q], fun g => by simp [listKernelValue]⟩

include hn hcme hV hhidden in
/-- **The image of a collapse collapses to nothing.** -/
theorem nestedVanish (K : ℕ) (U : List ((boundaryFieldData W).variables ι).Point) :
    NestedVanish W V K U := by
  have := finite_of_dim_zero (N := P.N) hn
  have := Fintype.ofFinite P.N
  set κ := wordKernel V (boundaryFieldData W) P.boundaryOrientation K with hκ
  set C := pointConstant V (boundaryFieldData W) P.boundaryOrientation K with hC
  have hpow : ∀ {f : StateRing}, (∀ i ≤ K, PowerSeries.coeff i f = 0) ↔
      (PowerSeries.X : StateRing) ^ (K + 1) ∣ f := by
    intro f
    rw [PowerSeries.X_pow_dvd_iff]
    exact ⟨fun h i hi => h i (Nat.le_of_lt_succ hi), fun h i hi => h i (Nat.lt_succ_of_le hi)⟩
  induction hlen : U.length using Nat.strong_induction_on generalizing U with
  | _ k ihk =>
  -- the collapses to one field and the sum of those to constants vanish together
  have hboth : ∀ U' : List ((boundaryFieldData W).variables ι).Point, U'.length = k →
      ∀ g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing,
        IsWordSymmetric (boundaryFieldData W) g → (PowerSeries.X : StateRing) ^ (K + 1) ∣
          nestedValue κ U' g + (∑ y, nestedConstant κ C U' y) * g [] := by
    intro U' hU' g hg hw
    obtain ⟨p, hp, hpv⟩ := exists_combination_nested W (V := V) K U' (∑ y, nestedConstant κ C U' y)
    have hkill : KillsTestsStates W V K p := fun T _ _ _ _ _ hβ hβ0 L hL j hj => by
      rw [← hpv]
      refine coeff_nested_testsState W hn hcme hV hhidden hβ hβ0 (fun U'' hU'' hne => ?_) hL hj
      exact ihk _ (hU' ▸ hU''.length_le.lt_of_ne fun e => hne (hU''.eq_of_length e)) U'' rfl
    refine hpow.1 fun i hi => ?_
    rw [hpv]
    exact coeff_listKernelValue_eq_zero_of_probes p hp
      (exists_constantProbe_residualSpace W hkill) (eq_zero_of_wordProbes_residualSpace W hkill)
      g hg hw hi
  have hsum : ∀ U' : List ((boundaryFieldData W).variables ι).Point, U'.length = k →
      (PowerSeries.X : StateRing) ^ (K + 1) ∣ ∑ y, nestedConstant κ C U' y := by
    intro U' hU'
    have h := hboth U' hU' one BVBFV.one_mem fun pre post inA u v a b q α => by
      simp [one]
    have hone : ∀ S, listKernelValue (κ S) one = 0 := fun S => by
      refine listKernelValue_eq_zero _ fun c hc => ?_
      obtain ⟨w, hw, -⟩ := exists_of_mem_wordKernel hc
      simp [hw, one]
    have hzero : nestedValue κ U' one = 0 := by
      refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
      refine listKernelValue_eq_zero _ fun c _ => ?_
      obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
      · rfl
      · exact hone _
      · rfl
    simpa [hzero, one] using h
  refine ⟨fun g hg hw => hpow.2 ((dvd_add_left (dvd_mul_of_dvd_left (hsum U hlen) _)).1
    (hboth U hlen g hg hw)), fun z => hpow.2 ?_⟩
  by_cases hz : z ∈ (boundaryFieldData W).aPart
  · have h := dvd_sub (hsum U hlen)
      (hsum (U.map (offPoint (boundaryFieldData W) z)) (by rw [List.length_map, hlen]))
    classical
    simp only [hκ, hC, nestedConstant_map_offPoint hn hz] at h
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single z] at h
    · simpa using h
    · intro y _ hy
      rw [if_neg hy, sub_self]
    · simp
  · rw [nestedConstant_eq_zero hn hz]
    exact dvd_zero _

include hn hcme hV hhidden in
/-- **The boundary operator of a boundary of dimension zero squares to zero** on the formal
functionals of composite boundary fields symmetric in their letters. -/
theorem boundaryOperator_boundaryOperator_of_dim_zero
    {F : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing)
    (hFw : IsWordSymmetric (boundaryFieldData W) F) :
    boundaryOperator V (boundaryFieldData W) P.boundaryOrientation
      (boundaryOperator V (boundaryFieldData W) P.boundaryOrientation F) = 0 := by
  have := finite_of_dim_zero (N := P.N) hn
  have := Fintype.ofFinite P.N
  funext l
  ext1 j
  rw [coeff_boundaryOperator_boundaryOperator_of_dim_zero hn hF le_rfl, splitSum, map_list_sum,
    List.map_map, Pi.zero_apply, map_zero]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h₁, h₂⟩ := nestedVanish W hn hcme hV hhidden j s.1
  have hg : (fun m => F (m ++ s.2.1)) ∈
      formalFunctionals ((boundaryFieldData W).variables ι) StateRing :=
    ⟨fun pre post i v v' => by simpa using hF.1 pre (post ++ s.2.1) i v v',
      fun pre post i a v => by simpa using hF.2.1 pre (post ++ s.2.1) i a v,
      fun pre post x y => by simpa using hF.2.2 pre (post ++ s.2.1) x y⟩
  have hgw : IsWordSymmetric (boundaryFieldData W) fun m => F (m ++ s.2.1) :=
    fun pre post inA u v a b q α => by simpa using hFw pre (post ++ s.2.1) inA u v a b q α
  have hpow : ∀ {f : StateRing}, (∀ i ≤ j, PowerSeries.coeff i f = 0) →
      (PowerSeries.X : StateRing) ^ (j + 1) ∣ f := fun h =>
    PowerSeries.X_pow_dvd_iff.2 fun i hi => h i (Nat.le_of_lt_succ hi)
  exact PowerSeries.X_pow_dvd_iff.1 (dvd_mul_of_dvd_right (dvd_add (hpow (h₁ _ hg hgw))
    (Finset.dvd_sum fun y _ => dvd_mul_of_dvd_left (hpow (h₂ y)) _)) _) j (Nat.lt_succ_self j)

end FurtherTheorems.BVBFVGluing

end
