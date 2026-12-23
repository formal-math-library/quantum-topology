/-
Differential operators of order two on the values of vacua.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordDerivative

/-!
# Operators of order two on the values of vacua

Numbers that depend on the vacua of all levels are given by a differential operator when they are
the values, at the words of a chart, of an operator of order two with holomorphic coefficients that
do not depend on the level.  The derivatives along families of words that contain those of the chart
are of this form.

## Main definition

* `LaszloHitchin.HasOperatorNear`: the numbers given by an operator.

## Main results

* `LaszloHitchin.hasOperatorNear_dHol`, `LaszloHitchin.hasOperatorNear_dHol_dHol`: the derivatives
  along words.
-/

noncomputable section

open Filter Topology FurtherTheory.Faithful FlatConnection QuantumRep.SUn LaszloRoute
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g N : ℕ} {hN : 2 ≤ N} {T E E' : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))} {q₀ : T × E}

variable (hN h L q₀) in
/-- Near `q₀` the numbers `A K φ q`, for the vacua `φ` of all positive levels, are the values at the
words `L` of operators of order two with holomorphic coefficients, which do not depend on the level.
Their symbols are `S q`. -/
def HasOperatorNear (A : ∀ K : ℕ, Module.Dual ℂ (vacuumModule hN K) → T × E → ℂ)
    (S : T × E → (ℂ × E →ₗ[ℂ] ℂ) → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : T × E → (ι → (ℂ × E) × (ℂ × E)) × (ℂ × E)) (U : Set (T × E)),
    IsOpen U ∧ q₀ ∈ U ∧ IsFibrewiseHolomorphic U c ∧ ∀ q ∈ U,
      (∀ K φ, 0 < K → φ ∈ vacuaFibre hN K (mirrorMarking (h q.1)) →
        secondOrder (c q) (wordFunction hN L K φ) (1, q.2) = A K φ q) ∧
      ∀ β : ℂ × E →ₗ[ℂ] ℂ, β (1, q.2) = 0 → ∑ j, β ((c q).1 j).1 * β ((c q).1 j).2 = S q β

variable {A A' : ∀ K : ℕ, Module.Dual ℂ (vacuumModule hN K) → T × E → ℂ}
  {S S' : T × E → (ℂ × E →ₗ[ℂ] ℂ) → ℂ}

/-- Numbers and symbols that agree near the point. -/
theorem HasOperatorNear.congr (hA : HasOperatorNear hN h L q₀ A S) (hAA : ∀ᶠ q in 𝓝 q₀,
    ∀ K φ, 0 < K → φ ∈ vacuaFibre hN K (mirrorMarking (h q.1)) → A K φ q = A' K φ q)
    (hSS : ∀ᶠ q in 𝓝 q₀, ∀ β : ℂ × E →ₗ[ℂ] ℂ, β (1, q.2) = 0 → S q β = S' q β) :
    HasOperatorNear hN h L q₀ A' S' := by
  obtain ⟨ι, hι, c, U, hU, hq, hc, h1⟩ := hA
  obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 (hAA.and hSS)
  exact ⟨ι, hι, c, U ∩ V, hU.inter hVo, ⟨hq, hqV⟩, hc.mono Set.inter_subset_left, fun q hq =>
    ⟨fun K φ hK hφ => ((h1 q hq.1).1 K φ hK hφ).trans ((hV q hq.2).1 K φ hK hφ),
      fun β hβ => ((h1 q hq.1).2 β hβ).trans ((hV q hq.2).2 β hβ)⟩⟩

/-- The operator zero. -/
theorem HasOperatorNear.zero : HasOperatorNear hN h L q₀ (fun _ _ _ => 0) fun _ _ => 0 :=
  ⟨Empty, inferInstance, fun _ => 0, Set.univ, isOpen_univ, trivial,
    ⟨contDiffOn_const, fun _ _ => differentiableAt_const _⟩, fun q _ =>
      ⟨fun K φ _ _ => by simp [secondOrder, dHol, wirtinger], fun β _ => by simp⟩⟩

/-- Sums of operators. -/
theorem HasOperatorNear.add (hA : HasOperatorNear hN h L q₀ A S)
    (hA' : HasOperatorNear hN h L q₀ A' S') :
    HasOperatorNear hN h L q₀ (fun K φ q => A K φ q + A' K φ q) fun q β => S q β + S' q β := by
  obtain ⟨ι, hι, c, U, hU, hq, hc, h1⟩ := hA
  obtain ⟨ι', hι', c', U', hU', hq', hc', h1'⟩ := hA'
  refine ⟨ι ⊕ ι', inferInstance, fun q => (Sum.elim (c q).1 (c' q).1, (c q).2 + (c' q).2), U ∩ U',
    hU.inter hU', ⟨hq, hq'⟩, ⟨?_, fun q hq => ?_⟩, fun q hq => ⟨fun K φ hK hφ => ?_,
      fun β hβ => ?_⟩⟩
  · have h2 := hc.contDiffOn.mono (t := U ∩ U') Set.inter_subset_left
    have h3 := hc'.contDiffOn.mono (t := U ∩ U') Set.inter_subset_right
    refine (contDiffOn_pi.2 ?_).prodMk (h2.snd.add h3.snd)
    rintro (i | i)
    · exact contDiffOn_pi.1 h2.fst i
    · exact contDiffOn_pi.1 h3.fst i
  · have h2 := hc.differentiableAt q hq.1
    have h3 := hc'.differentiableAt q hq.2
    refine (differentiableAt_pi.2 ?_).prodMk (h2.snd.add h3.snd)
    rintro (i | i)
    · exact differentiableAt_pi.1 h2.fst i
    · exact differentiableAt_pi.1 h3.fst i
  · beta_reduce
    rw [← (h1 q hq.1).1 K φ hK hφ, ← (h1' q hq.2).1 K φ hK hφ, secondOrder, secondOrder,
      secondOrder, Fintype.sum_sum_type, dHol_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  · beta_reduce
    rw [← (h1 q hq.1).2 β hβ, ← (h1' q hq.2).2 β hβ, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]

/-- Products of operators with holomorphic functions. -/
theorem HasOperatorNear.mul (hA : HasOperatorNear hN h L q₀ A S) {f : T × E → ℂ} {V : Set (T × E)}
    (hV : V ∈ 𝓝 q₀) (hf : IsFibrewiseHolomorphic V f) :
    HasOperatorNear hN h L q₀ (fun K φ q => f q * A K φ q) fun q β => f q * S q β := by
  obtain ⟨ι, hι, c, U, hU, hq, hc, h1⟩ := hA
  obtain ⟨V', hV', hVo, hqV⟩ := mem_nhds_iff.1 hV
  refine ⟨ι, hι, fun q => (fun j => (f q • ((c q).1 j).1, ((c q).1 j).2), f q • (c q).2), U ∩ V',
    hU.inter hVo, ⟨hq, hqV⟩, ⟨?_, fun q hq => ?_⟩, fun q hq => ⟨fun K φ hK hφ => ?_,
      fun β hβ => ?_⟩⟩
  · have h2 := hc.contDiffOn.mono (t := U ∩ V') Set.inter_subset_left
    have h3 := hf.contDiffOn.mono (t := U ∩ V') (Set.inter_subset_right.trans hV')
    refine (contDiffOn_pi.2 fun i => ?_).prodMk (h3.smul h2.snd)
    have h4 := contDiffOn_pi.1 h2.fst i
    exact (h3.smul h4.fst).prodMk h4.snd
  · have h2 := hc.differentiableAt q hq.1
    have h3 := hf.differentiableAt q (hV' hq.2)
    refine (differentiableAt_pi.2 fun i => ?_).prodMk (h3.smul h2.snd)
    have h4 := differentiableAt_pi.1 h2.fst i
    exact (h3.smul h4.fst).prodMk h4.snd
  · beta_reduce
    rw [← (h1 q hq.1).1 K φ hK hφ, secondOrder, secondOrder, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => dHol_smul _ _ _ _)
      (dHol_smul _ _ _ _)
  · beta_reduce
    rw [← (h1 q hq.1).2 β hβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_assoc]

/-- Finite sums of operators. -/
theorem HasOperatorNear.sum {κ : Type*} (s : Finset κ)
    {A : κ → ∀ K : ℕ, Module.Dual ℂ (vacuumModule hN K) → T × E → ℂ}
    {S : κ → T × E → (ℂ × E →ₗ[ℂ] ℂ) → ℂ} (hA : ∀ i ∈ s, HasOperatorNear hN h L q₀ (A i) (S i)) :
    HasOperatorNear hN h L q₀ (fun K φ q => ∑ i ∈ s, A i K φ q) fun q β => ∑ i ∈ s, S i q β := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasOperatorNear.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

section Lift

variable [FiniteDimensional ℂ E] {Q : QuantumModuli g N 0} {hh : ∀ y, IsTeichmullerPoint (h y)}
  {W : Set T} {B : Set E} {L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E' → ℂ))}
  {U : Set (T × E')} {m : T → E → irreducibleModuli g N 0} {m' : T → E' → irreducibleModuli g N 0}
  {σ : T × E' → ℂ × E}

/-- A derivative of the coordinates of the words `L'`, at the words that are those of the chart. -/
def liftVelocity (σ : T × E' → ℂ × E) (ι : E →L[ℂ] E') (e : E') (q : T × E) : ℂ × E :=
  fderiv ℂ (fun x => σ (q.1, x)) (ι q.2) e

variable (hσ : IsWordLift hN h B L m U L' m' σ) (hC : IsWordChart Q h hh W B L m)
  {ι : E →L[ℂ] E'} (hW : q₀.1 ∈ W) (hB : q₀.2 ∈ B) (hU : (q₀.1, ι q₀.2) ∈ U)
  (hm : ∀ᶠ q in 𝓝 q₀, m q.1 q.2 = m' q.1 (ι q.2))
  (hv : ∀ K x, loopOrbitVector hN K (wordAt L' (ι x)) = loopOrbitVector hN K (wordAt L x))

include hσ hC hW hB hU hm hv

omit [FiniteDimensional ℂ E] in
/-- The words that are those of the chart have the coordinates of the chart. -/
theorem exists_isOpen_lift : ∃ V : Set (T × E), IsOpen V ∧ q₀ ∈ V ∧
    (∀ q ∈ V, (q.1, ι q.2) ∈ U ∧ σ (q.1, ι q.2) = (1, q.2)) := by
  have h1 : Continuous fun q : T × E => (q.1, ι q.2) := by fun_prop
  have h2 : ∀ᶠ q in 𝓝 q₀, (q.1, ι q.2) ∈ U := h1.continuousAt.eventually (hσ.isOpen.mem_nhds hU)
  have h3 : ∀ᶠ q in 𝓝 q₀, q.1 ∈ W ∧ q.2 ∈ B :=
    (continuousAt_fst.eventually (hC.isOpen_left.mem_nhds hW)).and
      (continuousAt_snd.eventually (hC.isOpen_right.mem_nhds hB))
  obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 (h2.and (h3.and hm))
  exact ⟨V, hVo, hqV, fun q hq => ⟨(hV q hq).1, hσ.eq_one_prod hC (hV q hq).1 (hV q hq).2.1.1
    (hV q hq).2.1.2 (hV q hq).2.2 fun K => hv K q.2⟩⟩

/-- **The first derivatives along words**, multiplied by `K + N`, are operators of order two, by
Euler's formula. -/
theorem hasOperatorNear_dHol (e : E') : HasOperatorNear hN h L q₀
    (fun K φ q => ((K : ℂ) + N) *
      dHol e (fun x => φ (loopOrbitVector hN K (wordAt L' x))) (ι q.2)) fun _ _ => 0 := by
  obtain ⟨V, hV, hqV, hVσ⟩ := exists_isOpen_lift hσ hC hW hB hU hm hv
  have hb : IsFibrewiseHolomorphic V (liftVelocity σ ι e) :=
    (hσ.isFibrewiseHolomorphic.fderiv_apply hσ.isOpen e).comp_clm ι fun q hq => (hVσ q hq).1
  refine ⟨Unit, inferInstance, fun q => (fun _ => ((1, q.2), liftVelocity σ ι e q),
    ((N : ℂ) + 1) • liftVelocity σ ι e q), V, hV, hqV, ⟨?_, fun q hq => ?_⟩, fun q hq =>
      ⟨fun K φ hK hφ => ?_, fun β hβ => by simp [hβ]⟩⟩
  · exact (contDiffOn_pi.2 fun _ => (contDiffOn_const.prodMk contDiffOn_snd).prodMk
      hb.contDiffOn).prodMk (hb.contDiffOn.const_smul ((N : ℂ) + 1))
  · have h1 := hb.differentiableAt q hq
    exact (differentiableAt_pi.2 fun _ => ((differentiableAt_const _).prodMk
      differentiableAt_id).prodMk h1).prodMk (h1.fun_const_smul _)
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have h1 := hσ.dHol_apply hC.differentiable (hVσ q hq).1 hφ e
    rw [(hVσ q hq).2] at h1
    have h2 := dHol_self_dHol (contDiffAt_wordFunction (hN := hN) (φ := φ) (z := (1, q.2))
      hC.differentiable one_ne_zero) (fun a w ha => wordFunction_smul ha w) (liftVelocity σ ι e q)
    refine Eq.trans ?_ (congrArg ((((k + 1 : ℕ) : ℂ) + N) * ·) h1.symm)
    change secondOrder _ _ _ = _ * dHol (liftVelocity σ ι e q) _ _
    rw [secondOrder, Fintype.sum_unique, dHol_smul, h2, smul_eq_mul]
    push_cast
    ring

/-- **The second derivatives along words** are operators of order two. -/
theorem hasOperatorNear_dHol_dHol (e e' : E') : HasOperatorNear hN h L q₀
    (fun K φ q => dHol e (dHol e' fun x => φ (loopOrbitVector hN K (wordAt L' x))) (ι q.2))
      fun q β => β (liftVelocity σ ι e q) * β (liftVelocity σ ι e' q) := by
  obtain ⟨V, hV, hqV, hVσ⟩ := exists_isOpen_lift hσ hC hW hB hU hm hv
  have hb : ∀ e, IsFibrewiseHolomorphic V (liftVelocity σ ι e) := fun e =>
    (hσ.isFibrewiseHolomorphic.fderiv_apply hσ.isOpen e).comp_clm ι fun q hq => (hVσ q hq).1
  have hb' := ((hσ.isFibrewiseHolomorphic.fderiv_apply hσ.isOpen e').fderiv_apply
    hσ.isOpen e).comp_clm ι fun q hq => (hVσ q hq).1
  refine ⟨Unit, inferInstance, fun q => (fun _ => (liftVelocity σ ι e q, liftVelocity σ ι e' q),
    fderiv ℂ (fun x => fderiv ℂ (fun x => σ (q.1, x)) x e') (ι q.2) e), V, hV, hqV,
      ⟨?_, fun q hq => ?_⟩, fun q hq => ⟨fun K φ hK hφ => ?_, fun β hβ => by simp⟩⟩
  · exact (contDiffOn_pi.2 fun _ => (hb e).contDiffOn.prodMk (hb e').contDiffOn).prodMk
      hb'.contDiffOn
  · exact (differentiableAt_pi.2 fun _ => ((hb e).differentiableAt q hq).prodMk
      ((hb e').differentiableAt q hq)).prodMk (hb'.differentiableAt q hq)
  · have h1 := hσ.dHol_dHol_apply hC.differentiable (hVσ q hq).1 hφ e e'
    rw [(hVσ q hq).2] at h1
    refine Eq.trans ?_ h1.symm
    rw [secondOrder, Fintype.sum_unique]
    rfl

end Lift

end LaszloHitchin

end
