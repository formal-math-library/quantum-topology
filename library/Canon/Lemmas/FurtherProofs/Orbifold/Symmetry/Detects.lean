/-
Slice terms which automorphisms keep and which detect one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideFull
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Composites
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Map
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Terms

/-!
# Symmetric slice terms which detect one-forms

Finitely many automorphisms of the bundle over a closed three-orbifold shall contain their
composites, up to gauge transformations.  The sum of a cylinder function over the automorphisms is
the function of a slice term, and the automorphisms keep it.  If no automorphism but the gauge
transformations keeps the class of an irreducible connection, then such sums detect the coclosed
one-forms at the connection: the cylinder function may vanish near the other connections which
correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_sum_carry`: sums over the
  automorphisms.
* `FurtherProofs.Orbifold.SliceDatum.exists_keeps_detectsAt`: countably many slice terms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory TopologicalSpace Filter
open InstantonFloer.Closed (CylinderData OrientedFrame)
open FarTopology.InstantonClosed (IsFlatPath curveTransport curveVariation loopVariation
  exists_covDeriv_eq_of_re_mul_eq_zero exists_gauge_of_re_transport_eq)
open FurtherProofs.InstantonKnot (exists_invariant_separating exists_seq_cylinderData formMap
  formMap_formMap formMap_one_apply re_conj_unit)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **A cylinder function** which sees a one-form at one connection and is zero near finitely many
connections in other classes. -/
private theorem exists_eval_detecting {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
    [T2Space X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
    {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T}
    {V : F.Trivialization e} (hV : V.IsWide) {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a)
    (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
    (hb : F.IsConnection b) (hd : F.covDivergence a b = 0) (hb0 : b ≠ 0) {ι : Type*} [Finite ι]
    {γ : ι → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hγ : ∀ k, F.IsConnection (γ k))
    (hγa : ∀ k, ¬F.IsGaugeEquivalent a (γ k)) :
    ∃ D : CylinderData U, deriv (fun s : ℝ => D.eval e (V.connection a + s • V.form b)) 0 ≠ 0 ∧
      ∃ ε > 0, ∀ k c, F.IsConnection c → (∀ x, ‖c x - γ k x‖ ≤ ε) →
        D.eval e (V.connection c) = 0 := by
  by_contra! h
  have := hV.preconnectedSpace
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  have hA := V.isConnection_connection ha
  obtain ⟨ξ, hξ, -, h1⟩ := exists_covDeriv_eq_of_re_mul_eq_zero e hA (hV.isIrreducible ha h0)
    (V.isConnection_form hb) fun x₀ c hc => by
    have hre (k : ι) : ∃ c, IsFlatPath x₀ x₀ c ∧ (curveTransport e (V.connection (γ k)) c 1).re ≠
        (curveTransport e (V.connection a) c 1).re := by
      by_contra! h1
      obtain ⟨g, hg, hgb⟩ := exists_gauge_of_re_transport_eq e hA (hV.isIrreducible ha h0)
        (V.isConnection_connection (hγ k)) x₀ h1
      exact hγa k (hV.isGaugeEquivalent ha (hγ k) hg hgb)
    choose c' hc' hre using hre
    let f := Finite.equivFin ι
    obtain ⟨φ, hφ, hinv, h1, h2⟩ := exists_invariant_separating
      (fun j => curveTransport e (V.connection a) (c' (f.symm j)) 1)
      (fun k j => curveTransport e (V.connection (γ (f.symm k))) (c' (f.symm j)) 1)
      fun k => hre (f.symm k)
    let R : (Fin (Nat.card ι + 1) → ℍ[ℝ]) →L[ℝ] ℝ :=
      (innerSL ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.proj 0)
    have hR (v) : R v = (v 0).re := by simp [R, Quaternion.inner_def]
    let t : (Fin (Nat.card ι + 1) → ℍ[ℝ]) →L[ℝ] Fin (Nat.card ι) → ℍ[ℝ] :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
    let w : Fin (Nat.card ι + 1) → ℝ → U := Fin.cons c fun j => c' (f.symm j)
    obtain ⟨D, hD, -, hD0⟩ := exists_seq_cylinderData e (c := w) (Fin.cases hc fun j => hc' _)
      (R.contDiff.mul (contDiff_const.sub (hφ.comp t.contDiff))) fun q v hq => by
        simp only [hR, re_conj_unit hq]
        exact congrArg (fun r => _ * (1 - r)) (hinv q (t v) hq)
    have h3 := hD _ _ hA (V.isConnection_form hb)
    rw [loopVariation, Filter.EventuallyEq.fderiv_eq (f := R) ?_, R.fderiv, hR,
      Quaternion.re_neg] at h3
    · by_contra h4
      choose ε hε h5 using fun k => hD0 (r := 0) _ (V.isConnection_connection (hγ (f.symm k))) <| by
        filter_upwards [t.continuous.continuousAt.eventually (h2 k)] with v hv
        rw [Function.comp_apply, hv, sub_self, mul_zero]
      obtain ⟨n, h6, h7⟩ := ((h3.eventually_ne (neg_ne_zero.2 h4)).and (eventually_all.2 h5)).exists
      obtain ⟨δ, hδ, hδk⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun k =>
        (eventually_le_nhds (hε k)).filter_mono nhdsWithin_le_nhds)).exists (f := 𝓝[>] (0 : ℝ))
      obtain ⟨k, c, hc, hck, h8⟩ := h (D n) h6 δ hδ
      refine h8 (h7 (f k) _ (V.isConnection_connection hc) fun i x =>
        (V.norm_connection_sub_le ?_ i x).trans (hδk _))
      rwa [f.symm_apply_apply]
    · filter_upwards [t.continuous.continuousAt.eventually h1] with v hv
      rw [Function.comp_apply, hv, sub_zero, mul_one]
  exact hb0 (hV.eq_zero_of_covDeriv ha hb hd hξ h1)

section

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}

/-- The derivative of the function of a slice term along a line. -/
private theorem hasDerivAt_function_line (S : SliceTerm F) {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) (hb : F.IsConnection b) :
    HasDerivAt (fun s : ℝ => S.function (a + s • b)) (∫ x, ⟪S.toFun a x, b x⟫ ∂T.volume) 0 := by
  have h1 := S.hasDerivAt_function 0 (ha.line hb)
  have h2 (x : X) : deriv (fun s : ℝ => (a + s • b) x) 0 = b x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a x)).deriv.trans (one_smul ℝ _)
  simpa only [h2, zero_smul, add_zero] using h1

variable [CompactSpace X]

/-- **Automorphisms which keep the function** of a slice term keep its gradient. -/
private theorem keeps_toFun {S : SliceTerm F} {u : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsTurn F u c)
    (hS : ∀ A, F.IsConnection A → S.function (h.carry A) = S.function A) : h.Keeps S.toFun := by
  intro A hA
  have hA' := h.isConnection_carry.2 hA
  set b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := (fun x =>
    formMap 1 ((u x).symm.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun (h.carry A) x)) - S.toFun A
  have hb : F.IsConnection b := (h.symm.isConnection_formMap (S.isConnection hA')).sub
    (S.isConnection hA)
  have h1 := hasDerivAt_function_line S hA' (h.isConnection_formMap hb)
  have h2 (s : ℝ) : S.function (h.carry A + s • fun x => formMap 1 ((u x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (b x)) = S.function (A + s • b) := by
    rw [← hS _ ((hA.line hb).isConnection s)]
    refine congrArg S.function (funext fun x => ?_)
    rw [h.carry_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_smul,
      h.carry_apply, add_right_comm]
  simp only [h2] at h1
  have h3 := (hasDerivAt_function_line S hA hb).unique h1
  have h4 (x : X) : ⟪S.toFun (h.carry A) x, formMap 1 ((u x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x)⟫ =
      ⟪S.toFun A x, b x⟫ + ‖b x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_add_left]
    simp only [PiLp.inner_apply, formMap_one_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (u x).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    congr 1
    exact ((add_sub_cancel _ _).trans (formMap_one_apply _ _ i)).symm
  have hc : Continuous fun x => ‖b x‖ ^ 2 := hb.1.continuous_norm.pow 2
  have hi := hc.integrable_of_hasCompactSupport (μ := T.volume) (.of_compactSpace _)
  simp only [h4] at h3
  rw [integral_add (S.integrable_inner hA hb) hi, left_eq_add] at h3
  have h5 := (hc.ae_eq_iff_eq T.volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).1 h3)
  intro x
  have h6 : b x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h5 x))
  rw [← sub_eq_zero.1 h6, formMap_formMap]
  simp

variable [T2Space X] {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o} {Γ : Type*} [Finite Γ] {u : Γ → X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : Γ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **A sum over the automorphisms** of a cylinder function, with `n` summands. -/
theorem QuaternionBundle.Trivialization.exists_sum_carry (V : F.Trivialization e)
    (h : ∀ g, F.IsTurn F (u g) (c g)) (hu : F.AreClosed u) (D : CylinderData U) :
    ∃ (S : SliceTerm F) (n : ℕ), n ≠ 0 ∧ S.IsSmoothTerm ∧
      (∀ g A, F.IsConnection A → S.function ((h g).carry A) = S.function A) ∧
      ∀ A, F.IsConnection A →
        ((∀ g, ¬(h g).IsInner → D.eval e (V.connection ((h g).carry A)) = 0) →
          S.function A = D.eval e (V.connection A)) ∧
        ∀ y, D.eval e (V.connection A) = y →
          (∀ g, D.eval e (V.connection ((h g).carry A)) = y) → S.function A = n * y := by
  let σ (g : Γ) (A : {A // F.IsConnection A}) : {A // F.IsConnection A} :=
    ⟨(h g).carry A.1, (h g).isConnection_carry.2 A.2⟩
  let f (k : Option Γ) (A : {A // F.IsConnection A}) : ℝ :=
    D.eval e (V.connection (k.elim A fun g => σ g A).1)
  obtain ⟨S₀, ⟨hS₀, -⟩, hS₀D⟩ := V.exists_sliceTerm D
  have hf (k : Option Γ) : ∃ S : SliceTerm F, S.IsSmoothTerm ∧
      ∀ A (hA : F.IsConnection A), S.function A = f k ⟨A, hA⟩ := by
    rcases k with _ | g
    · exact ⟨S₀, hS₀, hS₀D⟩
    · obtain ⟨V', hV'⟩ := (h g).isBundleMap.exists_trivialization V
      obtain ⟨S, ⟨hS, -⟩, hSD⟩ := V'.exists_sliceTerm D
      exact ⟨S, hS, fun A hA => (hSD A hA).trans (congrArg (D.eval e) (hV' _ A fun x => rfl))⟩
  choose S hS hSf using hf
  -- equivalent connections
  have hG {A B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
      (hB : F.IsConnection B) (hAB : F.IsGaugeEquivalent A B) :
      D.eval e (V.connection B) = D.eval e (V.connection A) := by
    obtain ⟨v, hv, rfl⟩ := hAB
    rw [← hS₀D _ hA, ← hS₀D _ hB, S₀.function_gaugeTransform hA hv]
  have hq (g : Γ) (q : range f) : (fun A => q.1 (σ g A)) ∈ range f := by
    obtain ⟨_, k, rfl⟩ := q
    rcases k with _ | g'
    · exact ⟨some g, rfl⟩
    · rcases hu.isGaugeEquivalent h g g' with h1 | ⟨k, h1⟩
      · exact ⟨none, funext fun A => (hG A.2 (σ g' (σ g A)).2 (h1 A A.2)).symm⟩
      · exact ⟨some k, funext fun A => (hG (σ k A).2 (σ g' (σ g A)).2 (h1 A A.2)).symm⟩
  have : Fintype (range f) := Fintype.ofFinite _
  let P := SliceTerm.combination (fun q : range f => S (rangeSplitting f q)) 1
  have hP {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) :
      P.function A = ∑ q : range f, q.1 ⟨A, hA⟩ := by
    rw [SliceTerm.combination_function]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Pi.one_apply, one_mul, hSf _ A hA]
    exact congrFun (apply_rangeSplitting f q) _
  have : Nonempty (range f) := ⟨⟨f none, mem_range_self none⟩⟩
  refine ⟨P, Fintype.card (range f), Fintype.card_ne_zero, SliceTerm.isSmoothTerm_combination 1
    fun q => hS _, fun g A hA => ?_, fun A hA => ⟨fun h0 => ?_, fun y hy hy' => ?_⟩⟩
  · have h1 : Function.Surjective (σ g) := fun B =>
      ⟨⟨(h g).carry.symm B, (h g).isConnection_carry.1 (by simpa using B.2)⟩,
        Subtype.ext (Equiv.apply_symm_apply _ _)⟩
    have h2 : Function.Injective fun q : range f => (⟨_, hq g q⟩ : range f) := fun q q' hqq' =>
      Subtype.ext (h1.injective_comp_right (congrArg Subtype.val hqq'))
    rw [hP hA, hP ((h g).isConnection_carry.2 hA)]
    exact (Finite.injective_iff_bijective.1 h2).sum_comp fun q => q.1 ⟨A, hA⟩
  · rw [hP hA]
    refine Finset.sum_eq_single (⟨f none, mem_range_self none⟩ : range f) (fun q _ hq => ?_)
      fun hq => (hq (Finset.mem_univ _)).elim
    obtain ⟨_, k, rfl⟩ := q
    rcases k with _ | g
    · exact (hq rfl).elim
    · exact h0 g fun hi => hq (Subtype.ext (funext fun B => hG B.2 (σ g B).2
        (hi.isGaugeEquivalent B.2)))
  · rw [hP hA, Finset.sum_congr rfl (g := fun _ => y) fun q _ => ?_]
    · simp
    · obtain ⟨_, k, rfl⟩ := q
      rcases k with _ | g
      exacts [hy, hy' g]

end

/-- **Kept slice terms** detect the coclosed one-forms at the connections which are moved by all
automorphisms that are not gauge transformations. -/
theorem SliceDatum.exists_keeps_detectsAt {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ) {Γ : Type*} [Finite Γ]
    {u : Γ → N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : Γ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : ∀ g, N.bundle.IsTurn N.bundle (u g) (c g)) (hu : N.bundle.AreClosed u) :
    ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧
      (∀ S ∈ 𝓣, S.IsSmoothTerm ∧ ∀ g, (h g).Keeps S.toFun) ∧ ∀ a, N.bundle.IsConnection a →
        (∀ ψ, N.bundle.IsTest ψ → N.bundle.covForm a ψ = 0 → ψ = 0) →
        (∀ g, N.bundle.IsGaugeEquivalent ((h g).carry a) a → (h g).IsInner) →
          SliceTerm.DetectsAt 𝓣 a := by
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => N.bundle
  obtain ⟨V⟩ := hV ()
  obtain ⟨𝓣, hs, h𝓣, h1⟩ := SliceTerm.exists_countable (F := N.bundle)
    (𝓢 := {S | S.IsSmoothTerm ∧ ∀ g, (h g).Keeps S.toFun})
    (C := {z | N.bundle.IsConnection z.1 ∧ N.bundle.IsConnection z.2 ∧
      (∀ ψ, N.bundle.IsTest ψ → N.bundle.covForm z.1 ψ = 0 → ψ = 0) ∧
      (∀ g, N.bundle.IsGaugeEquivalent ((h g).carry z.1) z.1 → (h g).IsInner) ∧
      (∀ y, N.bundle.divergence z.2 y + ∑ i, ⁅z.1 y i, z.2 y i⁆ = 0) ∧ z.2 ≠ 0})
    fun ⟨a, b⟩ ⟨ha, hb, hirr, hm, hco, h0⟩ => ⟨ha, hb, by
      obtain ⟨D, hD, ε, hε, hDε⟩ := exists_eval_detecting (V.isWide hU) ha
        (fun f hf hr h1 => hirr f ⟨hf, .of_compactSpace _, hr⟩ h1) hb (funext hco) h0
        (ι := {g : Γ // ¬(h g).IsInner}) (γ := fun g => (h g).carry a)
        (fun g => (h g).isConnection_carry.2 ha) fun g hg => g.2 (hm g hg.symm)
      obtain ⟨S, n, -, hS, hSh, hSD⟩ := V.exists_sum_carry h hu D
      refine ⟨S, ⟨hS, fun g => keeps_toFun (h g) (hSh g)⟩, fun h2 => hD ?_⟩
      have h3 := hasDerivAt_function_line S ha hb
      rw [h2] at h3
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        hb.1.continuous_norm.continuousOn
      refine (h3.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / (|C| + 1) by positivity)] with s hs
      have h4 := (ha.line hb).isConnection s
      rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hs
      refine (congrArg (D.eval e) (V.connection_add_smul a b s).symm).trans
        ((hSD _ h4).1 fun g hg => hDε ⟨g, hg⟩ _ ((h g).isConnection_carry.2 h4) fun x => ?_).symm
      rw [(h g).norm_carry_sub, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul]
      have h5 : ‖b x‖ ≤ C := by simpa using hC x trivial
      nlinarith [norm_nonneg s, le_abs_self C]⟩
  refine ⟨𝓣, h𝓣, hs, fun a ha hirr hm b hb hco hT => by_contra fun h0 => ?_⟩
  obtain ⟨S, hS, hS0⟩ := h1 (a, b) ⟨ha, hb, hirr, hm, hco, h0⟩
  exact hS0 (hT S hS)

end FurtherProofs.Orbifold
