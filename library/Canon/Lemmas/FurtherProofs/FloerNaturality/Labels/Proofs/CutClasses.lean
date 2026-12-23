/-
The classes of maps to the circle given by cuts along the circles of a family.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CyclePairing
import Canon.Lemmas.FloerTheory.GradingAgreement.Position
import Canon.Lemmas.FloerAnalysis.ISO.SingleCrossing
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Turns
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedFamilies
import Canon.Lemmas.FurtherProofs.GradingAgreement.Proofs.SystemChain

/-!
# Classes of cuts

An integral combination of the cut functions of a family of disjoint circles on a closed surface
gives a map to the circle.  Its class is the combination of the classes dual to the circles, with
the jumps of the cut functions as coefficients.

## Main definitions

* `FurtherProofs.FloerNaturality.angleClass`: the class of a map to the numbers modulo one;
* `FurtherProofs.FloerNaturality.IsClassPairing`: the pairing with a class.

## Main results

* `FurtherProofs.FloerNaturality.degree_angleClass`: degrees from jumps;
* `FurtherProofs.FloerNaturality.IsClassPairing.apply`: the pairing along dual systems;
* `FurtherProofs.FloerNaturality.exists_isClassPairing`: the pairing exists;
* `FurtherProofs.FloerNaturality.IsClassPairing.apply_comboClass`: the pairing of cuts.
-/

open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy Bruschlinsky FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement Module
open scoped Manifold Real ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : Type} [TopologicalSpace X]

/-- The class of a map to the real numbers modulo one. -/
def angleClass : C(X, AddCircle (1 : ℝ)) →+ H1 X :=
  AddMonoidHom.mk' (fun u => cls ((⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ :
    C(AddCircle (1 : ℝ), Circle)).comp u)) fun u u' => by
      rw [← cls_mul]
      refine congrArg cls (ContinuousMap.ext fun x => ?_)
      exact AddCircle.toCircle_add _ _

/-- Maps with a real lift have the class zero. -/
theorem angleClass_realClass (g : C(X, ℝ)) : angleClass (realClass g) = 0 :=
  cls_eq_zero_iff.2 ⟨(2 * π) • g, fun x => by
    show AddCircle.toCircle ((g x : ℝ) : AddCircle (1 : ℝ)) = Circle.exp (2 * π * g x)
    rw [AddCircle.toCircle_apply_mk, div_one]⟩

/-- **Degrees from jumps.**  If along a closed curve a real function with the class `u` is
continuous off one point, the degree of `u` is its jump there. -/
theorem degree_angleClass {u : C(X, AddCircle (1 : ℝ))} {A : X → ℝ}
    (hA : ∀ x, u x = (A x : AddCircle (1 : ℝ))) {δ : C(Circle, X)} {t : ℝ}
    (hc : ContinuousOn (fun s => A (δ (Circle.exp s))) (Ioo t (t + 2 * π))) {n : ℤ}
    (hn : Tendsto (fun ε => A (δ (Circle.exp (t - ε))) - A (δ (Circle.exp (t + ε)))) (𝓝[>] 0)
      (𝓝 n)) : degree δ (angleClass u) = n := by
  set φ : C(Circle, Circle) := ((⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ :
    C(AddCircle (1 : ℝ), Circle)).comp u).comp δ with hφ
  obtain ⟨F, hF⟩ := Circle.exists_lift φ
  show Circle.degree φ = n
  have hπ := Real.two_pi_pos
  have hint : ∀ s, ∃ k : ℤ, F s / (2 * π) - A (δ (Circle.exp s)) = k := fun s => by
    have h : Circle.exp (F s) = Circle.exp (2 * π * A (δ (Circle.exp s))) := by
      rw [hF]
      show AddCircle.toCircle (u (δ (Circle.exp s))) = _
      rw [hA, AddCircle.toCircle_apply_mk, div_one]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    exact ⟨k, by rw [hk]; field_simp; ring⟩
  have : PreconnectedSpace (Ioo t (t + 2 * π)) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hconst : ∀ s ∈ Ioo t (t + 2 * π), ∀ s' ∈ Ioo t (t + 2 * π),
      F s / (2 * π) - A (δ (Circle.exp s)) = F s' / (2 * π) - A (δ (Circle.exp s')) :=
    fun s hs s' hs' => eq_of_forall_exists_int
      (v := fun s : Ioo t (t + 2 * π) => F s / (2 * π) - A (δ (Circle.exp s)))
      ((F.continuous.div_const _).comp continuous_subtype_val |>.sub hc.domRestrict)
      (fun s => hint s) ⟨s, hs⟩ ⟨s', hs'⟩
  have hlim : Tendsto (fun ε => F (t + 2 * π - ε) / (2 * π) - F (t + ε) / (2 * π)) (𝓝[>] 0)
      (𝓝 n) := by
    refine hn.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have h := hconst (t + 2 * π - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩ (t + ε)
      ⟨by linarith [hε.1], by linarith [hε.2]⟩
    rw [show t + 2 * π - ε = t - ε + 2 * π by ring] at h ⊢
    rw [Circle.periodic_exp] at h
    linarith
  have hlim' : Tendsto (fun ε => F (t + 2 * π - ε) / (2 * π) - F (t + ε) / (2 * π)) (𝓝[>] 0)
      (𝓝 (F (t + 2 * π) / (2 * π) - F t / (2 * π))) := by
    refine (Continuous.tendsto' ?_ 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have := F.continuous
    fun_prop
  have h := tendsto_nhds_unique hlim hlim'
  rw [Circle.lift_add_two_pi F.continuous hF, add_div, add_sub_cancel_left,
    mul_div_cancel_right₀ _ hπ.ne'] at h
  exact_mod_cast h.symm

section Crossing

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b : Fin d → Circle → S} {F G : CutFamily S (Fin d)} {v u p : Fin d → ℤ} {L : C(S, ℝ)}
  {f : S → ℤ} {k : ℝ}

/-- **The degree along a circle that crosses one circle of the family once** is the jump there, with
the sign of the crossing. -/
theorem degree_comboClass (ha : IsCurveFamily a) (hG : G.union = ⋃ i, range (b i))
    (hf : ∀ x ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ y in 𝓝 x, f y = f x)
    (hL : ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = f x - k) (hp : HasTurns a b f p)
    {δ : C(Circle, S)} (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) {i : Fin d}
    {s t : ℝ} (h : a i (Circle.exp s) = δ (Circle.exp t))
    (honce : ∀ r, δ r ∈ F.union → r = Circle.exp t) (hoff : δ (Circle.exp t) ∉ G.union)
    (hsign : crossingSign (a i) δ (Circle.exp s) (Circle.exp t) ≠ 0) :
    degree δ (angleClass (comboClass F v)) =
      p i * crossingSign (a i) δ (Circle.exp s) (Circle.exp t) := by
  set y := a i (Circle.exp s) with hy
  have hyG : ∀ᶠ x in 𝓝 y, x ∉ G.union := G.isClosed_union.isOpen_compl.mem_nhds (h ▸ hoff)
  have hyF : ∀ᶠ x in 𝓝 y, ∀ j ≠ i, x ∉ range (a j) := eventually_all.2 fun j => by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · filter_upwards [(isCompact_range (ha.continuous j)).isClosed.isOpen_compl.mem_nhds
        fun hm => disjoint_left.1 (ha.disjoint hj) hm (mem_range_self _)] with x hx _ using hx
  obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (ha.injective i) (ha.contMDiff i)
    (ha.velocity_ne_zero i) (mem_chart_source ℂ y) (f := f) <| by
      filter_upwards [hyG, hyF] with x hxG hxF hx
      refine hf x ?_
      rintro (hm | hm)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        by_cases hji : j = i
        · exact hx (hji ▸ hj)
        · exact hxF j hji hj
      · exact hxG (hG ▸ hm)
  obtain ⟨hn, hσ⟩ := hn.self_of_nhds
  obtain rfl : n = p i := hn.unique <| hp i s fun j hj => hoff (h ▸ hG ▸ mem_iUnion.2 ⟨j, hj⟩)
  -- the jump of the function along the circle
  set σ : ℝ → S := fun ε => δ (Circle.exp (t + ε)) with hσd
  have hσ0 : σ 0 = y := by simp only [hσd, add_zero, h]
  have hσc : Continuous σ := δ.continuous.comp (by fun_prop)
  have hvel : ∀ {c : Circle → S} {r : Circle}, c r = y → coordVelocity c y r = velocity c r := by
    intro c r hr
    rw [coordVelocity, hr, tangentCoordChange_self (mem_extChartAt_source y)]
  have hder : HasDerivAt (fun ε => chartAt ℂ y (σ ε)) (velocity δ (Circle.exp t)) 0 := by
    have hys : δ (Circle.exp t) ∈ (chartAt ℂ y).source := by
      rw [← h]
      exact mem_chart_source ℂ y
    have := hasDerivAt_coordVelocity hδ hys
    rw [hvel h.symm] at this
    refine HasDerivAt.comp_const_add t 0 (f := fun r => chartAt ℂ y (δ (Circle.exp r))) ?_
    rwa [add_zero]
  have hjump : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (σ ε) - f (σ (-ε)) =
      p i * crossingSign (a i) δ (Circle.exp s) (Circle.exp t) := by
    have h' := hσ σ hσ0 hσc.continuousAt _ hder
    rw [hvel rfl] at h'
    rw [crossingSign] at hsign ⊢
    rcases lt_trichotomy (conj (velocity (a i) (Circle.exp s)) * velocity δ (Circle.exp t)).im 0
      with h0 | h0 | h0
    · rw [sign_neg h0]
      simpa only [SignType.coe_neg, SignType.coe_one, mul_neg, mul_one] using h'.2 h0
    · exact absurd (by rw [h0]; simp) hsign
    · rw [sign_pos h0]
      simpa only [SignType.coe_one, mul_one] using h'.1 h0
  -- points next to the crossing are off all circles
  have hne : ∀ r ∈ Ioo t (t + 2 * π), Circle.exp r ≠ Circle.exp t := fun r hr he => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have h1 : (0 : ℝ) < m := by nlinarith [hr.1, Real.pi_pos]
    have h2 : (m : ℝ) < 1 := by nlinarith [hr.2, Real.pi_pos]
    have h1' : 0 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  have hFoff : ∀ r ∈ Ioo t (t + 2 * π), δ (Circle.exp r) ∉ F.union := fun r hr hm =>
    hne r hr (honce _ hm)
  refine degree_angleClass (fun _ => rfl) (t := t) (fun r hr =>
    ((F.continuousAt_combo_of_notMem v (hFoff r hr)).comp (f := fun r => δ (Circle.exp r))
      (δ.continuous.comp Circle.exp.continuous).continuousAt).continuousWithinAt) ?_
  have hside : ∀ ε ∈ Ioo (0 : ℝ) π, σ ε ∉ F.union ∧ σ (-ε) ∉ F.union := fun ε hε => by
    refine ⟨hFoff _ ⟨by linarith [hε.1], by linarith [hε.2, Real.pi_pos]⟩, ?_⟩
    have := hFoff (t + -ε + 2 * π) ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩
    rwa [Circle.periodic_exp] at this
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  set B : S → ℝ := fun x => L x - G.combo u x with hB
  have hBc : Tendsto (fun ε => B (σ ε)) (𝓝 0) (𝓝 (B y)) :=
    Tendsto.comp (L.continuous.continuousAt.sub
      (G.continuousAt_combo_of_notMem u hyG.self_of_nhds)) (hσc.tendsto' 0 y hσ0)
  have hlim := ((hBc.comp hneg).sub (hBc.mono_left nhdsWithin_le_nhds)).add_const
    ((p i * crossingSign (a i) δ (Circle.exp s) (Circle.exp t) : ℤ) : ℝ)
  rw [sub_self, zero_add] at hlim
  refine hlim.congr' ?_
  have hσG := (hσc.tendsto' 0 y hσ0).eventually hyG
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos, hjump, hσG.filter_mono nhdsWithin_le_nhds,
    hneg.eventually hσG] with ε hε hj h₁ h₂
  have e₁ := hL (σ ε) (fun hm => hm.elim (hside ε hε).1 h₁)
  have e₂ := hL (σ (-ε)) (fun hm => hm.elim (hside ε hε).2 h₂)
  simp only [liftValue] at e₁ e₂
  show B (σ (-ε)) - B (σ ε) + _ = F.combo v (σ (-ε)) - F.combo v (σ ε)
  rw [← hj]
  push_cast
  simp only [hB]
  linarith

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Combinations of the cut functions are continuous along the cuts. -/
theorem continuousOn_combo_union (F : CutFamily S (Fin d)) (v : Fin d → ℤ) :
    ContinuousOn (F.combo v) F.union := by
  intro x hx
  obtain ⟨j, hj⟩ := F.mem_union.1 hx
  refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
  by_cases hi : i = j
  · subst hi
    refine ((F.isCut i).continuousOn_cut x hj).mono_of_mem_nhdsWithin ?_
    have hU : (⋃ l ∈ ({i}ᶜ : Set (Fin d)), F.curve l)ᶜ ∈ 𝓝 x :=
      ((Set.toFinite _).isClosed_biUnion fun l _ => (F.isCut l).isClosed).isOpen_compl.mem_nhds
        fun hm => by
          obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
          exact hl (F.eq_of_mem hm hj)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with y hy hyF
    obtain ⟨l, hl⟩ := F.mem_union.1 hyF
    by_cases hli : l = i
    · exact hli ▸ hl
    · exact absurd (mem_iUnion₂.2 ⟨l, hli, hl⟩) hy
  · exact ((F.isCut i).continuousOn.continuousAt ((F.isCut i).isClosed.isOpen_compl.mem_nhds
      fun hm => hi (F.eq_of_mem hm hj))).tendsto.mono_left nhdsWithin_le_nhds

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The degree along a circle of the family is zero. -/
theorem degree_comboClass_self {δ : C(Circle, S)} (hδ : ∀ r, δ r ∈ F.union) :
    degree δ (angleClass (comboClass F v)) = 0 := by
  have hc : Continuous fun s => F.combo v (δ (Circle.exp s)) :=
    (continuousOn_combo_union F v).comp_continuous (δ.continuous.comp Circle.exp.continuous)
      fun s => hδ _
  refine degree_angleClass (fun _ => rfl) (t := 0) hc.continuousOn ?_
  refine (Continuous.tendsto' ?_ 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  exact (hc.comp (continuous_const.sub continuous_id)).sub (hc.comp (continuous_const.add
    continuous_id))

end Crossing

section Form

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S} {z : S} {F G : CutFamily S (Fin d)} {v u p : Fin d → ℤ}
  {L : C(S, ℝ)} {f : S → ℤ} {k : ℝ}

/-- The intersection form vanishes on the classes of a system of circles. -/
theorem _root_.FloerTheory.AbsoluteGrading.IsIntersectionForm.apply_family
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q)
    (ha : IsAttachingFamily a z) (i l : Fin d) :
    Q (circleClass ℚ (circleMap (ha.1 i))) (circleClass ℚ (circleMap (ha.1 l))) = 0 := by
  obtain ⟨e, he, he₀⟩ := exists_isDualClass (ha.1 i)
  rw [hQ _ _ (ha.1 i) (ha.1 l) e he]
  by_cases hil : i = l
  · subst hil
    rw [he₀, Int.cast_zero]
  · have hdis : Disjoint (range (a i)) (range (a l)) := ha.2.1 hil
    rw [he _ (ha.1 l) fun s t h => absurd (h ▸ mem_range_self s) (disjoint_right.1 hdis
      (mem_range_self t)), algebraicIntersection_eq_zero_of_disjoint hdis, Int.cast_zero]

/-- **The class of the cuts is dual to the circles**, taken as often as the function jumps. -/
theorem eval_comboClass (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    (hb : IsCurveFamily b) (hab : Crosses a b) (hF : F.union = ⋃ i, range (a i))
    (hG : G.union = ⋃ i, range (b i))
    (hf : ∀ x ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ y in 𝓝 x, f y = f x)
    (hL : ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = f x - k) (hp : HasTurns a b f p)
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q)
    [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d) :
    evalClass (angleClass (comboClass F v)) =
      Q (∑ i, (p i : ℚ) • circleClass ℚ (circleMap (ha.1 i))) := by
  have : Nonempty S := ⟨z⟩
  have haf := ha.isCurveFamily
  obtain ⟨δ₀, hδ₀, hd₀⟩ := GradingAgreement.exists_dual_system hS ha
  obtain ⟨δ, hδ, -, hoff, hdual, -⟩ := exists_generalPosition hδ₀ z
    (F := fun _ : Unit => a) (fun _ => ha.1) (finite_curves_inter haf hb hab)
    (x := fun _ : Unit => a) (fun _ => ha.1) fun _ => hd₀.symm
  have hd : IsDualPair a δ := (hdual ()).symm
  refine linearMap_ext_of_isDualPair hdim hd ha hδ fun e he hm => ?_
  rw [map_sum, LinearMap.sum_apply, evalClass_apply, circleClass_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rcases hm with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [degree_comboClass_self fun r => hF ▸ mem_iUnion.2 ⟨l, mem_range_self r⟩, Int.cast_zero]
    exact (Finset.sum_eq_zero fun i _ => by rw [hQ.apply_family ha, mul_zero]).symm
  · obtain ⟨y, hy⟩ := hd.meet_once l
    obtain ⟨⟨s, hs⟩, t, ht⟩ : y ∈ range (a l) ∩ range (δ l) := hy ▸ rfl
    obtain ⟨s, rfl⟩ := Circle.exp_surjective s
    obtain ⟨t, rfl⟩ := Circle.exp_surjective t
    have hst : a l (Circle.exp s) = δ l (Circle.exp t) := hs.trans ht.symm
    have hone : ∀ i r, δ l r ∈ range (a i) → i = l ∧ r = Circle.exp t := fun i r hr => by
      by_cases hil : i = l
      · subst hil
        have : δ i r ∈ ({y} : Set S) := hy ▸ ⟨hr, mem_range_self r⟩
        exact ⟨rfl, he.isEmbedding.injective (this.trans ht.symm)⟩
      · exact absurd (mem_range_self r) (disjoint_left.1 (hd.disjoint i l hil) hr)
    have hdeg : degree (circleMap he) (angleClass (comboClass F v)) =
        p l * crossingSign (a l) (δ l) (Circle.exp s) (Circle.exp t) := by
      refine degree_comboClass (δ := circleMap he) haf hG hf hL hp
        (hδ.isCurveFamily.contMDiff l) hst (fun r hr => ?_) (fun hm => ?_)
        (hd.transverse l l _ _ hst)
      · rw [hF] at hr
        obtain ⟨i, hi⟩ := mem_iUnion.1 hr
        exact (hone i r hi).2
      · rw [hG] at hm
        exact disjoint_left.1 hoff ⟨mem_iUnion.2 ⟨l, _, hst⟩, hm⟩ (mem_iUnion.2 ⟨l, _, rfl⟩)
    have halg : algebraicIntersection (a l) (δ l) =
        crossingSign (a l) (δ l) (Circle.exp s) (Circle.exp t) := by
      rw [algebraicIntersection, show {q : Circle × Circle | a l q.1 = δ l q.2} =
        {(Circle.exp s, Circle.exp t)} from ?_, finsum_mem_singleton]
      ext q
      refine ⟨fun (h : a l q.1 = δ l q.2) => ?_, fun h => by rw [mem_singleton_iff.1 h]; exact hst⟩
      have h₂ := (hone l q.2 ⟨_, h⟩).2
      exact Prod.ext ((ha.1 l).isEmbedding.injective (h.trans (h₂ ▸ hst.symm))) h₂
    rw [hdeg, Finset.sum_eq_single l (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ l) h,
      hQ.apply_eq_algebraicIntersection (ha.1 l) he (hd.transverse l l), halg, Int.cast_mul]
    rw [hQ.apply_eq_algebraicIntersection (ha.1 i) he (hd.transverse i l),
      algebraicIntersection_eq_zero_of_disjoint (hd.disjoint i l hi), Int.cast_zero, mul_zero]

end Form

section Pairing

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The value on the class `κ` of the winding that is dual to the class `u`, read along circles `a`
and dual ones `b`. -/
def dualValue {d : ℕ} (a b : Fin d → C(Circle, S)) (κ u : H1 S) : ℤ :=
  ∑ i, algebraicIntersection (a i) (b i) *
    (degree (b i) u * degree (a i) κ - degree (a i) u * degree (b i) κ)

/-- The function `χ` of maps to the circle is the *pairing* with the class `κ`: minus the value of
`κ` on the winding that is dual to the map. -/
def IsClassPairing (χ : C(S, AddCircle (1 : ℝ)) →+ ℝ) (κ : H1 S) : Prop :=
  ∃ (d : ℕ) (a b : Fin d → Circle → S) (z : S) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z), _root_.Surface.IsOfType S d 0 0 ∧ IsDualPair a b ∧
      ∀ u, χ u = -(dualValue (fun i => circleMap (ha.1 i)) (fun i => circleMap (hb.1 i)) κ
        (angleClass u) : ℤ)

/-- Maps with a real lift have the pairing zero. -/
theorem IsClassPairing.apply_realClass {χ : C(S, AddCircle (1 : ℝ)) →+ ℝ} {κ : H1 S}
    (h : IsClassPairing χ κ) (g : C(S, ℝ)) : χ (realClass g) = 0 := by
  obtain ⟨d, a, b, z, ha, hb, -, -, h⟩ := h
  simp [h, angleClass_realClass, dualValue]

variable [CompactSpace S] {d : ℕ} {a b : Fin d → Circle → S} {z : S}

/-- **The winding dual to a class**, as a combination of circles. -/
theorem toDual_symm_evalClass (hd : IsDualPair a b)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q)
    (hn : Q.Nondegenerate) [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)]
    (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d) (κ u : H1 S) :
    (Q.toDual hn).symm (evalClass u) κ =
      (dualValue (fun i => circleMap (ha.1 i)) (fun i => circleMap (hb.1 i)) κ u : ℤ) := by
  have e : (Q.toDual hn).symm (evalClass u) = ∑ i, (algebraicIntersection (a i) (b i) : ℚ) •
      ((degree (circleMap (hb.1 i)) u : ℚ) • circleClass ℚ (circleMap (ha.1 i)) -
        (degree (circleMap (ha.1 i)) u : ℚ) • circleClass ℚ (circleMap (hb.1 i))) := by
    refine (Q.toDual hn).symm_apply_eq.2 <|
      linearMap_ext_of_isDualPair hdim hd ha hb fun e he hm => ?_
    show _ = Q _ _
    have hab : ∀ i l, i ≠ l → Q (circleClass ℚ (circleMap (ha.1 i)))
        (circleClass ℚ (circleMap (hb.1 l))) = 0 := fun i l hil => by
      rw [hQ.apply_eq_algebraicIntersection (ha.1 i) (hb.1 l) (hd.transverse i l),
        algebraicIntersection_eq_zero_of_disjoint (hd.disjoint i l hil), Int.cast_zero]
    have hba : ∀ i l, i ≠ l → Q (circleClass ℚ (circleMap (hb.1 i)))
        (circleClass ℚ (circleMap (ha.1 l))) = 0 := fun i l hil => by
      rw [hQ.apply_eq_algebraicIntersection (hb.1 i) (ha.1 l) (hd.symm.transverse i l),
        algebraicIntersection_eq_zero_of_disjoint (hd.symm.disjoint i l hil), Int.cast_zero]
    have hone : ∀ l, (algebraicIntersection (a l) (b l) : ℚ) * algebraicIntersection (a l) (b l) =
        1 := fun l => by
      obtain ⟨p, hp⟩ := hd.meet_once l
      exact_mod_cast algebraicIntersection_mul_self_of_meet_once (ha.1 l).isEmbedding.injective
        (hb.1 l).isEmbedding.injective hp (hd.transverse l l)
    rw [evalClass_apply, circleClass_apply]
    simp only [map_sum, map_smul, map_sub, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul]
    rcases hm with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [Finset.sum_eq_single l (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ l) h,
        hQ.apply_family ha, hQ.apply_eq_algebraicIntersection (hb.1 l) he (hd.symm.transverse l l),
        algebraicIntersection_swap (a l) (b l)]
      · push_cast
        linear_combination -(degree (circleMap he) u : ℚ) * hone l
      · rw [hQ.apply_family ha, hba i l hi]
        ring
    · rw [Finset.sum_eq_single l (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ l) h,
        hQ.apply_family hb, hQ.apply_eq_algebraicIntersection (ha.1 l) he (hd.transverse l l)]
      · linear_combination -(degree (circleMap he) u : ℚ) * hone l
      · rw [hQ.apply_family hb, hab i l hi]
        ring
  rw [e]
  simp [dualValue, LinearMap.sum_apply]

/-- **The pairing, read along any dual systems.** -/
theorem IsClassPairing.apply {χ : C(S, AddCircle (1 : ℝ)) →+ ℝ} {κ : H1 S}
    (h : IsClassPairing χ κ) (hS : _root_.Surface.IsOfType S d 0 0) (hd : IsDualPair a b)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (u : C(S, AddCircle (1 : ℝ))) :
    χ u = -(dualValue (fun i => circleMap (ha.1 i)) (fun i => circleMap (hb.1 i)) κ
      (angleClass u) : ℤ) := by
  obtain ⟨d', a', b', z', ha', hb', hS', hd', h⟩ := h
  obtain ⟨Q, hQ, -, hn, hfin, hdim⟩ := exists_intersectionForm ℚ hS hd ha hb
  obtain ⟨-, -, -, -, -, hdim'⟩ := exists_intersectionForm ℚ hS' hd' ha' hb'
  rw [h, neg_inj]
  exact_mod_cast (toDual_symm_evalClass hd' ha' hb' hQ hn hdim' κ _).symm.trans
    (toDual_symm_evalClass hd ha hb hQ hn hdim κ _)

/-- **The pairing exists.** -/
theorem exists_isClassPairing (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    (κ : H1 S) : ∃ χ : C(S, AddCircle (1 : ℝ)) →+ ℝ, IsClassPairing χ κ := by
  obtain ⟨b, hb, hd⟩ := GradingAgreement.exists_dual_system hS ha
  refine ⟨AddMonoidHom.mk' (fun u => -(dualValue (fun i => circleMap (ha.1 i))
    (fun i => circleMap (hb.1 i)) κ (angleClass u) : ℤ)) fun u u' => ?_, d, a, b, z, ha, hb, hS, hd,
    fun _ => rfl⟩
  rw [← Int.cast_neg, ← Int.cast_neg, ← Int.cast_neg, ← Int.cast_add]
  refine congrArg _ ?_
  simp only [dualValue, map_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The pairing of the map given by cuts** along the circles of a family: minus the value of `κ`
along them, taken as often as the function jumps. -/
theorem IsClassPairing.apply_comboClass {χ : C(S, AddCircle (1 : ℝ)) →+ ℝ} {κ : H1 S}
    (h : IsClassPairing χ κ) (hS : _root_.Surface.IsOfType S d 0 0) {F G : CutFamily S (Fin d)}
    {v u p : Fin d → ℤ} {L : C(S, ℝ)} {f : S → ℤ} {k : ℝ} (ha : IsAttachingFamily a z)
    (hb : IsCurveFamily b) (hab : Crosses a b) (hF : F.union = ⋃ i, range (a i))
    (hG : G.union = ⋃ i, range (b i))
    (hf : ∀ x ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ y in 𝓝 x, f y = f x)
    (hL : ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = f x - k) (hp : HasTurns a b f p) :
    χ (comboClass F v) = -(circleSum a ha.isCurveFamily.continuous p κ : ℤ) := by
  obtain ⟨δ, hδ, hd⟩ := GradingAgreement.exists_dual_system hS ha
  obtain ⟨Q, hQ, -, hn, hfin, hdim⟩ := exists_intersectionForm ℚ hS hd ha hδ
  rw [h.apply hS hd ha hδ, neg_inj]
  refine congrArg _ (Int.cast_injective (α := ℚ) ?_)
  rw [← toDual_symm_evalClass hd ha hδ hQ hn hdim,
    (Q.toDual hn).symm_apply_eq.2 (eval_comboClass hS ha hb hab hF hG hf hL hp hQ hdim)]
  simp [circleSum, LinearMap.sum_apply]

end Pairing


end FurtherProofs.FloerNaturality
