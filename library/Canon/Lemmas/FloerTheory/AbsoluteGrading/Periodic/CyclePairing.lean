/-
The crossing pairing of cycles is minus the intersection form of their classes.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DualMap
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CrossingTurns

/-!
# The pairing of cycles

On a closed surface with a dual pair of attaching systems the crossing sum of two apart cycles of
paths is minus the intersection form of their classes, and so is the averaged crossing pairing of
two pushable cycles.  The proof reads the crossing sum with a thin cycle as a functional of the
class of the other and evaluates it on the circles of the pair.

## Main results

* `FloerTheory.AbsoluteGrading.crossSum_eq_neg_form`: apart cycles.
* `FloerTheory.AbsoluteGrading.pairing_eq_neg_form`: pushable cycles.
-/

noncomputable section

open Set Metric Function Module Bruschlinsky FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField FloerTheory.GradingAgreement HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology Real unitInterval

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S]

/-- The turns back along a path are opposite. -/
theorem turns_symm (u : C(S, Circle)) {a b : S} (γ : Path a b) :
    turns u γ.symm.extend = -turns u γ.extend := by
  have h := turns_eq_of_homotopic u (show (Path.refl a).Homotopic (γ.trans γ.symm) from
    ⟨Path.Homotopy.reflTransSymm γ⟩)
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (u a)
  rw [turns_trans, turns_eq_of_lift (F := fun _ => θ) continuousOn_const
    fun t _ => by simp [hθ]] at h
  linear_combination -h

/-- Loops whose turns agree for every map have one class. -/
theorem chainClass_single_eq {γ γ' : ℝ → S} (hγ : Continuous γ) (hγ' : Continuous γ')
    (h : γ 0 = γ 1) (h' : γ' 0 = γ' 1) (e : ∀ u, turns u γ = turns u γ') :
    chainClass (Finsupp.single γ (1 : ℚ)) = chainClass (Finsupp.single γ' 1) :=
  LinearMap.ext fun x => by
    obtain ⟨u, rfl⟩ := cls_surjective x
    refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [chainClass_single_mul hγ h, chainClass_single_mul hγ' h', e]

omit [TopologicalSpace S] in
/-- The support of one path. -/
theorem chainSupport_single (γ : ℝ → S) :
    chainSupport (Finsupp.single γ (1 : ℚ)) = γ '' Icc 0 1 := by
  simp [chainSupport]

/-- Evaluation of the functionals on a class of maps. -/
def evalClass (v : H1 S) : (H1 S →ₗ[ℤ] ℚ) →ₗ[ℚ] ℚ where
  toFun φ := φ v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the evaluation. -/
@[simp]
theorem evalClass_apply (v : H1 S) (φ : H1 S →ₗ[ℤ] ℚ) : evalClass v φ = φ v := rfl

omit [TopologicalSpace S] in
/-- Only the ends and the support of a chain matter to apartness. -/
theorem areApart_single {γ : ℝ → S} {R : Chain S}
    (h₁ : ∀ x ∈ Icc (0 : ℝ) 1, γ x ∉ chainEnds R) (h₀ : γ 0 ∉ chainSupport R)
    (h₀' : γ 1 ∉ chainSupport R) : AreApart (Finsupp.single γ (1 : ℚ)) R := by
  intro γ' hγ' δ hδ
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hγ')
  exact endsApart_iff.2 ⟨fun x hx => ⟨fun e => h₁ x hx (mem_iUnion₂.2 ⟨δ, hδ, Or.inl e⟩),
      fun e => h₁ x hx (mem_iUnion₂.2 ⟨δ, hδ, Or.inr e⟩)⟩,
    fun t ht => ⟨fun e => h₀ (mem_iUnion₂.2 ⟨δ, hδ, t, ht, e.symm⟩),
      fun e => h₀' (mem_iUnion₂.2 ⟨δ, hδ, t, ht, e.symm⟩)⟩⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

omit [Nonempty S] in
/-- **Thin loops of a given class.**  A closed curve has the class of a loop with thin range, off
any finite subset of a thin set and based off the set. -/
theorem exists_thin_loop (g : C(Circle, S)) {T E : Set S} (hT : IsThin T) (hE : E.Finite)
    (hET : E ⊆ T) :
    ∃ γ : ℝ → S, Continuous γ ∧ γ 0 = γ 1 ∧ γ 0 ∉ T ∧ (∀ x, γ x ∉ E) ∧
      IsThin (chainSupport (Finsupp.single γ (1 : ℚ))) ∧
      chainClass (Finsupp.single γ (1 : ℚ)) = circleClass ℚ g := by
  have hTd : Dense Tᶜ := interior_eq_empty_iff_dense_compl.1 hT.2
  obtain ⟨D, hq, -⟩ := exists_disc (q := g 1) (U := (univ : Set S)) Filter.univ_mem
  obtain ⟨v, hvD, hvT⟩ := hTd.inter_open_nonempty _ D.isOpen_set ⟨g 1, hq⟩
  obtain ⟨μ, -⟩ := exists_path_in_disc_avoiding D finite_empty hvD hq (fun h => h.elim)
    fun h => h.elim
  let ρ : Path (g 1) (g 1) :=
    { toFun := fun t : I => g (Circle.exp ((t : ℝ) * (2 * π)))
      continuous_toFun := g.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
      source' := by simp
      target' := by simp [Circle.exp_two_pi] }
  obtain ⟨l, hl, hlE⟩ := exists_homotopic_avoiding hE ((μ.trans ρ).trans μ.symm)
    (fun h => hvT (hET h)) fun h => hvT (hET h)
  have hmem : ∀ s : I, l s ∈ Eᶜ := fun s h => disjoint_left.1 hlE (mem_range_self s) h
  let l' : Path (⟨v, fun h => hvT (hET h)⟩ : ↥Eᶜ) ⟨v, fun h => hvT (hET h)⟩ :=
    { toFun := fun s => ⟨l s, hmem s⟩
      continuous_toFun := l.continuous.subtype_mk _
      source' := Subtype.ext l.source
      target' := Subtype.ext l.target }
  obtain ⟨m, hm, hthin⟩ := exists_homotopic_thin hE l'
  set M := m.map continuous_subtype_val
  refine ⟨M.extend, M.continuous_extend, by simp, by simpa using hvT,
    fun x => ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := M.extend_range ▸ mem_range_self (f := M.extend) x
    rw [← hs]
    exact (m s).2
  · rw [chainSupport_single, Path.image_extend_of_subset _ Subset.rfl]
    exact hthin
  · rw [← chainClass_circle g 0]
    refine chainClass_single_eq M.continuous_extend
      (g.continuous.comp (Circle.exp.continuous.comp (by fun_prop))) (by simp)
      (by simp [arc_zero, arc_one, Circle.exp_two_pi]) fun u => ?_
    have e1 : turns u M.extend = turns u l.extend :=
      (turns_eq_of_homotopic u (hm.map ⟨_, continuous_subtype_val⟩)).symm.trans
        (turns_congr u fun x hx => by
          rw [uIcc_of_le zero_le_one] at hx
          rw [Path.extend_apply _ hx, Path.extend_apply _ hx]
          rfl)
    rw [e1, ← turns_eq_of_homotopic u hl, turns_trans, turns_trans, turns_symm]
    ring_nf
    refine turns_congr u fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [Path.extend_apply _ hx]
    simp [ρ, arc, mul_comm]

variable [CompactSpace S]

/-- **The functional of a thin cycle.** -/
theorem exists_functional {R : Chain S} (hR : IsCycle R) (hthin : IsThin (chainSupport R)) :
    ∃ L : (H1 S →ₗ[ℤ] ℚ) →ₗ[ℚ] ℚ,
      ∀ P, IsCycle P → AreApart P R → crossSum P R = L (chainClass P) := by
  obtain ⟨m, u, hm, hu⟩ := exists_dualMap hR hthin
  refine ⟨{ toFun := fun φ => φ (cls u) / m
            map_add' := fun φ ψ => by simp [add_div]
            map_smul' := fun r φ => by simp [mul_div_assoc] }, fun P hP hPR => ?_⟩
  show crossSum P R = chainClass P (cls u) / m
  rw [← hu P hP hPR, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hm)]

variable {d : ℕ} {b c : Fin d → Circle → S} {z : S}

omit [Nonempty S] in
/-- The circles of a dual pair span the classes. -/
theorem linearMap_ext_of_isDualPair {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d)
    (h : IsDualPair b c) (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z)
    {L L' : (H1 S →ₗ[ℤ] ℚ) →ₗ[ℚ] V}
    (hL : ∀ e (he : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e), e ∈ range b ∪ range c →
      L (circleClass ℚ (circleMap he)) = L' (circleClass ℚ (circleMap he))) : L = L' := by
  classical
  obtain ⟨v, hvb, hvc⟩ := h.exists_dual_classes hb hc
  obtain ⟨w, hwc, hwb⟩ := h.symm.exists_dual_classes hc hb
  have he : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Sum.elim b c k) := by
    rintro (k | k); exacts [hb.1 k, hc.1 k]
  set F : Fin d ⊕ Fin d → (H1 S →ₗ[ℤ] ℚ) := fun k => circleClass ℚ (circleMap (he k))
  have hFx : ∀ k l, F k (Sum.elim v w l) = if k = l then 1 else 0 := by
    rintro (k | k) (l | l) <;>
      simp [F, circleMap, hvb, hvc, hwb, hwc, apply_ite (Int.cast : ℤ → ℚ)]
  have hli : LinearIndependent ℚ F := Fintype.linearIndependent_iff.2 fun r hr l => by
    have := LinearMap.congr_fun hr (Sum.elim v w l)
    simpa [LinearMap.sum_apply, hFx, -Fintype.sum_sum_type] using this
  refine LinearMap.ext_on_range (hli.span_eq_top_of_card_eq_finrank' ?_) fun k => ?_
  · rw [hdim, Fintype.card_sum, Fintype.card_fin]
    omega
  · refine hL _ (he k) ?_
    rcases k with k | k
    exacts [Or.inl (mem_range_self k), Or.inr (mem_range_self k)]

section Form

variable (h : IsDualPair b c) (hb : IsAttachingFamily b z)
  (hc : IsAttachingFamily c z) [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)]
  (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d)

include h hb hc hdim in
/-- **Thin cycles of one class have one functional.** -/
theorem functional_eq_of_class {R R' : Chain S} (hR : IsCycle R) (hR' : IsCycle R')
    (hthin : IsThin (chainSupport R)) (hthin' : IsThin (chainSupport R'))
    (hcls : chainClass R = chainClass R') {L L' : (H1 S →ₗ[ℤ] ℚ) →ₗ[ℚ] ℚ}
    (hL : ∀ P, IsCycle P → AreApart P R → crossSum P R = L (chainClass P))
    (hL' : ∀ P, IsCycle P → AreApart P R' → crossSum P R' = L' (chainClass P)) : L = L' := by
  refine linearMap_ext_of_isDualPair hdim h hb hc fun e he _ => ?_
  obtain ⟨γ, hγ, hloop, h0, hE, hthinγ, hclsγ⟩ := exists_thin_loop (circleMap he)
    (hthin.union hthin') ((finite_chainEnds R).union (finite_chainEnds R'))
    (union_subset_union (chainEnds_subset R) (chainEnds_subset R'))
  have hP := isCycle_single hγ hloop 1
  have hap : AreApart (Finsupp.single γ (1 : ℚ)) R :=
    areApart_single (fun x _ h => hE x (Or.inl h)) (fun h => h0 (Or.inl h))
      (fun h => h0 (hloop ▸ Or.inl h))
  have hap' : AreApart (Finsupp.single γ (1 : ℚ)) R' :=
    areApart_single (fun x _ h => hE x (Or.inr h)) (fun h => h0 (Or.inr h))
      (fun h => h0 (hloop ▸ Or.inr h))
  obtain ⟨K, hK⟩ := exists_functional hP hthinγ
  rw [← hclsγ, ← hL _ hP hap, ← hL' _ hP hap', crossSum_swap hP.continuous hR.continuous hap,
    crossSum_swap hP.continuous hR'.continuous hap',
    hK R hR fun δ hδ η hη => endsApart_swap (hap η hη δ hδ),
    hK R' hR' fun δ hδ η hη => endsApart_swap (hap' η hη δ hδ), hcls]

omit [Nonempty S] [CompactSpace S] [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] in
/-- The count of two crossing circles is minus their intersection number. -/
theorem crossCount_circles [Nonempty S] {γ δ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (htr : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) :
    ∃ p q, EndsApart (arc γ p (p + 2 * π)) (arc δ q (q + 2 * π)) 0 1 0 1 ∧
      crossCount id (arc γ p (p + 2 * π)) (arc δ q (q + 2 * π)) =
        -algebraicIntersection γ δ := by
  have hA := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ) (fun _ => hγ)
    Subsingleton.pairwise
  have hB := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => δ) (fun _ => hδ)
    Subsingleton.pairwise
  have hX : Crosses (fun _ : Fin 1 => γ) fun _ : Fin 1 => δ := fun _ _ s t e h0 =>
    htr s t e (by simp [crossingSign, h0])
  obtain ⟨p, q, hp, hq⟩ := exists_avoidsAt hA hB hX 0 0
  have hp1 : AvoidsAt γ δ (p + 2 * π) := by simpa using hp.add_turns 1
  have hq1 : AvoidsAt δ γ (q + 2 * π) := by simpa using hq.add_turns 1
  have hap : EndsApart (arc γ p (p + 2 * π)) (arc δ q (q + 2 * π)) 0 1 0 1 :=
    endsApart_iff.2 ⟨fun x _ => by rw [arc_zero, arc_one]; exact ⟨(hq _).symm, (hq1 _).symm⟩,
      fun t _ => by rw [arc_zero, arc_one]; exact ⟨hp _, hp1 _⟩⟩
  refine ⟨p, q, hap, ?_⟩
  have hcγ : Continuous (γ ∘ Circle.exp) := hγ.isEmbedding.continuous.comp Circle.exp.continuous
  have hcδ : Continuous (δ ∘ Circle.exp) := hδ.isEmbedding.continuous.comp Circle.exp.continuous
  have hfull := pairIncrement_full_eq hA hB hX 0 0 hp hq
  have hcomp := pairIncrement_comp (γ := γ ∘ Circle.exp) (δ := δ ∘ Circle.exp) (a := 0) (b := 1)
    (c := 0) (d' := 1) hcγ hcδ (α := fun t => p + t * (p + 2 * π - p))
    (β := fun t => q + t * (q + 2 * π - q)) (by fun_prop) (by fun_prop)
    (fun x => by
      simp only [comp_apply, zero_mul, add_zero, one_mul, add_sub_cancel]
      exact ⟨(hq _).symm, (hq1 _).symm⟩)
    fun t => by
      simp only [comp_apply, zero_mul, add_zero, one_mul, add_sub_cancel]
      exact ⟨hp _, hp1 _⟩
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hcomp
  rw [hfull] at hcomp
  have e := crossCount_mul (f := id) continuous_id (hcγ.comp (by fun_prop :
    Continuous fun t : ℝ => p + t * (p + 2 * π - p))) (hcδ.comp (by fun_prop :
    Continuous fun t : ℝ => q + t * (q + 2 * π - q))) hap
  simp only [Function.id_comp] at e
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [Int.cast_neg]
  refine e.trans ?_
  rw [add_sub_cancel_left, add_sub_cancel_left] at *
  exact hcomp

variable {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)}

omit [CompactSpace S] [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] in
/-- A thin stand-in of a chain: its paths replaced by paths off a finite set with the same
ends. -/
theorem exists_thin_replacement {R : Chain S} (hR : IsCycle R) {E : Set S} (hE : E.Finite)
    (hRE : ∀ δ ∈ R.support, ∀ t ∈ Icc (0 : ℝ) 1, δ t ∉ E) :
    ∃ r : (ℝ → S) → ℝ → S, IsCycle (Finsupp.mapDomain r R) ∧
      IsThin (chainSupport (Finsupp.mapDomain r R)) ∧
      chainClass (Finsupp.mapDomain r R) = chainClass R ∧
      ∀ γ : ℝ → S, Continuous γ → γ 0 ∈ E → γ 1 ∈ E → ∀ δ ∈ R.support, EndsApart γ δ 0 1 0 1 →
        EndsApart γ (r δ) 0 1 0 1 ∧
          pairIncrement γ (r δ) 0 1 0 1 = pairIncrement γ δ 0 1 0 1 := by
  classical
  have hex : ∀ δ : ℝ → S, ∃ δ' : ℝ → S, δ ∈ R.support → Continuous δ' ∧ δ' 0 = δ 0 ∧ δ' 1 = δ 1 ∧
      IsThin (δ' '' Icc 0 1) ∧ (∀ u, turns u δ' = turns u δ) ∧
      ∀ γ : ℝ → S, Continuous γ → γ 0 ∈ E → γ 1 ∈ E → EndsApart γ δ 0 1 0 1 →
        EndsApart γ δ' 0 1 0 1 ∧ pairIncrement γ δ' 0 1 0 1 = pairIncrement γ δ 0 1 0 1 := by
    intro δ
    by_cases hδ : δ ∈ R.support
    swap
    · exact ⟨δ, fun h => absurd h hδ⟩
    have hδc := hR.continuous δ hδ
    let p : Path (⟨δ 0, hRE δ hδ 0 (left_mem_Icc.2 zero_le_one)⟩ : ↥Eᶜ)
        ⟨δ 1, hRE δ hδ 1 (right_mem_Icc.2 zero_le_one)⟩ :=
      { toFun := fun s : I => ⟨δ s, hRE δ hδ s s.2⟩
        continuous_toFun := (hδc.comp continuous_subtype_val).subtype_mk _
        source' := rfl
        target' := rfl }
    obtain ⟨p', hp', hthin⟩ := exists_homotopic_thin hE p
    set M := p'.map continuous_subtype_val
    have heq : EqOn δ (p.map continuous_subtype_val).extend (uIcc 0 1) := fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      rw [Path.extend_apply _ hx]
      rfl
    refine ⟨M.extend, fun _ => ⟨M.continuous_extend, M.extend_zero, M.extend_one, ?_,
      fun u => (turns_eq_of_homotopic u (hp'.map ⟨_, continuous_subtype_val⟩)).symm.trans
        (turns_congr u heq).symm, fun γ hγ hγ0 hγ1 hap => ?_⟩⟩
    · rw [Path.image_extend_of_subset _ Subset.rfl]
      exact hthin
    obtain ⟨a₁, a₂⟩ := endsApart_iff.1 hap
    have hE' : ∀ {q q' : ↥Eᶜ} (η : Path q q') (x : ℝ), (η.map continuous_subtype_val).extend x ∉ E :=
      fun η x => by
        obtain ⟨s, hs⟩ := (η.map continuous_subtype_val).extend_range ▸
          mem_range_self (f := (η.map continuous_subtype_val).extend) x
        rw [← hs]
        exact (η s).2
    have hM : ∀ (q' : Path (⟨δ 0, hRE δ hδ 0 (left_mem_Icc.2 zero_le_one)⟩ : ↥Eᶜ)
        ⟨δ 1, hRE δ hδ 1 (right_mem_Icc.2 zero_le_one)⟩),
        EndsApart γ (q'.map continuous_subtype_val).extend 0 1 0 1 := fun q' =>
      endsApart_iff.2 ⟨fun x hx => by
          rw [Path.extend_zero, Path.extend_one]; exact a₁ x hx,
        fun t _ => ⟨fun e => hE' q' t (e ▸ hγ0), fun e => hE' q' t (e ▸ hγ1)⟩⟩
    refine ⟨hM p', ?_⟩
    have hh := pairIncrement_eq_of_homotopic hp' hγ (fun h => h hγ0) (fun h => h hγ1)
      (fun t ht e => (a₁ t ht).1 e.symm) (fun t ht e => (a₁ t ht).2 e.symm)
    have hpc : ∀ q' : Path (⟨δ 0, hRE δ hδ 0 (left_mem_Icc.2 zero_le_one)⟩ : ↥Eᶜ)
        ⟨δ 1, hRE δ hδ 1 (right_mem_Icc.2 zero_le_one)⟩,
        (fun x => (q'.extend x : S)) = (q'.map continuous_subtype_val).extend := fun q' => by
      funext x
      simp [Path.extend, IccExtend]
    rw [hpc p, hpc p'] at hh
    rw [pairIncrement_congr (γ := γ) (δ := δ) hγ hγ hδc
        (p.map continuous_subtype_val).continuous_extend (eqOn_refl _ _) heq (hM p),
      pairIncrement_swap (p'.map continuous_subtype_val).continuous_extend hγ
        (endsApart_swap (hM p')),
      pairIncrement_swap (p.map continuous_subtype_val).continuous_extend hγ
        (endsApart_swap (hM p)), hh]
  choose r hr using hex
  have hcyc : IsCycle (Finsupp.mapDomain r R) := by
    refine ⟨fun γ hγ => ?_, fun f => ?_⟩
    · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hγ)
      exact (hr δ hδ).1
    · rw [← hR.boundary f, chainBoundary, Finsupp.linearCombination_mapDomain,
        Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
      exact Finsupp.sum_congr fun δ hδ => by simp [(hr δ hδ).2.1, (hr δ hδ).2.2.1]
  refine ⟨r, hcyc, ?_, LinearMap.ext fun x => ?_,
    fun γ hγ hγ0 hγ1 δ hδ hap => (hr δ hδ).2.2.2.2.2 γ hγ hγ0 hγ1 hap⟩
  · suffices ∀ F : Finset (ℝ → S), F ⊆ R.support →
        IsThin (⋃ δ ∈ F, r δ '' Icc (0 : ℝ) 1) by
      have hT := this R.support Subset.rfl
      have hsub : chainSupport (Finsupp.mapDomain r R) ⊆ ⋃ δ ∈ R.support, r δ '' Icc (0 : ℝ) 1 := by
        refine iUnion₂_subset fun η hη => ?_
        obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hη)
        exact subset_iUnion₂ (s := fun δ _ => r δ '' Icc (0 : ℝ) 1) δ hδ
      refine ⟨((Finsupp.mapDomain r R).support.finite_toSet.isCompact_biUnion fun η hη => ?_).isClosed,
        eq_empty_of_subset_empty ((interior_mono hsub).trans hT.2.le)⟩
      exact isCompact_Icc.image (hcyc.continuous η hη)
    intro F hF
    induction F using Finset.induction with
    | empty => exact ⟨by simp, by simp⟩
    | insert δ F hδ ih =>
      rw [Finset.set_biUnion_insert]
      exact ((hr δ (hF (Finset.mem_insert_self δ F))).2.2.2.1).union
        (ih fun η hη => hF (Finset.mem_insert_of_mem hη))
  · obtain ⟨u, rfl⟩ := cls_surjective x
    refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [chainClass_mul_eq hcyc, chainClass_mul_eq hR]
    change (Finsupp.mapDomain r R).sum (fun γ q => (q : ℂ) * turns u γ) = _
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; exact add_mul _ _ _)]
    exact Finset.sum_congr rfl fun δ hδ => by dsimp only; rw [(hr δ hδ).2.2.2.2.1]

include h hb hc hdim in
/-- **The functional of a circle** is the evaluation on its dual classes. -/
theorem functional_eq_of_circle {e : Circle → S} (he : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e)
    {v : H1 S} (hv : IsDualClass e v) {R : Chain S} (hR : IsCycle R)
    (hthin : IsThin (chainSupport R)) (hcls : chainClass R = circleClass ℚ (circleMap he))
    {L : (H1 S →ₗ[ℤ] ℚ) →ₗ[ℚ] ℚ}
    (hL : ∀ P, IsCycle P → AreApart P R → crossSum P R = L (chainClass P)) :
    L = evalClass v := by
  refine linearMap_ext_of_isDualPair hdim h hb hc fun δ hδ _ => ?_
  obtain ⟨δ', hδ', hhom, htr⟩ := exists_translate_transverse (g := fun _ : Fin 1 => e)
    (fun _ => he) hδ
  have hcl : circleClass ℚ (circleMap hδ) = circleClass ℚ (circleMap hδ') :=
    LinearMap.ext fun x => by
      rw [circleClass_apply, circleClass_apply, degree_eq_of_homotopic hhom]
  have htr' : ∀ s t, δ' s = e t → crossingSign δ' e s t ≠ 0 := fun s t h h0 =>
    htr 0 t s h.symm (by rw [Reflection.crossingSign_swap, h0, neg_zero])
  obtain ⟨p, q, hap, hcount⟩ := crossCount_circles hδ' he htr'
  set P := arc δ' p (p + 2 * π) with hPdef
  set A := arc e q (q + 2 * π) with hAdef
  have hPc : Continuous P := hδ'.isEmbedding.continuous.comp (Circle.exp.continuous.comp
    (by fun_prop))
  have hAc : Continuous A := he.isEmbedding.continuous.comp (Circle.exp.continuous.comp
    (by fun_prop))
  have hPl : P 0 = P 1 := by simp [P, arc_zero, arc_one, Circle.exp_add, Circle.exp_two_pi]
  have hAl : A 0 = A 1 := by simp [A, arc_zero, arc_one, Circle.exp_add, Circle.exp_two_pi]
  have hA := isCycle_single hAc hAl 1
  obtain ⟨r, hcyc, hthinA, hclsA, hrap⟩ := exists_thin_replacement hA (toFinite {P 0, P 1})
    fun η hη t ht => by
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hη)
      rintro (e | e)
      exacts [((endsApart_iff.1 hap).2 t ht).1 e.symm, ((endsApart_iff.1 hap).2 t ht).2 e.symm]
  rw [Finsupp.mapDomain_single] at hcyc hthinA hclsA
  obtain ⟨hap', hinc⟩ := hrap P hPc (Or.inl rfl) (Or.inr rfl) A
    (by rw [Finsupp.support_single _ one_ne_zero]; exact Finset.mem_singleton_self A) hap
  obtain ⟨K, hK⟩ := exists_functional hcyc hthinA
  have hKL : K = L := functional_eq_of_class h hb hc hdim hcyc hR hthinA hthin
    (by rw [hclsA, hcls]; exact chainClass_circle (circleMap he) q) hK hL
  have hP := isCycle_single hPc hPl 1
  have hval : K (chainClass (Finsupp.single P (1 : ℚ))) = -(algebraicIntersection δ' e : ℚ) := by
    rw [← hK _ hP (fun γ hγ η hη => by
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hγ)
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hη)
      exact hap')]
    refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [crossSum_single_mul hPc hcyc.continuous fun η hη => by
        obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hη)
        exact hap', Finsupp.support_single _ one_ne_zero, Finset.sum_singleton]
    have e2 := crossCount_mul (f := id) continuous_id hPc hAc hap
    simp only [Function.id_comp, hcount] at e2
    push_cast at e2 ⊢
    simp only [Finsupp.single_eq_same, Rat.cast_one, one_mul, hinc, ← e2]
  rw [show chainClass (Finsupp.single P (1 : ℚ)) = _ from chainClass_circle (circleMap hδ') p,
    hKL] at hval
  rw [hcl, hval, evalClass_apply, circleClass_apply, hv δ' hδ' fun s t h =>
    htr 0 s t h, ← Int.cast_neg, ← algebraicIntersection_swap]

include h hb hc hdim in
/-- **Apart cycles**: the crossing sum is minus the intersection form. -/
theorem crossSum_eq_neg_form (hQ : IsIntersectionForm ℚ Q) {P R : Chain S} (hP : IsCycle P)
    (hR : IsCycle R) (hPR : AreApart P R) :
    crossSum P R = -Q (chainClass P) (chainClass R) := by
  -- first make the second cycle thin
  obtain ⟨r, hcyc, hthin, hcls, hrap⟩ := exists_thin_replacement hR (finite_chainEnds P)
    fun δ hδ t ht => by
      intro hm
      obtain ⟨γ, hγ, e | e⟩ := mem_iUnion₂.1 hm
      exacts [((endsApart_iff.1 (hPR γ hγ δ hδ)).2 t ht).1 e.symm,
        ((endsApart_iff.1 (hPR γ hγ δ hδ)).2 t ht).2 e.symm]
  have hrap' : ∀ γ ∈ P.support, ∀ δ ∈ R.support, EndsApart γ (r δ) 0 1 0 1 ∧
      pairIncrement γ (r δ) 0 1 0 1 = pairIncrement γ δ 0 1 0 1 := fun γ hγ δ hδ =>
    hrap γ (hP.continuous γ hγ) (mem_iUnion₂.2 ⟨γ, hγ, Or.inl rfl⟩)
      (mem_iUnion₂.2 ⟨γ, hγ, Or.inr rfl⟩) δ hδ (hPR γ hγ δ hδ)
  have hap : AreApart P (Finsupp.mapDomain r R) := fun γ hγ η hη => by
    classical
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hη)
    exact (hrap' γ hγ δ hδ).1
  have hsame : crossSum P (Finsupp.mapDomain r R) = crossSum P R := by
    refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [crossSum_mul hP.continuous hcyc.continuous hap, crossSum_mul hP.continuous hR.continuous hPR]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    change (Finsupp.mapDomain r R).sum
      (fun δ q => (P γ : ℂ) * q * pairIncrement γ δ 0 1 0 1) = _
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
    exact Finset.sum_congr rfl fun δ hδ => by dsimp only; rw [(hrap' γ hγ δ hδ).2]
  obtain ⟨L, hL⟩ := exists_functional hcyc hthin
  rw [← hsame, hL P hP hap, ← hcls]
  -- evaluate the functional on the circles of the pair
  have key : L = -(Q.flip (chainClass (Finsupp.mapDomain r R))) := by
    refine linearMap_ext_of_isDualPair hdim h hb hc fun e he _ => ?_
    obtain ⟨γ, hγ, hloop, h0, hE, hthinγ, hclsγ⟩ := exists_thin_loop (circleMap he) hthin
      (finite_chainEnds _) (chainEnds_subset _)
    have hA := isCycle_single hγ hloop 1
    have hapA : AreApart (Finsupp.single γ (1 : ℚ)) (Finsupp.mapDomain r R) :=
      areApart_single (fun x _ => hE x) h0 (hloop ▸ h0)
    obtain ⟨K, hK⟩ := exists_functional hA hthinγ
    obtain ⟨v, hv, -⟩ := exists_isDualClass he
    have hKv := functional_eq_of_circle h hb hc hdim he hv hA hthinγ hclsγ hK
    have hform : Q (circleClass ℚ (circleMap he)) =
        evalClass v :=
      linearMap_ext_of_isDualPair hdim h hb hc fun δ hδ _ => by
        rw [hQ e δ he hδ v hv]; rfl
    show L _ = -(Q (circleClass ℚ (circleMap he)) (chainClass (Finsupp.mapDomain r R)))
    rw [hform, evalClass_apply,
      ← hclsγ, ← hL _ hA hapA, crossSum_swap hA.continuous hcyc.continuous hapA,
      hK _ hcyc fun δ hδ η hη => endsApart_swap (hapA η hη δ hδ), hKv,
      evalClass_apply]
  rw [key]
  rfl

include h hb hc hdim in
/-- **Pushable cycles**: the averaged pairing is minus the intersection form. -/
theorem pairing_eq_neg_form (hQ : IsIntersectionForm ℚ Q) {Φ : ℝ → S → S} {V : S → ℂ}
    (hΦ : IsPush Φ V) {s : ℝ} (hs : s ≠ 0) {W : Set S} {P R : Chain S}
    (hPW : IsPushable Φ s W P) (hRW : IsPushable Φ s W R) (hPb : ∀ f, chainBoundary f P = 0)
    (hRb : ∀ f, chainBoundary f R = 0) :
    pairing Φ s P R = -Q (chainClass P) (chainClass R) := by
  have hP : IsCycle P := ⟨fun γ hγ => (hPW γ hγ).continuous, hPb⟩
  have hR : IsCycle R := ⟨fun γ hγ => (hRW γ hγ).continuous, hRb⟩
  have one : ∀ t : ℝ, t ≠ 0 → (∀ γ ∈ P.support, IsPushablePath Φ t W γ) →
      (∀ δ ∈ R.support, IsPushablePath Φ t W δ) →
      crossSum P (Finsupp.mapDomain (Φ t ∘ ·) R) = -Q (chainClass P) (chainClass R) := by
    intro t ht hPt hRt
    obtain ⟨hcyc, hcls⟩ := chainClass_mapDomain hΦ.continuous hΦ.apply_zero t hR
    rw [crossSum_eq_neg_form h hb hc hdim hQ hP hcyc fun γ hγ η hη => ?_, hcls]
    classical
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hη)
    exact endsApart_push hΦ ht (hPt γ hγ) (hRt δ hδ)
  have hsum : ∀ t, crossSum P (Finsupp.mapDomain (Φ t ∘ ·) R) =
      ∑ γ ∈ P.support, ∑ δ ∈ R.support, P γ * R δ * (crossCount (Φ t) γ δ : ℚ) := fun t => by
    rw [crossSum, Finsupp.linearCombination_apply (l := P), Finsupp.sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [LinearMap.smul_apply, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun δ _ => by
      simp [smul_eq_mul, mul_assoc, crossCount]
  have e : pairing Φ s P R = (crossSum P (Finsupp.mapDomain (Φ s ∘ ·) R) +
      crossSum P (Finsupp.mapDomain (Φ (-s) ∘ ·) R)) / 2 := by
    simp only [hsum, pairing_apply, pairWeight, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    push_cast
    ring
  rw [e, one s hs hPW hRW, one (-s) (neg_ne_zero.2 hs) (fun γ hγ => (hPW γ hγ).neg)
    fun δ hδ => (hRW δ hδ).neg]
  exact add_self_div_two _

end Form

end FloerTheory.AbsoluteGrading
