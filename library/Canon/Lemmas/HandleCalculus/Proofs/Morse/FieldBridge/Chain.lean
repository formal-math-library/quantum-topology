/-
Families with finitely many times of connections are chains of steps between generic fields.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Confine
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Reparam

/-!
# Chains of steps through times of connections

At a time at which several transverse connections end at one zero of index two, let the parameter
vary in space so that it has its own value along each connection.  These values change sign one
after another, each time through a field with one single connection, and the last change meets
none.  So an ordered family with finitely many such times, none at the ends, joins its ends by
steps between generic fields.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.isFieldStep_uIcc`: any interval without connections;
* `HandleCalculus.Cerf.IsOrderedFamily.eqvGen_isFieldStep_acrossEnd`: across one time;
* `HandleCalculus.Cerf.IsOrderedFamily.eqvGen_isFieldStep`: finitely many times.
-/

noncomputable section

open Set Filter Metric Function Relation Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M} {c : Fin m → ℂ × ℂ → M}

namespace IsOrderedFamily

variable (F : IsOrderedFamily g a b W ψ c)
include F

/-- An interval without connections is one step. -/
theorem isFieldStep_uIcc {s t : ℝ}
    (hno : ∀ u ∈ uIcc s t, ∀ l k e, ¬IsConnection (ψ u) (c l) (c k) e) :
    IsFieldStep (W s) (W t) := by
  have h := (F.comp (σ := fun v : ℝ => s + v * (t - s)) (by fun_prop)).isFieldStep fun v hv =>
    hno _ ((convex_uIcc s t).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hv)
  simpa using h

/-- Steps arbitrarily close to a time extend over an interval with no other connections. -/
theorem eqvGen_of_eventually {u₀ ε : ℝ} (hε : 0 < ε)
    (hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), EqvGen IsFieldStep (W (u₀ - x)) (W (u₀ + x)))
    (hno : ∀ u, |u - u₀| ≤ ε → u ≠ u₀ → ∀ l k e, ¬IsConnection (ψ u) (c l) (c k) e) :
    EqvGen IsFieldStep (W (u₀ - ε)) (W (u₀ + ε)) := by
  obtain ⟨x, hx, hx0, hxε⟩ := (hev.and (Ioc_mem_nhdsGT hε)).exists
  refine EqvGen.trans _ _ _ (EqvGen.rel _ _ (F.isFieldStep_uIcc fun u hu => ?_))
    (EqvGen.trans _ _ _ hx (EqvGen.rel _ _ (F.isFieldStep_uIcc fun u hu => ?_)))
  · rw [uIcc_of_le (by linarith)] at hu
    exact hno u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by linarith [hu.2])
  · rw [uIcc_of_le (by linarith)] at hu
    exact hno u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by linarith [hu.1])

/-- Where the parameter is that of one member about a segment, the flows agree near it. -/
theorem eventually_flow_eq_of_mixed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {τ : P → M → ℝ} {φ : P → ℝ → M → M}
    (G : IsOrderedFamily g a b (fun y => mixedField W (τ y)) φ c) {v : P → ℝ} (hv : Continuous v)
    {U : Set M} (hU : IsOpen U) (hUτ : ∀ y, ∀ x ∈ U, τ y x = v y) {y₀ : P} {θ₀ t : ℝ} {l : Fin m}
    (hseg : ∀ s ∈ uIcc 0 t, ψ (v y₀) s (c l (0, (Circle.exp θ₀ : ℂ))) ∈ U) :
    ∀ᶠ z : P × ℝ in 𝓝 (y₀, θ₀), φ z.1 t (c l (0, (Circle.exp z.2 : ℂ))) =
      ψ (v z.1) t (c l (0, (Circle.exp z.2 : ℂ))) := by
  have hd : ((0 : ℂ), (Circle.exp θ₀ : ℂ)) ∈ boxDomain :=
    ⟨by simp, (Circle.norm_coe _).trans_lt one_lt_two⟩
  have hx : ContinuousAt (fun z : P × ℝ => c l (0, (Circle.exp z.2 : ℂ))) (y₀, θ₀) :=
    ContinuousAt.comp' ((F.isFlowBox 0 l).isLocalDiffeomorphAt _ hd).contMDiffAt.continuousAt
      (continuous_const.prodMk (continuous_subtype_val.comp
        (Circle.exp.continuous.comp continuous_snd))).continuousAt
  have hin : ∀ᶠ z : P × ℝ in 𝓝 (y₀, θ₀), ∀ s ∈ uIcc 0 t,
      ψ (v z.1) s (c l (0, (Circle.exp z.2 : ℂ))) ∈ U :=
    isCompact_uIcc.eventually_forall_of_forall_eventually
      (P := fun (z : P × ℝ) s => ψ (v z.1) s (c l (0, (Circle.exp z.2 : ℂ))) ∈ U) fun s hs =>
      (ContinuousAt.comp' (g := fun q : ℝ × ℝ × M => ψ q.1 q.2.1 q.2.2)
        (f := fun q : (P × ℝ) × ℝ => (v q.1.1, q.2, c l (0, (Circle.exp q.1.2 : ℂ))))
        (x := ((y₀, θ₀), s)) (F.smooth.contMDiff_flow F.isFlow).continuous.continuousAt
        ((hv.comp continuous_fst.fst).continuousAt.prodMk (continuous_snd.continuousAt.prodMk
          (hx.comp' (f := Prod.fst) (x := ((y₀, θ₀), s))
            continuous_fst.continuousAt)))).eventually_mem (hU.mem_nhds (hseg s hs))
  filter_upwards [hin] with z hz
  exact mixedField_flow_eq (F.isFlow _) (G.isFlow _) (G.pseudo _).contMDiff_field
    fun s hs => hUτ _ _ (hz s hs)

/-- Where the parameter is that of one member about the segment of a transverse connection, the
connection is met exactly at the value of its time. -/
theorem eventually_isConnection_mixed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {τ : P → M → ℝ} {φ : P → ℝ → M → M}
    (G : IsOrderedFamily g a b (fun y => mixedField W (τ y)) φ c) {v : P → ℝ} (hv : Continuous v)
    {U : Set M} (hU : IsOpen U) (hUτ : ∀ y, ∀ x ∈ U, τ y x = v y) {y₀ : P} {u₀ θ₀ t : ℝ}
    {l k : Fin m} {γ : ℝ × ℝ → ℂ × ℂ} (hy₀ : v y₀ = u₀)
    (hc : IsConnection (ψ u₀) (c l) (c k) (Circle.exp θ₀ : ℂ))
    (hγ : ContDiffAt ℝ ∞ γ (u₀, θ₀)) (hγ0 : γ (u₀, θ₀) ∈ boxDomain) (hγ2 : (γ (u₀, θ₀)).2 = 0)
    (hev : ∀ᶠ q in 𝓝 (u₀, θ₀), c k (γ q) = ψ q.1 t (c l (0, (Circle.exp q.2 : ℂ))))
    (hbij : Bijective (fderiv ℝ (fun q => (γ q).2) (u₀, θ₀)))
    (hseg : ∀ s ∈ uIcc 0 t, ψ u₀ s (c l (0, (Circle.exp θ₀ : ℂ))) ∈ U) :
    ∀ᶠ z : P × ℝ in 𝓝 (y₀, θ₀),
      φ z.1 t (c l (0, (Circle.exp z.2 : ℂ))) = ψ (v z.1) t (c l (0, (Circle.exp z.2 : ℂ))) ∧
      (IsConnection (φ z.1) (c l) (c k) (Circle.exp z.2 : ℂ) ↔ v z.1 = u₀ ∧ z.2 = θ₀) := by
  have hflow : ∀ᶠ z : P × ℝ in 𝓝 (y₀, θ₀),
      φ z.1 t (c l (0, (Circle.exp z.2 : ℂ))) = ψ (v z.1) t (c l (0, (Circle.exp z.2 : ℂ))) :=
    F.eventually_flow_eq_of_mixed G hv hU hUτ fun s hs => hy₀.symm ▸ hseg s hs
  set σ : P × ℝ → ℝ × ℝ := fun z => (v z.1, z.2)
  have hσ : Continuous σ := (hv.comp continuous_fst).prodMk continuous_snd
  have hσ0 : σ (y₀, θ₀) = (u₀, θ₀) := by simp [σ, hy₀]
  have hlim : Tendsto σ (𝓝 (y₀, θ₀)) (𝓝 (u₀, θ₀)) := hσ0 ▸ hσ.tendsto _
  have hG := G.eventually_isConnection_iff (k := k) (γ := γ ∘ σ)
    (ContinuousAt.comp (by rw [hσ0]; exact hγ.continuousAt) hσ.continuousAt)
    (by rw [comp_apply, hσ0]; exact hγ0) (by rw [comp_apply, hσ0]; exact hγ2)
    ((hflow.and (hlim.eventually hev)).mono fun z hz => hz.2.trans hz.1.symm)
  filter_upwards [hflow, hG,
    hlim.eventually (F.eventually_isConnection_iff hγ.continuousAt hγ0 hγ2 hev),
    hlim.eventually (F.eventually_eq_of_transverse ⟨t, γ, hγ, hγ0, hγ2, hev, hbij⟩)]
    with z h1 h2 h3 h4
  refine ⟨h1, ?_⟩
  rw [h2, comp_apply, ← h3]
  refine ⟨fun h => Prod.mk.inj (h4 h), fun h => ?_⟩
  simp only [σ, h.1, h.2]
  exact hc

/-- Across a time at which all connections end at one zero, each transversely. -/
theorem eqvGen_isFieldStep_acrossEnd {u₀ : ℝ} {k₀ : Fin m}
    (hone : ∀ l k e, IsConnection (ψ u₀) (c l) (c k) e → k = k₀)
    (htr : ∀ l θ, IsConnection (ψ u₀) (c l) (c k₀) (Circle.exp θ : ℂ) →
      IsTransverseConnection ψ (c l) (c k₀) (u₀, θ)) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), EqvGen IsFieldStep (W (u₀ - x)) (W (u₀ + x)) := by
  classical
  set S := {p : Fin m × Circle | IsConnection (ψ u₀) (c p.1) (c k₀) (p.2 : ℂ)}
  have : Finite S := (F.finite_connections hone htr).to_subtype
  have : Fintype S := Fintype.ofFinite S
  choose θ hθ using fun i : S => Circle.exp_surjective i.1.2
  have hc : ∀ i : S, IsConnection (ψ u₀) (c i.1.1) (c k₀) (Circle.exp (θ i) : ℂ) := fun i => by
    rw [hθ]
    exact i.2
  choose t γ hγ hγ0 hγ2 hev hbij using fun i => htr _ _ (hc i)
  set K : S → Set M := fun i =>
    (fun s => ψ u₀ s (c i.1.1 (0, (Circle.exp (θ i) : ℂ)))) '' uIcc 0 (t i)
  have hK : ∀ i, IsCompact (K i) := fun i => isCompact_uIcc.image
    ((F.isFlow u₀).continuous.comp (continuous_id.prodMk continuous_const))
  have hd : Pairwise fun i j => Disjoint (K i) (K j) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, -, rfl⟩ ⟨s', -, e⟩
    have h : ψ u₀ (-s' + s) (c i.1.1 (0, (Circle.exp (θ i) : ℂ))) =
        c j.1.1 (0, (Circle.exp (θ j) : ℂ)) := by
      simp only at e
      rw [(F.isFlow u₀).map_add, ← e, ← (F.isFlow u₀).map_add, neg_add_cancel,
        (F.isFlow u₀).map_zero]
    obtain ⟨-, h1, h2⟩ := F.eq_of_flow_eq (Circle.norm_coe _) (Circle.norm_coe _) h
    rw [hθ, hθ] at h2
    exact hij (Subtype.ext (Prod.ext h1 (Subtype.ext h2)))
  obtain ⟨ρ, hρ, hρK⟩ := exists_separating_bumps hK hd
  choose U hUo hKU hU using fun i => eventually_nhdsSet_iff_exists.1 (hρK i)
  let τ : ℝ × (S → ℝ) → M → ℝ := fun y x => u₀ + y.1 + ∑ j, ρ j x * (y.2 j - y.1)
  have hy : ∀ f : ℝ × (S → ℝ) → ℝ, ContDiff ℝ ∞ f →
      ContMDiff (𝓘(ℝ, ℝ × (S → ℝ)).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        fun q : (ℝ × (S → ℝ)) × M => f q.1 := fun f hf => hf.contMDiff.comp contMDiff_fst
  have hτ : ContMDiff (𝓘(ℝ, ℝ × (S → ℝ)).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
      fun q : (ℝ × (S → ℝ)) × M => τ q.1 q.2 :=
    (hy (fun y => u₀ + y.1) (by fun_prop)).add (contMDiff_finsetSum fun j _ =>
      ((hρ j).comp contMDiff_snd).mul (hy (fun y => y.2 j - y.1) (by fun_prop)))
  obtain ⟨φ, G⟩ := F.exists_mixed hτ
  have hτU : ∀ i, ∀ y, ∀ x ∈ U i, τ y x = u₀ + y.2 i := fun i y x hx => by
    simp [τ, hU i x hx]
  have hφ0 : φ 0 = ψ u₀ := funext fun s => funext fun x =>
    mixedField_flow_eq (F.isFlow u₀) (G.isFlow 0) (G.pseudo 0).contMDiff_field
      fun r _ => by simp [τ]
  have hloc : ∀ i : S, ∀ᶠ z : (ℝ × (S → ℝ)) × ℝ in 𝓝 (0, θ i),
      (φ z.1 (t i) (c i.1.1 (0, (Circle.exp z.2 : ℂ))) =
        ψ (u₀ + z.1.2 i) (t i) (c i.1.1 (0, (Circle.exp z.2 : ℂ)))) ∧
      (IsConnection (φ z.1) (c i.1.1) (c k₀) (Circle.exp z.2 : ℂ) ↔
        z.1.2 i = 0 ∧ z.2 = θ i) := fun i =>
    (F.eventually_isConnection_mixed G (v := fun y => u₀ + y.2 i) (by fun_prop) (hUo i) (hτU i)
      (y₀ := 0) (by simp) (hc i) (hγ i) (hγ0 i) (hγ2 i) (hev i) (hbij i)
      fun s hs => hKU i ⟨s, hs, rfl⟩).mono fun z hz => ⟨hz.1, hz.2.trans (by simp)⟩
  choose pa hpa pb hpb hab using fun i => eventually_prod_iff.1
    (nhds_prod_eq (x := (0 : ℝ × (S → ℝ))) (y := θ i) ▸ (hloc i).eventually_nhds)
  choose B hBs hBo hθB using fun i => (_root_.mem_nhds_iff.1 (hpb i) :
    ∃ s ⊆ {θ' | pb i θ'}, IsOpen s ∧ θ i ∈ s)
  have hmem : ∀ᶠ y in 𝓝 (0 : ℝ × (S → ℝ)), ∀ l k (z : Circle),
      IsConnection (φ y) (c l) (c k) (z : ℂ) →
        k = k₀ ∧ (l, z) ∈ ⋃ i : S, {i.1.1} ×ˢ (Circle.exp '' B i) := by
    refine G.eventually_connection_mem (fun l k e h => hone l k e (hφ0 ▸ h))
      (isOpen_iUnion fun i => (isOpen_discrete _).prod
        (isLocalHomeomorph_circleExp.isOpenMap _ (hBo i))) fun l z h => ?_
    refine mem_iUnion.2 ⟨⟨(l, z), show IsConnection _ _ _ _ from hφ0 ▸ h⟩, rfl, ?_⟩
    exact ⟨_, hθB _, hθ _⟩
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 (hmem.and (eventually_all.2 hpa))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hball : ∀ (x : ℝ) (f : S → ℝ), |x| ≤ ε → (∀ j, |f j| ≤ ε) → (x, f) ∈ ball 0 δ :=
    fun x f hx hf => mem_ball_zero_iff.2 (max_lt (hx.trans_lt hε.2)
      ((pi_norm_lt_iff hδ).2 fun j => (hf j).trans_lt hε.2))
  -- the connections of the mixed fields are those of the values which vanish
  have hiff : ∀ x f, |x| ≤ ε → (∀ j, |f j| ≤ ε) → ∀ l k e,
      IsConnection (φ (x, f)) (c l) (c k) e →
        k = k₀ ∧ ∃ i : S, f i = 0 ∧ l = i.1.1 ∧ e = (Circle.exp (θ i) : ℂ) :=
    fun x f hx hf l k e he => by
      obtain ⟨hm, hp⟩ := hgood _ (hball x f hx hf)
      obtain ⟨rfl, hin⟩ := hm l k ⟨e, mem_sphere_zero_iff_norm.2 he.1⟩ he
      obtain ⟨i, hl, θ', hθ', hz⟩ := mem_iUnion.1 hin
      obtain rfl : l = i.1.1 := hl
      have hz' : (Circle.exp θ' : ℂ) = e := congrArg Subtype.val hz
      obtain ⟨h1, h2⟩ := (hab i (hp i) (hBs i hθ')).self_of_nhds.2.1 (hz'.symm ▸ he)
      exact ⟨rfl, i, h1, rfl, hz'.symm.trans (by rw [show θ' = θ i from h2])⟩
  have hno : ∀ x f, |x| ≤ ε → (∀ j, |f j| ≤ ε) → (∀ j, f j ≠ 0) → ∀ l k e,
      ¬IsConnection (φ (x, f)) (c l) (c k) e := fun x f hx hf hf0 l k e he =>
    let ⟨_, i, hi, _⟩ := hiff x f hx hf l k e he
    hf0 i hi
  have hconst : ∀ x : ℝ, mixedField W (τ (x, fun _ => x)) = W (u₀ + x) := fun x => by
    rw [show τ (x, fun _ => x) = fun _ => u₀ + x by funext q; simp [τ], mixedField_const]
  let y : Finset S → S → ℝ := fun T j => if j ∈ T then ε else -ε
  have hyabs : ∀ T j, |y T j| ≤ ε := fun T j => by
    simp only [y]
    split_ifs <;> simp [abs_of_pos hε.1]
  have hyne : ∀ T j, y T j ≠ 0 := fun T j => by
    simp only [y]
    split_ifs <;> simp [hε.1.ne']
  have hneg : |-ε| ≤ ε := by rw [abs_neg, abs_of_pos hε.1]
  have hflip : ∀ T : Finset S, EqvGen IsFieldStep
      (mixedField W (τ (-ε, y ∅))) (mixedField W (τ (-ε, y T))) := fun T => by
    induction T using Finset.induction_on with
    | empty => exact EqvGen.refl _
    | @insert j T hj ih =>
      refine EqvGen.trans _ _ _ ih ?_
      let σ : ℝ → ℝ × (S → ℝ) := fun v => (-ε, fun i => if i = j then v else y T i)
      have hσ : ContDiff ℝ ∞ σ := contDiff_const.prodMk (contDiff_pi.2 fun i => by
        by_cases hi : i = j <;> simp only [hi, if_true, if_false] <;> fun_prop)
      have H := G.comp hσ
      have hσabs : ∀ v, |v| ≤ ε → ∀ i, |(σ v).2 i| ≤ ε := fun v hv i => by
        simp only [σ]
        split_ifs
        exacts [hv, hyabs T i]
      have hz : |(0 : ℝ)| ≤ ε := by simp [hε.1.le]
      obtain ⟨hm, hp⟩ := hgood _ (hball _ _ hneg (hσabs 0 hz))
      have hflow := (hab j (hp j) (hBs j (hθB j))).mono fun _ h => h.1
      have hconn : IsConnection (φ (σ 0)) (c j.1.1) (c k₀) (Circle.exp (θ j) : ℂ) :=
        (hab j (hp j) (hBs j (hθB j))).self_of_nhds.2.2 ⟨by simp [σ], rfl⟩
      have hcross := H.eqvGen_isFieldStep_across hconn (fun l k e he => by
          obtain ⟨rfl, i, hi, rfl, rfl⟩ := hiff _ _ hneg (hσabs 0 hz) l k e he
          obtain rfl : i = j := by
            by_contra hij
            exact hyne T i (by simpa [σ, hij] using hi)
          exact ⟨rfl, rfl, rfl⟩)
        ⟨t j, fun q => γ j (q + (u₀, 0)), ?_, by simpa using hγ0 j, by simpa using hγ2 j, ?_, ?_⟩
      · have hσε := H.eqvGen_of_eventually hε.1 hcross fun v hv hv0 l k e =>
          hno _ _ hneg (hσabs v (by simpa using hv)) (fun i => by
            simp only [σ]
            split_ifs
            exacts [hv0, hyne T i]) l k e
        have e1 : σ (0 - ε) = (-ε, y T) := Prod.ext rfl (funext fun i => by
          by_cases hi : i = j
          · subst hi
            simp [σ, y, hj]
          · simp [σ, hi])
        have e2 : σ (0 + ε) = (-ε, y (insert j T)) := Prod.ext rfl (funext fun i => by
          by_cases hi : i = j
          · subst hi
            simp [σ, y]
          · simp [σ, y, hi])
        simpa only [e1, e2] using hσε
      · exact (show ContDiffAt ℝ ∞ (γ j) ((0, θ j) + (u₀, 0)) by simpa using hγ j).comp
          ((0 : ℝ), θ j) (f := fun q : ℝ × ℝ => q + (u₀, 0)) (contDiffAt_id.add contDiffAt_const)
      · have h1 : Tendsto (fun q : ℝ × ℝ => q + (u₀, 0)) (𝓝 (0, θ j)) (𝓝 (u₀, θ j)) := by
          simpa using (continuous_add_const ((u₀, 0) : ℝ × ℝ)).tendsto ((0 : ℝ), θ j)
        have h2 : Tendsto (fun q : ℝ × ℝ => (σ q.1, q.2)) (𝓝 (0, θ j)) (𝓝 (σ 0, θ j)) :=
          ((hσ.continuous.comp continuous_fst).prodMk continuous_snd).tendsto ((0 : ℝ), θ j)
        filter_upwards [h1.eventually (hev j), h2.eventually hflow] with q hq1 hq2
        rw [hq1, hq2]
        simp [σ, add_comm]
      · rw [fderiv_comp_add_right (f := fun q => (γ j q).2)]
        simpa using hbij j
  have hall : y Finset.univ = fun _ => ε := funext fun j => by simp [y]
  have hempty : y ∅ = fun _ => -ε := funext fun j => by simp [y]
  have hlast : IsFieldStep (mixedField W (τ (-ε, fun _ => ε)))
      (mixedField W (τ (ε, fun _ => ε))) :=
    (G.comp (σ := fun x : ℝ => (x, fun _ : S => ε)) (by fun_prop)).isFieldStep_uIcc
      fun x hx => hno x _ (abs_le.2 (by rwa [uIcc_of_le (by linarith [hε.1]), mem_Icc] at hx))
        (fun _ => (abs_of_pos hε.1).le) fun _ => hε.1.ne'
  have hflip' := hflip Finset.univ
  rw [hempty, hall] at hflip'
  have h := EqvGen.trans _ _ _ hflip' (EqvGen.rel _ _ hlast)
  rwa [hconst, hconst, ← sub_eq_add_neg] at h

/-- An ordered family with finitely many times of transverse connections, each to one zero, none
at the ends, joins its ends by steps between generic fields. -/
theorem eqvGen_isFieldStep
    (hfin : {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ l k e, IsConnection (ψ u) (c l) (c k) e}.Finite)
    (h0 : ∀ l k e, ¬IsConnection (ψ 0) (c l) (c k) e)
    (h1 : ∀ l k e, ¬IsConnection (ψ 1) (c l) (c k) e)
    (hone : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l k e l' k' e', IsConnection (ψ u) (c l) (c k) e →
      IsConnection (ψ u) (c l') (c k') e' → k = k')
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l k θ, IsConnection (ψ u) (c l) (c k) (Circle.exp θ : ℂ) →
      IsTransverseConnection ψ (c l) (c k) (u, θ)) :
    EqvGen IsFieldStep (W 0) (W 1) := by
  classical
  suffices key : ∀ B : Finset ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ l k e, ¬IsConnection (ψ s) (c l) (c k) e) →
      (∀ u ∈ Icc s 1, (∃ l k e, IsConnection (ψ u) (c l) (c k) e) → u ∈ B) →
      EqvGen IsFieldStep (W s) (W 1) from
    key hfin.toFinset 0 (left_mem_Icc.2 zero_le_one) h0 fun u hu h => hfin.mem_toFinset.2 ⟨hu, h⟩
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro s hs hs0 hB
    set B' := B.filter fun u => u ∈ Icc s 1 ∧ ∃ l k e, IsConnection (ψ u) (c l) (c k) e
    rcases B'.eq_empty_or_nonempty with hem | hne
    · refine EqvGen.rel _ _ (F.isFieldStep_uIcc fun u hu l k e he => ?_)
      rw [uIcc_of_le hs.2] at hu
      exact Finset.eq_empty_iff_forall_notMem.1 hem u
        (Finset.mem_filter.2 ⟨hB u hu ⟨l, k, e, he⟩, hu, l, k, e, he⟩)
    obtain ⟨hmB, hmI, l, k, e, he⟩ := Finset.mem_filter.1 (B'.min'_mem hne)
    set u := B'.min' hne
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hmI.1, hmI.2⟩
    have hsu : s < u := hmI.1.lt_of_ne fun h => hs0 l k e (h ▸ he)
    have hu1 : u < 1 := hmI.2.lt_of_ne fun h => h1 l k e (h ▸ he)
    have hcross := F.eqvGen_isFieldStep_acrossEnd (u₀ := u)
      (fun l' k' e' h => hone u hu01 l' k' e' l k e h he) fun l' θ => htr u hu01 l' k θ
    have hiso : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ v ∈ B, v ≠ u → x < |v - u| :=
      B.eventually_all.2 fun v _ => by
        rcases eq_or_ne v u with rfl | hvu
        · exact Eventually.of_forall fun _ h => absurd rfl h
        · exact (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hvu))).filter_mono
            nhdsWithin_le_nhds |>.mono fun _ h _ => h
    obtain ⟨x, ⟨hx, hxB⟩, hx0, hxs, hx1⟩ := ((hcross.and hiso).and
      (show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < u - s ∧ x < 1 - u from
        Eventually.and self_mem_nhdsWithin (((eventually_lt_nhds (sub_pos.2 hsu)).and
          (eventually_lt_nhds (sub_pos.2 hu1))).filter_mono nhdsWithin_le_nhds))).exists
    have hbefore : IsFieldStep (W s) (W (u - x)) := F.isFieldStep_uIcc fun v hv l' k' e' h => by
      rw [uIcc_of_le (by linarith)] at hv
      have hv' : v ∈ Icc s 1 := ⟨hv.1, by linarith [hv.2]⟩
      have := B'.min'_le v (Finset.mem_filter.2 ⟨hB v hv' ⟨l', k', e', h⟩, hv', l', k', e', h⟩)
      linarith [hv.2]
    have hgood : ∀ l' k' e', ¬IsConnection (ψ (u + x)) (c l') (c k') e' := fun l' k' e' h => by
      have := hxB (u + x) (hB _ ⟨by linarith, by linarith⟩ ⟨l', k', e', h⟩) (by linarith)
      simp [abs_of_pos hx0] at this
    refine EqvGen.trans _ _ _ (EqvGen.rel _ _ hbefore) (EqvGen.trans _ _ _ hx
      (ih (B.erase u) (Finset.erase_ssubset hmB) (u + x) ⟨by linarith [hs.1], by linarith⟩ hgood
        fun v hv h => Finset.mem_erase.2 ⟨by linarith [hv.1], hB v ⟨by linarith [hv.1], hv.2⟩ h⟩))

end IsOrderedFamily

end HandleCalculus.Cerf

end
