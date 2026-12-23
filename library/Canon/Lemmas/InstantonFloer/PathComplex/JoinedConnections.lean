/-
Connections over a cobordism of links which are joined to paths of connections over its ends.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.JoinedEnds
import Canon.Lemmas.InstantonFloer.PathComplex.Terms
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedFields

/-!
# Connections over a cobordism joined to paths over its ends

A connection over a cobordism of links with an arc is followed by a path of connections over the
outgoing end, or it follows one over the incoming end.  Transport of the linearised operators
between two such connections compares the framings of four operators.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.exists_joined`: **a path is joined to an end.**
* `FurtherProofs.Orbifold.isTransportSign_paths_iff`: **transport between joined connections.**
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsSplitting component pathForm liftForm readForm readPath)
open OrbifoldSpace (Cover)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} [T2Space X] {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {Q : Family F Λ} {l : Λ} {A A' : PairPath}
  {a a' : X → FormSpace}

/-- **A path is joined to an end** of a connection over a cobordism.  It is constant outside of a
bounded interval. -/
theorem IsCobordism.exists_joined {κ : Type*} [Finite κ] {N : κ → SliceDatum (𝓡 3)} {ς : κ → ℝ}
    {W : F.Ends N ς} {k : κ} {V' : Set ℍ[ℝ]} {G' R' : Gram} {M θ β : Form}
    {r' : (N k).Slice → ℍ[ℝ]} {c D : ℝ} [CompactSpace (Cover (𝓡 3) (N k).Slice)]
    (h : IsCobordism V G A₀ R F r) (hk : W.IsReadAt k V R r V' R' r' c)
    (h' : IsSphere V' G' M R' (N k).bundle r') (hQ : Q.IsCylindrical W) (hl : Q.metric l = 1)
    (ha : F.theory.IsField a) (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    {B B' : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : W.HasLimits B a)
    (hβ : β ∈ configurationSpace V' G' M) (hBk : B k = toForm V' R' r' (N k).bundle (β - M))
    (hBk' : B' k = toForm V' R' r' (N k).bundle (θ - M)) (hB' : ∀ j, j ≠ k → B' j = B j)
    {C : ℝ → Form} (hC : (N k).bundle.IsConnectionPath fun t =>
      toForm V' R' r' (N k).bundle (C t - M)) (h₀ : ∀ t, ς k * t ≤ -D → C t = β)
    (h₁ : ∀ t, D ≤ ς k * t → C t = θ) {K : ℝ →ᵇ (N k).ZeroTerm}
    (hK : ∀ t, K t = (N k).term.limitTerm (hC.isConnection t)) :
    ∃ x : ℝ → X → FormSpace, (∀ᶠ t in atTop, F.theory.IsField (x t) ∧ W.HasLimits B' (x t) ∧
        ∀ z, (r z).2 ∈ V (r z).1 →
          x t z = readPath R r (A + (fun s => (0, C (s - ς k * t) - β)) - A₀) z) ∧
      IsSplitting atTop (W.pieces k) (fun s => Q.operator l (x (2 * s + 3 + ς k * c)))
        ((Q.operator l a).prodMap ((N k).line K)) := by
  obtain ⟨u, hu, hs⟩ := hB.exists_joined hQ hl ha (hBk ▸ h'.isConnection_toForm hβ) hC (R := D)
    (B' := B') (fun t ht => by rw [h₀ t ht, hBk]) (fun t ht => by rw [h₁ t ht, hBk']) hB' c
  refine ⟨fun t => a + u t, ?_, ?_⟩
  · filter_upwards [hu, eventually_ge_atTop (D + ς k * c)] with t ⟨h1, h2, h3, h4⟩ ht
    refine ⟨h1, h2, fun z hz => ?_⟩
    rw [add_sub_right_comm, InstantonKnot.readPath_add, Pi.add_apply, hA z hz]
    refine congrArg (_ + ·) ?_
    have hk' := W.sign_mul_self k
    rcases lt_or_ge 0 (ς k * ((r z).1 - c)) with h5 | h5
    · obtain ⟨y, hy, hyz⟩ := hk.exists_map_eq h.injective h'.subset_range h5 hz
        (sub_add_cancel _ _).symm
      obtain ⟨s, hs⟩ : ∃ s, (r z).1 - c = s := ⟨_, rfl⟩
      rw [hs] at h5 hyz
      have hy' : r' y ∈ V' := by
        rw [hy, ← hk.slice_eq s h5, ← hs, sub_add_cancel]
        exact hz
      rw [← hyz, h3 (s, y) h5, hk.readPath_map (p := (s, y)) h5 hy']
      refine PiLp.ext (Fin.cases rfl fun i => ?_)
      have h6 : (toForm V' R' r' (N k).bundle (C (s + c - ς k * t) - M) y - B k y) i =
          readForm R' r' (C (s + c - ς k * t) - β) y i := by
        rw [hBk, toForm_apply _ hy', toForm_apply _ hy']
        simp [readForm, ← Finset.sum_sub_distrib, ← smul_sub]
      exact h6
    · have h6 : z ∉ (W.endAt k).map.target := fun h6 => by
        have h7 := ((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target h6)
        have h8 := congrArg Prod.fst (hk.map_eq _ h7)
        rw [(W.endAt k).map.right_inv h6] at h8
        rw [h8, add_sub_cancel_right] at h5
        exact h5.not_gt h7
      have h7 : C ((r z).1 - ς k * t) = β := h₀ _ (by
        rw [mul_sub, ← mul_assoc, hk', one_mul]
        linarith)
      rw [h4 z h6]
      refine PiLp.ext fun μ => ?_
      simp only [readPath]
      refine (Finset.sum_eq_zero fun ν _ => ?_).symm
      refine Fin.cases ?_ (fun i => ?_) ν
      · exact smul_zero _
      · simp [component, h7]
  · rw [← SliceDatum.operator_eq_line hC ⟨hC.isConnection_pathForm,
      QuaternionBundle.Ends.exists_norm_pathForm_le (W.sign_mul_self k) hC (R := D)
        (fun t ht => by rw [h₀ t ht]) fun t ht => by rw [h₁ t ht]⟩ hK]
    exact hs

variable {𝒮 : BordismSpaces F V G R r} {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {c : Fin 1 ⊕ Fin 1 → ℝ}
  {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {𝒮₁ : WeightedSpaces N₁ V₁ G₁} {𝒮₀ : WeightedSpaces N₀ V₀ G₀}
  {θ₁ θ₀ β₁ β₀ : Form} {K₁ : ℝ →ᵇ N₁.ZeroTerm} {K₀ : ℝ →ᵇ N₀.ZeroTerm}

open QuaternionBundle.Cobordism (bothForms)

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] in
/-- The line through two connections of the cobordism. -/
private theorem readPath_line (u v : PairPath) (ρ : ℝ) (x : X) :
    readPath R r u x + ρ • (readPath R r v x - readPath R r u x) =
      readPath R r ((1 - ρ) • u + ρ • v) x := by
  refine PiLp.ext fun μ => ?_
  have h1 (w : PairPath) (ν : Fin 4) : readPath R r w x ν =
      ∑ i, R (r x).1 (r x).2 ν i • component w i (r x).1 (r x).2 := rfl
  have h2 (i : Fin 4) : component ((1 - ρ) • u + ρ • v) i (r x).1 (r x).2 =
      (1 - ρ) • component u i (r x).1 (r x).2 + ρ • component v i (r x).1 (r x).2 :=
    Fin.cases rfl (fun _ => rfl) i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, h1, h2, smul_add,
    Finset.sum_add_distrib, smul_comm _ (1 - ρ), smul_comm _ ρ, ← Finset.smul_sum]
  module

/-- **Transport between connections which are joined to paths** over the ends of a cobordism
compares the framings of four operators. -/
theorem isTransportSign_paths_iff [CompactSpace (Cover (𝓡 3) N₁.Slice)]
    [CompactSpace (Cover (𝓡 3) N₀.Slice)]
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
    (h : IsCobordism V G A₀ R F r) (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀) {P : ℝ → Form → Form}
    (hQc : Q.IsCylindrical W) (hl : Q.metric l = 1)
    (hQ : ∀ {A : PairPath} {a : X → FormSpace}, F.theory.IsField a →
      (∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) →
        𝒮.IsOperator hr.isExponent (cobordismOperator V G P A) (Q.operator l a))
    (hθ₁ : θ₁ ∈ configurationSpace V₁ G₁ M₁) (hβ₁ : β₁ ∈ configurationSpace V₁ G₁ M₁)
    (hθ₀ : θ₀ ∈ configurationSpace V₀ G₀ M₀) (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀)
    (ha : F.theory.IsField a) (ha' : F.theory.IsField a')
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hA' : ∀ x, (r x).2 ∈ V (r x).1 → a' x = readPath R r (A' - A₀) x)
    (hl₁ : QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁))
      (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))) a)
    (hl₀ : QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁))
      (toForm V₀ R₀ r₀ N₀.bundle (θ₀ - M₀))) a')
    {B₁ B₀ : ℝ → Form} {D : ℝ}
    (hB₁ : N₁.bundle.IsConnectionPath fun t => toForm V₁ R₁ r₁ N₁.bundle (B₁ t - M₁))
    (hB₀ : N₀.bundle.IsConnectionPath fun t => toForm V₀ R₀ r₀ N₀.bundle (B₀ t - M₀))
    (hd₁ : (∀ t ≤ -D, B₁ t = θ₁) ∧ ∀ t ≥ D, B₁ t = β₁)
    (hd₀ : (∀ t ≤ -D, B₀ t = θ₀) ∧ ∀ t ≥ D, B₀ t = β₀)
    (hK₁ : ∀ t, K₁ t = N₁.term.limitTerm (hB₁.isConnection t))
    (hK₀ : ∀ t, K₀ t = N₀.term.limitTerm (hB₀.isConnection t))
    {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns} {δ δ' : F.WeightSigns}
    (hδ : W.AreJoinedSigns (N₁.term.limitTerm (h₁.isConnection_toForm hθ₁))
      (N₁.term.limitTerm (h₁.isConnection_toForm hβ₁))
      (N₀.term.limitTerm (h₀.isConnection_toForm hθ₀))
      (N₀.term.limitTerm (h₀.isConnection_toForm hβ₀)) σ₁ σ₀ δ δ')
    {b k₁ k₀ m : Border PairPath PairPath} {s s₁ s₀ s' σ : ℤ}
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hm : ∀ i, (fun u => m.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hk₁' : (cylinderData V₁ G₁).IsTestBorder k₁) (hk₀' : (cylinderData V₀ G₀).IsTestBorder k₀)
    (hs : 𝒮.HasSign hr.isExponent (Q.operator l a) δ b s)
    (hs' : 𝒮.HasSign hr.isExponent (Q.operator l a') δ' m s')
    (hs₁ : 𝒮₁.HasSign K₁ σ₁ k₁ s₁) (hs₀ : 𝒮₀.HasSign K₀ σ₀ k₀ s₀) :
    (cobordismSpaces V G).IsTransportSign
      (fun T ρ => cobordismOperator V G P
        ((1 - ρ) • (A + fun t => (0, B₁ (t + T) - β₁)) + ρ • (A' + fun t => (0, B₀ (t - T) - θ₀))))
      (fun T => b.append (k₁.transport (shift (-T)) (shift T)))
      (fun T => (k₀.transport (shift T) (shift (-T))).append m) σ ↔
        σ = b.productSign k₁ * k₀.productSign m * (s * s₁ * (s₀ * s')) := by
  obtain ⟨C, hC⟩ := QuaternionBundle.Ends.exists_isEmbedded W
  have hN (k : Fin 1 ⊕ Fin 1) : CompactSpace (Cover (𝓡 3)
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).Slice) := by
    rcases k with k | k <;> assumption
  have hB (j : Fin 1 ⊕ Fin 1) {k : Fin 1 ⊕ Fin 1} (hk : k = .inl 0 ∨ k = .inr 0) (hj : j ≠ k) :
      (k = .inl 0 → j = .inr 0) ∧ (k = .inr 0 → j = .inl 0) := by
    rcases j with j | j <;> obtain rfl := Subsingleton.elim j 0 <;> rcases hk with rfl | rfl <;>
      simp_all
  obtain ⟨x, hx, hxs⟩ := h.exists_joined (k := .inl 0) (D := D) hk₁ h₁ hQc hl ha hA hl₁ hβ₁ rfl
    (B' := bothForms (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁)) (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀)))
    (θ := θ₁) rfl (fun j hj => by obtain rfl := (hB j (.inl rfl) hj).1 rfl; rfl) hB₁
    (fun t ht => hd₁.2 t (by simp only [Sum.elim_inl] at ht; linarith))
    (fun t ht => hd₁.1 t (by simp only [Sum.elim_inl] at ht; linarith)) hK₁
  obtain ⟨y, hy, hys⟩ := h.exists_joined (k := .inr 0) (D := D) hk₀ h₀ hQc hl ha' hA' hl₀ hθ₀ rfl
    (B' := bothForms (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁)) (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀)))
    (θ := β₀) rfl (fun j hj => by obtain rfl := (hB j (.inr rfl) hj).2 rfl; rfl) hB₀
    (fun t ht => hd₀.1 t (by simp only [Sum.elim_inr] at ht; linarith))
    (fun t ht => hd₀.2 t (by simp only [Sum.elim_inr] at ht; linarith)) hK₀
  have hD : ∀ᶠ t in atTop, ContinuousOn (fun ρ : ℝ => Q.operator l (x t + ρ • (y t - x t)))
      (Icc 0 1) ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, 𝒮.IsOperator hr.isExponent (cobordismOperator V G P
        ((1 - ρ) • (A + fun s => (0, B₁ (s + t) - β₁)) + ρ • (A' + fun s => (0, B₀ (s - t) - θ₀))))
          (Q.operator l (x t + ρ • (y t - x t))) ∧
      Q.operator l (x t + ρ • (y t - x t)) ∈ W.operators
        (N₁.term.limitTerm (h₁.isConnection_toForm hθ₁))
        (N₀.term.limitTerm (h₀.isConnection_toForm hβ₀)) := by
    filter_upwards [hx, hy] with t ⟨hx, hxl, hxr⟩ ⟨hy, hyl, hyr⟩
    refine ⟨(Q.continuous_operator_line l hx hy (hyl.isNear hxl).memLp_four hC).continuousOn,
      fun ρ _ => ⟨hQ (Family.isField_line hx hy ρ) fun z hz => ?_, ?_⟩⟩
    · rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hxr z hz, hyr z hz, readPath_line]
      refine congrArg (fun u => readPath R r u z) ?_
      simp only [Sum.elim_inl, Sum.elim_inr, neg_one_mul, sub_neg_eq_add, one_mul]
      module
    · exact operator_mem_of_hasLimits hQc hl (h₁.isConnection_toForm hθ₁)
        (h₀.isConnection_toForm hβ₀) (Family.isField_line hx hy ρ) (hxl.line hyl ρ)
  have hK {N : SliceDatum (𝓡 3)} {b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hb : N.bundle.IsConnectionPath b) {K : ℝ →ᵇ N.ZeroTerm}
      (hK : ∀ t, K t = N.term.limitTerm (hb.isConnection t))
      {x : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hx : N.bundle.IsConnection x) {f : Filter ℝ}
      (hf : ∀ᶠ t in f, b t = x) : Tendsto K f (𝓝 (N.term.limitTerm hx)) :=
    tendsto_const_nhds.congr' (hf.mono fun t ht =>
      (N.term.limitTerm_congr _ hx ht).symm.trans (hK t).symm)
  refine isTransportSign_joined_iff hr h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hD ?_ ?_
    (operator_mem_of_hasLimits hQc hl _ _ ha hl₁) (operator_mem_of_hasLimits hQc hl _ _ ha' hl₀)
      (hK hB₁ hK₁ _ ?_) (hK hB₁ hK₁ _ ?_) (hK hB₀ hK₀ _ ?_) (hK hB₀ hK₀ _ ?_) hδ hb hm hk₁' hk₀' hs
        hs' hs₁ hs₀
  · simpa only [zero_smul, add_zero, Sum.elim_inl, neg_one_mul, ← sub_eq_add_neg] using hxs
  · simpa only [one_smul, add_sub_cancel, Sum.elim_inr, one_mul] using hys
  · filter_upwards [eventually_le_atBot (-D)] with t ht
    rw [hd₁.1 t ht]
  · filter_upwards [eventually_ge_atTop D] with t ht
    rw [hd₁.2 t ht]
  · filter_upwards [eventually_le_atBot (-D)] with t ht
    rw [hd₀.1 t ht]
  · filter_upwards [eventually_ge_atTop D] with t ht
    rw [hd₀.2 t ht]

end FurtherProofs.Orbifold
