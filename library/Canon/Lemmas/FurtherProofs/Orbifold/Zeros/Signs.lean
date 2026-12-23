/-
Sections over orbifolds whose local groups change signs, with zeros in a given open set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ChartOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.LocalQuotient
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.Orbifold.StrataComponents
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Charts
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.LinearModel
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Move

/-!
# Sections with zeros in a given open set

The local groups of a four-dimensional orbifold may change the signs of coordinates.  Then the zeros
of a section of a quaternionic bundle can be moved into any open set which meets all strata, one
stratum after the other.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_zero_mem_of_hasSignChart`
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Filter Metric Module Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Isometries of order two with the same fixed vectors are equal. -/
private theorem eq_of_forall_eq_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : V ≃ₗᵢ[ℝ] V} (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b v) = v)
    (h : ∀ v, a v = v ↔ b v = v) : a = b := by
  have h1 {a : V ≃ₗᵢ[ℝ] V} (ha : ∀ v, a (a v) = v) (v w : V) (hw : a w = w) :
      ⟪a v, w⟫ = ⟪v, w⟫ := by rw [← a.inner_map_map, ha, hw]
  refine LinearIsometryEquiv.ext fun v => sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  have h2 : a (a v - b v) = a v - b v := by
    have h3 : a (v + b v) = v + b v := (h _).2 (by rw [map_add, hb, add_comm])
    have h4 : a v - b v = (v + a v) - (v + b v) := by abel
    rw [h4, map_sub, h3, map_add, ha, add_comm]
  have h3 := (h _).1 h2
  rw [inner_sub_left, h1 ha _ _ h2, h1 hb _ _ h3, sub_self]

/-- **At least as many values as points are kept** by rotations of order two in dimension four which
act on the quaternions. -/
private theorem finrank_iInf_le {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = 4) {L : ι → V ≃ₗᵢ[ℝ] V}
    (hL : ∀ i v, L i (L i v) = v)
    (hdet : ∀ i, LinearMap.det ((L i).toLinearEquiv : V →ₗ[ℝ] V) = 1) {C : ι → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hC : ∀ i p q, C i (p * q) = C i p * C i q) (hCC : ∀ i q, C i (C i q) = q)
    (h1 : ∀ i, (∀ v, L i v = v) → ∀ q, C i q = q) (h2 : ∀ i j, L i = L j → C i = C j) :
    finrank ℝ (⨅ i, LinearMap.eqLocus (L i).toLinearIsometry.toLinearMap .id : Submodule ℝ V) ≤
      finrank ℝ (⨅ i, LinearMap.eqLocus (C i).toLinearIsometry.toLinearMap .id :
        Submodule ℝ ℍ[ℝ]) := by
  set K : Submodule ℝ V := ⨅ i, LinearMap.eqLocus (L i).toLinearIsometry.toLinearMap .id
  set W : Submodule ℝ ℍ[ℝ] := ⨅ i, LinearMap.eqLocus (C i).toLinearIsometry.toLinearMap .id
  have hK (i) : K ≤ LinearMap.eqLocus (L i).toLinearIsometry.toLinearMap .id := iInf_le _ i
  have hW {q : ℍ[ℝ]} (hq : ∀ i, C i q = q) : q ∈ W := (Submodule.mem_iInf _).2 hq
  have h3 (i) (hi : ∃ v, L i v ≠ v) :
      finrank ℝ (LinearMap.eqLocus (L i).toLinearIsometry.toLinearMap .id) ≤ 2 := by
    have := finrank_eqLocus_add_two_le (a := (L i).toLinearIsometry.toLinearMap) (hL i) (hdet i) hi
    omega
  by_cases h4 : ∃ i v, L i v ≠ v
  swap
  · push Not at h4
    have h5 : W = ⊤ := eq_top_iff.2 fun q _ => hW fun i => h1 i (h4 i) q
    rw [h5, finrank_top, Quaternion.finrank_eq_four]
    exact K.finrank_le.trans_eq hV
  obtain ⟨i, hi⟩ := h4
  have h5 := (Submodule.finrank_mono (hK i)).trans (h3 i hi)
  rcases h5.lt_or_eq with h5 | h5
  · have hC1 (i) : C i 1 = 1 := by
      have h6 : C i 1 * C i 1 = C i 1 := by rw [← hC, one_mul]
      exact (mul_eq_left₀ ((map_ne_zero_iff _ (C i).injective).2 one_ne_zero)).1 h6
    have h6 : 0 < finrank ℝ W := finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, hW hC1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
    omega
  · have h6 (j) (hj : ∃ v, L j v ≠ v) :
        K = LinearMap.eqLocus (L j).toLinearIsometry.toLinearMap .id :=
      Submodule.eq_of_le_of_finrank_le (hK j) ((h3 j hj).trans_eq h5.symm)
    rw [h5]
    refine (two_le_finrank_eqLocus (B := (C i).toLinearIsometry.toLinearMap) (hCC i)
      (hC i)).trans (Submodule.finrank_mono fun q hq => hW fun j => ?_)
    by_cases hj : ∃ v, L j v ≠ v
    · rw [h2 j i (eq_of_forall_eq_iff (hL j) (hL i) fun v => ?_)]
      · exact hq
      · exact (SetLike.ext_iff.1 ((h6 j hj).symm.trans (h6 i hi)) v :)
    · push Not at hj
      exact h1 j hj q

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

/-- The same in linear charts. -/
private theorem IsLinearFrame.finrank_iInf_le {T : MetricFrame I M 4} {k : T.cover.Index}
    {p : EuclideanSpace ℝ (Fin 4) → T.cover.piece k}
    {r : T.cover.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ} {s : Finset (Move I M)}
    {L : Move I M → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {F : QuaternionBundle T} {G : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {C : Move I M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF : IsLinearFrame F p R s L G C)
    (h : IsLinearChart T k p r R θ s L) {x : M} (hp : (p 0 : Cover I M) = lift x)
    (hx : HasSignChart 4 I x) :
    finrank ℝ (⨅ m : s, LinearMap.eqLocus (L m).toLinearIsometry.toLinearMap .id :
        Submodule ℝ (EuclideanSpace ℝ (Fin 4))) ≤
      finrank ℝ (⨅ m : s, LinearMap.eqLocus (C m).toLinearIsometry.toLinearMap .id :
        Submodule ℝ ℍ[ℝ]) := by
  obtain ⟨φ, K, U, P, h1, hK⟩ := hF.exists_isLocalQuotient h hp
  have h2 (m : s) := h1.involutive hx ⟨L m, (hK _).2 ⟨m, m.2, rfl⟩⟩
  have hL (m : s) (v) : L m (L m v) = v := DFunLike.congr_fun (congrArg Subtype.val (h2 m).1) v
  obtain ⟨z, hz, hzr⟩ := closure_nonempty_iff.1 ⟨0, h.subset_closure (mem_ball_self h.pos)⟩
  have hC (m : s) (q) : C m (G z q) = G (L m z) q := (hF.apply_isometry m.2 hz hzr q).symm
  refine Orbifold.finrank_iInf_le finrank_euclideanSpace_fin hL (fun m => (h2 m).2)
    (fun m a b => ?_) (fun m q => ?_) (fun m hm q => ?_)
    fun m l e => LinearIsometryEquiv.ext fun q => ?_
  · obtain ⟨a, rfl⟩ := (G z).surjective a
    obtain ⟨b, rfl⟩ := (G z).surjective b
    rw [← hF.map_mul, hC, hC, hC, hF.map_mul]
  · obtain ⟨q, rfl⟩ := (G z).surjective q
    rw [hC, ← hF.apply_isometry m.2 (by simpa using hz) (by
      rw [h.apply_isometry m.2 hz]
      exact (move_mem_regular_iff _ (h.isUniformized.subset_source m.2 ⟨z, hz, rfl⟩)).2 hzr), hL]
  · obtain ⟨q, rfl⟩ := (G z).surjective q
    rw [hC, hm]
  · obtain ⟨q, rfl⟩ := (G z).surjective q
    rw [hC, hC, e]

/-- **The orders of the local groups** as a function which linear charts show. -/
private theorem MetricFrame.exists_order {n : ℕ} (T : MetricFrame I M n) :
    ∃ o : M → ℕ, (∀ x, 0 < o x) ∧ ∀ {k} {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k}
      {r R θ s L}, IsLinearChart T k p r R θ s L → ∀ a ∈ ball 0 R,
        o (proj (p a : Cover I M)) ≤ o (proj (p 0 : Cover I M)) ∧
          (o (proj (p a : Cover I M)) = o (proj (p 0 : Cover I M)) ↔ ∀ m ∈ s, L m a = a) := by
  classical
  have h1 (x : M) : ∃ q, 0 < q ∧ ∀ r, HasOrderAt I r (lift x : Cover I M) ↔ q ∣ r := by
    obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
    obtain ⟨p, r, R, s, L, h, hp, -⟩ := T.exists_isLinearChart hk univ_mem one_pos
    have h0 := mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin n))) h.pos
    obtain ⟨m, hm, -⟩ := h.isUniformized.surjOn ⟨0, h0, rfl⟩ ⟨⟨0, h0, rfl⟩, rfl⟩
    exact ⟨_, Finset.card_pos.2 ⟨m, Finset.mem_filter.2 ⟨hm, map_zero _⟩⟩,
      fun q => hp ▸ h.hasOrderAt_iff h0⟩
  choose o ho0 ho using h1
  refine ⟨o, ho0, fun {k p r R θ s L} h a ha => ?_⟩
  have h2 {a} (ha : a ∈ ball 0 R) : o (proj (p a : Cover I M)) = {m ∈ s | L m a = a}.card :=
    Nat.dvd_antisymm ((ho _ _).1 (hasOrderAt_lift_iff.2 ((h.hasOrderAt_iff ha).2 dvd_rfl)))
      ((h.hasOrderAt_iff ha).1 (hasOrderAt_lift_iff.1 ((ho _ _).2 dvd_rfl)))
  have h3 : o (proj (p 0 : Cover I M)) = s.card := by simp [h2 (mem_ball_self h.pos)]
  rw [h3, h2 ha]
  exact ⟨Finset.card_filter_le _ _, Finset.card_filter_eq_iff⟩

variable [T2Space M]

/-- **Sections with zeros in a given open set**, if the local groups change the signs of
coordinates. -/
theorem QuaternionBundle.exists_forall_zero_mem_of_hasSignChart {T : MetricFrame I M 4}
    (F : QuaternionBundle T) (h : ∀ x : M, HasSignChart 4 I x)
    {α : Type*} {s : α → Set M} (hs : ∀ i, IsOpen (s i)) (hsM : ∀ x, ∃ i, x ∈ s i)
    {v : α → M → ℍ[ℝ]} (hv : ∀ i x, v i x ≠ 0)
    (hvs : ∀ i j, ∀ x ∈ s i ∩ s j, F.IsSmoothAt (fun y => v i y * (v j y)⁻¹) x) {f : M → ℍ[ℝ]}
    (hf : ∀ i, ∀ x ∈ s i, F.IsSmoothAt (fun y => v i y * f y) x) {K Q : Set M} (hK : IsCompact K)
    (hQ : IsOpen Q) (hQU : ∀ U, IsClopenOnStrata I U → U.Nonempty → (U ∩ Q).Nonempty)
    (hfK : ∀ x ∉ K, f x = 0 → x ∈ Q) :
    ∃ f' : M → ℍ[ℝ], (∀ i, ∀ x ∈ s i, F.IsSmoothAt (fun y => v i y * f' y) x) ∧
      (∃ D, IsCompact D ∧ EqOn f' f Dᶜ) ∧ ∀ x, f' x = 0 → x ∈ Q := by
  have := locallyCompactSpace_quotient I M
  obtain ⟨o, ho0, ho⟩ := T.exists_order
  have hchart (x : M) {U : Set M} (hU : U ∈ 𝓝 x) : ∃ k p r R s L, IsLinearChart T k p r R 1 s L ∧
      (p 0 : Cover I M) = lift x ∧ ∀ a ∈ ball 0 R, proj (p a : Cover I M) ∈ U := by
    obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
    obtain ⟨p, r, R, s, L, h, hp, h1⟩ := T.exists_isLinearChart hk
      (continuous_proj.continuousAt.preimage_mem_nhds (by rwa [proj_lift])) one_pos
    exact ⟨k, p, r, R, s, L, h, hp, fun a ha => h1 ⟨a, ha, rfl⟩⟩
  have hball {k} {p : EuclideanSpace ℝ (Fin 4) → T.cover.piece k} {r R s L}
      (h : IsLinearChart T k p r R 1 s L) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) :
      (fun a => proj (p a : Cover I M)) '' ball 0 ρ ∈ 𝓝 (proj (p 0 : Cover I M)) := by
    rw [← image_image (fun y : T.cover.piece k => proj (y : Cover I M)) p,
      ← image_image proj Subtype.val]
    exact (isOpenMap_proj _ ((T.cover.piece k).isOpenEmbedding'.isOpenMap _
      (h.toIsFrameChart.mono hρ hρR).isOpen_image)).mem_nhds
        (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_ball_self hρ))))
  have hox (x : M) : ∀ᶠ z in 𝓝 x, o z ≤ o x := by
    obtain ⟨k, p, r, R, s, L, h, hp, -⟩ := hchart x univ_mem
    have h1 := hball h h.pos le_rfl
    rw [hp, proj_lift] at h1
    filter_upwards [h1]
    rintro _ ⟨a, ha, rfl⟩
    have h2 := (ho h a ha).1
    rwa [hp, proj_lift] at h2
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ K, o x ≤ B := by
    obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover _ fun x _ => hox x
    refine ⟨t.sup o, fun x hx => ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
    exact le_trans hxz (Finset.le_sup hz)
  let Φ : Set (M → ℍ[ℝ]) := {f' | (∀ i, ∀ x ∈ s i, F.IsSmoothAt (fun y => v i y * f' y) x) ∧
    ∃ D, IsCompact D ∧ EqOn f' f Dᶜ}
  -- one stratum after the other
  have key (c : ℕ) : ∃ f' ∈ Φ, ∀ x, B < o x + c → f' x = 0 → x ∈ Q := by
    induction c with
    | zero => exact ⟨f, ⟨hf, ∅, isCompact_empty, eqOn_refl _ _⟩, fun x hx =>
        hfK x fun hxK => (hB x hxK).not_gt hx⟩
    | succ c ih =>
      obtain ⟨f₁, hf₁, h₁⟩ := ih
      obtain ⟨D, hD, hfD⟩ := hf₁.2
      have h0 : IsOpen {x | f₁ x ≠ 0} := isOpen_iff_mem_nhds.2 fun x hx => by
        obtain ⟨i, hi⟩ := hsM x
        filter_upwards [(MetricBundle.IsSmoothAt.continuousAt_norm (hf₁.1 i x hi)).eventually_ne
          (norm_ne_zero_iff.2 (mul_ne_zero (hv i x) hx))] with y hy hy0
        exact hy (by rw [hy0, mul_zero, norm_zero])
      have hBc : IsClosed {x | B ≤ o x + c} := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx =>
        (hox x).mono fun z hz hzB => hx (le_trans hzB (Nat.add_le_add_right hz c)))
      obtain ⟨f₂, hf₂, -, h₂⟩ : ∃ f₂ ∈ {f' ∈ Φ | ∀ x, B < o x + c → f' x = 0 → x ∈ Q},
          (∃ D, IsCompact D ∧ EqOn f₂ f₁ Dᶜ) ∧ ∀ x ∈ {x | o x + c = B}, f₂ x = 0 → x ∈ Q := by
        refine exists_forall_zero_mem
          (K := ((K ∪ D) ∩ {x | B ≤ o x + c}) \ ({x | f₁ x ≠ 0} ∪ Q)) (fun x hx => ?_) hQ
          (fun x hx => ?_) ⟨hf₁, h₁⟩ (((hK.union hD).inter_right hBc).diff (h0.union hQ))
          (fun x hx => ?_) fun x hx hx0 => ?_
        · obtain ⟨i, hi⟩ := hsM x
          obtain ⟨k, p, r, R, t, L, h2, hp, hpx⟩ :=
            hchart x (inter_mem ((hs i).mem_nhds hi) (hox x))
          obtain ⟨G, C, hG⟩ := h2.exists_isLinearFrame F
          have hp0 : proj (p 0 : Cover I M) = x := by rw [hp, proj_lift]
          have hfix {a} (ha : a ∈ ball 0 R) :
              o (proj (p a : Cover I M)) + c = B ↔ ∀ m ∈ t, L m a = a := by
            rw [← (ho h2 a ha).2, hp0, ← hx.out, Nat.add_right_cancel_iff]
          have hR : ball 0 (R / 4) ⊆ ball (0 : EuclideanSpace ℝ (Fin 4)) R :=
            ball_subset_ball (by linarith [h2.pos])
          refine ⟨_, hp0 ▸ hball h2 (div_pos h2.pos four_pos) (by linarith [h2.pos]), ?_⟩
          rintro _ ⟨⟨b, hb, rfl⟩, hbS⟩ N hN f₀ ⟨⟨hf₀, D₀, hD₀, h3⟩, h4⟩ A hA hfA
          obtain ⟨g, D, hD, hDR, hgD, hg, hg0⟩ := hG.exists_ne_zero h2
            (hG.finrank_iInf_le h2 hp (h x)) hb ((hfix (hR hb)).1 hbS) hN
            (f := fun z => v i z * f₀ z) (fun a ha => hf₀ i _ (hpx a ha).1) hA
            fun a ha haL haA => mul_ne_zero (hv i _) (hfA _ ⟨haA, (hfix ha).2 haL⟩)
          have h5 : EqOn (fun z => (v i z)⁻¹ * g z) f₀ Dᶜ := fun z hz =>
            (congrArg ((v i z)⁻¹ * ·) (hgD hz)).trans (inv_mul_cancel_left₀ (hv i z) _)
          refine ⟨fun z => (v i z)⁻¹ * g z, ⟨⟨fun j z hz => ?_, D₀ ∪ D, hD₀.union hD, fun z hz =>
            (h5 fun h => hz (.inr h)).trans (h3 fun h => hz (.inl h))⟩, fun z hz hz0 => ?_⟩,
              ⟨D, hD, h5⟩, fun z hz hzN => ?_⟩
          · by_cases hzD : z ∈ D
            · obtain ⟨a, ha, rfl⟩ := hDR hzD
              simpa only [mul_assoc] using isSmoothAt_mul (hvs j i _ ⟨hz, (hpx a ha).1⟩) (hg a ha)
            · refine (hf₀ j z hz).congr_of_eventuallyEq ?_
              filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hzD] with y hy
                using congrArg (v j y * ·) (h5 hy)
          · refine h4 z hz ((h5 fun hzD => ?_).symm.trans hz0)
            obtain ⟨a, ha, rfl⟩ := hDR hzD
            exact hz.not_ge ((Nat.add_le_add_right (hpx a ha).2 c).trans_eq hx)
          · have h6 {a} (ha : a ∈ ball 0 R) (haz : proj (p a : Cover I M) = z)
                (h7 : z ∈ A ∨ a ∈ ball 0 (R / 4)) : (v i z)⁻¹ * g z ≠ 0 := by
              subst haz
              exact mul_ne_zero (inv_ne_zero (hv i _)) (hg0 a ha ((hfix ha).1 hz.2) h7 hzN)
            obtain hzA | ⟨a, ha, haz⟩ := hz.1
            · by_cases hzD : z ∈ D
              · obtain ⟨a, ha, haz⟩ := hDR hzD
                exact h6 ha haz (.inl hzA)
              · exact (h5 hzD).trans_ne (hfA z ⟨hzA, hz.2⟩)
            · exact h6 (hR ha) haz (.inr ha)
        · refine ⟨connectedComponentIn {y | o y + c = B} x, connectedComponentIn_subset _ _,
            isPreconnected_connectedComponentIn, mem_connectedComponentIn hx, hQU _
              (T.isClopenOnStrata_connectedComponentIn_of_forall (fun h a ha hL => ?_) x)
              ⟨x, mem_connectedComponentIn hx⟩⟩
          exact (congrArg (· + c = B) (((ho h a ha).2).2 hL)).to_iff
        · refine le_antisymm (not_lt.1 fun h2 => hx.2 (.inr (h₁ x h2 ?_))) hx.1.2
          exact not_not.1 fun h3 => hx.2 (.inl h3)
        · by_cases hxQ : x ∈ Q
          · exact .inr hxQ
          · refine .inl ⟨⟨by_contra fun h2 => hxQ (hfK x (fun h3 => h2 (.inl h3))
              ((hfD fun h3 => h2 (.inr h3)).symm.trans hx0)), hx.ge⟩, fun h2 => ?_⟩
            exact h2.elim (fun h3 => h3 hx0) hxQ
      refine ⟨f₂, hf₂.1, fun x hx hx0 => ?_⟩
      rcases (Nat.lt_succ_iff.1 hx).lt_or_eq with h2 | h2
      exacts [hf₂.2 x h2 hx0, h₂ x h2.symm hx0]
  obtain ⟨f', hf', h1⟩ := key B
  exact ⟨f', hf'.1, hf'.2, fun x => h1 x (Nat.lt_add_of_pos_left (ho0 x))⟩

end FurtherProofs.Orbifold
