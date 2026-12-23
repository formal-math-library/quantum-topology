/-
A stack around the arcs of an upward tangle makes it a braid.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StripSquare

/-!
# Return to the standard discs

The lines of a stack are straightened between its outer discs.  If these lie beyond the slab
`0 ≤ height ≤ 1` and the lines meet the slab exactly in the arcs of an upward tangle, then the
straightened lines cross both ends of the slab once, upwards, so every arc has a product square
and the tangle is a braid up to isotopy relative to the boundary.

## Main result

* `FloerLinks.GrigsbyNi.exists_braid_of_layerStack`
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot

/-- The flat height of a disc is beyond the level on any connected set of the closed cylinder off
the disc that reaches heights beyond the level far away. -/
theorem IsFlattening.mem_of_preconnected {τ : ℝ} {D : ℂ → ℂ × ℝ} {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hG : IsFlattening τ D G) {S : Set (ℂ × ℝ)} (hS : IsPreconnected S)
    (hS1 : ∀ q ∈ S, ‖q.1‖ ≤ 1 ∧ q ∉ D '' closedBall 0 1) {U : Set ℝ} (hU : U = Ioi τ ∨ U = Iio τ)
    {q : ℂ × ℝ} (hq : q ∈ S) (hfix : G q = q) (hqU : q.2 ∈ U) {p : ℂ × ℝ} (hp : p ∈ S) :
    flatHeight G p ∈ U := by
  have hq' : flatHeight G q ∈ U := by
    have h1 : G.symm q = q := G.symm_apply_eq.2 hfix.symm
    show (G.symm q).2 ∈ U
    rw [h1]
    exact hqU
  have hne : ∀ v ∈ S, flatHeight G v ≠ τ := fun v hv he =>
    (hS1 v hv).2 ((hG.flatHeight_eq_iff (hS1 v hv).1).1 he)
  by_contra hn
  obtain ⟨v, hv, hve⟩ : ∃ v ∈ S, flatHeight G v = τ := by
    rcases hU with rfl | rfl
    · exact hS.intermediate_value hp hq (contDiff_flatHeight G).continuous.continuousOn
        ⟨not_lt.1 hn, hq'.le⟩
    · exact hS.intermediate_value hq hp (contDiff_flatHeight G).continuous.continuousOn
        ⟨hq'.le, not_lt.1 hn⟩
  exact hne v hv hve

/-- A disc below the height `b` has the points from `b` on above it. -/
theorem IsFlattening.lt_flatHeight_of_below {τ b : ℝ} {D : ℂ → ℂ × ℝ}
    {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : IsFlattening τ D G)
    (hD : ∀ z ∈ closedBall (0 : ℂ) 1, (D z).2 < b) {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) (hb : b ≤ p.2) :
    τ < flatHeight G p := by
  obtain ⟨K, hK, -, hfix⟩ := hG.support
  obtain ⟨C, hC⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
  set T := max b (max (|C| + 1) (τ + 1))
  have hT : |C| + 1 ≤ T ∧ τ + 1 ≤ T :=
    ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine hG.mem_of_preconnected (S := {p.1} ×ˢ Ici b) (U := Ioi τ)
    (isPreconnected_singleton.prod isPreconnected_Ici) (fun v hv => ⟨(hv.1 : v.1 = p.1) ▸ hp, ?_⟩)
    (Or.inl rfl) (q := (p.1, T)) ⟨rfl, mem_Ici.2 (le_max_left _ _)⟩ (hfix _ fun h => ?_) ?_ ⟨rfl, hb⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hD z hz).not_ge hv.2
  · have := (le_abs_self T).trans ((hC _ ⟨_, h, rfl⟩).trans (le_abs_self C))
    linarith [hT.1]
  · show τ < T
    linarith [hT.2]

/-- A disc above the height `b` has the points up to `b` below it. -/
theorem IsFlattening.flatHeight_lt_of_above {τ b : ℝ} {D : ℂ → ℂ × ℝ}
    {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : IsFlattening τ D G)
    (hD : ∀ z ∈ closedBall (0 : ℂ) 1, b < (D z).2) {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) (hb : p.2 ≤ b) :
    flatHeight G p < τ := by
  obtain ⟨K, hK, -, hfix⟩ := hG.support
  obtain ⟨C, hC⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
  set T := min b (min (-|C| - 1) (τ - 1))
  have hT : T ≤ -|C| - 1 ∧ T ≤ τ - 1 :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine hG.mem_of_preconnected (S := {p.1} ×ˢ Iic b) (U := Iio τ)
    (isPreconnected_singleton.prod isPreconnected_Iic) (fun v hv => ⟨(hv.1 : v.1 = p.1) ▸ hp, ?_⟩)
    (Or.inr rfl) (q := (p.1, T)) ⟨rfl, mem_Iic.2 (min_le_left _ _)⟩ (hfix _ fun h => ?_) ?_ ⟨rfl, hb⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hD z hz).not_ge hv.2
  · have := (neg_le_abs T).trans ((hC _ ⟨_, h, rfl⟩).trans (le_abs_self C))
    linarith [hT.1]
  · show T < τ
    linarith [hT.2]

/-- A smooth function that is non-negative right of a zero has a non-negative derivative there. -/
theorem deriv_nonneg_of_right {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x) (h0 : f x = 0)
    (h : ∀ᶠ t in 𝓝[>] x, 0 ≤ f t) : 0 ≤ f' := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono x (s := Ioi x) fun t (ht : x < t) => ne_of_gt ht)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht htx
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg ht (sub_nonneg.2 (le_of_lt htx))

/-- An upward arc leaves the bottom upwards. -/
theorem IsUpArc.deriv_zero_pos {a : ℝ → ℂ × ℝ} (ha : IsUpArc a) : 0 < (deriv a 0).2 := by
  have hd : HasDerivAt (fun t => (a t).2) (deriv a 0).2 0 :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0
      (ha.contDiff.differentiable (by simp) 0).hasDerivAt
  refine (deriv_nonneg_of_right hd ha.zero.2 ?_).lt_of_ne (ha.transverse 0 (Or.inl rfl)).symm
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact (ha.mem_openCylinder t ht).2.1.le

/-- An upward arc arrives at the top from below. -/
theorem IsUpArc.deriv_one_pos {a : ℝ → ℂ × ℝ} (ha : IsUpArc a) : 0 < (deriv a 1).2 := by
  have hd : HasDerivAt (fun t => (a t).2) (deriv a 1).2 1 :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 1
      (ha.contDiff.differentiable (by simp) 1).hasDerivAt
  have h1 : HasDerivAt (fun t => 1 - (a (1 - t)).2) (deriv a 1).2 0 := by
    have := ((hd.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_sub 1) (by simp)).const_sub 1)
    simpa [Function.comp_def] using this
  refine (deriv_nonneg_of_right h1 (by simp [ha.one.2]) ?_).lt_of_ne
    (ha.transverse 1 (Or.inr rfl)).symm
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have := (ha.mem_openCylinder (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.2
  linarith

/-- **Return to the standard discs.**  The lines of a stack whose outer discs lie beyond the slab
meet the slab exactly in the arcs of the upward tangle `T`, in the same direction: then `T` is
isotopic relative to the boundary to a braid. -/
theorem exists_braid_of_layerStack {n : ℕ} (T : BalancedTangle n 0) (hT : T.IsUpwardOriented)
    {γ : Fin n → ℝ → ℂ × ℝ} {τ : ℕ → ℝ} {Ds : ℕ → ℂ → ℂ × ℝ} {M : ℕ} {φ₀ : Fin n → ℝ → ℝ}
    (hM : 0 < M) (hst : IsLayerStack γ τ Ds M)
    (hbeyond : ∀ z ∈ closedBall (0 : ℂ) 1, (Ds 0 z).2 < -1 ∧ 2 < (Ds M z).2)
    (hslab : ∀ i u, (γ i u).2 ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ₀ i) (Icc 0 1) ∧ MapsTo (φ₀ i) (Icc 0 1) (Icc 0 1) ∧
      φ₀ i 0 = 0 ∧ φ₀ i 1 = 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (φ₀ i) (Icc 0 1) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = γ i (φ₀ i t)) :
    ∃ B : BalancedTangle n 0, B.IsBraid ∧ T.IsotopicRelBoundary B := by
  have hup := isUpSystem_arc T hT
  obtain ⟨G₀, G₁, Ψ, ρ, P, hG₀, hG₁, hρ, hfix, hPρ, hPi, hline, hvert⟩ := hst.exists_straightening hM
  have hencl : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → p.2 ∈ Icc (0 : ℝ) 1 →
      τ 0 ≤ flatHeight G₀ p ∧ flatHeight G₁ p ≤ τ M := fun p hp hp2 =>
    ⟨(hG₀.lt_flatHeight_of_below (fun z hz => (hbeyond z hz).1) hp
      (by linarith [hp2.1])).le,
      (hG₁.flatHeight_lt_of_above (fun z hz => (hbeyond z hz).2) hp (by linarith [hp2.2])).le⟩
  -- the heights on the lines
  set χ : Fin n → ℝ → ℝ := fun i t => (Ψ.symm (T.arc i t)).2
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i =>
    contDiff_snd.comp (Ψ.symm.contDiff.comp (T.arc_contDiff i))
  have hcyl : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖(T.arc i t).1‖ ≤ 1 ∧ (T.arc i t).2 ∈ Icc (0 : ℝ) 1 := by
    intro i t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · exact ⟨(hup.arc i).zero.1.le, by rw [(hup.arc i).zero.2]; simp⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact ⟨(hup.arc i).one.1.le, by rw [(hup.arc i).one.2]; simp⟩
    obtain ⟨h2, h3⟩ := (hup.arc i).mem_openCylinder t ⟨h0, h1⟩
    exact ⟨(mem_ball_zero_iff.1 h2).le, Ioo_subset_Icc_self h3⟩
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (Ψ.symm (T.arc i t)).1 = P i ∧
      0 < (fderiv ℝ Ψ.symm (T.arc i t) (deriv (T.arc i) t)).2 := by
    intro i t ht
    obtain ⟨hφs, hmaps, -, -, hφ', heq⟩ := hφ i
    obtain ⟨he0, he1⟩ := hencl _ (hcyl i t ht).1 (hcyl i t ht).2
    rw [heq t ht] at he0 he1
    obtain ⟨h1, h2⟩ := hvert i (φ₀ i t) he0 he1
    have hd : deriv (T.arc i) t = derivWithin (φ₀ i) (Icc 0 1) t • deriv (γ i) (φ₀ i t) := by
      have ha := (((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt).hasDerivWithinAt
        (s := Icc 0 1)
      have hb := (((hst.contDiff i).differentiable (by simp) (φ₀ i t)).hasDerivAt).scomp_hasDerivWithinAt
        t ((hφs.differentiableOn (by simp) t ht).hasDerivWithinAt)
      exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ ha
        (hb.congr (fun u hu => heq u hu) (heq t ht))
    rw [heq t ht, hd, map_smul, Prod.smul_snd, smul_eq_mul]
    exact ⟨h1, mul_pos (hφ' t ht) h2⟩
  have hbase : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = Ψ (P i, χ i t) := fun i t ht => by
    rw [show (P i, χ i t) = Ψ.symm (T.arc i t) from Prod.ext (hvel i t ht).1.symm rfl,
      Ψ.apply_symm_apply]
  have hχd : ∀ i t, HasDerivAt (χ i)
      (fderiv ℝ Ψ.symm (T.arc i t) (deriv (T.arc i) t)).2 t := fun i t =>
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((Ψ.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt)
  -- the vertical velocity of the straightened lines
  have hpos : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv (T.arc i) t).2 →
      0 < (fderiv ℝ Ψ (P i, χ i t) (0, 1)).2 := by
    intro i t ht hpos
    have h1 : HasDerivWithinAt (fun u => Ψ (P i, χ i u))
        (fderiv ℝ Ψ (P i, χ i t) (0, deriv (χ i) t)) (Icc 0 1) t :=
      (((Ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (P i)).prodMk
          ((hχs i).differentiable (by simp) t).hasDerivAt))).hasDerivWithinAt
    have h2 := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      (((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt).hasDerivWithinAt
      (h1.congr (fun u hu => hbase i u hu) (hbase i t ht))
    rw [h2, show ((0 : ℂ), deriv (χ i) t) = deriv (χ i) t • ((0 : ℂ), (1 : ℝ)) by simp,
      map_smul, Prod.smul_snd, smul_eq_mul] at hpos
    refine (pos_iff_pos_of_mul_pos hpos).1 ?_
    rw [(hχd i t).deriv]
    exact (hvel i t ht).2
  -- a point of a straightened line in an end of the slab
  have hkey : ∀ i u c, (c = 0 ∨ c = 1) → (Ψ (P i, u)).2 = c → u = χ i c := by
    intro i u c hc hu
    set q := Ψ (P i, u)
    have hq : ‖q.1‖ < 1 := by
      by_contra hn
      have h1 : q = (P i, u) := Ψ.injective (hfix q (hρ.le.trans (not_lt.1 hn)))
      rw [h1] at hn
      exact hn ((hPρ i).trans hρ)
    have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp [hu]
    obtain ⟨he0, he1⟩ := hencl q hq.le hq2
    obtain ⟨v, hv⟩ := hline i u he0 he1
    have hvI := hslab i v (hv ▸ hq2)
    obtain ⟨hφs, -, h00, h11, -, heq⟩ := hφ i
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc zero_le_one hφs.continuousOn
      (show v ∈ Icc (φ₀ i 0) (φ₀ i 1) by rwa [h00, h11])
    have hqt : T.arc i t = q := by rw [heq t ht, htv]; exact hv.symm
    have htc : t = c := by
      rcases ht.1.eq_or_lt with rfl | h0
      · rcases hc with rfl | rfl
        · rfl
        · rw [← hqt, (hup.arc i).zero.2] at hu
          norm_num at hu
      rcases ht.2.eq_or_lt with rfl | h1
      · rcases hc with rfl | rfl
        · rw [← hqt, (hup.arc i).one.2] at hu
          norm_num at hu
        · rfl
      have h2 := ((hup.arc i).mem_openCylinder t ⟨h0, h1⟩).2
      rw [hqt, hu] at h2
      rcases hc with rfl | rfl
      exacts [(lt_irrefl _ h2.1).elim, (lt_irrefl _ h2.2).elim]
    rw [← htc]
    show u = (Ψ.symm (T.arc i t)).2
    rw [hqt, Ψ.symm_apply_apply]
  have hP : IsCrossedByLines Ψ ρ P (fun i => χ i 0) fun i => χ i 1 :=
    { rho_lt := hρ
      fix := hfix
      norm_lt := hPρ
      injective := hPi
      zero := fun i u => ⟨hkey i u 0 (Or.inl rfl), fun h => by
        rw [h, ← hbase i 0 (left_mem_Icc.2 zero_le_one), (hup.arc i).zero.2]⟩
      one := fun i u => ⟨hkey i u 1 (Or.inr rfl), fun h => by
        rw [h, ← hbase i 1 (right_mem_Icc.2 zero_le_one), (hup.arc i).one.2]⟩
      deriv_zero := fun i => hpos i 0 (left_mem_Icc.2 zero_le_one) (hup.arc i).deriv_zero_pos
      deriv_one := fun i => hpos i 1 (right_mem_Icc.2 zero_le_one) (hup.arc i).deriv_one_pos }
  exact exists_braid_isotopicRelBoundary_of_squares T hT (fun i => (i : ℕ)) Fin.val_injective
    fun k => hP.exists_isProductSquare hχs
      (fun i t ht => by rw [(hχd i t).deriv]; exact (hvel i t ht).2)
      (fun i => rfl) (fun i => rfl) hbase (fun i => (i : ℕ)) k

end GrigsbyNi

end FloerLinks
