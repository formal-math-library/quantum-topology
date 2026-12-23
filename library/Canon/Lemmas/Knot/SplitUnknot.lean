/-
Links of three-space with a trivial circle split off.
-/
import Canon.Knot.SkeinTriple
import Canon.Knot.SplitUnion
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.SplitUnionUnique
import Canon.Lemmas.Knot.TrivialKnot
import Canon.Lemmas.Skein.SqrtSign
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Split unknots

Split unions with the unknot are determined up to equivalence by the link, a skein triple stays
one with a circle added far away, and a small circle that the rest of a link avoids can be carried
out along a ray, so the link is a split union with the unknot.

## Main results

* `Knot.Link.IsSplitUnion.equivalent`: equivalent links have equivalent split unions.
* `Knot.IsSkeinTriple.exists_append_unknot`: a skein triple with a far circle added.
* `Knot.Link.isSplitUnion_of_unknot_in_standardBall`: the carried circle.
-/

noncomputable section

namespace Knot

open Set Metric
open scoped Manifold ContDiff

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ}

namespace Link

/-- Split unions of equivalent links with a given link are equivalent. -/
theorem IsSplitUnion.equivalent {K K' : Link 𝓘(ℝ, E3) E3 m} {U : Link 𝓘(ℝ, E3) E3 n}
    {L L' : Link 𝓘(ℝ, E3) E3 (m + n)} (h : K.IsSplitUnion U L) (h' : K'.IsSplitUnion U L')
    (he : K.Equivalent K') : L.Equivalent L' := by
  obtain ⟨P, p₁, p₂, r₁, r₂, hLP, hd, ⟨hP₁, hPb₁⟩, hP₂, hPb₂⟩ := h
  obtain ⟨Q, q₁, q₂, s₁, s₂, hKQ, hd', ⟨hQ₁, hQb₁⟩, hQ₂, hQb₂⟩ := h'
  obtain ⟨σ, hσ⟩ := he
  let τ : Equiv.Perm (Fin (m + n)) :=
    finSumFinEquiv.symm.trans ((σ.sumCongr (Equiv.refl _)).trans finSumFinEquiv)
  have τl : ∀ i, τ (Fin.castAdd n i) = Fin.castAdd n (σ i) := fun i => by simp [τ]
  have τr : ∀ j, τ (Fin.natAdd m j) = Fin.natAdd m j := fun j => by simp [τ]
  have e₁ : (P.reindex τ).sublink (Fin.castAddEmb n) =
      (P.sublink (Fin.castAddEmb n)).reindex σ := Link.ext fun i t => by
    show P (τ (Fin.castAdd n i)) t = P (Fin.castAdd n (σ i)) t
    rw [τl]
  have e₂ : (P.reindex τ).sublink (Fin.natAddEmb m) = P.sublink (Fin.natAddEmb m) :=
    Link.ext fun j t => by
      show P (τ (Fin.natAdd m j)) t = P (Fin.natAdd m j) t
      rw [τr]
  refine ⟨τ, (hLP.reindex τ).trans (IsotopicB.trans ?_ hKQ.symm)⟩
  refine isotopicB_of_groups_in_disjoint_balls hd (e₁ ▸ (hP₁.reindex σ).trans hσ) (fun i t => ?_)
    (e₂ ▸ hP₂) (fun j t => ?_) hd' hQ₁ hQb₁ hQ₂ hQb₂
  · show P (τ (Fin.castAdd n i)) t ∈ _
    rw [τl]
    exact hPb₁ _ t
  · show P (τ (Fin.natAdd m j)) t ∈ _
    rw [τr]
    exact hPb₂ j t

/-- Two closed balls are disjoint when the centres are far apart. -/
theorem disjoint_closedBall_of_lt_norm {c : E3} {R r : ℝ} (h : R + r < ‖c‖) :
    Disjoint (closedBall (0 : E3) R) (closedBall c r) :=
  closedBall_disjoint_closedBall (by rwa [dist_zero_left])

/-- The derivative of a component at two parameters of one point. -/
theorem deriv_eq_of_sub_eq (O : Link 𝓘(ℝ, E3) E3 n) (k : Fin n) {s u : ℝ} (j : ℤ)
    (h : u - s = j * (2 * Real.pi)) : deriv (O k) u = deriv (O k) s := by
  have hc : (fun t => O k (t + j * (2 * Real.pi))) = O k := funext fun t =>
    ((O.periodic k).int_mul j) t
  conv_rhs => rw [← hc, deriv_comp_add_const]
  rw [show u = s + j * (2 * Real.pi) by linarith]

end Link

/-- A skein triple stays one when a copy of the unknot is added far away, and each member is then
a split union with the unknot. -/
theorem IsSkeinTriple.exists_append_unknot {Kp Km : Link 𝓘(ℝ, E3) E3 n} {K0 : Link 𝓘(ℝ, E3) E3 m}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp Km K0) :
    ∃ (Lp Lm : Link 𝓘(ℝ, E3) E3 (n + 1)) (L0 : Link 𝓘(ℝ, E3) E3 (m + 1)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0 ∧ Kp.IsSplitUnion unknot Lp ∧
        Km.IsSplitUnion unknot Lm ∧ K0.IsSplitUnion unknot L0 := by
  obtain ⟨φ, hφ, ⟨i, j, a, b, c, d, hc, hd, hi, hj⟩, hcar, hoff, h0car, h0off, hdir⟩ := h
  obtain ⟨Rp, -, hp⟩ := Kp.exists_forall_norm_le
  obtain ⟨Rm, -, hm⟩ := Km.exists_forall_norm_le
  obtain ⟨R₀, -, h₀⟩ := K0.exists_forall_norm_le
  obtain ⟨Rb, hb⟩ :=
    (Skein.isCompact_standardBall.image hφ.1.continuous).isBounded.exists_norm_le
  obtain ⟨R, hR, hRp, hRm, hR₀, hRb⟩ :
      ∃ R : ℝ, 0 ≤ R ∧ Rp ≤ R ∧ Rm ≤ R ∧ R₀ ≤ R ∧ Rb ≤ R :=
    ⟨max (max (max Rp Rm) (max R₀ Rb)) 0, le_max_right _ _, by simp, by simp, by simp, by simp⟩
  let e : E3 := EuclideanSpace.single (0 : Fin 3) (R + 3)
  have hd' : Disjoint (closedBall (0 : E3) R) (closedBall e 1) :=
    Link.disjoint_closedBall_of_lt_norm (by simp [e, abs_of_pos (by linarith : 0 < R + 3)])
  obtain ⟨U, hU, hUb⟩ := unknot.exists_isotopic_forall_mem_closedBall e one_pos
  have far : ∀ {p : E3}, ‖p‖ ≤ R → ∀ k u, p ≠ U k u := fun hp k u e =>
    Set.disjoint_left.1 hd' (mem_closedBall_zero_iff.2 hp) (e ▸ hUb k u)
  have offB : ∀ k u, U k u ∉ φ '' Skein.standardBall := fun k u hu =>
    far ((hb _ hu).trans hRb) k u rfl
  have fp : ∀ k l s u, Kp k s ≠ U l u := fun k l s u => far ((hp k s).trans hRp) l u
  have fm : ∀ k l s u, Km k s ≠ U l u := fun k l s u => far ((hm k s).trans hRm) l u
  have f0 : ∀ k l s u, K0 k s ≠ U l u := fun k l s u => far ((h₀ k s).trans hR₀) l u
  have hcarU : ∀ {N : ℕ} (L : Link 𝓘(ℝ, E3) E3 N) (hL : ∀ k l s u, L k s ≠ U l u) (p : E3),
      p ∈ (L.append U hL).carrier ↔ p ∈ L.carrier ∨ p ∈ U.carrier := by
    intro N L hL p
    simp only [Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨k, s, rfl⟩
      refine Fin.addCases (fun k => Or.inl ⟨k, s, ?_⟩) (fun l => Or.inr ⟨l, s, ?_⟩) k
      · rw [Link.append_castAdd]
      · rw [Link.append_natAdd]
    · rintro (⟨k, s, rfl⟩ | ⟨l, s, rfl⟩)
      · exact ⟨Fin.castAdd 1 k, s, Link.append_castAdd _ _ _ _ _⟩
      · exact ⟨Fin.natAdd N l, s, Link.append_natAdd _ _ _ _ _⟩
  have hUB : ∀ p ∈ U.carrier, p ∉ φ '' Skein.standardBall := by
    simp only [Link.carrier, mem_iUnion, mem_range]
    rintro _ ⟨l, s, rfl⟩
    exact offB l s
  have split : ∀ {N : ℕ} (L : Link 𝓘(ℝ, E3) E3 N) (hL : ∀ k l s u, L k s ≠ U l u),
      (∀ k s, ‖L k s‖ ≤ R) → L.IsSplitUnion unknot (L.append U hL) := fun L hL hLR =>
    ⟨_, 0, e, R, 1, Link.IsotopicB.refl _, hd',
      ⟨by rw [Link.sublink_castAddEmb_append]; exact Link.IsotopicB.refl L,
        fun k t => by rw [Link.append_castAdd]; exact mem_closedBall_zero_iff.2 (hLR k t)⟩,
      by rw [Link.sublink_natAddEmb_append]; exact hU.symm,
      fun l t => by rw [Link.append_natAdd]; exact hUb l t⟩
  refine ⟨Kp.append U fp, Km.append U fm, K0.append U f0,
    ⟨φ, hφ, ⟨Fin.castAdd 1 i, Fin.castAdd 1 j, a, b, c, d, hc, hd,
      fun t ht => by simpa using hi t ht, fun t ht => by simpa using hj t ht⟩, ?_, ?_, ?_, ?_, ?_⟩,
    split Kp fp fun k s => (hp k s).trans hRp, split Km fm fun k s => (hm k s).trans hRm,
    split K0 f0 fun k s => (h₀ k s).trans hR₀⟩
  · rw [← hcar]
    ext p
    simp only [mem_inter_iff, hcarU]
    exact ⟨fun ⟨q, hB⟩ => ⟨q.resolve_right fun hu => hUB p hu hB, hB⟩,
      fun ⟨q, hB⟩ => ⟨Or.inl q, hB⟩⟩
  · intro k s hs
    induction k using Fin.addCases with
    | left k => simpa using hoff k s (by simpa using hs)
    | right l => simp
  · rw [← h0car]
    ext p
    simp only [mem_inter_iff, hcarU]
    exact ⟨fun ⟨q, hB⟩ => ⟨q.resolve_right fun hu => hUB p hu hB, hB⟩,
      fun ⟨q, hB⟩ => ⟨Or.inl q, hB⟩⟩
  · ext p
    have h := Set.ext_iff.1 h0off p
    simp only [mem_sdiff, hcarU] at h ⊢
    tauto
  · intro k u l s he hs
    induction k using Fin.addCases with
    | left k =>
      induction l using Fin.addCases with
      | left l =>
        have hk : (K0.append U f0) (Fin.castAdd 1 k) = K0 k := funext (Link.append_castAdd _ _ _ k)
        have hl : (Kp.append U fp) (Fin.castAdd 1 l) = Kp l := funext (Link.append_castAdd _ _ _ l)
        rw [hk, hl] at he ⊢
        exact hdir k u l s he (by rwa [hl] at hs)
      | right l => simp only [Link.append_castAdd, Link.append_natAdd] at he; exact absurd he (f0 _ _ _ _)
    | right k =>
      induction l using Fin.addCases with
      | left l =>
        simp only [Link.append_castAdd, Link.append_natAdd] at he
        exact absurd he.symm (fp _ _ _ _)
      | right l =>
        have hk : (K0.append U f0) (Fin.natAdd m k) = U k := funext (Link.append_natAdd _ _ _ k)
        have hl : (Kp.append U fp) (Fin.natAdd n l) = U l := funext (Link.append_natAdd _ _ _ l)
        rw [hk, hl] at he ⊢
        obtain ⟨rfl, q, hq⟩ := U.injective he
        refine ⟨1, one_pos, ?_⟩
        rw [one_smul, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
        exact U.deriv_eq_of_sub_eq k q hq

namespace Link

/-- Outside any finitely many closed curves there is a direction whose ray from the origin meets
none of them. -/
theorem exists_ray_avoids (K : Link 𝓘(ℝ, E3) E3 n) :
    ∃ w : E3, w ≠ 0 ∧ ∀ i t, ∀ s : ℝ, 0 < s → s • w ≠ K i t := by
  let C : Option (Fin n) → Set E3 := fun o =>
    o.elim {0} fun i => range fun p : ℝ × ℝ => p.1 • K i p.2
  have hC : ∀ o, dimH (C o) ≤ (2 : ℕ) := by
    rintro (_ | i)
    · simp [C]
    · refine le_trans (ContDiff.dimH_range_le ?_) (by simp [Module.finrank_prod])
      exact contDiff_fst.smul (((K.contDiff i).of_le (by norm_cast)).comp contDiff_snd)
  have hlt : dimH (⋃ o, C o) < (Module.finrank ℝ E3 : ℕ) := by
    rw [dimH_iUnion, finrank_euclideanSpace_fin]
    exact lt_of_le_of_lt (iSup_le hC) (by norm_num)
  obtain ⟨w, hw⟩ := (dense_compl_of_dimH_lt_finrank hlt).nonempty
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hw
  refine ⟨w, fun h => hw none (by simp [C, h]), fun i t s hs e => hw (some i) ⟨(s⁻¹, t), ?_⟩⟩
  show s⁻¹ • K i t = w
  rw [← e, inv_smul_smul₀ hs.ne']

/-- A link with the standard unknot as last component and all others outside the standard cube is
a split union with the unknot: the circle shrinks inside the cube and moves out along a ray. -/
theorem isSplitUnion_of_unknot_in_standardBall {K : Link 𝓘(ℝ, E3) E3 n}
    {L : Link 𝓘(ℝ, E3) E3 (n + 1)} (hK : ∀ i t, K i t ∉ Skein.standardBall)
    (hL₁ : ∀ i t, L (Fin.castAdd 1 i) t = K i t)
    (hL₂ : ∀ t, L (Fin.natAdd n (0 : Fin 1)) t = unknot 0 t) : K.IsSplitUnion unknot L := by
  obtain ⟨w, hw0, hw⟩ := K.exists_ray_avoids
  obtain ⟨R, hR0, hR⟩ := K.exists_forall_norm_le
  have hu : ∀ t, ‖unknot 0 t‖ = 1 := fun t => by
    simp [unknot, Link.ofContDiff_apply, unknotCurve, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hK3 : ∀ i t (p : E3), ‖p‖ ≤ 3 → p ≠ K i t := fun i t p hp e =>
    hK i t fun k => (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (K i t) k).trans (e ▸ hp)
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 < T ∧ R + 1 < ‖T • w‖ := by
    refine ⟨(R + 2) / ‖w‖, by positivity, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw0)]
    linarith
  -- the path avoids the link at a positive distance
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, δ ≤ ‖K i t - (u * T) • w‖ := by
    have hA : IsCompact ((fun u : ℝ => (u * T) • w) '' Icc 0 1) :=
      isCompact_Icc.image (by fun_prop)
    have hB : IsClosed (⋃ i, range (K i)) :=
      isClosed_iUnion_of_finite fun i => (K.isCompact_range_component i).isClosed
    have hd : Disjoint ((fun u : ℝ => (u * T) • w) '' Icc 0 1) (⋃ i, range (K i)) := by
      rw [Set.disjoint_left]
      simp only [mem_iUnion, mem_range]
      rintro _ ⟨u, hu, rfl⟩ ⟨i, t, e⟩
      rcases hu.1.eq_or_lt with h | h
      · exact hK3 i t 0 (by simp) (by simpa [← h] using e.symm)
      · exact hw i t (u * T) (mul_pos h hT0) e.symm
    obtain ⟨δ, hδ, h⟩ := hd.exists_thickenings hA hB
    refine ⟨δ, hδ, fun u hu i t => le_of_not_gt fun hlt => ?_⟩
    refine Set.disjoint_left.1 h (mem_thickening_iff.2 ⟨(u * T) • w, ⟨u, hu, rfl⟩, ?_⟩)
      (self_subset_thickening hδ _ (mem_iUnion.2 ⟨i, t, rfl⟩))
    rwa [dist_eq_norm]
  obtain ⟨ε, hε0, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < δ :=
    ⟨min 1 (δ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  let C : E3 → ℝ → ℝ → E3 := fun p ρ t => p + ρ • unknot 0 t
  have move : ∀ (p : ℝ → E3) (ρ : ℝ → ℝ), ContDiff ℝ ∞ p → ContDiff ℝ ∞ ρ →
      (∀ u ∈ Icc (0 : ℝ) 1, 0 < ρ u) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i t s, K i t ≠ C (p u) (ρ u) s) →
      ∀ (M M' : Link 𝓘(ℝ, E3) E3 (n + 1)), (∀ i t, M (Fin.castAdd 1 i) t = K i t) →
        (∀ t, M (Fin.natAdd n (0 : Fin 1)) t = C (p 0) (ρ 0) t) →
        (∀ i t, M' (Fin.castAdd 1 i) t = K i t) →
        (∀ t, M' (Fin.natAdd n (0 : Fin 1)) t = C (p 1) (ρ 1) t) → M.IsotopicB M' := by
    intro p ρ hp hρ hpos hne M M' h1 h2 h3 h4
    refine isotopic_of_curveFamily M M'
      (fun u => Fin.addCases (fun i => K i) fun _ => C (p u) (ρ u)) (fun k => ?_)
      (fun u _ k => ?_) (fun u hu k t => ?_) (fun u hu k l s t => ?_) (fun k t => ?_) (fun k t => ?_)
    · induction k using Fin.addCases with
      | left i => simpa [Function.comp_def] using (K.contDiff i).comp contDiff_snd
      | right j => simpa [C, Function.comp_def] using
          (hp.comp contDiff_fst).add ((hρ.comp contDiff_fst).smul ((unknot.contDiff 0).comp contDiff_snd))
    · induction k using Fin.addCases with
      | left i => simpa using K.periodic i
      | right j => intro t; simp [C, unknot.periodic 0 t]
    · induction k using Fin.addCases with
      | left i => simpa using K.deriv_ne_zero i t
      | right j =>
        simp only [Fin.addCases_right, C]
        rw [deriv_const_add, deriv_fun_const_smul _ (((unknot.contDiff 0).differentiable (by simp)) t)]
        exact smul_ne_zero (hpos u hu).ne' (unknot.deriv_ne_zero 0 t)
    · induction k using Fin.addCases with
      | left i =>
        induction l using Fin.addCases with
        | left i' =>
          simp only [Fin.addCases_left]
          intro h
          obtain ⟨rfl, q⟩ := K.injective h
          exact ⟨rfl, q⟩
        | right j' => simp only [Fin.addCases_left, Fin.addCases_right]; exact fun h => absurd h (hne u hu i s t)
      | right j =>
        induction l using Fin.addCases with
        | left i' => simp only [Fin.addCases_left, Fin.addCases_right]; exact fun h => absurd h.symm (hne u hu i' t s)
        | right j' =>
          simp only [Fin.addCases_right]
          intro h
          exact ⟨congrArg _ (Subsingleton.elim j j'),
            (unknot.injective (smul_right_injective E3 (hpos u hu).ne' (add_left_cancel h))).2⟩
    · induction k using Fin.addCases with
      | left i => simp [h1]
      | right j => rw [Subsingleton.elim j 0]; simp [h2]
    · induction k using Fin.addCases with
      | left i => simp [h3]
      | right j => rw [Subsingleton.elim j 0]; simp [h4]
  -- the small circle at the origin and at the end of the path
  have hpath : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t s, K i t ≠ C ((u * T) • w) ε s := fun u hu' i t s e => by
    have := hsep u hu' i t
    rw [e] at this
    simp [C, norm_smul, hu, abs_of_pos hε0] at this
    linarith
  have hball : ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ i t s, K i t ≠ C 0 ρ s := fun ρ hρ i t s =>
    (hK3 i t (C 0 ρ s) (by simp [C, norm_smul, hu, abs_of_pos hρ.1]; linarith [hρ.2])).symm
  obtain ⟨A₁, hA₁, e₁⟩ := unknot.exists_isotopic_smul hε0
  obtain ⟨A₂, hA₂, e₂⟩ := A₁.exists_isotopic_translate (-(T • w))
  have hA₁K : ∀ i j s t, K i s ≠ A₁ j t := fun i j s t => by
    rw [Subsingleton.elim j 0, e₁]
    simpa [C] using hball ε ⟨hε0, hε1⟩ i s t
  have hA₂K : ∀ i j s t, K i s ≠ A₂ j t := fun i j s t => by
    rw [Subsingleton.elim j 0, e₂, e₁]
    simpa [C, add_comm] using hpath 1 ⟨zero_le_one, le_rfl⟩ i s t
  have hend : L.IsotopicB (K.append A₂ hA₂K) := by
    refine (move (fun _ => 0) (fun u => 1 - u * (1 - ε)) contDiff_const (by fun_prop)
      (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu i t s => hball _ ⟨by nlinarith [hu.1, hu.2],
        by nlinarith [hu.1, hu.2]⟩ i t s) L (K.append A₁ hA₁K) hL₁ (fun t => by simp [hL₂, C])
      (fun i t => Link.append_castAdd _ _ _ i t)
      (fun t => by rw [Link.append_natAdd, e₁]; simp [C])).trans
      (move (fun u => (u * T) • w) (fun _ => ε) (by fun_prop) contDiff_const (fun _ _ => hε0)
        (fun u hu i t s => hpath u hu i t s) (K.append A₁ hA₁K) (K.append A₂ hA₂K)
        (fun i t => Link.append_castAdd _ _ _ i t)
        (fun t => by rw [Link.append_natAdd, e₁]; simp [C])
        (fun i t => Link.append_castAdd _ _ _ i t)
        (fun t => by rw [Link.append_natAdd, e₂, e₁]; simp [C, add_comm]))
  refine ⟨K.append A₂ hA₂K, 0, T • w, R, ε, hend,
    disjoint_closedBall_of_lt_norm (by linarith), ⟨?_, fun i t => ?_⟩, ?_, fun j t => ?_⟩
  · rw [Link.sublink_castAddEmb_append]; exact IsotopicB.refl K
  · rw [Link.append_castAdd]; exact mem_closedBall_zero_iff.2 (hR i t)
  · rw [Link.sublink_natAddEmb_append]; exact (hA₁.trans hA₂).symm
  · rw [Link.append_natAdd, Subsingleton.elim j 0, e₂, e₁]
    simp [mem_closedBall, dist_eq_norm, norm_smul, hu, abs_of_pos hε0]

end Link

end Knot
