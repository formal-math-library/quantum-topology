/-
Levels that cut Legendrian curves over the disc with bands into clear slabs.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.CentreStrand
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Front

/-!
# Levels

Finitely many Legendrian curves over the disc with bands are cut by finitely many heights into slabs
in which the trajectories of the Liouville field that leave the curves near the two heights do not
meet the curves again.  So in each slab the curves can be prolonged along these trajectories to
disjoint arcs of the page that run from the boundary to the boundary.

## Main definitions

* `FurtherProofs.ContactClass.IsGenericSystem`: Legendrian curves in general position.

## Main results

* `FurtherProofs.ContactClass.IsGenericSystem.exists_levels`: the heights.
-/

open Set Function Filter Topology FarFloer.Contact.BandedDisc ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Clear slabs are thick.**  If no trajectory through an end of a strand passes a point of the
front of height `l` or `r`, then the trajectories that leave the front near these heights miss the
front in a slab that is a little larger than a given clear slab. -/
theorem IsFront.eventually_isClearSlab {ι : Type*} [Finite ι] {a b : ι → ℝ} {U v : ι → ℝ → ℝ}
    {η : ℝ} (h : IsFront a b U v η) (hv : ∀ i, ContinuousOn (v i) (Ioo (a i) (b i))) {l r : ℝ}
    (hlr : IsClearSlab a b U v l r)
    (hend : ∀ i k, ∀ y ∈ Icc (a i) (b i), U i y = l ∨ U i y = r →
      (y : Real.Angle) ≠ a k ∧ (y : Real.Angle) ≠ b k) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ i k, ∀ y ∈ Ioo (a i) (b i), ∀ z ∈ Ioo (a k) (b k),
      |U i y - l| ≤ δ ∨ |U i y - r| ≤ δ → U k z ∈ Icc (l - δ) (r + δ) → (y : Real.Angle) = z →
        v i y ≤ v k z → i = k ∧ y = z := by
  refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
  by_contra hcon
  obtain ⟨δ, hδ, hδP⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  have hδ0 : Tendsto δ atTop (𝓝 0) := hδ.mono_right nhdsWithin_le_nhds
  push Not at hδP
  choose y hy z hz hUy hUz hyz hvyz hne using hδP
  obtain ⟨y₀, hy₀, φ, hφ, hφy⟩ := isCompact_Icc.tendsto_subseq fun n => Ioo_subset_Icc_self (hy n)
  obtain ⟨z₀, hz₀, ψ, hψ, hψz⟩ := isCompact_Icc.tendsto_subseq
    fun n => Ioo_subset_Icc_self (hz (φ n))
  have hχ : Tendsto (fun n => φ (ψ n)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hyl : Tendsto (fun n => y (φ (ψ n))) atTop (𝓝 y₀) := hφy.comp hψ.tendsto_atTop
  have hzl : Tendsto (fun n => z (φ (ψ n))) atTop (𝓝 z₀) := hψz
  have hδl : Tendsto (fun n => δ (φ (ψ n))) atTop (𝓝 0) := hδ0.comp hχ
  have hUl : Tendsto (fun n => U i (y (φ (ψ n)))) atTop (𝓝 (U i y₀)) :=
    ((h.continuousOn i) y₀ hy₀).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hyl, Eventually.of_forall fun n => Ioo_subset_Icc_self (hy _)⟩)
  have hUl' : Tendsto (fun n => U k (z (φ (ψ n)))) atTop (𝓝 (U k z₀)) :=
    ((h.continuousOn k) z₀ hz₀).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hzl, Eventually.of_forall fun n => Ioo_subset_Icc_self (hz _)⟩)
  have h1 : U i y₀ = l ∨ U i y₀ = r := by
    have := le_of_tendsto_of_tendsto' ((hUl.sub_const l).abs.min (hUl.sub_const r).abs) hδl
      fun n => min_le_iff.2 (hUy _)
    exact (min_le_iff.1 this).imp (fun h => sub_eq_zero.1 (abs_nonpos_iff.1 h))
      fun h => sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have h2 : U k z₀ ∈ Icc l r :=
    ⟨le_of_tendsto_of_tendsto' (by simpa using hδl.const_sub l) hUl' fun n => (hUz _).1,
      le_of_tendsto_of_tendsto' hUl' (by simpa using hδl.const_add r) fun n => (hUz _).2⟩
  have h3 : (y₀ : Real.Angle) = z₀ := by
    refine tendsto_nhds_unique ((Real.Angle.continuous_coe.tendsto _).comp hyl) ?_
    exact ((Real.Angle.continuous_coe.tendsto _).comp hzl).congr fun n => (hyz _).symm
  have hy₀' : y₀ ∈ Ioo (a i) (b i) :=
    ⟨hy₀.1.lt_of_ne fun h => (hend i i y₀ hy₀ h1).1 (by rw [h]),
      hy₀.2.lt_of_ne fun h => (hend i i y₀ hy₀ h1).2 (by rw [h])⟩
  have hz₀' : z₀ ∈ Ioo (a k) (b k) :=
    ⟨hz₀.1.lt_of_ne fun h => (hend i k y₀ hy₀ h1).1 (by rw [h3, h]),
      hz₀.2.lt_of_ne fun h => (hend i k y₀ hy₀ h1).2 (by rw [h3, h])⟩
  have h4 : v i y₀ ≤ v k z₀ := le_of_tendsto_of_tendsto'
    (((hv i).continuousAt (isOpen_Ioo.mem_nhds hy₀')).tendsto.comp hyl)
    (((hv k).continuousAt (isOpen_Ioo.mem_nhds hz₀')).tendsto.comp hzl) fun n => hvyz _
  obtain ⟨rfl, rfl⟩ := hlr i k y₀ hy₀' z₀ hz₀' h1 h2 h3 h4
  have h5 : Tendsto (fun n => y (φ (ψ n)) - z (φ (ψ n))) atTop (𝓝 0) := by
    simpa using hyl.sub hzl
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 h5 _ Real.two_pi_pos).exists
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (hyz (φ (ψ n)))
  rw [Real.dist_0_eq_abs, hm, abs_mul, abs_of_pos Real.two_pi_pos,
    mul_lt_iff_lt_one_right Real.two_pi_pos] at hn
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn)
  rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at hm
  exact hne (φ (ψ n)) rfl hm

/-- The directions of the ends are finitely many. -/
theorem exists_le_coe_eq (d m : ℕ) :
    ∃ q ≤ 2 * d, ((π * m / d : ℝ) : Real.Angle) = (π * q / d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, le_rfl, by simp⟩
  refine ⟨m % (2 * d), (Nat.mod_lt _ (by omega)).le,
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨(m / (2 * d) : ℕ), ?_⟩⟩
  have h : ((2 * d : ℕ) : ℝ) * (m / (2 * d) : ℕ) + (m % (2 * d) : ℕ) = m := by
    exact_mod_cast Nat.div_add_mod m (2 * d)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  generalize m / (2 * d) = k at h ⊢
  generalize m % (2 * d) = q at h ⊢
  rw [← h]
  push_cast
  field_simp
  exact add_sub_cancel_right _ _

/-- A bounded interval contains finitely many numbers with a given angle. -/
theorem finite_setOf_coe_eq (a b x : ℝ) : {y ∈ Icc a b | (y : Real.Angle) = x}.Finite := by
  refine ((Set.finite_Icc ⌊(a - x) / (2 * π)⌋ ⌈(b - x) / (2 * π)⌉).image
    fun m : ℤ => x + 2 * π * m).subset fun y hy => ?_
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hy.2
  have hπ := Real.two_pi_pos
  refine ⟨m, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, by simp only; linarith⟩
  · rw [div_lt_iff₀ hπ]
    nlinarith [hy.1.1]
  · rw [lt_div_iff₀ hπ]
    nlinarith [hy.1.2]

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]

/-- Finitely many Legendrian curves `(p k, t k)` on the interval from `a` to `b`, for the form
`C dt + λ` over the disc with bands, *in general position*: the height `t k` has isolated critical
points, none of them over the skeleton or the middles of the bands but for the centre of the disc,
and points over one point of the page have heights that differ by `η` or more. -/
structure IsGenericSystem {κ : Type*} (B : BandedPlane e Y)
    (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (C η : ℝ) (p : κ → ℝ → Y)
    (t : κ → ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The curves are smooth. -/
  contMDiffAt : ∀ k, ∀ u ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (p k) u
  /-- The heights are smooth. -/
  contDiffAt : ∀ k, ∀ u ∈ Icc a b, ContDiffAt ℝ ∞ (t k) u
  /-- The curves lie over the compact part. -/
  height_nonneg : ∀ k, ∀ u ∈ Icc a b, ∀ᶠ r in 𝓝 u, 0 ≤ B.height (p k r)
  /-- The curves are Legendrian. -/
  legendrian : ∀ k, ∀ u ∈ Icc a b, ∀ᶠ r in 𝓝 u,
    C * deriv (t k) r = -lam (p k r) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (p k) r (1 : ℝ)]
  /-- Critical points are isolated. -/
  isolated : ∀ k, ∀ u ∈ Icc a b, ∀ᶠ r in 𝓝[≠] u, deriv (t k) r ≠ 0
  /-- Critical points avoid the skeleton and the middles of the bands, or the curves pass through
  the centre. -/
  notMem_skeleton : ∀ k, ∀ u ∈ Icc a b, deriv (t k) u = 0 → p k u ∉ B.skeleton ∪ B.cocores ∨
    p k u = B.disc 0 ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (p k) u (1 : ℝ) ≠ 0
  /-- Points over one point have different heights. -/
  eq_of_eq : ∀ k k', ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, p k u = p k' u' → |t k u - t k' u'| < η →
    t k u = t k' u'
  /-- The curves meet in their ends only. -/
  eq_of_mem : ∀ k k', ∀ u ∈ Ioo a b, ∀ u' ∈ Icc a b, p k u = p k' u' → t k u = t k' u' →
    k = k' ∧ u = u'

/-- **Slabs.**  Finitely many heights cut a system of Legendrian curves in general position into
slabs in which the trajectories of the Liouville field that leave the curves near the two heights do
not meet the curves again. -/
theorem IsGenericSystem.exists_levels {κ : Type} [Finite κ] {B : BandedPlane e Y}
    {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {C η : ℝ} {p : κ → ℝ → Y}
    {t : κ → ℝ → ℝ} {a b : ℝ} (h : IsGenericSystem B lam C η p t a b) (hB : B.IsLiouville lam)
    (hC : 0 < C) (hη : 0 < η) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (l : ℕ → ℝ), ∃ δ > 0, (∀ k, ∀ u ∈ Icc a b, t k u ∈ Ioo (l 0 + δ) (l n - δ)) ∧
      (∀ i < n, l i + 2 * δ < l (i + 1) ∧ l (i + 1) < l i + ε) ∧
      (∀ i ≤ n, ∀ k, ∀ u ∈ Icc a b, |t k u - l i| ≤ δ → u ∈ Ioo a b ∧ deriv (t k) u ≠ 0 ∧
        ∃ y v, HasDirection B (p k u) y v ∧ ∀ j : ℕ, (y : Real.Angle) ≠ (π * j / d : ℝ)) ∧
      ∀ i < n, ∀ k k', ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, |t k u - l i| ≤ δ ∨ |t k u - l (i + 1)| ≤ δ →
        t k' u' ∈ Icc (l i - δ) (l (i + 1) + δ) → ∀ y y' v v', HasDirection B (p k u) y v →
          HasDirection B (p k' u') y' v' → (y : Real.Angle) = y' → v ≤ v' → k = k' ∧ u = u' := by
  classical
  -- the strands
  have hstr : ∀ k, ∃ (n : ℕ) (α β : Fin n × Bool → ℝ), (∀ i, a ≤ α i ∧ α i ≤ β i ∧ β i ≤ b ∧
      ∃ y v, IsStrand B C (p k) (t k) (α i) (β i) y v) ∧
      (Pairwise fun i j => Disjoint (Ioo (α i) (β i)) (Ioo (α j) (β j))) ∧
      {u ∈ Icc a b | ∀ i, u ∉ Ioo (α i) (β i)}.Finite := fun k =>
    exists_pieces (P := fun α β => ∃ y v, IsStrand B C (p k) (t k) α β y v)
      (fun _ _ _ _ ⟨y, v, h⟩ h1 h2 => ⟨y, v, h.mono h1 h2⟩) hab fun u hu => by
        by_cases h0 : p k u = B.disc 0 ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (p k) u (1 : ℝ) ≠ 0
        · obtain ⟨ε, hε, h1, h2⟩ := exists_isStrand_centre hB (h.contMDiffAt k u hu)
            (h.legendrian k u hu) (h.height_nonneg k u hu) (h.isolated k u hu) h0.1 h0.2
          exact ⟨ε, hε, h2, h1⟩
        · obtain ⟨ε, hε, h1, h2⟩ := exists_isStrand hB hC.ne' (h.contMDiffAt k u hu)
            (h.legendrian k u hu) (h.height_nonneg k u hu) (h.isolated k u hu)
            fun h1 => (h.notMem_skeleton k u hu h1).resolve_right h0
          exact ⟨ε, hε, h2, h1⟩
  choose n α β hαβ hdis hfin using hstr
  choose y v hs using fun k i => (hαβ k i).2.2.2
  have hsub : ∀ k i, Icc (α k i) (β k i) ⊆ Icc a b := fun k i =>
    Icc_subset_Icc (hαβ k i).1 (hαβ k i).2.2.1
  have hsub' : ∀ k i, Ioo (α k i) (β k i) ⊆ Ioo a b := fun k i =>
    Ioo_subset_Ioo (hαβ k i).1 (hαβ k i).2.2.1
  have hvpos : ∀ k i, ∀ u ∈ Ioo (α k i) (β k i), 0 < v k i u := fun k i u hu => by
    obtain ⟨_, _, _, _, _, _, h1⟩ := ((hs k i).2.2 u hu).1
    rw [h1]
    exact exitSize_pos _
  let ι := Σ k, Fin (n k) × Bool
  choose l r σ hlr h2 h3 h4 h5 h6 h7 h8 using fun i : ι => exists_graph (hαβ i.1 i.2).2.1 hC
    (hs i.1 i.2).1 (fun u hu => (h.contDiffAt i.1 u (hsub _ _ hu)).continuousAt.continuousWithinAt :
      ContinuousOn (t i.1) _) fun u hu => ⟨hvpos _ _ u hu, (h.contDiffAt i.1 u
        (hsub _ _ (Ioo_subset_Icc_self hu))).differentiableAt (by simp), ((hs i.1 i.2).2.2 u hu).2⟩
  have hidx : ∀ i j : ι, i.1 = j.1 → ∀ u, u ∈ Ioo (α i.1 i.2) (β i.1 i.2) →
      u ∈ Ioo (α j.1 j.2) (β j.1 j.2) → i = j := by
    rintro ⟨k, i⟩ ⟨k', j⟩ hk u hu hu'
    obtain rfl : k = k' := hk
    by_contra hne
    exact Set.disjoint_left.1 (hdis k fun h => hne (congrArg (Sigma.mk k) h)) hu hu'
  have hdir : ∀ i : ι, ∀ x ∈ Ioo (l i) (r i),
      HasDirection B (p i.1 (σ i x)) x (v i.1 i.2 (σ i x)) := fun i x hx => by
    have := ((hs i.1 i.2).2.2 _ (h5 i x hx)).1
    rwa [(h4 i x (Ioo_subset_Icc_self hx)).2] at this
  have hfront : IsFront l r (fun i => t i.1 ∘ σ i) (fun i x => v i.1 i.2 (σ i x) / C) η := by
    refine ⟨h7, h8, fun i x hx => div_pos (hvpos _ _ _ (h5 i x hx)) hC,
      fun i k x hx z hz hxz hv hU => ?_⟩
    have hp := (hdir i x hx).eq (((div_left_inj' hC.ne').1 hv).symm ▸ hdir k z hz) hxz
    have hi := hsub' _ _ (h5 i x hx)
    have hk := hsub' _ _ (h5 k z hz)
    obtain ⟨h1, h2⟩ := h.eq_of_mem _ _ _ hi _ (Ioo_subset_Icc_self hk) hp
      (h.eq_of_eq _ _ _ (Ioo_subset_Icc_self hi) _ (Ioo_subset_Icc_self hk) hp hU)
    obtain rfl := hidx i k h1 _ (h5 i x hx) (h2 ▸ h5 k z hz)
    refine ⟨rfl, ?_⟩
    rw [← (h4 i x (Ioo_subset_Icc_self hx)).2, ← (h4 i z (Ioo_subset_Icc_self hz)).2, h2]
  -- the directions and heights to be avoided
  let E : κ → Set ℝ := fun k => {u ∈ Icc a b | ∀ i, u ∉ Ioo (α k i) (β k i)}
  let D : κ → ℝ → ℝ := fun k u => if h : ∃ y v, HasDirection B (p k u) y v then h.choose else 0
  let Θ : Set ℝ := range l ∪ range r ∪ (fun j : ℕ => π * j / d) '' Iic (2 * d) ∪ ⋃ k, D k '' E k
  have hΘ : Θ.Finite := (((finite_range l).union (finite_range r)).union
    ((finite_Iic _).image _)).union (finite_iUnion fun k => (hfin k).image _)
  let F : Set ℝ := (⋃ k, t k '' E k) ∪
    ⋃ i : ι, (t i.1 ∘ σ i) '' ⋃ θ ∈ Θ, {x ∈ Icc (l i) (r i) | (x : Real.Angle) = θ}
  have hF : F.Finite := (finite_iUnion fun k => (hfin k).image _).union
    (finite_iUnion fun i => (hΘ.biUnion fun θ _ => finite_setOf_coe_eq _ _ θ).image _)
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, ∀ u ∈ Icc a b, |t k u| ≤ M := by
    choose c hc using fun k => isCompact_Icc.exists_bound_of_continuousOn (f := t k)
      fun u hu => (h.contDiffAt k u hu).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (finite_range c).bddAbove
    exact ⟨M, fun k u hu => (hc k u hu).trans (hM (mem_range_self k))⟩
  obtain ⟨N, L, hL0, hLN, hLF, hL⟩ := hfront.exists_levels hη hε hF (-M) M
  -- directions at heights off `F`
  have hnot : ∀ i : ι, ∀ x ∈ Icc (l i) (r i), t i.1 (σ i x) ∉ F → ∀ θ ∈ Θ, (x : Real.Angle) ≠ θ :=
    fun i x hx hF θ hθ h => hF (Or.inr (mem_iUnion.2 ⟨i, x, mem_biUnion hθ ⟨hx, h⟩, rfl⟩))
  have hthick : ∀ i < N, ∀ᶠ δ in 𝓝[>] 0, ∀ j k, ∀ x ∈ Ioo (l j) (r j), ∀ z ∈ Ioo (l k) (r k),
      |t j.1 (σ j x) - L i| ≤ δ ∨ |t j.1 (σ j x) - L (i + 1)| ≤ δ →
        t k.1 (σ k z) ∈ Icc (L i - δ) (L (i + 1) + δ) → (x : Real.Angle) = z →
          v j.1 j.2 (σ j x) / C ≤ v k.1 k.2 (σ k z) / C → j = k ∧ x = z := fun i hi => by
    refine hfront.eventually_isClearSlab (fun j => ?_) (hL i hi).2.2 fun j k x hx hU => ?_
    · exact (((hs j.1 j.2).2.1.comp ((h6 j).mono Ioo_subset_Icc_self) (h5 j)).div_const C)
    · have hxF : t j.1 (σ j x) ∉ F := by
        rcases hU with hU | hU
        · exact fun h => hLF i hi.le ((show t j.1 (σ j x) = L i from hU) ▸ h)
        · exact fun h => hLF (i + 1) hi ((show t j.1 (σ j x) = L (i + 1) from hU) ▸ h)
      exact ⟨hnot j x hx hxF _ (Or.inl (Or.inl (Or.inl (mem_range_self k)))),
        hnot j x hx hxF _ (Or.inl (Or.inl (Or.inr (mem_range_self k))))⟩
  have hsmall : ∀ {c : ℝ}, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < c := fun hc =>
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < -M - L 0 ∧ δ < L N - M ∧
      (∀ i ∈ Iic N, ∀ x ∈ F, δ < |x - L i|) ∧ (∀ i ∈ Iio N, δ < (L (i + 1) - L i) / 2) ∧
      ∀ i ∈ Iio N, ∀ j k, ∀ x ∈ Ioo (l j) (r j), ∀ z ∈ Ioo (l k) (r k),
        |t j.1 (σ j x) - L i| ≤ δ ∨ |t j.1 (σ j x) - L (i + 1)| ≤ δ →
          t k.1 (σ k z) ∈ Icc (L i - δ) (L (i + 1) + δ) → (x : Real.Angle) = z →
            v j.1 j.2 (σ j x) / C ≤ v k.1 k.2 (σ k z) / C → j = k ∧ x = z := by
    refine eventually_mem_nhdsWithin.and ((hsmall (sub_pos.2 hL0)).and ((hsmall (sub_pos.2 hLN)).and
      (((finite_Iic N).eventually_all.2 fun i hi => hF.eventually_all.2 fun x hx =>
        hsmall (abs_pos.2 (sub_ne_zero.2 (fun h => hLF i hi (h ▸ hx) : x ≠ L i)))).and
      (((finite_Iio N).eventually_all.2 fun i hi => hsmall (half_pos (sub_pos.2 (hL i hi).1))).and
        ((finite_Iio N).eventually_all.2 hthick)))))
  obtain ⟨δ, hδ0, hδ1, hδ2, hδF, hδL, hδt⟩ := hδ.exists
  -- near a level a curve is on a strand, in a direction off `Θ`
  have hnear : ∀ i ≤ N, ∀ k, ∀ u ∈ Icc a b, |t k u - L i| ≤ δ → ∃ j : Fin (n k) × Bool,
      u ∈ Ioo (α k j) (β k j) ∧ ∀ θ ∈ Θ, (y k j u : Real.Angle) ≠ θ := fun i hi k u hu hd => by
    have huF : t k u ∉ F := fun h => (hδF i hi _ h).not_ge hd
    by_contra! hcon
    have huE : u ∉ E k := fun h => huF (Or.inl (mem_iUnion.2 ⟨k, u, h, rfl⟩))
    obtain ⟨j, hj⟩ : ∃ j, u ∈ Ioo (α k j) (β k j) := by
      by_contra! h
      exact huE ⟨hu, h⟩
    obtain ⟨θ, hθ, h⟩ := hcon j hj
    have h9 := h2 ⟨k, j⟩ u (Ioo_subset_Icc_self hj)
    exact hnot ⟨k, j⟩ _ h9.1 (by rw [h9.2]; exact huF) θ hθ h
  refine ⟨N, L, δ, hδ0, fun k u hu => ?_, fun i hi => ⟨by linarith [hδL i hi], (hL i hi).2.1⟩,
    fun i hi k u hu hd => ?_, fun i hi k k' u hu u' hu' hd hd' x x' w w' hx hx' hxx hww => ?_⟩
  · have := abs_le.1 (hM k u hu)
    exact ⟨(lt_sub_iff_add_lt'.1 hδ1).trans_le this.1, this.2.trans_lt (lt_sub_comm.1 hδ2)⟩
  · obtain ⟨j, hj, hθ⟩ := hnear i hi k u hu hd
    refine ⟨hsub' k j hj, ((hs k j).2.2 u hj).2.1, _, _, ((hs k j).2.2 u hj).1, fun m => ?_⟩
    obtain ⟨q, hq, hm⟩ := exists_le_coe_eq d m
    rw [hm]
    exact hθ _ (Or.inl (Or.inr ⟨q, hq, rfl⟩))
  · obtain ⟨i', hi', hd''⟩ : ∃ i' ≤ N, |t k u - L i'| ≤ δ :=
      hd.elim (fun h => ⟨i, hi.le, h⟩) fun h => ⟨i + 1, hi, h⟩
    obtain ⟨j, hj, hθ⟩ := hnear i' hi' k u hu hd''
    obtain ⟨h9, rfl⟩ := ((hs k j).2.2 u hj).1.unique hx
    by_cases hE : u' ∈ E k'
    · have hex : ∃ y v, HasDirection B (p k' u') y v := ⟨_, _, hx'⟩
      have h10 : (D k' u' : Real.Angle) = x' := by
        simp only [D, dif_pos hex]
        exact (hex.choose_spec.choose_spec.unique hx').1
      exact absurd (h9.trans (hxx.trans h10.symm)) (hθ _ (Or.inr (mem_iUnion.2 ⟨k', u', hE, rfl⟩)))
    · obtain ⟨j', hj'⟩ : ∃ j, u' ∈ Ioo (α k' j) (β k' j) := by
        by_contra! h
        exact hE ⟨hu', h⟩
      obtain ⟨h10, rfl⟩ := ((hs k' j').2.2 u' hj').1.unique hx'
      have h11 := (h2 ⟨k, j⟩ u (Ioo_subset_Icc_self hj)).2
      have h12 := (h2 ⟨k', j'⟩ u' (Ioo_subset_Icc_self hj')).2
      obtain ⟨h13, h14⟩ := hδt i hi ⟨k, j⟩ ⟨k', j'⟩ _ (h3 ⟨k, j⟩ u hj) _ (h3 ⟨k', j'⟩ u' hj')
        (by rwa [h11]) (by rwa [h12]) (h9.trans (hxx.trans h10.symm))
        (by rw [h11, h12]; exact div_le_div_of_nonneg_right hww hC.le)
      cases h13
      exact ⟨rfl, by rw [← h11, ← h12, h14]⟩

end FurtherProofs.ContactClass
