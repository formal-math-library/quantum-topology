/-
Geodesics, compact balls and scalings of orthant spaces.
-/
import Canon.Lemmas.Geometry.CATZero.Radial
import Canon.Lemmas.Geometry.CATZero.Segments
import Canon.Lemmas.Geometry.OrthantSpace.Basic

/-!
# Geodesics and scalings of orthant spaces

An orthant is convex in the weights, so an orthant space has approximate midpoints. On finitely
many vertices its closed balls are compact, so it has geodesics. The scalings of the weights make
it a space with a radial structure, flat near each point as nearby points share an orthant with it.

## Main definitions

* `Geometry.OrthantSpace.radial G S`: the radial structure.

## Main results

* `Geometry.OrthantSpace.properSpace`: closed balls are compact on finitely many vertices.
* `Geometry.OrthantSpace.hasGeodesics_of_finite`: geodesics on finitely many vertices.
-/

noncomputable section

open Set Function Metric.Glued

namespace Geometry.OrthantSpace

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

/-- The segment between two points of one orthant stays in it. -/
theorem Joined.exists_between {p q : OrthantSpace G S} (h : Joined p q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ o, vec o = (1 - t) • vec p + t • vec q ∧ Joined p o ∧ Joined o q := by
  have hsub : support ((1 - t) • p.weight + t • q.weight) ⊆
      support p.weight ∪ support q.weight := fun z hz => by
    by_contra hc
    simp only [mem_union, mem_support, not_or, not_not] at hc
    exact hz (by simp [hc.1, hc.2])
  refine ⟨⟨_, (p.finite.union q.finite).subset hsub, hsub.trans (union_subset p.subset q.subset),
    h.subset hsub, fun v => ?_⟩, rfl, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (p.nonneg v)) (mul_nonneg ht.1 (q.nonneg v))
  · exact h.subset (union_subset subset_union_left hsub)
  · exact h.subset (union_subset hsub subset_union_right)

/-- Along a broken line of length `L` there is a point at most `s` from the first end and at most
`L - s` from the second. -/
theorem Broken.exists_between {p q : OrthantSpace G S} {L : ℝ} (h : Broken p q L) {s : ℝ}
    (hs : s ∈ Icc 0 L) : ∃ o, dist p o ≤ s ∧ dist o q ≤ L - s := by
  induction h using Broken.induction with
  | refl => exact ⟨p, by simpa using hs.1, by rw [dist_self]; exact sub_nonneg.2 hs.2⟩
  | step x y L hx hj ih =>
    rcases le_or_gt s L with hsL | hsL
    · obtain ⟨o, ho, ho'⟩ := ih ⟨hs.1, hsL⟩
      exact ⟨o, ho, by linarith [dist_triangle o x y, (dist_eq_of_joined hj).le]⟩
    · set l := ‖vec x - vec y‖
      have hl : 0 < l := by linarith [hs.2]
      set t := (s - L) / l with ht
      have ht' : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hl.le, (div_le_one hl).2 (by linarith [hs.2])⟩
      obtain ⟨o, e, hxo, hoy⟩ := hj.exists_between ht'
      have htl : t * l = s - L := div_mul_cancel₀ _ hl.ne'
      refine ⟨o, ?_, ?_⟩
      · rw [show s = L + t * l by rw [htl]; ring]
        refine (dist_triangle p x o).trans (add_le_add (dist_le_of_broken hx) ?_)
        rw [dist_eq_of_joined hxo, e, show vec x - ((1 - t) • vec x + t • vec y) =
          t • (vec x - vec y) by module, norm_smul, Real.norm_of_nonneg ht'.1]
      · rw [dist_eq_of_joined hoy, e, show (1 - t) • vec x + t • vec y - vec y =
          (1 - t) • (vec x - vec y) by module, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 ht'.2), sub_mul, one_mul, htl]
        exact le_of_eq (by ring)

/-- The orthant space has approximate midpoints. -/
theorem exists_near_midpoint (p q : OrthantSpace G S) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, dist p m ≤ dist p q / 2 + ε ∧ dist m q ≤ dist p q / 2 + ε := by
  obtain ⟨L, hL, hC⟩ := exists_broken_lt (lt_add_of_pos_right (dist p q) hε)
  have h := dist_le_of_broken hC
  have h0 := dist_nonneg (x := p) (y := q)
  obtain ⟨m, hm, hm'⟩ := hC.exists_between (s := dist p q / 2) ⟨by linarith, by linarith⟩
  exact ⟨m, by linarith, by linarith⟩

/-- On finitely many vertices closed balls are compact. -/
theorem properSpace (hS : S.Finite) : ProperSpace (OrthantSpace G S) := by
  classical
  have := hS.fintype
  refine ⟨fun o R => ?_⟩
  let K : Set V → Set (S → ℝ) := fun T =>
    Set.pi univ (fun v => Icc 0 (o.weight v + R)) ∩ ⋂ v : S, {w | v.1 ∈ T ∨ w v = 0}
  have hK : ∀ T, IsCompact (K T) := fun T =>
    (isCompact_univ_pi fun v => isCompact_Icc).inter_right <| isClosed_iInter fun v => by
      by_cases hv : v.1 ∈ T
      · simp [hv]
      · simpa [hv] using isClosed_eq (continuous_apply v) continuous_const
  let ext : (S → ℝ) → V → ℝ := fun w v => if h : v ∈ S then w ⟨v, h⟩ else 0
  have hext : ∀ {T} {w : S → ℝ}, w ∈ K T → support (ext w) ⊆ T ∩ S := fun {T w} hw v hv => by
    by_cases h : v ∈ S
    · exact ⟨(mem_iInter.1 hw.2 ⟨v, h⟩).resolve_right (by simpa [ext, h] using hv), h⟩
    · simp [ext, h] at hv
  let g : ∀ T : {T : Set V // G.IsClique T}, K T.1 → OrthantSpace G S := fun T w =>
    ⟨ext w.1, hS.subset ((hext w.2).trans inter_subset_right), (hext w.2).trans inter_subset_right,
      T.2.subset ((hext w.2).trans inter_subset_left), fun v => by
        by_cases h : v ∈ S
        · simpa [ext, h] using (w.2.1 ⟨v, h⟩ trivial).1
        · simp [ext, h]⟩
  have hvec : ∀ T w, vec (g T w) = ∑ v : S, lp.single 2 v.1 (w.1 v) := fun T w => by
    ext v
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases h : v ∈ S
    · rw [Finset.sum_eq_single ⟨v, h⟩]
      · simp [g, ext, h]
      · intro u _ hu
        exact lp.single_apply_ne _ _ _ fun e => hu (Subtype.ext e.symm)
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [g, ext, h]
      · intro u _
        exact lp.single_apply_ne _ _ _ fun e => h (e ▸ u.2)
  have hg : ∀ T, Continuous (g T) := fun T => by
    refine continuous_iff_continuous_dist.2 ?_
    have e : ∀ u v : K T.1, dist (g T u) (g T v) = ‖vec (g T u) - vec (g T v)‖ := fun u v =>
      dist_eq_of_joined (T.2.subset (union_subset ((hext u.2).trans inter_subset_left)
        ((hext v.2).trans inter_subset_left)))
    have hc : Continuous fun u : K T.1 => vec (g T u) := by
      simp only [hvec]
      exact continuous_finsetSum _ fun v _ => (lp.isometry_single v.1).continuous.comp
        ((continuous_apply v).comp continuous_subtype_val)
    simp only [e]
    exact ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).norm
  have hC : IsCompact (⋃ T : 𝒫 S, ⋃ h : G.IsClique T.1, range (g ⟨T.1, h⟩)) := by
    have : Finite (𝒫 S) := hS.finite_subsets
    refine isCompact_iUnion fun T => isCompact_iUnion fun h => ?_
    have := isCompact_iff_compactSpace.1 (hK T.1)
    exact isCompact_range (hg _)
  refine hC.of_isClosed_subset Metric.isClosed_closedBall fun p hp => ?_
  refine mem_iUnion₂.2 ⟨⟨support p.weight, p.subset⟩, p.isClique, ⟨fun v => p.weight v, ?_, ?_⟩, ?_⟩
  · intro v _
    refine ⟨p.nonneg v, ?_⟩
    have := (abs_le.1 (abs_weight_sub_le_dist p o v)).2
    linarith [Metric.mem_closedBall.1 hp]
  · refine mem_iInter.2 fun v => ?_
    by_cases hv : p.weight v = 0
    · exact .inr hv
    · exact .inl hv
  · refine OrthantSpace.ext (funext fun v => ?_)
    by_cases h : v ∈ S
    · simp [g, ext, h]
    · have : p.weight v = 0 := by_contra fun hv => h (p.subset hv)
      simp [g, ext, h, this]

/-- On finitely many vertices the orthant space has geodesics. -/
theorem hasGeodesics_of_finite (hS : S.Finite) : Metric.HasGeodesics (OrthantSpace G S) :=
  have := properSpace (G := G) hS
  Metric.hasGeodesics_of_approx fun p q _ hε => exists_near_midpoint p q hε

/-- The points near a given one share an orthant with it. -/
theorem exists_forall_joined (y : OrthantSpace G S) : ∃ δ > 0, ∀ p, dist p y < δ → Joined p y := by
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ > 0, ∀ v, y.weight v ≠ 0 → δ ≤ y.weight v := by
    rcases (support y.weight).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun v hv => absurd hv (by simpa using congrFun (support_eq_empty_iff.1 h) v)⟩
    · obtain ⟨v, hv, hmin⟩ := y.finite.exists_minimalFor y.weight _ h
      refine ⟨y.weight v, (y.nonneg v).lt_of_ne' hv, fun w hw => ?_⟩
      exact (le_total _ _).elim id fun h => hmin hw h
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have : support y.weight ⊆ support p.weight := fun v hv h0 => by
    have h1 := abs_weight_sub_le_dist p y v
    rw [h0, zero_sub, abs_neg, abs_of_nonneg (y.nonneg v)] at h1
    linarith [hmin v hv]
  rw [Joined, union_eq_self_of_subset_right this]
  exact p.isClique

/-- The point whose weights are those of `p` times the non-negative part of `c`. -/
def scale (c : ℝ) (p : OrthantSpace G S) : OrthantSpace G S where
  weight := max c 0 • p.weight
  finite := p.finite.subset (support_const_smul_subset _ _)
  subset := (support_const_smul_subset _ _).trans p.subset
  isClique := p.isClique.subset (support_const_smul_subset _ _)
  nonneg v := mul_nonneg (le_max_right _ _) (p.nonneg v)

theorem scale_weight (c : ℝ) (p : OrthantSpace G S) :
    (scale c p).weight = max c 0 • p.weight := rfl

theorem vec_scale (c : ℝ) (p : OrthantSpace G S) : vec (scale c p) = max c 0 • vec p := rfl

/-- Scalings keep points in one orthant. -/
theorem Joined.scale {p q : OrthantSpace G S} (h : Joined p q) (c c' : ℝ) :
    Joined (scale c p) (OrthantSpace.scale c' q) :=
  h.subset (union_subset_union (support_const_smul_subset _ _) (support_const_smul_subset _ _))

/-- A scaling multiplies distances. -/
theorem dist_scale_le (c : ℝ) (p q : OrthantSpace G S) :
    dist (scale c p) (scale c q) ≤ max c 0 * dist p q := by
  have key : ∀ L, Broken p q L → dist (scale c p) (scale c q) ≤ max c 0 * L := fun L h => by
    induction h using Broken.induction with
    | refl => simp
    | step x y L _ hj ih =>
      refine (dist_triangle _ (scale c x) _).trans ((add_le_add ih (le_of_eq ?_)).trans_eq
        (mul_add _ _ _).symm)
      rw [dist_eq_of_joined (hj.scale c c), vec_scale, vec_scale, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (le_max_right _ _)]
  rcases (le_max_right c 0).eq_or_lt with h0 | h0
  · obtain ⟨L, hL⟩ := exists_broken p q
    have := key L hL
    rwa [← h0, zero_mul] at this ⊢
  · rw [mul_comm, ← div_le_iff₀ h0]
    exact le_dist_of_forall_broken fun L hL =>
      (div_le_iff₀ h0).2 ((key L hL).trans_eq (mul_comm _ _))

variable (G S) in
/-- The radial structure of the orthant space by the scalings of the weights. -/
def radial : Metric.RadialStructure (OrthantSpace G S) where
  origin := 0
  scale := scale
  scale_one p := OrthantSpace.ext (by simp [scale_weight])
  scale_zero p := OrthantSpace.ext (by simp [scale_weight])
  scale_mul hc hc' p := OrthantSpace.ext (by
    simp [scale_weight, max_eq_left hc, max_eq_left hc', max_eq_left (mul_nonneg hc hc'),
      smul_smul])
  dist_scale {c} hc p q := by
    refine le_antisymm ((dist_scale_le c p q).trans_eq (by rw [max_eq_left hc])) ?_
    rcases hc.eq_or_lt with rfl | hc'
    · rw [zero_mul]
      exact dist_nonneg
    · have e : ∀ o : OrthantSpace G S, scale c⁻¹ (scale c o) = o := fun o =>
        OrthantSpace.ext (by
          simp [scale_weight, max_eq_left hc, max_eq_left (inv_nonneg.2 hc), smul_smul,
            inv_mul_cancel₀ hc'.ne'])
      have := dist_scale_le c⁻¹ (scale c p) (scale c q)
      rwa [e, e, max_eq_left (inv_nonneg.2 hc), le_inv_mul_iff₀ hc'] at this
  flat y := by
    obtain ⟨δ, hδ, hjoin⟩ := exists_forall_joined y
    refine ⟨δ, hδ, fun p hp {α β} hα hβ => ?_⟩
    have hj := hjoin p hp
    have ho : ∀ o : OrthantSpace G S, dist 0 o = ‖vec o‖ := fun o => by
      rw [dist_eq_of_joined (joined_zero o).symm, vec_zero, zero_sub, norm_neg]
    rw [dist_eq_of_joined (hj.scale α β), dist_eq_of_joined hj, vec_scale, vec_scale,
      max_eq_left hα, max_eq_left hβ, ho, ho, norm_sub_sq_real, norm_sub_sq_real, norm_smul,
      norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ, real_inner_smul_left,
      real_inner_smul_right]
    ring

end Geometry.OrthantSpace
