import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Web

/-!
# Every Temperley–Lieb diagram is the class of a web

An official diagram is a compact smooth 1-manifold in the unit square up to isotopy.  The webs of
the proofs are the 1-manifolds which are upright at the boundary and somewhere on each circle.  A
1-manifold is brought into this form by small pushes near its boundary points and near one point of
each circle where the circle is not level.

## Main results

* `Published2.Links.TemperleyLieb.exists_hasWeb`: every official diagram is the class of a web.
-/

open Set Function Filter TemperleyLieb GilmerMasbaum
open scoped ContDiff Topology

namespace Published2.Links.TemperleyLieb

variable {m n a c : ℕ} {arc : Fin a → ℝ → ℝ × ℝ} {circle : Fin c → ℝ → ℝ × ℝ}

/-- The map of the plane which moves the point `p` by `s * g p` in the direction `v`. -/
private def slide (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := p + (s * g p) • v

variable {v : ℝ × ℝ} {g : ℝ × ℝ → ℝ} {s : ℝ}

private theorem slide_injective (hv : ∀ p r, |g (p + r • v) - g p| ≤ |r| / 2)
    (hs : s ∈ Icc (0 : ℝ) 1) : Injective (slide v g s) := fun p q e => by
  have e' : q = p + (s * (g p - g q)) • v := by
    simp only [slide] at e
    rw [mul_sub, sub_smul, add_sub_assoc', e]
    simp
  have h := hv p (s * (g p - g q))
  rw [← e', abs_mul, abs_of_nonneg hs.1, abs_sub_comm (g p)] at h
  have h0 : |g q - g p| = 0 := by nlinarith [abs_nonneg (g q - g p), hs.2]
  rw [abs_sub_comm, abs_eq_zero] at h0
  rw [e', h0]
  simp

private theorem deriv_slide_ne_zero (hg : ContDiff ℝ ∞ g)
    (hv : ∀ p r, |g (p + r • v) - g p| ≤ |r| / 2) (hs : s ∈ Icc (0 : ℝ) 1) {γ : ℝ → ℝ × ℝ}
    {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (h0 : deriv γ t ≠ 0) :
    deriv (fun t => slide v g s (γ t)) t ≠ 0 := fun e => by
  have hg' := (hg.differentiable (by simp) (γ t)).hasFDerivAt
  have hd : HasDerivAt (fun t => slide v g s (γ t))
      (deriv γ t + (s * fderiv ℝ g (γ t) (deriv γ t)) • v) t :=
    hγ.hasDerivAt.add (((hg'.comp_hasDerivAt t hγ.hasDerivAt).const_mul s).smul_const v)
  rw [hd.deriv] at e
  set r := s * fderiv ℝ g (γ t) (deriv γ t) with hr
  have e' : deriv γ t = (-r) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e
  have hb : |fderiv ℝ g (γ t) v| ≤ 1 / 2 := by
    have hl : HasDerivAt (fun r : ℝ => g (γ t + r • v)) (fderiv ℝ g (γ t) v) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => γ t + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (γ t)
      have h2 : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t + (0 : ℝ) • v) := by simpa using hg'
      exact h2.comp_hasDerivAt 0 h1
    rw [← hl.deriv, ← Real.norm_eq_abs]
    refine norm_deriv_le_of_lip' (by norm_num) (.of_forall fun r => ?_)
    simpa [Real.norm_eq_abs, div_eq_inv_mul] using hv (γ t) r
  have h1 : r = s * (-r * fderiv ℝ g (γ t) v) := by
    nth_rw 1 [hr]
    rw [e', map_smul, smul_eq_mul]
  have h2 : r = 0 := by
    have h3 : |r| ≤ |r| / 2 := by
      calc |r| = s * (|r| * |fderiv ℝ g (γ t) v|) := by
            nth_rw 1 [h1]
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hs.1]
        _ ≤ 1 * (|r| * (1 / 2)) := by gcongr; exact hs.2
        _ = |r| / 2 := by ring
    exact abs_eq_zero.1 (by linarith [abs_nonneg r])
  exact h0 (by rw [e', h2]; simp)

/-- A diagram can be pushed by small amounts in one direction, as long as its boundary points stay
in place and its other points in the square. -/
private theorem isParametrisation_slide (h : IsParametrisation m n arc circle) (hg : ContDiff ℝ ∞ g)
    (hv : ∀ p r, |g (p + r • v) - g p| ≤ |r| / 2) (h0 : ∀ p ∈ diagramBoundary m n, g p = 0)
    (hin : ∀ p ∈ picture arc circle, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      slide v g s p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsParametrisation m n (fun i t => slide v g s (arc i t))
      fun j t => slide v g s (circle j t) := by
  have hc : ContDiff ℝ ∞ (slide v g s) :=
    contDiff_id.add ((contDiff_const.mul hg).smul contDiff_const)
  have hi := slide_injective hv hs
  refine ⟨fun i => ⟨hc.comp (h.1 i).1, fun t ht => deriv_slide_ne_zero hg hv hs
      ((h.1 i).1.differentiable (by simp) t) ((h.1 i).2.1 t ht), fun t ht => hin _
      (.inl (mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩)) ((h.1 i).2.2 t ht) s hs⟩,
    fun j => ⟨hc.comp (h.2.1 j).1, fun t => congrArg _ ((h.2.1 j).2.1 t), fun t =>
      deriv_slide_ne_zero hg hv hs ((h.2.1 j).1.differentiable (by simp) t) ((h.2.1 j).2.2.1 t),
      fun t => hin _ (.inr (mem_iUnion.2 ⟨j, t, rfl⟩)) ((h.2.1 j).2.2.2 t) s hs⟩,
    fun i i' s hs t ht e => h.2.2.1 i i' s hs t ht (hi e), fun j j' s t e => h.2.2.2.1 j j' s t
      (hi e), fun i j s hs t e => h.2.2.2.2.1 i j s hs t (hi e), ?_⟩
  rw [← h.2.2.2.2.2]
  refine iUnion_congr fun i => ?_
  have hb : ∀ p ∈ ({arc i 0, arc i 1} : Set (ℝ × ℝ)), slide v g s p = p := fun p hp => by
    simp [slide, h0 p (h.2.2.2.2.2 ▸ mem_iUnion.2 ⟨i, hp⟩)]
  change ({slide v g s (arc i 0), slide v g s (arc i 1)} : Set (ℝ × ℝ)) = _
  rw [hb _ (.inl rfl), hb _ (.inr rfl)]

/-- A smooth function of two variables which agrees near a point with a given function of the second
one, vanishes off a small square and is flat in the first variable. -/
private theorem exists_bump {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (v₀ w₀ : ℝ) (h0 : F w₀ = 0) {r : ℝ}
    (hr : 0 < r) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ v v' w, |g (v', w) - g (v, w)| ≤ |v' - v| / 2) ∧
      (∀ p, r ≤ dist p (v₀, w₀) → g p = 0) ∧ (∀ p, ∃ θ ∈ Icc (0 : ℝ) 1, g p = θ * F p.2) ∧
      (∀ p, |g p| ≤ r) ∧ ∀ᶠ p in 𝓝 (v₀, w₀), g p = F p.2 := by
  let φ : ContDiffBump v₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨L, hL⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (n := 1)
    one_ne_zero
  have hF0 := hF.continuous.tendsto w₀
  rw [h0] at hF0
  obtain ⟨δ, hδ, hFδ⟩ := Metric.tendsto_nhds_nhds.1 hF0 (min r (1 / (2 * (L + 1))))
    (lt_min hr (by positivity))
  let ψ : ContDiffBump w₀ := ⟨min δ r / 2, min δ r, by positivity, half_lt_self (by positivity)⟩
  have hψ : ∀ w, |ψ w * F w| ≤ min r (1 / (2 * (L + 1))) := fun w => by
    rcases lt_or_ge (dist w w₀) (min δ r) with h | h
    · have := (hFδ (h.trans_le (min_le_left _ _))).le
      rw [dist_zero_right, Real.norm_eq_abs] at this
      rw [abs_mul, abs_of_nonneg ψ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) ψ.le_one).trans this
    · rw [ψ.zero_of_le_dist h, zero_mul, abs_zero]
      positivity
  refine ⟨fun p => φ p.1 * (ψ p.2 * F p.2), ?_, fun v v' w => ?_, fun p hp => ?_, fun p =>
    ⟨φ p.1 * ψ p.2, ⟨mul_nonneg φ.nonneg ψ.nonneg, mul_le_one₀ φ.le_one ψ.nonneg ψ.le_one⟩,
      (mul_assoc _ _ _).symm⟩, fun p => ?_, ?_⟩
  · exact (φ.contDiff.comp contDiff_fst).mul ((ψ.contDiff.comp contDiff_snd).mul
      (hF.comp contDiff_snd))
  · rw [← sub_mul, abs_mul]
    have h1 := hL.dist_le_mul v' v
    rw [Real.dist_eq, Real.dist_eq] at h1
    calc |φ v' - φ v| * |ψ w * F w| ≤ (L * |v' - v|) * (1 / (2 * (L + 1))) :=
          mul_le_mul h1 ((hψ w).trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
      _ ≤ |v' - v| / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [abs_nonneg (v' - v), L.2]
  · rw [Prod.dist_eq, le_max_iff] at hp
    change φ p.1 * (ψ p.2 * F p.2) = 0
    rcases hp with hp | hp
    · rw [φ.zero_of_le_dist hp, zero_mul]
    · rw [ψ.zero_of_le_dist ((min_le_right _ _).trans hp), zero_mul, mul_zero]
  · rw [abs_mul, abs_of_nonneg φ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) φ.le_one).trans ((hψ _).trans (min_le_left _ _))
  · have h1 := (continuous_fst.tendsto (v₀, w₀)).eventually (φ.eventuallyEq_one)
    have h2 := (continuous_snd.tendsto (v₀, w₀)).eventually (ψ.eventuallyEq_one)
    filter_upwards [h1, h2] with p h1 h2
    rw [h1, h2]
    simp

/-- Near a point of an arc a diagram is the arc near its parameter. -/
private theorem eventually_mem_arc (h : IsParametrisation m n arc circle) (i : Fin a) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {V : Set ℝ} (hV : V ∈ 𝓝 t₀) :
    ∀ᶠ p in 𝓝[picture arc circle] arc i t₀, ∃ t ∈ V ∩ Icc 0 1, arc i t = p := by
  let R : Set (ℝ × ℝ) := (⋃ i', arc i' '' (Icc 0 1 ∩ if i' = i then (interior V)ᶜ else univ)) ∪
    ⋃ j, range (circle j)
  have hR : IsClosed R := ((isCompact_iUnion fun i' => (isCompact_Icc.inter_right (by
    split_ifs
    exacts [isOpen_interior.isClosed_compl, isClosed_univ])).image (h.1 i').1.continuous).union
      (isCompact_iUnion fun j => h.isCompact_range j)).isClosed
  have hq : arc i t₀ ∉ R := by
    rintro (hq | hq)
    · obtain ⟨i', t, ⟨ht, ht'⟩, e⟩ := mem_iUnion.1 hq
      obtain ⟨rfl, rfl⟩ := h.2.2.1 i' i t ht t₀ ht₀ e
      rw [if_pos rfl] at ht'
      exact ht' (mem_interior_iff_mem_nhds.2 hV)
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 hq
      exact h.2.2.2.2.1 i j t₀ ht₀ t e.symm
  filter_upwards [nhdsWithin_le_nhds (hR.isOpen_compl.mem_nhds hq), self_mem_nhdsWithin]
    with p hp hp'
  rcases hp' with hp' | hp'
  · obtain ⟨i', t, ht, rfl⟩ := mem_iUnion.1 hp'
    by_contra hne
    refine hp (.inl (mem_iUnion.2 ⟨i', t, ⟨ht, ?_⟩, rfl⟩))
    split_ifs with hi
    · subst hi
      exact fun ht' => hne ⟨t, ⟨interior_subset ht', ht⟩, rfl⟩
    · trivial
  · exact absurd (.inr hp') hp

/-- Near a point of a circle a diagram is the circle near its parameter. -/
private theorem eventually_mem_circle (h : IsParametrisation m n arc circle) (j : Fin c) (t₀ : ℝ)
    {V : Set ℝ} (hV : V ∈ 𝓝 t₀) :
    ∀ᶠ p in 𝓝[picture arc circle] circle j t₀, ∃ t ∈ V, circle j t = p := by
  let R : Set (ℝ × ℝ) := (⋃ i, arc i '' Icc 0 1) ∪ ⋃ j', circle j' ''
    (Icc (t₀ - 1 / 2) (t₀ + 1 / 2) ∩ if j' = j then (interior V)ᶜ else univ)
  have hR : IsClosed R := ((isCompact_iUnion fun i => isCompact_Icc.image
    (h.1 i).1.continuous).union (isCompact_iUnion fun j' => (isCompact_Icc.inter_right (by
      split_ifs
      exacts [isOpen_interior.isClosed_compl, isClosed_univ])).image
        (h.2.1 j').1.continuous)).isClosed
  have hq : circle j t₀ ∉ R := by
    rintro (hq | hq)
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hq
      exact h.2.2.2.2.1 i j t ht t₀ e
    · obtain ⟨j', t, ⟨ht, ht'⟩, e⟩ := mem_iUnion.1 hq
      obtain ⟨rfl, k, hk⟩ := h.2.2.2.1 j j' t₀ t e.symm
      have k1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [ht.2])
      have k2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith [ht.1])
      obtain rfl : k = 0 := by omega
      rw [if_pos rfl, hk, Int.cast_zero, add_zero] at ht'
      exact ht' (mem_interior_iff_mem_nhds.2 hV)
  filter_upwards [nhdsWithin_le_nhds (hR.isOpen_compl.mem_nhds hq), self_mem_nhdsWithin]
    with p hp hp'
  rcases hp' with hp' | hp'
  · exact absurd (.inl hp') hp
  · obtain ⟨j', t, rfl⟩ := mem_iUnion.1 hp'
    obtain ⟨s, hs, e⟩ := (h.2.1 j').2.1.exists_mem_Ico one_pos t (t₀ - 1 / 2)
    by_contra hne
    refine hp (.inr (mem_iUnion.2 ⟨j', s, ⟨⟨hs.1, by linarith [hs.2]⟩, ?_⟩, e.symm⟩))
    split_ifs with hi
    · subst hi
      exact fun ht' => hne ⟨s, interior_subset ht', e.symm⟩
    · trivial

/-- Where a curve is not level its first coordinate is a function of the second one. -/
private theorem exists_graph {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {t₀ : ℝ}
    (h0 : deriv (fun t => (γ t).2) t₀ ≠ 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ᶠ t in 𝓝 t₀, (γ t).1 = f (γ t).2 := by
  set σ : ℝ := (SignType.sign (deriv (fun t => (γ t).2) t₀) :) with hσ
  have hd := (hγ.snd.differentiable (by simp) t₀).hasDerivAt.const_mul σ
  obtain ⟨F, hF, hF', hFf⟩ := Canon.exists_increasing_of_germ (f := fun t => σ * (γ t).2)
    (Eventually.of_forall fun _ => (contDiff_const.mul hγ.snd).contDiffAt)
    (by rw [hd.deriv, hσ, sign_mul_self]; exact abs_pos.2 h0)
  obtain ⟨g, hg, -, -, hgF, -⟩ := Canon.exists_increasing_inverse hF hF' t₀
  refine ⟨fun y => (γ (g (σ * y))).1, hγ.fst.comp (hg.comp (contDiff_const.mul contDiff_id)), ?_⟩
  filter_upwards [hFf, hgF] with t h1 h2
  rw [← h1, h2]

/-- An official diagram through the points of `S`, with one of these points on each circle. -/
private def IsMarked (m n : ℕ) (S C : Set (ℝ × ℝ)) : Prop :=
  S ⊆ C ∧ ∃ (a c : ℕ) (arc : Fin a → ℝ → ℝ × ℝ) (circle : Fin c → ℝ → ℝ × ℝ),
    IsParametrisation m n arc circle ∧ picture arc circle = C ∧ ∀ j, ∃ q ∈ S, q ∈ range (circle j)

variable {S C : Set (ℝ × ℝ)} {q : ℝ × ℝ}

private theorem IsMarked.isEmbeddedDiagram (h : IsMarked m n S C) : IsEmbeddedDiagram m n C :=
  have ⟨_, a, c, arc, circle, h, e, _⟩ := h
  ⟨a, c, arc, circle, h, e⟩

/-- A marked diagram pushed near one of its marks. -/
private theorem isMarked_slide (hC : IsMarked m n S C) (hb : diagramBoundary m n ⊆ S)
    (hg : ContDiff ℝ ∞ g) (hv : ∀ p r, |g (p + r • v) - g p| ≤ |r| / 2) (h0 : ∀ p ∈ S, g p = 0)
    (hin : ∀ p ∈ C, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      slide v g s p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    IsMarked m n S (slide v g 1 '' C) ∧ IsIsotopic m n C (slide v g 1 '' C) ∧
      ∀ p ∈ S, 𝓝[slide v g 1 '' C] p = map (slide v g 1) (𝓝[C] p) := by
  obtain ⟨hS, a, c, arc, circle, h, rfl, hc⟩ := hC
  have hS' : ∀ p ∈ S, slide v g 1 p = p := fun p hp => by
    simp [slide, h0 p hp]
  have hp := fun s (hs : s ∈ Icc (0 : ℝ) 1) => isParametrisation_slide h hg hv
    (fun p hp => h0 p (hb hp)) hin hs
  have hpic : ∀ s, picture (fun i t => slide v g s (arc i t))
      (fun j t => slide v g s (circle j t)) = slide v g s '' picture arc circle := fun s => by
    simp only [picture, image_union, image_iUnion, image_image, ← range_comp']
  refine ⟨⟨fun p hp => ⟨p, hS hp, hS' p hp⟩, a, c, _, _, hp 1 ⟨zero_le_one, le_rfl⟩, hpic 1,
    fun j => ?_⟩, ⟨a, c, fun i x => slide v g x.1 (arc i x.2),
      fun j x => slide v g x.1 (circle j x.2), fun i => ?_, fun j => ?_, fun s hs => hp s hs, ?_,
      hpic 1⟩, fun p hpS => ?_⟩
  · obtain ⟨q, hq, t, rfl⟩ := hc j
    exact ⟨_, hq, t, hS' _ hq⟩
  · have := (h.1 i).1.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact this.add ((contDiff_fst.mul (hg.comp this)).smul contDiff_const)
  · have := (h.2.1 j).1.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact this.add ((contDiff_fst.mul (hg.comp this)).smul contDiff_const)
  · refine (hpic 0).trans ((image_congr fun p _ => ?_).trans (image_id _))
    simp [slide]
  · have hK : IsCompact (picture arc circle) :=
      (isCompact_iUnion fun i => isCompact_Icc.image (h.1 i).1.continuous).union
        (isCompact_iUnion fun j => h.isCompact_range j)
    have : CompactSpace (picture arc circle) := isCompact_iff_compactSpace.1 hK
    have hcont : Continuous (slide v g 1) :=
      continuous_id.add ((continuous_const.mul hg.continuous).smul continuous_const)
    have he := ((hcont.comp continuous_subtype_val).isClosedEmbedding ((slide_injective hv
      ⟨zero_le_one, le_rfl⟩).comp Subtype.val_injective)).isEmbedding.map_nhds_eq ⟨p, hS hpS⟩
    rw [range_comp, Subtype.range_coe, comp_apply, hS' p hpS] at he
    rw [← he, nhdsWithin_eq_map_subtype_coe (hS hpS), map_map]

/-- A small ball round a mark in which a given property holds and which avoids the other marks. -/
private theorem exists_radius (hS : S.Finite) {P : ℝ × ℝ → Prop} (hP : ∀ᶠ p in 𝓝[C] q, P p) :
    ∃ r > 0, r ≤ 1 / 2 ∧ (∀ p ∈ C, dist p q < r → P p) ∧ ∀ p ∈ S, p ≠ q → 2 * r ≤ dist p q := by
  obtain ⟨r₁, h₁, hr₁⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hP)
  obtain ⟨r₂, h₂, hr₂⟩ := Metric.isOpen_iff.1
    (hS.subset (sdiff_subset (t := {q}))).isClosed.isOpen_compl q fun h => h.2 rfl
  refine ⟨min (1 / 2) (min r₁ (r₂ / 2)), by positivity, min_le_left _ _, fun p hp hpq => hr₁
    (hpq.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hp, fun p hp hpq => ?_⟩
  by_contra hlt
  refine hr₂ (Metric.mem_ball.2 (?_ : dist p q < r₂)) ⟨hp, hpq⟩
  linarith [(min_le_right (1 / 2) (min r₁ (r₂ / 2))).trans (min_le_right _ _)]

/-- A diagram pushed in a small ball round a mark. -/
private theorem isMarked_slide_near (hC : IsMarked m n S C) (hb : diagramBoundary m n ⊆ S)
    (hg : ContDiff ℝ ∞ g) (hv : ∀ p r, |g (p + r • v) - g p| ≤ |r| / 2) {r : ℝ} (hr : 0 < r)
    (hS : ∀ p ∈ S, p ≠ q → 2 * r ≤ dist p q) (hq : g q = 0) (h0 : ∀ p, r ≤ dist p q → g p = 0)
    (hin : ∀ p ∈ C, dist p q < r → p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      slide v g s p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    IsMarked m n S (slide v g 1 '' C) ∧ IsIsotopic m n C (slide v g 1 '' C) ∧
      (q ∈ S → 𝓝[slide v g 1 '' C] q = map (slide v g 1) (𝓝[C] q)) ∧
        ∀ p ∈ S, p ≠ q → 𝓝[slide v g 1 '' C] p = 𝓝[C] p := by
  obtain ⟨h₁, h₂, h₃⟩ := isMarked_slide hC hb hg hv (fun p hp => (eq_or_ne p q).elim
    (fun e => e ▸ hq) fun hne => h0 p (by linarith [hS p hp hne])) fun p hp hp' s hs => by
      rcases lt_or_ge (dist p q) r with h | h
      · exact hin p hp h hp' s hs
      · simpa [slide, h0 p h] using hp'
  refine ⟨h₁, h₂, h₃ q, fun p hp hne => (h₃ p hp).trans ?_⟩
  have : slide v g 1 =ᶠ[𝓝[C] p] id := by
    refine eventually_nhdsWithin_of_eventually_nhds
      (Metric.eventually_nhds_iff.2 ⟨r, hr, fun x hx => ?_⟩)
    have := dist_triangle_left p q x
    simp [slide, h0 x (by linarith [hS p hp hne])]
  rw [map_congr this, map_id]

/-- Near a mark where a diagram is a graph it can be made upright. -/
private theorem IsMarked.exists_upright (hC : IsMarked m n S C) (hS : S.Finite)
    (hb : diagramBoundary m n ⊆ S) (hq : q ∈ S) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfC : ∀ᶠ p in 𝓝[C] q, p.1 = f p.2) (hq1 : q.1 ∈ Ioo (0 : ℝ) 1) :
    ∃ C', IsMarked m n S C' ∧ IsIsotopic m n C C' ∧ (∀ᶠ p in 𝓝[C'] q, p.1 = q.1) ∧
      ∀ p ∈ S, p ≠ q → 𝓝[C'] p = 𝓝[C] p := by
  obtain ⟨r, hr, -, hP, hr'⟩ := exists_radius hS hfC
  have hfq : q.1 = f q.2 := hP q (hC.1 hq) (by simpa using hr)
  obtain ⟨g, hg, hv, h0, hθ, -, hnear⟩ := exists_bump (F := fun w => q.1 - f w)
    (contDiff_const.sub hf) q.1 q.2 (by simp [hfq]) hr
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isMarked_slide_near hC (v := (1, 0)) hb hg (fun ⟨x, y⟩ r => by
    simpa using hv x (x + r) y) hr hr' (by
      obtain ⟨θ, -, e⟩ := hθ q
      rw [e, hfq]
      simp) h0 fun p hp hpq hp' s hs => by
      obtain ⟨θ, hθ, e⟩ := hθ p
      refine ⟨?_, ?_⟩
      · have := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem hp'.1 hq1 (t := s * θ)
          ⟨mul_nonneg hs.1 hθ.1, mul_le_one₀ hs.2 hθ.1 hθ.2⟩
        simpa [slide, e, ← hP p hp hpq, mul_assoc] using this
      · simpa [slide] using hp'.2
  refine ⟨_, h₁, h₂, ?_, h₄⟩
  rw [h₃ hq, eventually_map]
  filter_upwards [hfC, nhdsWithin_le_nhds hnear] with p e₁ e₂
  simp [slide, e₂, e₁]

/-- Near an end of the unit interval a function lies on the side to which it goes there. -/
private theorem eventually_side {x : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hx : deriv x t₀ ≠ 0) :
    ∀ᶠ t in 𝓝 t₀, t ∈ Icc (0 : ℝ) 1 → 0 ≤ (1 - 2 * t₀) * deriv x t₀ * (x t - x t₀) := by
  have hd := ((differentiableAt_of_deriv_ne_zero hx).hasDerivAt.sub_const (x t₀)).const_mul
    (deriv x t₀)
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos
    (hd.deriv ▸ mul_self_pos.2 hx) (by simp)] with t ht ht01
  rcases ht₀ with rfl | rfl
  · have : 0 ≤ SignType.sign (t - 0) := sign_nonneg_iff.2 (by linarith [ht01.1])
    rw [← ht, sign_nonneg_iff] at this
    linarith
  · have : SignType.sign (t - 1) ≤ 0 := sign_nonpos_iff.2 (by linarith [ht01.2])
    rw [← ht, sign_nonpos_iff] at this
    linarith

/-- At a boundary point a diagram can be pushed into the square so that it becomes a graph there. -/
private theorem IsMarked.exists_pushed (hC : IsMarked m n S C) (hS : S.Finite)
    (hb : diagramBoundary m n ⊆ S) (hq : q ∈ diagramBoundary m n) :
    ∃ C', IsMarked m n S C' ∧ IsIsotopic m n C C' ∧
      (∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ᶠ p in 𝓝[C'] q, p.1 = f p.2) ∧
        ∀ p ∈ S, p ≠ q → 𝓝[C'] p = 𝓝[C] p := by
  obtain ⟨hSC, a, c, arc, circle, h, rfl, hc⟩ := hC
  obtain ⟨i, t₀, ht₀, rfl⟩ : ∃ i t₀, (t₀ = 0 ∨ t₀ = 1) ∧ arc i t₀ = q := by
    rw [← h.2.2.2.2.2] at hq
    obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 hq
    exacts [⟨i, 0, .inl rfl, rfl⟩, ⟨i, 1, .inr rfl, rfl⟩]
  have ht01 : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have hy : (arc i t₀).2 = 0 ∨ (arc i t₀).2 = 1 := hq.imp And.right And.right
  have hx := (h.1 i).1.fst
  have hy' := (h.1 i).1.snd
  obtain ⟨κ, hκ, hside⟩ : ∃ κ : ℝ,
      deriv (fun t => (arc i t).2) t₀ + κ * deriv (fun t => (arc i t).1) t₀ ≠ 0 ∧
      ∀ᶠ p in 𝓝[picture arc circle] arc i t₀,
        0 ≤ (1 - 2 * (arc i t₀).2) * (κ * (p.1 - (arc i t₀).1)) := by
    by_cases h0 : deriv (fun t => (arc i t).2) t₀ = 0
    · have hx0 : deriv (fun t => (arc i t).1) t₀ ≠ 0 := fun e => (h.1 i).2.1 t₀ ht01 <| by
        rw [((hx.differentiable (by simp) t₀).hasDerivAt.prodMk
          (hy'.differentiable (by simp) t₀).hasDerivAt).deriv, e, h0]
        rfl
      refine ⟨(1 - 2 * (arc i t₀).2) * ((1 - 2 * t₀) * deriv (fun t => (arc i t).1) t₀), ?_, ?_⟩
      · have h2 : 1 - 2 * (arc i t₀).2 ≠ 0 := by rcases hy with hy | hy <;> rw [hy] <;> norm_num
        have h3 : 1 - 2 * t₀ ≠ 0 := by rcases ht₀ with rfl | rfl <;> norm_num
        rw [h0, zero_add]
        exact mul_ne_zero (mul_ne_zero h2 (mul_ne_zero h3 hx0)) hx0
      · filter_upwards [eventually_mem_arc h i ht01 (eventually_side ht₀ hx0)]
        rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
        have := ht ht'
        rcases hy with hy | hy <;> rw [hy] <;> linarith
    · exact ⟨0, by simpa using h0, by simp⟩
  obtain ⟨r, hr, hr2, hP, hr'⟩ := exists_radius hS hside
  obtain ⟨g, hg, hv, h0, hθ, hgr, hnear⟩ := exists_bump (F := fun w => κ * (w - (arc i t₀).1))
    (contDiff_const.mul (contDiff_id.sub contDiff_const)) (arc i t₀).2 (arc i t₀).1 (by simp) hr
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isMarked_slide_near (q := arc i t₀) (g := fun p => g p.swap)
    (v := (0, 1)) ⟨hSC, a, c, arc, circle, h, rfl, hc⟩ hb
    (hg.comp (contDiff_snd.prodMk contDiff_fst)) (fun ⟨x, y⟩ s => by simpa using hv y (y + s) x)
    hr hr' (by
      obtain ⟨θ, -, e⟩ := hθ (arc i t₀).swap
      simpa using e) (fun p hp => h0 _ (hp.trans_eq (max_comm _ _)))
    fun p hp hpq hp' s hs => by
      obtain ⟨θ, hθ, e⟩ := hθ p.swap
      have hd : |p.2 - (arc i t₀).2| < r := (le_max_right _ _).trans_lt hpq
      have hg' := abs_le.1 (hgr p.swap)
      have hside := mul_nonneg hθ.1 (hP p hp hpq)
      refine ⟨by simpa [slide] using hp'.1, ?_⟩
      suffices p.2 + s * g p.swap ∈ Ioo (0 : ℝ) 1 by simpa [slide] using this
      rw [abs_lt] at hd
      have hp2 := hp'.2
      rcases hy with hy | hy <;> rw [hy] at hd hside
      · have : 0 ≤ g p.swap := by rw [e]; simpa using hside
        constructor <;> nlinarith [hs.1, hs.2, hp2.1, hp2.2]
      · have : g p.swap ≤ 0 := by
          rw [e, Prod.snd_swap]
          linarith
        constructor <;> nlinarith [hs.1, hs.2, hp2.1, hp2.2]
  refine ⟨_, h₁, h₂, ?_, h₄⟩
  have hγ : ContDiff ℝ ∞ fun t => ((arc i t).1, (arc i t).2 + κ * ((arc i t).1 - (arc i t₀).1)) :=
    hx.prodMk (hy'.add (contDiff_const.mul (hx.sub contDiff_const)))
  obtain ⟨f, hf, hfe⟩ := exists_graph hγ (t₀ := t₀) (by
    have := (hy'.differentiable (by simp) t₀).hasDerivAt.add
      (((hx.differentiable (by simp) t₀).hasDerivAt.sub_const (arc i t₀).1).const_mul κ)
    exact this.deriv ▸ hκ)
  refine ⟨f, hf, ?_⟩
  rw [h₃ (hb hq), eventually_map]
  have hnear' : ∀ᶠ p in 𝓝 (arc i t₀), g p.swap = κ * (p.swap.2 - (arc i t₀).1) :=
    (continuous_swap.tendsto (arc i t₀)).eventually hnear
  filter_upwards [eventually_mem_arc h i ht01 hfe, nhdsWithin_le_nhds hnear']
  rintro _ ⟨t, ⟨ht, -⟩, rfl⟩ e
  simpa [slide, e] using ht

/-- A circle is not level everywhere. -/
private theorem exists_not_level {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hp : Periodic γ 1)
    (h0 : ∀ t, deriv γ t ≠ 0) : ∃ t, deriv (fun t => (γ t).2) t ≠ 0 := by
  obtain ⟨t, -, ht⟩ := exists_deriv_eq_zero (f := fun t => (γ t).1) zero_lt_one
    hγ.fst.continuous.continuousOn (by simpa using congrArg Prod.fst (hp 0).symm)
  refine ⟨t, fun e => h0 t ?_⟩
  rw [((hγ.fst.differentiable (by simp) t).hasDerivAt.prodMk
    (hγ.snd.differentiable (by simp) t).hasDerivAt).deriv, ht, e]
  rfl

/-- **Every official diagram is the class of a web.**  An isotopy class of compact smooth
1-manifolds in the unit square with the chosen boundary points contains a manifold which is filled
by a web of the proofs. -/
theorem exists_hasWeb (D : SmoothDiagram m n) :
    ∃ C, ∃ hC : IsEmbeddedDiagram m n C, HasWeb (endPoints m) (endPoints n) 0 1 C ∧
      SmoothDiagram.mk C hC = D := by
  obtain ⟨C, a, c, arc, circle, h, rfl⟩ := D
  choose τ hτ using fun j => exists_not_level (h.2.1 j).1 (h.2.1 j).2.1 (h.2.1 j).2.2.1
  let S := diagramBoundary m n ∪ range fun j => circle j (τ j)
  have hb : diagramBoundary m n ⊆ S := subset_union_left
  have hS : S.Finite := by
    refine (((finite_range _).prod (finite_singleton _)).union
      ((finite_range _).prod (finite_singleton _))).union (finite_range _)
  have hC : IsMarked m n S (picture arc circle) := by
    refine ⟨?_, a, c, arc, circle, h, rfl, fun j => ⟨_, .inr ⟨j, rfl⟩, τ j, rfl⟩⟩
    rintro q (hq | ⟨j, rfl⟩)
    · rw [← h.2.2.2.2.2] at hq
      obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 hq
      exacts [.inl (mem_iUnion.2 ⟨i, 0, by simp, rfl⟩), .inl (mem_iUnion.2 ⟨i, 1, by simp, rfl⟩)]
    · exact .inr (mem_iUnion.2 ⟨j, _, rfl⟩)
  have hmk {C₁ C₂ : Set (ℝ × ℝ)} (h₁ : IsEmbeddedDiagram m n C₁) (h₂ : IsEmbeddedDiagram m n C₂)
      (hi : IsIsotopic m n C₁ C₂) : SmoothDiagram.mk C₁ h₁ = .mk C₂ h₂ := Quot.sound hi
  obtain ⟨C', hC', e, hup, -⟩ := hS.induction_on_subset (motive := fun T _ =>
    ∃ C', ∃ h' : IsMarked m n S C',
      SmoothDiagram.mk C' h'.isEmbeddedDiagram = .mk _ hC.isEmbeddedDiagram ∧
        (∀ q ∈ T, ∀ᶠ p in 𝓝[C'] q, p.1 = q.1) ∧
          ∀ q ∈ S, q ∉ T → 𝓝[C'] q = 𝓝[picture arc circle] q) S
      ⟨_, hC, rfl, by simp, fun _ _ _ => rfl⟩ (by
    rintro q T hq hTS hqT ⟨C₁, h₁, e₁, hup, hsame⟩
    obtain ⟨C₂, h₂, e₂, ⟨f, hf, hfe⟩, hn₂⟩ : ∃ C₂, ∃ h₂ : IsMarked m n S C₂,
        SmoothDiagram.mk C₂ h₂.isEmbeddedDiagram = .mk C₁ h₁.isEmbeddedDiagram ∧
        (∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ᶠ p in 𝓝[C₂] q, p.1 = f p.2) ∧
          ∀ p ∈ S, p ≠ q → 𝓝[C₂] p = 𝓝[C₁] p := by
      rcases hq with hq | ⟨j, rfl⟩
      · obtain ⟨C₂, h₂, hi, hf, hn⟩ := h₁.exists_pushed hS hb hq
        exact ⟨C₂, h₂, (hmk _ _ hi).symm, hf, hn⟩
      · obtain ⟨f, hf, hfe⟩ := exists_graph (h.2.1 j).1 (hτ j)
        refine ⟨C₁, h₁, rfl, ⟨f, hf, ?_⟩, fun _ _ _ => rfl⟩
        rw [hsame _ (.inr ⟨j, rfl⟩) hqT]
        filter_upwards [eventually_mem_circle h j (τ j) hfe]
        rintro _ ⟨t, ht, rfl⟩
        exact ht
    obtain ⟨C₃, h₃, hi, hu, hn₃⟩ := h₂.exists_upright hS hb hq hf hfe
      (fst_mem_Ioo h₂.isEmbeddedDiagram q (h₂.1 hq))
    refine ⟨C₃, h₃, (hmk _ _ hi).symm.trans (e₂.trans e₁), ?_, fun p hp hpT => ?_⟩
    · rintro p (rfl | hp)
      · exact hu
      · have hne : p ≠ q := fun e => hqT (e ▸ hp)
        rw [hn₃ p (hTS hp) hne, hn₂ p (hTS hp) hne]
        exact hup p hp
    · rw [mem_insert_iff, not_or] at hpT
      rw [hn₃ p hp hpT.1, hn₂ p hp hpT.1, hsame p hp hpT.2])
  refine ⟨C', hC'.isEmbeddedDiagram, (hasWeb_iff.2 ⟨hC'.isEmbeddedDiagram,
    fun p hp => hup p (hb hp), fun K hK => ?_⟩).1, e⟩
  obtain ⟨-, a', c', arc', circle', h', rfl, hc⟩ := hC'
  rw [h'.circleComponents_picture] at hK
  obtain ⟨j, rfl⟩ := hK
  obtain ⟨q, hq, hqj⟩ := hc j
  exact ⟨q, hqj, hup q hq⟩

end Published2.Links.TemperleyLieb
