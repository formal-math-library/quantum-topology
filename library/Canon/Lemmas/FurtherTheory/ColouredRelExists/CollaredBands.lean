/-
Flat bands over a system of arcs with given collars at its ends.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Bands
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Curves
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Lift
import Canon.Lemmas.Skein.Fibred.Shear
import Canon.Lemmas.Skein.Relative.GermTube

/-!
# Flat bands with given collars

A system of arcs in a region of an oriented surface ends straight in given rectangles, the collars
of its ends.  It is the system of the middle lines of bands in the surface which near their ends run
along the collars.

## Main definitions and results

* `FurtherTheory.ColouredRelExists.IsEndCollars`: the collars of a system of arcs.
* `FurtherTheory.ColouredRelExists.HasCollaredBands`: curves with bands along given collars.
* `FurtherTheory.ColouredRelExists.IsEndCollars.exists_bands`: the bands.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {k : ℕ}

/-- The rectangles `K i` are **collars** of the system of arcs `C` with the ends `E i` in the region
`N`: they are embedded and disjoint, run from the frontier of `N` into it, all with the same
orientation, and have the arcs for middle lines near the ends. -/
structure IsEndCollars (o : Manifold.Orientation (𝓡 2) F) (N C : Set F)
    (E : Fin k → OpenPartialHomeomorph F ℂ) (K : Fin k → ℝ × ℝ → F) : Prop where
  /-- The collars are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (K i) bandRect
  /-- The collars are immersed. -/
  immersed : ∀ i, ∀ q ∈ bandRect,
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (K i) bandRect q)
  /-- The collars are embedded and disjoint. -/
  injective : ∀ i j, ∀ q ∈ bandRect, ∀ q' ∈ bandRect, K i q = K j q' → i = j ∧ q = q'
  /-- The collars run alike. -/
  positive : ∀ i, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
    stdPlane.PreservesAt o (fun p => K i (p.1, -p.2)) q
  /-- The middle lines are the arcs near their ends. -/
  axis : ∀ i, ∀ s : ℝ, 0 ≤ s → ((-s : ℝ) : ℂ) ∈ (E i).target →
    s ≤ 1 ∧ (E i).symm ((-s : ℝ) : ℂ) = K i (s, 0)
  /-- The arcs meet the ends of the collars in their centres. -/
  eq_zero : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, K i (0, t) ∈ C → t = 0
  /-- The collars run into the region from its frontier. -/
  mem : ∀ i, ∀ q ∈ bandRect, K i q ∈ N ∧ (K i q ∈ interior N ↔ 0 < q.1)

/-- The curves `C` are the middle lines of **bands in the region `N` with the collars `K`**: the
bands run along the rectangles `K i` near their ends. -/
def HasCollaredBands [T2Space F] (N C : Set F) (K : Fin k → ℝ × ℝ → F) : Prop :=
  ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F) (τ : Fin m × Bool → Fin k)
    (c : Fin m × Bool → ℝ) (δ : ℝ),
    IsRelLinkParam (𝓡 2) N (fun i t => K i (0, t)) b a ∧
    C = {x | (∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x} ∧
    Function.Bijective τ ∧ (∀ x, 0 < c x) ∧ 0 < δ ∧ ∀ x, ∀ q ∈ bandRect, q.1 ≤ δ →
      c x * q.1 ≤ 1 ∧ endGerm (a x.1) x.2 q = K (τ x) (c x * q.1, q.2)

variable {o : Manifold.Orientation (𝓡 2) F} {N C : Set F} {E : Fin k → OpenPartialHomeomorph F ℂ}
  {K : Fin k → ℝ × ℝ → F}

/-- The arcs end in the corners of the collars. -/
theorem IsEndCollars.symm_zero (h : IsEndCollars o N C E K) (hC : IsArcSystem C E) (i : Fin k) :
    (E i).symm 0 = K i (0, 0) := by
  simpa using (h.axis i 0 le_rfl (by simpa using hC.zero_mem i)).2

variable [T2Space F]

/-- **Near the ends of the collars the arcs are their middle lines.** -/
theorem IsEndCollars.exists_slab (h : IsEndCollars o N C E K) (hC : IsArcSystem C E) (i : Fin k) :
    ∃ δ > 0, ∀ q ∈ bandRect, q.1 ≤ δ → K i q ∈ C → q.2 = 0 := by
  obtain ⟨d, hd, hdt, hax⟩ := hC.axis i
  have hcont : ContinuousOn (K i) bandRect := (h.contMDiffOn i).continuousOn
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hcont _
    ((E i).symm.isOpen_image_of_subset_source Metric.isOpen_ball hdt)
  have hc : IsCompact (bandRect ∩ K i ⁻¹' C) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hcont.preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_Icc) hC.isCompact.isClosed) inter_subset_left
  obtain ⟨δ, hδ, hδO⟩ := ColouredRelUnique.exists_pos_forall_mem hc hO (g := fun q : ℝ × ℝ => q.1)
    continuousOn_fst (fun q hq => hq.1.1.1) fun q hq hq0 => by
      have h1 : q = (0, 0) := Prod.ext hq0 (h.eq_zero i q.2 hq.1.2 (by rw [← hq0]; exact hq.2))
      exact (hOeq.subset ⟨⟨0, mem_ball_self hd, by rw [h1]; exact h.symm_zero hC i⟩, hq.1⟩).1
  refine ⟨δ, hδ, fun q hq hq1 hqC => ?_⟩
  have h1 := (hOeq.superset ⟨hδO q ⟨hq, hqC⟩ hq1, hq⟩).1
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hax.subset ⟨hqC, h1⟩
  have hx' : ((-(-x) : ℝ) : ℂ) ∈ (E i).target := by
    rw [neg_neg]
    exact hdt (ofReal_mem_ball (abs_lt.2 ⟨hx.1, lt_of_le_of_lt hx.2 hd⟩))
  obtain ⟨h2, h3⟩ := h.axis i (-x) (by linarith [hx.2]) hx'
  rw [neg_neg] at h3
  exact (congrArg Prod.snd (h.injective i i q hq (-x, 0) ⟨⟨by linarith [hx.2], h2⟩, by norm_num⟩
    (he.symm.trans h3)).2 :)

/-- **Flat bands with given collars.**  A system of arcs with collars is the system of the middle
lines of bands in the surface which near their ends run along the collars. -/
theorem IsEndCollars.exists_bands (hK : IsEndCollars o N C E K) (hC : IsArcSystem C E)
    (hCN : ∀ y ∈ C, (∀ i, y ≠ K i (0, 0)) → y ∈ interior N) :
    HasCollaredBands N C K := by
  classical
  obtain ⟨n, m, ℓ, γ, τ, η, hP⟩ := exists_curves hC
  let dep : Bool → ℝ → ℝ := fun bb s => if bb then 1 - s else s
  let sg : Bool → ℝ := fun bb => if bb then 1 else -1
  have hside : ∀ x : Fin m × Bool, ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) η,
      c * s ≤ 1 ∧ γ x.1 (dep x.2 s) = K (τ x) (c * s, 0) := by
    rintro ⟨j, _ | _⟩
    · obtain ⟨c, hc, h⟩ := hP.start j
      exact ⟨c, hc, fun s hs => (hK.axis _ _ (mul_nonneg hc.le hs.1) (h s hs).1).imp_right
        (h s hs).2.trans⟩
    · obtain ⟨c, hc, h⟩ := hP.stop j
      exact ⟨c, hc, fun s hs => (hK.axis _ _ (mul_nonneg hc.le hs.1) (h s hs).1).imp_right
        (h s hs).2.trans⟩
  choose c hc hside using hside
  have hdep01 : ∀ bb, dep bb 0 ∈ Icc (0 : ℝ) 1 := by rintro (_ | _) <;> simp [dep]
  have hdepI : ∀ bb, ∀ s ∈ Icc (0 : ℝ) 1, dep bb s ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _) s hs
    · exact hs
    · exact ⟨sub_nonneg.2 hs.2, by simp [dep, hs.1]⟩
  have hdd : ∀ bb s, dep bb (dep bb s) = s := by rintro (_ | _) s <;> simp [dep]
  -- the parameters on the collars
  let par : Fin m × Bool → ℝ × ℝ → ℝ × ℝ := fun x q => (c x * dep x.2 q.1, sg x.2 * q.2)
  let Φ : Fin m × Bool → ℝ × ℝ → F := fun x q => K (τ x) (par x q)
  let a₀ : Fin m × Bool → ℝ := fun x => if x.2 then c x else 0
  let a₁ : Fin m × Bool → ℝ := fun x => if x.2 then -c x else c x
  have hpar : ∀ x q, par x q = (a₀ x + a₁ x * q.1, 0 + sg x.2 * q.2) := by
    rintro ⟨j, _ | _⟩ q
    · simp [par, a₀, a₁, dep]
    · simp [par, a₀, a₁, dep]; ring
  have hpars : ∀ x, ContDiff ℝ ∞ (par x) := fun x => by
    rw [show par x = fun q => (a₀ x + a₁ x * q.1, 0 + sg x.2 * q.2) from funext (hpar x)]
    fun_prop
  have hsgI : ∀ bb, ∀ t ∈ Icc (-1 : ℝ) 1, sg bb * t ∈ Icc (-1 : ℝ) 1 := by
    rintro (_ | _) t ht
    · exact ⟨by simp [sg]; linarith [ht.2], by simp [sg]; linarith [ht.1]⟩
    · simpa [sg] using ht
  have hparm : ∀ x, ∀ q ∈ bandRect, c x * dep x.2 q.1 ≤ 1 → par x q ∈ bandRect := fun x q hq h =>
    ⟨⟨mul_nonneg (hc x).le (hdepI _ _ hq.1).1, h⟩, hsgI _ _ hq.2⟩
  have hfield : ∀ (x : Fin m × Bool) (J : Set ℝ), (∀ s ∈ J, c x * dep x.2 s ∈ Ioo (0 : ℝ) 1 ∧
      γ x.1 s = K (τ x) (c x * dep x.2 s, 0)) → IsField o (γ x.1) (Φ x) J := by
    intro x J hJ
    have hm : ∀ s ∈ J, par x (s, 0) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun s hs =>
      ⟨(hJ s hs).1, by simp [par]⟩
    have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
    have hKa : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (K (τ x)) p := fun p hp =>
      (hK.contMDiffOn _).contMDiffAt (mem_of_superset (hopen.mem_nhds hp)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · rw [(hJ s hs).2]
      simp [Φ, par]
    · filter_upwards [(hpars x).continuous.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (hm s hs))] with q hq
      exact (hKa _ hq).comp q ((hpars x).contMDiff q)
    · have h1 : ((a₀ x + a₁ x * s, 0 + -sg x.2 * 0) : ℝ × ℝ) = par x (s, 0) := by
        rw [hpar]; simp
      have h2 := preservesAt_affine o (Φ := fun p => K (τ x) (p.1, -p.2)) (a₀ := a₀ x) (a₁ := a₁ x)
        (b₀ := 0) (b₁ := -sg x.2) (q := (s, 0)) (by
          rw [h1]; exact hK.positive _ _ (hm s hs)) (by
          rw [h1]
          refine ((hKa _ ?_).comp _ (show ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, -p.2) by
            fun_prop).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
          have := hm s hs
          exact ⟨this.1, by simp [par]⟩) (by
          obtain ⟨j, _ | _⟩ := x <;> simp [a₁, sg, hc])
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      show _ = K (τ x) (par x q)
      rw [hpar]
      simp
  set a := min (η / 2) (1 / 8)
  have ha0 : 0 < a := lt_min (half_pos hP.pos) (by norm_num)
  have haη : a < η := (min_le_left _ _).trans_lt (half_lt_self hP.pos)
  have hlt : ∀ x, ∀ s ∈ Ioo (0 : ℝ) a, c x * s ∈ Ioo (0 : ℝ) 1 := fun x s hs =>
    ⟨mul_pos (hc x) hs.1, lt_of_lt_of_le (mul_lt_mul_of_pos_left (hs.2.trans haη) (hc x))
      (hside x η (right_mem_Icc.2 hP.pos.le)).1⟩
  have hΦs : ∀ (x : Fin m × Bool) (u v : ℝ), 0 ≤ u → v ≤ 1 →
      (∀ s ∈ Icc u v, dep x.2 s ≤ a) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (Φ x) (Icc u v ×ˢ Icc (-1) 1) := fun x u v hu hv h =>
    (hK.contMDiffOn (τ x)).comp (hpars x).contMDiff.contMDiffOn fun q hq =>
      hparm x q ⟨⟨hu.trans hq.1.1, hq.1.2.trans hv⟩, hq.2⟩ (hside x _ ⟨(hdepI x.2 q.1
        ⟨hu.trans hq.1.1, hq.1.2.trans hv⟩).1, (h _ hq.1).trans haη.le⟩).1
  have hfield' : ∀ (x : Fin m × Bool) (J : Set ℝ), (∀ s ∈ J, dep x.2 s ∈ Ioo 0 a) →
      IsField o (γ x.1) (Φ x) J := fun x J hJ => hfield x J fun s hs =>
    ⟨hlt x _ (hJ s hs), by
      have := (hside x _ ⟨(hJ s hs).1.le, ((hJ s hs).2.trans haη).le⟩).2
      rwa [hdd] at this⟩
  have hband : ∀ j, ∃ α : ℝ × ℝ → F, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ α bandRect ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, α (s, 0) = γ j s ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) α bandRect ((s, 0) : ℝ × ℝ))) ∧
      ∃ δ > 0, ∀ q : ℝ × ℝ,
        (q.1 ≤ δ → α q = Φ (j, false) q) ∧ (1 - δ ≤ q.1 → α q = Φ (j, true) q) := fun j =>
    exists_arcBand o ha0 ((min_le_right _ _).trans_lt (by norm_num))
      ((hP.contMDiffOn_arc j).mono (Ioo_subset_Ioo (by linarith [hP.pos]) (by linarith [hP.pos])))
      (fun s hs => hP.arc_regular j s ⟨by linarith [hs.1, hP.pos], by linarith [hs.2, hP.pos]⟩)
      (hfield' (j, false) _ fun s hs => hs)
      (hfield' (j, true) _ fun s hs => ⟨by simp [dep, hs.2], by simp [dep]; linarith [hs.1]⟩)
      (hΦs (j, false) _ _ le_rfl ((min_le_right _ _).trans (by norm_num)) fun s hs => hs.2)
      (hΦs (j, true) _ _ (by linarith [min_le_right (η / 2) (1 / 8)]) le_rfl fun s hs => by
        simp [dep]; linarith [hs.1])
  choose α hα hαcore δ₀ hδ₀ hαend using hband
  choose β hβ hβper hβ0 hβinj using fun i =>
    exists_loopBand o (hP.contMDiff_loop i) (hP.periodic i) (hP.loop_regular i)
  choose d hd hslab using hK.exists_slab hC
  obtain ⟨δ, ⟨hδj, hδd, hδc, hδ2⟩, hδ⟩ : ∃ δ : ℝ, ((∀ j, δ < δ₀ j) ∧
      (∀ x, c x * δ < d (τ x)) ∧ (∀ x, c x * δ < 1 / 2) ∧ δ < 1 / 2) ∧ 0 < δ := by
    have h1 : ∀ (c d : ℝ), 0 < d → ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * δ < d := fun c d hd =>
      (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
        (eventually_lt_nhds hd)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ d : ℝ, 0 < d → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < d := fun d hd =>
      (h1 1 d hd).mono fun δ h => by simpa using h
    exact (((eventually_all.2 fun j => h2 _ (hδ₀ j)).and
      ((eventually_all.2 fun x => h1 _ _ (hd (τ x))).and
        ((eventually_all.2 fun x => h1 _ _ one_half_pos).and (h2 _ one_half_pos)))).and
          self_mem_nhdsWithin).exists
  have hδ1 : ∀ x, ∀ s, dep x.2 s ≤ δ → c x * dep x.2 s ≤ 1 := fun x s hs =>
    (mul_le_mul_of_nonneg_left hs (hc x).le).trans (by linarith [hδc x])
  have hcol : ∀ x (q : ℝ × ℝ), dep x.2 q.1 ≤ δ → α x.1 q = K (τ x) (par x q) := by
    rintro ⟨j, _ | _⟩ q hs
    · exact (hαend j q).1 (le_trans (by simpa [dep] using hs) (hδj j).le)
    · have h1 : 1 - q.1 ≤ δ := by simpa [dep] using hs
      exact (hαend j q).2 (by linarith [hδj j])
  have hcol0 : ∀ x, α x.1 (dep x.2 0, 0) = γ x.1 (dep x.2 0) ∧
      K (τ x) (0, 0) = γ x.1 (dep x.2 0) := fun x => by
    have h1 := (hside x 0 (left_mem_Icc.2 hP.pos.le)).2
    rw [mul_zero] at h1
    refine ⟨?_, h1.symm⟩
    rw [hcol x (dep x.2 0, 0) (by rw [hdd]; exact hδ.le), h1]
    simp [par, hdd]
  have hcore : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, α j (s, 0) = γ j s := fun j s hs => by
    rcases hs.1.eq_or_lt with h | h
    · subst h
      simpa [dep] using (hcol0 (j, false)).1
    rcases hs.2.eq_or_lt with h' | h'
    · subst h'
      simpa [dep] using (hcol0 (j, true)).1
    exact (hαcore j s ⟨h, h'⟩).1
  have hγC : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, γ j s ∈ C := fun j s hs => by
    rw [hP.cover]
    exact Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hs⟩)
  have hℓC : ∀ i s, ℓ i s ∈ C := fun i s => by
    rw [hP.cover]
    exact Or.inl (mem_iUnion.2 ⟨i, mem_range_self _⟩)
  have hℓint : ∀ i s, ℓ i s ∈ interior N := fun i s => hCN _ (hℓC i s) fun p => by
    obtain ⟨x, rfl⟩ := hP.bijective.2 p
    rw [(hcol0 x).2]
    exact hP.loop_ne_arc i x.1 s _ (hdep01 _)
  have hγint : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, γ j s ∈ interior N := fun j s hs =>
    hCN _ (hγC j s (Ioo_subset_Icc_self hs)) fun p => by
      obtain ⟨⟨j', bb⟩, rfl⟩ := hP.bijective.2 p
      rw [(hcol0 _).2]
      intro he
      have h1 := (hP.arc_injective j j' s (Ioo_subset_Icc_self hs) _ (hdep01 bb) he).2
      cases bb <;> simp [dep] at h1 <;> linarith [hs.1, hs.2]
  have hsg0 : ∀ bb, sg bb ≠ 0 := by rintro (_ | _) <;> simp [sg]
  have hcolC : ∀ x : Fin m × Bool, ∀ q ∈ bandRect, dep x.2 q.1 ≤ δ → α x.1 q ∈ C → q.2 = 0 := by
    intro x q hq hs hqC
    rw [hcol x q hs] at hqC
    exact (mul_eq_zero.1 (hslab (τ x) _ (hparm x q hq (hδ1 x _ hs))
      ((mul_le_mul_of_nonneg_left hs (hc x).le).trans (hδd x).le) hqC)).resolve_left (hsg0 _)
  have hcases : ∀ q ∈ rectNear δ 0, q.2 = 0 ∨ ∃ bb, dep bb q.1 ≤ δ := by
    rintro q ⟨-, h | h | h⟩
    · exact Or.inl (abs_nonpos_iff.1 h)
    · exact Or.inr ⟨false, h⟩
    · exact Or.inr ⟨true, by show 1 - q.1 ≤ δ; linarith⟩
  have hcoreq : ∀ j, ∀ q ∈ bandRect, q.2 = 0 → α j q = γ j q.1 := fun j q hq h => by
    rw [← hcore j q.1 hq.1, show q = (q.1, 0) from Prod.ext rfl h]
  have hsame : ∀ j j', ∀ q ∈ rectNear δ 0, ∀ q' ∈ rectNear δ 0, α j q = α j' q' →
      q.2 = 0 → j = j' ∧ q = q' := by
    intro j j' q hq q' hq' he h0
    have hC' : α j' q' ∈ C := he ▸ hcoreq j q hq.1 h0 ▸ hγC j _ hq.1.1
    have h0' : q'.2 = 0 := (hcases q' hq').elim id fun ⟨bb, hb⟩ =>
      hcolC (j', bb) q' hq'.1 hb hC'
    rw [hcoreq j q hq.1 h0, hcoreq j' q' hq'.1 h0'] at he
    obtain ⟨h1, h2⟩ := hP.arc_injective j j' _ hq.1.1 _ hq'.1.1 he
    exact ⟨h1, Prod.ext h2 (h0.trans h0'.symm)⟩
  have hinj : ∀ j j', ∀ q ∈ rectNear δ 0, ∀ q' ∈ rectNear δ 0, α j q = α j' q' →
      j = j' ∧ q = q' := by
    intro j j' q hq q' hq' he
    rcases hcases q hq with h0 | ⟨bb, hb⟩
    · exact hsame j j' q hq q' hq' he h0
    rcases hcases q' hq' with h0 | ⟨bb', hb'⟩
    · exact (hsame j' j q' hq' q hq he.symm h0).imp Eq.symm Eq.symm
    rw [hcol (j, bb) q hb, hcol (j', bb') q' hb'] at he
    obtain ⟨hee, hpe⟩ := hK.injective _ _ _ (hparm _ q hq.1 (hδ1 _ _ hb)) _
      (hparm _ q' hq'.1 (hδ1 _ _ hb')) he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hP.bijective.1 hee)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpe
    refine ⟨rfl, Prod.ext ?_ (mul_left_cancel₀ (hsg0 _) h2)⟩
    rw [← hdd bb q.1, mul_left_cancel₀ (hc _).ne' h1, hdd]
  have hoff : ∀ q ∈ rectNear δ 0, (¬∃ bb, dep bb q.1 ≤ δ) → q.2 = 0 ∧ q.1 ∈ Ioo (0 : ℝ) 1 :=
    fun q hq hn => by
      have h1 : δ < q.1 := lt_of_not_ge fun h => hn ⟨false, h⟩
      have h2 : δ < 1 - q.1 := lt_of_not_ge fun h => hn ⟨true, h⟩
      exact ⟨(hcases q hq).resolve_right hn, hδ.trans h1, by linarith⟩
  have hmem : ∀ j, ∀ q ∈ rectNear δ 0,
      α j q ∈ N ∧ (α j q ∈ interior N ↔ ¬(q.1 = 0 ∨ q.1 = 1)) := by
    intro j q hq
    by_cases hn : ∃ bb, dep bb q.1 ≤ δ
    · obtain ⟨bb, hb⟩ := hn
      rw [hcol (j, bb) q hb]
      refine (hK.mem _ _ (hparm _ q hq.1 (hδ1 _ _ hb))).imp_right fun h => h.trans ?_
      rw [mul_pos_iff_of_pos_left (hc _)]
      cases bb
      · have h1 : q.1 ≤ δ := hb
        exact ⟨fun h => not_or.2 ⟨h.ne', by linarith⟩, fun h =>
          lt_of_le_of_ne hq.1.1.1 fun he => h (Or.inl he.symm)⟩
      · have h1 : 1 - q.1 ≤ δ := hb
        exact ⟨fun h => not_or.2 ⟨by linarith, fun he => by simp [dep, he] at h⟩, fun h =>
          sub_pos.2 (lt_of_le_of_ne hq.1.1.2 fun he => h (Or.inr he))⟩
    · obtain ⟨h0, h1⟩ := hoff q hq hn
      rw [hcoreq j q hq.1 h0]
      have h2 := hγint j _ h1
      exact ⟨interior_subset h2, iff_of_true h2 (not_or.2 ⟨h1.1.ne', h1.2.ne⟩)⟩
  have hrect : UniqueDiffOn ℝ bandRect := ColouredRelUnique.uniqueDiffOn_rect
  have himm : ∀ j, ∀ q ∈ rectNear δ 0,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (α j) bandRect q) := by
    intro j q hq
    by_cases hn : ∃ bb, dep bb q.1 ≤ δ
    · obtain ⟨bb, hb⟩ := hn
      set x : Fin m × Bool := (j, bb) with hx
      have hdc : Continuous (dep bb) := by
        cases bb
        · exact continuous_id
        · exact continuous_const.sub continuous_id
      set O : Set (ℝ × ℝ) := {p | dep bb p.1 < δ₀ j ∧ c x * dep bb p.1 < 1}
      have hO : IsOpen O := (isOpen_lt (hdc.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_const.mul (hdc.comp continuous_fst)) continuous_const)
      have hqO : q ∈ O := ⟨hb.trans_lt (hδj j),
        (mul_le_mul_of_nonneg_left hb (hc x).le).trans_lt (by linarith [hδc x])⟩
      have heq : ∀ p ∈ O, α j p = (K (τ x) ∘ par x) p := fun p hp => by
        cases bb
        · exact (hαend j p).1 hp.1.le
        · exact (hαend j p).2 (by linarith [show 1 - p.1 < δ₀ j from hp.1])
      rw [← mfderivWithin_inter (hO.mem_nhds hqO),
        mfderivWithin_congr (fun p hp => heq p hp.2) (heq q hqO)]
      have hd := hasFDerivAt_affine (a₀ x) (a₁ x) 0 (sg bb) q
      refine injective_mfderivWithin_comp (hK.contMDiffOn _) (hrect.inter hO)
        (fun p hp => hparm x p hp.1 hp.2.2.le) ⟨hq.1, hqO⟩
        ((hpars x).differentiable (by simp) q) ?_ (hK.immersed _ _ (hparm x q hq.1 hqO.2.le))
      rw [show par x = fun q => (a₀ x + a₁ x * q.1, 0 + sg bb * q.2) from funext (hpar x),
        hd.fderiv]
      intro v w hvw
      have e1 := congrArg Prod.fst hvw
      have e2 := congrArg Prod.snd hvw
      have h1 : a₁ x ≠ 0 := by cases bb <;> simp [a₁, hx, (hc _).ne']
      simp [h1, hsg0 bb] at e1 e2
      exact Prod.ext e1 e2
    · obtain ⟨h0, h1⟩ := hoff q hq hn
      rw [show q = (q.1, 0) from Prod.ext rfl h0]
      exact (hαcore j q.1 h1).2
  have hbd : ∀ x ∈ N, x ∈ regionBoundary (𝓡 2) N ↔ x ∉ interior N := fun x hx => by
    rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty]
    exact ⟨fun h => h.2, fun h => ⟨subset_closure hx, h⟩⟩
  have hgerm : IsRelLinkParamOn (𝓡 2) N (fun i t => K i (0, t)) δ 0 β α := by
    refine ⟨hβ, hβper, fun i s t ht => ?_, fun i i' s t s' t' ht ht' he => ?_, fun i s t ht => ?_,
      hα, himm, hinj, fun i j s t ht q hq he => ?_, fun j q hq => ⟨(hmem j q hq).1,
        (hbd _ (hmem j q hq).1).trans ((not_congr (hmem j q hq).2).trans not_not)⟩,
      fun j => ⟨τ (j, false), τ (j, true), fun t _ => ⟨?_, ?_⟩⟩, fun i => ?_⟩
    · obtain rfl := abs_nonpos_iff.1 ht
      exact hβinj i s
    · obtain rfl := abs_nonpos_iff.1 ht
      obtain rfl := abs_nonpos_iff.1 ht'
      rw [hβ0, hβ0] at he
      exact (hP.loop_injective i i' s s' he).imp_right fun ⟨z, hz⟩ =>
        ⟨rfl, -z, by push_cast; linarith⟩
    · obtain rfl := abs_nonpos_iff.1 ht
      rw [hβ0]
      exact ⟨hℓint i s, BoundarylessManifold.isInteriorPoint⟩
    · obtain rfl := abs_nonpos_iff.1 ht
      rw [hβ0] at he
      have h0 : q.2 = 0 := (hcases q hq).elim id fun ⟨bb, hb⟩ =>
        hcolC (j, bb) q hq.1 hb (he ▸ hℓC i s)
      rw [hcoreq j q hq.1 h0] at he
      exact hP.loop_ne_arc i j s _ hq.1.1 he
    · rw [hcol (j, false) (0, t) (by simpa [dep] using hδ.le)]
      simp [par, dep, sg]
    · rw [hcol (j, true) (1, t) (by simpa [dep] using hδ.le)]
      simp [par, dep, sg]
    · obtain ⟨⟨j, bb⟩, rfl⟩ := hP.bijective.2 i
      refine ⟨j, ?_⟩
      have h := (hcol0 (j, bb)).1.trans (hcol0 (j, bb)).2.symm
      cases bb
      · exact Or.inl (by simpa [dep] using h)
      · exact Or.inr (by simpa [dep] using h)
  -- thin the bands away from the collars
  obtain ⟨w₀, hw₀, hon⟩ := exists_pos_forall_isRelLinkParamOn (b := fun _ => β) (a := fun _ => α)
    (fun i => (hβ i).comp contDiff_snd.contMDiff)
    (fun j => (hα j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) hδ fun _ _ => hgerm
  obtain ⟨f, hf, hf0, hf1, hfone, hfl, hfr⟩ := Fibred.exists_contDiff_cutoff (a₁ := δ / 2)
    (a₂ := δ) (b₂ := 1 - δ) (b₁ := 1 - δ / 2) (by linarith) (by linarith)
  set w := min w₀ 1
  have hw : 0 < w := lt_min hw₀ one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  set W : ℝ → ℝ := fun σ => 1 - (1 - w) * f σ with hW
  have hWl : ∀ σ, σ ≤ δ / 2 → W σ = 1 := fun σ h => by simp [hW, hfl σ h]
  have hWr : ∀ σ, 1 - δ / 2 ≤ σ → W σ = 1 := fun σ h => by simp [hW, hfr σ h]
  have ht : IsTaper w W := ⟨hw, hw1, contDiff_const.sub (contDiff_const.mul hf), fun σ _ => by
    have := mul_le_mul_of_nonneg_left (hf1 σ) (sub_nonneg.2 hw1)
    simp only [hW]
    linarith, fun σ _ => sub_le_self _ (mul_nonneg (sub_nonneg.2 hw1) (hf0 σ)),
    hWl 0 (by linarith), hWr 1 (by linarith)⟩
  have hlink := (hon 0 (left_mem_Icc.2 zero_le_one)).isRelLinkParam_narrow ht (min_le_left _ _)
    fun σ _ h1 h2 => by
      simp only [hW, hfone σ h1.le h2.le]
      linarith [min_le_left w₀ 1]
  refine ⟨n, m, _, _, τ, c, δ / 2, hlink, ?_, hP.bijective, hc, half_pos hδ, fun x q hq hqδ => ?_⟩
  · ext z
    simp only [hP.cover, mem_union, mem_iUnion, mem_range, mem_image, mem_ofPred_eq,
      thinBand_apply, narrowArc_apply, mul_zero, hβ0]
    exact or_congr Iff.rfl (exists_congr fun j => exists_congr fun s =>
      ⟨fun h => ⟨h.1.1, h.1.2, (hcore j s h.1).trans h.2⟩,
        fun h => ⟨⟨h.1, h.2.1⟩, (hcore j s ⟨h.1, h.2.1⟩).symm.trans h.2.2⟩⟩)
  · refine ⟨(mul_le_mul_of_nonneg_left (hqδ.trans (half_le_self hδ.le)) (hc x).le).trans
      (by linarith [hδc x]), ?_⟩
    obtain ⟨j, _ | _⟩ := x
    · show α j (q.1, W q.1 * -q.2) = _
      rw [hWl _ hqδ, one_mul, hcol (j, false) (q.1, -q.2) (hqδ.trans (half_le_self hδ.le))]
      simp [par, dep, sg]
    · show α j (1 - q.1, W (1 - q.1) * q.2) = _
      rw [hWr _ (by linarith), one_mul, hcol (j, true) (1 - q.1, q.2)
        (by simpa [dep] using hqδ.trans (half_le_self hδ.le))]
      simp [par, dep, sg]

end FurtherTheory.ColouredRelExists
