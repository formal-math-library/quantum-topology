/-
Flat relative framed links over the curves of a tangle state.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Bands
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Curves
import Canon.Lemmas.FurtherTheory.ColouredRelExists.EndMap
import Canon.Lemmas.FurtherTheory.ColouredRelExists.PointRegion
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Lift
import Canon.Lemmas.Skein.Relative.TransverseToBoundary

/-!
# Flat links over systems of arcs

A system of arcs in the neighbourhood of a banded graph, ending straight in the centres of the
strands at the univalent vertices, is framed by a flat relative link whose ends are the intervals
of the strands, directed by the signs of the ends.

## Main results

* `FurtherTheory.ColouredRelExists.exists_flatFraming`: the flat link.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} (G : StripGraph F nV nE) {colour : Fin nE → ℕ}

omit [IsManifold (𝓡 2) ∞ F] in
/-- Two strands at the same end with intervals through one height are one. -/
theorem strand_eq {i i' : Σ h : G.pointEnds, Fin (colour h.1.1)} {x x' : ℝ} (h : i.1 = i'.1)
    (hx : |x| ≤ 1 / (2 * colour i.1.1.1)) (hx' : |x'| ≤ 1 / (2 * colour i'.1.1.1))
    (he : cableCentre _ i.2 + x = cableCentre _ i'.2 + x') : i = i' ∧ x = x' := by
  obtain ⟨h₁, k⟩ := i
  obtain ⟨h₂, k'⟩ := i'
  obtain rfl : h₁ = h₂ := h
  obtain ⟨rfl, rfl⟩ := centre_add_inj hx hx' he
  exact ⟨rfl, rfl⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The open strip of an edge is open. -/
theorem isOpen_openStrip [T2Space F] (e : Fin nE) :
    IsOpen (G.strip e '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)) := by
  obtain ⟨ψ, hψ, hψi, -, hψo⟩ := G.exists_strip_param e
  rw [← hψo]
  exact isOpen_image_ball hψ hψi

variable [T2Space F]

/-- **The flat framing of a system of arcs.**  A system of arcs in the neighbourhood of the
graph, inner to it away from its ends and straight at them, is framed by a flat relative link
with the ends of the strands, directed by the signs of the ends, for framed points. -/
theorem exists_flatFraming (o : Manifold.Orientation (𝓡 2) F) {C : Set F}
    {E : (Σ h : G.pointEnds, Fin (colour h.1.1)) → OpenPartialHomeomorph F ℂ}
    (hC : IsArcSystem C E)
    (hE0 : ∀ i, (E i).symm 0 = endStrip G i.1.1.1 i.1.1.2 (0, cableCentre _ i.2))
    (hEform : ∀ i, ∀ z ∈ (E i).target, z.re ≤ 0 →
      (-z.re, cableCentre _ i.2 + z.im) ∈ bandRect ∧
        (E i).symm z = endStrip G i.1.1.1 i.1.1.2 (-z.re, cableCentre _ i.2 + z.im))
    (hCint : ∀ y ∈ C, (∀ i, y ≠ (E i).symm 0) → y ∈ interior G.pointSurface)
    (hCend : ∀ h : G.pointEnds, ∀ y ∈ Icc (-1 : ℝ) 1, endStrip G h.1.1 h.1.2 (0, y) ∈ C →
      ∃ k, y = cableCentre (colour h.1.1) k)
    {ε : Fin nE → Bool → ℝ} (hε1 : ∀ e b, ε e b = 1 ∨ ε e b = -1)
    (hεpos : ∀ (e : Fin nE) (b : Bool) (a₀ a₁ b₀ b₁ : ℝ) (q : ℝ × ℝ),
      (a₀ + a₁ * q.1, b₀ + b₁ * q.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 →
        0 < ε e b * (a₁ * b₁) →
        stdPlane.PreservesAt o (fun p => endStrip G e b (a₀ + a₁ * p.1, b₀ + b₁ * p.2)) q)
    {N : ℕ} (φ : Fin N ≃ Σ h : G.pointEnds, Fin (colour h.1.1)) {ξ : Fin N → ℝ → F × ℝ}
    (hξ : ∀ i t, ξ i t = (endStrip G (φ i).1.1.1 (φ i).1.1.2 (0, cableCentre _ (φ i).2 +
      -(ε (φ i).1.1.1 (φ i).1.1.2 / (2 * colour (φ i).1.1.1)) * t), 0)) :
    ∃ L : Set (F × ℝ), L ⊆ univ ×ˢ {0} ∧
      IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L (C ×ˢ {0}) := by
  classical
  obtain ⟨n, m, ℓ, γ, τ, η, hP⟩ := exists_curves hC
  let e : Fin m × Bool → Fin nE := fun x => (τ x).1.1.1
  let b : Fin m × Bool → Bool := fun x => (τ x).1.1.2
  let y : Fin m × Bool → ℝ := fun x => cableCentre _ (τ x).2
  let dep : Bool → ℝ → ℝ := fun bb s => if bb then 1 - s else s
  have hside : ∀ x : Fin m × Bool, ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) η,
      (c * s, y x) ∈ bandRect ∧ γ x.1 (dep x.2 s) = endStrip G (e x) (b x) (c * s, y x) := by
    have key : ∀ (x : Fin m × Bool) (c s : ℝ), 0 < c → 0 ≤ s →
        ((-(c * s) : ℝ) : ℂ) ∈ (E (τ x)).target →
        (c * s, y x) ∈ bandRect ∧ (E (τ x)).symm ((-(c * s) : ℝ) : ℂ) =
          endStrip G (e x) (b x) (c * s, y x) := fun x c s hc hs ht => by
      simpa [e, b, y] using hEform (τ x) _ ht (by simpa using mul_nonneg hc.le hs)
    rintro ⟨j, _ | _⟩
    · obtain ⟨c, hc, h⟩ := hP.start j
      exact ⟨c, hc, fun s hs => ⟨(key _ c s hc hs.1 (h s hs).1).1,
        (h s hs).2.trans (key _ c s hc hs.1 (h s hs).1).2⟩⟩
    · obtain ⟨c, hc, h⟩ := hP.stop j
      exact ⟨c, hc, fun s hs => ⟨(key _ c s hc hs.1 (h s hs).1).1,
        (h s hs).2.trans (key _ c s hc hs.1 (h s hs).1).2⟩⟩
  choose c hc hside using hside
  let κ : Fin m × Bool → ℝ := fun x =>
    (if x.2 then -1 else 1) * (ε (e x) (b x) / (2 * colour (e x)))
  have hN : ∀ x, (0 : ℝ) < colour (e x) := fun x => by exact_mod_cast (τ x).2.pos
  have hκ : ∀ x, |κ x| = 1 / (2 * colour (e x)) := fun x => by
    simp only [κ, abs_mul, abs_div, abs_two, abs_of_pos (hN x)]
    rcases hε1 (e x) (b x) with h | h <;> rw [h] <;> cases x.2 <;> simp
  have hκ0 : ∀ x, κ x ≠ 0 := fun x h => by
    have h1 := hκ x
    rw [h, abs_zero] at h1
    exact (one_div_pos.2 (mul_pos two_pos (hN x))).ne h1
  let a₀ : Fin m × Bool → ℝ := fun x => if x.2 then c x else 0
  let a₁ : Fin m × Bool → ℝ := fun x => if x.2 then -c x else c x
  have ha : ∀ x s, a₀ x + a₁ x * s = c x * dep x.2 s := by
    rintro ⟨j, _ | _⟩ s
    · simp [a₀, a₁, dep]
    · simp [a₀, a₁, dep]; ring
  have ha1 : ∀ x, a₁ x ≠ 0 := by
    rintro ⟨j, _ | _⟩ <;> simp [a₁, (hc _).ne']
  have hsign : ∀ x, 0 < ε (e x) (b x) * (a₁ x * κ x) := fun x => by
    have h2 : 0 < c x / (2 * colour (e x)) := div_pos (hc x) (mul_pos two_pos (hN x))
    rcases hε1 (e x) (b x) with h | h <;> obtain ⟨j, _ | _⟩ := x <;>
      simp [a₁, κ, h, mul_div_assoc', neg_div] at h2 ⊢ <;> simpa [div_eq_mul_inv] using h2
  set a := min (η / 2) (1 / 8)
  have ha0 : 0 < a := lt_min (half_pos hP.pos) (by norm_num)
  have haη : a < η := (min_le_left _ _).trans_lt (half_lt_self hP.pos)
  have hlt : ∀ x, ∀ s ∈ Ioo (0 : ℝ) a, c x * s ∈ Ioo (0 : ℝ) 1 := fun x s hs =>
    ⟨mul_pos (hc x) hs.1, lt_of_lt_of_le (mul_lt_mul_of_pos_left (hs.2.trans haη) (hc x))
      (hside x η (right_mem_Icc.2 hP.pos.le)).1.1.2⟩
  -- the rectangles
  let Φ : Fin m × Bool → ℝ × ℝ → F := fun x =>
    endMap G (e x) (b x) (a₀ x) (a₁ x) (y x) (κ x)
  have hband : ∀ j, ∃ α : ℝ × ℝ → F, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ α bandRect ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, α (s, 0) = γ j s ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) α bandRect ((s, 0) : ℝ × ℝ))) ∧
      ∃ δ > 0, ∀ q : ℝ × ℝ,
        (q.1 ≤ δ → α q = Φ (j, false) q) ∧ (1 - δ ≤ q.1 → α q = Φ (j, true) q) := by
    intro j
    refine exists_arcBand o ha0 ((min_le_right _ _).trans_lt (by norm_num))
      ((hP.contMDiffOn_arc j).mono (Ioo_subset_Ioo (by linarith [hP.pos]) (by linarith [hP.pos])))
      (fun s hs => hP.arc_regular j s ⟨by linarith [hs.1, hP.pos], by linarith [hs.2, hP.pos]⟩)
      (isField_endMap G o (hεpos _ _) (hsign _) fun s hs => ?_)
      (isField_endMap G o (hεpos _ _) (hsign _) fun s hs => ?_)
      (contMDiffOn_endMap G (hκ _).le fun s hs => ?_)
      (contMDiffOn_endMap G (hκ _).le fun s hs => ?_)
    · rw [ha]
      exact ⟨hlt _ s hs, (hside (j, false) s ⟨hs.1.le, (hs.2.trans haη).le⟩).2⟩
    · have h : 1 - s ∈ Ioo (0 : ℝ) a := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [ha]
      refine ⟨hlt _ _ h, ?_⟩
      have := (hside (j, true) (1 - s) ⟨h.1.le, (h.2.trans haη).le⟩).2
      simpa [dep, sub_sub_cancel] using this
    · rw [ha]
      exact (hside (j, false) s ⟨hs.1, hs.2.trans haη.le⟩).1.1
    · rw [ha]
      exact (hside (j, true) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1.1
  choose α hα hαcore δ₀ hδ₀ hαend using hband
  choose β hβ hβper hβ0 hβinj using fun i =>
    exists_loopBand o (hP.contMDiff_loop i) (hP.periodic i) (hP.loop_regular i)
  -- the width of the collars
  have hslab : ∀ h : G.pointEnds, ∃ d > 0, ∀ q ∈ bandRect, q.1 ≤ d →
      endStrip G h.1.1 h.1.2 q ∈ C → ∃ k, q.2 = cableCentre (colour h.1.1) k := by
    intro h
    refine exists_slab G hC.isCompact.isClosed (hCend h) fun k => ?_
    obtain ⟨d, hd, hdt, hax⟩ := hC.axis ⟨h, k⟩
    have hmem : ((0 : ℝ), cableCentre _ k) ∈ bandRect :=
      ⟨left_mem_Icc.2 zero_le_one, Ioo_subset_Icc_self (cableCentre_mem_Ioo k)⟩
    filter_upwards [((contMDiffOn_endStrip G h.1.1 h.1.2).continuousOn _
      hmem).preimage_mem_nhdsWithin
        (((E ⟨h, k⟩).symm.isOpen_image_of_subset_source Metric.isOpen_ball hdt).mem_nhds
          ⟨0, Metric.mem_ball_self hd, hE0 ⟨h, k⟩⟩), self_mem_nhdsWithin] with q hq hqr hqC
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hax.subset ⟨hqC, hq⟩
    obtain ⟨h1, h2⟩ := hEform ⟨h, k⟩ (x : ℂ) (hdt (ofReal_mem_ball
      (abs_lt.2 ⟨hx.1, lt_of_le_of_lt hx.2 hd⟩))) (by simpa using hx.2)
    have h3 := (endStrip_injective G hqr h1 (he.symm.trans h2)).2
    have h4 := congrArg (endCoord h.1.2) h3
    simp only [endCoord_endCoord] at h4
    rw [h4]
    simp
  choose d hd hslab using hslab
  obtain ⟨δ, ⟨hδj, hδd, hδc⟩, hδ⟩ : ∃ δ : ℝ, ((∀ j, δ < δ₀ j) ∧
      (∀ x, c x * δ < d (τ x).1) ∧ ∀ x, c x * δ < 1 / 2) ∧ 0 < δ := by
    have h1 : ∀ (c d : ℝ), 0 < d → ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * δ < d := fun c d hd =>
      (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
        (eventually_lt_nhds hd)).filter_mono nhdsWithin_le_nhds
    exact (((eventually_all.2 fun j => ((h1 1 _ (hδ₀ j)).mono fun δ h => by simpa using h)).and
      ((eventually_all.2 fun x => h1 _ _ (hd (τ x).1)).and
        (eventually_all.2 fun x => h1 _ _ one_half_pos))).and self_mem_nhdsWithin).exists
  let par : Fin m × Bool → ℝ × ℝ → ℝ × ℝ := fun x q => (c x * dep x.2 q.1, y x + κ x * q.2)
  have hκt : ∀ x (q : ℝ × ℝ), q ∈ bandRect → |κ x * q.2| ≤ 1 / (2 * colour (e x)) :=
    fun x q hq => by
      rw [abs_mul, hκ]
      exact mul_le_of_le_one_right (hκ x ▸ abs_nonneg _) (abs_le.2 hq.2)
  have hdep : ∀ bb, ∀ q ∈ bandRect, 0 ≤ dep bb q.1 := by
    rintro (_ | _) q hq
    · exact hq.1.1
    · exact sub_nonneg.2 hq.1.2
  have hparlt : ∀ x, ∀ q ∈ bandRect, dep x.2 q.1 ≤ δ → (par x q).1 ≤ c x * δ :=
    fun x q _ hs => mul_le_mul_of_nonneg_left hs (hc x).le
  have hpar : ∀ x, ∀ q ∈ bandRect, dep x.2 q.1 ≤ δ → par x q ∈ bandRect := fun x q hq hs =>
    ⟨⟨mul_nonneg (hc x).le (hdep _ q hq), (hparlt x q hq hs).trans (by linarith [hδc x])⟩,
      Ioo_subset_Icc_self (centre_add_mem _ (hκt x q hq))⟩
  have hcol : ∀ x (q : ℝ × ℝ), dep x.2 q.1 ≤ δ →
      α x.1 q = endStrip G (e x) (b x) (par x q) := by
    rintro ⟨j, bb⟩ q hs
    have h : α j q = Φ (j, bb) q := by
      cases bb
      · exact (hαend j q).1 (le_trans (by simpa [dep] using hs) (hδj j).le)
      · refine (hαend j q).2 ?_
        have h1 : 1 - q.1 ≤ δ := by simpa [dep] using hs
        linarith [hδj j]
    rw [h]
    simp only [Φ, endMap, par, ha]
  have hcol0 : ∀ x, α x.1 (dep x.2 0, 0) = γ x.1 (dep x.2 0) ∧
      (E (τ x)).symm 0 = γ x.1 (dep x.2 0) := fun x => by
    have h1 := (hside x 0 (left_mem_Icc.2 hP.pos.le)).2
    rw [mul_zero] at h1
    have h2 : dep x.2 (dep x.2 0) = 0 := by cases x.2 <;> simp [dep]
    refine ⟨?_, (hE0 _).trans h1.symm⟩
    rw [hcol x (dep x.2 0, 0) (by rw [h2]; exact hδ.le), h1]
    simp [par, h2]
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
  have hdep01 : ∀ bb, dep bb 0 ∈ Icc (0 : ℝ) 1 := by rintro (_ | _) <;> simp [dep]
  have hℓint : ∀ i s, ℓ i s ∈ interior G.pointSurface := fun i s =>
    hCint _ (hℓC i s) fun p => by
      obtain ⟨x, rfl⟩ := hP.bijective.2 p
      rw [(hcol0 x).2]
      exact hP.loop_ne_arc i x.1 s _ (hdep01 _)
  have hγint : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, γ j s ∈ interior G.pointSurface := fun j s hs =>
    hCint _ (hγC j s (Ioo_subset_Icc_self hs)) fun p => by
      obtain ⟨⟨j', bb⟩, rfl⟩ := hP.bijective.2 p
      rw [(hcol0 _).2]
      intro he
      have h1 := (hP.arc_injective j j' s (Ioo_subset_Icc_self hs) _ (hdep01 bb) he).2
      cases bb <;> simp [dep] at h1 <;> linarith [hs.1, hs.2]
  have hcolC : ∀ x : Fin m × Bool, ∀ q ∈ bandRect, dep x.2 q.1 ≤ δ → α x.1 q ∈ C → q.2 = 0 := by
    intro x q hq hs hqC
    rw [hcol x q hs] at hqC
    obtain ⟨k, hk⟩ := hslab (τ x).1 _ (hpar x q hq hs)
      ((hparlt x q hq hs).trans (hδd x).le) hqC
    have := (centre_add_inj (x := κ x * q.2) (x' := 0) (hκt x q hq)
      (by rw [abs_zero]; exact hκ x ▸ abs_nonneg _) (k := (τ x).2) (k' := k)
      (by rw [add_zero]; exact hk)).2
    exact (mul_eq_zero.1 this).resolve_left (hκ0 x)
  have hcases : ∀ q ∈ rectNear δ 0, q.2 = 0 ∨ ∃ bb, dep bb q.1 ≤ δ := by
    rintro q ⟨-, h | h | h⟩
    · exact Or.inl (abs_nonpos_iff.1 h)
    · exact Or.inr ⟨false, h⟩
    · exact Or.inr ⟨true, by show 1 - q.1 ≤ δ; linarith⟩
  have hcoreq : ∀ j, ∀ q ∈ bandRect, q.2 = 0 → α j q = γ j q.1 := fun j q hq h => by
    rw [← hcore j q.1 hq.1, show q = (q.1, 0) from Prod.ext rfl h]
  -- near the centre lines and the ends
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
    set x : Fin m × Bool := (j, bb)
    set x' : Fin m × Bool := (j', bb')
    rw [show α j q = α x.1 q from rfl, show α j' q' = α x'.1 q' from rfl, hcol x q hb,
      hcol x' q' hb'] at he
    obtain ⟨hee, hpe⟩ := endStrip_injective G (hpar x q hq.1 hb) (hpar x' q' hq'.1 hb') he
    have hu : (par x q).1 < 1 / 2 := (hparlt x q hq.1 hb).trans_lt (hδc x)
    have hu' : (par x' q').1 < 1 / 2 := (hparlt x' q' hq'.1 hb').trans_lt (hδc x')
    obtain ⟨hpe1, hpe2⟩ := Prod.ext_iff.1 hpe
    have hbb : b x = b x' ∧ (par x q).1 = (par x' q').1 := by
      revert hpe1
      cases b x <;> cases b x' <;> simp [endCoord] <;> linarith
    have h1 : (τ x).1 = (τ x').1 := Subtype.ext (Prod.ext hee hbb.1)
    obtain ⟨h2, h3⟩ := strand_eq G h1 (hκt x q hq.1) (hκt x' q' hq'.1) hpe2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hP.bijective.1 h2 : x = x')
    refine ⟨rfl, Prod.ext ?_ (mul_left_cancel₀ (hκ0 x) h3)⟩
    have h4 : dep bb q.1 = dep bb q'.1 := mul_left_cancel₀ (hc x).ne' hbb.2
    cases bb <;> simpa [dep] using h4
  have hmem : ∀ j, ∀ q ∈ rectNear δ 0,
      (q.1 = 0 ∨ q.1 = 1 → α j q ∈ G.pointSurface ∧ α j q ∉ interior G.pointSurface) ∧
        (¬(q.1 = 0 ∨ q.1 = 1) → α j q ∈ interior G.pointSurface) := by
    intro j q hq
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨bb, hb⟩ : ∃ bb, dep bb q.1 = 0 := by
        rcases h with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, by show 1 - q.1 = 0; linarith⟩
      set x : Fin m × Bool := (j, bb)
      have hs : dep x.2 q.1 ≤ δ := hb ▸ hδ.le
      rw [show α j q = α x.1 q from rfl, hcol x q hs]
      refine ⟨Or.inr (mem_iUnion.2 ⟨e x, mem_image_of_mem _
        (endCoord_mem _ (hpar x q hq.1 hs))⟩), ?_⟩
      have h0 : par x q = ((0 : ℝ), y x + κ x * q.2) := by simp [par, x, hb]
      rw [h0, endStrip, endCoord_zero]
      exact strip_end_notMem_interior G (τ x).1.2 (centre_add_mem _ (hκt x q hq.1))
    · obtain ⟨hne0, hne1⟩ := not_or.1 h
      have hq01 : q.1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hq.1.1.1 (Ne.symm hne0), lt_of_le_of_ne hq.1.1.2 hne1⟩
      rcases hcases q hq with h0 | ⟨bb, hb⟩
      · rw [hcoreq j q hq.1 h0]
        exact hγint j _ hq01
      set x : Fin m × Bool := (j, bb)
      rw [show α j q = α x.1 q from rfl, hcol x q hb]
      refine mem_interior.2 ⟨_, fun z hz => Or.inr (mem_iUnion.2 ⟨e x,
          image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hz⟩),
        isOpen_openStrip G (e x), mem_image_of_mem _ (endCoord_mem_open _ ⟨⟨?_, ?_⟩,
          centre_add_mem _ (hκt x q hq.1)⟩)⟩
      · refine mul_pos (hc x) ?_
        cases bb <;> simp [dep, x] <;> linarith [hq01.1, hq01.2]
      · linarith [hparlt x q hq.1 hb, hδc x]
  have himm : ∀ j, ∀ q ∈ rectNear δ 0,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (α j) bandRect q) := by
    intro j q hq
    by_cases hl : q.1 ≤ min δ 1
    · exact injective_mfderivWithin_endMap G (hα j) (lt_min hδ one_pos) le_rfl (min_le_right _ _)
        (fun p hp => (hαend j p).1 ((hp.1.2.trans (min_le_left _ _)).trans (hδj j).le))
        (ha1 (j, false)) (hκ0 (j, false)) (hκ (j, false)).le (fun s hs => by
          rw [ha]
          exact ⟨mul_nonneg (hc _).le hs.1, (mul_le_mul_of_nonneg_left
            (hs.2.trans (min_le_left _ _)) (hc _).le).trans (by linarith [hδc (j, false)])⟩)
        ⟨⟨hq.1.1.1, hl⟩, hq.1.2⟩
    by_cases hr : max (1 - δ) 0 ≤ q.1
    · exact injective_mfderivWithin_endMap G (hα j) (u := max (1 - δ) 0) (v := 1)
        (max_lt (by linarith) one_pos) (le_max_right _ _) le_rfl
        (fun p hp => (hαend j p).2 (le_trans (by linarith [hδj j])
          ((le_max_left _ _).trans hp.1.1)))
        (ha1 (j, true)) (hκ0 (j, true)) (hκ (j, true)).le (fun s hs => by
          rw [ha]
          refine ⟨mul_nonneg (hc _).le (sub_nonneg.2 hs.2), (mul_le_mul_of_nonneg_left
            (show dep true s ≤ δ from ?_) (hc _).le).trans (by linarith [hδc (j, true)])⟩
          show 1 - s ≤ δ
          linarith [(le_max_left _ _).trans hs.1])
        ⟨⟨hr, hq.1.1.2⟩, hq.1.2⟩
    have h1 : 1 < q.1 + δ → False := fun h => hr (max_le (by linarith) hq.1.1.1)
    have hδq : δ < q.1 := lt_of_not_ge fun h => hl (le_min h hq.1.1.2)
    have hq2 : q.2 = 0 := abs_nonpos_iff.1 (hq.2.resolve_right (not_or.2
      ⟨not_le.2 hδq, fun h => hr (max_le h hq.1.1.1)⟩))
    rw [show q = (q.1, 0) from Prod.ext rfl hq2]
    exact (hαcore j q.1 ⟨hδ.trans hδq, lt_of_le_of_ne hq.1.1.2 fun h =>
      h1 (by linarith)⟩).2
  -- the germ
  have hgerm : IsRelLinkParamOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ δ 0
      (fun i q => (β i q, (0 : ℝ))) (fun j q => (α j q, (0 : ℝ))) := by
    refine ⟨fun i => (hβ i).prodMk contMDiff_const, fun i s t => by simp [hβper],
      fun i s t ht => ?_, fun i i' s t s' t' ht ht' he => ?_, fun i s t ht => ?_,
      fun j => (hα j).prodMk contMDiffOn_const, fun j q hq => ?_,
      fun j j' q hq q' hq' he => hinj j j' q hq q' hq' (congrArg Prod.fst he),
      fun i j s t ht q hq he => ?_, fun j q hq => ?_, fun j => ?_, fun i => ?_⟩
    · obtain rfl := abs_nonpos_iff.1 ht
      rw [← mfderivWithin_univ]
      refine ColouredRelUnique.injective_mfderivWithin_lift (z := fun _ => (0 : ℝ))
        uniqueDiffWithinAt_univ ((hβ i).contMDiffOn.mdifferentiableOn (by simp) _ (mem_univ _))
        (differentiableAt_const _) (Or.inl ?_)
      rw [mfderivWithin_univ]
      exact hβinj i s
    · obtain rfl := abs_nonpos_iff.1 ht
      obtain rfl := abs_nonpos_iff.1 ht'
      have h := congrArg Prod.fst he
      simp only [hβ0] at h
      obtain ⟨hii, z, hz⟩ := hP.loop_injective i i' s s' h
      exact ⟨hii, rfl, -z, by push_cast; linarith⟩
    · obtain rfl := abs_nonpos_iff.1 ht
      refine ⟨?_, BoundarylessManifold.isInteriorPoint⟩
      rw [interior_prod_eq, interior_Icc]
      exact ⟨(hβ0 i s).symm ▸ hℓint i s, by norm_num, by norm_num⟩
    · exact ColouredRelUnique.injective_mfderivWithin_lift (z := fun _ => (0 : ℝ))
        (ColouredRelUnique.uniqueDiffOn_rect q hq.1)
        ((hα j q hq.1).mdifferentiableWithinAt (by simp)) (differentiableAt_const _)
        (Or.inl (himm j q hq))
    · obtain rfl := abs_nonpos_iff.1 ht
      have h := congrArg Prod.fst he
      simp only [hβ0] at h
      have hqC : α j q ∈ C := h ▸ hℓC i s
      have h0 : q.2 = 0 := (hcases q hq).elim id fun ⟨bb, hb⟩ =>
        hcolC (j, bb) q hq.1 hb hqC
      rw [hcoreq j q hq.1 h0] at h
      exact hP.loop_ne_arc i j s _ hq.1.1 h
    · by_cases h : q.1 = 0 ∨ q.1 = 1
      · obtain ⟨h1, h2⟩ := (hmem j q hq).1 h
        obtain ⟨h3, h4⟩ := ColouredRelUnique.mem_boundary_of_notMem h1 h2
        exact ⟨h3, iff_of_true h4 h⟩
      · obtain ⟨h3, h4⟩ := ColouredRelUnique.mem_and_notMem_boundary ((hmem j q hq).2 h)
          (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
        exact ⟨h3, iff_of_false h4 h⟩
    · refine ⟨φ.symm (τ (j, false)), φ.symm (τ (j, true)), fun t _ => ⟨?_, ?_⟩⟩
      · rw [hξ, φ.apply_symm_apply, show α j (0, t) = α (j, false).1 (0, t) from rfl,
          hcol (j, false) (0, t) (by simpa [dep] using hδ.le)]
        refine Prod.ext ?_ rfl
        simp [par, dep, κ, e, b, y]
      · rw [hξ, φ.apply_symm_apply, show α j (1, t) = α (j, true).1 (1, t) from rfl,
          hcol (j, true) (1, t) (by simpa [dep] using hδ.le)]
        refine Prod.ext ?_ rfl
        simp [par, dep, κ, e, b, y]
    · obtain ⟨⟨j, bb⟩, hx⟩ := hP.bijective.2 (φ i)
      refine ⟨j, ?_⟩
      have h : α j (dep bb 0, 0) = (E (τ (j, bb))).symm 0 :=
        (hcol0 (j, bb)).1.trans (hcol0 (j, bb)).2.symm
      rw [hx, hE0] at h
      have h' : (α j (dep bb 0, 0), (0 : ℝ)) = ξ i 0 := by
        rw [h, hξ, mul_zero, add_zero]
      cases bb
      · exact Or.inl (by simpa [dep] using h')
      · exact Or.inr (by simpa [dep] using h')
  -- thin the bands
  obtain ⟨w₀, hw₀, hon⟩ := exists_pos_forall_isRelLinkParamOn
    (b := fun _ i q => (β i q, (0 : ℝ))) (a := fun _ j q => (α j q, (0 : ℝ)))
    (fun i => ((hβ i).prodMk contMDiff_const).comp contDiff_snd.contMDiff)
    (fun j => ((hα j).prodMk contMDiffOn_const).comp contDiff_snd.contMDiff.contMDiffOn
      fun q hq => hq.2)
    hδ fun _ _ => hgerm
  have ht : IsTaper (min w₀ 1) (taperFun δ (min w₀ 1)) :=
    isTaper_taperFun (lt_min hw₀ one_pos) (min_le_right _ _)
  have hlink := (hon 0 (left_mem_Icc.2 zero_le_one)).isRelLinkParam_narrow ht (min_le_left _ _)
    fun σ _ h1 h2 => by
      rw [taperFun_eq hδ h1.le h2.le]
      exact min_le_left _ _
  -- near the ends they are straight
  have hw : ∀ q ∈ bandRect, (q.1, taperFun δ (min w₀ 1) q.1 * q.2) ∈ bandRect := fun q hq => by
    refine ⟨hq.1, abs_le.1 ?_⟩
    rw [abs_mul, abs_of_pos (ht.width_pos _ hq.1)]
    exact mul_le_one₀ (ht.width_le_one _ hq.1) (abs_nonneg _) (abs_le.2 hq.2)
  have htr : IsTransverseToBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
      (narrowArc (fun _ => taperFun δ (min w₀ 1)) fun j q => (α j q, (0 : ℝ))) := by
    refine isTransverseToBoundary_of_depth G hlink.2.2.1 fun j q hq hq1 =>
      ⟨show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num, ?_⟩
    obtain ⟨bb, hb⟩ : ∃ bb, dep bb q.1 = 0 := by
      rcases hq1 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, by show 1 - q.1 = 0; linarith⟩
    set x : Fin m × Bool := (j, bb)
    refine ⟨(τ x).1.1, (τ x).1.2, a₀ x, a₁ x,
      fun q' => y x + κ x * (taperFun δ (min w₀ 1) q'.1 * q'.2), ha1 x, by rw [ha, hb, mul_zero],
      centre_add_mem _ (hκt x _ (hw q hq)), ?_⟩
    have hdc : ContinuousAt (fun q' : ℝ × ℝ => dep bb q'.1) q := by
      cases bb
      · exact continuous_fst.continuousAt
      · exact (continuous_const.sub continuous_fst).continuousAt
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hdc.eventually (gt_mem_nhds (hb.trans_lt hδ)))] with q' hq' hs
    rw [ha]
    exact ⟨hpar x _ (hw q' hq') hs.le, hcol x (q'.1, taperFun δ (min w₀ 1) q'.1 * q'.2) hs.le⟩
  refine ⟨_, ?_, ⟨_, _, _, _, hlink.isRelBandSystem htr, rfl⟩, _, _, _, _, hlink, rfl, ?_⟩
  · rintro _ (⟨i, s, t, -, rfl⟩ | ⟨j, s, t, -, -, -, rfl⟩)
    · exact ⟨mem_univ _, by simp [thinBand, widthAffine]⟩
    · exact ⟨mem_univ _, rfl⟩
  · ext ⟨z, r⟩
    simp only [mem_prod, mem_singleton_iff, mem_ofPred_eq, thinBand_apply, narrowArc_apply,
      mul_zero, Prod.mk.injEq, hβ0, hP.cover, mem_union, mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨⟨i, s, rfl⟩ | ⟨j, s, hs, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, s, rfl, rfl⟩
      · exact Or.inr ⟨j, s, hs.1, hs.2, hcore j s hs, rfl⟩
    · rintro (⟨i, s, rfl, rfl⟩ | ⟨j, s, h1, h2, rfl, rfl⟩)
      · exact ⟨Or.inl ⟨i, s, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨j, s, ⟨h1, h2⟩, (hcore j s ⟨h1, h2⟩).symm⟩, rfl⟩

end FurtherTheory.ColouredRelExists
