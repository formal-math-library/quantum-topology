/-
Motions as homeomorphisms, and slides along lines.
-/
import Canon.Lemmas.FloerLinks.SameLink.Polyline
import Canon.Lemmas.FloerLinks.SameLink.Tents
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Motions and slides

A motion made of pushes is a homeomorphism of the plane and carries polygonal graphs onto polygonal
graphs.  A slide moves a point inside a polygon along a line: it is a translation near the point
at all stages and displaces every point parallel to the line.

## Main results

* `FloerLinks.SameLink.exists_homeomorph_motion`: motions are homeomorphisms.
* `FloerLinks.SameLink.IsSegmentUnion.image_motion`: they keep polygonal graphs polygonal.
* `FloerLinks.SameLink.exists_pushes_slide`: slides.
-/

open Set Filter Topology AffineMap

open scoped NNReal

namespace FloerLinks.SameLink

/-! ### Motions as homeomorphisms -/

/-- A push is a homeomorphism of the plane. -/
theorem IsPush.exists_homeomorph {d : ℝ × ℝ → ℝ × ℝ} (hd : IsPush d) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ x, e x = x + d x := by
  obtain ⟨-, K, hK, hL⟩ := id hd
  have hinj : Function.Injective fun x => x + d x := by
    simpa using hd.injective (t := 1) ⟨zero_le_one, le_rfl⟩
  have hsurj : Function.Surjective fun x => x + d x := fun y => by
    have hf : ContractingWith K fun x => y - d x :=
      ⟨hK, LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_sub_left]; exact hL.dist_le_mul a b⟩
    refine ⟨ContractingWith.fixedPoint _ hf, ?_⟩
    have h : y - d (ContractingWith.fixedPoint _ hf) = ContractingWith.fixedPoint _ hf :=
      hf.fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.1 h).symm
  have hanti : AntilipschitzWith (1⁻¹ - K)⁻¹ fun x => x + d x :=
    AntilipschitzWith.id.add_lipschitzWith hL (by simpa using hK)
  let E := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  refine ⟨⟨E, continuous_id.add hL.continuous, ?_⟩, fun x => rfl⟩
  exact (hanti.to_rightInverse E.apply_symm_apply).continuous

/-- A motion made of pushes is a homeomorphism of the plane. -/
theorem exists_homeomorph_motion {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ x, e x = motion l x := by
  induction l with
  | nil => exact ⟨Homeomorph.refl _, fun x => rfl⟩
  | cons d l ih =>
    obtain ⟨e, he⟩ := (hl d List.mem_cons_self).exists_homeomorph
    obtain ⟨e', he'⟩ := ih fun x hx => hl x (List.mem_cons_of_mem d hx)
    exact ⟨e.trans e', fun x => by simp [he, he']⟩

/-! ### Images of polygonal graphs -/

/-- A map that is piecewise affine along every line carries a segment onto finitely many
segments. -/
theorem IsPLOnLines.isSegmentUnion_image_segment {f : ℝ × ℝ → ℝ × ℝ} (hf : IsPLOnLines f)
    (a b : ℝ × ℝ) : IsSegmentUnion (f '' segment ℝ a b) := by
  classical
  obtain ⟨S, hS⟩ := hf a b
  let c : ℝ → ℝ × ℝ := fun r => f (lineMap a b r)
  let T : Finset ℝ := insert 0 (insert 1 (S.filter fun z => 0 < z ∧ z < 1))
  have hT : ∀ z ∈ T, z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_filter] at hz
    rcases hz with rfl | rfl | ⟨-, h0, h1⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨h0.le, h1.le⟩
  refine ⟨((T ×ˢ T).filter fun P => P.1 ≤ P.2 ∧ ∀ z ∈ S, z ≤ P.1 ∨ P.2 ≤ z).image
    fun P => (c P.1, c P.2), ?_⟩
  rw [segment_eq_image_lineMap ℝ a b, image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, hxmax⟩ := (T.filter (· ≤ r)).exists_max_image id ⟨0, by simp [T, hr.1]⟩
    obtain ⟨y, hy, hymin⟩ := (T.filter (r ≤ ·)).exists_min_image id ⟨1, by simp [T, hr.2]⟩
    rw [Finset.mem_filter] at hx hy
    have hgap : ∀ z ∈ S, z ≤ x ∨ y ≤ z := fun z hz => by
      by_cases h0 : z ≤ 0
      · exact Or.inl (h0.trans (hT x hx.1).1)
      by_cases h1 : 1 ≤ z
      · exact Or.inr ((hT y hy.1).2.trans h1)
      have hzT : z ∈ T := by simp [T, hz, not_le.1 h0, not_le.1 h1]
      rcases le_total z r with h | h
      · exact Or.inl (hxmax z (Finset.mem_filter.2 ⟨hzT, h⟩))
      · exact Or.inr (hymin z (Finset.mem_filter.2 ⟨hzT, h⟩))
    simp only [mem_iUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    refine ⟨(c x, c y), ⟨(x, y), ⟨⟨hx.1, hy.1⟩, hx.2.trans hy.2, hgap⟩, rfl⟩, ?_⟩
    rcases (hx.2.trans hy.2).eq_or_lt with hxy | hxy
    · obtain rfl : x = r := le_antisymm hx.2 (hy.2.trans hxy.ge)
      exact left_mem_segment ℝ _ _
    · have h : c r = lineMap (c x) (c y) ((r - x) / (y - x)) :=
        hS.eq_lineMap hxy hgap ⟨hx.2, hy.2⟩
      show c r ∈ segment ℝ (c x) (c y)
      rw [h, segment_eq_image_lineMap]
      exact ⟨_, ⟨div_nonneg (sub_nonneg.2 hx.2) (sub_pos.2 hxy).le,
        (div_le_one (sub_pos.2 hxy)).2 (by linarith [hy.2])⟩, rfl⟩
  · simp only [iUnion₂_subset_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy, hgap⟩, rfl⟩
    rw [segment_eq_image_lineMap]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨lineMap x y s, (convex_Icc _ _).lineMap_mem (hT x hx) (hT y hy) hs,
      hS x y hxy hgap s hs⟩

/-- A map that is piecewise affine along every line keeps polygonal graphs polygonal. -/
theorem IsSegmentUnion.image_of_isPLOnLines {f : ℝ × ℝ → ℝ × ℝ} (hf : IsPLOnLines f)
    {X : Set (ℝ × ℝ)} (hX : IsSegmentUnion X) : IsSegmentUnion (f '' X) := by
  classical
  obtain ⟨s, rfl⟩ := hX
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert p s _ ih =>
    rw [Finset.set_biUnion_insert, image_union]
    exact (hf.isSegmentUnion_image_segment _ _).union ih

/-- A motion made of pushes keeps polygonal graphs polygonal. -/
theorem IsSegmentUnion.image_motion {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d)
    {X : Set (ℝ × ℝ)} (hX : IsSegmentUnion X) : IsSegmentUnion (motion l '' X) := by
  induction l generalizing X with
  | nil => simpa [motion] using hX
  | cons d l ih =>
    have h := hX.image_of_isPLOnLines
      ((isPLOnLines_affineMap (AffineMap.id ℝ (ℝ × ℝ))).add (hl d List.mem_cons_self).1)
    have h' := ih (fun x hx => hl x (List.mem_cons_of_mem d hx)) h
    rw [image_image] at h'
    exact h'

/-! ### Straightness -/

/-- A map is straight along a line at a point where it agrees with a translation. -/
theorem isStraightAt_of_translation {f : ℝ × ℝ → ℝ × ℝ} {a c u : ℝ × ℝ}
    (h : ∀ᶠ r in 𝓝 (0 : ℝ), f (c + r • u) = c + r • u + a) :
    IsStraightAt f c (c + u) 0 := by
  refine ⟨u, ?_⟩
  filter_upwards [h] with r hr
  have h0 := h.self_of_nhds
  simp only [lineMap_apply_module', add_sub_cancel_left, zero_smul, zero_add, add_zero,
    sub_zero] at h0 ⊢
  rw [show r • u + c = c + r • u from add_comm _ _, hr, h0]
  abel

/-- A map is straight along a line at a point near which it fixes the line. -/
theorem isStraightAt_of_eventually_eq {f : ℝ × ℝ → ℝ × ℝ} {c u : ℝ × ℝ}
    (h : ∀ᶠ r in 𝓝 (0 : ℝ), f (c + r • u) = c + r • u) : IsStraightAt f c (c + u) 0 :=
  isStraightAt_of_translation (a := 0) (by simpa using h)

/-- Straightness along a line given by a point and a direction is straightness along the line
through two of its points. -/
theorem IsStraightAt.of_direction {f : ℝ × ℝ → ℝ × ℝ} {a b : ℝ × ℝ} {s : ℝ}
    (h : IsStraightAt f (lineMap a b s) (lineMap a b s + (b - a)) 0) : IsStraightAt f a b s := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, ?_⟩
  have hlim : Tendsto (fun r => r - s) (𝓝 s) (𝓝 0) := by
    simpa using ((continuous_sub_right s).tendsto s)
  filter_upwards [hlim.eventually hv] with r hr
  simp only [lineMap_apply_module', add_sub_cancel_left, zero_smul, zero_add, sub_zero] at hr ⊢
  rw [← hr]
  congr 1
  rw [sub_smul]
  abel

/-! ### Slides -/

/-- The pushes of a list may be made translations near the moving point, off a closed set that all
of them fix. -/
theorem exists_pushes_translation_near {F : Set (ℝ × ℝ)} (hF : IsClosed F) {u : ℝ × ℝ}
    {L : ℝ≥0} (hL : 3 * L < 1) :
    ∀ (l : List (ℝ × ℝ → ℝ × ℝ)),
      (∀ d ∈ l, IsPush d ∧ LipschitzWith L d ∧ EqOn d 0 F ∧ ∀ x, ∃ t : ℝ, d x = t • u) →
      ∀ v ∉ F, ∃ l' : List (ℝ × ℝ → ℝ × ℝ), (∀ d ∈ l', IsPush d) ∧
        (∀ j, ∀ x ∈ F, motion (l'.take j) x = x) ∧ motion l' v = motion l v ∧
        (∀ j, ∃ a, ∀ᶠ x in 𝓝 v, motion (l'.take j) x = x + a) ∧
        ∀ x, ∃ t : ℝ, motion l' x = x + t • u := by
  intro l
  induction l with
  | nil =>
    exact fun _ v _ => ⟨[], by simp, fun j x _ => by simp, rfl,
      fun j => ⟨0, Eventually.of_forall fun x => by simp⟩, fun x => ⟨0, by simp⟩⟩
  | cons d l ih =>
    intro hl v hv
    obtain ⟨hd, hdL, hdF, hdu⟩ := hl d List.mem_cons_self
    obtain ⟨d', hd', -, hdd', hconst, hrange⟩ := exists_push_const_near hd.1 hdL hL
      (finite_singleton v) hF (disjoint_singleton_left.2 hv)
    have hnext : v + d v ∉ F := fun h => by
      have h1 : v + d v = (v + d v) + d (v + d v) := by simp [hdF h]
      have h2 := hd.injective (t := 1) ⟨zero_le_one, le_rfl⟩ (a₁ := v) (a₂ := v + d v)
        (by simpa using h1)
      exact hv (h2 ▸ h)
    obtain ⟨l', hl', hfix, hend, hnear, hdir⟩ :=
      ih (fun x hx => hl x (List.mem_cons_of_mem d hx)) (v + d v) hnext
    have hv' : d' v = d v := (hconst v rfl).self_of_nhds
    refine ⟨d' :: l', List.forall_mem_cons.2 ⟨hd', hl'⟩, fun j x hx => ?_, ?_, fun j => ?_,
      fun x => ?_⟩
    · cases j with
      | zero => simp
      | succ j => simp [hdd' hx, hdF hx, hfix j x hx]
    · simp [hv', hend]
    · cases j with
      | zero => exact ⟨0, by simp⟩
      | succ j =>
        obtain ⟨a, ha⟩ := hnear j
        have hlim : Tendsto (fun x => x + d v) (𝓝 v) (𝓝 (v + d v)) :=
          (continuous_add_const (d v)).tendsto v
        refine ⟨d v + a, ?_⟩
        filter_upwards [hconst v rfl, hlim.eventually ha] with x hx hxa
        simp [hx, hxa, add_assoc]
    · obtain ⟨y, hy⟩ := hrange x
      obtain ⟨t, ht⟩ := hdu y
      obtain ⟨t', ht'⟩ := hdir (x + d' x)
      refine ⟨t + t', ?_⟩
      rw [motion_cons, ht', ← hy, ht, add_smul, add_assoc]

/-- Pushes, each prefix fixing the points off an open polygon, slide a point of it to another:
each prefix is a translation near the point, and the whole displaces every point parallel to the
line through the two. -/
theorem exists_pushes_slide {ι : Type*} [Finite ι] (ℓ : ι → (ℝ × ℝ) →ᵃ[ℝ] ℝ) {v w : ℝ × ℝ}
    (hv : ∀ i, 0 < ℓ i v) (hw : ∀ i, 0 < ℓ i w) :
    ∃ l : List (ℝ × ℝ → ℝ × ℝ), (∀ d ∈ l, IsPush d) ∧
      (∀ j x i, ℓ i x ≤ 0 → motion (l.take j) x = x) ∧ motion l v = w ∧
      (∀ j, ∃ a, ∀ᶠ x in 𝓝 v, motion (l.take j) x = x + a) ∧
      ∀ x, ∃ t : ℝ, motion l x = x + t • (w - v) := by
  obtain ⟨l, hl, hfix, hend, -⟩ := exists_pushes_move ℓ hv hw (L := 1 / 4) (by norm_num)
  have hF : IsClosed {x | ∃ i, ℓ i x ≤ 0} := by
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_le (ℓ i).continuous_of_finiteDimensional continuous_const
  have hd0 : ∀ d ∈ l, EqOn d 0 {x | ∃ i, ℓ i x ≤ 0} := fun d hd x ⟨i, hi⟩ => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have h := hfix (j + 1) x i hi
    rw [List.take_succ_eq_append_getElem hj, motion_append, hfix j x i hi] at h
    simpa using h
  obtain ⟨l', hl', hfix', hend', hnear, hdir⟩ := exists_pushes_translation_near hF
    (L := 1 / 4) (u := w - v) (by norm_num [NNReal.coe_lt_coe.symm]) l
    (fun d hd => ⟨(hl d hd).1, (hl d hd).2.1, hd0 d hd, (hl d hd).2.2⟩) v
    (fun ⟨i, hi⟩ => (hv i).not_ge hi)
  exact ⟨l', hl', fun j x i hx => hfix' j x ⟨i, hx⟩, hend'.trans hend, hnear, hdir⟩


end FloerLinks.SameLink
