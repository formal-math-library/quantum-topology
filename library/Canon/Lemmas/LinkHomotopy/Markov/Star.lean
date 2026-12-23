/-
Rays away from a centre and based systems of loops.
-/
import Canon.Lemmas.LinkHomotopy.ClassGroup
import Canon.Knot.DiscStringLink.Insertion
import Canon.Lemmas.LinkHomotopy.Markov.Avoid
import Canon.Lemmas.LinkHomotopy.PolygonConfig

/-!
# Based systems of loops

A star over points of the open disc is a small disc off the origin whose centre sees the points in
different directions; the rays from the points away from the centre are then disjoint and miss the
small disc.  A based system is a family of sets in the open cylinder, disjoint from one another,
the `j`-th off the walls over the rays of the other points.  Loops at the middle points of the
vertical lines in such sets give a configuration: up the line, round the loop, up again.

## Main definitions and results

* `LinkHomotopy.Star`, `LinkHomotopy.exists_star`, `LinkHomotopy.Star.exists_rayArc`.
* `LinkHomotopy.Star.IsBased`, `LinkHomotopy.Star.baseConfig`.
* `LinkHomotopy.Star.baseConfig_congr`, `LinkHomotopy.Star.homotopic_baseConfig_family`.
-/

open Set Function Module
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder IsEscapeArc)

noncomputable section

namespace LinkHomotopy

/-- Configurations whose strands are homotopic inside disjoint sets are link-homotopic. -/
theorem Config.homotopic_of_homotopicIn {n : ℕ} {p : Fin n → ℂ} {c d : Config p}
    (A : Fin n → Set (ℂ × ℝ)) (hA : ∀ j k, j ≠ k → Disjoint (A j) (A k))
    (h : ∀ j, (c.path j).HomotopicIn (cylinder ∩ A j) (d.path j)) : c.Homotopic d := by
  choose F hF using fun j => (h j).exists_homotopy
  let P : ℝ → I := projIcc 0 1 zero_le_one
  refine ⟨fun j w => F j (P w.1, P w.2), fun j => ?_, fun j t _ s _ => (hF j _).1,
    fun j t _ => ⟨by simp [P], by simp [P]⟩, fun j s hs => ?_,
    fun t _ j k hjk s _ s' _ e => (hA j k hjk).ne_of_mem (hF j _).2 (hF k _).2 e⟩
  · exact ((F j).continuous.comp (by fun_prop)).continuousOn
  · have e : ∀ e : Config p, e.curve j s = e.path j (P s) := fun e => by
      rw [Config.curve, Path.extend_apply _ hs]
      simp [P, projIcc_of_mem _ hs]
    simp [P, e]

variable {n : ℕ}

/-- A small disc off the origin in the open disc whose centre sees the points in different
directions. -/
structure Star (p : Fin n ↪ openDisc) where
  /-- The centre. -/
  center : ℂ
  /-- The radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_norm : radius < ‖center‖
  norm_add_lt : ‖center‖ + radius < 1
  radius_lt_dist : ∀ j, radius < ‖centres p j - center‖
  notMem_line : ∀ j k, j ≠ k → ∀ t : ℝ, center + t • (centres p j - center) ≠ centres p k

/-- Every finite set of points has a star. -/
theorem exists_star (p : Fin n ↪ openDisc) : Nonempty (Star p) := by
  have h2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  obtain ⟨c, hc, hc'⟩ := exists_notMem_translates (E := ℂ)
    (fun z : Option (Fin n × Fin n) => z.elim 0 fun jk => centres p jk.1)
    (fun z => z.elim ⊥ fun jk => Submodule.span ℝ {centres p jk.2 - centres p jk.1})
    (fun z h => by
      have h1 : finrank ℝ (⊤ : Submodule ℝ ℂ) ≤ 1 := by
        rw [← h]
        rcases z with _ | jk
        · exact (finrank_bot ℝ ℂ).le.trans (Nat.zero_le 1)
        · exact (finrank_span_le_card _).trans (by simp)
      rw [finrank_top] at h1
      omega) Metric.isOpen_ball (Metric.nonempty_ball.2 (zero_lt_one (α := ℝ)))
  have hc0 : c ≠ 0 := fun h => hc' none (by simp [h])
  have hcp : ∀ j, centres p j - c ≠ 0 := fun j h => hc' (some (j, j)) (by
    simp [← sub_eq_zero.1 h])
  rw [mem_ball_zero_iff] at hc
  obtain ⟨δ, ⟨h1, h2, h3⟩, h0⟩ : ∃ δ, (δ < ‖c‖ ∧ ‖c‖ + δ < 1 ∧ ∀ j, δ < ‖centres p j - c‖) ∧
      0 < δ :=
    ((((eventually_lt_nhds (norm_pos_iff.2 hc0)).and
      ((eventually_lt_nhds (sub_pos.2 hc)).and (Filter.eventually_all.2 fun j =>
        eventually_lt_nhds (norm_pos_iff.2 (hcp j))))).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin).exists (f := nhdsWithin (0 : ℝ) (Ioi 0)) |>.imp
        fun δ h => ⟨⟨h.1.1, by linarith [h.1.2.1], h.1.2.2⟩, h.2⟩
  refine ⟨⟨c, δ, h0, h1, h2, h3, fun j k hjk t e => ?_⟩⟩
  rcases eq_or_ne t 1 with rfl | ht
  · exact hjk (centres_injective p (by simpa using e))
  · refine hc' (some (j, k)) (Submodule.mem_span_singleton.2 ⟨(1 - t)⁻¹, ?_⟩)
    have e' : centres p k - centres p j = (1 - t) • (c - centres p j) := by rw [← e]; module
    show (1 - t)⁻¹ • (centres p k - centres p j) = c - centres p j
    rw [e', inv_smul_smul₀ (sub_ne_zero.2 ht.symm)]

namespace Star

variable {p : Fin n ↪ openDisc} (S : Star p)

/-- The ray from the `j`-th point away from the centre. -/
def ray (j : Fin n) : Set ℂ :=
  (fun t : ℝ => S.center + t • (centres p j - S.center)) '' Ici 1

/-- The `j`-th point lies on its ray. -/
theorem centre_mem_ray (j : Fin n) : centres p j ∈ S.ray j :=
  ⟨1, self_mem_Ici, by simp⟩

/-- The points of two rays differ. -/
theorem ray_ne {j k : Fin n} (hjk : j ≠ k) {z w : ℂ} (hz : z ∈ S.ray j) (hw : w ∈ S.ray k) :
    z ≠ w := by
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨s, hs, rfl⟩ := hw
  intro e
  have hs0 : s ≠ 0 := by linarith [mem_Ici.1 hs]
  refine S.notMem_line j k hjk (s⁻¹ * t) ?_
  rw [mul_smul, add_left_cancel e, inv_smul_smul₀ hs0, add_sub_cancel]

/-- A point is off the rays of the others. -/
theorem centre_notMem_ray {j k : Fin n} (hjk : j ≠ k) : centres p j ∉ S.ray k := fun h =>
  S.ray_ne hjk (S.centre_mem_ray j) h rfl

/-- A ray is closed. -/
theorem isClosed_ray (j : Fin n) : IsClosed (S.ray j) := by
  have e : S.ray j =
      (fun z => S.center + z) '' ((fun t : ℝ => t • (centres p j - S.center)) '' Ici 1) := by
    rw [image_image]; rfl
  rw [e]
  exact (Homeomorph.addLeft S.center).isClosedMap _ (isClosedMap_smul_left _ _ isClosed_Ici)

/-- The rays miss the small disc. -/
theorem ball_notMem_ray {z : ℂ} (hz : ‖z - S.center‖ ≤ S.radius) (j : Fin n) : z ∉ S.ray j := by
  rintro ⟨t, ht, rfl⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (mem_Ici.1 ht))] at hz
  nlinarith [mem_Ici.1 ht, S.radius_lt_dist j, norm_nonneg (centres p j - S.center)]

/-- The part of the open cylinder over the small disc. -/
def small : Set (ℂ × ℝ) := Metric.ball S.center S.radius ×ˢ Ioo (0 : ℝ) 1

/-- The small cylinder is convex. -/
theorem convex_small : Convex ℝ S.small :=
  (convex_ball _ _).prod (convex_Ioo 0 1)

/-- The small cylinder is open. -/
theorem isOpen_small : IsOpen S.small :=
  Metric.isOpen_ball.prod isOpen_Ioo

/-- The small cylinder lies in the open one. -/
theorem small_subset : S.small ⊆ innerCylinder := fun x hx => ⟨mem_ball_zero_iff.2 (by
  linarith [mem_ball_iff_norm.1 hx.1, norm_le_norm_add_norm_sub' x.1 S.center, S.norm_add_lt]),
    hx.2⟩

/-- The small cylinder is off all the walls. -/
theorem small_notMem_ray {x : ℂ × ℝ} (hx : x ∈ S.small) (j : Fin n) : x.1 ∉ S.ray j :=
  S.ball_notMem_ray (mem_ball_iff_norm.1 hx.1).le j

/-- The arc on a ray to the circle is an escape arc. -/
theorem exists_rayArc (j : Fin n) : ∃ α : C(I, ℂ), IsEscapeArc p j α ∧ range α ⊆ S.ray j ∧
    ∀ s : I, α s = (1 - (s : ℝ)) • centres p j + (s : ℝ) • α 1 := by
  set v := centres p j - S.center
  have hv : S.radius < ‖v‖ := S.radius_lt_dist j
  have hv0 : v ≠ 0 := fun h => by
    rw [h, norm_zero] at hv
    linarith [S.radius_pos]
  have hp : ‖centres p j‖ < 1 := mem_ball_zero_iff.1 (centres_mem_ball p j)
  obtain ⟨s, hs, hnorm⟩ : ∃ s ∈ Icc (0 : ℝ) (2 / ‖v‖), ‖centres p j + s • v‖ = 1 := by
    refine intermediate_value_Icc (by positivity) (by fun_prop) ⟨by simpa using hp.le, ?_⟩
    have h2 : ‖(2 / ‖v‖) • v‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp
    have := norm_sub_le (centres p j + (2 / ‖v‖) • v) (centres p j)
    rw [add_sub_cancel_left, h2] at this
    linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at hnorm
    exact hp.ne hnorm
  have hline : ∀ t : ℝ, 0 ≤ t → centres p j + (t * s) • v ∈ S.ray j := fun t ht =>
    ⟨1 + t * s, by
      have := mul_nonneg ht hs.1
      simp only [mem_Ici]; linarith, by simp only [v]; module⟩
  refine ⟨⟨fun t => centres p j + ((t : ℝ) * s) • v, by fun_prop⟩,
    ⟨by simp, by simpa using hnorm, fun t ht => ?_, fun t t' e => ?_, fun k hk t e => ?_⟩,
    range_subset_iff.2 fun t => hline t t.2.1, fun t => ?_⟩
  · have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht (Subtype.ext e)
    show ‖centres p j + ((t : ℝ) * s) • v‖ < 1
    have e : centres p j + ((t : ℝ) * s) • v =
        (1 - (t : ℝ)) • centres p j + (t : ℝ) • (centres p j + s • v) := by module
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, hnorm, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg t.2.1]
    nlinarith [norm_nonneg (centres p j)]
  · exact Subtype.ext (mul_right_cancel₀ hs0 (smul_left_injective ℝ hv0 (add_left_cancel e)))
  · exact S.ray_ne hk.symm (hline t t.2.1) (S.centre_mem_ray k) e
  · show centres p j + ((t : ℝ) * s) • v =
      (1 - (t : ℝ)) • centres p j + (t : ℝ) • (centres p j + (((1 : I) : ℝ) * s) • v)
    simp only [Icc.coe_one, one_mul]
    module

/-- The middle of the `j`-th vertical line. -/
def base (p : Fin n ↪ openDisc) (j : Fin n) : ℂ × ℝ := (centres p j, 1 / 2)

/-- Disjoint sets in the open cylinder, each off the walls of the other indices. -/
structure IsBased (A : Fin n → Set (ℂ × ℝ)) : Prop where
  subset : ∀ j, A j ⊆ innerCylinder
  notMem_ray : ∀ j k, j ≠ k → ∀ x ∈ A j, x.1 ∉ S.ray k
  disjoint : ∀ j k, j ≠ k → Disjoint (A j) (A k)

variable {S}

/-- Smaller sets form a based system, too. -/
theorem IsBased.mono {A B : Fin n → Set (ℂ × ℝ)} (h : S.IsBased B) (hAB : ∀ j, A j ⊆ B j) :
    S.IsBased A :=
  ⟨fun j => (hAB j).trans (h.subset j), fun j k hjk x hx => h.notMem_ray j k hjk x (hAB j hx),
    fun j k hjk => (h.disjoint j k hjk).mono (hAB j) (hAB k)⟩

/-- The vertical line over the `j`-th point in the cylinder. -/
def column (p : Fin n ↪ openDisc) (j : Fin n) : Set (ℂ × ℝ) := {centres p j} ×ˢ Icc (0 : ℝ) 1

/-- The lines over the points lie in the cylinder. -/
theorem column_subset (j : Fin n) : column p j ⊆ cylinder :=
  prod_mono (singleton_subset_iff.2 (Metric.ball_subset_closedBall (centres_mem_ball p j)))
    subset_rfl

/-- A line is convex. -/
theorem convex_column (j : Fin n) : Convex ℝ (column p j) :=
  (convex_singleton _).prod (convex_Icc 0 1)

/-- The ends and the middle of a line lie on it. -/
theorem mem_column (j : Fin n) : ((centres p j, 0) : ℂ × ℝ) ∈ column p j ∧
    base p j ∈ column p j ∧ ((centres p j, 1) : ℂ × ℝ) ∈ column p j :=
  ⟨⟨rfl, le_rfl, zero_le_one⟩, ⟨rfl, by norm_num [base], by norm_num [base]⟩,
    ⟨rfl, zero_le_one, le_rfl⟩⟩

/-- A based system and the lines over its points are disjoint. -/
theorem IsBased.disjoint_union {A : Fin n → Set (ℂ × ℝ)} (h : S.IsBased A) {j k : Fin n}
    (hjk : j ≠ k) : Disjoint (A j ∪ column p j) (A k ∪ column p k) := by
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨h.disjoint j k hjk, ?_⟩,
    disjoint_union_right.2 ⟨?_, ?_⟩⟩
  · exact disjoint_left.2 fun x hx hx' =>
      h.notMem_ray j k hjk x hx (hx'.1.symm ▸ S.centre_mem_ray k)
  · exact disjoint_left.2 fun x hx hx' =>
      h.notMem_ray k j hjk.symm x hx' (hx.1.symm ▸ S.centre_mem_ray j)
  · exact disjoint_left.2 fun x hx hx' => hjk (centres_injective p (hx.1.symm.trans hx'.1))

variable (S)

/-- The strand that goes up the line, round a loop at the middle and up again. -/
def basePath (j : Fin n) (a : Path (base p j) (base p j)) :
    Path ((centres p j, 0) : ℂ × ℝ) (centres p j, 1) :=
  (Path.segment ((centres p j, 0) : ℂ × ℝ) (base p j)).trans
    (a.trans (Path.segment (base p j) ((centres p j, 1) : ℂ × ℝ)))

variable {S}

/-- The points of a based strand. -/
theorem basePath_mem {j : Fin n} {a : Path (base p j) (base p j)} {A : Set (ℂ × ℝ)}
    (ha : ∀ t, a t ∈ A) (t : I) : basePath j a t ∈ A ∪ column p j := by
  obtain ⟨h0, hb, h1⟩ := mem_column (p := p) j
  have hc : ∀ x ∈ column p j, ∀ y ∈ column p j, ∀ s, Path.segment x y s ∈ A ∪ column p j :=
    fun x hx y hy s => Or.inr (Path.segment_mem_of_convex (convex_column j) hx hy s)
  exact Path.trans_mem (hc _ h0 _ hb)
    (Path.trans_mem (fun s => Or.inl (ha s)) (hc _ hb _ h1)) t

/-- The configuration of a based system of loops. -/
def baseConfig (a : ∀ j, Path (base p j) (base p j))
    (h : S.IsBased fun j => range (a j)) : Config (centres p) where
  path j := basePath j (a j)
  mem j t := (basePath_mem (A := range (a j)) (fun s => mem_range_self s) t).elim
    (fun hx => innerCylinder_subset (h.subset j hx)) fun hx => column_subset j hx
  height_mem j t h0 h1 := by
    have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm)
    have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)
    rw [basePath, Path.trans_apply]
    split_ifs
    · rw [segment_height]
      simp only [base]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [Path.trans_apply]
      split_ifs with h'
      · exact (h.subset j (mem_range_self _)).2
      · rw [segment_height]
        simp only [base]
        exact ⟨by nlinarith, by nlinarith⟩
  path_ne j k hjk s t :=
    (h.disjoint_union hjk).ne_of_mem (basePath_mem (fun u => mem_range_self u) s)
      (basePath_mem (fun u => mem_range_self u) t)

/-- Loops homotopic inside a based system give link-homotopic configurations. -/
theorem baseConfig_congr {a b : ∀ j, Path (base p j) (base p j)} {A : Fin n → Set (ℂ × ℝ)}
    (hA : S.IsBased A) (h : ∀ j, (a j).HomotopicIn (A j) (b j))
    (ha : S.IsBased fun j => range (a j)) (hb : S.IsBased fun j => range (b j)) :
    (baseConfig a ha).Homotopic (baseConfig b hb) := by
  refine Config.homotopic_of_homotopicIn (fun j => A j ∪ column p j)
    (fun j k hjk => hA.disjoint_union hjk) fun j => ?_
  have hsub : A j ∪ column p j ⊆ cylinder ∩ (A j ∪ column p j) := subset_inter
    (union_subset ((hA.subset j).trans innerCylinder_subset) (column_subset j)) subset_rfl
  obtain ⟨h0, hb', h1⟩ := mem_column (p := p) j
  have hc : ∀ x ∈ column p j, ∀ y ∈ column p j, ∀ t, Path.segment x y t ∈ A j ∪ column p j :=
    fun x hx y hy t => Or.inr (Path.segment_mem_of_convex (convex_column j) hx hy t)
  exact ((Path.HomotopicIn.refl (hc _ h0 _ hb')).hcomp
    (((h j).mono subset_union_left).hcomp
      (Path.HomotopicIn.refl (hc _ hb' _ h1)))).mono hsub

/-- A continuous family of based systems gives link-homotopic configurations. -/
theorem homotopic_baseConfig_family (a : I → ∀ j, Path (base p j) (base p j))
    (ha : ∀ j, Continuous fun w : I × I => a w.1 j w.2)
    (h : ∀ u, S.IsBased fun j => range (a u j)) :
    (baseConfig (a 0) (h 0)).Homotopic (baseConfig (a 1) (h 1)) := by
  refine Config.homotopic_of_family (fun u => baseConfig (a u) (h u)) fun j => ?_
  exact Path.trans_continuous_family (a := fun _ : I => ((centres p j, 0) : ℂ × ℝ))
    (b := fun _ => base p j) (c := fun _ => ((centres p j, 1) : ℂ × ℝ))
    (fun _ => Path.segment _ _) ((Path.segment _ _).continuous.comp continuous_snd)
    (fun u => (a u j).trans (Path.segment _ _))
    (Path.trans_continuous_family (a := fun _ : I => base p j) (b := fun _ => base p j)
      (c := fun _ => ((centres p j, 1) : ℂ × ℝ)) (fun u => a u j) (ha j)
      (fun _ => Path.segment _ _) ((Path.segment _ _).continuous.comp continuous_snd))

end Star

end LinkHomotopy

end
