/-
Lemmas only: the middle slabs of a layout refined three times.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Band
import Canon.Lemmas.FloerLinks.Detection.Collar.Field
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitLayout
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model

/-!
# Middle slabs

In a layout refined three times all squares lie in planes at multiples of three.  So in the middle
interval between two of them no vertex sees a sheet across that axis, and the field has no
coordinate along it: its curves keep that coordinate exactly.

## Main definitions

* `FloerLinks.Lattice.Layout.HasThirdPlanes`, `FloerLinks.Lattice.middleSlab`
* `FloerLinks.Lattice.IsBalancedWithin`, `FloerLinks.Lattice.IsSlabLike`

## Main results

* `FloerLinks.Lattice.Layout.hasThirdPlanes_refined`
* `FloerLinks.Lattice.pointCoord_collarField_eq_zero_of_middle`
* `FloerLinks.Lattice.pointCoord_eq_of_middle_curve`: curves of the field keep the coordinate.
-/

noncomputable section

open Set Finset Topology Grid.Cubical

namespace FloerLinks.Lattice

/-- All squares lie in planes at multiples of three. -/
def Layout.HasThirdPlanes (L : Layout) : Prop :=
  ∀ s ∈ L.squares, 3 ∣ normalCoord s.plane s.base

/-- The middle eighths to each side of the middles of the middle intervals along one axis. -/
def middleSlab (N : ℕ) (q : Plane) : Set Space :=
  {y | ∃ n : ℤ, n % 3 = 1 ∧ |y (axisIndex q) * N - n - 1 / 2| < 1 / 8}

/-- The balance of the signs of the faces at a point is at most the given share of the whole. -/
def IsBalancedWithin (N : ℕ) (κ : ℝ) (L : Layout) (c : ℝ) (y : Space) : Prop :=
  |signShare L.sheets L.neg (vertexNear N y) (octantOf N y)
      (magnified N κ (vertexNear N y) y)| ≤
    c * faceShare L.sheets (vertexNear N y) (octantOf N y) (magnified N κ (vertexNear N y) y)

/-- In `W` the zeros of the angle of a map are in middle slabs, and near each of them the map
turns at a steady rate along the axis and is constant across it. -/
def IsSlabLike (N : ℕ) (g : Space → ℂ) (W : Set Space) : Prop :=
  ∀ z ∈ W, unitValue (g z) = 1 → ∃ q, z ∈ middleSlab N q ∧ ∃ a : ℝ, a ≠ 0 ∧
    ∀ᶠ z' in 𝓝 z,
      g z' = Complex.exp ((a * (z' (axisIndex q) - z (axisIndex q)) : ℝ) * Complex.I)

variable {L : Layout} {v : Vertex} {q : Plane}

/-- The layout refined three times has its squares at multiples of three. -/
theorem Layout.hasThirdPlanes_refined (L : Layout) : (L.refined 3).HasThirdPlanes := by
  intro s' hs'
  obtain ⟨s, -, hp, hsub⟩ := (Layout.mem_refined (by norm_num) s').1 hs'
  rw [hp]
  cases hsp : s.plane <;> simp only [hsp] at hsub <;> simp only [normalCoord, hsub.2.2] <;>
    exact ⟨_, by push_cast; rfl⟩

/-- No sheet crosses the axis at a vertex off the multiples of three. -/
theorem Layout.HasThirdPlanes.not_isExposed (hL : L.HasThirdPlanes)
    (hv : ¬3 ∣ normalCoord q v) (o : Octant) : ¬IsExposed L.sheets v o q := fun he => by
  have h := hL _ he
  cases q <;> simp only [octantFace, normalCoord] at h hv <;> exact hv h

/-- **The field has no coordinate along the axis in a middle interval.** -/
theorem pointCoord_collarField_eq_zero_of_middle (hL : L.HasThirdPlanes) {p : ℝ × ℝ × ℝ} {n : ℤ}
    (hn : n % 3 = 1) (h₁ : (n : ℝ) - 1 / 4 < pointCoord q p)
    (h₂ : pointCoord q p < n + 5 / 4) : pointCoord q (collarField L.sheets p) = 0 := by
  let ℓ : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := pointCoord q
      map_add' := fun a b => by cases q <;> rfl
      map_smul' := fun c a => by cases q <;> rfl }
  show ℓ (collarField L.sheets p) = 0
  rw [collarField, mixedField, map_neg, map_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  set w := octantCube (upperCorner p) a
  rw [map_smul, smul_eq_mul, mul_eq_zero]
  refine or_iff_not_imp_left.2 fun hw => ?_
  show pointCoord q (directionAt L.sheets (cubesAt p) w) = 0
  unfold directionAt
  split_ifs with h
  · obtain ⟨o, -, hd⟩ := h.choose_spec
    rw [pointCoord_directionVec, (hd.1 q).2 fun o' _ => hL.not_isExposed ?_ o', Int.cast_zero]
    obtain ⟨h₃, h₄⟩ := abs_lt.1 (isNear_of_vertexWeight_ne_zero hw q)
    have e₁ : n - 1 < normalCoord q w := by
      have : ((n - 1 : ℤ) : ℝ) < normalCoord q w := by push_cast; linarith
      exact_mod_cast this
    have e₂ : normalCoord q w < n + 2 := by
      have : (normalCoord q w : ℝ) < ((n + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · cases q <;> rfl

/-- A function with no derivative where it is in an open set is constant if it meets that set. -/
theorem eq_of_hasDerivAt_zero_on {f : ℝ → ℝ} {a b t : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ u ∈ Icc a b, ∃ f', HasDerivAt f f' u ∧ (f u ∈ s → f' = 0)) (ht : t ∈ Icc a b)
    (hts : f t ∈ s) : ∀ u ∈ Icc a b, f u = f t := by
  have hc : ContinuousOn f (Icc a b) := fun u hu =>
    (hf u hu).elim fun _ h => h.1.continuousAt.continuousWithinAt
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hA : IsClopen {u : Icc a b | f u = f t} := by
    refine ⟨isClosed_eq hc.domRestrict continuous_const, Metric.isOpen_iff.2 fun u hu => ?_⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hc u u.2).preimage_mem_nhdsWithin (hs.mem_nhds (show f u ∈ s by rwa [hu])))
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have hw' : (w : ℝ) ∈ Metric.ball (u : ℝ) δ ∩ Icc a b := ⟨hw, w.2⟩
    have h0 := ((convex_ball (u : ℝ) δ).inter
        (convex_Icc a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun _ => (0 : ℝ)) (C := 0) (fun z hz => ?_) (fun z _ => by simp)
      ⟨Metric.mem_ball_self hδ, u.2⟩ hw'
    · rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
      exact h0.trans hu
    · obtain ⟨f', hd, h0'⟩ := hf z hz.2
      exact (h0' (hsub hz) ▸ hd).hasDerivWithinAt
  intro u hu
  exact eq_univ_iff_forall.1 (hA.eq_univ ⟨⟨t, ht⟩, rfl⟩) ⟨u, hu⟩

/-- **Curves of the field keep the coordinate of a middle interval** that they meet. -/
theorem pointCoord_eq_of_middle_curve (hL : L.HasThirdPlanes) {γ : ℝ → ℝ × ℝ × ℝ} {a b t : ℝ}
    (hγ : ∀ u ∈ Icc a b, ∃ k : ℝ, HasDerivAt γ (k • collarField L.sheets (γ u)) u) {n : ℤ}
    (hn : n % 3 = 1) (ht : t ∈ Icc a b)
    (hmem : pointCoord q (γ t) ∈ Ioo (n : ℝ) (n + 1)) :
    ∀ u ∈ Icc a b, pointCoord q (γ u) = pointCoord q (γ t) := by
  refine eq_of_hasDerivAt_zero_on (s := Ioo (n : ℝ) (n + 1)) isOpen_Ioo (fun u hu => ?_) ht hmem
  obtain ⟨k, hk⟩ := hγ u hu
  refine ⟨pointCoord q (k • collarField L.sheets (γ u)), ?_, fun h => ?_⟩
  · cases q
    · exact hk.snd.snd
    · exact hk.snd.fst
    · exact hk.fst
  · have h0 := pointCoord_collarField_eq_zero_of_middle hL hn
      (show (n : ℝ) - 1 / 4 < pointCoord q (γ u) by linarith [h.1]) (by linarith [h.2])
    cases q <;> simp_all [pointCoord]

end FloerLinks.Lattice

end
