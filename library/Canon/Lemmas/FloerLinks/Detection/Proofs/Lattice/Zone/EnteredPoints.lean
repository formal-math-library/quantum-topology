/-
Lemmas only: the points of the faces next to which fine samplings enter the subsquares.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.FaceRules
import Canon.Lemmas.FloerLinks.Detection.Lattice.ZoneSteps
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CanSplit

/-!
# Points next to which squares are entered

A point of a face is entered if in fine samplings all subsquares whose cube on the side of the
region has its centre within some fixed distance of the point are entered in the split layout.
This is open in the face, and where all points of a face are entered, so are all subsquares.

## Main definitions

* `FloerLinks.Lattice.IsEnteredAlways`, `FloerLinks.Lattice.enteredPoints`

## Main results

* `FloerLinks.Lattice.eventually_mem_enteredPoints`
* `FloerLinks.Lattice.exists_point_near_subsquare`
* `FloerLinks.Lattice.holds_of_subset_enteredPoints`
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open FloerLinks.Detection (refinedCurve refinedNext)
open FloerLinks.Sampling (point)

namespace FloerLinks.Lattice

variable {N : ℕ} {L : Layout} {c₀ : Vertex} {g : Space → ℂ}

/-- In the split by a sampling the square is entered within the region, for every curve that
samples the layout with the region open and collared. -/
def IsEnteredAlways (N : ℕ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ) (M : ℕ) (R δ : ℝ)
    (l : ℝ × (Fin 3 → ℝ)) (f : Square) : Prop :=
  ∀ K S next (hS : IsCurve S next) c₁, c₀ ∉ K → L.IsSampledAt K S next →
    L.IsCollaredAt S next c₀ → SameRegion L.sheets c₀ (coarseCube M c₁) →
      L.IsEnteredSquare M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
        (refinedCurve M S next) (refinedNext M hS) c₁ f

/-- The points of a face near which, in fine samplings, all subsquares are entered. -/
def enteredPoints (N : ℕ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ) (s : Square) (up : Bool) :
    Set (ℝ × ℝ × ℝ) :=
  {y | ∃ η > 0, HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ f, IsSubsquare M s f →
    ‖point (M : ℝ)⁻¹ (f.cubeOn up) - y‖ ≤ η → IsEnteredAlways N L c₀ g M R δ l f}

/-- The entered points are open. -/
theorem eventually_mem_enteredPoints {s : Square} {up : Bool} {y : ℝ × ℝ × ℝ}
    (hy : y ∈ enteredPoints N L c₀ g s up) : ∀ᶠ z in 𝓝 y, z ∈ enteredPoints N L c₀ g s up := by
  obtain ⟨η, hη, R₀, h⟩ := hy
  filter_upwards [Metric.closedBall_mem_nhds y (half_pos hη)] with z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  refine ⟨η / 2, half_pos hη, R₀, fun R hR => ?_⟩
  obtain ⟨δ₀, hδ₀, h⟩ := h R hR
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h δ hδ
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨M₀, h⟩ := h ε hε
  refine ⟨M₀, fun M hM l h₁ h₂ hg f hf hd => h M hM l h₁ h₂ hg f hf ?_⟩
  linarith [norm_sub_le_norm_sub_add_norm_sub (point (M : ℝ)⁻¹ (f.cubeOn up)) z y]

/-- A property that holds for every mesh from some size on holds for fine samplings. -/
theorem holdsForFineSamplings_of_forall {Q : ℕ → ℝ → ℝ → ℝ × (Fin 3 → ℝ) → Prop} (m : ℕ)
    (h : ∀ M R δ l, m ≤ M → Q M R δ l) : HoldsForFineSamplings N L c₀ g Q :=
  ⟨0, fun R _ => ⟨1, one_pos, fun δ _ => ⟨1, one_pos, fun _ _ => ⟨m, fun M hM l _ _ _ =>
    h M R δ l hM⟩⟩⟩⟩

/-- The centre of the cube on either side of a subsquare is next to a point of its square. -/
theorem exists_point_near_subsquare {M : ℕ} (hM : 0 < M) {s f : Square} (hf : IsSubsquare M s f)
    (up : Bool) : ∃ y ∈ s.carrier, ‖point (M : ℝ)⁻¹ (f.cubeOn up) - y‖ ≤ (M : ℝ)⁻¹ := by
  set c := f.cubeOn up with hc
  have hin := point_mem_closedCube hM c
  rw [hc, hf.coarseCube_cubeOn hM up] at hin
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨ofCoord fun q => if q = s.plane then (normalCoord q s.base : ℝ)
    else pointCoord q (point (M : ℝ)⁻¹ c), mem_carrier_iff.2 ⟨fun q => ?_, fun q => ?_⟩, ?_⟩
  rotate_left 2
  · have hplane : normalCoord s.plane c = (M : ℤ) * normalCoord s.plane s.base -
        (if up then 0 else 1) := by
      obtain ⟨b, P⟩ := s
      obtain ⟨fb, fP⟩ := f
      obtain ⟨rfl, hb⟩ := hf
      cases fP <;> cases up <;>
        simp [hc, normalCoord, Square.cubeOn, Plane.normal] at hb ⊢ <;> simp [hb.2.2]
    have key : ∀ q, |pointCoord q (point (M : ℝ)⁻¹ c - ofCoord fun q => if q = s.plane then
        (normalCoord q s.base : ℝ) else pointCoord q (point (M : ℝ)⁻¹ c))| ≤ (M : ℝ)⁻¹ :=
      fun q => by
      have hsub : ∀ x y : ℝ × ℝ × ℝ, pointCoord q (x - y) = pointCoord q x - pointCoord q y :=
        fun x y => by cases q <;> rfl
      have hof : ∀ F : Plane → ℝ, pointCoord q (ofCoord F) = F q := fun F => by cases q <;> rfl
      rw [hsub, hof]
      split_ifs with hq
      · subst hq
        rw [pointCoord_point, hplane, abs_le]
        have he : ((((M : ℤ) * normalCoord s.plane s.base - (if up then 0 else 1) : ℤ) : ℝ) + 1 / 2)
            / M - normalCoord s.plane s.base = (if up then 1 / 2 else -(1 / 2)) * (M : ℝ)⁻¹ := by
          cases up <;> simp <;> field_simp <;> ring
        rw [he]
        have := inv_pos.2 hM'
        cases up <;> constructor <;> norm_num <;> linarith
      · rw [sub_self, abs_zero]
        exact inv_nonneg.2 hM'.le
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨key .yz, key .xz, key .xy⟩
  all_goals
    rw [← hc] at hin
    generalize point (M : ℝ)⁻¹ c = X at hin ⊢
    obtain ⟨h₁, h₂⟩ := hin q
    obtain ⟨b, P⟩ := s
    cases P <;> cases q <;> cases up <;>
      simp [ofCoord, pointCoord, normalCoord, Square.cubeOn, Plane.normal] at h₁ h₂ ⊢ <;>
      constructor <;> linarith

/-- **Where all points of a face are entered**, so are all its subsquares in fine samplings. -/
theorem holds_of_subset_enteredPoints {s : Square} {up : Bool}
    (h : s.carrier ⊆ enteredPoints N L c₀ g s up) :
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ f, IsSubsquare M s f → IsEnteredAlways N L c₀ g M R δ l f := by
  choose η hη hq using fun y (hy : y ∈ s.carrier) => h hy
  have hcomp : IsCompact (s.carrier) :=
    by
    rw [show s.carrier = closedCube (s.cubeOn true) ∩ closedCube (s.cubeOn false) from
      Set.ext fun _ => mem_carrier_iff]
    exact (isCompact_closedCube _).inter_right (isCompact_closedCube _).isClosed
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover
    (fun y : s.carrier => Metric.ball (y : ℝ × ℝ × ℝ) (η y y.2 / 2))
    (fun _ => Metric.isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hη y hy))⟩)
  classical
  have hall : HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ y ∈ T, ∀ f, IsSubsquare M s f →
      ‖point (M : ℝ)⁻¹ (f.cubeOn up) - y‖ ≤ η y y.2 → IsEnteredAlways N L c₀ g M R δ l f := by
    clear hT
    induction T using Finset.induction with
    | empty => exact holdsForFineSamplings_of_forall 0 (by simp)
    | @insert a T _ ih =>
      refine ((hq a a.2).and ih).mono fun M R δ l h y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      exacts [h.1, h.2 y hy]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < m ∧ ∀ y ∈ T, (m : ℝ)⁻¹ ≤ η y y.2 / 2 := by
    have h₁ : ∀ᶠ m : ℕ in atTop, ∀ y ∈ T, (m : ℝ)⁻¹ ≤ η y y.2 / 2 :=
      (Finset.eventually_all T).2 fun y _ =>
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (half_pos (hη y y.2))
    exact ((eventually_gt_atTop 0).and h₁).exists
  refine (hall.and (holdsForFineSamplings_of_forall (Q := fun M _ _ _ => m ≤ M) m
    fun _ _ _ _ h => h)).mono fun M R δ l hM f hf => ?_
  have hM0 : 0 < M := hm.1.trans_le hM.2
  obtain ⟨y, hy, hd⟩ := exists_point_near_subsquare hM0 hf up
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hT hy)
  refine hM.1 z hz f hf ?_
  rw [Metric.mem_ball, dist_eq_norm] at hyz
  have : (M : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hm.1) (by exact_mod_cast hM.2)
  linarith [norm_sub_le_norm_sub_add_norm_sub (point (M : ℝ)⁻¹ (f.cubeOn up)) y z, hm.2 z hz]

end FloerLinks.Lattice

end
