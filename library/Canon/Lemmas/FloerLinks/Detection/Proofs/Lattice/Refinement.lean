/-
Models and products survive refinement outside the region of an extension and mere subdivision.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineOver
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegions
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Function
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model

/-!
# Roundings in a refined lattice

When the lattice is refined `M` times and the overlap is multiplied by `M`, the overlaps are the
same bands of space.  So outside the region of an extension, and everywhere if the layout is
only subdivided, the refined layout has the same roundings, the same pure points and the same
overlaps, and a model stays one with the same diffeomorphism.

## Main results

* `FloerLinks.Lattice.sameRegion_cubeOf_of_mem_closure`: the cube of a point of a rounding.
* `FloerLinks.Lattice.roundedSide_refine`: the roundings outside the region.
* `FloerLinks.Lattice.IsModel.refine`: models outside the region.
* `FloerLinks.Lattice.IsModel.refined`: models in the subdivided layout.
* `FloerLinks.Lattice.IsProductAt.refine`: products outside the region.
-/

noncomputable section

open Set Topology Filter Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ} {κ : ℝ} {L L' : Layout} {c₀ c : Vertex} {y : Space}

/-- The side of the octant of a point. -/
theorem side_octantOf (p : Plane) (y : Space) :
    (octantOf N y).side p =
      decide ((normalCoord p (vertexNear N y) : ℝ) ≤ y (axisIndex p) * N) := by
  cases p <;> rfl

/-- The cube of a point has its integral parts as coordinates. -/
theorem normalCoord_cubeOf (p : Plane) (y : Space) :
    normalCoord p (cubeOf N y) = ⌊y (axisIndex p) * N⌋ := by
  rw [cubeOf, normalCoord_octantCube, side_octantOf, normalCoord_vertexNear]
  obtain ⟨a, ha⟩ : ∃ a, a = y (axisIndex p) * N := ⟨_, rfl⟩
  rw [← ha]
  have h₁ := Int.floor_le (a + 1 / 2)
  have h₂ := Int.lt_floor_add_one (a + 1 / 2)
  symm
  rw [Int.floor_eq_iff]
  by_cases h : ((⌊a + 1 / 2⌋ : ℤ) : ℝ) ≤ a
  · simp only [h, decide_true, if_true, sub_zero]
    exact ⟨trivial, by linarith⟩
  · simp only [h, decide_false, Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_one]
    constructor <;> linarith [not_le.1 h]

/-- The weight of an octant as a product. -/
theorem octantWeight_eq_mul (v : Vertex) (o : Octant) (q : ℝ × ℝ × ℝ) :
    octantWeight v o q = sideWeight o.1 (pointCoord .yz q - normalCoord .yz v) *
      sideWeight o.2.1 (pointCoord .xz q - normalCoord .xz v) *
      sideWeight o.2.2 (pointCoord .xy q - normalCoord .xy v) := by
  simp [octantWeight, planes, Octant.side]
  ring

/-- The cube of a point near a rounding is in the region. -/
theorem sameRegion_cubeOf_of_mem_closure (hκ : 0 < κ) {S : Set Square}
    (hy : y ∈ closure (roundedPart N κ S c)) : SameRegion S c (cubeOf N y) := by
  obtain ⟨s, hs, hstep⟩ : ∃ s > 0, ∀ t : ℝ, |t| < s → 2 / 5 < step t := by
    have h := (contDiff_step.continuous.continuousAt (x := (0 : ℝ))).eventually_const_lt
      (show (2 / 5 : ℝ) < step 0 by linarith [half_le_step (le_refl (0 : ℝ))])
    obtain ⟨s, hs, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨s, hs, fun t ht => h (by simpa [dist_eq_norm] using ht)⟩
  set δ := min (1 / 4) (κ * s) with hδ
  have hδ₀ : 0 < δ := lt_min (by norm_num) (mul_pos hκ hs)
  have hnear : ∀ p : Plane, ∀ᶠ z : Space in 𝓝 y,
      |z (axisIndex p) * N - y (axisIndex p) * N| < δ := fun p =>
    ((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (axisIndex p)).mul continuous_const).sub
      continuous_const).abs).continuousAt.eventually_lt continuousAt_const (by simpa using hδ₀)
  obtain ⟨z, ⟨hzc, hz⟩, hzy⟩ := ((mem_closure_iff_frequently.1 hy).and_eventually
    ((hnear .xy).and ((hnear .xz).and (hnear .yz)))).exists
  replace hzy : ∀ p : Plane, |z (axisIndex p) * N - y (axisIndex p) * N| < δ := fun p => by
    cases p
    exacts [hzy.1, hzy.2.1, hzy.2.2]
  set v := vertexNear N z with hv
  have hva : ∀ p : Plane, ⌊y (axisIndex p) * N⌋ = normalCoord p v ∨
      ⌊y (axisIndex p) * N⌋ = normalCoord p v - 1 := fun p => by
    have h := abs_lt.1 (hzy p)
    have h₁ := Int.floor_le (z (axisIndex p) * N + 1 / 2)
    have h₂ := Int.lt_floor_add_one (z (axisIndex p) * N + 1 / 2)
    have hδ' : δ ≤ 1 / 4 := min_le_left _ _
    rw [hv, normalCoord_vertexNear]
    rcases le_or_gt ((⌊z (axisIndex p) * N + 1 / 2⌋ : ℤ) : ℝ) (y (axisIndex p) * N) with h' | h'
    · exact .inl (Int.floor_eq_iff.2 ⟨h', by linarith⟩)
    · exact .inr (Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith))
  obtain ⟨u, hu⟩ := exists_eq_octantCube (v := v) (c := cubeOf N y) fun p => by
    rw [normalCoord_cubeOf]
    exact hva p
  have hw : ∀ p : Plane, 2 / 5 <
      sideWeight (u.side p) (pointCoord p (magnified N κ v z) - normalCoord p v) := fun p => by
    have e := congrArg (normalCoord p) hu
    rw [normalCoord_cubeOf, normalCoord_octantCube] at e
    have h₁ := Int.floor_le (y (axisIndex p) * N)
    have h₂ := Int.lt_floor_add_one (y (axisIndex p) * N)
    have hδ' : δ ≤ κ * s := min_le_right _ _
    have h := abs_lt.1 (hzy p)
    rw [magnified_sub]
    cases hup : u.side p
    · simp only [hup, Bool.false_eq_true, if_false] at e
      rw [e] at h₂
      push_cast at h₂
      have hlt : (z (axisIndex p) * N - normalCoord p v) / κ < s := by
        rw [div_lt_iff₀ hκ]
        linarith
      simp only [sideWeight, Bool.false_eq_true, if_false, ← step_neg]
      rcases le_or_gt ((z (axisIndex p) * N - normalCoord p v) / κ) (-s) with h' | h'
      · exact (show (2 / 5 : ℝ) < 1 / 2 by norm_num).trans_le (half_le_step (by linarith))
      · exact hstep _ (by rw [abs_lt]; constructor <;> linarith)
    · simp only [hup, if_true, sub_zero] at e
      rw [e] at h₁
      have hlt : -s < (z (axisIndex p) * N - normalCoord p v) / κ := by
        rw [lt_div_iff₀ hκ]
        linarith
      simp only [sideWeight, if_true]
      rcases le_or_gt s ((z (axisIndex p) * N - normalCoord p v) / κ) with h' | h'
      · exact (show (2 / 5 : ℝ) < 1 / 2 by norm_num).trans_le (half_le_step (by linarith))
      · exact hstep _ (by rw [abs_lt]; constructor <;> linarith)
  have hmul : 1 / 16 < octantWeight v u (magnified N κ v z) := by
    rw [octantWeight_eq_mul]
    calc (1 / 16 : ℝ) < 2 / 5 * (2 / 5) * (2 / 5) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (hw .yz).le (hw .xz).le (by norm_num)
          (sideWeight_nonneg _ _)) (hw .xy).le (by norm_num)
          (mul_nonneg (sideWeight_nonneg _ _) (sideWeight_nonneg _ _))
  have hsec : SameSector S v (octantOf N z) u := by
    by_contra hn
    have := sectorFun_add_octantWeight_le (p := magnified N κ v z) hn
    change 15 / 16 ≤ sectorFun S v (octantOf N z) (magnified N κ v z) at hz
    linarith
  rw [hu]
  exact hzc.trans hsec.sameRegion

/-! ### The nearest vertices in two lattices -/

/-- The nearest fine vertex lies over the nearest coarse one, seen from the side of the point. -/
theorem isOver_vertexNear (hM : 0 < M) (y : Space) :
    IsOver M (vertexNear (N * M) y) (vertexNear N y) (octantOf N y) := fun p => by
  rw [normalCoord_vertexNear, normalCoord_vertexNear, side_octantOf, normalCoord_vertexNear,
    Nat.cast_mul, ← mul_assoc]
  obtain ⟨a, ha⟩ : ∃ a, a = y (axisIndex p) * N := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨x, hx⟩ : ∃ x, x = ⌊a * M + 1 / 2⌋ := ⟨_, rfl⟩
  rw [← hx]
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx₁ : (x : ℝ) ≤ a * M + 1 / 2 := hx ▸ Int.floor_le _
  have hx₂ : a * M + 1 / 2 < x + 1 := hx ▸ Int.lt_floor_add_one _
  by_cases hd : (M : ℤ) ∣ x
  · refine .inl ?_
    obtain ⟨w, rfl⟩ := hd
    push_cast at hx₁ hx₂
    congr 1
    symm
    rw [Int.floor_eq_iff]
    constructor <;> nlinarith
  · refine .inr ⟨hd, ?_⟩
    have hr₀ : (1 : ℝ) ≤ ((x % M : ℤ) : ℝ) := by
      exact_mod_cast lt_of_le_of_ne (Int.emod_nonneg x (by omega))
        fun e => hd (Int.dvd_of_emod_eq_zero e.symm)
    have hr₁ : ((x % M : ℤ) : ℝ) + 1 ≤ M := by exact_mod_cast Int.emod_lt_of_pos x (by omega)
    have hxr : (M : ℝ) * ((x / M : ℤ) : ℝ) + ((x % M : ℤ) : ℝ) = x := by
      exact_mod_cast Int.mul_ediv_add_emod x M
    have hfl : x / (M : ℤ) = ⌊a⌋ := by
      symm
      rw [Int.floor_eq_iff]
      constructor <;> nlinarith
    rw [hfl]
    have h₁ := Int.floor_le (a + 1 / 2)
    have h₂ := Int.lt_floor_add_one (a + 1 / 2)
    rw [Int.floor_eq_iff]
    by_cases h : ((⌊a + 1 / 2⌋ : ℤ) : ℝ) ≤ a
    · simp only [h, decide_true, if_true, sub_zero]
      exact ⟨trivial, by linarith⟩
    · simp only [h, decide_false, Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_one]
      constructor <;> linarith [not_le.1 h]

/-- The fine octant of a point is over its coarse one. -/
theorem overOctant_octantOf (hM : 0 < M) (y : Space) :
    overOctant M (vertexNear (N * M) y) (octantOf N y) (octantOf (N * M) y) = octantOf N y := by
  refine Octant.ext_side fun p => ?_
  rw [side_overOctant]
  split_ifs with hd
  · rw [side_octantOf, side_octantOf, decide_eq_decide, (isOver_vertexNear hM y).eq_of_dvd hd]
    push_cast
    rw [← mul_assoc, mul_comm _ (M : ℝ)]
    exact mul_le_mul_iff_of_pos_left (by exact_mod_cast hM)
  · rfl

/-- The coarse cube of the fine cube of a point is its cube. -/
theorem coarseCube_cubeOf (hM : 0 < M) (y : Space) :
    coarseCube M (cubeOf (N * M) y) = cubeOf N y := by
  rw [cubeOf, (isOver_vertexNear hM y).coarseCube_octantCube hM, overOctant_octantOf hM]
  rfl

/-- On the axes off the coarse planes only the side of the point has a share. -/
theorem quarter_lt_abs (hκ : 0 < κ) (hκM : κ * M ≤ 1) {p : Plane} (hM : 0 < M)
    (hd : ¬(M : ℤ) ∣ normalCoord p (vertexNear (N * M) y)) :
    if (octantOf N y).side p then
      1 / 4 < (y (axisIndex p) * N - normalCoord p (vertexNear N y)) / κ
    else (y (axisIndex p) * N - normalCoord p (vertexNear N y)) / κ < -1 / 4 := by
  rw [normalCoord_vertexNear, Nat.cast_mul, ← mul_assoc] at hd
  rw [side_octantOf]
  obtain ⟨a, ha⟩ : ∃ a, a = y (axisIndex p) * N := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = normalCoord p (vertexNear N y) := ⟨_, rfl⟩
  rw [← ha] at hd ⊢
  rw [← hv]
  obtain ⟨x, hx⟩ : ∃ x, x = ⌊a * M + 1 / 2⌋ := ⟨_, rfl⟩
  rw [← hx] at hd
  have hx₁ : (x : ℝ) ≤ a * M + 1 / 2 := hx ▸ Int.floor_le _
  have hx₂ : a * M + 1 / 2 < x + 1 := hx ▸ Int.lt_floor_add_one _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hne : (x : ℝ) + 1 ≤ v * M ∨ (v : ℝ) * M + 1 ≤ x := by
    rcases lt_or_gt_of_ne (fun e : x = v * M => hd ⟨v, by rw [e, mul_comm]⟩) with h | h
    · exact .inl (by exact_mod_cast h)
    · exact .inr (by exact_mod_cast h)
  by_cases h : (v : ℝ) ≤ a
  · simp only [h, decide_true, if_true]
    have h' : 1 / 2 ≤ (a - v) * M := by
      rcases hne with e | e
      · nlinarith [mul_le_mul_of_nonneg_right h hMr.le]
      · nlinarith
    rw [lt_div_iff₀ hκ]
    nlinarith
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    have h' : 1 / 2 ≤ (v - a) * M := by
      rcases hne with e | e
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_right (not_le.1 h).le hMr.le]
    rw [div_lt_iff₀ hκ]
    nlinarith

/-- On the axes on coarse planes the magnified coordinates agree. -/
theorem magnified_sub_refine (hM : 0 < M) {v v' : Vertex} {t : Octant} (h : IsOver M v' v t)
    {p : Plane} (hd : (M : ℤ) ∣ normalCoord p v') (z : Space) :
    pointCoord p (magnified (N * M) (κ * M) v' z) - normalCoord p v' =
      pointCoord p (magnified N κ v z) - normalCoord p v := by
  rw [magnified_sub, magnified_sub, h.eq_of_dvd hd]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  rw [show z (axisIndex p) * ((N : ℝ) * M) - M * (normalCoord p v : ℝ) =
    (z (axisIndex p) * N - normalCoord p v) * M by ring, mul_div_mul_right _ _ hM']

/-- The share of an axis off the coarse planes is one on the side of the point. -/
theorem sideWeight_eq_one (hκ : 0 < κ) (hκM : κ * M ≤ 1) (hM : 0 < M) {p : Plane}
    (hd : ¬(M : ℤ) ∣ normalCoord p (vertexNear (N * M) y)) :
    ∀ᶠ z in 𝓝 y, sideWeight ((octantOf N y).side p)
      (pointCoord p (magnified N κ (vertexNear N y) z) - normalCoord p (vertexNear N y)) = 1 := by
  have h := quarter_lt_abs hκ hκM hM hd
  have hc : ContinuousAt (fun z : Space =>
      (z (axisIndex p) * N - normalCoord p (vertexNear N y)) / κ) y :=
    ((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (axisIndex p)).mul continuous_const).sub
      continuous_const).div_const κ).continuousAt
  cases hs : (octantOf N y).side p
  · simp only [hs, Bool.false_eq_true, if_false] at h
    filter_upwards [hc.eventually_lt continuousAt_const h] with z hz
    simp [sideWeight, magnified_sub, step_of_le hz.le]
  · simp only [hs, if_true] at h
    filter_upwards [continuousAt_const.eventually_lt hc h] with z hz
    simp [sideWeight, magnified_sub, step_of_ge hz.le]

/-- The weights over one coarse octant add up to its weight. -/
theorem sum_octantWeight_over (hM : 0 < M) {v v' : Vertex} {t : Octant} (h : IsOver M v' v t)
    {z : Space} (hz : ∀ p, ¬(M : ℤ) ∣ normalCoord p v' →
      sideWeight (t.side p) (pointCoord p (magnified N κ v z) - normalCoord p v) = 1)
    (x : Octant) :
    ∑ a : Octant, (if overOctant M v' t a = x then
      octantWeight v' a (magnified (N * M) (κ * M) v' z) else 0) =
        octantWeight v x (magnified N κ v z) := by
  set f := fun p b => sideWeight b
    (pointCoord p (magnified (N * M) (κ * M) v' z) - normalCoord p v') with hf
  set ch := fun (p : Plane) (b : Bool) => if (M : ℤ) ∣ normalCoord p v' then b else t.side p
    with hch
  have hG : ∀ p b, (∑ b', if ch p b' = b then f p b' else 0) =
      sideWeight b (pointCoord p (magnified N κ v z) - normalCoord p v) := fun p b => by
    simp only [hch, hf]
    by_cases hd : (M : ℤ) ∣ normalCoord p v'
    · simp [hd, magnified_sub_refine hM h hd]
    · simp only [hd, if_false]
      by_cases hb : t.side p = b
      · subst hb
        simp only [if_true, Fintype.sum_bool]
        rw [hz p hd]
        exact sideWeight_add true _
      · simp only [hb, if_false, Finset.sum_const_zero]
        have := sideWeight_add (t.side p) (pointCoord p (magnified N κ v z) - normalCoord p v)
        rw [hz p hd, show (!t.side p) = b by cases ht : t.side p <;> cases b <;> simp_all] at this
        linarith
  rw [octantWeight_eq_mul, ← hG .yz, ← hG .xz, ← hG .xy]
  have split : ∀ {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (a b c : ℝ),
      (if P ∧ Q ∧ R then a * b * c else 0) =
        (if P then a else 0) * (if Q then b else 0) * (if R then c else 0) := by
    intros
    split_ifs <;> simp_all
  calc
    _ = ∑ a : Octant, (if ch .yz a.1 = x.1 then f .yz a.1 else 0) *
        (if ch .xz a.2.1 = x.2.1 then f .xz a.2.1 else 0) *
        (if ch .xy a.2.2 = x.2.2 then f .xy a.2.2 else 0) :=
      Finset.sum_congr rfl fun a _ => by
        rw [← split, octantWeight_eq_mul]
        simp [Prod.ext_iff, overOctant, hch, hf, Octant.side]
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      ring

/-- The weights of the faces over one coarse face add up to its weight, and a coarse face on a
plane between fine planes has none. -/
theorem sum_faceWeight_over (hM : 0 < M) {v v' : Vertex} {t : Octant} (h : IsOver M v' v t)
    {z : Space} (hz : ∀ p, ¬(M : ℤ) ∣ normalCoord p v' →
      sideWeight (t.side p) (pointCoord p (magnified N κ v z) - normalCoord p v) = 1)
    (g : Octant → Plane → ℝ) (r : Plane) :
    ∑ a : Octant, (if (M : ℤ) ∣ normalCoord r v' then g (overOctant M v' t a) r else 0) *
        faceWeight v' a r (magnified (N * M) (κ * M) v' z) =
      ∑ x : Octant, g x r * faceWeight v x r (magnified N κ v z) := by
  simp only [faceWeight]
  by_cases hd : (M : ℤ) ∣ normalCoord r v'
  · simp only [if_pos hd]
    simp_rw [← sum_octantWeight_over hM h hz, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [magnified_sub_refine hM h hd, side_overOctant, if_pos hd]
  · simp only [if_neg hd, zero_mul, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_).symm
    have h1 := hz r hd
    have h2 := sideWeight_add (t.side r) (pointCoord r (magnified N κ v z) - normalCoord r v)
    by_cases hx : x.side r = t.side r
    · exact mul_eq_zero_of_right _ (by rw [hx]; linarith)
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero (mem_planes r) (by
        rw [show x.side r = !t.side r by cases e : t.side r <;> simp_all]
        linarith)) _

/-- A sum over the faces of a sector, plane by plane. -/
theorem sum_sectorFaces {sheets : Set Square} {v : Vertex} {o : Octant}
    (g : Octant → Plane → ℝ) [∀ a r, Decidable ((a, r) ∈ sectorFaces sheets v o)] :
    ∑ f ∈ sectorFaces sheets v o, g f.1 f.2 =
      ∑ r ∈ planes, ∑ a : Octant, if (a, r) ∈ sectorFaces sheets v o then g a r else 0 := by
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  simp [mem_planes]

/-! ### Outside the region -/

section Out

variable (hext : L.IsExtension L' M c₀) (hac : ∀ v, IsAcuteAt L.sheets v) (hκ : 0 < κ)
  (hκM : κ * M ≤ 1)

include hext hac

omit hac in
/-- Outside the region, or everywhere if the layout is only subdivided, the faces over a coarse
sector are its subsquares with their signs. -/
theorem exposed_and_neg_over_iff
    (hy : ¬SameRegion L.sheets c₀ (cubeOf N y) ∨ L' = L.refined M) {v' : Vertex} {a : Octant}
    {p : Plane} (hv : IsOver M v' (vertexNear N y) (octantOf N y))
    (hs : SameSector L.sheets (vertexNear N y) (octantOf N y)
      (overOctant M v' (octantOf N y) a)) :
    (IsExposed L'.sheets v' a p ↔ (M : ℤ) ∣ normalCoord p v' ∧
      IsExposed L.sheets (vertexNear N y) (overOctant M v' (octantOf N y) a) p) ∧
    (IsNegFace L'.sheets L'.neg v' a p ↔ (M : ℤ) ∣ normalCoord p v' ∧
      IsNegFace L.sheets L.neg (vertexNear N y) (overOctant M v' (octantOf N y) a) p) := by
  rcases hy with hy | rfl
  · have hout : ¬SameRegion L.sheets c₀
        (octantCube (vertexNear N y) (overOctant M v' (octantOf N y) a)) := fun h =>
      hy (h.trans hs.sameRegion.symm)
    exact ⟨hext.isExposed_over_iff hv hout, hext.isNegFace_over_iff hv hout⟩
  · have he : IsExposed (L.refined M).sheets v' a p ↔ (M : ℤ) ∣ normalCoord p v' ∧
        IsExposed L.sheets (vertexNear N y) (overOctant M v' (octantOf N y) a) p := by
      rw [Layout.refined_sheets hext.pos, hv.isExposed_subsheets_iff hext.pos]
    refine ⟨he, ?_⟩
    unfold IsNegFace
    rw [he, and_assoc]
    refine and_congr_right fun hp => and_congr_right fun hexp => ?_
    rw [(hext.keep _ hexp _ (hv.isSubsquare_octantFace hext.pos hp)).2.1, side_overOctant,
      if_pos hp]

/-- The sectors of a point in the two lattices. -/
theorem sameSector_octantOf_iff (hy : ¬SameRegion L.sheets c₀ (cubeOf N y) ∨ L' = L.refined M)
    (a : Octant) :
    SameSector L'.sheets (vertexNear (N * M) y) (octantOf (N * M) y) a ↔
      SameSector L.sheets (vertexNear N y) (octantOf N y)
        (overOctant M (vertexNear (N * M) y) (octantOf N y) a) := by
  rw [IsOver.sameSector_iff (v := vertexNear N y) (t := octantOf N y) (hac _) fun c q hs =>
    (exposed_and_neg_over_iff hext hy (isOver_vertexNear hext.pos y)
      (by rwa [overOctant_octantOf hext.pos] at hs)).1, overOctant_octantOf hext.pos]

include hκ hκM

/-- **The indicators of the sectors agree near a point outside the region.** -/
theorem sectorValue_refine (hy : ¬SameRegion L.sheets c₀ (cubeOf N y) ∨ L' = L.refined M) :
    sectorValue (N * M) (κ * M) L'.sheets (vertexNear (N * M) y) (octantOf (N * M) y) =ᶠ[𝓝 y]
      sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) := by
  have hM := hext.pos
  have hs : ∀ p : Plane, ∀ᶠ z in 𝓝 y, ¬(M : ℤ) ∣ normalCoord p (vertexNear (N * M) y) →
      sideWeight ((octantOf N y).side p)
        (pointCoord p (magnified N κ (vertexNear N y) z) - normalCoord p (vertexNear N y)) = 1 :=
    fun p => by
      by_cases hd : (M : ℤ) ∣ normalCoord p (vertexNear (N * M) y)
      · exact Eventually.of_forall fun _ h => absurd hd h
      · exact (sideWeight_eq_one hκ hκM hM hd).mono fun _ h _ => h
  filter_upwards [hs .xy, hs .xz, hs .yz] with z h₁ h₂ h₃
  have h : ∀ p : Plane, ¬(M : ℤ) ∣ normalCoord p (vertexNear (N * M) y) →
      sideWeight ((octantOf N y).side p)
        (pointCoord p (magnified N κ (vertexNear N y) z) - normalCoord p (vertexNear N y)) = 1 :=
    fun p => by cases p <;> assumption
  simp only [sectorValue, sectorFun,
    ← sum_octantWeight_over hM (isOver_vertexNear hM y) h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
  rw [mem_sector, sameSector_octantOf_iff hext hac hy]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sector]

/-- **Pure points agree outside the region.** -/
theorem isPureAt_refine_iff (hy : ¬SameRegion L.sheets c₀ (cubeOf N y) ∨ L' = L.refined M)
    (b : Bool) :
    IsPureAt (N * M) (κ * M) L' y b ↔ IsPureAt N κ L y b := by
  have hM := hext.pos
  have hv := isOver_vertexNear (N := N) hM y
  have hface := fun a (p : Plane) hs =>
    exposed_and_neg_over_iff hext hy (v' := vertexNear (N * M) y) (a := a) (p := p) hv hs
  have hone : ∀ p : Plane, ¬(M : ℤ) ∣ normalCoord p (vertexNear (N * M) y) →
      sideWeight ((octantOf N y).side p)
        (pointCoord p (magnified N κ (vertexNear N y) y) - normalCoord p (vertexNear N y)) = 1 :=
    fun p hd => (sideWeight_eq_one hκ hκM hM hd).self_of_nhds
  refine ⟨fun hp o p hs he ho ho' => ?_, fun hp a p hs he ha ha' => ?_⟩
  · rw [octantWeight_pos_iff] at ho ho'
    have hside : ∀ q, ¬(M : ℤ) ∣ normalCoord q (vertexNear (N * M) y) →
        ∀ {o : Octant}, (∀ r, 0 < sideWeight (o.side r)
          (pointCoord r (magnified N κ (vertexNear N y) y) - normalCoord r (vertexNear N y))) →
        o.side q = (octantOf N y).side q := fun q hd o ho => by
      by_contra hne
      have hpos := ho q
      have := sideWeight_add ((octantOf N y).side q)
        (pointCoord q (magnified N κ (vertexNear N y) y) - normalCoord q (vertexNear N y))
      rw [hone q hd,
        show (!(octantOf N y).side q) = o.side q by
          cases h₁ : o.side q <;> cases h₂ : (octantOf N y).side q <;> simp_all] at this
      linarith
    have hd : (M : ℤ) ∣ normalCoord p (vertexNear (N * M) y) := by
      by_contra hd
      have e := hside p hd ho'
      rw [Octant.side_flip_self, ← hside p hd ho] at e
      simp at e
    set a := overOctant M (vertexNear (N * M) y) (octantOf (N * M) y) o with ha
    have hao : overOctant M (vertexNear (N * M) y) (octantOf N y) a = o :=
      Octant.ext_side fun q => by
        rw [side_overOctant, ha, side_overOctant]
        split_ifs with hq
        · rfl
        · exact (hside q hq ho).symm
    have hpos : ∀ {o : Octant}, (∀ r, 0 < sideWeight (o.side r)
          (pointCoord r (magnified N κ (vertexNear N y) y) - normalCoord r (vertexNear N y))) →
        0 < octantWeight (vertexNear (N * M) y)
          (overOctant M (vertexNear (N * M) y) (octantOf (N * M) y) o)
          (magnified (N * M) (κ * M) (vertexNear (N * M) y) y) := fun {o} ho =>
      octantWeight_pos_iff.2 fun q => by
        rw [side_overOctant]
        split_ifs with hq
        · rw [magnified_sub_refine hM hv hq]
          exact ho q
        · have hκ' : 0 < κ * M := mul_pos hκ (by exact_mod_cast hM)
          rw [magnified_sub, side_octantOf]
          by_cases hle : (normalCoord q (vertexNear (N * M) y) : ℝ) ≤
              y (axisIndex q) * (N * M : ℕ)
          · simp only [hle, decide_true, sideWeight, if_true]
            exact lt_of_lt_of_le (by norm_num)
              (half_le_step (div_nonneg (sub_nonneg.2 hle) hκ'.le))
          · simp only [hle, decide_false, sideWeight, Bool.false_eq_true, if_false]
            linarith [step_le_half (div_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.2 (not_le.1 hle).le) hκ'.le)]
    have hfl : a.flip p = overOctant M (vertexNear (N * M) y) (octantOf (N * M) y) (o.flip p) :=
      (overOctant_flip hd o).symm
    have key := hp a p ((sameSector_octantOf_iff hext hac hy a).2 (hao.symm ▸ hs))
      ((hface a p (hao.symm ▸ hs)).1.2 ⟨hd, hao.symm ▸ he⟩)
      (hpos ho) (hfl ▸ hpos ho')
    rw [(hface a p (hao.symm ▸ hs)).2, hao] at key
    exact (and_iff_right hd).symm.trans key
  · rw [sameSector_octantOf_iff hext hac hy] at hs
    obtain ⟨hd, he⟩ := (hface a p hs).1.1 he
    rw [(hface a p hs).2, and_iff_right hd]
    have hpos : ∀ {a : Octant}, 0 < octantWeight (vertexNear (N * M) y) a
        (magnified (N * M) (κ * M) (vertexNear (N * M) y) y) →
        0 < octantWeight (vertexNear N y) (overOctant M (vertexNear (N * M) y) (octantOf N y) a)
          (magnified N κ (vertexNear N y) y) := fun {a} ha =>
      octantWeight_pos_iff.2 fun q => by
        rw [side_overOctant]
        split_ifs with hq
        · rw [← magnified_sub_refine hM hv hq]
          exact octantWeight_pos_iff.1 ha q
        · rw [hone q hq]
          exact one_pos
    exact hp _ p hs he (hpos ha) (overOctant_flip hd a ▸ hpos ha')

/-- **Weighted sums over the faces of the sectors agree near a point outside the region**, if the
weights of fine faces are those of the coarse ones. -/
theorem sum_faceWeight_refine (hy : ¬SameRegion L.sheets c₀ (cubeOf N y) ∨ L' = L.refined M)
    (g g' : Octant → Plane → ℝ)
    (hg : ∀ a p, SameSector L.sheets (vertexNear N y) (octantOf N y)
        (overOctant M (vertexNear (N * M) y) (octantOf N y) a) →
      IsExposed L'.sheets (vertexNear (N * M) y) a p →
      g' a p = g (overOctant M (vertexNear (N * M) y) (octantOf N y) a) p) :
    (fun z => ∑ f ∈ sectorFaces L'.sheets (vertexNear (N * M) y) (octantOf (N * M) y), g' f.1 f.2 *
        faceWeight (vertexNear (N * M) y) f.1 f.2
          (magnified (N * M) (κ * M) (vertexNear (N * M) y) z)) =ᶠ[𝓝 y]
      fun z => ∑ f ∈ sectorFaces L.sheets (vertexNear N y) (octantOf N y), g f.1 f.2 *
        faceWeight (vertexNear N y) f.1 f.2 (magnified N κ (vertexNear N y) z) := by
  classical
  have hM := hext.pos
  have hs : ∀ p : Plane, ∀ᶠ z in 𝓝 y, ¬(M : ℤ) ∣ normalCoord p (vertexNear (N * M) y) →
      sideWeight ((octantOf N y).side p)
        (pointCoord p (magnified N κ (vertexNear N y) z) - normalCoord p (vertexNear N y)) = 1 :=
    fun p => by
      by_cases hd : (M : ℤ) ∣ normalCoord p (vertexNear (N * M) y)
      · exact Eventually.of_forall fun _ h => absurd hd h
      · exact (sideWeight_eq_one hκ hκM hM hd).mono fun _ h _ => h
  filter_upwards [hs .xy, hs .xz, hs .yz] with z h₁ h₂ h₃
  have h : ∀ p : Plane, ¬(M : ℤ) ∣ normalCoord p (vertexNear (N * M) y) →
      sideWeight ((octantOf N y).side p)
        (pointCoord p (magnified N κ (vertexNear N y) z) - normalCoord p (vertexNear N y)) = 1 :=
    fun p => by cases p <;> assumption
  rw [sum_sectorFaces fun a r => g' a r *
      faceWeight (vertexNear (N * M) y) a r (magnified (N * M) (κ * M) (vertexNear (N * M) y) z),
    sum_sectorFaces fun a r => g a r *
      faceWeight (vertexNear N y) a r (magnified N κ (vertexNear N y) z)]
  refine Finset.sum_congr rfl fun r _ => Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    ((sum_faceWeight_over hM (isOver_vertexNear hM y) h (fun x r =>
      if (x, r) ∈ sectorFaces L.sheets (vertexNear N y) (octantOf N y) then g x r else 0) r).trans
      (Finset.sum_congr rfl fun x _ => by simp only [ite_mul, zero_mul]))
  simp only [mem_sectorFaces, sameSector_octantOf_iff hext hac hy a]
  by_cases hm : SameSector L.sheets (vertexNear N y) (octantOf N y)
      (overOctant M (vertexNear (N * M) y) (octantOf N y) a)
  · have hf := (exposed_and_neg_over_iff hext hy (a := a) (p := r)
      (isOver_vertexNear hM y) hm).1
    by_cases he : IsExposed L'.sheets (vertexNear (N * M) y) a r
    · rw [if_pos ⟨hm, he⟩, if_pos (hf.1 he).1, if_pos ⟨hm, (hf.1 he).2⟩, hg a r hm he]
    · rw [if_neg fun h => he h.2]
      by_cases hd : (M : ℤ) ∣ normalCoord r (vertexNear (N * M) y)
      · rw [if_pos hd, if_neg fun h => he (hf.2 ⟨hd, h.2⟩), zero_mul]
      · rw [if_neg hd, zero_mul]
  · rw [if_neg fun h => hm h.1]
    split_ifs with hd h'
    · exact absurd h'.1 hm
    all_goals rw [zero_mul]

/-- **The balance of the faces agrees outside the region.** -/
theorem balanceSlope_refine (hy : ¬SameRegion L.sheets c₀ (cubeOf N y) ∨ L' = L.refined M)
    (w : Space) : balanceSlope (N * M) (κ * M) L' y w = balanceSlope N κ L y w := by
  have hE := sum_faceWeight_refine hext hac hκ hκM hy (fun _ _ => 1) (fun _ _ => 1)
    fun _ _ _ _ => rfl
  simp only [one_mul] at hE
  have hT := sum_faceWeight_refine hext hac hκ hκM hy (faceUnit L.sheets L.neg (vertexNear N y))
    (faceUnit L'.sheets L'.neg (vertexNear (N * M) y)) fun a p hs he => by
      obtain ⟨h₁, h₂⟩ := exposed_and_neg_over_iff hext hy (a := a) (p := p)
        (isOver_vertexNear hext.pos y) hs
      classical
      rw [faceUnit, faceUnit]
      exact if_congr (h₂.trans (and_iff_right (h₁.1 he).1)) rfl rfl
  simp only [← signShare.eq_def, ← faceShare.eq_def] at hE hT
  rw [balanceSlope, balanceSlope, hE.eq_of_nhds, hE.fderiv_eq, hT.eq_of_nhds, hT.fderiv_eq]

omit hac in
/-- An overlap axis of a point in the coarse lattice is one in the fine lattice. -/
theorem isInOverlap_refine {p : Plane} (h : IsInOverlap N κ y p) :
    IsInOverlap (N * M) (κ * M) y p := by
  have hM := hext.pos
  by_cases hd : (M : ℤ) ∣ normalCoord p (vertexNear (N * M) y)
  · unfold IsInOverlap
    rwa [magnified_sub_refine hM (isOver_vertexNear hM y) hd]
  · have hq := quarter_lt_abs hκ hκM hM hd
    unfold IsInOverlap at h
    rw [magnified_sub, abs_lt] at h
    split_ifs at hq <;> linarith

/-- **The roundings agree outside the region.** -/
theorem roundedSide_refine (hc : ¬SameRegion L.sheets c₀ (coarseCube M c)) :
    roundedSide (N * M) (κ * M) L'.sheets c = roundedSide N κ L.sheets (coarseCube M c) := by
  suffices roundedPart (N * M) (κ * M) L'.sheets c = roundedPart N κ L.sheets (coarseCube M c) by
    rw [roundedSide, roundedSide, this]
  ext y
  simp only [roundedPart, Set.mem_ofPred_eq, hext.sameRegion_iff hc, coarseCube_cubeOf hext.pos]
  refine and_congr_right fun hs => ?_
  rw [(sectorValue_refine hext hac hκ hκM (.inl fun h => hc (h.trans hs.symm))).eq_of_nhds]

end Out

/-- The cube of a point of the frontier is in the region. -/
theorem not_sameRegion_cubeOf_of_mem_frontier (hκ : 0 < κ)
    (hc : ¬SameRegion L.sheets c₀ (coarseCube M c))
    (hy : Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets (coarseCube M c))) :
    ¬SameRegion L.sheets c₀ (cubeOf N y) := fun h => by
  have hy' : Canon.toSphereThree y ∈
      closure (Canon.toSphereThree '' roundedPart N κ L.sheets (coarseCube M c)) :=
    isClosed_closure.frontier_subset hy
  rw [← mem_preimage,
    ← Canon.isOpenEmbedding_toSphereThree.isInducing.closure_eq_preimage_closure_image] at hy'
  exact hc (h.trans (sameRegion_cubeOf_of_mem_closure hκ hy').symm)

/-- **A model outside the region of an extension stays one in the refined lattice.** -/
theorem IsModel.refine {P : Piece SphereThree} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hext : L.IsExtension L' M c₀) (hac : ∀ v, IsAcuteAt L.sheets v) (hκM : κ * M ≤ 1)
    (hc : ¬SameRegion L.sheets c₀ (coarseCube M c)) (h : IsModel N κ L (coarseCube M c) P e) :
    IsModel (N * M) (κ * M) L' c P e := by
  have hcube : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
      ¬SameRegion L.sheets c₀ (cubeOf N y) := fun x hx y hy =>
    not_sameRegion_cubeOf_of_mem_frontier h.pos hc
      (hy ▸ h.edge ▸ mem_image_of_mem e hx)
  refine
    { pos := mul_pos h.pos (by exact_mod_cast hext.pos)
      le_one := hκM
      side := h.side.trans (roundedSide_refine hext hac h.pos hκM hc).symm
      edge := h.edge.trans (by rw [roundedSide_refine hext hac h.pos hκM hc])
      sign_neg := fun x hx y hy hp => h.sign_neg x hx y hy
        ((isPureAt_refine_iff hext hac h.pos hκM (.inl (hcube x hx y hy)) true).1 hp)
      sign_pos := fun x hx y hy hp => h.sign_pos x hx y hy
        ((isPureAt_refine_iff hext hac h.pos hκM (.inl (hcube x hx y hy)) false).1 hp)
      transverse := fun x hx y hy hn hn' => ?_ }
  rw [isPureAt_refine_iff hext hac h.pos hκM (.inl (hcube x hx y hy))] at hn hn'
  obtain ⟨w, hw, hf, hg, hb⟩ := h.transverse x hx y hy hn hn'
  refine ⟨w, fun p hp => hw p fun ho => hp (isInOverlap_refine hext h.pos hκM ho), ?_, hg,
    by rwa [balanceSlope_refine hext hac h.pos hκM (.inl (hcube x hx y hy))]⟩
  rwa [(sectorValue_refine hext hac h.pos hκM (.inl (hcube x hx y hy))).fderiv_eq]

/-- The subdivided layout is an extension in every region. -/
theorem isExtension_refined (hM : 0 < M) : L.IsExtension (L.refined M) M c₀ where
  pos := hM
  keep s hs s' hsub := by
    have h : s' ∈ (L.refined M).squares := (Layout.mem_refined hM s').2 ⟨s, hs, hsub⟩
    exact ⟨h, (Layout.refined_keep hM hsub).1, (Layout.refined_keep hM hsub).2⟩
  new s' hs' hno := by
    obtain ⟨s, hs, hsub⟩ := (Layout.mem_refined hM s').1 hs'
    exact absurd hsub (hno s hs)

/-- **The rounding of a region in the subdivided layout.** -/
theorem roundedSide_refined (hM : 0 < M) (hac : ∀ v, IsAcuteAt L.sheets v) (hκ : 0 < κ)
    (hκM : κ * M ≤ 1) :
    roundedSide (N * M) (κ * M) (L.refined M).sheets c =
      roundedSide N κ L.sheets (coarseCube M c) := by
  suffices roundedPart (N * M) (κ * M) (L.refined M).sheets c =
      roundedPart N κ L.sheets (coarseCube M c) by
    rw [roundedSide, roundedSide, this]
  ext y
  simp only [roundedPart, Set.mem_ofPred_eq, Layout.sameRegion_refined_iff hM,
    coarseCube_cubeOf hM]
  refine and_congr_right fun _ => ?_
  rw [(sectorValue_refine (c₀ := c) (isExtension_refined hM) hac hκ hκM (.inr rfl)).eq_of_nhds]

/-- **A model stays one in the subdivided layout.** -/
theorem IsModel.refined {P : Piece SphereThree} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hM : 0 < M) (hac : ∀ v, IsAcuteAt L.sheets v) (hκM : κ * M ≤ 1)
    (h : IsModel N κ L (coarseCube M c) P e) :
    IsModel (N * M) (κ * M) (L.refined M) c P e := by
  have hext : L.IsExtension (L.refined M) M c := isExtension_refined hM
  have hside := roundedSide_refined (N := N) (c := c) hM hac h.pos hκM
  refine
    { pos := mul_pos h.pos (by exact_mod_cast hM)
      le_one := hκM
      side := h.side.trans hside.symm
      edge := h.edge.trans (by rw [hside])
      sign_neg := fun x hx y hy hp => h.sign_neg x hx y hy
        ((isPureAt_refine_iff hext hac h.pos hκM (.inr rfl) true).1 hp)
      sign_pos := fun x hx y hy hp => h.sign_pos x hx y hy
        ((isPureAt_refine_iff hext hac h.pos hκM (.inr rfl) false).1 hp)
      transverse := fun x hx y hy hn hn' => ?_ }
  rw [isPureAt_refine_iff hext hac h.pos hκM (.inr rfl)] at hn hn'
  obtain ⟨w, hw, hf, hg, hb⟩ := h.transverse x hx y hy hn hn'
  refine ⟨w, fun p hp => hw p fun ho => hp (isInOverlap_refine hext h.pos hκM ho), ?_, hg,
    by rwa [balanceSlope_refine hext hac h.pos hκM (.inr rfl)]⟩
  rwa [(sectorValue_refine hext hac h.pos hκM (.inr rfl)).fderiv_eq]

/-- **A product outside the region of an extension stays one in the refined lattice.** -/
theorem IsProductAt.refine (hext : L.IsExtension L' M c₀) (hac : ∀ v, IsAcuteAt L.sheets v)
    (hκ : 0 < κ) (hκM : κ * M ≤ 1) (hc : ¬SameRegion L.sheets c₀ (coarseCube M c))
    (h : IsProductAt N κ L (coarseCube M c)) : IsProductAt (N * M) (κ * M) L' c := by
  intro b
  obtain ⟨A, hA, hconn, hnear, hpure, hloops⟩ := h b
  have hpt : ∀ y, Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets (coarseCube M c)) →
      ∀ b, IsPureAt (N * M) (κ * M) L' y b ↔ IsPureAt N κ L y b := fun y hy b =>
    isPureAt_refine_iff hext hac hκ hκM (.inl (not_sameRegion_cubeOf_of_mem_frontier hκ hc hy)) b
  rw [roundedSide_refine hext hac hκ hκM hc]
  exact ⟨A, hA, hconn, fun y hy hp => hnear y hy ((hpt y (hA hy) _).1 hp),
    fun y hy hp => hpure y hy ((hpt y hy _).1 hp), hloops⟩

end FloerLinks.Lattice

end
