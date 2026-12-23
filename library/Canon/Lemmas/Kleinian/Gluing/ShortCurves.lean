/-
Surfaces of bounded area have boundedly many short curves.
-/
import Canon.Lemmas.Hyperbolic.ThinPart
import Canon.Lemmas.Kleinian.Gluing.ThickPart

/-!
# Boundedly many short curves

A torsion-free discrete group of isometries of the hyperbolic plane inherits the lemma of Margulis
from the group of isometries of hyperbolic space.  An element that moves some point little and is
not parabolic has, along the boundary of its thin part, a point that is thick and is moved little
by an element commuting with it; such points of non-commuting elements have orbits at a definite
distance.  So the elements of small displacement fall into boundedly many classes when the area is
bounded, the threshold being universal.

## Main results

* `Kleinian.Gluing.exists_margulis_plane`: the lemma of Margulis in the plane.
* `Kleinian.Gluing.exists_isThick_of_short`: a thick point at the edge of a collar.
* `Kleinian.Gluing.exists_short_classes`: boundedly many classes of short elements.
-/

open Matrix MeasureTheory Metric Set UpperHalfPlane Topology
open scoped ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The plane as the vertical plane over the real axis in hyperbolic space. -/
def planeToSpace (p : ℍ) : Hyperbolic.UpperHalfSpace :=
  Hyperbolic.UpperHalfSpace.mk (p.re : ℂ) p.im p.im_pos

/-- The horizontal coordinate of an embedded point. -/
theorem planeToSpace_z (p : ℍ) : (planeToSpace p).z = (p.re : ℂ) := rfl

/-- The height of an embedded point. -/
theorem planeToSpace_t (p : ℍ) : (planeToSpace p).t = p.im := rfl

/-- The embedding of the plane keeps distances. -/
theorem dist_planeToSpace (p q : ℍ) : dist (planeToSpace p) (planeToSpace q) = dist p q := by
  show Hyperbolic.UpperHalfSpace.hyperbolicDist _ _ = _
  rw [Hyperbolic.UpperHalfSpace.hyperbolicDist, UpperHalfPlane.dist_eq]
  simp only [planeToSpace_z, planeToSpace_t]
  congr 3
  rw [Complex.dist_eq, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]
  ring

/-- Real matrices as complex matrices. -/
abbrev complexify : SL(2, ℝ) →* SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ)

/-- The embedding of the plane is equivariant. -/
theorem smul_planeToSpace (g : SL(2, ℝ)) (p : ℍ) :
    complexify g • planeToSpace p = planeToSpace (g • p) := by
  have hf : ∀ i j, complexify g i j = (g i j : ℂ) := fun i j => rfl
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe; rwa [det_fin_two] at h
  have hcoe : ((g • p : ℍ) : ℂ) = ((g 0 0 : ℂ) * p + g 0 1) / ((g 1 0 : ℂ) * p + g 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
  · show (complexify g • planeToSpace p).z = ((g • p).re : ℂ)
    rw [Hyperbolic.smul_z_eq, ← UpperHalfPlane.coe_re, hcoe]
    simp only [planeToSpace_z, planeToSpace_t, hf]
    refine Complex.ext ?_ ?_
    · simp [Complex.div_re, Complex.normSq_apply, pow_two]
      ring
    · simp [Complex.div_im, Complex.normSq_apply, pow_two]
  · show (complexify g • planeToSpace p).t = (g • p).im
    rw [Hyperbolic.smul_t_eq, ← UpperHalfPlane.coe_im, hcoe, Complex.div_im]
    simp only [planeToSpace_z, planeToSpace_t, hf, Complex.normSq_apply]
    simp [pow_two]
    rw [← sub_div]
    congr 1
    · linear_combination (-p.im) * hdet
    · ring

/-- The complexification of a discrete group is discrete. -/
theorem discreteTopology_map_complexify (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] :
    DiscreteTopology (Γ.map complexify) := by
  have hre : Continuous fun x : Γ.map complexify => fun i j => ((x : SL(2, ℂ)) i j).re :=
    continuous_pi fun i => continuous_pi fun j => Complex.continuous_re.comp
      ((continuous_induced_dom.comp continuous_subtype_val).matrix_elem i j)
  have hmem : ∀ x : Γ.map complexify, ∃ y : Γ, complexify y = x := fun x => by
    obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.1 x.2
    exact ⟨⟨y, hy⟩, hxy⟩
  choose y hy using hmem
  have hyc : Continuous y := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    refine hre.congr fun x => funext fun i => funext fun j => ?_
    simp only [← hy x]
    rfl
  exact DiscreteTopology.of_continuous_injective hyc fun a b hab =>
    Subtype.ext (by rw [← hy a, ← hy b, hab])

/-- Complexification is injective. -/
theorem complexify_injective : Function.Injective complexify := fun _ _ e =>
  Subtype.ext (Matrix.ext fun i j =>
    Complex.ofReal_injective (congrArg (fun x : SL(2, ℂ) => x i j) e))

/-- Complexification reflects commuting. -/
theorem commute_of_commute_complexify {g h : SL(2, ℝ)}
    (hc : Commute (complexify g) (complexify h)) : Commute g h :=
  complexify_injective (by rw [map_mul, map_mul]; exact hc)

/-- The complexification of a torsion-free group is torsion-free. -/
theorem torsionFree_map_complexify {Γ : Subgroup SL(2, ℝ)}
    (htf : ∀ g ∈ Γ, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) :
    ∀ g ∈ Γ.map complexify, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 := by
  rintro _ ⟨g, hg, rfl⟩ k hk h
  rw [htf g hg k hk (complexify_injective (by rw [map_pow, h, map_one])), map_one]

/-- Commuting is transitive among the nontrivial elements of a torsion-free group. -/
theorem commute_trans_plane {Γ : Subgroup SL(2, ℝ)}
    (htf : ∀ g ∈ Γ, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) {f g h : SL(2, ℝ)} (hg : g ∈ Γ)
    (hg1 : g ≠ 1) (hfg : Commute f g) (hgh : Commute g h) : Commute f h :=
  commute_of_commute_complexify (Hyperbolic.commute_of_commute_of_ne
    (fun e => hg1 (complexify_injective (e.trans (map_one _).symm)))
    (fun e => hg1 (complexify_injective ((torsionFree_map_complexify htf _
      (Subgroup.mem_map_of_mem _ hg) 2 two_pos (by rw [e, neg_one_sq])).trans (map_one _).symm)))
    (hfg.symm.map complexify) (hgh.map complexify))

/-- **The lemma of Margulis in the plane**: for each `R` there is `ε > 0` such that in a discrete
torsion-free group an element moving a point by at most `ε` commutes with the elements moving it
by at most `R`. -/
theorem exists_margulis_plane (R : ℝ) :
    ∃ ε > 0, ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ],
      (∀ g ∈ Γ, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) →
      ∀ g ∈ Γ, ∀ h ∈ Γ, ∀ p : ℍ, dist p (g • p) ≤ ε → dist p (h • p) ≤ R → Commute g h := by
  obtain ⟨ε, hε, H⟩ := Hyperbolic.exists_margulis_collar R
  refine ⟨ε, hε, fun Γ _ htf g hg h hh p hgp hhp => commute_of_commute_complexify ?_⟩
  have := discreteTopology_map_complexify Γ
  exact H (Γ.map complexify)
    (fun g hg k hk h => .inl (torsionFree_map_complexify htf g hg k hk h)) _ (Subgroup.mem_map_of_mem _ hg) _
    (Subgroup.mem_map_of_mem _ hh) (planeToSpace p)
    (by rwa [smul_planeToSpace, dist_planeToSpace]) (by rwa [smul_planeToSpace, dist_planeToSpace])

/-- A matrix commuting with one that is not `±1` and has `tr² ≠ 4` has its quadratic of fixed
points proportional. -/
theorem exists_fixQuadratic_eq_smul {g s : SL(2, ℝ)} (hs : (s 0 0 + s 1 1) ^ 2 ≠ 4)
    (hc : Commute g s) : ∃ β : ℝ, (β = 0 → g = 1 ∨ g = -1) ∧
      ∀ z : ℂ, fixQuadratic g z = (β : ℂ) * fixQuadratic s z := by
  have hdet : s 0 0 * s 1 1 - s 0 1 * s 1 0 = 1 := by
    have h := s.det_coe; rwa [det_fin_two] at h
  have hgdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe; rwa [det_fin_two] at h
  have e := fun i j => congrArg (fun M : SL(2, ℝ) => M i j) hc.eq
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  set D := (s 1 1 - s 0 0) ^ 2 + 4 * (s 0 1 * s 1 0) with hD
  have hD0 : D ≠ 0 := fun h => hs (by rw [hD] at h; linear_combination h + 4 * hdet)
  set β := ((s 1 1 - s 0 0) * (g 1 1 - g 0 0) + 4 * (g 0 1 * s 1 0)) / D with hβ
  have hb : g 0 1 = β * s 0 1 := by
    rw [hβ, div_mul_eq_mul_div, eq_div_iff hD0, hD]
    linear_combination (s 1 1 - s 0 0) * e01
  have hd : g 1 1 - g 0 0 = β * (s 1 1 - s 0 0) := by
    rw [hβ, div_mul_eq_mul_div, eq_div_iff hD0, hD]
    linear_combination (-4 * s 1 0) * e01
  have hc' : g 1 0 = β * s 1 0 := by
    rw [hβ, div_mul_eq_mul_div, eq_div_iff hD0, hD]
    linear_combination (-(s 1 1 - s 0 0)) * e10 - (4 * s 1 0) * e00
  refine ⟨β, fun h0 => ?_, fun z => ?_⟩
  · rw [h0, zero_mul] at hb hd hc'
    have had : g 1 1 = g 0 0 := by linarith
    rw [hb, hc', had, mul_zero, sub_zero] at hgdet
    rcases mul_self_eq_one_iff.1 hgdet with h | h
    · refine Or.inl (Subtype.ext (Matrix.ext fun i j => ?_))
      fin_cases i <;> fin_cases j <;> simp [hb, hc', had, h]
    · refine Or.inr (Subtype.ext (Matrix.ext fun i j => ?_))
      fin_cases i <;> fin_cases j <;> simp [hb, hc', had, h]
  · simp only [fixQuadratic]
    rw [hb, hc', ← Complex.ofReal_sub, hd]
    push_cast
    ring

/-- The quadratic of fixed points, against the height, is unbounded unless `tr² = 4`. -/
theorem exists_le_norm_fixQuadratic {s : SL(2, ℝ)} (hs : (s 0 0 + s 1 1) ^ 2 ≠ 4) (M : ℝ) :
    ∃ z : ℍ, M ≤ ‖fixQuadratic s z‖ / (2 * z.im) := by
  rcases eq_or_ne (s 1 0) 0 with hc | hc
  · have hdet : s 0 0 * s 1 1 - s 0 1 * s 1 0 = 1 := by
      have h := s.det_coe; rwa [det_fin_two] at h
    have hd : s 1 1 - s 0 0 ≠ 0 := fun h => hs (by
      rw [hc, mul_zero, sub_zero, sub_eq_zero.1 h] at hdet
      rw [sub_eq_zero.1 h]; linear_combination 4 * hdet)
    refine ⟨⟨⟨(s 0 1 + 2 * M) / (s 1 1 - s 0 0), 1⟩, one_pos⟩, ?_⟩
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [fixQuadratic, hc]
    field_simp
    linarith
  · obtain ⟨y, hy1, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ 2 * |M| + |s 0 1| ≤ |s 1 0| * y := by
      have h0 : 0 < |s 1 0| := abs_pos.2 hc
      refine ⟨max 1 ((2 * |M| + |s 0 1|) / |s 1 0|), le_max_left _ _, ?_⟩
      exact (div_le_iff₀' h0).1 (le_max_right _ _)
    have hy0 : 0 < y := lt_of_lt_of_le one_pos hy1
    refine ⟨⟨⟨0, y⟩, hy0⟩, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp [fixQuadratic]
    have h1 : 2 * |M| * y + |s 0 1| * y ≤ |s 1 0| * (y * y) := by
      have := mul_le_mul_of_nonneg_right hy hy0.le
      linarith
    have h2 : |s 0 1| ≤ |s 0 1| * y := le_mul_of_one_le_right (abs_nonneg _) hy1
    have h3 : M * (2 * y) ≤ |M| * (2 * y) := by gcongr; exact le_abs_self M
    have h4 := abs_sub_abs_le_abs_sub (s 1 0 * (y * y)) (-s 0 1)
    rw [abs_mul, abs_of_pos (mul_pos hy0 hy0), abs_neg] at h4
    rw [← neg_add, abs_neg]
    rw [sub_neg_eq_add] at h4
    linarith

/-- The elements commuting with one of `tr² ≠ 4` all move some point at least a given amount. -/
theorem exists_forall_le_dist_of_commute {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
    (hneg : (-1 : SL(2, ℝ)) ∉ Γ) {s : SL(2, ℝ)} (hs : (s 0 0 + s 1 1) ^ 2 ≠ 4) (ε : ℝ) :
    ∃ q : ℍ, ∀ g ∈ Γ, g ≠ 1 → Commute g s → ε ≤ dist q (g • q) := by
  classical
  obtain ⟨z₀, hz₀⟩ := exists_le_norm_fixQuadratic hs 1
  set Q₀ := ‖fixQuadratic s z₀‖ / (2 * z₀.im)
  have hfin := finite_setOf_dist_le Γ z₀ (2 * Real.arsinh Q₀)
  choose β hβ hq using fun g : {g : SL(2, ℝ) // Commute g s} =>
    exists_fixQuadratic_eq_smul hs g.2
  let b : SL(2, ℝ) → ℝ := fun g => if h : Commute g s then |β ⟨g, h⟩| else 1
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ g ∈ Γ, g ≠ 1 → Commute g s → m ≤ b g := by
    set T := hfin.toFinset.filter fun g => g ≠ 1 ∧ Commute g s
    refine ⟨(insert (1 : ℝ) (T.image b)).min' (Finset.insert_nonempty _ _), ?_, fun g hg hg1 hc => ?_⟩
    · refine (Finset.lt_min'_iff _ _).2 fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact one_pos
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq] at hg
      simp only [b, dif_pos hg.2.2]
      refine abs_pos.2 fun h0 => ?_
      rcases hβ ⟨g, hg.2.2⟩ h0 with h | h
      · exact hg.2.1 h
      · exact hneg ((show g = -1 from h) ▸ hg.1.1)
    · by_cases hb1 : 1 ≤ b g
      · exact le_trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) hb1
      refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))
      simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
      refine ⟨⟨hg, ?_⟩, hg1, hc⟩
      have h : Real.sinh (dist z₀ (g • z₀) / 2) ≤ Q₀ := by
        rw [sinh_half_dist_smul_eq, hq ⟨g, hc⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_div_assoc]
        refine mul_le_of_le_one_left (le_trans zero_le_one hz₀) ?_
        simp only [b, dif_pos hc, not_le] at hb1
        exact hb1.le
      have h2 := Real.arsinh_le_arsinh.2 h
      rw [Real.arsinh_sinh] at h2
      linarith
  obtain ⟨q, hQ⟩ := exists_le_norm_fixQuadratic hs (Real.sinh (ε / 2) / m)
  refine ⟨q, fun g hg hg1 hc => ?_⟩
  have h : Real.sinh (ε / 2) ≤ Real.sinh (dist q (g • q) / 2) := by
    rw [sinh_half_dist_smul_eq, hq ⟨g, hc⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_div_assoc]
    rw [div_le_iff₀ hm0, mul_comm] at hQ
    refine hQ.trans (mul_le_mul_of_nonneg_right ?_ (by have := q.im_pos; positivity))
    exact (hm g hg hg1 hc).trans_eq (by simp only [b, dif_pos hc])
  linarith [Real.sinh_le_sinh.1 h]

/-- **A thick point at the edge of a collar.**  A short element that is not parabolic has a thick
point which an element commuting with it moves little. -/
theorem exists_isThick_of_short {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
    (hneg : (-1 : SL(2, ℝ)) ∉ Γ) {ε : ℝ}
    (htrans : ∀ f : SL(2, ℝ), ∀ g ∈ Γ, g ≠ 1 → ∀ h, Commute f g → Commute g h → Commute f h)
    (hmar : ∀ g ∈ Γ, ∀ h ∈ Γ, ∀ p : ℍ, dist p (g • p) ≤ ε → dist p (h • p) ≤ ε → Commute g h)
    {s : SL(2, ℝ)} (hs : s ∈ Γ) (hs1 : s ≠ 1) (hst : (s 0 0 + s 1 1) ^ 2 ≠ 4)
    (hshort : ∃ z : ℍ, dist z (s • z) < ε) :
    ∃ p : ℍ, (∀ g ∈ Γ, g ≠ 1 → ε ≤ dist p (g • p)) ∧
      ∃ k ∈ Γ, k ≠ 1 ∧ Commute k s ∧ dist p (k • p) ≤ ε := by
  classical
  set W : Set ℍ := ⋃ g ∈ {g | g ∈ Γ ∧ g ≠ 1 ∧ Commute g s}, {p | dist p (g • p) < ε}
  have hWo : IsOpen W := isOpen_biUnion fun g _ =>
    isOpen_lt (continuous_id.dist (continuous_const_smul g)) continuous_const
  obtain ⟨z, hz⟩ := hshort
  have hWne : W.Nonempty := ⟨z, mem_iUnion₂.2 ⟨s, ⟨hs, hs1, Commute.refl s⟩, hz⟩⟩
  obtain ⟨q, hq⟩ := exists_forall_le_dist_of_commute hneg hst ε
  have hWu : W ≠ univ := fun h => by
    obtain ⟨g, ⟨hg, hg1, hgc⟩, hlt⟩ := mem_iUnion₂.1 (h.symm.subset (mem_univ q))
    exact absurd (hq g hg hg1 hgc) (not_le.2 hlt)
  obtain ⟨p, hp⟩ : (frontier W).Nonempty := nonempty_frontier_iff.2 ⟨hWne, hWu⟩
  rw [hWo.frontier_eq] at hp
  have hpW : ∀ g ∈ Γ, g ≠ 1 → Commute g s → ε ≤ dist p (g • p) := fun g hg hg1 hc =>
    not_lt.1 fun h => hp.2 (mem_iUnion₂.2 ⟨g, ⟨hg, hg1, hc⟩, h⟩)
  obtain ⟨k, hk, hk1, hkc, hkp⟩ : ∃ k ∈ Γ, k ≠ 1 ∧ Commute k s ∧ dist p (k • p) ≤ ε := by
    by_contra hno
    simp only [not_exists, not_and, not_le] at hno
    set T := (finite_setOf_dist_le Γ p (ε + 2)).toFinset.filter fun g => g ≠ 1 ∧ Commute g s
    have hopen : IsOpen (ball p 1 ∩ ⋂ g ∈ T, {x | ε < dist x (g • x)}) :=
      isOpen_ball.inter (isOpen_biInter_finset fun g _ =>
        isOpen_lt continuous_const (continuous_id.dist (continuous_const_smul g)))
    have hmem : p ∈ ball p 1 ∩ ⋂ g ∈ T, {x | ε < dist x (g • x)} := by
      refine ⟨mem_ball_self one_pos, mem_iInter₂.2 fun g hg => ?_⟩
      simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq] at hg
      exact hno g hg.1.1 hg.2.1 hg.2.2
    obtain ⟨x, ⟨hx1, hx2⟩, hxW⟩ := mem_closure_iff.1 hp.1 _ hopen hmem
    obtain ⟨g, ⟨hg, hg1, hgc⟩, hlt⟩ := mem_iUnion₂.1 hxW
    by_cases hgT : g ∈ T
    · exact lt_asymm (show dist x (g • x) < ε from hlt) (mem_iInter₂.1 hx2 g hgT)
    · refine hgT ?_
      simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
      refine ⟨⟨hg, ?_⟩, hg1, hgc⟩
      have h1 := dist_triangle4 p x (g • x) (g • p)
      rw [dist_smul] at h1
      linarith [mem_ball.1 hx1, dist_comm p x, (show dist x (g • x) < ε from hlt)]
  refine ⟨p, fun g hg hg1 => not_lt.1 fun hlt => ?_, k, hk, hk1, hkc, hkp⟩
  exact absurd (hpW g hg hg1 (htrans g k hk hk1 s (hmar g hg k hk p hlt.le hkp) hkc))
    (not_le.2 hlt)

/-- **Boundedly many short classes.**  There is a universal threshold below which, on a surface of
area at most `A`, at most `N` elements suffice to commute with a conjugate of every short element
that is not parabolic. -/
theorem exists_short_classes :
    ∃ ε₀ > (0 : ℝ), ∀ A : ℝ≥0∞, A ≠ ∞ → ∃ N : ℕ,
      ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ],
      (∀ g ∈ Γ, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) →
      ∀ F : Set ℍ, IsFundamentalDomain Γ F (volume : Measure ℍ) → volume F ≤ A →
      ∃ S : Finset SL(2, ℝ), S.card ≤ N ∧ (∀ s ∈ S, s ∈ Γ ∧ s ≠ 1) ∧
        ∀ g ∈ Γ, g ≠ 1 → (g 0 0 + g 1 1) ^ 2 ≠ 4 → (∃ z : ℍ, dist z (g • z) < ε₀) →
          ∃ s ∈ S, ∃ h ∈ Γ, Commute (h * g * h⁻¹) s := by
  classical
  obtain ⟨ε', hε', hmar⟩ := exists_margulis_plane 1
  set ε := min ε' (1 / 4)
  have hε : 0 < ε := lt_min hε' (by norm_num)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  refine ⟨ε, hε, fun A hA => ?_⟩
  set v := volume (ball UpperHalfPlane.I (ε / 2))
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (volume_ball_pos UpperHalfPlane.I (half_pos hε)).ne' hA
  refine ⟨N, fun Γ _ htf F hF hFA => ?_⟩
  have hneg : (-1 : SL(2, ℝ)) ∉ Γ := fun h => by
    have h2 := htf _ h 2 two_pos (by simp)
    have := congrArg (fun M : SL(2, ℝ) => M 0 0) h2
    simp at this
    norm_num at this
  have htrans : ∀ f : SL(2, ℝ), ∀ g ∈ Γ, g ≠ 1 → ∀ h, Commute f g → Commute g h → Commute f h :=
    fun f g hg hg1 h => commute_trans_plane htf hg hg1
  have hm : ∀ g ∈ Γ, ∀ h ∈ Γ, ∀ p : ℍ, dist p (g • p) ≤ ε → dist p (h • p) ≤ 1 → Commute g h :=
    fun g hg h hh p hgp hhp => hmar Γ htf g hg h hh p (hgp.trans (min_le_left _ _)) hhp
  let short : SL(2, ℝ) → Prop := fun g =>
    g ∈ Γ ∧ g ≠ 1 ∧ (g 0 0 + g 1 1) ^ 2 ≠ 4 ∧ ∃ z : ℍ, dist z (g • z) < ε
  let P : Finset SL(2, ℝ) → Prop := fun S => (∀ s ∈ S, short s) ∧
    ∀ s ∈ S, ∀ t ∈ S, ∀ h ∈ Γ, Commute (h * s * h⁻¹) t → s = t
  have hbound : ∀ S, P S → S.card ≤ N := by
    intro S ⟨hS, hsep⟩
    choose p hp k hk hk1 hkc hkp using fun s : S => exists_isThick_of_short hneg htrans
      (fun g hg h hh q hgq hhq => hm g hg h hh q hgq (hhq.trans (by linarith)))
      (hS s s.2).1 (hS s s.2).2.1 (hS s s.2).2.2.1 (hS s s.2).2.2.2
    have key : ∀ s t : S, ∀ g ∈ Γ, dist (p t) (g • p s) < ε → s = t := by
      intro s t g hg hd
      have hk' : g * k s * g⁻¹ ∈ Γ := mul_mem (mul_mem hg (hk s)) (inv_mem hg)
      have hk'1 : g * k s * g⁻¹ ≠ 1 := fun h => hk1 s (by
        rwa [mul_inv_eq_one, mul_eq_left] at h)
      have hmove : dist (p t) ((g * k s * g⁻¹) • p t) ≤ 1 := by
        have h1 := dist_triangle4 (p t) (g • p s) ((g * k s * g⁻¹) • g • p s)
          ((g * k s * g⁻¹) • p t)
        rw [dist_smul (g * k s * g⁻¹) (g • p s), dist_comm (g • p s) (p t)] at h1
        rw [← mul_smul (g * k s * g⁻¹) g, inv_mul_cancel_right, mul_smul g (k s) (p s), dist_smul g (p s) _] at h1
        linarith [hkp s]
      have hc := hm _ (hk t) _ hk' (p t) (hkp t) hmove
      have hst : Commute (t : SL(2, ℝ)) (g * k s * g⁻¹) :=
        htrans _ _ (hk t) (hk1 t) _ (hkc t).symm hc
      have hconj : Commute (g * k s * g⁻¹) (g * (s : SL(2, ℝ)) * g⁻¹) := by
        simpa using (hkc s).map (MulAut.conj g).toMonoidHom
      exact Subtype.ext (hsep s s.2 t t.2 g hg (htrans _ _ hk' hk'1 _ hst hconj).symm)
    have hinj : Function.Injective p := fun s t h =>
      key s t 1 Γ.one_mem (by rw [one_smul, h, dist_self]; exact hε)
    have := countable_subgroup_of_discrete Γ
    have : IsIsometricSMul Γ ℍ := ⟨fun g => isometry_smul ℍ (g : SL(2, ℝ))⟩
    have hle := card_mul_volume_ball_le hF (S := (Finset.univ.image p)) (δ := ε)
      (fun a ha g hg1 => by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ha
        exact hp s g g.2 fun h => hg1 (Subtype.ext h))
      (fun a ha b hb hab g => by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hb
        by_contra hlt
        exact hab (congrArg p (key t s g g.2 (not_le.1 hlt)).symm)) UpperHalfPlane.I
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hle
    by_contra hlt
    have h1 : (N : ℝ≥0∞) ≤ S.card := by exact_mod_cast (not_le.1 hlt).le
    exact absurd (hN.trans_le ((mul_le_mul_left h1 v).trans (hle.trans hFA))) (lt_irrefl A)
  let Q : ℕ → Prop := fun n => ∃ S, P S ∧ S.card = n
  obtain ⟨S, hS, hcard⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le N)
    ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  refine ⟨S, hbound S hS, fun s hs => ⟨(hS.1 s hs).1, (hS.1 s hs).2.1⟩,
    fun g hg hg1 hgt hgz => ?_⟩
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hgS : g ∉ S := fun h => hno g h 1 Γ.one_mem (by simp)
  have hP : P (insert g S) := by
    refine ⟨Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨hg, hg1, hgt, hgz⟩, hS.1⟩,
      fun s hs t ht h hh hc => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs' <;> rcases Finset.mem_insert.1 ht with rfl | ht'
    · rfl
    · exact absurd hc (hno t ht' h hh)
    · refine absurd ?_ (hno s hs' h⁻¹ (inv_mem hh))
      rw [inv_inv]
      simpa [mul_assoc] using (hc.map (MulAut.conj h⁻¹).toMonoidHom).symm
    · exact hS.2 s hs' t ht' h hh hc
  have := Nat.le_findGreatest (P := Q) (hbound _ hP) ⟨_, hP, rfl⟩
  rw [Finset.card_insert_of_notMem hgS] at this
  omega

end Kleinian.Gluing
