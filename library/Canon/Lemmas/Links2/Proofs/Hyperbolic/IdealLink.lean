import Canon.Lemmas.Checks.BonahonLiu.IdealTriangle
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Links2.Proofs.Hyperbolic.ConvexHull
import Canon.Published2.Hyperbolic.IdealLink

/-!
# Links of ideal vertices

`UpperHalfSpace.linkOfIdealVertex` is the link of a region of hyperbolic 3-space at a point `v` at
infinity, in which a ray into `v` is recorded by the other end point of its geodesic.  The official
link has the geodesics themselves.  The geodesic with the ends `v` and `w` is the convex hull of
`v` and `w`, and this gives a bijection between the two links.

* `bijOn_linkOfIdealVertex`: the links agree.
-/

noncomputable section

open Filter Matrix Topology
open Published2.HermitianModel (toHermitian)
open UpperHalfSpace (linkOfIdealVertex)
open scoped MatrixGroups OnePoint

namespace Published2.Links.IdealLink

open _root_.Hyperbolic (idealNhds tendsto_smul_idealNhds idealPointMatrix)
open _root_.Matrix.SpecialLinearGroup (toGL)
open HyperbolicHull (toPair toHermitian_toPair idealPointMatrix_eq)

/-- The image under `g` of the point of height `t` over `0` has a matrix that is a combination of
those of the points `g • ∞` and `g • 0` at infinity, with coefficients proportional to `t` and
`1 / t`.  There are no other such combinations. -/
theorem exists_toHermitian_smul_eq_iff (g : SL(2, ℂ)) : ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
    ∀ (p : Hyperbolic.UpperHalfSpace) (a b : ℝ),
      toHermitian (g • p) = a • idealPointMatrix (toGL g • ∞) +
          b • idealPointMatrix (toGL g • ((0 : ℂ) : OnePoint ℂ)) ↔
        p.z = 0 ∧ a = r * p.t ∧ b = s / p.t := by
  obtain ⟨r, hr, h1⟩ := Hyperbolic.exists_smul_idealPointMatrix g ∞
  obtain ⟨s, hs, h2⟩ := Hyperbolic.exists_smul_idealPointMatrix g ((0 : ℂ) : OnePoint ℂ)
  refine ⟨r, s, hr, hs, fun p a b => ?_⟩
  have h3 : ∀ q, Hyperbolic.HalfSpaceAux.herm q.z q.t = toHermitian q := fun q => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Hyperbolic.HalfSpaceAux.herm, toHermitian, div_eq_inv_mul]
  have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
  have h4 : a • idealPointMatrix (toGL g • ∞) +
      b • idealPointMatrix (toGL g • ((0 : ℂ) : OnePoint ℂ)) = (g : Matrix (Fin 2) (Fin 2) ℂ) *
        !![((a / r : ℝ) : ℂ), 0; 0, ((b / s : ℝ) : ℂ)] *
          (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
    have h5 : !![((a / r : ℝ) : ℂ), 0; 0, ((b / s : ℝ) : ℂ)] =
        (a / r) • idealPointMatrix ∞ + (b / s) • idealPointMatrix ((0 : ℂ) : OnePoint ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Hyperbolic.idealPointMatrix_infty, Hyperbolic.idealPointMatrix_coe]
    rw [h5, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      h1, h2, smul_smul, smul_smul, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hs.ne']
  have hg : IsUnit (g : Matrix (Fin 2) (Fin 2) ℂ) := (toGL g).isUnit
  have hg' : IsUnit (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := hg.star
  rw [h4, ← h3, Hyperbolic.herm_smul_point, hg'.mul_left_inj, hg.mul_right_inj]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    have hz : p.z = 0 := by simpa [Hyperbolic.HalfSpaceAux.herm, ht] using h01
    simp only [Hyperbolic.HalfSpaceAux.herm, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, hz, map_zero, zero_add] at h00 h11
    norm_cast at h00 h11
    have ht' := p.t_pos.ne'
    field_simp at h00 h11
    exact ⟨hz, by linarith, by field_simp; linarith⟩
  · rintro ⟨hz, rfl, rfl⟩
    have h5 : s / p.t / s = p.t⁻¹ := by field_simp
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Hyperbolic.HalfSpaceAux.herm, hz, hr.ne', h5, sq]

/-- The neighbourhoods of a point at infinity are carried to those of its image. -/
theorem map_smul_idealNhds (g : SL(2, ℂ)) (v : OnePoint ℂ) :
    map (g • ·) (idealNhds v) = idealNhds (toGL g • v) := by
  refine le_antisymm (tendsto_smul_idealNhds g v) ?_
  have h := tendsto_smul_idealNhds g⁻¹ (toGL g • v)
  rw [map_inv, inv_smul_smul] at h
  have h1 := map_mono (m := (g • · : Hyperbolic.UpperHalfSpace → _)) h
  rw [Filter.map_map] at h1
  simpa [Function.comp_def] using h1

/-- The geodesic with the ends `g • ∞` and `g • 0`. -/
theorem smul_mem_hull_iff (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    g • p ∈ Hyperbolic.hull {.inr (toGL g • ∞), .inr (toGL g • ((0 : ℂ) : OnePoint ℂ))} ↔
      p.z = 0 := by
  obtain ⟨r, s, hr, hs, h⟩ := exists_toHermitian_smul_eq_iff g
  simp only [Hyperbolic.hull, Set.mem_ofPred_eq, Set.image_pair, Sum.elim_inr, PointedCone.hull,
    Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, hab⟩
    exact ((h p a b).1 hab.symm).1
  · intro hz
    have ht := p.t_pos
    exact ⟨⟨r * p.t, by positivity⟩, ⟨s / p.t, by positivity⟩, ((h p _ _).2 ⟨hz, rfl, rfl⟩).symm⟩

/-- Two distinct points at infinity are the images of `∞` and `0`. -/
theorem exists_smul_eq {v w : OnePoint ℂ} (h : v ≠ w) :
    ∃ g : SL(2, ℂ), toGL g • ∞ = v ∧ toGL g • ((0 : ℂ) : OnePoint ℂ) = w := by
  obtain ⟨u, hu⟩ := (Set.toFinite {v, w}).exists_notMem
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
  obtain ⟨g, h1, h2, -⟩ := Checks.BonahonLiu.exists_smul_eq h (Ne.symm hu.2) (Ne.symm hu.1)
  exact ⟨g, h1, h2⟩

/-- A geodesic runs only into its two ends. -/
theorem eq_or_eq_of_frequently {u v w : OnePoint ℂ} (hvw : v ≠ w)
    (h : ∃ᶠ p in idealNhds u, p ∈ Hyperbolic.hull {.inr v, .inr w}) : u = v ∨ u = w := by
  obtain ⟨g, rfl, rfl⟩ := exists_smul_eq hvw
  obtain ⟨u, rfl⟩ := MulAction.surjective (toGL g) u
  rw [← map_smul_idealNhds, frequently_map] at h
  simp only [smul_mem_hull_iff, (MulAction.injective (toGL g)).eq_iff] at h ⊢
  induction u using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe b =>
    refine Or.inr (congrArg _ (not_not.1 fun hb => h ?_))
    have h1 := Hyperbolic.tendsto_idealNhds_coe_iff.1 (tendsto_id (x := idealNhds (b : OnePoint ℂ)))
    exact ((continuous_fst.tendsto _).comp h1).eventually_ne hb

/-- The isometry `g` carries the vertical half-line over `0` to the geodesic with the ends `g • ∞`
and `g • 0`. -/
theorem hull_eq_image (g : SL(2, ℂ)) :
    Hyperbolic.hull {.inr (toGL g • ∞), .inr (toGL g • ((0 : ℂ) : OnePoint ℂ))} =
      (g • ·) '' {p | p.z = 0} := by
  ext q
  obtain ⟨p, rfl⟩ := MulAction.surjective g q
  exact (smul_mem_hull_iff g p).trans
    ((MulAction.injective g).mem_set_image (s := {p : Hyperbolic.UpperHalfSpace | p.z = 0})).symm

/-- Near `∞` the points over `0` are the high ones. -/
theorem eventually_infty_iff {Q : Hyperbolic.UpperHalfSpace → Prop} :
    (∀ᶠ p in idealNhds ∞, p.z = 0 → Q p) ↔
      ∃ T : ℝ, ∀ p : Hyperbolic.UpperHalfSpace, p.z = 0 → T ≤ p.t → Q p := by
  constructor
  · intro h
    have h1 : Tendsto Hyperbolic.Geodesic.axisPoint atTop (idealNhds ∞) :=
      Hyperbolic.tendsto_idealNhds_infty_of_t Real.tendsto_exp_atTop
    obtain ⟨S, hS⟩ := eventually_atTop.1 (h1.eventually h)
    refine ⟨Real.exp S, fun p hz ht => ?_⟩
    have h2 := hS (Real.log p.t) ((Real.le_log_iff_exp_le p.t_pos).2 ht) rfl
    rwa [show Hyperbolic.Geodesic.axisPoint (Real.log p.t) = p from
      Hyperbolic.UpperHalfSpace.ext hz.symm (Real.exp_log p.t_pos)] at h2
  · rintro ⟨T, hT⟩
    have h := (Hyperbolic.tendsto_idealNhds_infty_iff.1 tendsto_id).eventually
      ((isCompact_singleton (x := (0 : ℂ))).prod
        (isCompact_Icc (a := 0) (b := T))).compl_mem_cocompact
    filter_upwards [h] with p hp hz
    exact hT p hz (not_lt.1 fun ht => hp ⟨hz, p.t_pos.le, ht.le⟩)

/-- A geodesic runs into its first end. -/
theorem frequently_mem_hull {v w : OnePoint ℂ} (h : v ≠ w) :
    ∃ᶠ p in idealNhds v, p ∈ Hyperbolic.hull {.inr v, .inr w} := by
  obtain ⟨g, rfl, rfl⟩ := exists_smul_eq h
  rw [← map_smul_idealNhds, frequently_map]
  simp only [smul_mem_hull_iff]
  intro h1
  obtain ⟨T, hT⟩ := eventually_infty_iff.1 (h1.mono fun p hp hz => hp hz)
  exact hT (.mk 0 (max T 1) (lt_max_of_lt_right one_pos)) rfl (le_max_left T 1)

/-- The geodesic with the ends `v` and `w` is in the link at `v` of the one kind if and only if `w`
is in the link of the other. -/
theorem hull_mem_idealLink_iff (P : Set UpperHalfSpace) {v w : OnePoint ℂ} (h : v ≠ w) :
    Hyperbolic.hull {.inr v, .inr w} ∈ Hyperbolic.idealLink (toPair '' P) v ↔
      w ∈ linkOfIdealVertex P v := by
  have h1 := frequently_mem_hull h
  obtain ⟨g, rfl, rfl⟩ := exists_smul_eq h
  have h2 : Hyperbolic.IsGeodesicLine
      (Hyperbolic.hull {.inr (toGL g • ∞), .inr (toGL g • ((0 : ℂ) : OnePoint ℂ))}) :=
    (Hyperbolic.Geodesic.verticalLine_or_halfCircle_iff _).2 ⟨g, hull_eq_image g⟩
  obtain ⟨r, s, hr, hs, hrs⟩ := exists_toHermitian_smul_eq_iff g
  rw [Hyperbolic.idealLink, Set.mem_ofPred_eq, and_iff_right h2, and_iff_right h1,
    ← map_smul_idealNhds, eventually_map]
  simp only [smul_mem_hull_iff, eventually_infty_iff]
  rw [linkOfIdealVertex, Set.mem_ofPred_eq, and_iff_right h.symm, idealPointMatrix_eq]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨r * max T 0 ^ 2 / s, fun p a b hb hab hp => ?_⟩
    obtain ⟨q, hq⟩ := MulAction.surjective g (toPair p)
    rw [← toHermitian_toPair, ← hq, hrs] at hp
    obtain ⟨hz, rfl, rfl⟩ := hp
    have ht := q.t_pos
    have h3 : max T 0 ^ 2 ≤ q.t ^ 2 := by
      rw [div_mul_div_comm, mul_comm s, mul_div_mul_right _ _ hs.ne', div_le_iff₀ ht, mul_assoc,
        mul_le_mul_iff_right₀ hr] at hab
      rwa [sq q.t]
    have h4 := hT q hz ((le_max_left T 0).trans ((sq_le_sq₀ (le_max_right T 0) ht.le).1 h3))
    rwa [show g • q = toPair p from hq, toPair.injective.mem_set_image] at h4
  · rintro ⟨R, hR⟩
    refine ⟨max 1 (R * s / r), fun p hz ht => ?_⟩
    obtain ⟨q, hq⟩ := toPair.surjective (g • p)
    have ht' := p.t_pos
    refine ⟨q, hR q (r * p.t) (s / p.t) (by positivity) ?_ ?_, hq⟩
    · rw [← mul_div_assoc, div_le_iff₀ ht', mul_assoc, ← div_le_iff₀' hr]
      nlinarith [le_max_left 1 (R * s / r), le_max_right 1 (R * s / r)]
    · rw [← toHermitian_toPair, hq, hrs]
      exact ⟨hz, rfl, rfl⟩

/-- **The links of a region at a point at infinity agree**: the map which sends `w` to the geodesic
with the ends `v` and `w` is a bijection from the link `UpperHalfSpace.linkOfIdealVertex P v` to the
link `Published2.Hyperbolic.idealLink`, under the identity of the coordinates of the two upper
half-spaces.  This holds for all sets `P` of points of hyperbolic 3-space and all points `v` at
infinity. -/
theorem bijOn_linkOfIdealVertex (P : Set UpperHalfSpace) (v : OnePoint ℂ) :
    Set.BijOn (fun w => Hyperbolic.hull {.inr v, .inr w}) (linkOfIdealVertex P v)
      (Hyperbolic.idealLink (toPair '' P) v) := by
  refine ⟨fun w hw => (hull_mem_idealLink_iff P hw.1.symm).2 hw, fun w hw w' hw' h => ?_,
    fun L hL => ?_⟩
  · have h1 := frequently_mem_hull hw'.1
    rw [Set.pair_comm, ← show Hyperbolic.hull {.inr v, .inr w} =
      Hyperbolic.hull {.inr v, .inr w'} from h] at h1
    exact ((eq_or_eq_of_frequently hw.1.symm h1).resolve_left hw'.1).symm
  · obtain ⟨g, hg⟩ := (Hyperbolic.Geodesic.verticalLine_or_halfCircle_iff L).1 hL.1
    rw [← hull_eq_image] at hg
    have h : toGL g • ∞ ≠ toGL g • ((0 : ℂ) : OnePoint ℂ) :=
      (MulAction.injective (toGL g)).ne (OnePoint.infty_ne_coe 0)
    obtain rfl | rfl := eq_or_eq_of_frequently h (hg ▸ hL.2.1)
    · exact ⟨_, (hull_mem_idealLink_iff P h).1 (hg ▸ hL), hg.symm⟩
    · rw [Set.pair_comm] at hg
      exact ⟨_, (hull_mem_idealLink_iff P h.symm).1 (hg ▸ hL), hg.symm⟩

end Published2.Links.IdealLink

end
