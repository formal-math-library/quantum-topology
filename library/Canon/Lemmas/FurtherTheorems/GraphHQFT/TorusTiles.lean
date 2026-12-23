/-
Two squares in the torus and the angle around them.
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.AngleLoop

/-!
# Two squares in the torus

Two disjoint squares are embedded in the torus, one of them with the orientation of the torus and
the other one with the opposite orientation.  A complex function on the torus vanishes in their
middles alone, and its angle turns once around each of them.

## Main definitions

* `FurtherTheorems.GraphHQFT.Dipole.tile`: the squares.
* `FurtherTheorems.GraphHQFT.Dipole.coord`, `angle`: the function and its angle.
* `FurtherTheorems.GraphHQFT.Dipole.track`: straight paths to the squares.

## Main results

* `FurtherTheorems.GraphHQFT.Dipole.exists_isOpen_tile`: the squares are embedded with these
  orientations.
-/

open Set DefectTQFT.SurfaceModel Manifold FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace FurtherTheorems.GraphHQFT.Dipole

/-- A complex number that vanishes at the points `(0, ±1/4)` of the torus alone. -/
def coord (m : FlatTorus 2) : ℂ :=
  ⟨1 / 4 - max ‖(m 0 : UnitAddCircle)‖ ‖(m 1 : UnitAddCircle)‖,
    ‖(m 0 : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle)‖ - 1 / 4⟩

theorem continuous_coord : Continuous coord := by
  have h : ∀ i, Continuous fun m : FlatTorus 2 => (m i : UnitAddCircle) := continuous_apply
  have h₀ := h 0
  have h₁ := h 1
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.sub (h₀.norm.max h₁.norm)).prodMk
      ((h₀.add continuous_const).norm.sub continuous_const))

theorem norm_coe {y : ℝ} (h : |y| ≤ 1 / 2) : ‖(y : UnitAddCircle)‖ = |y| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h)

/-- The place in the plane of a point of the tile around the marked point of sign `ε`. -/
def place (ε : Bool) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - 2 * q.1) / 16, (bif ε then -1 else 1) * (1 / 4 - q.2 / 16)]

/-- The tile around the marked point of sign `ε`. -/
def tile (ε : Bool) (q : ℝ × ℝ) : FlatTorus 2 :=
  FlatTorus.proj (place ε q)

theorem coord_tile (ε : Bool) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    coord (tile ε q) = (1 / 16 : ℝ) * ⟨q.2, 1 - 2 * q.1⟩ := by
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hq
  have e₀ : (tile ε q 0 : UnitAddCircle) = ((1 - 2 * q.1) / 16 : ℝ) := rfl
  have e₁ : (tile ε q 1 : UnitAddCircle) = ((bif ε then -1 else 1) * (1 / 4 - q.2 / 16) : ℝ) := rfl
  have n₀ : ‖(tile ε q 0 : UnitAddCircle)‖ ≤ 1 / 16 := by
    have h : |(1 - 2 * q.1) / 16| ≤ 1 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e₀, norm_coe (h.trans (by norm_num))]
    exact h
  have n₁ : ‖(tile ε q 1 : UnitAddCircle)‖ = 1 / 4 - q.2 / 16 := by
    have h : |(bif ε then -1 else 1) * (1 / 4 - q.2 / 16)| = 1 / 4 - q.2 / 16 := by
      rw [abs_mul, abs_of_nonneg (a := 1 / 4 - q.2 / 16) (by linarith)]
      cases ε <;> simp
    rw [e₁, norm_coe (h.trans_le (by linarith)), h]
  have n₂ : ‖(tile ε q 0 : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle)‖ =
      (1 - 2 * q.1) / 16 + 1 / 4 := by
    rw [e₀, ← AddCircle.coe_add, norm_coe (abs_le.2 ⟨by linarith, by linarith⟩),
      abs_of_nonneg (by linarith)]
  rw [coord, n₁, n₂, max_eq_right (n₀.trans (by linarith))]
  apply Complex.ext <;> simp <;> ring

/-- The coordinate vanishes at the marked points alone. -/
theorem eq_of_coord_eq_zero {m : FlatTorus 2} (h : coord m = 0) : ∃ ε, tile ε (1 / 2, 0) = m := by
  obtain ⟨y, rfl, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin 2), FlatTorus.proj y = m ∧
      ∀ i, |y i| ≤ 1 / 2 := by
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective m
    exact ⟨!₂[y 0 - round (y 0), y 1 - round (y 1)], FlatTorus.proj_eq_proj_iff.2 fun i =>
      ⟨round (y i), by fin_cases i <;> simp⟩, fun i => by
        fin_cases i <;> exact abs_sub_round _⟩
  have h₀ : 1 / 4 - max ‖((y 0 : ℝ) : UnitAddCircle)‖ ‖((y 1 : ℝ) : UnitAddCircle)‖ = 0 :=
    congrArg Complex.re h
  have h₁ : ‖((y 0 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle)‖ - 1 / 4 = 0 :=
    congrArg Complex.im h
  rw [norm_coe (hy 0), norm_coe (hy 1)] at h₀
  have hy₀ := abs_le.1 ((le_max_left |y 0| |y 1|).trans (by linarith : _ ≤ (1 / 4 : ℝ)))
  rw [← AddCircle.coe_add, norm_coe (abs_le.2 ⟨by linarith, by linarith⟩),
    abs_of_nonneg (by linarith)] at h₁
  have e₀ : y 0 = 0 := by linarith
  rw [e₀, abs_zero, max_eq_right (abs_nonneg _)] at h₀
  have key : ∀ ε, y 1 = (bif ε then -1 else 1) * (1 / 4) → tile ε (1 / 2, 0) = FlatTorus.proj y :=
    fun ε h => congrArg FlatTorus.proj (by ext i; fin_cases i <;> simp [place, e₀, h])
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4) |>.1 (show |y 1| = 1 / 4 by linarith) with h | h
  · exact ⟨false, key _ (by simp [h])⟩
  · exact ⟨true, key _ (by simp [h])⟩

/-- The derivative of a tile. -/
def linearPlace (ε : Bool) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
    ![(-1 / 8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ,
      (bif ε then 1 / 16 else -1 / 16 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ])

theorem hasFDerivAt_place (ε : Bool) (q : ℝ × ℝ) :
    HasFDerivAt (place ε) (linearPlace ε) q := by
  have h : place ε = fun q => linearPlace ε q + place ε 0 := by
    funext q
    ext i
    fin_cases i <;> cases ε <;> simp [place, linearPlace] <;> ring
  rw [h]
  exact (linearPlace ε).hasFDerivAt.add_const _

theorem mfderiv_tile (ε : Bool) (q : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (tile ε) q = linearPlace ε := by
  have h := mfderiv_comp q ((FlatTorus.contMDiff_proj (d := 2) 1).mdifferentiableAt one_ne_zero)
    (hasFDerivAt_place ε q).hasMFDerivAt.mdifferentiableAt
  rw [(hasFDerivAt_place ε q).hasMFDerivAt.mfderiv, FlatTorus.mfderiv_proj] at h
  exact h

/-- The orientation of the plane in which `(1, 0)`, `(0, 1)` is positive. -/
def plane : _root_.Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ))) :=
  ((Module.Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation

/-- Near the unit square the squares are embedded, one with the orientation of the torus and the
other one with the opposite orientation. -/
theorem exists_isOpen_tile (ε : Bool) : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
    Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (tile ε) U ∧
    InjOn (tile ε) U ∧ ∀ q ∈ U, (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) plane).PreservesAt
      (bif ε then -torus.orientation.toOrientation else torus.orientation.toOrientation)
        (tile ε) q := by
  refine ⟨Ioo (-1) 2 ×ˢ Ioo (-2) 2, isOpen_Ioo.prod isOpen_Ioo,
    prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
      (Icc_subset_Ioo (by norm_num) (by norm_num)), ?_, ?_, fun q _ => ?_⟩
  · have h : ContDiff ℝ ∞ (place ε) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp [place] <;> fun_prop
    exact ((FlatTorus.contMDiff_proj ∞).comp h.contMDiff).contMDiffOn
  · rintro q ⟨hq, hq'⟩ r ⟨hr, hr'⟩ h
    have key : ∀ {a : ℝ} {n : ℤ}, a = n → |a| < 1 → a = 0 := fun {a n} h h' => by
      rw [h, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h'
      simpa [h'] using h
    have h := FlatTorus.proj_eq_proj_iff.1 h
    obtain ⟨n₀, h₀⟩ := h 0
    obtain ⟨n₁, h₁⟩ := h 1
    have e₀ : place ε r 0 - place ε q 0 = (q.1 - r.1) / 8 := by
      simp only [place]
      simp
      ring
    have e₁ : place ε r 1 - place ε q 1 = (bif ε then -1 else 1) * ((q.2 - r.2) / 16) := by
      simp only [place]
      simp
      ring
    have h₀ := key h₀ (by rw [e₀, abs_lt]; constructor <;> linarith [hq.1, hq.2, hr.1, hr.2])
    have h₁ := key h₁ (by
      rw [e₁, abs_lt]
      cases ε <;> constructor <;> simp <;> linarith [hq'.1, hq'.2, hr'.1, hr'.2])
    refine Prod.ext (by linarith) ?_
    cases ε <;> simp [e₁] at h₁ <;> linarith
  · have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    have h2' : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hd : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
        linearPlace ε (Module.Basis.finTwoProd ℝ i)) = bif ε then -1 / 128 else 1 / 128 := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      cases ε <;> simp [Module.Basis.toMatrix_apply, linearPlace] <;> norm_num
    have hd := (congrArg (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (funext fun i =>
      DFunLike.congr_fun (mfderiv_tile ε q) (Module.Basis.finTwoProd ℝ i))).trans hd
    have ho : ∀ (o : HQFT.ManifoldOrientation (𝓡 2) torus.M) m, o.sign m = 1 →
        o.toOrientation.toFun m =
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr h2'.symm)).orientation :=
      fun o m h => if_pos h
    have ho := ho torus.orientation (tile ε q) rfl
    cases ε
    · exact Manifold.Orientation.preservesAt_of_basis_det_pos h2 h2' (Module.Basis.finTwoProd ℝ)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl ho (lt_of_lt_of_eq (by norm_num) hd.symm)
    · exact Manifold.Orientation.preservesAt_neg_of_basis_det_neg h2 h2' (Module.Basis.finTwoProd ℝ)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl ho (lt_of_eq_of_lt hd (by norm_num))

theorem disjoint_tile : Disjoint (tile false '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (tile true '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨r, hr, h⟩
  obtain ⟨n, h⟩ := FlatTorus.proj_eq_proj_iff.1 h 1
  have e : place false q 1 - place true r 1 = 1 / 2 - (q.2 + r.2) / 16 := by
    simp [place]
    ring
  obtain ⟨h₀, h₁⟩ := hq.2
  obtain ⟨h₂, h₃⟩ := hr.2
  rw [e] at h
  have h₄ : ((0 : ℤ) : ℝ) < n := by rw [← h]; push_cast; linarith
  have h₅ : (n : ℝ) < ((1 : ℤ) : ℝ) := by rw [← h]; push_cast; linarith
  rw [Int.cast_lt] at h₄ h₅
  omega

/-- The torus without its two marked points. -/
abbrev Off : Type :=
  ↥{m : torus.M | ∀ a : Fin 2, tile (![false, true] a) (1 / 2, 0) ≠ m}

theorem coord_ne_zero (m : Off) : coord m.1 ≠ 0 := fun h => by
  obtain ⟨ε, h⟩ := eq_of_coord_eq_zero h
  cases ε
  exacts [m.2 0 h, m.2 1 h]

/-- The angle of the coordinate. -/
def angle : C(Off, Real.Angle) where
  toFun m := (coord m.1).arg
  continuous_toFun := continuous_iff_continuousAt.2 fun m =>
    (Complex.continuousAt_arg_coe_angle (coord_ne_zero m)).comp (f := fun m : Off => coord m.1)
      (continuous_coord.comp continuous_subtype_val).continuousAt

theorem coord_zero : coord 0 = (1 / 4 : ℝ) := by
  have h₀ : ∀ i, ((0 : FlatTorus 2) i : UnitAddCircle) = 0 := fun i => rfl
  have h₁ : ‖((1 / 4 : ℝ) : UnitAddCircle)‖ = 1 / 4 := by
    rw [norm_coe (by rw [abs_of_pos] <;> norm_num), abs_of_pos (by norm_num)]
  rw [coord, h₀, h₀, norm_zero, zero_add, h₁]
  apply Complex.ext <;> simp

theorem angle_eq_zero {m : Off} {r : ℝ} (hr : 0 ≤ r) (h : coord m.1 = r) :
    angle m = ((0 : ℝ) : Real.Angle) :=
  congrArg (fun t : ℝ => (t : Real.Angle)) (h ▸ Complex.arg_ofReal_of_nonneg hr)

theorem zero_mem_restAngles : ((0 : ℝ) : Real.Angle) ∈ restAngles :=
  ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩

theorem ne_of_coord_ne_zero {m : FlatTorus 2} (h : coord m ≠ 0) (ε : Bool) :
    tile ε (1 / 2, 0) ≠ m := by
  rintro rfl
  refine h ((coord_tile ε ⟨by norm_num, by norm_num⟩).trans ?_)
  apply Complex.ext <;> norm_num

/-- The point at the part `s` of the way from the base point to the upper side of a square. -/
def ray (ε : Bool) (s : ℝ) : FlatTorus 2 :=
  FlatTorus.proj !₂[0, (bif ε then -1 else 1) * (3 / 16 * s)]

theorem coord_ray (ε : Bool) {s : ℝ} (hs : s ∈ I) : coord (ray ε s) = (1 / 4 - 3 / 16 * s : ℝ) := by
  obtain ⟨h₀, h₁⟩ := hs
  have e₀ : (ray ε s 0 : UnitAddCircle) = 0 := rfl
  have e₁ : (ray ε s 1 : UnitAddCircle) = ((bif ε then -1 else 1) * (3 / 16 * s) : ℝ) := rfl
  have n₁ : ‖(ray ε s 1 : UnitAddCircle)‖ = 3 / 16 * s := by
    have h : |(bif ε then -1 else 1) * (3 / 16 * s)| = 3 / 16 * s := by
      rw [abs_mul, abs_of_nonneg (a := 3 / 16 * s) (by linarith)]
      cases ε <;> simp
    rw [e₁, norm_coe (h.trans_le (by linarith)), h]
  have h : ‖((1 / 4 : ℝ) : UnitAddCircle)‖ = 1 / 4 := by
    rw [norm_coe (by rw [abs_of_pos] <;> norm_num), abs_of_pos (by norm_num)]
  rw [coord, n₁, e₀, norm_zero, zero_add, h, max_eq_right (by linarith)]
  apply Complex.ext <;> simp

/-- The base point of the torus. -/
def zero : Off :=
  ⟨(0 : FlatTorus 2), fun _ => ne_of_coord_ne_zero (by
    rw [coord_zero]
    norm_num) _⟩

/-- The middle of the upper side of a square. -/
def top (a : Fin 2) : Off :=
  ⟨tile (![false, true] a) (1 / 2, 1), fun _ => ne_of_coord_ne_zero (by
    rw [coord_tile _ ⟨by norm_num, by norm_num⟩]
    refine mul_ne_zero (by norm_num) fun h => ?_
    have := congrArg Complex.re h
    norm_num at this) _⟩

/-- The straight path from the base point to the upper side of a square. -/
def track (a : Fin 2) : Path zero (top a) where
  toFun s := ⟨ray (![false, true] a) s, fun b => ne_of_coord_ne_zero (by
    rw [coord_ray _ s.2]
    exact Complex.ofReal_ne_zero.2 (by linarith [s.2.2])) _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (FlatTorus.continuous_proj.comp ?_) _
    fun_prop
  source' := Subtype.ext ((congrArg FlatTorus.proj (by
    ext i
    fin_cases i <;> simp)).trans FlatTorus.proj_zero)
  target' := Subtype.ext (congrArg FlatTorus.proj (by
    ext i
    fin_cases i
    · simp [place]
    · have e : (3 / 16 * ((1 : I) : ℝ)) = 1 / 4 - 1 / 16 := by norm_num
      exact congrArg _ e))

theorem continuous_tile (ε : Bool) : Continuous (tile ε) :=
  FlatTorus.continuous_proj.comp (continuous_iff_continuousAt.2 fun q =>
    (hasFDerivAt_place ε q).continuousAt)

theorem coord_circle (ε : Bool) (s : I) :
    coord (tile ε (1 / 2 - Real.sin (2 * π * s) / 2, Real.cos (2 * π * s))) =
      (1 / 16 : ℝ) * (Real.cos (2 * π * s) + Real.sin (2 * π * s) * Complex.I) := by
  have h := RibbonGraph.meridian_mem_box s
  rw [coord_tile ε (q := (1 / 2 - Real.sin (2 * π * s) / 2, Real.cos (2 * π * s))) ⟨h.1, h.2.2⟩]
  generalize Real.sin (2 * π * s) = u
  generalize Real.cos (2 * π * s) = v
  refine congrArg _ (Complex.ext ?_ ?_) <;> simp
  ring

/-- The loop around the middle of a square that starts on its upper side and goes first to the
left. -/
def loop (a : Fin 2) : Path (top a) (top a) where
  toFun s := ⟨tile (![false, true] a) (1 / 2 - Real.sin (2 * π * s) / 2, Real.cos (2 * π * s)),
    fun _ => ne_of_coord_ne_zero (by
      rw [coord_circle]
      refine mul_ne_zero (by norm_num) fun h => ?_
      have h₁ : Real.cos (2 * π * s) = 0 := by
        simpa [-Complex.ofReal_cos, -Complex.ofReal_sin] using congrArg Complex.re h
      have h₂ : Real.sin (2 * π * s) = 0 := by
        simpa [-Complex.ofReal_cos, -Complex.ofReal_sin] using congrArg Complex.im h
      simpa [h₁, h₂] using Real.sin_sq_add_cos_sq (2 * π * s)) _⟩
  continuous_toFun := ((continuous_tile _).comp (by fun_prop)).subtype_mk _
  source' := by simp [top]
  target' := by simp [top]

theorem angle_eq {m : Off} {z : ℂ} (h : coord m.1 = z) : angle m = (z.arg : Real.Angle) :=
  congrArg (fun z : ℂ => (z.arg : Real.Angle)) h

theorem rises_track (a : Fin 2) : Rises angle (track a) 0 0 := by
  refine ⟨.refl 0, fun s => Eq.symm ((angle_eq (m := track a s) (coord_ray _ s.2)).trans ?_)⟩
  rw [Complex.arg_ofReal_of_nonneg (by linarith [s.2.2])]
  rfl

theorem rises_loop (a : Fin 2) : Rises angle (loop a) 0 (2 * π) := by
  refine ⟨⟨⟨fun s => 2 * π * s, by fun_prop⟩, by simp, by simp⟩, fun s => Eq.symm ?_⟩
  refine (angle_eq (m := loop a s) (coord_circle _ s)).trans ?_
  rw [Complex.arg_real_mul _ (by norm_num)]
  exact Complex.arg_cos_add_sin_mul_I_coe_angle ((2 * π * s : ℝ) : Real.Angle)

/-- The angle turns once along the loop around a square, with a path from the base point. -/
theorem rises_turn (a : Fin 2) :
    Rises angle (((track a).trans (loop a)).trans (track a).symm) 0 (0 + 2 * π) := by
  have h : Rises angle (track a).symm (2 * π) (0 + 2 * π) := by
    simpa using (rises_track a).symm.add 1
  exact ((rises_track a).trans (rises_loop a)).trans h

theorem angle_zero_mem : angle zero ∈ restAngles := by
  rw [angle_eq_zero (m := zero) (by norm_num) coord_zero]
  exact zero_mem_restAngles

end FurtherTheorems.GraphHQFT.Dipole

end
