/-
The tubes of the round key chain.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.KeyChainRound
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChain

/-!
# Tubes of the round key chain

In the coordinates of the 3-sphere the tube of the great circle is a squashed disc bundle over it
and the tube of a key is the product of a small disc about its centre with the circle.  The tubes
preserve orientation and are zero-framed: a parallel is swept onto a point.

## Main definitions and results

* `Knot.KeyChainRound.tube`: the tube.
* `Knot.KeyChainRound.preservesOrientation_tube`, `Knot.KeyChainRound.isZeroFramed_tube`.
-/

open Set Metric Function
open scoped Manifold ContDiff unitInterval
open Manifold3.KeyChain
open Manifold3 (stdOrientationRealComplex)

noncomputable section

/-- A loop that is the bottom of a square whose sides agree and whose top is constant is null
homotopic. -/
theorem Path.homotopic_refl_of_square {X : Type*} [TopologicalSpace X] {x : X} (f : C(I × I, X))
    (hside : ∀ u, f (0, u) = f (1, u)) (htop : ∀ s, f (s, 1) = f (0, 1)) (γ : Path x x)
    (hγ : ∀ s, γ s = f (s, 0)) : γ.Homotopic (Path.refl x) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let bottom : Path ((0 : I), (0 : I)) (1, 0) := Path.id.prod (Path.refl 0)
  let left : Path ((0 : I), (0 : I)) (0, 1) := (Path.refl 0).prod Path.id
  let top : Path ((0 : I), (1 : I)) (1, 1) := Path.id.prod (Path.refl 1)
  let right : Path ((1 : I), (0 : I)) (1, 1) := (Path.refl 1).prod Path.id
  have hsq : bottom.Homotopic (left.trans (top.trans right.symm)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hx : f (0, 0) = x := (hγ 0).symm.trans γ.source
  have hx' : f (1, 0) = x := (hγ 1).symm.trans γ.target
  let α : Path x (f (0, 1)) := (left.map f.continuous).cast hx.symm rfl
  have h1 := hsq.map f
  have h2 : γ.Homotopic (α.trans ((Path.refl _).trans α.symm)) := by
    convert (Path.Homotopic.pathCast h1 hx.symm hx'.symm) using 1
    · ext s
      simp [bottom, hγ]
    · ext s
      simp only [α, Path.map_trans, Path.cast_coe, Path.trans_apply, Path.map_coe, comp_apply]
      split_ifs <;>
        simp [left, top, right, ← hside, htop, Path.symm_apply]
  exact h2.trans ((Path.Homotopic.hcomp (Path.Homotopic.refl α)
    ⟨Path.Homotopy.reflTrans α.symm⟩).trans ⟨(Path.Homotopy.reflTransSymm α).symm⟩)

namespace Knot.KeyChainRound

/-- A radius for the tubes of the keys. -/
structure IsRadius (n : ℕ) (δ : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < δ
  /-- The tubes of the keys stay away from the great circle. -/
  le : δ ≤ 1 / 4
  /-- The tubes of distinct keys are disjoint. -/
  separated : ∀ i j, i ≠ j → 2 * δ ≤ ‖centre n i - centre n j‖

/-- Radii exist. -/
theorem exists_isRadius (n : ℕ) : ∃ δ, IsRadius n δ := by
  have h : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ p : Fin n × Fin n, p.1 ≠ p.2 → 2 * δ ≤ ‖centre n p.1 - centre n p.2‖ := by
    refine Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.and
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))) ?_)
    rw [Filter.eventually_all]
    intro p
    by_cases hp : p.1 = p.2
    · exact Filter.Eventually.of_forall fun _ h => absurd hp h
    · have : 0 < ‖centre n p.1 - centre n p.2‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun h => hp (centre_injective n h))
      refine Filter.Eventually.mono (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (half_pos this))) fun δ hδ _ => ?_
      have : δ < ‖centre n p.1 - centre n p.2‖ / 2 := hδ
      linarith
  obtain ⟨δ, h1, h2, h3⟩ := h.exists
  exact ⟨δ, h1, h2, fun i j => h3 (i, j)⟩

variable {n : ℕ} {δ : ℝ}

/-- The coordinates that carry the `a`-th tube. -/
def coord (n : ℕ) : Fin (n + 1) → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Fin.cases coSphereCoord fun _ => sphereCoord

/-- The centre of the disc of the `a`-th tube. -/
def discCentre (n : ℕ) : Fin (n + 1) → ℂ := Fin.cases 0 (centre n)

/-- The radius of the disc of the `a`-th tube. -/
def discRadius (n : ℕ) (δ : ℝ) : Fin (n + 1) → ℝ := Fin.cases (1 / 2) fun _ => δ

/-- The shift of the parameter of the `a`-th tube. -/
def shift (n : ℕ) : Fin (n + 1) → ℝ := Fin.cases 0 fun _ => Real.pi / 2

/-- The disc coordinate of the `a`-th tube. -/
def tubePoint (n : ℕ) (δ : ℝ) (a : Fin (n + 1)) (x : ℝ × ℂ) : ℝ × ℂ :=
  (x.1 + shift n a, discCentre n a + squash (discRadius n δ a) 1 x.2)

/-- The tubes. -/
def tubeFun (n : ℕ) (δ : ℝ) (a : Fin (n + 1)) (x : ℝ × ℂ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  coord n a (tubePoint n δ a x)

/-- The radii of the discs are positive. -/
theorem discRadius_pos (hδ : IsRadius n δ) (a : Fin (n + 1)) : 0 < discRadius n δ a := by
  refine Fin.cases ?_ (fun i => ?_) a
  · norm_num [discRadius]
  · exact hδ.pos

/-- A squashed point lies in the open disc. -/
theorem norm_squash_one_lt {k : ℝ} (hk : 0 < k) (w : ℂ) : ‖squash k 1 w‖ < k := by
  have := norm_squash_sq_lt hk.ne' one_pos w
  rw [one_mul] at this
  exact (sq_lt_sq₀ (norm_nonneg _) hk.le).1 this

/-- The disc coordinates lie where the coordinates describe the sphere. -/
theorem norm_tubePoint_lt (hδ : IsRadius n δ) (a : Fin (n + 1)) (x : ℝ × ℂ) :
    ‖(tubePoint n δ a x).2‖ < 4 := by
  refine (norm_add_le _ _).trans_lt ?_
  have h := norm_squash_one_lt (discRadius_pos hδ a) x.2
  revert h
  refine Fin.cases ?_ (fun i => ?_) a
  · intro h
    simp [discCentre, discRadius] at h ⊢
    linarith
  · intro h
    simp only [discCentre, discRadius, Fin.cases_succ, norm_centre] at h ⊢
    linarith [hδ.le]

/-- The disc coordinates are smooth. -/
theorem contDiff_tubePoint (a : Fin (n + 1)) : ContDiff ℝ ∞ (tubePoint n δ a) :=
  (contDiff_fst.add contDiff_const).prodMk
    (contDiff_const.add ((contDiff_squash zero_le_one).comp contDiff_snd))

/-- The disc coordinates preserve orientation. -/
theorem preservesAt_tubePoint (hδ : IsRadius n δ) (a : Fin (n + 1)) (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (tubePoint n δ a) x := by
  have hτ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (fun y : ℝ × ℂ => y + (shift n a, 0))
      (x.1, discCentre n a + squash (discRadius n δ a) 1 x.2) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [fderiv_add_const, fderiv_fun_id]
    simp [ContinuousLinearMap.det]
  have hc : ContDiff ℝ ∞ fun y : ℝ × ℂ =>
      (y.1, discCentre n a + squash (discRadius n δ a) 1 y.2) :=
    contDiff_fst.prodMk (contDiff_const.add ((contDiff_squash zero_le_one).comp contDiff_snd))
  have h := Manifold.Orientation.PreservesAt.comp
    (f := fun y : ℝ × ℂ => (y.1, discCentre n a + squash (discRadius n δ a) 1 y.2)) (x := x) hτ
    (preservesAt_squash (discRadius_pos hδ a) zero_le_one (discCentre n a) x)
    ((differentiableAt_id.add_const _).mdifferentiableAt)
    ((hc.differentiable (by simp) x).mdifferentiableAt)
  have e : tubePoint n δ a = (fun y : ℝ × ℂ => y + (shift n a, 0)) ∘
      fun y => (y.1, discCentre n a + squash (discRadius n δ a) 1 y.2) := by
    funext y
    simp [tubePoint]
  rw [e]
  exact h

/-- The tubes are smooth. -/
theorem contMDiff_tubeFun (hδ : IsRadius n δ) (a : Fin (n + 1)) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (tubeFun n δ a) := fun x => by
  have h := norm_tubePoint_lt hδ a x
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (coord n a) (tubePoint n δ a x) := by
    revert h
    refine Fin.cases ?_ (fun i => ?_) a
    · exact fun h => contMDiffAt_coSphereCoord h
    · exact fun h => contMDiffAt_sphereCoord h
  exact hs.comp x (contDiff_tubePoint a).contMDiff.contMDiffAt

/-- The tubes preserve orientation. -/
theorem preserves_tubeFun (hδ : IsRadius n δ) (a : Fin (n + 1)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (tubeFun n δ a) := fun x => by
  have h := norm_tubePoint_lt hδ a x
  have hs : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
        (Manifold.sphereOrientation 3) (coord n a) (tubePoint n δ a x) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (coord n a) (tubePoint n δ a x) := by
    revert h
    refine Fin.cases ?_ (fun i => ?_) a
    · exact fun h => ⟨preservesAt_coSphereCoord h,
        (contMDiffAt_coSphereCoord h).mdifferentiableAt (by simp)⟩
    · exact fun h => ⟨preservesAt_sphereCoord h,
        (contMDiffAt_sphereCoord h).mdifferentiableAt (by simp)⟩
  exact hs.1.comp (preservesAt_tubePoint hδ a x) hs.2
    ((contDiff_tubePoint a).differentiable (by simp) x).mdifferentiableAt

/-- The differential of a tube is injective. -/
theorem mfderiv_tubeFun_injective (hδ : IsRadius n δ) (a : Fin (n + 1)) (x : ℝ × ℂ) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeFun n δ a) x) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  obtain ⟨A, hA, -⟩ := preserves_tubeFun hδ a x
  exact fun u v h => A.injective (by rw [hA, hA]; exact h)

/-- The tubes are periodic. -/
theorem tubeFun_add_two_pi (hδ : IsRadius n δ) (a : Fin (n + 1)) (t : ℝ) (w : ℂ) :
    tubeFun n δ a (t + 2 * Real.pi, w) = tubeFun n δ a (t, w) := by
  have hl := norm_tubePoint_lt hδ a (t, w)
  revert hl
  refine Fin.cases ?_ (fun i => ?_) a <;> intro hl
  · exact (coSphereCoord_eq_iff hl hl).2 ⟨rfl, 1, by simp [shift]⟩
  · exact (sphereCoord_eq_iff hl hl).2 ⟨rfl, 1, by simp [shift]⟩

/-- Two points of the tubes agree only if they agree in one tube up to periods. -/
theorem tubeFun_eq (hδ : IsRadius n δ) (a b : Fin (n + 1)) (s t : ℝ) (w w' : ℂ)
    (h : tubeFun n δ a (s, w) = tubeFun n δ b (t, w')) :
    a = b ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hl := norm_tubePoint_lt hδ a (s, w)
  have hl' := norm_tubePoint_lt hδ b (t, w')
  have ha := norm_squash_one_lt (discRadius_pos hδ a) w
  have hb := norm_squash_one_lt (discRadius_pos hδ b) w'
  have hinj : ∀ c, Injective (squash (discRadius n δ c) 1) := fun c =>
    squash_injective (discRadius_pos hδ c).ne' zero_le_one
  have hinner : ∀ i v, ‖squash δ 1 v‖ < δ → ‖centre n i + squash δ 1 v‖ < 6 / 5 + 11 / 4 := by
    intro i v hv
    have := norm_add_le (centre n i) (squash δ 1 v)
    rw [norm_centre] at this
    linarith [hδ.le]
  have hne : ∀ (i : Fin n) (v u : ℂ) (s' t' : ℝ), ‖v‖ < 1 / 2 →
      coSphereCoord (s', v) ≠ sphereCoord (t', centre n i + squash δ 1 u) := by
    intro i v u s' t' hv he
    have hu := hinner i u (norm_squash_one_lt hδ.pos u)
    have h' := congrArg Subtype.val he
    rw [coe_coSphereCoord (show ‖((s', v) : ℝ × ℂ).2‖ < 4 by simp; linarith),
      coe_sphereCoord (show ‖((t', centre n i + squash δ 1 u) : ℝ × ℂ).2‖ < 4 by simp; linarith)]
      at h'
    set z := centre n i + squash δ 1 u
    have h0 : Manifold.swapPairs (coordFun (s', v)) 0 = coordFun (t', z) 0 := by rw [h']
    have h1 : Manifold.swapPairs (coordFun (s', v)) 1 = coordFun (t', z) 1 := by rw [h']
    simp only [Manifold.swapPairs_apply, coordFun, Matrix.cons_val] at h0 h1
    have hr := Real.sq_sqrt (radicand_pos (show ‖v‖ < 4 by linarith)).le
    have e : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hsum : 1 - (v.re ^ 2 + v.im ^ 2) / 16 = (z.re ^ 2 + z.im ^ 2) / 16 := by
      have hcs := Real.cos_sq_add_sin_sq s'
      set r := √(1 - (v.re ^ 2 + v.im ^ 2) / 16)
      rw [← hr]
      linear_combination (r * Real.cos s' + z.re / 4) * h0 + (r * Real.sin s' + z.im / 4) * h1 -
        r ^ 2 * hcs
    nlinarith [e v, e z, norm_nonneg v, norm_nonneg z]
  revert h hl hl' ha hb
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
    simp only [tubeFun, tubePoint, coord, discCentre, discRadius, shift, Fin.cases_zero,
      Fin.cases_succ] <;> intro h hl hl' ha hb
  · obtain ⟨he, k, hk⟩ := (coSphereCoord_eq_iff hl hl').1 h
    exact ⟨trivial, hinj 0 (add_left_cancel he), k, by linarith⟩
  · exact absurd h (hne j _ _ _ _ (by simpa using ha))
  · exact absurd h.symm (hne i _ _ _ _ (by simpa using hb))
  · obtain ⟨he, k, hk⟩ := (sphereCoord_eq_iff hl hl').1 h
    have hij : i = j := by
      by_contra hij
      have h1 := hδ.separated i j hij
      have : centre n i - centre n j = squash δ 1 w' - squash δ 1 w := by linear_combination he
      rw [this] at h1
      linarith [norm_sub_le (squash δ 1 w') (squash δ 1 w)]
    subst hij
    exact ⟨rfl, hinj i.succ (add_left_cancel he), k, by linarith⟩

/-- The tube of the round key chain. -/
def tube (n : ℕ) {δ : ℝ} (hδ : IsRadius n δ) : Tube (roundChain n).toSphere where
  toFun := tubeFun n δ
  contMDiff' a := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_tubeFun hδ a
  periodic' := tubeFun_add_two_pi hδ
  mfderiv_injective' := mfderiv_tubeFun_injective hδ
  injective' := tubeFun_eq hδ
  core' a t := by
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [roundChain_toSphere_zero]
      simp [tubeFun, tubePoint, coord, discCentre, shift, squash_zero]
    · rw [roundChain_toSphere_succ]
      simp [tubeFun, tubePoint, coord, discCentre, shift, squash_zero]

/-- The tube preserves orientation. -/
theorem preservesOrientation_tube (hδ : IsRadius n δ) :
    (tube n hδ).PreservesOrientation (Manifold.sphereOrientation 3) :=
  preserves_tubeFun hδ

/-- A point of the segment between two points of which one is inside a disc is inside. -/
theorem norm_segment_le {z w : ℂ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ ≤ 4)
    (hw : ‖w‖ ≤ 4) : ‖(1 - u) • z + u • w‖ ≤ 4 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1,
    abs_of_nonneg (sub_nonneg.2 hu.2)]
  nlinarith [hu.1, hu.2]

/-- The coordinates take their values in the sphere on the closed disc. -/
theorem coordFun_mem_of_le {y : ℝ × ℂ} (hy : ‖y.2‖ ≤ 4) :
    coordFun y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : y.2.re ^ 2 + y.2.im ^ 2 = ‖y.2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  simp only [coordFun, Matrix.cons_val]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg y.2])]
  linear_combination (1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16) * Real.cos_sq_add_sin_sq y.1

/-- The coordinates are continuous in `ℝ⁴`. -/
theorem continuous_coordFun : Continuous coordFun := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;>
    simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

/-- The coordinates of a point on the great circle do not depend on the angle. -/
theorem coordFun_eq_of_norm_eq_four (φ φ' : ℝ) {z : ℂ} (hz : ‖z‖ = 4) :
    coordFun (φ, z) = coordFun (φ', z) := by
  have h : (1 : ℝ) - (z.re ^ 2 + z.im ^ 2) / 16 = 0 := by
    have : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [this, hz]
    norm_num
  ext i
  fin_cases i <;> simp [coordFun, h]

/-- A parallel that is swept through circles onto a point is null homologous. -/
theorem parallelHomology_eq_one (hδ : IsRadius n δ) (a : Fin (n + 1))
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (he : ∀ y : ℝ × ℂ, ‖y.2‖ < 4 →
      ((coord n a y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        e (coordFun y)) {c : ℂ} (hc : discCentre n a = c) {w : ℂ} (hw : ‖w‖ = 4)
    (hseg : ∀ u : I, (1 - (u : ℝ)) • (c + squash (discRadius n δ a) 1 1) + (u : ℝ) • w ≠ c) :
    (tube n hδ).parallelHomology a = 1 := by
  set z₀ := c + squash (discRadius n δ a) 1 1 with hz₀
  have hz₀' : ‖z₀‖ < 4 := by
    simpa [tubePoint, hc] using norm_tubePoint_lt hδ a (0, 1)
  have hle : ∀ p : I × I, ‖(1 - (p.2 : ℝ)) • z₀ + (p.2 : ℝ) • w‖ ≤ 4 := fun p =>
    norm_segment_le p.2.2 hz₀'.le hw.le
  let g : I × I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    ⟨e (coordFun (2 * Real.pi * (p.1 : ℝ) + shift n a,
      (1 - (p.2 : ℝ)) • z₀ + (p.2 : ℝ) • w)), by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.1 (coordFun_mem_of_le (hle p))⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (e.continuous.comp (continuous_coordFun.comp ?_)) _
    fun_prop
  have hmem : ∀ p, g p ∈ (range ((roundChain n).toSphere a))ᶜ := by
    rintro p ⟨t, ht⟩
    rw [← (tube n hδ).core a t] at ht
    have h0 : ((coord n a (tubePoint n δ a (t, 0))) : EuclideanSpace ℝ (Fin 4)) =
        e (coordFun (2 * Real.pi * (p.1 : ℝ) + shift n a,
          (1 - (p.2 : ℝ)) • z₀ + (p.2 : ℝ) • w)) :=
      congrArg Subtype.val ht
    rw [he _ (norm_tubePoint_lt hδ a (t, 0))] at h0
    have h1 := e.injective h0
    refine hseg p.2 ?_
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h1
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h1
    simp only [coordFun, Matrix.cons_val, tubePoint, hc, squash_zero, add_zero] at e0 e1
    exact Complex.ext (by linarith) (by linarith)
  let f : C(I × I, ↥(range ((roundChain n).toSphere a))ᶜ) :=
    ⟨fun p => ⟨g p, hmem p⟩, hg.subtype_mk _⟩
  have h : ((tube n hδ).parallelLoop a).Homotopic (Path.refl _) := by
    refine Path.homotopic_refl_of_square f (fun u => ?_) (fun s => ?_) _ (fun s => ?_)
    · refine Subtype.ext (Subtype.ext (congrArg e ?_))
      ext i
      fin_cases i <;> simp [coordFun, Real.cos_add, Real.sin_add]
    · refine Subtype.ext (Subtype.ext (congrArg e ?_))
      simp only [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
      exact coordFun_eq_of_norm_eq_four _ _ hw
    · refine Subtype.ext (Subtype.ext ?_)
      change ((coord n a (tubePoint n δ a (2 * Real.pi * s, 1))) : EuclideanSpace ℝ (Fin 4)) = _
      rw [he _ (norm_tubePoint_lt hδ a _)]
      simp [f, g, tubePoint, hc, z₀]
  rw [Tube.parallelHomology, (Path.Homotopic.Quotient.eq.2 h :)]
  exact map_one _

/-- The tube is zero-framed. -/
theorem isZeroFramed_tube (hδ : IsRadius n δ) : (tube n hδ).IsZeroFramed := by
  intro a
  have hσ : ∀ k : ℝ, squash k 1 1 = ((k / √2 : ℝ) : ℂ) := fun k => by
    rw [squash, Complex.real_smul, mul_one]
    norm_num
  refine Fin.cases ?_ (fun i => ?_) a
  · refine parallelHomology_eq_one hδ 0 Manifold.swapPairs (fun y hy => coe_coSphereCoord hy)
      (c := 0) rfl (w := 4) (by norm_num) fun u h => ?_
    have h' := congrArg Complex.re h
    simp [discRadius, hσ] at h'
    have hq : (0 : ℝ) < 2⁻¹ / √2 := by positivity
    rcases eq_or_ne (u : ℝ) 0 with hu | hu
    · rw [hu] at h'; linarith
    · have := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      nlinarith [u.2.2, mul_nonneg (sub_nonneg.2 u.2.2) hq.le]
  · set c := centre n i
    have hc : ‖c‖ = 16 / 5 := norm_centre n i
    have hsum : c.re ^ 2 + c.im ^ 2 = (16 / 5) ^ 2 := by
      rw [← hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    set L : ℝ := √(16 - c.im ^ 2) - c.re
    have hroot : √(16 - c.im ^ 2) ^ 2 = 16 - c.im ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg c.re])
    have hL : 0 < L := by
      rcases le_or_gt c.re 0 with hre | hre
      · have : 0 < √(16 - c.im ^ 2) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg c.re])
        linarith [this]
      · have : c.re < √(16 - c.im ^ 2) := (Real.lt_sqrt hre.le).2 (by nlinarith)
        linarith
    refine parallelHomology_eq_one hδ i.succ (LinearIsometryEquiv.refl ℝ _)
      (fun y hy => coe_sphereCoord hy) (c := c) rfl (w := c + (L : ℂ)) ?_ fun u h => ?_
    · rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp [L]
      nlinarith
    · have h' := congrArg Complex.re h
      simp [discRadius, hσ] at h'
      have : (0 : ℝ) < δ / √2 := div_pos hδ.pos (by positivity)
      rcases eq_or_ne (u : ℝ) 0 with hu | hu
      · rw [hu] at h'; linarith
      · have := lt_of_le_of_ne u.2.1 (Ne.symm hu)
        nlinarith [u.2.2]

end Knot.KeyChainRound

end
