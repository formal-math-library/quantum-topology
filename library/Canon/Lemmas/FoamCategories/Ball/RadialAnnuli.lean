/-
The radial annuli over a link in the shell between the unit ball and the ball of half the radius.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.FoamCategories.Ball.RadialCollar
import Canon.Lemmas.FoamCategories.Ball.RoundAnnulus
import Canon.Lemmas.FoamCategories.Ball.ShellChart
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Radial annuli

Over a link of `ℝ³`, put in the 3-sphere by the inverse stereographic projection, lie the annuli
of radii from one half to one.  They are embedded in the unit ball and oriented outwards first and
then along the link; near both spheres they are products in the radial collars, and in the radial
coordinates they are the product cobordism of the link with the two vectors of a positive basis
exchanged.

## Main definitions and results

* `FoamCat.UnitBall.annuliMap K`: the annuli, with `range_annuliMap` and `image_annuliMap_boundary`.
* `FoamCat.UnitBall.annuliFrames K`: their positive bases, with `mem_annuliFrames` and
  `swap_notMem_annuliFrames`.
* `FoamCat.UnitBall.exists_radialCollar_annuli`: the radial collars at both ends.
* `FoamCat.UnitBall.radialCollar_mem_annuli_iff`, `FoamCat.UnitBall.mem_annuliFrames_coordinates`:
  the annuli in radial coordinates.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat.UnitBall

/-- The differential of a map into the ball, read in the space. -/
theorem dVal_mfderiv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → Pt} {x : M} (hf : MDifferentiableAt I (𝓡∂ 4) f x) (v : TangentSpace I x) :
    dVal (f x) (mfderiv I (𝓡∂ 4) f x v) = mfderiv I (𝓡 4) (fun y => val (f y)) x v :=
  (DFunLike.congr_fun (mfderiv_comp x ((contMDiff_val (f x)).mdifferentiableAt (by simp)) hf) v).symm

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The components of a link of `ℝ³` as curves in the unit sphere of `ℝ⁴`. -/
def sphereCurve (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 4) := Knot.stereoInv (K i t)

/-- The curves of the sphere are periodic. -/
theorem periodic_sphereCurve (i : Fin n) : Periodic (sphereCurve K i) (2 * Real.pi) := fun t =>
  congrArg (fun x => (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))) (K.periodic i t)

/-- The velocities of the curves of the sphere are periodic. -/
theorem periodic_deriv_sphereCurve (i : Fin n) :
    Periodic (deriv (sphereCurve K i)) (2 * Real.pi) := fun t => by
  rw [← deriv_comp_add_const, funext (periodic_sphereCurve K i)]

/-- The curves of the sphere are smooth. -/
theorem contDiff_sphereCurve (i : Fin n) : ContDiff ℝ ∞ (sphereCurve K i) :=
  Knot.contDiff_coe_stereoInv.comp (K.contDiff i)

/-- The curves lie in the unit sphere. -/
theorem norm_sphereCurve (i : Fin n) (t : ℝ) : ‖sphereCurve K i t‖ = 1 := norm_eq_of_mem_sphere _

/-- The velocity of a curve of the sphere is the image of that of the link. -/
theorem deriv_sphereCurve (i : Fin n) (t : ℝ) : deriv (sphereCurve K i) t =
    fderiv ℝ (fun y => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) (K i t) (deriv (K i) t) :=
  fderiv_comp_deriv t (Knot.contDiff_coe_stereoInv.differentiable (by simp) _)
    ((K.contDiff i).differentiable (by simp) t)

/-- A point of a curve of the sphere and the velocity there are independent. -/
theorem independent_sphereCurve (i : Fin n) (t : ℝ) {a b : ℝ}
    (h : a • sphereCurve K i t + b • deriv (sphereCurve K i) t = 0) : a = 0 ∧ b = 0 := by
  have hd := ((contDiff_sphereCurve K i).differentiable (by simp) t).hasDerivAt
  have h1 := hd.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [norm_sphereCurve]))
  have horth : ⟪sphereCurve K i t, deriv (sphereCurve K i) t⟫ = 0 :=
    (mul_eq_zero.1 h1).resolve_left two_ne_zero
  have ha : a = 0 := by
    have := congrArg (fun z => ⟪sphereCurve K i t, z⟫) h
    simpa [inner_add_right, real_inner_smul_right, norm_sphereCurve, horth] using this
  rw [ha, zero_smul, zero_add] at h
  refine ⟨ha, (smul_eq_zero.1 h).resolve_right fun h0 => ?_⟩
  rw [deriv_sphereCurve] at h0
  exact K.deriv_ne_zero i t (Knot.fderiv_coe_stereoInv_injective _ (h0.trans (map_zero _).symm))

/-- The radial annuli as a map into the space: on each round annulus the sweep of a component. -/
def annuliVal (q : Sheets (Fin n) RoundAnnulus.Pt) : EuclideanSpace ℝ (Fin 4) :=
  RoundAnnulus.sweep (sphereCurve K (Sheets.index q)) (RoundAnnulus.plane q)

/-- A point of the annuli has the absolute value of its point of the plane. -/
theorem norm_annuliVal (q : Sheets (Fin n) RoundAnnulus.Pt) :
    ‖annuliVal K q‖ = ‖RoundAnnulus.plane q‖ := by
  rw [annuliVal, RoundAnnulus.sweep, norm_smul, norm_sphereCurve, mul_one, norm_norm]

/-- Near a point the annuli are the sweep of one component. -/
theorem annuliVal_eventuallyEq (q : Sheets (Fin n) RoundAnnulus.Pt) :
    annuliVal K =ᶠ[𝓝 q]
      RoundAnnulus.sweep (sphereCurve K (Sheets.index q)) ∘ RoundAnnulus.plane := by
  filter_upwards [(Sheets.isOpen_index (Sheets.index q)).mem_nhds rfl] with p hp
  rw [annuliVal, show Sheets.index p = Sheets.index q from hp]
  rfl

/-- The radial annuli are smooth in the space. -/
theorem contMDiff_annuliVal : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (annuliVal K) := fun q =>
  ((RoundAnnulus.contDiffAt_sweep (periodic_sphereCurve K _) (contDiff_sphereCurve K _)
    (RoundAnnulus.plane_ne_zero q)).contMDiffAt.comp q
      (RoundAnnulus.contMDiff_plane q)).congr_of_eventuallyEq (annuliVal_eventuallyEq K q)

/-- The differential of the annuli in the space. -/
theorem mfderiv_annuliVal (q : Sheets (Fin n) RoundAnnulus.Pt) (v : TangentSpace (𝓡∂ 2) q) :
    let z := RoundAnnulus.plane q
    let w : ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) RoundAnnulus.plane q v
    mfderiv (𝓡∂ 2) (𝓡 4) (annuliVal K) q v =
      (‖z‖ * (w / z).re) • sphereCurve K (Sheets.index q) (Complex.arg z) +
        (‖z‖ * (w / z).im) • deriv (sphereCurve K (Sheets.index q)) (Complex.arg z) := by
  intro z w
  set c := sphereCurve K (Sheets.index q)
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 4) (RoundAnnulus.sweep c) z :=
    (RoundAnnulus.contDiffAt_sweep (n := ∞) (periodic_sphereCurve K _) (contDiff_sphereCurve K _)
      (RoundAnnulus.plane_ne_zero q)).contMDiffAt.mdifferentiableAt (by simp)
  rw [(annuliVal_eventuallyEq K q).mfderiv_eq, mfderiv_comp q hs
    ((RoundAnnulus.contMDiff_plane q).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact RoundAnnulus.fderiv_sweep (periodic_sphereCurve K _)
    ((contDiff_sphereCurve K _).differentiable (by simp)) (RoundAnnulus.plane_ne_zero q) w

/-- The radial annuli as a map into the ball. -/
def annuliMap (q : Sheets (Fin n) RoundAnnulus.Pt) : Pt := retract (annuliVal K q)

/-- The radial annuli in the space. -/
theorem coe_annuliMap (q : Sheets (Fin n) RoundAnnulus.Pt) :
    (annuliMap K q : EuclideanSpace ℝ (Fin 4)) = annuliVal K q :=
  coe_retract ((norm_annuliVal K q).trans_le (RoundAnnulus.norm_plane_mem q).2)

/-- The radial annuli are smooth in the ball. -/
theorem contMDiff_annuliMap : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (annuliMap K) :=
  contMDiffOn_retract.comp_contMDiff (contMDiff_annuliVal K) fun q =>
    mem_closedBall_zero_iff.2 ((norm_annuliVal K q).trans_le (RoundAnnulus.norm_plane_mem q).2)

/-- The radial annuli are disjoint and embedded. -/
theorem injective_annuliMap : Injective (annuliMap K) := by
  intro q q' h
  have e := congrArg val h
  rw [coe_annuliMap, coe_annuliMap] at e
  have hn : ‖RoundAnnulus.plane q‖ = ‖RoundAnnulus.plane q'‖ := by
    rw [← norm_annuliVal K, e, norm_annuliVal]
  have h0 : ‖RoundAnnulus.plane q'‖ ≠ 0 := norm_ne_zero_iff.2 (RoundAnnulus.plane_ne_zero q')
  rw [annuliVal, annuliVal, RoundAnnulus.sweep, RoundAnnulus.sweep, hn] at e
  obtain ⟨hi, k, hk⟩ := K.injective
    (Knot.stereoInv_injective (Subtype.ext (smul_right_injective _ h0 e)))
  have hexp : Circle.exp (Complex.arg (RoundAnnulus.plane q)) =
      Circle.exp (Complex.arg (RoundAnnulus.plane q')) :=
    Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  have hp : RoundAnnulus.plane q = RoundAnnulus.plane q' := by
    rw [← Complex.norm_mul_exp_arg_mul_I (RoundAnnulus.plane q),
      ← Complex.norm_mul_exp_arg_mul_I (RoundAnnulus.plane q'), hn, ← Circle.coe_exp, hexp,
      Circle.coe_exp]
  rw [← Sheets.mk_index_proj q, ← Sheets.mk_index_proj q', hi,
    show Sheets.proj q = Sheets.proj q' from Subtype.ext hp]

/-- The differential of the radial annuli, read in the space. -/
theorem dVal_annuliMap (q : Sheets (Fin n) RoundAnnulus.Pt) (v : TangentSpace (𝓡∂ 2) q) :
    dVal (annuliMap K q) (mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q v) =
      mfderiv (𝓡∂ 2) (𝓡 4) (annuliVal K) q v := by
  rw [dVal_mfderiv ((contMDiff_annuliMap K).mdifferentiableAt (by simp)),
    show (fun y => val (annuliMap K y)) = annuliVal K from funext (coe_annuliMap K)]
  rfl

/-- The radial annuli are immersed. -/
theorem injective_mfderiv_annuliMap (q : Sheets (Fin n) RoundAnnulus.Pt) :
    Injective (mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q) := fun u v h => by
  have h' := (dVal_annuliMap K q u).symm.trans
    ((congrArg (dVal (annuliMap K q)) h).trans (dVal_annuliMap K q v))
  have h0 := sub_eq_zero.2 h'
  erw [← map_sub, mfderiv_annuliVal] at h0
  obtain ⟨e0, e1⟩ := independent_sphereCurve K _ _ h0
  have hz : ‖RoundAnnulus.plane q‖ ≠ 0 := norm_ne_zero_iff.2 (RoundAnnulus.plane_ne_zero q)
  have hw := (div_eq_zero_iff.1 (Complex.ext ((mul_eq_zero.1 e0).resolve_left hz)
    ((mul_eq_zero.1 e1).resolve_left hz))).resolve_right (RoundAnnulus.plane_ne_zero q)
  exact sub_eq_zero.1 ((RoundAnnulus.bijective_mfderiv_plane q).1 (hw.trans (map_zero _).symm))

/-- The annuli at a radius and a parameter of a component. -/
theorem exists_annuliVal_eq (i : Fin n) {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) (t : ℝ) :
    ∃ q : Sheets (Fin n) RoundAnnulus.Pt, Sheets.index q = i ∧ ‖RoundAnnulus.plane q‖ = ρ ∧
      (∀ g : ℝ → EuclideanSpace ℝ (Fin 4), Periodic g (2 * Real.pi) →
        g (Complex.arg (RoundAnnulus.plane q)) = g t) ∧
      annuliVal K q = ρ • sphereCurve K i t := by
  obtain ⟨q, hi, hn, he⟩ := RoundAnnulus.exists_plane_eq i hρ t
  have hg : ∀ g : ℝ → EuclideanSpace ℝ (Fin 4), Periodic g (2 * Real.pi) →
      g (Complex.arg (RoundAnnulus.plane q)) = g t := fun g h => eq_of_circleExp_eq h he
  refine ⟨q, hi, hn, hg, ?_⟩
  rw [annuliVal, RoundAnnulus.sweep, hn, hi, hg _ (periodic_sphereCurve K i)]

/-- The points of the annuli: the multiples of the points of the link in the sphere by the radii
from one half to one. -/
theorem range_annuliMap : range (annuliMap K) =
    {y : Pt | ∃ i t, ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
      (y : EuclideanSpace ℝ (Fin 4)) = ρ • sphereCurve K i t} := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, _, _, RoundAnnulus.norm_plane_mem q, coe_annuliMap K q⟩
  · rintro ⟨i, t, ρ, hρ, hy⟩
    obtain ⟨q, -, -, -, hq⟩ := exists_annuliVal_eq K i hρ t
    exact ⟨q, val_injective ((coe_annuliMap K q).trans (hq.trans hy.symm))⟩

/-- The boundary of the annuli: the link in the sphere and its half. -/
theorem image_annuliMap_boundary :
    annuliMap K '' (𝓡∂ 2).boundary (Sheets (Fin n) RoundAnnulus.Pt) =
      (link K).carrier ∪ half '' (link K).carrier := by
  have key : ∀ (ρ : ℝ), ρ ∈ Icc (1 / 2 : ℝ) 1 → (ρ = 1 / 2 ∨ ρ = 1) → ∀ i t (y : Pt),
      (y : EuclideanSpace ℝ (Fin 4)) = ρ • sphereCurve K i t →
        y ∈ annuliMap K '' (𝓡∂ 2).boundary (Sheets (Fin n) RoundAnnulus.Pt) := by
    intro ρ hρ hend i t y hy
    obtain ⟨q, -, hn, -, hq⟩ := exists_annuliVal_eq K i hρ t
    exact ⟨q, (RoundAnnulus.mem_boundary_sheets_iff q).2 (hn.symm ▸ hend),
      val_injective ((coe_annuliMap K q).trans (hq.trans hy.symm))⟩
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    set i := Sheets.index q
    set t := Complex.arg (RoundAnnulus.plane q)
    rcases (RoundAnnulus.mem_boundary_sheets_iff q).1 hq with hq | hq
    · refine Or.inr ⟨chart (K i t), mem_iUnion.2 ⟨i, t, rfl⟩, val_injective ?_⟩
      rw [coe_half, coe_annuliMap, annuliVal, RoundAnnulus.sweep, hq]
      rfl
    · refine Or.inl (mem_iUnion.2 ⟨i, t, val_injective ?_⟩)
      rw [coe_annuliMap, annuliVal, RoundAnnulus.sweep, hq, one_smul]
      rfl
  · rintro (hy | ⟨z, hz, rfl⟩)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact key 1 ⟨by norm_num, le_rfl⟩ (Or.inr rfl) i t _ (one_smul _ _).symm
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      exact key _ ⟨le_rfl, by norm_num⟩ (Or.inl rfl) i t _ (coe_half _)

/-- The positive bases of the tangent planes of the annuli: outwards, then along the link. -/
def annuliFrames : Set (TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt) :=
  {p | ∃ (q : Sheets (Fin n) RoundAnnulus.Pt) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) q)),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) q)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
      (RoundAnnulus.orientation.toFun q) ∧
    p = (⟨annuliMap K q, mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q (b 0)⟩,
      ⟨annuliMap K q, mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q (b 1)⟩)}

/-- A positive basis of the annuli is not positive in the other order. -/
theorem swap_notMem_annuliFrames : ∀ p ∈ annuliFrames K, p.swap ∉ annuliFrames K := by
  rintro p ⟨s, b, hb, rfl⟩ ⟨t, c, hc, e⟩
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
  obtain ⟨e0, e1⟩ := e
  obtain rfl : s = t := injective_annuliMap K (congrArg Bundle.TotalSpace.proj e0)
  have h0 : b 1 = c 0 := injective_mfderiv_annuliMap K s
    (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e0).2)
  have h1 : b 0 = c 1 := injective_mfderiv_annuliMap K s
    (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e1).2)
  have hpos : 0 < b.det c := (b.orientation_eq_iff_det_pos c).1 (hb.trans hc.symm)
  rw [Basis.det_apply, Matrix.det_fin_two] at hpos
  simp only [Basis.toMatrix_apply, ← h0, ← h1, Basis.repr_self] at hpos
  norm_num at hpos

/-- At the point of radius `ρ` over the parameter `t`, two vectors form a positive basis of the
annuli if, in the radial vector and the velocity of the link, their determinant is positive. -/
theorem mem_annuliFrames {i : Fin n} {t ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) {y : Pt}
    (hy : (y : EuclideanSpace ℝ (Fin 4)) = ρ • sphereCurve K i t)
    {u v : TangentSpace (𝓡∂ 4) y} {a₀ a₁ b₀ b₁ : ℝ}
    (hu : dVal y u = a₀ • sphereCurve K i t + a₁ • deriv (sphereCurve K i) t)
    (hv : dVal y v = b₀ • sphereCurve K i t + b₁ • deriv (sphereCurve K i) t)
    (hdet : 0 < a₀ * b₁ - a₁ * b₀) :
    ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt) ∈ annuliFrames K := by
  obtain ⟨q, hi, hn, hg, hq⟩ := exists_annuliVal_eq K i hρ t
  obtain rfl : annuliMap K q = y :=
    val_injective ((coe_annuliMap K q).trans (hq.trans hy.symm))
  set z := RoundAnnulus.plane q with hz_def
  have hz : z ≠ 0 := RoundAnnulus.plane_ne_zero q
  have hρ0 : ρ ≠ 0 := by linarith [hρ.1]
  let lift : ℝ → ℝ → ℂ := fun a b => ⟨a / ρ, b / ρ⟩ * z
  obtain ⟨B, hB, e0, e1⟩ := RoundAnnulus.exists_basis q (u := lift a₀ a₁) (v := lift b₀ b₁) (by
    have h : (lift a₀ a₁).re * (lift b₀ b₁).im - (lift a₀ a₁).im * (lift b₀ b₁).re =
        (a₀ * b₁ - a₁ * b₀) * ((z.re ^ 2 + z.im ^ 2) / ρ ^ 2) := by
      simp [lift]
      ring
    rw [h]
    have hz2 : 0 < z.re ^ 2 + z.im ^ 2 := by
      have h2 := Complex.normSq_pos.2 hz
      rw [Complex.normSq_apply] at h2
      nlinarith
    have hρ2 : 0 < ρ ^ 2 := lt_of_le_of_ne (sq_nonneg ρ) (pow_ne_zero 2 hρ0).symm
    positivity)
  refine ⟨q, B, hB, ?_⟩
  have hD : ∀ (a b : ℝ) (w : TangentSpace (𝓡∂ 2) q),
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) RoundAnnulus.plane q w = lift a b →
      dVal (annuliMap K q) (mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q w) =
        a • sphereCurve K i t + b • deriv (sphereCurve K i) t := by
    intro a b w hw
    rw [dVal_annuliMap, mfderiv_annuliVal, ← hz_def, hn, hi, hg _ (periodic_sphereCurve K i),
      hg _ (periodic_deriv_sphereCurve K i), show (_ / z : ℂ) = ⟨a / ρ, b / ρ⟩ from
        (congrArg (· / z) hw).trans (mul_div_cancel_right₀ _ hz),
      mul_div_cancel₀ _ hρ0, mul_div_cancel₀ _ hρ0]
  exact Prod.ext
    (congrArg (Bundle.TotalSpace.mk _)
      ((bijective_mfderiv_val _).1 (hu.trans (hD _ _ _ e0).symm)))
    (congrArg (Bundle.TotalSpace.mk _)
      ((bijective_mfderiv_val _).1 (hv.trans (hD _ _ _ e1).symm)))

/-- The complement of the halved open ball is the shell of radii from one half to one. -/
theorem compl_image_half_interior :
    (half '' (𝓡∂ 4).interior Pt)ᶜ = {q : Pt | 1 / 2 ≤ ‖(q : EuclideanSpace ℝ (Fin 4))‖} := by
  rw [image_half_interior]
  ext q
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt]

/-- The annuli lie in the shell. -/
theorem range_annuliMap_subset : range (annuliMap K) ⊆ (half '' (𝓡∂ 4).interior Pt)ᶜ := by
  rw [compl_image_half_interior, range_annuliMap]
  rintro y ⟨i, t, ρ, hρ, hy⟩
  rw [mem_ofPred_eq, hy, norm_smul, norm_sphereCurve K i, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) hρ.1)]
  exact hρ.1

/-- Near the sphere of radius `a` the annuli are a product in the radial collar with the radii
`a + b t`: the collar meets them in the product over the curves `γ` of radius `a`, and `s` times
the collar direction followed by the velocity is positive, if `s * b` is. -/
theorem exists_radialCollar_annuli {a b ε s : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hε : 0 < ε)
    (hs : 0 < s * b) (hrad : ∀ t ∈ Ico 0 ε, a + b * t ∈ Icc (1 / 2 : ℝ) 1)
    (hside : ∀ r ∈ Icc (1 / 2 : ℝ) 1, 0 ≤ (r - a) / b) {γ : Fin n → ℝ → Pt}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i))
    (hval : ∀ i t, (γ i t : EuclideanSpace ℝ (Fin 4)) = a • sphereCurve K i t) :
    let A : Set Pt := {q | 1 / 2 ≤ ‖(q : EuclideanSpace ℝ (Fin 4))‖}
    let D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := univ ×ˢ Ico 0 ε
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ (radialCollar a b) D ∧
      InjOn (radialCollar a b) D ∧
      (∀ q ∈ D, Bijective
        (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (radialCollar a b) D q)) ∧
      radialCollar a b '' (univ ×ˢ {0}) = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ = a} ∧
      radialCollar a b '' D ⊆ A ∧
      (∀ x ∈ {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ = a},
        radialCollar a b '' D ∈ 𝓝[A] x) ∧
      range (annuliMap K) ∩ radialCollar a b '' D =
        radialCollar a b '' {q | q ∈ D ∧ ∃ i t, radialCollar a b (q.1, 0) = γ i t} ∧
      ∀ p i t, radialCollar a b (p, 0) = γ i t →
        ((⟨γ i t, s • mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (radialCollar a b) D (p, 0)
              (0, (1 : ℝ))⟩,
          ⟨γ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (γ i) t (1 : ℝ)⟩) :
            TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt) ∈ annuliFrames K := by
  intro A D
  have hb : b ≠ 0 := fun h => by simp [h] at hs
  have ha0 : a ≠ 0 := by linarith [ha.1]
  have hJ : ∀ t ∈ Ico 0 ε, 0 < a + b * t ∧ a + b * t ≤ 1 := fun t ht =>
    ⟨by linarith [(hrad t ht).1], (hrad t ht).2⟩
  have hJu : UniqueDiffOn ℝ (Ico 0 ε) := uniqueDiffOn_Ico 0 ε
  have h0 : (0 : ℝ) ∈ Ico 0 ε := left_mem_Ico.2 hε
  have hcoe : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (τ : ℝ), τ ∈ Ico 0 ε →
      (radialCollar a b (p, τ) : EuclideanSpace ℝ (Fin 4)) =
        (a + b * τ) • (p : EuclideanSpace ℝ (Fin 4)) := fun p τ hτ =>
    coe_radialCollar (q := (p, τ)) (hJ τ hτ).1.le (hJ τ hτ).2
  have hfoot : ∀ p i t, radialCollar a b (p, 0) = γ i t ↔
      (p : EuclideanSpace ℝ (Fin 4)) = sphereCurve K i t := by
    intro p i t
    constructor
    · intro e
      have e' := congrArg val e
      rw [hcoe p 0 h0, hval, mul_zero, add_zero] at e'
      exact smul_right_injective _ ha0 e'
    · intro e
      exact val_injective (by rw [hcoe p 0 h0, hval, mul_zero, add_zero, e])
  refine ⟨contMDiffOn_radialCollar hJ, injOn_radialCollar hb hJ,
    fun q hq => bijective_mfderivWithin_radialCollar hb hJ hJu hq, ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [image_radialCollar fun t ht => hJ t ((mem_singleton_iff.1 ht).symm ▸ h0)]
    simp
  · rw [image_radialCollar hJ]
    rintro y ⟨t, ht, hy⟩
    exact (hrad t ht).1.trans_eq hy.symm
  · have hU : IsOpen {y : Pt | |‖(y : EuclideanSpace ℝ (Fin 4))‖ - a| < |b| * ε} :=
      isOpen_lt ((contMDiff_val.continuous.norm.sub continuous_const).abs) continuous_const
    have hxU : x ∈ {y : Pt | |‖(y : EuclideanSpace ℝ (Fin 4))‖ - a| < |b| * ε} := by
      rw [mem_ofPred_eq, show ‖(x : EuclideanSpace ℝ (Fin 4))‖ = a from hx, sub_self, abs_zero]
      exact mul_pos (abs_pos.2 hb) hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with y hy hyA
    rw [image_radialCollar hJ]
    refine ⟨(‖(y : EuclideanSpace ℝ (Fin 4))‖ - a) / b,
      ⟨hside _ ⟨hyA, norm_val_le y⟩, ?_⟩, ?_⟩
    · have := (div_lt_iff₀' (abs_pos.2 hb)).2 hy
      rw [← abs_div] at this
      exact lt_of_le_of_lt (le_abs_self _) this
    · field_simp
      ring
  · ext y
    constructor
    · rintro ⟨hy, ⟨p, τ⟩, hq, rfl⟩
      refine ⟨(p, τ), ⟨hq, ?_⟩, rfl⟩
      rw [range_annuliMap] at hy
      obtain ⟨i, t, ρ, hρ, e⟩ := hy
      rw [hcoe p τ hq.2] at e
      refine ⟨i, t, (hfoot p i t).2 ?_⟩
      have hn := congrArg norm e
      rw [norm_radial p (hJ τ hq.2).1.le, norm_smul, norm_sphereCurve K i,
        mul_one, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) hρ.1)] at hn
      rw [hn] at e
      exact smul_right_injective _ (by linarith [hρ.1] : ρ ≠ 0) e
    · rintro ⟨⟨p, τ⟩, ⟨hq, i, t, e⟩, rfl⟩
      refine ⟨?_, mem_image_of_mem _ hq⟩
      rw [range_annuliMap]
      exact ⟨i, t, a + b * τ, hrad τ hq.2, by rw [hcoe p τ hq.2, (hfoot p i t).1 e]⟩
  · intro p i t e
    refine mem_annuliFrames K (i := i) (t := t) ha (hval i t)
      (a₀ := s * b) (a₁ := 0) (b₀ := 0) (b₁ := a) ?_ ?_ ?_
    · rw [zero_smul, add_zero, mul_smul]
      refine ((dVal (γ i t)).map_smul _ _).trans (congrArg (s • ·) ?_)
      rw [← e]
      refine (dVal_mfderivWithin_radialCollar hJ hJu (p := p) h0 0 1).trans ?_
      rw [map_zero, smul_zero, zero_add, mul_one, (hfoot p i t).1 e]
    · rw [zero_smul, zero_add]
      refine (dVal_mfderiv ((hγ i).mdifferentiableAt (by simp)) _).trans ?_
      rw [show (fun u => val (γ i u)) = fun u => a • sphereCurve K i u from funext (hval i),
        mfderiv_eq_fderiv]
      change (fderiv ℝ (fun u => a • sphereCurve K i u) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (1 : ℝ) = _
      exact fderiv_apply_one_eq_deriv.trans ((((contDiff_sphereCurve K i).differentiable
        (by simp)) t).hasDerivAt.const_smul a).deriv
    · linarith [mul_pos hs (show (0 : ℝ) < a by linarith [ha.1])]

/-- A point of the radial coordinates lies on the annuli exactly when its sphere point lies on
the link. -/
theorem radialCollar_mem_annuli_iff (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    radialCollar (1 / 2) (1 / 2) (p, t) ∈ range (annuliMap K) ↔
      ∃ i s, Knot.stereoInv (K i s) = p := by
  rw [range_annuliMap, mem_ofPred_eq,
    coe_radialCollar (q := (p, t)) (shell_radius ht).1.le (shell_radius ht).2]
  constructor
  · rintro ⟨i, s, ρ, hρ, e⟩
    have hn := congrArg norm e
    rw [norm_radial p (shell_radius ht).1.le, norm_smul, norm_sphereCurve K i,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) hρ.1)] at hn
    dsimp only at e
    rw [hn] at e
    exact ⟨i, s, Subtype.ext (smul_right_injective _ (by linarith [hρ.1] : ρ ≠ 0) e).symm⟩
  · rintro ⟨i, s, rfl⟩
    exact ⟨i, s, _, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

/-- In the radial coordinates the images of a positive basis of the product cobordism, taken in
the other order, are a positive basis of the annuli. -/
theorem mem_annuliFrames_coordinates {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : Knot.IsPositiveChart (Knot.LinkCobordism.cylinder K).carrier
      (Knot.LinkCobordism.cylinder K).coframe V φ)
    {v : ℝ × ℝ} (hv : v ∈ V) (ht : (φ v).2 ∈ Ioo (0 : ℝ) 1) :
    let F : ℝ × ℝ → Pt := fun w =>
      retract (((1 + (φ w).2) / 2) • (Knot.stereoInv (φ w).1 : EuclideanSpace ℝ (Fin 4)))
    ((⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((0, 1) : ℝ × ℝ)⟩,
      ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((1, 0) : ℝ × ℝ)⟩) :
        TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt) ∈ annuliFrames K := by
  intro F
  set S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun x =>
    (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun w => ((1 + (φ w).2) / 2) • S (φ w).1
  have hφd : DifferentiableAt ℝ φ v :=
    ((hφ.2.1 v hv).contDiffAt (hφ.1.mem_nhds hv)).differentiableAt (by simp)
  set O : Set (ℝ × ℝ) := {w | w ∈ V ∧ (φ w).2 ∈ Ioo (0 : ℝ) 1}
  have hO : IsOpen O := (continuous_snd.comp_continuousOn hφ.2.1.continuousOn).isOpen_inter_preimage
    hφ.1 isOpen_Ioo
  have hGmaps : MapsTo G O (closedBall 0 1) := by
    rintro w ⟨-, hw⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [hw.1])]
    linarith [hw.2]
  have hG : ContDiffOn ℝ ∞ G O := by
    have h2 : ContDiffOn ℝ ∞ φ O := hφ.2.1.mono fun w hw => hw.1
    exact ((contDiffOn_const.add (contDiff_snd.comp_contDiffOn h2)).div_const 2).smul
      (Knot.contDiff_coe_stereoInv.comp_contDiffOn (contDiff_fst.comp_contDiffOn h2))
  have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v :=
    ((contMDiffOn_retract.comp hG.contMDiffOn hGmaps) v ⟨hv, ht⟩ |>.contMDiffAt
      (hO.mem_nhds ⟨hv, ht⟩)).mdifferentiableAt (by simp)
  have hFG : (fun w => val (F w)) =ᶠ[𝓝 v] G := by
    filter_upwards [hO.mem_nhds ⟨hv, ht⟩] with w hw
    exact coe_retract (mem_closedBall_zero_iff.1 (hGmaps hw))
  have hdF : ∀ e : ℝ × ℝ, dVal (F v) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v e) = fderiv ℝ G v e :=
    fun e => by
      refine (dVal_mfderiv hF _).trans ?_
      have h := hFG.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 4)
      rw [mfderiv_eq_fderiv (f := G)] at h
      exact DFunLike.congr_fun h e
  have hmem : (φ v).1 ∈ K.carrier := by
    obtain ⟨U, -, hU⟩ := hφ.2.2.2.1 V subset_rfl hφ.1
    exact (hU ▸ mem_image_of_mem φ hv : φ v ∈ _ ∩ U).1
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hmem
  have hχ := Knot.isPositiveChart_cylinderMap K (Knot.LinkCobordism.cylinder K).coframe i
    isOpen_univ s le_rfl (fun τ _ u => by
      change 0 < Knot.wedge (Knot.collarCoframe (K.velocityAt (K i u))) _ _
      rw [K.velocityAt_apply]
      exact Knot.wedge_collarCoframe_pos (K.deriv_ne_zero i u))
  obtain ⟨a, b, c, d, hdet, e1, e2⟩ := hφ.exists_fderiv_eq hχ hv (r := (s, (φ v).2))
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩
    (Prod.ext hs.symm rfl)
  rw [K.fderiv_cylinderMap_fst, K.fderiv_cylinderMap_snd] at e1 e2
  have hS : S (φ v).1 = sphereCurve K i s := congrArg S hs.symm
  have hG' : ∀ e, fderiv ℝ G v e = ((fderiv ℝ φ v e).2 / 2) • sphereCurve K i s +
      ((1 + (φ v).2) / 2) • fderiv ℝ S (K i s) (fderiv ℝ φ v e).1 := fun e => by
    have hS' := (Knot.contDiff_coe_stereoInv.differentiable (by simp) (φ v).1).hasFDerivAt
    have h1 := ((hφd.hasFDerivAt.snd.const_add 1).mul_const (2⁻¹ : ℝ)).smul
      (hS'.comp v hφd.hasFDerivAt.fst)
    have h2 : G = fun w => ((1 + (φ w).2) * 2⁻¹) • S (φ w).1 := by
      funext w
      simp only [G, div_eq_mul_inv]
    rw [h2, HasFDerivAt.fderiv (f := fun w => ((1 + (φ w).2) * 2⁻¹) • S (φ w).1) h1, hs,
      ← hS, add_comm]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, div_eq_mul_inv,
      mul_comm (2⁻¹ : ℝ)]
    rfl
  have hy : (F v : EuclideanSpace ℝ (Fin 4)) = ((1 + (φ v).2) / 2) • sphereCurve K i s :=
    hFG.self_of_nhds.trans (congrArg (((1 + (φ v).2) / 2) • ·) hS)
  have hvel : fderiv ℝ S (K i s) (deriv (K i) s) = deriv (sphereCurve K i) s :=
    (deriv_sphereCurve K i s).symm
  refine mem_annuliFrames K ⟨by linarith [ht.1], by linarith [ht.2]⟩ hy
    (a₀ := d / 2) (a₁ := (1 + (φ v).2) / 2 * b) (b₀ := c / 2) (b₁ := (1 + (φ v).2) / 2 * a)
    ?_ ?_ ?_
  · rw [hdF, hG', e2]
    simp [hvel, mul_smul]
  · rw [hdF, hG', e1]
    simp [hvel, mul_smul]
  · have h : d / 2 * ((1 + (φ v).2) / 2 * a) - (1 + (φ v).2) / 2 * b * (c / 2) =
        (1 + (φ v).2) / 4 * (a * d - b * c) := by ring
    rw [h]
    exact mul_pos (by linarith [ht.1]) hdet

/-- The images of a positive basis of the product cobordism, taken in the same order, are not
everywhere a positive basis of the annuli. -/
theorem exists_notMem_annuliFrames_coordinates (i : Fin n) :
    ∃ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (v : ℝ × ℝ),
      Knot.IsPositiveChart (Knot.LinkCobordism.cylinder K).carrier
        (Knot.LinkCobordism.cylinder K).coframe V φ ∧ v ∈ V ∧ (φ v).2 ∈ Ioo (0 : ℝ) 1 ∧
      let F : ℝ × ℝ → Pt := fun w =>
        retract (((1 + (φ w).2) / 2) • (Knot.stereoInv (φ w).1 : EuclideanSpace ℝ (Fin 4)))
      ((⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((1, 0) : ℝ × ℝ)⟩,
        ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((0, 1) : ℝ × ℝ)⟩) :
          TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt) ∉ annuliFrames K := by
  have hχ := Knot.isPositiveChart_cylinderMap K (Knot.LinkCobordism.cylinder K).coframe i
    isOpen_univ 0 le_rfl (fun τ _ u => by
      change 0 < Knot.wedge (Knot.collarCoframe (K.velocityAt (K i u))) _ _
      rw [K.velocityAt_apply]
      exact Knot.wedge_collarCoframe_pos (K.deriv_ne_zero i u))
  have hv : ((0, 1 / 2) : ℝ × ℝ) ∈ Ioo (0 - Real.pi) (0 + Real.pi) ×ˢ (univ : Set ℝ) :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  exact ⟨_, _, (0, 1 / 2), hχ, hv, ht,
    swap_notMem_annuliFrames K _ (mem_annuliFrames_coordinates K hχ hv ht)⟩

end FoamCat.UnitBall

end
