/-
The twist along a sphere in a 3-manifold.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SphereShell
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The twist along a sphere

The concentric spheres near the unit sphere of `ℝ³` are turned about the third axis, by an angle
that goes from `0` to `2π` when the radius grows.  In the coordinates about a sphere in a 3-manifold
this is a diffeomorphism, and it does not change the classes of maps to the circle.

## Main definitions

* `InstantonKnot.mulAxis c`: the first two coordinates are multiplied by the complex number `c`.
* `InstantonKnot.shellTurn a`: every sphere about the origin is turned, the one of radius `r` by
  `a (r ^ 2)`.

## Main results

* `InstantonKnot.IsSphereShell.exists_shellTwist`: the diffeomorphism.
* `InstantonKnot.IsSphereShell.sameClassOn_comp`: it keeps the classes of maps to the circle.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The first two coordinates, as a complex number, are multiplied by `c`. -/
def mulAxis (c : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(c * ⟨x 0, x 1⟩).re, (c * ⟨x 0, x 1⟩).im, x 2]

/-- The multiplications compose. -/
theorem mulAxis_mulAxis (c c' : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    mulAxis c (mulAxis c' x) = mulAxis (c * c') x := by
  ext i
  fin_cases i <;> simp [mulAxis] <;> ring

/-- The multiplication by one is the identity. -/
theorem mulAxis_one (x : EuclideanSpace ℝ (Fin 3)) : mulAxis 1 x = x := by
  ext i
  fin_cases i <;> simp [mulAxis]

/-- The multiplication by a number of norm one keeps the norm. -/
theorem norm_mulAxis {c : ℂ} (hc : ‖c‖ = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖mulAxis c x‖ = ‖x‖ := by
  have h : c.re ^ 2 + c.im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_im c, hc]
    ring
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [mulAxis, Fin.sum_univ_three]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

/-- The multiplication is smooth in the number and the point. -/
theorem contDiff_mulAxis :
    ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => mulAxis p.1 p.2 := by
  have hr : ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => p.1.re :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have hi : ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => p.1.im :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => p.2 j := by
    fun_prop
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hr.mul (h 0)).sub (hi.mul (h 1))
  · exact (hr.mul (h 1)).add (hi.mul (h 0))
  · exact h 2

/-- Every sphere about the origin is turned about the third axis, the one of radius `r` by the angle
`a (r ^ 2)`. -/
def shellTurn (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mulAxis (Complex.exp (a (‖x‖ ^ 2) * Complex.I)) x

/-- The turn keeps the norm. -/
theorem norm_shellTurn (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖shellTurn a x‖ = ‖x‖ :=
  norm_mulAxis (Complex.norm_exp_ofReal_mul_I _) x

/-- The turn by a smooth angle is smooth. -/
theorem contDiff_shellTurn {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (shellTurn a) :=
  contDiff_mulAxis.comp (((Complex.ofRealCLM.contDiff.comp
    (ha.comp (contDiff_norm_sq ℝ))).mul contDiff_const).cexp.prodMk contDiff_id)

/-- The turn by a continuous angle is continuous. -/
theorem continuous_shellTurn {a : ℝ → ℝ} (ha : Continuous a) : Continuous (shellTurn a) :=
  contDiff_mulAxis.continuous.comp (((Complex.continuous_ofReal.comp
    (ha.comp (by fun_prop))).mul continuous_const).cexp.prodMk continuous_id)

/-- Turns by opposite angles are inverse to each other. -/
theorem shellTurn_shellTurn {a b : ℝ → ℝ} (h : ∀ s, a s + b s = 0)
    (x : EuclideanSpace ℝ (Fin 3)) : shellTurn a (shellTurn b x) = x := by
  have h1 : shellTurn a (shellTurn b x) =
      mulAxis (Complex.exp (a (‖x‖ ^ 2) * Complex.I)) (shellTurn b x) := by
    rw [shellTurn, norm_shellTurn]
  rw [h1, shellTurn, mulAxis_mulAxis, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, h,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mulAxis_one]

/-- A turn by a multiple of `2π` fixes the point. -/
theorem shellTurn_of_exp_eq_one {a : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : Complex.exp (a (‖x‖ ^ 2) * Complex.I) = 1) : shellTurn a x = x := by
  rw [shellTurn, h, mulAxis_one]

/-- The distance from the unit sphere, by the square of the norm. -/
theorem abs_norm_sub_one_le (x : EuclideanSpace ℝ (Fin 3)) : |‖x‖ - 1| ≤ |‖x‖ ^ 2 - 1| := by
  rw [show ‖x‖ ^ 2 - 1 = (‖x‖ - 1) * (‖x‖ + 1) by ring, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _)
    ((le_abs_self _).trans' (by linarith [norm_nonneg x]))

/-- A closed shell about the unit sphere is compact. -/
theorem isCompact_shell (κ : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 3) | |‖x‖ ^ 2 - 1| ≤ κ} := by
  refine isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
    ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := κ + 1)).subset
      fun x hx => mem_closedBall_zero_iff.2 ?_)
  linarith [(abs_le.1 ((abs_norm_sub_one_le x).trans hx)).2]

/-- A map of a shell to the circle has an angle. -/
theorem exists_shellAngle {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hf : ContinuousOn f {x | |‖x‖ - 1| ≤ r}) (h1 : ∀ x, |‖x‖ - 1| ≤ r → ‖f x‖ = 1) :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn u {x | |‖x‖ - 1| ≤ r} ∧
      ∀ x, |‖x‖ - 1| ≤ r → f x = Complex.exp (u x * Complex.I) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : SimplyConnectedSpace S := EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  have : SimplyConnectedSpace (S × ℝ) := SimplyConnectedSpace.prod
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  let e : S × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => (1 + max (-r) (min r p.2)) • p.1.1
  have he : Continuous e := by fun_prop
  have her : ∀ p, |‖e p‖ - 1| ≤ r := fun p => by
    have h2 : -r ≤ max (-r) (min r p.2) := le_max_left _ _
    have h3 : max (-r) (min r p.2) ≤ r := max_le (by linarith) (min_le_left _ _)
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg (by linarith),
      add_sub_cancel_left]
    exact abs_le.2 ⟨h2, h3⟩
  let g : C(S × ℝ, Circle) := ⟨fun p => ⟨f (e p), mem_sphere_zero_iff_norm.2 (h1 _ (her p))⟩,
    (hf.comp_continuous he her).subtype_mk _⟩
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := (NormedSpace.sphere_nonempty (x := 0)).2 zero_le_one
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g
    (⟨x₀, hx₀⟩, 0) (Complex.arg (g (⟨x₀, hx₀⟩, 0))) (Circle.exp_arg _)
  have hL' : ∀ p, (g p : ℂ) = Complex.exp (L p * Complex.I) := fun p => by
    rw [← Circle.coe_exp]
    exact congrArg Subtype.val (congrFun hL p).symm
  have hpos : ∀ x : EuclideanSpace ℝ (Fin 3), |‖x‖ - 1| ≤ r → ‖x‖ ≠ 0 := fun x hx => by
    linarith [(abs_le.1 hx).1]
  have hS : ∀ x : EuclideanSpace ℝ (Fin 3), |‖x‖ - 1| ≤ r → ‖x‖⁻¹ • x ∈ S := fun x hx =>
    mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos x hx)])
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    if hx : |‖x‖ - 1| ≤ r then L (⟨_, hS x hx⟩, ‖x‖ - 1) else 0
  have hu : ∀ x (hx : |‖x‖ - 1| ≤ r), u x = L (⟨_, hS x hx⟩, ‖x‖ - 1) := fun x hx => dif_pos hx
  refine ⟨u, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun x : {x : EuclideanSpace ℝ (Fin 3) | |‖x‖ - 1| ≤ r} =>
        L (⟨_, hS x.1 x.2⟩, ‖x.1‖ - 1) := by
      refine L.continuous.comp (.prodMk (.subtype_mk ?_ _) (by fun_prop))
      exact ((continuous_norm.comp continuous_subtype_val).inv₀ fun x => hpos x.1 x.2).smul
        continuous_subtype_val
    exact hc.congr fun x => (hu x.1 x.2).symm
  · rw [hu x hx, ← hL']
    show f x = f ((1 + max (-r) (min r (‖x‖ - 1))) • ‖x‖⁻¹ • x)
    rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1, add_sub_cancel, smul_smul,
      mul_inv_cancel₀ (hpos x hx), one_smul]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {β : EuclideanSpace ℝ (Fin 3) → Y}
  {δ κ : ℝ} {a : ℝ → ℝ}

/-- **The twist along a sphere.**  The concentric spheres are turned by angles which are multiples
of `2π` at some distance from the unit sphere. -/
theorem IsSphereShell.exists_shellTwist (hβ : IsSphereShell o β δ) (ha : ContDiff ℝ ∞ a)
    (hκ : κ < δ) (h1 : ∀ s, κ < |s - 1| → Complex.exp (a s * Complex.I) = 1) :
    ∃ Θ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, (∀ x, |‖x‖ - 1| < δ → Θ (β x) = β (shellTurn a x)) ∧
      ∀ y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}, Θ y = y := by
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {x | |‖x‖ - 1| < δ} with hW
  have hWo : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  set C : Set (EuclideanSpace ℝ (Fin 3)) := {x | |‖x‖ ^ 2 - 1| ≤ κ} with hC
  have hCW : C ⊆ W := fun x hx => ((abs_norm_sub_one_le x).trans hx).trans_lt hκ
  have hmaps : ∀ b : ℝ → ℝ, MapsTo (shellTurn b) W W := fun b x hx => by
    show |‖shellTurn b x‖ - 1| < δ
    rwa [norm_shellTurn]
  have hid : ∀ b : ℝ → ℝ, (∀ s, κ < |s - 1| → Complex.exp (b s * Complex.I) = 1) →
      ∀ x ∉ C, shellTurn b x = x := fun b hb x hx =>
    shellTurn_of_exp_eq_one (hb _ (not_le.1 hx))
  have hsm : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b →
      (∀ s, κ < |s - 1| → Complex.exp (b s * Complex.I) = 1) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.implantOn β W (shellTurn b)) := fun b hb hb1 =>
    (Manifold.contMDiff_implantOn (V := ℝ) hWo hβ.isLocalDiffeomorphAt hβ.injOn (isCompact_shell κ)
      hCW ((contDiff_shellTurn hb).comp contDiff_snd) (fun _ => hid b hb1) fun _ => hmaps b).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have ha' : ∀ s, κ < |s - 1| → Complex.exp ((-a) s * Complex.I) = 1 := fun s hs => by
    rw [Pi.neg_apply, Complex.ofReal_neg, neg_mul, Complex.exp_neg, h1 s hs, inv_one]
  have hinv : ∀ b c : ℝ → ℝ, (∀ s, b s + c s = 0) → ∀ y,
      Manifold.implantOn β W (shellTurn b) (Manifold.implantOn β W (shellTurn c) y) = y := by
    intro b c h y
    by_cases hy : y ∈ β '' W
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [Manifold.implantOn_apply hβ.injOn _ hx, Manifold.implantOn_apply hβ.injOn _ (hmaps c hx),
        shellTurn_shellTurn h]
    · rw [Manifold.implantOn_of_notMem _ hy, Manifold.implantOn_of_notMem _ hy]
  exact ⟨⟨⟨_, _, hinv (-a) a fun s => neg_add_cancel _, hinv a (-a) fun s => add_neg_cancel _⟩,
    hsm a ha h1, hsm (-a) ha.neg ha'⟩, fun x hx => Manifold.implantOn_apply hβ.injOn _ hx,
    fun y hy => Manifold.implantOn_of_notMem_image hβ.injOn (hid a h1) hy⟩

/-- **The twist along a sphere keeps the classes of maps to the circle.** -/
theorem IsSphereShell.sameClassOn_comp (hβ : IsSphereShell o β δ) (ha : Continuous a) (hκ0 : 0 < κ)
    (hκ : κ < δ) (h1 : ∀ s, κ < |s - 1| → Complex.exp (a s * Complex.I) = 1) {Θ : Y → Y}
    (hΘ : ∀ x, |‖x‖ - 1| < δ → Θ (β x) = β (shellTurn a x))
    (hΘ1 : ∀ y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}, Θ y = y) {η : Y → ℂ} (hη : Continuous η)
    (hη1 : ∀ y, ‖η y‖ = 1) : SameClassOn univ η (η ∘ Θ) := by
  obtain ⟨r, hκr, hrδ⟩ := exists_between hκ
  have hcl : ∀ x : EuclideanSpace ℝ (Fin 3), |‖x‖ - 1| ≤ r → |‖x‖ - 1| < δ := fun x hx =>
    hx.trans_lt hrδ
  obtain ⟨u, huc, hu⟩ := exists_shellAngle (f := η ∘ β) (hκ0.trans hκr) (hrδ.trans hβ.lt_one)
    (fun x hx => (hη.continuousAt.comp
      (hβ.isLocalDiffeomorphAt x (hcl x hx)).contMDiffAt.continuousAt).continuousWithinAt)
    fun x _ => hη1 _
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {x | |‖x‖ - 1| < r}
  have hWo : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have hloc : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ β x := fun x hx =>
    hβ.isLocalDiffeomorphAt x (hcl x (le_of_lt hx))
  have hinj : InjOn β W := hβ.injOn.mono fun x hx => hcl x (le_of_lt hx)
  have hCW : {x : EuclideanSpace ℝ (Fin 3) | |‖x‖ ^ 2 - 1| ≤ κ} ⊆ W := fun x hx =>
    ((abs_norm_sub_one_le x).trans hx).trans_lt hκr
  have hturn : ∀ x ∈ W, shellTurn a x ∈ W := fun x hx => by
    show |‖shellTurn a x‖ - 1| < r
    rwa [norm_shellTurn]
  have huW : ∀ x ∈ W, ContinuousAt u x := fun x hx =>
    huc.continuousAt (Filter.mem_of_superset (hWo.mem_nhds hx)
      fun x (hx : |‖x‖ - 1| < r) => show |‖x‖ - 1| ≤ r from hx.le)
  classical
  let h : Y → ℝ := fun y => if y ∈ β '' W then
    u (shellTurn a (Function.invFunOn β W y)) - u (Function.invFunOn β W y) else 0
  have hh : ∀ x ∈ W, h (β x) = u (shellTurn a x) - u x := fun x hx => by
    simp only [h]
    rw [if_pos (mem_image_of_mem β hx), hinj.leftInvOn_invFunOn hx]
  have hh0 : ∀ y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}, h y = 0 := fun y hy => by
    by_cases hyW : y ∈ β '' W
    · obtain ⟨x, hx, rfl⟩ := hyW
      rw [hh x hx, shellTurn_of_exp_eq_one (h1 _ (not_le.1 fun hx' => hy ⟨x, hx', rfl⟩)), sub_self]
    · exact if_neg hyW
  refine ⟨h, (continuous_iff_continuousAt.2 fun y => ?_).continuousOn, fun y _ => ?_⟩
  · by_cases hyW : y ∈ β '' W
    · have hyo := (Manifold.isOpen_image_of_isLocalDiffeomorphAt hWo hloc).mem_nhds hyW
      obtain ⟨x, hx, rfl⟩ := hyW
      have hi : ContinuousAt (Function.invFunOn β W) (β x) :=
        (Manifold.isLocalDiffeomorphAt_invFunOn hWo hinj hx (hloc x hx)).contMDiffAt.continuousAt
      have hix : Function.invFunOn β W (β x) = x := hinj.leftInvOn_invFunOn hx
      have hc : ContinuousAt (fun x => u (shellTurn a x) - u x) x :=
        (ContinuousAt.comp (huW _ (hturn x hx)) (continuous_shellTurn ha).continuousAt).sub
          (huW x hx)
      refine ContinuousAt.congr (f := (fun x => u (shellTurn a x) - u x) ∘ Function.invFunOn β W)
        (ContinuousAt.comp (by rwa [hix]) hi) ?_
      filter_upwards [hyo] with y hy
      exact (if_pos hy).symm
    · have hyC : y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ} := fun hy => hyW (image_mono hCW hy)
      refine ContinuousAt.congr (f := fun _ => 0) continuousAt_const ?_
      filter_upwards [(Manifold.isClosed_image_of_isLocalDiffeomorphAt hloc (isCompact_shell κ)
        hCW).isOpen_compl.mem_nhds hyC] with y hy
      exact (hh0 y hy).symm
  · by_cases hyW : y ∈ β '' W
    · obtain ⟨x, hx, rfl⟩ := hyW
      have e : ∀ x ∈ W, η (β x) = Complex.exp (u x * Complex.I) := fun x hx => hu x (le_of_lt hx)
      rw [hh x hx, Function.comp_apply, hΘ x (hcl x (le_of_lt hx)), e _ (hturn x hx), e x hx,
        ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]
    · have hyC : y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ} := fun hy => hyW (image_mono hCW hy)
      rw [hh0 y hyC, Function.comp_apply, hΘ1 y hyC, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, mul_one]

end FurtherProofs.InstantonKnot

end
