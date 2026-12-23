/-
The tubes about the two circles of the handle of a sheet are not good.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SheetHandle
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.SlabTube
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Surface.CurveSystem
import Mathlib.RingTheory.Complex

/-!
# The parity of the handle of a sheet

The tube about a circle of the torus is turned along the circle twice, by its normal coordinates and
by the logarithmic ones.  So the frames along the circle are contractible, and no tube about it
which comes from the handle is good.

## Main results

* `HandleCalculus.Gompf.torusTube_add`: the tube about the torus is turned along it.
* `HandleCalculus.Gompf.tubeParity_sheetHandle`: the parity of the two tubes of the handle.
-/

open Set Function Complex Module OpenPartialHomeomorph Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace HandleCalculus.Gompf

/-- **The tube is turned along the torus.** -/
theorem torusTube_add (a : ℂ) (p : ℂ × ℂ) : torusTube ((a, 0) + p) =
    (exp (a.im * I), exp (a.re * I)) * torusTube ((1, exp ((a.re + a.im) * I)) * p) := by
  have h1 : torusTurn ((a, 0) + p) = torusTurn ((1, exp ((a.re + a.im) * I)) * p) := by
    have h2 : ‖exp ((a.re + a.im) * I)‖ = 1 := by
      rw [← ofReal_add, norm_exp_ofReal_mul_I]
    simp only [torusTurn, univUnitBall_apply, Prod.fst_add, Prod.snd_add, Prod.fst_mul,
      Prod.snd_mul, zero_add, one_mul, norm_mul, h2, add_re, add_im]
    rw [← mul_smul_comm, ← mul_assoc, ← exp_add]
    push_cast
    ring_nf
  refine Prod.ext ?_ ?_ <;> refine .trans ?_ (exp_add _ _) <;> refine congrArg exp ?_ <;>
    simp [torusLog, h1] <;> ring

/-! ### Linear maps of positive determinant -/

/-- The linear maps of positive determinant. -/
private abbrev Positive : Type :=
  {L : ℂ × ℂ →L[ℝ] ℂ × ℂ // 0 < L.det}

private instance : PathConnectedSpace Positive := by
  let b : Basis (Fin 2 ⊕ Fin 2) ℝ (ℂ × ℂ) := basisOneI.prod basisOneI
  have : PathConnectedSpace ↥(Matrix.DetPos (Fin 2 ⊕ Fin 2)) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  let T : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →ₗ[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toLin b b).toLinearMap
  have h : ∀ A, (T A).det = A.det := fun A => LinearMap.det_toLin b A
  refine Surjective.pathConnectedSpace (f := fun A : ↥(Matrix.DetPos (Fin 2 ⊕ Fin 2)) =>
    (⟨T A, (h A).symm ▸ A.2⟩ : Positive)) (fun L => ⟨⟨LinearMap.toMatrix b b L.1, ?_⟩, ?_⟩)
    ((T.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  · exact L.2.trans_eq (LinearMap.det_toMatrix b _).symm
  · exact Subtype.ext (ContinuousLinearMap.coe_injective (Matrix.toLin_toMatrix b b _))

private theorem det_mul_pos {χ : ℂ × ℂ} (h1 : χ.1 ≠ 0) (h2 : χ.2 ≠ 0) :
    0 < (ContinuousLinearMap.mul ℝ (ℂ × ℂ) χ).det := by
  have h := LinearMap.det_prodMap (Algebra.lmul ℝ ℂ χ.1) (Algebra.lmul ℝ ℂ χ.2)
  rw [← Algebra.norm_apply, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Algebra.norm_complex_apply] at h
  exact (mul_pos (normSq_pos.2 h1) (normSq_pos.2 h2)).trans_eq h.symm

private theorem det_comp (A B : ℂ × ℂ →L[ℝ] ℂ × ℂ) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp (A : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) B

/-- The square of an injective linear map. -/
private def square (B : ℂ × ℂ →L[ℝ] ℂ × ℂ) (hB : Injective B) : Positive :=
  ⟨B.comp B, by
    rw [det_comp]
    exact mul_self_pos.2 fun h => (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
      (LinearMap.ker_eq_bot.2 hB)⟩

/-- Two points of the circle as complex numbers. -/
private def pair (χ : Circle × Circle) : ℂ × ℂ :=
  (χ.1, χ.2)

private theorem continuous_pair : Continuous pair := by
  unfold pair
  fun_prop

/-- A linear map turned before and after. -/
private def turned (χ : C(Circle, Circle × Circle)) : C(Circle × Positive, Positive) where
  toFun x := ⟨(ContinuousLinearMap.mul ℝ (ℂ × ℂ) (pair (χ x.1))).comp
    (x.2.1.comp (ContinuousLinearMap.mul ℝ (ℂ × ℂ) (pair (1, x.1)))), by
      rw [det_comp, det_comp]
      exact mul_pos (det_mul_pos (by simp [pair]) (by simp [pair]))
        (mul_pos x.2.2 (det_mul_pos (by simp [pair]) (by simp [pair])))⟩
  continuous_toFun := by
    unfold pair
    fun_prop

/-- Turned linear maps form a contractible curve if the turns leave one linear map. -/
private theorem nullhomotopic_turned {χ : C(Circle, Circle × Circle)} {C : Positive}
    (hC : ∀ θ, turned χ (θ, C) = C) {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y]
    (D : C(Y, Positive)) (f : C(Circle, Y)) :
    ((turned χ).comp ((ContinuousMap.id Circle).prodMk (D.comp f))).Nullhomotopic := by
  obtain ⟨A, hA⟩ := ((id_nullhomotopic Y).comp_right D).comp_left f
  refine ⟨C, .trans (.comp (.refl _) (.prodMk (.refl _) (hA.trans
    (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined A C))))) ?_⟩
  rw [show (turned χ).comp ((ContinuousMap.id Circle).prodMk (.const _ C)) = .const _ C from
    ContinuousMap.ext hC]

/-- The turns along the two circles of the torus leave a linear map. -/
private theorem exists_turned {β : ℂ} (hβ : β = 1 ∨ β = I) :
    ∃ (χ : C(Circle, Circle × Circle)) (C : Positive), (∀ θ, turned χ (θ, C) = C) ∧
      ∀ s : ℝ, pair (χ (Circle.exp s)) = (exp (s * β.im * I), exp (s * β.re * I)) := by
  let f : ℂ × ℂ →L[ℝ] ℂ := .fst ℝ ℂ ℂ
  let g : ℂ × ℂ →L[ℝ] ℂ := .snd ℝ ℂ ℂ
  let c : ℂ →L[ℝ] ℂ := conjCLE
  have hc : ∀ (θ : Circle) (z : ℂ), θ * (conj (θ : ℂ) * z) = z := fun θ z => by
    rw [← mul_assoc, mul_conj, Circle.normSq_coe, ofReal_one, one_mul]
  rcases hβ with rfl | rfl
  · refine ⟨⟨fun θ => (1, θ), by fun_prop⟩, square (g.prod (c.comp f)) fun v w h => ?_, fun θ => ?_,
      fun s => by simp [pair]⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (conjCLE.injective h2) h1
    · refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
      show (((1 : Circle) : ℂ) * conj (((1 : Circle) : ℂ) * v.1), θ * conj (θ * v.2)) =
        (conj v.1, conj v.2)
      simp [hc]
  · refine ⟨⟨fun θ => (θ, 1), by fun_prop⟩,
      square ((f - c.comp g).prod (g + c.comp f)) fun v w h => ?_, fun θ => ?_,
      fun s => by simp [pair]⟩
    · have h1 : v.1 - conj v.2 = w.1 - conj w.2 := congrArg Prod.fst h
      have h2 : v.2 + conj v.1 = w.2 + conj w.1 := congrArg Prod.snd h
      have h3 := congrArg conj h2
      simp only [map_add, conj_conj] at h3
      have h4 : v.1 = w.1 := by linear_combination (h1 + h3) / 2
      exact Prod.ext h4 (by rw [h4] at h2; exact add_right_cancel h2)
    · refine Subtype.ext (ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_)
      · show θ * ((((1 : Circle) : ℂ) * v.1 - conj (θ * v.2)) -
          conj (θ * v.2 + conj (((1 : Circle) : ℂ) * v.1))) =
            v.1 - conj v.2 - conj (v.2 + conj v.1)
        simp [mul_add, mul_sub, hc]
        ring
      · show ((1 : Circle) : ℂ) * ((θ * v.2 + conj (((1 : Circle) : ℂ) * v.1)) +
          conj (((1 : Circle) : ℂ) * v.1 - conj (θ * v.2))) =
            v.2 + conj v.1 + conj (v.1 - conj v.2)
        simp
        ring

/-! ### Frames -/

variable {M : ClosedFour}

/-- Positive frames from a map and the linear maps of positive determinant. -/
private theorem exists_frames {κ : ℂ × ℂ → M.carrier} {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    (hc : IsPreconnected S) (hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 κ S)
    (hb : ∀ x ∈ S, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) κ x)) {w : Fin 4 → ℂ × ℂ}
    (hw : LinearIndependent ℝ w) (x₀ : S) (L₀ : Positive)
    (h : IsPositiveTangentFrame M.orientation.toOther fun i =>
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) κ ⟨x₀, L₀.1 (w i)⟩) :
    ∃ Ψ : C(S × Positive, PositiveFrames M.orientation.toOther 4), ∀ x i,
      (Ψ x).1 i = tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) κ ⟨x.1, x.2.1 (w i)⟩ := by
  have hn : finrank ℝ (ℂ × ℂ) = 4 := by simp
  let b := (basisOfLinearIndependentOfCardEqFinrank hw (by simp)).reindex (finCongr hn.symm)
  let o := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) b.orientation
  have he : ∀ (x : ℂ × ℂ) (L : Positive), IsPositiveTangentFrame o.toOther fun i =>
      (⟨x, L.1 (w i)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) := fun x L => by
    refine ⟨x, hn, fun _ => rfl, b.det, b.det_ne_zero, rfl, ?_⟩
    have h1 := b.det_comp (L.1 : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) b
    rw [b.det_self, mul_one] at h1
    refine L.2.trans_eq (h1.symm.trans (congrArg _ (funext fun i => ?_)))
    simp [b]
  have hp : ∀ x ∈ S, o.PreservesAt M.orientation κ x := fun x hx =>
    Manifold.Orientation.PreservesAt.of_isPreconnected hc
      (fun y hy => hκ.contMDiffAt (hS.mem_nhds hy)) hb x₀.2
      (preservesAt_of_isPositiveTangentFrame rfl (hb _ x₀.2) (he x₀ L₀) h) hx
  let e : C(S × Positive, ↥(framesOn o S)) :=
    ⟨fun x => ⟨⟨_, he x.1 x.2⟩, x.1.2⟩, by
      refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).subtype_mk _
      exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
        (by fun_prop : Continuous fun x : S × Positive => ((x.1 : ℂ × ℂ), x.2.1 (w i)))⟩
  exact ⟨(frameIncl _ univ).comp ((pushOn κ hS hκ hp (mapsTo_univ _ _)).comp e), fun _ _ => rfl⟩

/-- The coordinates of the tube about a circle of the torus. -/
private def winding (β : ℂ) : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℂ × ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (β * (q.2 - q.1 2 * I), q.1 0 + q.1 1 * I)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun a q => by ext <;> simp <;> ring }

private theorem winding_apply (β : ℂ) (q : EuclideanSpace ℝ (Fin 3) × ℝ) :
    winding β q = (β * (q.2 - q.1 2 * I), q.1 0 + q.1 1 * I) :=
  rfl

/-- The coordinate vectors of the tube about a circle of the torus. -/
private def coordinate (β : ℂ) (r : ℝ) : Fin 4 → ℂ × ℂ :=
  ![(0, r), (0, r * I), (-(β * (r * I)), 0), (β, 0)]

private theorem linearIndependent_coordinate {β : ℂ} (hβ : β = 1 ∨ β = I) {r : ℝ} (hr : 0 < r) :
    LinearIndependent ℝ (coordinate β r) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  simp only [Fin.sum_univ_four, coordinate] at h1 h2
  have h3 := congrArg re h1
  have h4 := congrArg im h1
  have h5 := congrArg re h2
  have h6 := congrArg im h2
  rcases hβ with rfl | rfl <;> simp [hr.ne'] at h3 h4 h5 h6 <;> intro i <;> fin_cases i <;>
    simp [*]

/-- The frames along a circle of the torus. -/
private theorem frameLoop_exp {κ : ℂ × ℂ → M.carrier} {β : ℂ} {c : ℂ × ℂ}
    {T : CircleModel → M.carrier} (hT : ∀ q, T (coverModel q) = κ (torusTube (winding β q + c)))
    {r : ℝ} (h : IsCircleTube M (thinCircle r T)) (s : ℝ)
    (hκ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) κ (torusTube ((s * β, 0) + c))) (i : Fin 4) :
    (h.frameLoop (B := univ) (fun _ => mem_univ _) (Circle.exp s)).1.1 i =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) κ ⟨torusTube ((s * β, 0) + c),
        fderiv ℝ torusTube ((s * β, 0) + c) (coordinate β r i)⟩ := by
  let Q : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
    (r • ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hq : HasFDerivAt (Prod.map (squash r) id) Q ((0 : EuclideanSpace ℝ (Fin 3)), s) :=
    HasFDerivAt.prodMap _ (hasFDerivAt_squash_zero r) (hasFDerivAt_id s)
  let f : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ × ℂ := fun q => winding β (Prod.map (squash r) id q) + c
  have hf : HasFDerivAt f ((winding β).comp Q) (0, s) :=
    ((winding β).hasFDerivAt.comp _ hq).add_const c
  have h0 : f (0, s) = (s * β, 0) + c := by
    simp [f, winding_apply, squash_zero, mul_comm]
  have hg : HasFDerivAt (torusTube ∘ f)
      ((fderiv ℝ torusTube (f (0, s))).comp ((winding β).comp Q)) (0, s) :=
    (contDiff_torusTube.differentiable (by simp) _).hasFDerivAt.comp _ hf
  have h2 : κ ∘ torusTube ∘ f = thinCircle r T ∘ coverModel := funext fun q =>
    (hT (squash r q.1, q.2)).symm
  rw [← h0] at hκ ⊢
  refine (congrArg (tangentMap _ _ (thinCircle r T)) (coreLoop_exp s i)).trans ?_
  refine (tangentMap_comp_at _ (h.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (isLocalDiffeomorph_coverModel.contMDiff.mdifferentiableAt (by simp))).symm.trans ?_
  rw [← h2]
  refine (tangentMap_comp_at _ hκ hg.hasMFDerivAt.mdifferentiableAt).trans
    (congrArg (tangentMap _ _ κ) (Bundle.TotalSpace.ext rfl (heq_of_eq
      ((DFunLike.congr_fun hg.hasMFDerivAt.mfderiv _).trans
        (congrArg (fderiv ℝ torusTube (f (0, s))) ?_)))))
  fin_cases i <;> simp [Q, winding_apply, coordinate]

/-! ### The parity -/

private theorem torusTube_ne {β : ℂ} (hβ : β = 1 ∨ β = I) (s : ℝ) (y : ℂ) :
    torusTube ((s * β, 0) + (π + π * I, y)) ≠ torusTube 0 := fun h => by
  obtain ⟨-, m, n, h1⟩ := torusTube_eq_iff.1 h
  have hπ : ∀ k : ℤ, π ≠ 2 * π * k := fun k hk => by
    have h2 : (1 : ℝ) = 2 * k := by
      have := Real.pi_pos
      nlinarith
    have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  rcases hβ with rfl | rfl
  · exact hπ n (by simpa using congrArg im h1)
  · exact hπ m (by simpa using congrArg re h1)

/-- A tube about a circle of the torus is not good. -/
private theorem tubeParity_eq_one {κ : ℂ × ℂ → M.carrier}
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 κ (univ \ {torusTube 0}))
    (hb : ∀ x ∈ univ \ {torusTube 0}, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) κ x))
    {β : ℂ} (hβ : β = 1 ∨ β = I) {y : ℂ} {T : CircleModel → M.carrier}
    (hT : ∀ q, T (coverModel q) = κ (torusTube (winding β q + (π + π * I, y)))) :
    tubeParity T = 1 := by
  refine if_neg fun ⟨r, hr, h, _, hnot⟩ => hnot ?_
  obtain ⟨χ, C, hC, hχ⟩ := exists_turned hβ
  set c : ℂ × ℂ := (π + π * I, y) with hc
  have hadd : ∀ (s : ℝ) (p : ℂ × ℂ), torusTube ((s * β, 0) + p) =
      pair (χ (Circle.exp s)) * torusTube (pair (1, Circle.exp s) * p) := fun s p => by
    have h1 : (s * β).re + (s * β).im = s := by rcases hβ with rfl | rfl <;> simp
    rw [torusTube_add, hχ, ← ofReal_add, h1]
    simp [pair]
  have hS : IsSimplyConnected (univ \ {torusTube 0} : Set (ℂ × ℂ)) :=
    convex_univ.isSimplyConnected_diff_singleton (by simp) isOpen_univ (mem_univ _)
  have hSo : IsOpen (univ \ {torusTube 0} : Set (ℂ × ℂ)) := isOpen_univ.sdiff isClosed_singleton
  have := hS.simplyConnectedSpace
  -- the curve and the differentials along it
  let D : C(ℂ, Positive) := ⟨fun v => ⟨fderiv ℝ torusTube (π + π * I, v),
    det_fderiv_torusTube_pos _⟩, ((contDiff_torusTube.continuous_fderiv (by simp)).comp
      (by fun_prop)).subtype_mk _⟩
  let m : C(Circle, ℂ) := ⟨fun θ => θ * y, by fun_prop⟩
  let L : C(Circle, Positive) := (turned χ).comp ((ContinuousMap.id Circle).prodMk (D.comp m))
  have hL : ∀ s : ℝ, (L (Circle.exp s)).1 = fderiv ℝ torusTube ((s * β, 0) + c) := fun s => by
    have h1 : pair (1, Circle.exp s) * c = (π + π * I, Circle.exp s * y) := by simp [pair, hc]
    have h2 := (ContinuousLinearMap.mul ℝ (ℂ × ℂ) (pair (χ (Circle.exp s)))).hasFDerivAt.comp c
      ((contDiff_torusTube.differentiable (by simp) _).hasFDerivAt.comp c
        (ContinuousLinearMap.mul ℝ (ℂ × ℂ) (pair (1, Circle.exp s))).hasFDerivAt)
    rw [← fderiv_comp_add_left, funext (hadd s)]
    refine .trans ?_ h2.fderiv.symm
    rw [ContinuousLinearMap.mul_apply', h1]
    rfl
  have hcont : Continuous fun θ => pair (χ θ) * torusTube (pair (1, θ) * c) :=
    (continuous_pair.comp χ.continuous).mul (contDiff_torusTube.continuous.comp
      ((continuous_pair.comp (by fun_prop)).mul continuous_const))
  have hmem : ∀ θ, pair (χ θ) * torusTube (pair (1, θ) * c) ∈ univ \ {torusTube 0} := fun θ => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
    exact ⟨trivial, hadd s c ▸ torusTube_ne hβ s y⟩
  let b : C(Circle, ↥(univ \ {torusTube 0} : Set (ℂ × ℂ))) := ⟨_, hcont.subtype_mk hmem⟩
  have hframe : ∀ θ i, (h.frameLoop (B := univ) (fun _ => mem_univ _) θ).1.1 i =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) κ ⟨b θ, (L θ).1 (coordinate β r i)⟩ := fun θ i => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
    rw [hL, show (b (Circle.exp s)).1 = torusTube ((s * β, 0) + c) from (hadd s c).symm]
    exact frameLoop_exp hT h s ((hκ.contMDiffAt (hSo.mem_nhds ⟨trivial,
      torusTube_ne hβ s y⟩)).mdifferentiableAt (by simp)) i
  obtain ⟨Ψ, hΨ⟩ := exists_frames hSo hS.isPathConnected.isConnected.isPreconnected hκ hb
    (linearIndependent_coordinate hβ hr) (b 1) (L 1) (by
      have h1 := (h.frameLoop (B := univ) (fun _ => mem_univ _) 1).1.2
      rwa [funext (hframe 1)] at h1)
  obtain ⟨x, hx⟩ := Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace b
  obtain ⟨A, hA⟩ := nullhomotopic_turned hC D m
  refine ⟨Ψ (x, A), ?_⟩
  rw [show (frameIncl M.orientation univ).comp (h.frameLoop fun _ => mem_univ _) =
    Ψ.comp (b.prodMk L) from ContinuousMap.ext fun θ => Subtype.ext (funext fun i =>
      (hframe θ i).trans (hΨ (b θ, L θ) i).symm)]
  exact .comp (.refl Ψ) (hx.prodMk hA)

/-- **The tubes of the handle of a sheet are not good.** -/
theorem tubeParity_sheetHandle {j : ℂ × ℂ → M.carrier}
    (hj : IsCellTube M fun p : CellModel 2 2 =>
      j (orthonormalBasisOneI.repr.symm p.1, orthonormalBasisOneI.repr.symm p.2)) (y : ℂ) :
    tubeParity (firstTube (j ∘ sheetHandle y)) = 1 ∧
      tubeParity (secondTube (j ∘ sheetHandle y)) = 1 := by
  let Θ := exists_torusTube.choose 1
  let κ : ℂ × ℂ → M.carrier := fun z => j (invert (Θ z))
  have hκ : ∀ z ∈ univ \ {torusTube 0}, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 κ z ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) κ z) := fun z hz => by
    have hΘ : ContDiffAt ℝ ∞ Θ z := (isSupportedFamily_torusMove.contDiff 1).contDiffAt
    have h0 : Θ z ≠ 0 := fun h => hz.2
      ((isSupportedFamily_torusMove.bijective 1).1 (h.trans (torusChart_eq (by simp)).symm))
    let A : ℂ × ℂ →L[ℝ] ℂ × ℂ := (fderiv ℝ invert (Θ z)).comp (fderiv ℝ Θ z)
    have hA : Bijective A := by
      have h1 : 0 < A.det := (det_comp _ _).symm ▸
        mul_pos (det_fderiv_invert_pos h0) (isSupportedFamily_torusMove.det_fderiv_pos 1 z)
      exact (A.toContinuousLinearEquivOfDetNeZero h1.ne').bijective
    let e : ℂ × ℂ → CellModel 2 2 := fun z => planes (invert (Θ z))
    have he : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) 1 e z := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((planes.contDiff.contDiffAt.comp z ((contDiffAt_invert h0).comp z hΘ)).of_le
        (by simp)).contMDiffAt
    have hd : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) e z
        ((planes : ℂ × ℂ →L[ℝ] CellModel 2 2).comp A) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (planes.hasFDerivAt.comp z
        (((contDiffAt_invert h0).differentiableAt (by simp)).hasFDerivAt.comp z
          (hΘ.differentiableAt (by simp)).hasFDerivAt)).hasMFDerivAt
    have hφ := hj.isLocalDiffeomorph (e z)
    have h2 : κ = (fun p : CellModel 2 2 => j (orthonormalBasisOneI.repr.symm p.1,
        orthonormalBasisOneI.repr.symm p.2)) ∘ e := funext fun z => by simp [κ, e, planes]
    rw [h2]
    refine ⟨(hφ.contMDiffAt.of_le (by simp)).comp z he, ?_⟩
    rw [((hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hd).mfderiv]
    exact (hφ.mfderivToContinuousLinearEquiv (by simp)).bijective.comp (planes.bijective.comp hA)
  have hT := fun (β : ℂ) (hβ : β = 1 ∨ β = I) (T : CircleModel → M.carrier) =>
    tubeParity_eq_one (fun z hz => (hκ z hz).1.contMDiffWithinAt) (fun z hz => (hκ z hz).2) hβ
      (y := y) (T := T)
  refine ⟨hT 1 (.inl rfl) _ fun q => ?_, hT I (.inr rfl) _ fun q => ?_⟩
  · refine (congrArg j (sheetHandle_handleCover y (!₂[q.2, -q.1 2], !₂[q.1 0, q.1 1]))).trans
      (congrArg (fun z => κ (torusTube (z + (π + π * I, y)))) ?_)
    refine Prod.ext ((orthonormalBasisOneI_repr_symm_apply _).trans ?_)
      (orthonormalBasisOneI_repr_symm_apply _)
    simp [winding_apply]
    ring
  · refine (congrArg j (sheetHandle_handleCover y (!₂[q.1 2, q.2], !₂[q.1 0, q.1 1]))).trans
      (congrArg (fun z => κ (torusTube (z + (π + π * I, y)))) ?_)
    refine Prod.ext ((orthonormalBasisOneI_repr_symm_apply _).trans ?_)
      (orthonormalBasisOneI_repr_symm_apply _)
    simp [winding_apply]
    linear_combination (q.1 2 : ℂ) * I_sq

end HandleCalculus.Gompf
