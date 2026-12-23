/-
Holonomy and the two-form on connections, without coordinates.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicDerivative
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TwoForm
import Canon.Lemmas.Geometry.Manifold.LoopGroup.GroupTransport
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PathDerivative
import Canon.Lemmas.Geometry.Manifold.LoopGroup.InvariantExtension
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.FurtherNotions.MaurerCartan
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Holonomy and the two-form on connections

For a connection `A` with continuous values the parallel transport is the path `h` in the group
with `h⁻¹ dh/dt = A` and `h 0 = 1`.  It extends continuously to the connections of class
`H^(s-1)`, and so does the two-form `(1/2) ∫ (Hol_t^* θ̄, ∂_t Hol_t^* θ̄)`.

## Main definitions

* `LieGroup.IsLoopTransport`: the equation.
* `LieGroup.IsHolonomy`: its continuous extension.
* `LieGroup.connectionIntegral`: the integral.
* `LieGroup.IsLoopConnectionForm`: its continuous extension.

## Main results

* `LieGroup.existsUnique_isHolonomy`, `LieGroup.existsUnique_isLoopConnectionForm`.
-/

open Set Function SobolevCircle LoopGauge Filter MeasureTheory
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

set_option maxSynthPendingDepth 3

namespace LieGroup

open ChartCalculus FurtherNotions.MaurerCartan

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The path `h` solves `h⁻¹ dh/dt = A`, `h 0 = 1`, for the connection `b` with continuous values:
the left Maurer–Cartan form carries its velocity to the value of `b`. -/
def IsLoopTransport (b : LoopAlgebra E s) (h : ℝ → G) : Prop :=
  h 0 = 1 ∧ MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, E) h ∧ ∀ t : ℝ,
    leftForm (I := 𝓘(ℝ, E)) (h t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) h t (1 : ℝ)) =
      Vec.vals hs.out b (t : AddCircle (1 : ℝ))

/-- The continuous extension of the parallel transport. -/
def IsHolonomy (F : LoopConnection E s → ℝ → G) : Prop :=
  (∀ t, Continuous fun a => F a t) ∧
    ∀ b, IsLoopTransport b (F (Vec.incl (sub_le_self s zero_le_one) b))

/-- The variation `θ̄ (d Hol_t α)` of the transport at `t` in the direction `α`. -/
def holonomyVariation (F : LoopConnection E s → ℝ → G) (a α : LoopConnection E s) (t : ℝ) : E :=
  rightForm (I := 𝓘(ℝ, E)) (F a t)
    (mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E) (fun c => F c t) a α)

/-- The integral `(1/2) ∫ (Hol_t^* θ̄, ∂_t Hol_t^* θ̄)` on two directions. -/
def connectionIntegral (m : OrthogonalStructure 𝓘(ℝ, E) G) (F : LoopConnection E s → ℝ → G)
    (a α β : LoopConnection E s) : ℝ :=
  1 / 2 * ∫ t in (0 : ℝ)..1,
    (m.formCLM (holonomyVariation F a α t) (deriv (holonomyVariation F a β) t) -
      m.formCLM (holonomyVariation F a β t) (deriv (holonomyVariation F a α) t))

/-- The continuous extension of the integral. -/
def IsLoopConnectionForm (m : OrthogonalStructure 𝓘(ℝ, E) G) (F : LoopConnection E s → ℝ → G)
    (ϖ : LoopConnection E s → LoopConnection E s [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  Continuous ϖ ∧ ∀ b α β : LoopAlgebra E s,
    ϖ (Vec.incl (sub_le_self s zero_le_one) b)
        ![Vec.incl (sub_le_self s zero_le_one) α, Vec.incl (sub_le_self s zero_le_one) β] =
      connectionIntegral m F (Vec.incl (sub_le_self s zero_le_one) b)
        (Vec.incl (sub_le_self s zero_le_one) α) (Vec.incl (sub_le_self s zero_le_one) β)

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] in
/-- The left Maurer–Cartan form inverts the left translation of vectors at the unit. -/
theorem leftForm_eq_iff (g : G) (v w : E) :
    (leftForm (I := 𝓘(ℝ, E)) g v : E) = w ↔
      v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun k : G => g * k) 1 w := by
  have hd : ∀ a b : G, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun k : G => a * k) b := fun a b =>
    (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := a) b).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply_of_eq (I'' := 𝓘(ℝ, E)) g (hd g 1) (hd g⁻¹ g) (inv_mul_cancel g) v
  have h2 := mfderiv_comp_apply_of_eq (I'' := 𝓘(ℝ, E)) 1 (hd g⁻¹ g) (hd g 1) (mul_one g) w
  rw [show (fun k : G => g * k) ∘ (fun k => g⁻¹ * k) = id from funext fun k => by simp,
    mfderiv_id] at h1
  rw [show (fun k : G => g⁻¹ * k) ∘ (fun k => g * k) = id from funext fun k => by simp,
    mfderiv_id] at h2
  exact ⟨fun h => h1.trans (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun k : G => g * k) 1) h),
    fun h => (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun k : G => g⁻¹ * k) g) h).trans h2.symm⟩

omit [CompactSpace G] [T2Space G] in
/-- The equation with the velocity solved for. -/
theorem isLoopTransport_iff {b : LoopAlgebra E s} {h : ℝ → G} :
    IsLoopTransport b h ↔ h 0 = 1 ∧ ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) h t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h t * g) 1
          (Vec.vals hs.out b (t : AddCircle (1 : ℝ))))) := by
  refine and_congr_right fun _ => ⟨fun ⟨hd, hb⟩ t => ?_, fun hd =>
    ⟨fun t => (hd t).mdifferentiableAt, fun t => ?_⟩⟩
  · exact (hd t).hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring
      (((leftForm_eq_iff _ _ _).1 (hb t)).trans (one_smul ℝ _).symm))
  · refine (leftForm_eq_iff _ _ _).2 ?_
    rw [(hd t).mfderiv]
    exact one_smul ℝ _

section Representation

variable {n : ℕ} {ι : G →* Matrix (Fin n) (Fin n) ℂ}
  {𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} {e : E ≃L[ℝ] 𝔤}
  (hι : Continuous ι) (hinj : Injective ι)

include hι in
/-- A translated vector read in the algebra, on the left. -/
theorem mfderiv_rep_mul_left (g : G) (v : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ι g
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => g * h) 1 v) : Matrix (Fin n) (Fin n) ℂ) =
      ι g * repDeriv (E := E) ι v := by
  have hL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => g * h) 1 :=
    ((contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := g)) 1).mdifferentiableAt (by simp)
  have hd := ((contMDiff_rep (E := E) hι) (g * 1)).mdifferentiableAt (n := ∞) (by simp)
  have h1 := mfderiv_comp (I'' := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) 1 hd hL
  let L := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ) (ι g)
  have hfac : (ι ∘ fun h : G => g * h) = L ∘ ι := funext fun h => by simp [L]
  rw [hfac, (L.hasFDerivAt.hasMFDerivAt.comp 1 (hasMFDerivAt_rep_one (E := E) hι)).mfderiv] at h1
  have h2 := DFunLike.congr_fun h1 v
  rw [mul_one] at h2
  exact h2.symm

include hι in
/-- The right Maurer–Cartan form read in the algebra. -/
theorem rep_rightMaurerCartan (g : G) (v : E) :
    repDeriv (E := E) ι (rightMaurerCartan 𝓘(ℝ, E) g ![v]) =
      (show Matrix (Fin n) (Fin n) ℂ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ι g v) * ι g⁻¹ := by
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => h * g⁻¹) g :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := g⁻¹)) g).mdifferentiableAt (by simp)
  have hg : g * g⁻¹ = 1 := mul_inv_cancel g
  have hd := ((contMDiff_rep (E := E) hι) (g * g⁻¹)).mdifferentiableAt (n := ∞) (by simp)
  have h1 := mfderiv_comp (I'' := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) g hd hR
  let R := (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).flip (ι g⁻¹)
  have hfac : (ι ∘ fun h : G => h * g⁻¹) = R ∘ ι := funext fun h => by simp [R]
  have hdg := ((contMDiff_rep (E := E) hι) g).mdifferentiableAt (n := ∞) (by simp)
  rw [hfac, (R.hasFDerivAt.hasMFDerivAt.comp g hdg.hasMFDerivAt).mfderiv] at h1
  have h2 := DFunLike.congr_fun h1 v
  rw [show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ι (g * g⁻¹) = repDeriv (E := E) ι by
    rw [hg]; exact (hasMFDerivAt_rep_one hι).mfderiv] at h2
  exact h2.symm

include hι hinj in
/-- A continuous curve is differentiable as soon as it is in the algebra. -/
theorem mdifferentiableAt_of_hasDerivAt_rep {y : ℝ → G} {t : ℝ} {w : Matrix (Fin n) (Fin n) ℂ}
    (hd : HasDerivAt (fun u => ι (y u)) w t) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) y t := by
  have hy : ContinuousAt y t :=
    (hι.isClosedEmbedding hinj).isEmbedding.isInducing.continuousAt_iff.2 hd.continuousAt
  let f : SmoothBumpFunction 𝓘(ℝ, E) (y t) := Classical.arbitrary _
  let p : G → E := fun g => f g • extChartAt 𝓘(ℝ, E) (y t) g
  have hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p :=
    f.contMDiff_smul (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := y t))
  obtain ⟨F, hF, hFp⟩ := Manifold.exists_contDiff_factor (contMDiff_rep (E := E) hι)
    (hι.isClosedEmbedding hinj) (injective_mfderiv_rep hι hinj) hp
  refine mdifferentiableAt_iff_target.2 ⟨hy, mdifferentiableAt_iff_differentiableAt.2 ?_⟩
  refine ((hF.differentiable (by simp) _).comp t hd.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [hy.eventually f.eventuallyEq_one] with u hu
  show extChartAt 𝓘(ℝ, E) (y t) (y u) = F (ι (y u))
  rw [hFp, show p (y u) = f (y u) • extChartAt 𝓘(ℝ, E) (y t) (y u) from rfl, hu, Pi.one_apply,
    one_smul]

variable (he : ∀ v, (e v : Matrix (Fin n) (Fin n) ℂ) = repDeriv (E := E) ι v)

include hι hinj he in
/-- A solution in the algebra is a parallel transport. -/
theorem isLoopTransport_of_hasDerivAt {b : LoopAlgebra E s} {y : ℝ → G} (h0 : y 0 = 1)
    (hd : ∀ t : ℝ, HasDerivAt (fun u => ι (y u))
      (ι (y t) * e (Vec.vals hs.out b (t : AddCircle (1 : ℝ)))) t) : IsLoopTransport b y := by
  refine isLoopTransport_iff.2 ⟨h0, fun t => ?_⟩
  have hm := (mdifferentiableAt_of_hasDerivAt_rep (E := E) hι hinj (hd t)).hasMFDerivAt
  refine hm.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine injective_mfderiv_rep hι hinj (y t) ?_
  have hdι := ((contMDiff_rep (E := E) hι) (y t)).mdifferentiableAt (n := ∞) (by simp)
  have h1 := (hdι.hasMFDerivAt.comp t hm).mfderiv
  rw [mfderiv_eq_fderiv] at h1
  have h2 : fderiv ℝ (fun u => ι (y u)) t 1 = _ := (hd t).deriv
  refine ((DFunLike.congr_fun h1 (1 : ℝ)).symm.trans h2).trans ?_
  rw [he, ← mfderiv_rep_mul_left (E := E) hι (y t) (Vec.vals hs.out b (t : AddCircle (1 : ℝ)))]
  refine congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ι (y t)) ?_
  exact (one_smul ℝ _).symm

include hι he in
/-- A parallel transport solves the equation in the algebra. -/
theorem hasDerivAt_rep_of_isLoopTransport {b : LoopAlgebra E s} {y : ℝ → G}
    (h : IsLoopTransport b y) (t : ℝ) : HasDerivAt (fun u => ι (y u))
      (ι (y t) * e (Vec.vals hs.out b (t : AddCircle (1 : ℝ)))) t := by
  have hdι := ((contMDiff_rep (E := E) hι) (y t)).mdifferentiableAt (n := ∞) (by simp)
  have h1 := (hdι.hasMFDerivAt.comp t ((isLoopTransport_iff.1 h).2 t))
  have hdiff : DifferentiableAt ℝ (fun u => ι (y u)) t :=
    mdifferentiableAt_iff_differentiableAt.1 h1.mdifferentiableAt
  refine hdiff.hasDerivAt.congr_deriv ?_
  rw [he, ← mfderiv_rep_mul_left (E := E) hι (y t) (Vec.vals hs.out b (t : AddCircle (1 : ℝ))),
    ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  refine (DFunLike.congr_fun h1.mfderiv (1 : ℝ)).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ι (y t)) (one_smul ℝ _)

include hι hinj he in
/-- The integral on connections and directions of class `H^s` is the form of the transport. -/
theorem connectionIntegral_eq_pathForm (hu : ∀ g, ι g ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    (m : OrthogonalStructure 𝓘(ℝ, E) G)
    {B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ}
    (hB : ∀ X Y : E, B (e X) (e Y) = m.formCLM X Y) {F : LoopConnection E s → ℝ → G}
    (hFH : ∀ c t, ι (F c t) =
      transport (1 : ℝ) hs.out (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) c)) t)
    {H : ℝ → Vec 𝔤 (s - 1) → G}
    (hH : ∀ t a, ι (H t a) = transport (1 : ℝ) hs.out (Vec.map 𝔤.subtypeL a) t)
    (hHsm : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiff 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) ∞ (H t))
    (b α β : LoopAlgebra E s) :
    connectionIntegral m F (Vec.incl (sub_le_self s zero_le_one) b)
        (Vec.incl (sub_le_self s zero_le_one) α) (Vec.incl (sub_le_self s zero_le_one) β) =
      pathForm B (transportPath hs.out
          (Vec.incl (sub_le_self s zero_le_one) (Vec.map (e : E →L[ℝ] 𝔤) b)))
        (pathVals hs.out (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) α)))
        (pathVals hs.out (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) β))) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let Q : M →L[ℝ] E := (e.symm : 𝔤 →L[ℝ] E).comp (WittenVolume.proj 𝔤)
  have hQ : ∀ X : M, X ∈ 𝔤 → (e (Q X) : M) = X := fun X hX => by
    show ((e (e.symm (WittenVolume.proj 𝔤 X))) : M) = X
    rw [e.apply_symm_apply]
    exact congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨X, hX⟩)
  let K : LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) := Vec.map (e : E →L[ℝ] 𝔤)
  set h1 : s - 1 ≤ s := sub_le_self s zero_le_one
  set a := Vec.incl h1 b
  set bg : Vec 𝔤 s := Vec.map (e : E →L[ℝ] 𝔤) b
  set h := transportPath hs.out (K a)
  have hT := contDiff_transportPath hι hinj hu h𝔤 hs.out
  have hKi : ∀ x : LoopAlgebra E s, K (Vec.incl h1 x) = Vec.incl h1 (Vec.map (e : E →L[ℝ] 𝔤) x) :=
    fun x => (Vec.incl_map h1 _ x).symm
  -- the conjugated directions and their primitives
  let C : LoopAlgebra E s → C(Icc (0 : ℝ) 1, M) := fun x =>
    pathConj h (pathVals hs.out (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) x)))
  have hCmem : ∀ x t, C x t ∈ 𝔤 := fun x t => by
    show pathConj h _ t ∈ 𝔤
    rw [pathConj_apply, show h t = ι (F a t) from (hFH a t).symm, pathVals_apply, Vec.vals_map]
    exact conj_mem hu h𝔤 _ (Submodule.coe_mem _)
  have hR : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (e (holonomyVariation F a (Vec.incl h1 x) t) : M) =
      IccExtend zero_le_one (pathPrimitive (C x)) t := by
    intro x t ht
    let ev : C(Icc (0 : ℝ) 1, M) →L[ℝ] M := ContinuousMap.evalCLM ℝ ⟨t, ht⟩
    have hfun : (fun c => ι (F c t)) = fun c => ev (transportPath hs.out (K c)) :=
      funext fun c => hFH c t
    have hFt : ContMDiff 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E) ∞ fun c => F c t :=
      ((hHsm t ht).comp K.contMDiff).congr fun c => hinj (by rw [hFH, comp_apply, hH])
    have hdι := ((contMDiff_rep (E := E) hι) (F a t)).mdifferentiableAt (n := ∞) (by simp)
    have hcomp := (hdι.hasMFDerivAt.comp a
      ((hFt a).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [mfderiv_eq_fderiv] at hcomp
    have hfd : fderiv ℝ (fun c => ι (F c t)) a (Vec.incl h1 x) =
        (pathPrimitive (C x) * h) ⟨t, ht⟩ := by
      rw [hfun]
      have hd : HasFDerivAt (fun c => ev (transportPath hs.out (K c)))
          (ev.comp ((fderiv ℝ (transportPath hs.out) (K a)).comp K)) a :=
        ev.hasFDerivAt.comp a ((hT.differentiable (by simp) (K a)).hasFDerivAt.comp a
          K.hasFDerivAt)
      rw [hd.fderiv]
      show ev (fderiv ℝ (transportPath hs.out) (K a) (K (Vec.incl h1 x))) = _
      simp only [a, h, C, hKi]
      rw [fderiv_transportPath_incl hι hinj hu h𝔤 hs.out]
      rfl
    rw [he, holonomyVariation]
    refine (rep_rightMaurerCartan (E := E) hι _ _).trans ?_
    have hm := DFunLike.congr_fun hcomp (Vec.incl h1 x)
    refine (congrArg (fun X : M => X * ι (F a t)⁻¹) (hm.symm.trans hfd)).trans ?_
    have hh : h ⟨t, ht⟩ * ι (F a t)⁻¹ = 1 := by
      rw [show h ⟨t, ht⟩ = ι (F a t) from (hFH a t).symm, ← map_mul, mul_inv_cancel, map_one]
    rw [ContinuousMap.mul_apply, IccExtend_of_mem _ _ ht]
    exact (mul_assoc _ _ _).trans ((congrArg (_ * ·) hh).trans (mul_one _))
  have hd : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, deriv (holonomyVariation F a (Vec.incl h1 x)) t =
      Q (IccExtend zero_le_one (C x) t) := fun x t ht => by
    refine ((Q.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pathPrimitive (C x) ht)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu'
    rw [comp_apply, ← hR x u (Ioo_subset_Icc_self hu')]
    show _ = e.symm (WittenVolume.proj 𝔤 ((e _ : 𝔤) : M))
    rw [WittenVolume.proj_apply]
    exact (e.symm_apply_apply _).symm
  have hint : ∀ x y : LoopAlgebra E s, IntervalIntegrable (fun t =>
      B (IccExtend zero_le_one (pathPrimitive (C x)) t) (IccExtend zero_le_one (C y) t))
      volume 0 1 := fun x y =>
    ((B.continuous.comp (pathPrimitive (C x)).continuous.Icc_extend').clm_apply
      (C y).continuous.Icc_extend').intervalIntegrable _ _
  have hbg : transportPath hs.out (Vec.incl h1 bg) = h :=
    congrArg (transportPath hs.out) (hKi b).symm
  rw [pathForm_apply, connectionIntegral, pathPairing_apply, pathPairing_apply, hbg]
  refine congrArg₂ (· * ·) (one_div _) (Eq.trans ?_
    (intervalIntegral.integral_sub (hint α β) (hint β α)))
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hC : ∀ x, (e (Q (IccExtend zero_le_one (C x) t)) : M) = IccExtend zero_le_one (C x) t :=
    fun x => hQ _ (by rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht')]; exact hCmem x _)
  rw [hd β t ht', hd α t ht', ← hB, ← hB, hC, hC, hR α t (Ioo_subset_Icc_self ht'),
    hR β t (Ioo_subset_Icc_self ht')]

end Representation

/-- **The holonomy.** -/
theorem existsUnique_isHolonomy :
    ∃! F : LoopConnection E s → ℝ → G, IsHolonomy F := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨H, hH, -, -, hH0⟩ :=
    exists_groupTransport (T := (1 : ℝ)) (E := E) hι hinj hu h𝔤 hs.out
  let F : LoopConnection E s → ℝ → G := fun a t => H t (Vec.map (e : E →L[ℝ] 𝔤) a)
  have hskew : ∀ (r : ℝ) (a : Vec 𝔤 r),
      Vec.map (starMap (Matrix (Fin n) (Fin n) ℂ)) (Vec.map 𝔤.subtypeL a) =
        -Vec.map 𝔤.subtypeL a := fun r a => map_star_subtype hu h𝔤 a
  have hF : IsHolonomy F := by
    refine ⟨fun t => (hι.isClosedEmbedding hinj).isEmbedding.isInducing.continuous_iff.2 ?_,
      fun b => isLoopTransport_of_hasDerivAt hι hinj he (hH0 _) fun t => ?_⟩
    · have : Continuous fun a : LoopConnection E s => transport (1 : ℝ) hs.out
          (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) a)) t :=
        continuous_iff_continuousAt.2 fun a => tendsto_transport hs.out (fun c => hskew _ _)
          (hskew _ _) (((Vec.map 𝔤.subtypeL).continuous.comp
            (Vec.map (e : E →L[ℝ] 𝔤)).continuous).tendsto a) t
      exact this.congr fun a => (hH t _).symm
    · have h := hasDerivAt_transport_incl (T := (1 : ℝ)) hs.out
        (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) b)) (hskew _ _) t
      rw [Vec.incl_map, Vec.incl_map] at h
      simp only [Vec.vals_map] at h
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u => hH u _)).congr_deriv ?_
      rw [show F (Vec.incl (sub_le_self s zero_le_one) b) t =
        H t (Vec.map (e : E →L[ℝ] 𝔤) (Vec.incl (sub_le_self s zero_le_one) b)) from rfl, hH]
      rfl
  refine ⟨F, hF, fun F' hF' => funext fun a => funext fun t => ?_⟩
  refine congrFun (Vec.eq_of_forall_incl (hF'.1 t) (hF.1 t) (sub_le_self s zero_le_one)
    fun b => hinj ?_) a
  set y₁ := F' (Vec.incl (sub_le_self s zero_le_one) b)
  set y₂ := F (Vec.incl (sub_le_self s zero_le_one) b)
  have hd₁ := hasDerivAt_rep_of_isLoopTransport hι he (hF'.2 b)
  have hd₂ := hasDerivAt_rep_of_isLoopTransport hι he (hF.2 b)
  have hc : ∀ u : ℝ, HasDerivAt (fun u => ι (y₁ u) * star (ι (y₂ u))) 0 u := fun u => by
    refine ((hd₁ u).mul (hd₂ u).star).congr_deriv ?_
    rw [star_mul, star_eq_neg_of_mem hu h𝔤 (e _).2]
    noncomm_ring
  have hconst := is_const_of_deriv_eq_zero (fun u => (hc u).differentiableAt)
    (fun u => (hc u).deriv) t 0
  rw [show y₁ 0 = 1 from (hF'.2 b).1, show y₂ 0 = 1 from (hF.2 b).1, map_one, star_one,
    mul_one] at hconst
  have h := congrArg (· * ι (y₂ t)) hconst
  simp only [one_mul, mul_assoc] at h
  rwa [(Unitary.mem_iff.1 (hu (y₂ t))).1, mul_one] at h

/-- The holonomy read through a representation is the parallel transport there. -/
theorem rep_isHolonomy {n : ℕ} {ι : G →* Matrix (Fin n) (Fin n) ℂ}
    {𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} {e : E ≃L[ℝ] 𝔤} (hι : Continuous ι)
    (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    (he : ∀ v, (e v : Matrix (Fin n) (Fin n) ℂ) = repDeriv (E := E) ι v)
    {F : LoopConnection E s → ℝ → G} (hF : IsHolonomy F) (c : LoopConnection E s) (t : ℝ) :
    ι (F c t) = transport (1 : ℝ) hs.out (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) c)) t := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let K : LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) := Vec.map (e : E →L[ℝ] 𝔤)
  obtain ⟨H, hH, -, -, hH0⟩ :=
    exists_groupTransport (T := (1 : ℝ)) (E := E) hι hinj hu h𝔤 hs.out
  have hG : IsHolonomy fun c t => H t (K c) := by
    refine ⟨fun t => (hι.isClosedEmbedding hinj).isEmbedding.isInducing.continuous_iff.2 ?_,
      fun b => isLoopTransport_of_hasDerivAt hι hinj he (hH0 _) fun t => ?_⟩
    · have hsk : ∀ c : LoopConnection E s, Vec.map (starMap M) (Vec.map 𝔤.subtypeL (K c)) =
          -Vec.map 𝔤.subtypeL (K c) := fun c => map_star_subtype hu h𝔤 (K c)
      exact Continuous.congr (continuous_iff_continuousAt.2 fun c => tendsto_transport hs.out hsk
        (hsk c) (((Vec.map 𝔤.subtypeL).continuous.comp K.continuous).tendsto c) t)
          fun c => (hH t _).symm
    · have h := hasDerivAt_transport_incl (T := (1 : ℝ)) hs.out
        (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) b)) (map_star_subtype hu h𝔤 _) t
      rw [Vec.incl_map, Vec.incl_map] at h
      simp only [Vec.vals_map] at h
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u => hH u _)).congr_deriv ?_
      show _ = ι (H t _) * _
      rw [hH]
      rfl
  rw [existsUnique_isHolonomy.unique hF hG]
  exact hH t _

/-- **The two-form.** -/
theorem existsUnique_isLoopConnectionForm (m : OrthogonalStructure 𝓘(ℝ, E) G)
    {F : LoopConnection E s → ℝ → G} (hF : IsHolonomy F) :
    ∃! ϖ, IsLoopConnectionForm m F ϖ := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let M := Matrix (Fin n) (Fin n) ℂ
  let eE : 𝔤 →L[ℝ] E := (e.symm : 𝔤 →L[ℝ] E)
  obtain ⟨B, hBe, hBs, hBinv, hBinf⟩ := exists_invariant_extension hι hu h𝔤
    (m.formCLM.bilinearComp eE eE) (fun X Y => m.isSymm.eq _ _) (fun g X Y X' Y' hX hY => by
      have hX' : e.symm X' = chartAd 𝓘(ℝ, E) g (e.symm X) :=
        e.injective (Subtype.ext (by rw [e.apply_symm_apply, hAd, e.apply_symm_apply, hX]))
      have hY' : e.symm Y' = chartAd 𝓘(ℝ, E) g (e.symm Y) :=
        e.injective (Subtype.ext (by rw [e.apply_symm_apply, hAd, e.apply_symm_apply, hY]))
      show m.formCLM (e.symm X') (e.symm Y') = m.formCLM (e.symm X) (e.symm Y)
      rw [hX', hY', chartAd_eq_adjointRep]
      exact m.adjoint_invariant g _ _)
  have hB : ∀ X Y : E, B (e X) (e Y) = m.formCLM X Y := fun X Y => by
    rw [hBe]
    simp [eE]
  let K : LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) := Vec.map (e : E →L[ℝ] 𝔤)
  let one : LoopConnection E s [⋀^Fin 1]→L[ℝ] LoopConnection E s :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (LoopConnection E s) (LoopConnection E s) (0 : Fin 1)
      (ContinuousLinearMap.id ℝ _)
  let ϖ : LoopConnection E s → LoopConnection E s [⋀^Fin 2]→L[ℝ] ℝ := fun c =>
    (1 / 2 : ℝ) • Manifold.wedgeOneAt ((connForm B hs.out (K c)).bilinearComp K K) one one
  have hcont : Continuous (connForm B hs.out : Vec 𝔤 (s - 1) → _) :=
    (contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs.out).continuous
  have hval : ∀ c u w, ϖ c ![u, w] = connForm B hs.out (K c) (K u) (K w) := fun c u w => by
    refine (congrArg ((1 / 2 : ℝ) • ·)
      (ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one
        (E := LoopConnection E s) ((connForm B hs.out (K c)).bilinearComp K K)
          one one u w)).trans ?_
    simp only [one, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousLinearMap.id_apply, Matrix.cons_val_fin_one, ContinuousLinearMap.bilinearComp_apply,
      smul_eq_mul]
    rw [connForm_swap hι hinj hu h𝔤 hBs hBinf hBinv hs.out (K c) (K u) (K w)]
    ring
  have hbil : Continuous fun c => (connForm B hs.out (K c)).bilinearComp K K := by
    have h1 : Continuous fun c => (connForm B hs.out (K c)).comp K :=
      (hcont.comp K.continuous).clm_comp continuous_const
    exact (ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp
      (((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp h1).clm_comp continuous_const)
  have hϖc : Continuous ϖ :=
    Continuous.const_smul
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (LoopConnection E s) ℝ).continuous.comp
        (continuous_const.clm_comp (hbil.clm_comp continuous_const))) (1 / 2 : ℝ)
  -- the transport
  obtain ⟨H, hH, hHsm, -, -⟩ :=
    exists_groupTransport (T := (1 : ℝ)) (E := E) hι hinj hu h𝔤 hs.out
  have hFH : ∀ c t, ι (F c t) = transport (1 : ℝ) hs.out (Vec.map 𝔤.subtypeL (K c)) t :=
    rep_isHolonomy hι hinj hu h𝔤 he hF
  have agree : ∀ b α β : LoopAlgebra E s, ϖ (Vec.incl (sub_le_self s zero_le_one) b)
      ![Vec.incl (sub_le_self s zero_le_one) α, Vec.incl (sub_le_self s zero_le_one) β] =
      connectionIntegral m F (Vec.incl (sub_le_self s zero_le_one) b)
        (Vec.incl (sub_le_self s zero_le_one) α) (Vec.incl (sub_le_self s zero_le_one) β) :=
    fun b α β => by
      rw [hval, connectionIntegral_eq_pathForm hι hinj he hu h𝔤 m hB hFH hH hHsm b α β,
        ← Vec.incl_map, ← Vec.incl_map, ← Vec.incl_map,
        connForm_incl hι hinj hu h𝔤 hBs hBinf hBinv hs.out]
  refine ⟨ϖ, ⟨hϖc, agree⟩, fun ϖ' hϖ' => funext fun c => ?_⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl]
  have h3 : ∀ (ψ : LoopConnection E s → LoopConnection E s [⋀^Fin 2]→L[ℝ] ℝ)
      (u : LoopConnection E s),
      Continuous ψ → Continuous fun c => ψ c ![u, v 1] := fun ψ u hψ => by fun_prop
  refine congrFun (Vec.eq_of_forall_incl (h3 ϖ' (v 0) hϖ'.1) (h3 ϖ (v 0) hϖc)
    (sub_le_self s zero_le_one) fun b' => ?_) c
  refine congrFun (Vec.eq_of_forall_incl
    (F := fun u => ϖ' (Vec.incl (sub_le_self s zero_le_one) b') ![u, v 1])
    (G := fun u => ϖ (Vec.incl (sub_le_self s zero_le_one) b') ![u, v 1]) (by fun_prop)
    (by fun_prop) (sub_le_self s zero_le_one) fun α' => ?_) (v 0)
  refine congrFun (Vec.eq_of_forall_incl
    (F := fun w => ϖ' (Vec.incl (sub_le_self s zero_le_one) b')
      ![Vec.incl (sub_le_self s zero_le_one) α', w])
    (G := fun w => ϖ (Vec.incl (sub_le_self s zero_le_one) b')
      ![Vec.incl (sub_le_self s zero_le_one) α', w]) (by fun_prop)
    (by fun_prop) (sub_le_self s zero_le_one) fun β' => ?_) (v 1)
  rw [hϖ'.2, agree]

end LieGroup
