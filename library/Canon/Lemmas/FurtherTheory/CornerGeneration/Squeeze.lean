/-
Squeezing a strip along its first coordinate.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.LineMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing a strip along its first coordinate

An increasing change of the first coordinate of a strip which fixes both edges carries webs to
isotopic webs.

## Main definitions

* `FurtherTheory.CornerGeneration.IsSqueeze σ`: the changes of the first coordinate.
* `FurtherTheory.CornerGeneration.squeeze X Y P σ`: the map of the strip.

## Main results

* `FurtherTheory.CornerGeneration.exists_isSqueeze_left`,
  `FurtherTheory.CornerGeneration.exists_isSqueeze_right`: squeezing to one half.
* `FurtherTheory.CornerGeneration.IsStrip.isPushMap_squeeze`,
  `FurtherTheory.CornerGeneration.IsStrip.isotopic_pushWeb_squeeze`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein Skein.SLnTriangle

/-- A smooth function with positive derivative that fixes `0` and `1`. -/
structure IsSqueeze (σ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ σ
  deriv_pos : ∀ x, 0 < deriv σ x
  zero : σ 0 = 0
  one : σ 1 = 1

namespace IsSqueeze

variable {σ : ℝ → ℝ}

/-- A squeeze is increasing. -/
theorem strictMono (h : IsSqueeze σ) : StrictMono σ :=
  strictMono_of_deriv_pos h.deriv_pos

/-- A squeeze is differentiable. -/
theorem hasDerivAt (h : IsSqueeze σ) (x : ℝ) : HasDerivAt σ (deriv σ x) x :=
  (h.contDiff.differentiable (by simp) x).hasDerivAt

/-- A squeeze of the first coordinate stays in the strip. -/
theorem mem_stripRegion (h : IsSqueeze σ) {M : Set ℝ} {q : ℝ × ℝ} (hq : q ∈ stripRegion M) :
    (σ q.1, q.2) ∈ stripRegion M :=
  ⟨⟨h.zero.symm.trans_le (h.strictMono.monotone hq.1.1),
    (h.strictMono.monotone hq.1.2).trans_eq h.one⟩,
    fun h1 => hq.2 (h.strictMono.injective (h1.trans h.one.symm))⟩

/-- The functions between the identity and a squeeze. -/
theorem combine (h : IsSqueeze σ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsSqueeze fun x => (1 - u) * x + u * σ x where
  contDiff := (contDiff_const.mul contDiff_id).add (contDiff_const.mul h.contDiff)
  deriv_pos x := by
    have hd : HasDerivAt (fun x => (1 - u) * x + u * σ x) ((1 - u) * 1 + u * deriv σ x) x :=
      ((hasDerivAt_id x).const_mul (1 - u)).fun_add ((h.hasDerivAt x).const_mul u)
    rw [hd.deriv]
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · norm_num
    · nlinarith [mul_pos hlt (h.deriv_pos x), hu.2]
  zero := by rw [h.zero]; ring
  one := by rw [h.one]; ring

end IsSqueeze

/-- Half the identity plus half a smooth step. -/
theorem isSqueeze_step {c d : ℝ} (hc : 0 < c) (h0 : d ≤ 0) (h1 : 1 ≤ c + d) :
    IsSqueeze fun x => x / 2 + Real.smoothTransition (c * x + d) / 2 where
  contDiff := (contDiff_id.div_const 2).add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)).div_const 2)
  deriv_pos x := by
    have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (c * x + d))
        (c * x + d) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have h3 : HasDerivAt (fun x => c * x + d) (c * 1) x :=
      ((hasDerivAt_id x).const_mul c).add_const d
    have h4 := ((hasDerivAt_id x).div_const 2).fun_add ((h2.comp x h3).div_const 2)
    have h5 : 0 ≤ deriv Real.smoothTransition (c * x + d) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h6 := h4.deriv
    simp only [id, comp_apply] at h6
    rw [h6]
    have := mul_nonneg h5 hc.le
    linarith
  zero := by
    simp only [zero_div, zero_add, mul_zero]
    rw [Real.smoothTransition.zero_of_nonpos h0, zero_div]
  one := by
    simp only [mul_one]
    rw [Real.smoothTransition.one_of_one_le h1]
    norm_num

/-- Squeezing everything but a collar of the left edge to the right half. -/
theorem exists_isSqueeze_left {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ σ, IsSqueeze σ ∧ ∀ x, δ / 2 ≤ x → σ x = (1 + x) / 2 := by
  have h2 : 1 ≤ 2 / δ + 0 := by
    rw [add_zero, le_div_iff₀ hδ]
    linarith
  refine ⟨_, isSqueeze_step (c := 2 / δ) (d := 0) (by positivity) le_rfl h2, fun x hx => ?_⟩
  have h3 : 1 ≤ 2 / δ * x + 0 := by
    rw [add_zero, div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith
  rw [Real.smoothTransition.one_of_one_le h3]
  ring

/-- Squeezing everything but a collar of the right edge to the left half. -/
theorem exists_isSqueeze_right {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ σ, IsSqueeze σ ∧ ∀ x, x ≤ 1 - δ / 2 → σ x = x / 2 := by
  have h2 : 1 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  refine ⟨_, isSqueeze_step (c := 2 / δ) (d := 1 - 2 / δ) (by positivity) (by linarith)
    (by linarith), fun x hx => ?_⟩
  have h3 : 2 / δ * x + (1 - 2 / δ) ≤ 0 := by
    have h4 : 2 / δ * x ≤ 2 / δ * (1 - δ / 2) := mul_le_mul_of_nonneg_left hx (by positivity)
    have h5 : 2 / δ * (1 - δ / 2) = 2 / δ - 1 := by field_simp
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h3]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The map of the strip that changes the first coordinate by `σ`. -/
def squeeze (X Y : S → ℝ) (P : ℝ × ℝ → S) (σ : ℝ → ℝ) (z : S) : S :=
  P (σ (X z), Y z)

namespace IsStrip

variable {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S} {σ : ℝ → ℝ} {z : S}

/-- The first coordinate is differentiable. -/
theorem mdifferentiableAt_fst (h : IsStrip M X Y P) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) X z :=
  h.contMDiff_fst.mdifferentiableAt (by simp)

/-- The second coordinate is differentiable. -/
theorem mdifferentiableAt_snd (h : IsStrip M X Y P) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) Y z :=
  h.contMDiff_snd.mdifferentiableAt (by simp)

/-- Points with equal coordinates are equal. -/
theorem ext (h : IsStrip M X Y P) {z z' : S} (h1 : X z = X z') (h2 : Y z = Y z') : z = z' := by
  rw [← h.point_coord z, ← h.point_coord z', h1, h2]

/-- The derivatives of the coordinates determine a tangent vector. -/
theorem eq_zero_of_slope (h : IsStrip M X Y P) {v : EuclideanSpace ℝ (Fin 2)}
    (h1 : slope X z v = 0) (h2 : slope Y z v = 0) : v = 0 := by
  have hX := (h.mdifferentiableAt_fst (z := z)).hasMFDerivAt
  have hY := (h.mdifferentiableAt_snd (z := z)).hasMFDerivAt
  have hXY : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun y => (X y, Y y)) z
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) X z).prod (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y z)) :=
    ⟨hX.1.prodMk hY.1, hX.2.prodMk hY.2⟩
  have hP := ((h.contMDiffOn_point _ (h.mem_region z)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have hsub : univ ⊆ (fun y => (X y, Y y)) ⁻¹' stripRegion M := fun y _ => h.mem_region y
  have hc := hP.comp z (hXY.hasMFDerivWithinAt (s := univ)) hsub
  rw [hasMFDerivWithinAt_univ] at hc
  have hid := (hasMFDerivAt_id (I := 𝓡∂ 2) z).congr_of_eventuallyEq (f₁ := P ∘ fun y => (X y, Y y))
    (Filter.Eventually.of_forall h.point_coord)
  have he := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
    (hasMFDerivAt_unique hid hc)
  have h3 : ((slope X z v, slope Y z v) : ℝ × ℝ) = 0 := Prod.ext h1 h2
  exact he.trans ((congrArg (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) P (stripRegion M) (X z, Y z))
    h3).trans (map_zero _))

/-- The first coordinate of a squeezed point. -/
theorem fst_squeeze (h : IsStrip M X Y P) (hσ : IsSqueeze σ) (z : S) :
    X (squeeze X Y P σ z) = σ (X z) :=
  h.fst_point _ (hσ.mem_stripRegion (h.mem_region z))

/-- The second coordinate of a squeezed point. -/
theorem snd_squeeze (h : IsStrip M X Y P) (hσ : IsSqueeze σ) (z : S) :
    Y (squeeze X Y P σ z) = Y z :=
  h.snd_point _ (hσ.mem_stripRegion (h.mem_region z))

/-- Squeezing is smooth. -/
theorem contMDiff_squeeze (h : IsStrip M X Y P) (hσ : IsSqueeze σ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (squeeze X Y P σ) :=
  h.contMDiffOn_point.comp_contMDiff
    ((hσ.contDiff.contMDiff.comp h.contMDiff_fst).prodMk_space h.contMDiff_snd)
    fun z => hσ.mem_stripRegion (h.mem_region z)

/-- The map fixes the edges. -/
theorem squeeze_of_mem_boundary (h : IsStrip M X Y P) (hσ : IsSqueeze σ)
    (hz : z ∈ (𝓡∂ 2).boundary S) : squeeze X Y P σ z = z := by
  refine h.ext ?_ (h.snd_squeeze hσ z)
  rw [h.fst_squeeze hσ]
  rcases (h.boundary_iff z).1 hz with h0 | h0 <;> rw [h0]
  exacts [hσ.zero, hσ.one]

section Maps

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  {M' : Set ℝ} {X' Y' : S' → ℝ} {P' : ℝ × ℝ → S'} {G : S → S'} {f : ℝ → ℝ}

/-- A map between strips which acts on both coordinates separately has injective differentials. -/
theorem injective_mfderiv (h : IsStrip M X Y P) (h' : IsStrip M' X' Y' P')
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G) (hσ : IsSqueeze σ) (hf : Differentiable ℝ f)
    (hf' : ∀ x, deriv f x ≠ 0) (hX : ∀ z, X' (G z) = σ (X z)) (hY : ∀ z, Y' (G z) = f (Y z))
    (z : S) : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G z) := by
  refine (injective_iff_map_eq_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) G z)).2 fun v hv => ?_
  have hd := hG.mdifferentiableAt (x := z) (by simp)
  have h1 := slope_comp h.mdifferentiableAt_fst h'.mdifferentiableAt_fst hd (hσ.hasDerivAt _)
    (Filter.Eventually.of_forall hX) v
  have h2 := slope_comp h.mdifferentiableAt_snd h'.mdifferentiableAt_snd hd (hf _).hasDerivAt
    (Filter.Eventually.of_forall hY) v
  have h0 : ∀ Z : S' → ℝ, slope Z (G z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) G z v) = 0 := fun Z =>
    (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Z (G z)) hv).trans (map_zero _)
  rw [h0] at h1 h2
  exact h.eq_zero_of_slope ((mul_eq_zero.1 h1.symm).resolve_left (hσ.deriv_pos _).ne')
    ((mul_eq_zero.1 h2.symm).resolve_left (hf' _))

/-- A map between strips which acts on both coordinates separately carries webs. -/
theorem isPushMap (h : IsStrip M X Y P) (h' : IsStrip M' X' Y' P')
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G) (hσ : IsSqueeze σ) (hf : Differentiable ℝ f)
    (hf' : ∀ x, deriv f x ≠ 0) (hfi : Injective f) (hX : ∀ z, X' (G z) = σ (X z))
    (hY : ∀ z, Y' (G z) = f (Y z))
    (hsep : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ y ∈ (𝓡∂ 2).boundary S,
      connectedComponentIn ((𝓡∂ 2).boundary S') (G x) =
        connectedComponentIn ((𝓡∂ 2).boundary S') (G y) →
      connectedComponentIn ((𝓡∂ 2).boundary S) x = connectedComponentIn ((𝓡∂ 2).boundary S) y) :
    IsPushMap (𝓡∂ 2) (𝓡∂ 2) (Prod.map G (id : ℝ → ℝ)) where
  contMDiff := hG.prodMap contMDiff_id
  injective := Injective.prodMap (fun x y hxy => h.ext
    (hσ.strictMono.injective (by rw [← hX, ← hX, hxy])) (hfi (by rw [← hY, ← hY, hxy])))
    injective_id
  injective_mfderiv x := by
    rw [mfderiv_prodMap (hG.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact (h.injective_mfderiv h' hG hσ hf hf' hX hY x.1).prodMap injective_id
  boundary_iff x := by
    rw [h'.boundary_iff, h.boundary_iff, Prod.map_fst, hX]
    exact or_congr ⟨fun e => hσ.strictMono.injective (e.trans hσ.zero.symm),
      fun e => (congrArg σ e).trans hσ.zero⟩
      ⟨fun e => hσ.strictMono.injective (e.trans hσ.one.symm), fun e => (congrArg σ e).trans hσ.one⟩
  vertical x _ r hr := ⟨r, hr, by
    rw [mfderiv_prodMap (hG.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) G x.1)) rfl⟩
  separated x y hx hy hc hh := ⟨hsep _ hx _ hy hc, hh⟩

end Maps

/-- Squeezing carries webs. -/
theorem isPushMap_squeeze (h : IsStrip M X Y P) (hσ : IsSqueeze σ) :
    IsPushMap (𝓡∂ 2) (𝓡∂ 2) (Prod.map (squeeze X Y P σ) (id : ℝ → ℝ)) :=
  h.isPushMap h (h.contMDiff_squeeze hσ) hσ differentiable_id (fun x => by simp) injective_id
    (h.fst_squeeze hσ) (h.snd_squeeze hσ) fun x hx y hy hc => by
      rwa [h.squeeze_of_mem_boundary hσ hx, h.squeeze_of_mem_boundary hσ hy] at hc

/-- Without a change of the first coordinate nothing moves. -/
theorem squeeze_id (h : IsStrip M X Y P) : squeeze X Y P (fun x => x) = id :=
  funext h.point_coord

/-- **Squeezing is an isotopy.** -/
theorem isotopic_pushWeb_squeeze [IsManifold (𝓡∂ 2) ∞ S] (h : IsStrip M X Y P)
    (hσ : IsSqueeze σ) {n : ℕ} (W : FramedWeb (𝓡∂ 2) S n) :
    W.Isotopic ((h.isPushMap_squeeze hσ).pushWeb W) := by
  let s : ℝ → ℝ → ℝ := fun u x =>
    (1 - Real.smoothTransition u) * x + Real.smoothTransition u * σ x
  have hs : ∀ u, IsSqueeze (s u) := fun u =>
    hσ.combine ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => X q.2.1 :=
    h.contMDiff_fst.comp (_root_.contMDiff_fst.comp _root_.contMDiff_snd)
  have hY : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => Y q.2.1 :=
    h.contMDiff_snd.comp (_root_.contMDiff_fst.comp _root_.contMDiff_snd)
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp _root_.contMDiff_fst
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Prod.map (squeeze X Y P (s q.1)) (id : ℝ → ℝ) q.2 := by
    refine ContMDiff.prodMk ?_ (_root_.contMDiff_snd.comp _root_.contMDiff_snd)
    refine h.contMDiffOn_point.comp_contMDiff ?_ fun q =>
      (hs q.1).mem_stripRegion (h.mem_region q.2.1)
    exact (((contMDiff_const.sub hu).mul hX).add
      (hu.mul (hσ.contDiff.contMDiff.comp hX))).prodMk_space hY
  have hi := isotopic_pushWeb_of_family hΨ (fun u _ => h.isPushMap_squeeze (hs u)) W
  have h0 : s 0 = fun x => x := funext fun x => by simp [s]
  have h1 : s 1 = σ := funext fun x => by simp [s]
  have key : ∀ {τ τ' : ℝ → ℝ} (hτ : IsSqueeze τ) (hτ' : IsSqueeze τ'), τ = τ' →
      (h.isPushMap_squeeze hτ).pushWeb W = (h.isPushMap_squeeze hτ').pushWeb W := by
    rintro τ _ hτ hτ' rfl
    rfl
  have hid : IsSqueeze fun x : ℝ => x := ⟨contDiff_id, fun x => by simp, rfl, rfl⟩
  have h2 : (h.isPushMap_squeeze hid).pushWeb W = W := by
    have h3 : Prod.map (squeeze X Y P fun x => x) (id : ℝ → ℝ) = id := by
      rw [h.squeeze_id, Prod.map_id]
    have h4 : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (id : S × ℝ → S × ℝ) = id := funext fun x => by
      obtain ⟨p, v, w⟩ := x
      refine tangentPair_ext rfl ?_ ?_ <;> rw [mfderiv_id] <;> rfl
    refine FramedWeb.ext ?_ ?_ (funext fun k => ?_)
    · show tangentPairMap _ '' W.frames = _
      rw [h3, h4, image_id]
    · show Prod.map _ _ '' W.vertices = _
      rw [h3, image_id]
    · show Prod.map _ _ '' W.states k = _
      rw [h3, image_id]
  rwa [key (hs 0) hid h0, key (hs 1) hσ h1, h2] at hi

end IsStrip

end FurtherTheory.CornerGeneration
