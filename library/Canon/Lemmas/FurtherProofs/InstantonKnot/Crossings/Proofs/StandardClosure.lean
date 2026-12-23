/-
The standard closure of a knot is a circle closure.
-/
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.FreeAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Proofs.KnotPiece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SmoothPush
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.TurnedPiece

/-!
# The standard closure of a knot

The exterior of a knot of the 3-sphere and the piece of the three-torus make up a circle closure of
the knot, with respect to a wider tube.

## Main results

* `InstantonKnot.closes_of_diffeomorph`: every marked manifold diffeomorphic to the standard closure
  with its surface is a circle closure.
-/

open Set Filter Topology Real Function Knot
open scoped Manifold ContDiff
open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Link (𝓡 3) M 1} (T : Tube K)

/-- The wider tube of the circle closure. -/
def wideTube : Tube K := T.scale (7 / 4) (by norm_num)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem apply_mem_exterior_wideTube_iff {t : ℝ} {w : ℂ} :
    T 0 (t, w) ∈ (wideTube T).exterior ↔ 7 / 4 ≤ ‖w‖ := by
  have h : T 0 (t, w) = wideTube T 0 (t, ((7 / 4 : ℝ) : ℂ)⁻¹ * w) := by
    rw [wideTube, Tube.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (by norm_num))]
  rw [h, Tube.apply_mem_exterior_iff, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num), le_inv_mul_iff₀ (by norm_num), mul_one]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem mem_exterior_wideTube_of_notMem_range {x : M} (hx : x ∉ range (T 0)) :
    x ∈ (wideTube T).exterior := fun h => by
  obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
  exact hx ⟨(p.1, _), by rw [Fin.eq_zero i, wideTube, Tube.scale_apply]⟩

open Classical in
/-- The complement of the knot in the closure: the points of the tube are first pushed off the
solid torus. -/
def closureInclusion (ρ : ℂ → ℂ) (x : M) : Closed T :=
  (gluing T).inl (if h : T.push ρ x ∈ exteriorInterior T then ⟨_, h⟩ else basePoint T)

variable {T} {ρ : ℂ → ℂ}

theorem closureInclusion_apply (h1 : ∀ w ≠ 0, 1 < ‖ρ w‖) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    closureInclusion T ρ (T 0 (t, w)) =
      (gluing T).inl ⟨T 0 (t, ρ w), (apply_mem_exteriorInterior_iff T t _).2 (h1 w hw)⟩ := by
  have h : T.push ρ (T 0 (t, w)) = T 0 (t, ρ w) := T.push_apply ρ 0 t w
  rw [closureInclusion, dif_pos (h ▸ (apply_mem_exteriorInterior_iff T t _).2 (h1 w hw))]
  exact congrArg _ (Subtype.ext h)

theorem exists_closureInclusion_of_mem (hR : ∀ w, 7 / 4 ≤ ‖w‖ → ρ w = w) {x : M}
    (hx : x ∈ (wideTube T).exterior) :
    ∃ h : x ∈ exteriorInterior T, closureInclusion T ρ x = (gluing T).inl ⟨x, h⟩ := by
  have h : T.push ρ x = x ∧ x ∈ exteriorInterior T := by
    by_cases hx' : x ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hx'
      have hw := (apply_mem_exterior_wideTube_iff T).1 hx
      exact ⟨by rw [T.push_apply, hR w hw], (apply_mem_exteriorInterior_iff T t w).2 (by linarith)⟩
    · refine ⟨T.push_of_forall_ne ρ fun i p hp => hx' ⟨p, by rwa [Fin.eq_zero i] at hp⟩, ?_⟩
      show 0 < levelFn T x
      rw [levelFn_of_notMem T hx']
      exact one_pos
  refine ⟨h.2, ?_⟩
  rw [closureInclusion, dif_pos (h.1.symm ▸ h.2)]
  exact congrArg _ (Subtype.ext h.1)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The levels of the wider tube in the square. -/
theorem toPiece_mem_squareSublevel_iff {t : ℝ} {w : ℂ} (h₁ : 1 < ‖w‖) (h₂ : ‖w‖ < 2) :
    (toPiece T (T 0 (t, w))).1 ∈ squareSublevel (16 / 49) ↔ 7 / 4 ≤ ‖w‖ := by
  obtain ⟨hm, -, hl⟩ := toTorus_mem_openSquare T (t := t) h₁
  rw [coe_toPiece T h₁.le h₂, mem_squareSublevel_iff (by norm_num), and_iff_right hm, hl,
    inv_le_comm₀ (by positivity) (by norm_num)]
  constructor <;> intro h <;> nlinarith

/-- The rest of the closure is a part of the piece. -/
theorem compl_image_exterior (hR : ∀ w, 7 / 4 ≤ ‖w‖ → ρ w = w) :
    (closureInclusion T ρ '' (wideTube T).exterior)ᶜ =
      (gluing T).inr '' {y | y.1 ∉ squareSublevel (16 / 49)} := by
  ext z
  constructor
  · intro hz
    obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj z
    · have hx : x.1 ∉ (wideTube T).exterior := fun h => by
        obtain ⟨h', e⟩ := exists_closureInclusion_of_mem hR h
        exact hz ⟨x.1, h, e⟩
      have hx' : x.1 ∈ range (T 0) := not_not.1 fun h =>
        hx (mem_exterior_wideTube_of_notMem_range T h)
      obtain ⟨⟨t, w⟩, e⟩ := hx'
      have h₁ : 1 < ‖w‖ := (apply_mem_exteriorInterior_iff T t w).1 (e ▸ x.2)
      have h₂ : ‖w‖ < 7 / 4 := not_le.1 fun h => hx (e ▸ (apply_mem_exterior_wideTube_iff T).2 h)
      have hU : x ∈ (gluing T).U := ⟨(t, w), ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩, e⟩
      refine ⟨(gluing T).σ x, fun h => ?_, (gluing T).inr_σ hU⟩
      rw [show (gluing T).σ x = toPiece T (T 0 (t, w)) by rw [e]; rfl,
        toPiece_mem_squareSublevel_iff h₁ (by linarith)] at h
      linarith
    · refine ⟨y, fun h => hz ?_, rfl⟩
      obtain ⟨ho, hl⟩ := (mem_squareSublevel_iff (by norm_num)).1 h
      obtain ⟨t, w, e, h₁, h₂, hl', -⟩ := fromTorus_spec T ho y.2
      have hw : 7 / 4 ≤ ‖w‖ := by
        rw [← hl', inv_le_comm₀ (by positivity) (by norm_num)] at hl
        nlinarith
      have hext : fromTorus T y.1 ∈ (wideTube T).exterior :=
        e ▸ (apply_mem_exterior_wideTube_iff T).2 hw
      obtain ⟨h', e'⟩ := exists_closureInclusion_of_mem hR hext
      refine ⟨_, hext, e'.trans ?_⟩
      show _ = (gluing T).inr y
      rw [(gluing T).inr_of_mem ho]
      exact congrArg _ (Subtype.ext (coe_fromPiece T ho).1.symm)
  · rintro ⟨y, hy, rfl⟩ ⟨x, hx, e⟩
    obtain ⟨h', e'⟩ := exists_closureInclusion_of_mem hR hx
    obtain ⟨hU, e2⟩ := (gluing T).inl_eq_inr_iff.1 (e'.symm.trans e)
    obtain ⟨t, w, h₁, h₂, e3⟩ := exists_of_mem_shellBand T hU
    refine hy ?_
    rw [← e2, show (gluing T).σ ⟨x, h'⟩ = toPiece T (T 0 (t, w)) by rw [e3]; rfl,
      toPiece_mem_squareSublevel_iff h₁ h₂]
    exact (apply_mem_exterior_wideTube_iff T).1 ((show T 0 (t, w) = x from e3) ▸ hx)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem turnPiece_toPiece (c : Circle) {t : ℝ} {w : ℂ} (h₁ : 1 ≤ ‖w‖) (h₂ : ‖w‖ < 2) :
    turnPiece c (toPiece T (T 0 (t, w))) = toPiece T (T 0 (t, c * w)) := by
  have hn : ‖(c : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
  have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h₁)
  have hp : phase (c * w) = c * phase w := Circle.ext (by
    rw [coe_phase (mul_ne_zero (Circle.coe_ne_zero c) hw), Circle.coe_mul, coe_phase hw, hn,
      mul_div_assoc])
  refine Subtype.ext ?_
  show turnTorus c (toPiece T (T 0 (t, w))).1 = _
  rw [coe_toPiece T h₁ h₂, coe_toPiece T (hn.symm ▸ h₁) (hn.symm ▸ h₂), toTorus, toTorus,
    (shell_data T).2, (shell_data T).2, turnTorus_squareInTorus, discCoord_apply, discCoord_apply,
    hp, hn]

theorem inl_eq_inr_toPiece {t : ℝ} {w : ℂ} (h : T 0 (t, w) ∈ exteriorInterior T) (h₂ : ‖w‖ < 2) :
    (gluing T).inl ⟨T 0 (t, w), h⟩ = (gluing T).inr (toPiece T (T 0 (t, w))) :=
  ((gluing T).inr_σ (x := ⟨T 0 (t, w), h⟩) ⟨(t, w), ⟨trivial, mem_ball_zero_iff.2 h₂⟩, rfl⟩).symm

theorem closureInclusion_eq_inr (h1 : ∀ w ≠ 0, 1 < ‖ρ w‖)
    (h2 : ∀ w ≠ 0, ‖w‖ < 7 / 4 → ‖ρ w‖ < 7 / 4) (t : ℝ) {w : ℂ} (hw : w ≠ 0) (hw2 : ‖w‖ < 7 / 4) :
    closureInclusion T ρ (T 0 (t, w)) = (gluing T).inr (toPiece T (T 0 (t, ρ w))) := by
  rw [closureInclusion_apply h1 t hw, inl_eq_inr_toPiece _ ((h2 w hw hw2).trans (by norm_num))]

/-- The surface is off the exterior. -/
theorem surfaceDual_closureInclusion (hR : ∀ w, 7 / 4 ≤ ‖w‖ → ρ w = w) {x : M}
    (hx : x ∈ (wideTube T).exterior) : surfaceDual T (closureInclusion T ρ x) = -1 := by
  obtain ⟨h, e⟩ := exists_closureInclusion_of_mem hR hx
  have hl : shellLevel T x ≤ 1 / 3 := by
    by_cases hx' : x ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hx'
      have hw := (apply_mem_exterior_wideTube_iff T).1 hx
      rw [(shell_data T).1, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    · simp [shellLevel, show discCoord T x = 0 from extend_apply' _ _ _ hx']
  rw [e]
  show -(Circle.exp (π * squareHeight T x) : ℂ) = -1
  rw [squareHeight, levelCut_of_le hl, zero_mul, mul_zero, Circle.exp_zero, Circle.coe_one]

/-- The surface consists of orbits. -/
theorem surfaceDual_turnPiece (c : Circle) (y : piece) :
    surfaceDual T ((gluing T).inr (turnPiece c y)) = surfaceDual T ((gluing T).inr y) := by
  have h (k : Fin 3) (hk : k ≠ 0) : torusCoord k (turnTorus c y.1) = torusCoord k y.1 := by
    fin_cases k
    · exact absurd rfl hk
    · exact torusCoord_one _ _ _
    · exact torusCoord_two _ _ _
  have ho : turnTorus c y.1 ∈ openSquare ↔ y.1 ∈ openSquare := by
    simp only [openSquare, mem_ofPred_eq, h 1 (by decide), h 2 (by decide)]
  rw [surfaceDual, glueFun_inr T fun x hx => innerDual_toPiece T hx,
    glueFun_inr T fun x hx => innerDual_toPiece T hx]
  show innerDual (turnTorus c y.1) = innerDual y.1
  by_cases hy : y.1 ∈ openSquare
  · simp only [innerDual, if_pos hy, if_pos (ho.2 hy), squareCoord, h 1 (by decide),
      h 2 (by decide)]
  · simp only [innerDual, if_neg hy, if_neg (mt ho.1 hy), h 2 (by decide)]

section Push

variable (h1 : ∀ w ≠ 0, 1 < ‖ρ w‖) (hR : ∀ w, 7 / 4 ≤ ‖w‖ → ρ w = w)

include h1 hR

theorem push_mem_exteriorInterior {x : M} (hx : x ∉ K.carrier) :
    T.push ρ x ∈ exteriorInterior T := by
  by_cases hx' : x ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := hx'
    have hw : w ≠ 0 := fun hw => hx (by
      rw [hw, T.core]
      exact mem_iUnion.2 ⟨0, t, rfl⟩)
    rw [T.push_apply]
    exact (apply_mem_exteriorInterior_iff T t _).2 (h1 w hw)
  · rw [T.push_of_forall_ne ρ fun i p hp => hx' ⟨p, by rwa [Fin.eq_zero i] at hp⟩]
    exact (exists_closureInclusion_of_mem hR (mem_exterior_wideTube_of_notMem_range T hx')).1

theorem injOn_closureInclusion (hρ : InjOn ρ {0}ᶜ) : InjOn (closureInclusion T ρ) K.carrierᶜ := by
  intro x hx y hy h
  rw [closureInclusion, closureInclusion, dif_pos (push_mem_exteriorInterior h1 hR hx),
    dif_pos (push_mem_exteriorInterior h1 hR hy)] at h
  exact injOn_push T hρ hx hy (congrArg Subtype.val ((gluing T).inl_injective h))

theorem isLocalDiffeomorphAt_closureInclusion
    (hρ : ∀ w ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ρ w) {x : M} (hx : x ∉ K.carrier) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (closureInclusion T ρ) x := by
  classical
  have hp := isLocalDiffeomorphAt_push T hρ hR hx
  have hm := push_mem_exteriorInterior (T := T) h1 hR hx
  let g : M → exteriorInterior T := fun y =>
    if h : T.push ρ y ∈ exteriorInterior T then ⟨_, h⟩ else basePoint T
  have hg : Subtype.val ∘ g =ᶠ[𝓝 x] T.push ρ := by
    filter_upwards [hp.contMDiffAt.continuousAt.eventually
      ((exteriorInterior T).isOpen.mem_nhds hm)] with y hy
    simp only [g, comp_apply, dif_pos (show T.push ρ y ∈ exteriorInterior T from hy)]
  have hgc : ContinuousAt g x :=
    IsInducing.subtypeVal.continuousAt_iff.2 (hp.contMDiffAt.continuousAt.congr hg.symm)
  have hgl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x :=
    IsLocalDiffeomorphAt.of_comp_left hgc
      (Manifold.isLocalDiffeomorph_subtype_val _ (g x))
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hp hg.symm)
  exact hgl.comp _ _ ((gluing T).isLocalDiffeomorphAt_inl (isSmooth_gluing T) (g x))

end Push

variable (T) in
/-- A meridian in the shell of the tube. -/
def meridianPoint {r : ℝ} (hr : 1 < r) (c : Circle) : exteriorInterior T :=
  ⟨T 0 (0, r * c), (apply_mem_exteriorInterior_iff T 0 _).2 (by
    rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)])⟩

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **The standard closure of a knot is a circle closure.**  So is every marked manifold that is
diffeomorphic to it with its surface. -/
theorem closes_of_diffeomorph {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : ((Manifold.sphereOrientation 3).restrictOpens (exteriorInterior T)).Preserves oY
      (gluing T).inl) {A : Marked} (f : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ A.Y)
    (hf : oY.Preserves A.orientation f) {χ : ℂ → ℂ} (hχ : χ (-1) = -1)
    (hs : ∀ z, A.surface (f z) = χ (surfaceDual T z))
    (hc : IsConnected {z : Closed T | χ (surfaceDual T z) = 1}) (hg : A.genus = 1)
    (hd : ∀ (r : ℝ) (hr : 1 < r), SameClassOn univ (fun c : Circle => (c : ℂ))
      fun c => A.grading (f ((gluing T).inl (meridianPoint T hr c)))) : A.Closes K := by
  obtain ⟨ρ, hρ, hinj, h1, hrot, hR, h2⟩ := exists_pushOff (R := 7 / 4) (by norm_num)
  have h1' : ∀ w ≠ 0, 1 < ‖ρ w‖ := fun w hw => (h1 w hw).1
  have hloc : ∀ x ∉ K.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (closureInclusion T ρ) x :=
    fun x => isLocalDiffeomorphAt_closureInclusion h1' hR hρ
  have hpres : ∀ x ∉ K.carrier,
      (Manifold.sphereOrientation 3).PreservesAt oY (closureInclusion T ρ) x := by
    have hpc := K.pathConnectedSpace_complement_knot
    have hconn : IsPreconnected K.carrierᶜ := isPreconnected_iff_preconnectedSpace.2
      (inferInstanceAs (PreconnectedSpace ↥K.complement))
    have h3 : T 0 (0, 3) ∈ exteriorInterior T := (apply_mem_exteriorInterior_iff T 0 3).2 (by simp)
    have h3' : T 0 (0, 3) ∉ K.carrier := fun h => by
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
      exact absurd (T.injective ((T.core j t).trans ht)).2.1 (by norm_num)
    refine fun x hx => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) hconn hloc h3' ?_ hx
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (w := ⟨_, h3⟩)
      ((Manifold.sphereOrientation 3).restrictOpens_preserves (exteriorInterior T) _)
      ((hY ⟨_, h3⟩).congr_of_eventuallyEq ?_) ((hloc _ h3').contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
    have hO : IsOpen (T 0 '' {p | 7 / 4 < ‖p.2‖}) :=
      T.isOpenMap 0 _ (isOpen_lt continuous_const (by fun_prop))
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (hO.mem_nhds ⟨(0, 3), by norm_num, rfl⟩)] with y hy
    obtain ⟨⟨t, w⟩, hw, e⟩ := hy
    obtain ⟨h, e'⟩ := exists_closureInclusion_of_mem hR (x := y.1)
      (e ▸ (apply_mem_exterior_wideTube_iff T).2 (le_of_lt hw))
    exact e'.symm
  set U : Set piece := {y | y.1 ∉ squareSublevel (16 / 49)} with hU
  have himage : (f ∘ closureInclusion T ρ '' (wideTube T).exterior)ᶜ =
      (f ∘ (gluing T).inr) '' U := by
    have hb : Bijective f := f.bijective
    rw [image_comp, image_comp, ← image_compl_eq hb, compl_image_exterior hR]
  have hUne : U.Nonempty := by
    have h : ‖((3 / 2 : ℝ) : ℂ)‖ = 3 / 2 := by rw [Complex.norm_real]; norm_num
    refine ⟨toPiece T (T 0 (0, (3 / 2 : ℝ))), fun h' => ?_⟩
    rw [toPiece_mem_squareSublevel_iff (by rw [h]; norm_num) (by rw [h]; norm_num), h] at h'
    norm_num at h'
  obtain ⟨act, hact, hmul⟩ := exists_isFreeCircleAction_image (J := 𝓡 3) (φ := turnPiece) (U := U)
    (f := f ∘ (gluing T).inr)
    ((isClosed_squareSublevel _).isOpen_compl.preimage continuous_subtype_val) hUne
    (fun c y hy h => hy ((turnTorus_mem_squareSublevel_iff c).1 h))
    (fun y _ => Subtype.ext (turnTorus_one y.1))
    (fun b c y _ => Subtype.ext (turnTorus_mul b c y.1)) (fun c y _ h => by
      have h1 := congrArg (fun z : piece => torusCoord 0 z.1) h
      simpa [turnPiece, turnTorus] using h1) contMDiff_turnPiece.contMDiffOn
    (fun y _ => ((gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T) y).comp _ _
      (f.isLocalDiffeomorph _)) (f.injective.comp (gluing T).inr_injective).injOn
  have hfi : InjOn (f ∘ closureInclusion T ρ) K.carrierᶜ :=
    f.injective.injOn.comp (injOn_closureInclusion h1' hR hinj) (mapsTo_univ _ _)
  have hfl : ∀ x ∉ K.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ closureInclusion T ρ) x :=
    fun x hx => (hloc x hx).comp _ _ (f.isLocalDiffeomorph _)
  have hfs : ∀ x ∈ (wideTube T).exterior, A.surface ((f ∘ closureInclusion T ρ) x) = -1 :=
    fun x hx => (hs _).trans (by rw [surfaceDual_closureInclusion hR hx, hχ])
  have hfc : IsConnected {y | A.surface y = 1} := by
    convert hc.image f f.continuous.continuousOn using 1
    ext y
    constructor
    · intro hy
      exact ⟨f.symm y, by rw [mem_ofPred_eq, ← hs, f.apply_symm_apply]; exact hy,
        f.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hs z).trans hz
  refine ⟨wideTube T, f ∘ closureInclusion T ρ, act,
    Tube.scale_preservesOrientation hT (by norm_num), ?_⟩
  constructor
  · exact hfi
  · exact hfl
  · exact fun x hx => Manifold.Orientation.PreservesAt.comp (hf _) (hpres x hx)
      (f.mdifferentiable (by simp) _) ((hloc x hx).contMDiffAt.mdifferentiableAt (by simp))
  · rwa [himage]
  · exact Marked.isConnected_diff_of_knot _ hfi hfl hfs hfc
  · intro c j t w hw hw1
    obtain rfl := Fin.eq_zero j
    have h74 : ((7 / 4 : ℝ) : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (by norm_num)) hw
    have hlt : ‖((7 / 4 : ℝ) : ℂ) * w‖ < 7 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hρ1 := h1' _ h74
    have hρ2 := h2 _ h74 hlt
    have hn : ‖(c : ℂ) * (((7 / 4 : ℝ) : ℂ) * w)‖ = ‖((7 / 4 : ℝ) : ℂ) * w‖ := by
      rw [norm_mul, Circle.norm_coe, one_mul]
    have hmem : toPiece T (T 0 (t, ρ (((7 / 4 : ℝ) : ℂ) * w))) ∈ U := fun h => by
      have := (toPiece_mem_squareSublevel_iff hρ1 (hρ2.trans (by norm_num))).1 h
      linarith
    show act c (f (closureInclusion T ρ (T 0 (t, ((7 / 4 : ℝ) : ℂ) * w)))) =
      f (closureInclusion T ρ (T 0 (t, ((7 / 4 : ℝ) : ℂ) * (c * w))))
    rw [mul_left_comm, closureInclusion_eq_inr h1' h2 t h74 hlt, closureInclusion_eq_inr h1' h2 t
      (mul_ne_zero (Circle.coe_ne_zero c) h74) (hn.symm ▸ hlt), hrot,
      ← turnPiece_toPiece c hρ1.le (hρ2.trans (by norm_num))]
    exact hmul c _ hmem
  · exact hfs
  · rw [himage]
    rintro c _ ⟨y, hy, rfl⟩
    rw [hmul c y hy, comp_apply, comp_apply, hs, hs, surfaceDual_turnPiece]
  · exact hfc
  · exact hg
  · intro j
    obtain rfl := Fin.eq_zero j
    have h78 : ((7 / 8 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num)
    obtain ⟨hn, r, hr, e⟩ := h1 _ h78
    have hr1 : 1 < r * (7 / 8) := by
      rwa [e, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
    refine (hd _ hr1).congr (fun _ _ => rfl) fun c _ => ?_
    have e1 : ((7 / 4 : ℝ) : ℂ) * (c / 2) = c * ((7 / 8 : ℝ) : ℂ) := by push_cast; ring
    show A.grading (f _) =
      A.grading (f (closureInclusion T ρ (T 0 (0, ((7 / 4 : ℝ) : ℂ) * (c / 2)))))
    rw [e1, closureInclusion_apply h1' 0 (mul_ne_zero (Circle.coe_ne_zero c) h78)]
    refine congrArg (fun x => A.grading (f ((gluing T).inl x))) (Subtype.ext ?_)
    show T 0 (0, _) = T 0 (0, _)
    rw [hrot, e, mul_comm, Complex.ofReal_mul]

end FurtherProofs.InstantonKnot

end
