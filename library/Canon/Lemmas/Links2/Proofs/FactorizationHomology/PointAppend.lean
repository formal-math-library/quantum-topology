import Canon.Lemmas.Links2.Proofs.FactorizationHomology.PointFamily
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.SmoothSqueeze
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternAppend
import Canon.Published2.FramedConfiguration.Stabilize

/-!
# Adding a framed point on the surface of a gluing pattern

The proofs squeeze a family of framed points on the surface of a gluing pattern away from the marked
disc and add the centre of this disc as a new point. This is the official stabilization map of the
framed configurations of the surface, up to homotopy: the squeeze of the proofs is differentiable
only once and keeps the developed coordinates of the framings, whereas the official map takes the
framings along by the derivative of a smooth embedding.

## Main definitions

* `Published2.Links.FactorizationHomology.move`: the motion of the surface that moves its points
  horizontally by a function.

## Main results

* `Published2.Links.FactorizationHomology.isPush_move_softStep`: a smooth squeeze of the surface
  away from the marked disc is isotopic to the identity.
* `Published2.Links.FactorizationHomology.homotopic_appendLast`: adding a framed point in the proofs
  is the official stabilization map.
-/

open Set Topology Published2.FramedConfiguration
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {n : ℕ} (P : Canon.GluingPattern n)

/-- The motion of the plane that moves the points horizontally by the function `f`. -/
def movePlane (f : ℝ → ℝ) (z : ℂ) : ℂ := ⟨f z.re, z.im⟩

/-- The motion of the surface of a gluing pattern that moves the positions of its points
horizontally by the function `f`. This is meant for functions that fix the numbers up to `4 * n + 1`
(`position_move`): others can move a position off the surface, where the value is arbitrary. -/
def move (f : ℝ → ℝ) (x : P.Surface) : P.Surface := P.unfold (movePlane f (P.position x))

section Move

variable {f : ℝ → ℝ} (hf : ∀ x ≤ 4 * (n : ℝ) + 1, f x = x)

include hf

/-- Points which are not to the right of `4 * n + 1` stay where they are. -/
theorem movePlane_of_le {z : ℂ} (h : z.re ≤ 4 * n + 1) : movePlane f z = z :=
  Complex.ext (hf _ h) rfl

/-- The motion of the plane keeps the disc of the gluing pattern in itself. -/
theorem movePlane_mem {z : ℂ} (hz : z ∈ Canon.gluingDisc n) :
    movePlane f z ∈ Canon.gluingDisc n := by
  rcases le_or_gt z.re (4 * n + 1) with h | h
  · rwa [movePlane_of_le hf h]
  · rcases hz with hz | hz
    · exact .inl hz
    · obtain ⟨k, ⟨-, h₂⟩, -⟩ := mem_iUnion.1 hz
      have hk : ((k : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast k.2
      linarith

/-- The motion of the surface on the disc. -/
theorem move_discMap (z : Canon.gluingDisc n) :
    move P f (P.discMap z) = P.discMap ⟨movePlane f z, movePlane_mem hf z.2⟩ :=
  P.unfold_of_mem_gluingDisc _

/-- The motion of the surface fixes the bands. -/
theorem move_bandMap (p : Fin n × Canon.handleBand) : move P f (P.bandMap p) = P.bandMap p := by
  rw [move, movePlane_of_le hf (by linarith [P.re_position_bandMap_le p]), P.unfold_position]

/-- The motion of the surface in positions. -/
theorem position_move (x : P.Surface) : P.position (move P f x) = movePlane f (P.position x) := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · rw [move_discMap P hf]
    rfl
  · rw [move_bandMap P hf, movePlane_of_le hf (by linarith [P.re_position_bandMap_le (i, w)])]

/-- The motion by an increasing function is injective. -/
theorem injective_move (hm : StrictMono f) : Function.Injective (move P f) := by
  intro x y h
  have h' := congrArg P.position h
  rw [position_move P hf, position_move P hf] at h'
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h'
  exact P.injective_position (Complex.ext (hm.injective h1) h2)

/-- In the developed coordinate the motion of the surface is the motion of the plane. -/
theorem develop_move (x : P.Surface) : P.develop (move P f x) = movePlane f (P.develop x) := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · rw [move_discMap P hf, P.develop_discMap, P.develop_discMap]
  · rw [move_bandMap P hf, movePlane_of_le hf]
    obtain ⟨⟨h₁, h₂⟩, -⟩ := w.2
    have hR := P.bendRadius_pos i
    have h₄ : ((P.snd i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (P.snd i).2
    have h₃ := mul_le_mul_of_nonneg_left (Real.cos_le_one
      (Canon.GluingPattern.bendAngle (w : ℂ).im)) (show 0 ≤ P.bendRadius i + (w : ℂ).re by linarith)
    have : P.bendCenter i + P.bendRadius i = 2 * (P.snd i : ℕ) := by
      unfold Canon.GluingPattern.bendCenter Canon.GluingPattern.bendRadius
      ring
    rw [P.develop_bandMap, P.bandDevelop_re]
    linarith

end Move

/-- A continuous family of functions gives a continuous family of motions. -/
theorem continuous_move {T : Type*} [TopologicalSpace T] {f : T → ℝ → ℝ}
    (hf : ∀ t, ∀ x ≤ 4 * (n : ℝ) + 1, f t x = x) (hc : Continuous fun q : T × ℝ => f q.1 q.2) :
    Continuous fun q : T × P.Surface => move P (f q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  have hp : Continuous fun q : T × ℂ => movePlane (f q.1) q.2 :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((hc.comp (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))).prodMk
        (Complex.continuous_im.comp continuous_snd))
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · refine (IsOpenEmbedding.id.prodMap P.isOpenEmbedding_discMap).continuousAt_iff.1
      (Continuous.continuousAt (x := (t, z)) ?_)
    exact (P.discMap.continuous.comp ((hp.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      continuous_snd))).subtype_mk fun q => movePlane_mem (hf q.1) q.2.2)).congr
      fun q => (move_discMap P (hf q.1) q.2).symm
  · refine (IsOpenEmbedding.id.prodMap P.isOpenEmbedding_bandMap).continuousAt_iff.1
      (Continuous.continuousAt (x := (t, (i, w))) ?_)
    exact (P.bandMap.continuous.comp continuous_snd).congr
      fun q => (move_bandMap P (hf q.1) q.2).symm

/-- The functions that lead from `f` to the smooth squeeze `softStep`. -/
def mix (n : ℕ) (f : ℝ → ℝ) (s x : ℝ) : ℝ := (1 - s) * f x + s * softStep (4 * n + 1) x

/-- These functions fix the numbers that `f` fixes up to `4 * n + 1`. -/
theorem mix_of_le {f : ℝ → ℝ} (hf : ∀ x ≤ 4 * (n : ℝ) + 1, f x = x) (s : ℝ) {x : ℝ}
    (h : x ≤ 4 * (n : ℝ) + 1) : mix n f s x = x := by
  rw [mix, hf x h, softStep_of_le h]
  ring

/-- These functions increase if `f` does. -/
theorem strictMono_mix {f : ℝ → ℝ} (hf : StrictMono f) {s : ℝ} (hs : s ∈ I) :
    StrictMono (mix n f s) := fun x y hxy => by
  have h := strictMono_of_deriv_pos (deriv_softStep_pos (4 * n + 1)) hxy
  rcases hs.1.eq_or_lt with h0 | h0
  · simpa [mix, ← h0] using hf hxy
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hf hxy).le (sub_nonneg.2 hs.2))
      (mul_lt_mul_of_pos_left h h0)

/-- These functions have values less than `4 * n + 2` if `f` does. -/
theorem mix_lt {f : ℝ → ℝ} (hf : ∀ x, f x < 4 * n + 2) {s : ℝ} (hs : s ∈ I) (x : ℝ) :
    mix n f s x < 4 * n + 2 := by
  have h := softStep_lt (4 * n + 1) x
  exact (convex_Iio (4 * (n : ℝ) + 2)) (hf x) (show softStep (4 * n + 1) x < 4 * n + 2 by linarith)
    (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)

/-- The functions that lead from the identity to `softStep` have positive derivatives. -/
theorem slope_pos {s : ℝ} (hs : s ∈ I) (x : ℝ) :
    0 < (1 - s) + s * deriv (softStep (4 * n + 1)) x := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h (deriv_softStep_pos _ _))

section Smooth

attribute [local instance] surfaceCharts

/-- The charts of the surface are restrictions of the developing map. -/
theorem atlas_surface_eq : ∀ e ∈ atlas ℂ P.Surface, ⇑e = P.develop := fun _ h => h

/-- The surface of a gluing pattern is a smooth manifold. -/
local instance isManifold_surface_infty : IsManifold 𝓘(ℝ, ℂ) ∞ P.Surface :=
  Manifold.isManifold_of_atlas_eq (atlas_surface_eq P) _ ∞

/-- A smooth family of functions gives a smooth family of motions. -/
theorem contMDiff_move {f : ℝ → ℝ → ℝ} (hf : ∀ s, ∀ x ≤ 4 * (n : ℝ) + 1, f s x = x)
    (hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ fun q : P.Surface × I => move P (f q.2) q.1 := by
  have hp : ContDiff ℝ ∞ fun q : ℝ × ℂ => movePlane (f q.1) q.2 :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((hs.comp (contDiff_fst.prodMk (Complex.reCLM.contDiff.comp contDiff_snd))).prodMk
        (Complex.imCLM.contDiff.comp contDiff_snd))
  have hc : Continuous fun q : P.Surface × I => move P (f q.2) q.1 :=
    (continuous_move P hf hs.continuous).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  refine fun q => (Manifold.contMDiffAt_iff_comp_of_atlas_eq (atlas_surface_eq P)
    hc.continuousAt).2 ?_
  rw [show P.develop ∘ (fun q : P.Surface × I => move P (f q.2) q.1) =
      (fun q : ℝ × ℂ => movePlane (f q.1) q.2) ∘ fun q => ((q.2 : ℝ), P.develop q.1) from
    funext fun q => develop_move P (hf q.2) q.1]
  exact (hp.contMDiff.comp (ContMDiff.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
    ((Manifold.contMDiff_of_atlas_eq (atlas_surface_eq P) ∞).comp contMDiff_fst))) q

variable {f : ℝ → ℝ} (hf : ∀ x ≤ 4 * (n : ℝ) + 1, f x = x) (hs : ContDiff ℝ ∞ f)

include hf hs

/-- The motion by a smooth function is smooth. -/
theorem contMDiff_move_of_contDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (move P f) :=
  (contMDiff_move P (fun _ => hf) (hs.comp contDiff_snd)).comp
    (contMDiff_id.prodMk (contMDiff_const (c := (0 : I))))

/-- The derivative of a motion in the developed coordinate. -/
theorem mfderiv_move (x : P.Surface) (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (move P f) x v =
    (⟨deriv f (P.develop x).re * v.re, v.im⟩ : ℂ) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P.develop x :=
    (Manifold.contMDiff_of_atlas_eq (atlas_surface_eq P) 1).mdifferentiable one_ne_zero x
  have hp (z : ℂ) : HasFDerivAt (movePlane f)
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
        ((deriv f z.re • Complex.reCLM).prod Complex.imCLM)) z :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
      ((((hs.differentiable (by simp)) z.re).hasDerivAt.comp_hasFDerivAt z
        Complex.reCLM.hasFDerivAt).prodMk Complex.imCLM.hasFDerivAt)
  rw [← Manifold.mfderiv_comp_of_atlas_eq (atlas_surface_eq P)
      ((contMDiff_move_of_contDiff P hf hs).mdifferentiable (by simp) x),
    show P.develop ∘ move P f = movePlane f ∘ P.develop from funext (develop_move P hf),
    mfderiv_comp x (hp _).differentiableAt.mdifferentiableAt hd, mfderiv_eq_fderiv,
    Manifold.mfderiv_of_atlas_eq (atlas_surface_eq P), (hp _).fderiv]
  rfl

/-- The motion by a smooth function with positive derivative is a smooth embedding. -/
theorem isSmoothEmbedding_move (hd : ∀ x, 0 < deriv f x) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (move P f) := by
  have hc := contMDiff_move_of_contDiff P hf hs
  have hm := strictMono_of_deriv_pos hd
  have hp : IsOpenEmbedding (movePlane f) := by
    have hi : Function.Injective (movePlane f) := fun z w h =>
      Complex.ext (hm.injective (Complex.ext_iff.1 h).1) (Complex.ext_iff.1 h).2
    have hc' : Continuous (movePlane f) := Complex.equivRealProdCLM.symm.continuous.comp
      ((hs.continuous.comp Complex.continuous_re).prodMk Complex.continuous_im)
    exact .of_continuous_injective_isOpenMap hc' hi fun U hU =>
      Canon.isOpen_image_of_continuousOn_injOn hU hc'.continuousOn hi.injOn
  refine ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hc fun x =>
    (injective_iff_map_eq_zero _).2 fun v hv => ?_,
    (IsOpenEmbedding.isEmbedding (IsLocalHomeomorph.isOpenEmbedding_of_injective
      (IsLocalHomeomorph.of_comp ?_ P.isLocalHomeomorph_develop hc.continuous)
      (injective_move P hf hm)))⟩
  · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 ((mfderiv_move P hf hs x v).symm.trans hv)
    exact Complex.ext ((mul_eq_zero.1 h1).resolve_left (hd _).ne') h2
  · rw [show P.develop ∘ move P f = movePlane f ∘ P.develop from funext (develop_move P hf)]
    exact hp.isLocalHomeomorph.comp P.isLocalHomeomorph_develop

omit hf hs

/-- The smooth squeeze of the surface away from the marked disc is an embedding isotopic to the
identity. -/
theorem isPush_move_softStep : IsPush 𝓘(ℝ, ℂ) (move P (softStep (4 * n + 1))) := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => mix n id q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((contDiff_softStep _).comp contDiff_snd))
  have hd (s x : ℝ) : HasDerivAt (mix n id s) ((1 - s) + s * deriv (softStep (4 * n + 1)) x) x :=
    (((hasDerivAt_id x).const_mul (1 - s)).add ((((contDiff_softStep _).differentiable (by simp))
      x).hasDerivAt.const_mul s)).congr_deriv (by simp)
  have hf (s : ℝ) := fun x (h : x ≤ 4 * (n : ℝ) + 1) => mix_of_le (f := id) (fun _ _ => rfl) s h
  refine ⟨fun q => move P (mix n id q.2) q.1, ⟨contMDiff_move P hf hc, fun s =>
    isSmoothEmbedding_move P (hf s) (hc.comp (contDiff_const.prodMk contDiff_id)) fun x =>
      (hd s x).deriv ▸ slope_pos s.2 x⟩,
    fun x => (congrArg (move P · x) (show mix n id (0 : I) = id by ext; simp [mix])).trans
      (P.unfold_position x),
    fun x => congrArg (move P · x) (by ext; simp [mix])⟩

/-- No point moves to the marked point if the values of `f` are less than `4 * n + 2`. -/
theorem move_ne_markedPoint {f : ℝ → ℝ} (hf : ∀ x ≤ 4 * (n : ℝ) + 1, f x = x)
    (hlt : ∀ x, f x < 4 * n + 2) (x : P.Surface) : move P f x ≠ P.markedPoint.1 := fun h => by
  have h1 := congrArg (fun y => (P.position y).re) h
  have h2 := hlt (P.position x).re
  simp [position_move P hf, P.position_markedPoint, movePlane] at h1
  linarith

/-- **Adding a framed point.** When families of framed points on the surface of a gluing pattern are
read as official configurations of framed points, the map `Canon.GluingPattern.appendLast` of the
proofs is homotopic to the official stabilization map for the smooth squeeze of the surface away
from the marked disc and the framed centre of this disc. The proofs give the new point the first
number, and the official map gives it the last one, so that `R` numbers the points anew. -/
theorem homotopic_appendLast (r : ℕ) :
    ∃ R : C(space 𝓘(ℝ, ℂ) P.Surface (Fin (r + 1)), space 𝓘(ℝ, ℂ) P.Surface (Fin (r + 1))),
      (∀ x i, (R x).1 i = x.1 (finRotate (r + 1) i)) ∧ ContinuousMap.Homotopic
        (R.comp ((pointFamilyHomeomorph P (r + 1) : C(_, _)).comp (P.appendLast r)))
        ((stabilize (p := ⟨P.markedPoint.1, P.markedPoint.2⟩) (isPush_move_softStep P)
          (fun ⟨x, hx⟩ => move_ne_markedPoint P (fun _ => softStep_of_le)
            (fun x => (softStep_lt _ x).trans_eq (by ring)) x hx)
          P.markedPoint_framing_ne_zero).comp (pointFamilyHomeomorph P r : C(_, _))) := by
  let R : C(space 𝓘(ℝ, ℂ) P.Surface (Fin (r + 1)), space 𝓘(ℝ, ℂ) P.Surface (Fin (r + 1))) :=
    { toFun := fun x => ⟨fun i => x.1 (finRotate (r + 1) i),
        x.2.1.comp (finRotate (r + 1)).injective, fun i => x.2.2 (finRotate (r + 1) i)⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
        (continuous_apply (A := fun _ : Fin (r + 1) => TangentBundle 𝓘(ℝ, ℂ) P.Surface)
          (finRotate (r + 1) i)).comp continuous_subtype_val) _ }
  refine ⟨R, fun _ _ => rfl, ?_⟩
  let f (u : ℝ) : ℝ → ℝ := mix n (Canon.squeezeRight (4 * n + 1) 1) u
  have hf (u : I) (x : ℝ) (h : x ≤ 4 * n + 1) : f u x = x :=
    mix_of_le (fun _ h => Canon.squeezeRight_of_le 1 h) u h
  let k (q : I × P.PointFamily r) (i : Fin r) : ℝ :=
    (1 - q.1) + q.1 * deriv (softStep (4 * n + 1)) (P.develop (q.2.point i)).re
  let y (q : I × P.PointFamily r) (i : Fin r) : P.Surface × ℂ :=
    (move P (f q.1) (q.2.point i), ⟨k q i * (q.2.framing i).re, (q.2.framing i).im⟩)
  have hx (q) : Function.Injective fun i => (y q i).1 := (injective_move P (hf q.1)
    (strictMono_mix (Canon.strictMono_squeezeRight _ zero_le_one le_rfl) q.1.2)).comp q.2.2.1
  have hm (q) (i) : (y q i).1 ≠ P.markedPoint.1 := move_ne_markedPoint P (hf q.1)
    (mix_lt (fun x => (Canon.squeezeRight_one_lt _ x).trans_eq (by ring)) q.1.2) _
  have h0 (q) (i) : (y q i).2 ≠ 0 := fun h => q.2.2.2 i (Complex.ext
    ((mul_eq_zero.1 (Complex.ext_iff.1 h).1).resolve_left (slope_pos q.1.2 _).ne')
    (Complex.ext_iff.1 h).2)
  have hy : Continuous y := by
    have hp (i) : Continuous fun q : I × P.PointFamily r => q.2.point i :=
      (Canon.GluingPattern.PointFamily.continuous_point i).comp continuous_snd
    have hv (i) : Continuous fun q : I × P.PointFamily r => q.2.framing i :=
      (Canon.GluingPattern.PointFamily.continuous_framing i).comp continuous_snd
    have ht : Continuous fun q : I × P.PointFamily r => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hs : Continuous (Canon.squeezeRight (4 * n + 1) 1) := by
      unfold Canon.squeezeRight
      fun_prop (disch := intro q; positivity)
    have hc : Continuous fun q : I × ℝ => f q.1 q.2 :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hs.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
          ((contDiff_softStep _).continuous.comp continuous_snd))
    have hk (i) : Continuous fun q => k q i :=
      (continuous_const.sub ht).add (ht.mul (((contDiff_softStep _).continuous_deriv
        (by simp)).comp (Complex.continuous_re.comp (P.isLocalHomeomorph_develop.continuous.comp
          (hp i)))))
    exact continuous_pi fun i => ((continuous_move P hf hc).comp
      (continuous_fst.prodMk (hp i))).prodMk (Complex.equivRealProdCLM.symm.continuous.comp
        (((hk i).mul (Complex.continuous_re.comp (hv i))).prodMk
          (Complex.continuous_im.comp (hv i))))
  refine ⟨⟨⟨fun q => R (pointFamilyHomeomorph P (r + 1)
    (P.appendMarked (y q) (hx q) (hm q) (h0 q))), ?_⟩, fun c => ?_, fun c => ?_⟩⟩
  · exact (ContinuousMap.continuous _).comp ((Homeomorph.continuous _).comp
      (P.continuous_appendMarked hy))
  · refine congrArg (fun z => R (pointFamilyHomeomorph P (r + 1) z))
      (Subtype.ext (funext (Fin.cases rfl fun i => Prod.ext (congrArg (move P · _) ?_)
        (Complex.ext (show k (0, c) i * (c.framing i).re = _ by simp [k]) rfl))))
    ext
    simp [f, mix]
  · refine Subtype.ext (.trans (funext fun i => ?_) (Fin.snoc_eq_cons_rotate
      (fun i => tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (move P (softStep (4 * n + 1)))
        ((pointFamilyHomeomorph P r c).1 i)) ⟨P.markedPoint.1, P.markedPoint.2⟩).symm)
    change (pointFamilyHomeomorph P (r + 1) (P.appendMarked (y (1, c)) _ _ _)).1
      (finRotate (r + 1) i) = _
    generalize finRotate (r + 1) i = j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have h1 : f (1 : I) = softStep (4 * n + 1) := by
        ext
        simp [f, mix]
      have h2 : k (1, c) j = deriv (softStep (4 * n + 1)) (P.develop (c.point j)).re := by simp [k]
      change (⟨move P (f (1 : I)) (c.point j),
        (⟨k (1, c) j * (c.framing j).re, (c.framing j).im⟩ : ℂ)⟩ :
          TangentBundle 𝓘(ℝ, ℂ) P.Surface) = _
      rw [h1, h2]
      exact congrArg (Bundle.TotalSpace.mk _) (mfderiv_move P (fun _ => softStep_of_le)
        (contDiff_softStep _) (c.point j) (c.framing j)).symm

end Smooth

end Published2.Links.FactorizationHomology
