/-
Strands and rings in a thickened annulus: narrow parts, arcs over graphs, rings added to a link.
-/
import Canon.Lemmas.Links2.Proofs.Skein.CoreAction
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularChart

/-!
# Strands and rings in a thickened annulus

The positions near a given one form a thickened annulus again, and a strand over a graph is cut at
its ends. The strand over a smooth graph whose values near the ends are integers may take the place
of a straight strand in a framed link, and it gives an isotopic link when these values are zero. A
ring may be added to a link that does not meet it.

## Main results

* `Canon.Skein.IsAnnularChart.comp_narrow`: a narrow part of a thickened annulus.
* `Canon.Skein.IsAnnularChart.annularStrand_eq`: a strand is cut at the ends of a narrow part.
* `Canon.Skein.IsAnnularChart.exists_support_eq`, `isIsotopic`: strands over other graphs.
* `Canon.Skein.IsAnnularChart.exists_support_union_ring`: a link with one more ring.

Route: the framed points are periodic in the angle and depend smoothly on the angle and the
position, so strands over graphs are arcs, and the results on the replacement of arcs in a link
apply.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace Canon.Skein

/-- The map that narrows an annulus to the positions near `t`. -/
def narrowing (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, t + q 1 / 4, q 2]

/-- The linear part of the map that narrows an annulus. -/
def narrowingLinear : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    (3 / 4 : ℝ) • (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 1)

/-- The map that narrows an annulus is affine. -/
theorem narrowing_eq (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    narrowing t q = narrowingLinear q + EuclideanSpace.single 1 t := by
  ext i
  fin_cases i <;> simp [narrowing, narrowingLinear]
  ring

/-- The differential of the map that narrows an annulus. -/
theorem hasFDerivAt_narrowing (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (narrowing t) narrowingLinear q := by
  rw [show narrowing t = fun q => narrowingLinear q + EuclideanSpace.single 1 t from
    funext (narrowing_eq t)]
  exact narrowingLinear.hasFDerivAt.add_const _

/-- Narrowing an annulus divides volumes by four. -/
theorem det_narrowingLinear : LinearMap.det narrowingLinear.toLinearMap = 1 / 4 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, narrowingLinear]
  norm_num

/-- Narrowing an annulus preserves the orientation. -/
theorem isOrientationPreserving_narrowing (t : ℝ) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (narrowing t) := by
  intro q
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
    (hasFDerivAt_narrowing t q).fderiv, det_narrowingLinear]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {P : EuclideanSpace ℝ (Fin 3) → M}

/-- A framed point of space that is moved by a map before it is moved into a manifold. -/
theorem tangentMap_comp_spaceFramedPoint (hP : ContMDiff (𝓡 3) I ∞ P)
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} {q : EuclideanSpace ℝ (Fin 3)}
    (hg : HasFDerivAt g D q) (v : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) I (P ∘ g) (spaceFramedPoint q v) =
      tangentMap (𝓡 3) I P (spaceFramedPoint (g q) (D v)) := by
  rw [tangentMap_comp_at _ (hP.mdifferentiableAt (by simp)) hg.differentiableAt.mdifferentiableAt]
  refine congrArg (tangentMap (𝓡 3) I P) ?_
  show (⟨g q, mfderiv (𝓡 3) (𝓡 3) g q v⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
    ⟨g q, D v⟩
  rw [mfderiv_eq_fderiv, hg.fderiv]
  rfl

variable (I) in
/-- The framed point of a thickened annulus at the angle `x`, the position `s` and the height `h`
with a vertical vector of length `a`. -/
def annularPoint (P : EuclideanSpace ℝ (Fin 3) → M) (a x s h : ℝ) : TangentBundle I M :=
  tangentMap (𝓡 3) I P (spaceFramedPoint !₂[x, s, h] (a • vertical))

/-- The framed points of a thickened annulus depend smoothly on the angle and the position. -/
theorem contMDiff_annularPoint [IsManifold I ∞ M]
    (hP : ContMDiff (𝓡 3) I ∞ P) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x s : F → ℝ} (hx : ContDiff ℝ ∞ x)
    (hs : ContDiff ℝ ∞ s) (a h : ℝ) :
    ContMDiff 𝓘(ℝ, F) I.tangent ∞ fun u => annularPoint I P a (x u) (s u) h := by
  have hc : ContDiff ℝ ∞ fun u => (!₂[x u, s u, h] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_euclidean.2 fun i => by
      fin_cases i
      exacts [hx, hs, contDiff_const]
  exact (LineKink.contMDiff_framed hP).comp
    (hc.prodMk (contDiff_const (c := a • vertical))).contMDiff

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {o : ManifoldOrientation I M}

namespace IsAnnularChart

/-- The angle is periodic. -/
theorem annularPoint_add_int (hP : IsAnnularChart o P) (a x s h : ℝ) (k : ℤ) :
    annularPoint I P a (x + k) s h = annularPoint I P a x s h := by
  have hk : P ∘ (fun q => q + EuclideanSpace.single 0 (k : ℝ)) = P := by
    have := (show Function.Periodic P (EuclideanSpace.single 0 1) from hP.periodic).zsmul k
    refine funext fun q => Eq.trans ?_ (this q)
    simp only [comp_apply]
    congr 2
    ext i
    fin_cases i <;> simp
  have h1 := tangentMap_comp_spaceFramedPoint hP.smooth (q := !₂[x, s, h])
    ((hasFDerivAt_id _).add_const (EuclideanSpace.single 0 (k : ℝ))) (a • vertical)
  simp only [id_eq] at h1
  rw [hk] at h1
  rw [annularPoint, annularPoint, h1]
  congr 2
  ext i
  fin_cases i <;> simp

/-- A narrow part of a thickened annulus is a thickened annulus. -/
theorem comp_narrow (hP : IsAnnularChart o P) (t : ℝ) : IsAnnularChart o (P ∘ narrowing t) := by
  have hn : ContDiff ℝ ∞ (narrowing t) := by
    rw [show narrowing t = fun q => narrowingLinear q + EuclideanSpace.single 1 t from
      funext (narrowing_eq t)]
    exact narrowingLinear.contDiff.add contDiff_const
  refine ⟨hP.smooth.comp hn.contMDiff, hP.positive.comp (isOrientationPreserving_narrowing t)
    (hP.smooth.mdifferentiable (by simp)) (hn.contMDiff.mdifferentiable (by simp)), fun q => ?_,
    fun p q h => ?_⟩
  · refine Eq.trans (congrArg P ?_) (hP.periodic _)
    ext i
    fin_cases i <;> simp [narrowing]
  · obtain ⟨k, hk⟩ := hP.injective _ _ h
    refine ⟨k, ?_⟩
    ext i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hk
    fin_cases i <;> simpa [narrowing] using this

/-- The framed points of a narrow part of a thickened annulus. -/
theorem annularPoint_narrow (hP : IsAnnularChart o P) (t a x s h : ℝ) :
    annularPoint I (P ∘ narrowing t) a x s h = annularPoint I P a x (t + s / 4) h := by
  rw [annularPoint, tangentMap_comp_spaceFramedPoint hP.smooth (hasFDerivAt_narrowing t _),
    annularPoint]
  congr 2
  ext i
  fin_cases i <;> simp [narrowingLinear, vertical]

/-- The points of a thickened annulus determine the position, the height and the angle modulo one.
-/
theorem eq_of_apply_eq (hP : IsAnnularChart o P) {p q : EuclideanSpace ℝ (Fin 3)} (h : P p = P q) :
    p 1 = q 1 ∧ p 2 = q 2 := by
  obtain ⟨k, rfl⟩ := hP.injective _ _ h
  simp

/-- The strand over a graph is cut at the ends of a narrow part of the annulus. -/
theorem annularStrand_eq (hP : IsAnnularChart o P) {t : ℝ} (ht : |t| ≤ 3 / 4) {a : ℝ}
    {f g ξ : ℝ → ℝ}
    (h₁ : ∀ s, |s - t| < 1 / 4 → ∃ k : ℤ, g s = ξ (4 * (s - t)) + k)
    (h₂ : ∀ s, 1 / 4 ≤ |s - t| → ∃ k : ℤ, g s = f s + k) : annularStrand I P a g =
      (fun s => annularPoint I P a (f s) s 0) '' (Ioo (-1) 1 \ {s | |s - t| < 1 / 4}) ∪
        annularStrand I (P ∘ narrowing t) a ξ := by
  have hJ : Ioo (-1 : ℝ) 1 ∩ {s | |s - t| < 1 / 4} = (fun s => t + s / 4) '' Ioo (-1) 1 := by
    have ht := abs_le.1 ht
    ext s
    constructor
    · rintro ⟨-, h⟩
      have h := abs_lt.1 (mem_ofPred.1 h)
      exact ⟨4 * (s - t), ⟨by linarith, by linarith⟩, by ring⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, mem_ofPred.2 ?_⟩
      rw [add_sub_cancel_left, abs_lt]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  calc annularStrand I P a g
      = (fun s => annularPoint I P a (g s) s 0) '' (Ioo (-1) 1 \ {s | |s - t| < 1 / 4}) ∪
          (fun s => annularPoint I P a (g s) s 0) '' ((fun s => t + s / 4) '' Ioo (-1) 1) := by
        rw [← hJ, ← image_union, sdiff_union_inter]
        rfl
    _ = _ := by
        refine congrArg₂ _ (image_congr fun s hs => ?_) ((image_image _ _ _).trans
          (image_congr fun s hs => ?_))
        · obtain ⟨k, hk⟩ := h₂ s (not_lt.1 hs.2)
          rw [hk, hP.annularPoint_add_int]
        · obtain ⟨k, hk⟩ := h₁ (t + s / 4) (by
            rw [add_sub_cancel_left, abs_lt]
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          rw [hk, hP.annularPoint_add_int, show 4 * (t + s / 4 - t) = s by ring]
          exact (hP.annularPoint_narrow t a (ξ s) s 0).symm

/-- A curve of constant height with vertical framing is a band. -/
theorem isBandAt (hP : IsAnnularChart o P) {a : ℝ} (ha : a ≠ 0) {x s : ℝ → ℝ}
    (hx : ContDiff ℝ ∞ x) (hs : ContDiff ℝ ∞ s) (h : ℝ) {u : ℝ}
    (hu : deriv x u ≠ 0 ∨ deriv s u ≠ 0) :
    IsBandAt (fun u => annularPoint I P a (x u) (s u) h) u := by
  refine ⟨contMDiff_annularPoint hP.smooth hx hs a h u, ?_⟩
  have hd : HasDerivAt (fun u : ℝ => (!₂[x u, s u, h] : EuclideanSpace ℝ (Fin 3)))
      (deriv x u • EuclideanSpace.single 0 1 + deriv s u • EuclideanSpace.single 1 1) u := by
    refine ((((hx.differentiable (by simp) u).hasDerivAt.smul_const _).add
      ((hs.differentiable (by simp) u).hasDerivAt.smul_const _)).add_const
        (EuclideanSpace.single 2 h)).congr_of_eventuallyEq (.of_forall fun v => ?_)
    ext i
    fin_cases i <;> simp
  refine LineKink.linearIndependent_framed hP.smooth hP.positive.injective_mfderiv hd ?_
  rcases hu with hu | hu
  · exact linearIndependent_pair_of_minor 0 2 (by simp [vertical, ha, hu])
  · exact linearIndependent_pair_of_minor 1 2 (by simp [vertical, ha, hu])

/-- The strand over a graph is an arc. -/
theorem isArc (hP : IsAnnularChart o P) {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsArc (P '' {q | |q 1| < 1 ∧ |q 2| < 1}) 1 fun s => annularPoint I P a (f s) s 0 := by
  refine ⟨fun s _ => hP.isBandAt ha hf contDiff_id 0 (Or.inr (by simp)), ?_,
    fun s hs => ⟨!₂[f s, s, 0], ⟨abs_lt.2 hs, by simp⟩, rfl⟩, ?_,
    fun s _ s' _ h => (hP.eq_of_apply_eq h).1⟩
  · exact (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I : M → Type _)).continuous.comp
      (contMDiff_annularPoint hP.smooth hf contDiff_id a 0).continuous
  · rintro s hs ⟨q, hq, h⟩
    have h1 : q 1 = s := (hP.eq_of_apply_eq h).1
    exact hq.1.ne (h1 ▸ hs)

variable {C : Set (TangentBundle I M)} {a : ℝ} {L L' : FramedLink I M}

/-- A strand over a graph may take the place of a straight strand. -/
theorem exists_support_eq [T2Space M] (hP : IsAnnularChart o P)
    (hC : Disjoint (Bundle.TotalSpace.proj '' C) (P '' {q | |q 1| < 1 ∧ |q 2| < 1})) (ha : a ≠ 0)
    (hL : L.support = C ∪ annularStrand I P a 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hk : ∀ s, 3 / 4 ≤ |s| → ∃ k : ℤ, f s = k) :
    ∃ L' : FramedLink I M, L'.support = C ∪ annularStrand I P a f := by
  obtain ⟨L', h⟩ := (hP.isArc ha (contDiff_const (c := (0 : ℝ)))).exists_holdsArc
    (hP.isArc ha hf) ⟨hC, hL⟩ fun s hs => by
      obtain ⟨k, hk⟩ := hk s (by linarith)
      simpa [hk] using hP.annularPoint_add_int a 0 s 0 k
  exact ⟨L', h.2⟩

/-- A strand over a graph that is straight near its ends is isotopic to a straight strand. -/
theorem isIsotopic [T2Space M] (hP : IsAnnularChart o P)
    (hC : Disjoint (Bundle.TotalSpace.proj '' C) (P '' {q | |q 1| < 1 ∧ |q 2| < 1})) (ha : a ≠ 0)
    (hL : L.support = C ∪ annularStrand I P a 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ s, 3 / 4 ≤ |s| → f s = 0) (hL' : L'.support = C ∪ annularStrand I P a f) :
    L.IsIsotopic L' := by
  have hfam : IsArcFamily (P '' {q | |q 1| < 1 ∧ |q 2| < 1}) 1
      fun p : ℝ × ℝ => annularPoint I P a (p.1 * f p.2) p.2 0 :=
    ⟨contMDiff_annularPoint hP.smooth (contDiff_fst.mul (hf.comp contDiff_snd)) contDiff_snd a 0,
      fun u => hP.isArc ha (contDiff_const.mul hf), fun u s hs => by
        simp only [h0 s (by linarith), mul_zero]⟩
  refine hfam.isIsotopic ⟨hC, ?_⟩ ⟨hC, ?_⟩
  · simp only [zero_mul]
    exact hL
  · simp only [one_mul]
    exact hL'

/-- A ring may be added to a link that does not meet it. -/
theorem exists_support_union_ring (hP : IsAnnularChart o P) {b t h : ℝ} (hb : b ≠ 0)
    (hd : ∀ x : ℝ, P !₂[x, t, h] ∉ L.image) :
    ∃ L' : FramedLink I M, L'.support = L.support ∪ annularRing I P b t h := by
  let K : FramedLink I M := ⟨1, fun _ u => annularPoint I P b u t h,
    fun _ => contMDiff_annularPoint hP.smooth contDiff_id contDiff_const b h,
    fun _ u => by simpa using hP.annularPoint_add_int b u t h 1,
    fun i j u v e => ⟨Subsingleton.elim i j, by
      obtain ⟨k, hk⟩ := hP.injective !₂[u, t, h] !₂[v, t, h] e
      exact ⟨k, by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hk⟩⟩,
    fun _ u => (hP.isBandAt hb contDiff_id contDiff_const h (Or.inl (by simp))).independent⟩
  have hK : K.support = annularRing I P b t h := by
    ext z
    simp only [FramedLink.support, K, mem_iUnion, exists_const]
    rfl
  refine ⟨L.union K (disjoint_right.2 fun z hz hz' => ?_), by rw [L.support_union, hK]⟩
  obtain ⟨i, u, rfl⟩ := FramedLink.mem_image.1 hz
  exact hd u hz'

end IsAnnularChart

end Canon.Skein
