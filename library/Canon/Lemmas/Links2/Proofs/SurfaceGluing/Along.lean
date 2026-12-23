/-
Bands along the framed curves of a tangle, recognised by their points.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.FromBands
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.CurveSystem

/-!
# Bands along a tangle, recognised by their points

Bands run along the framed curves of a tangle when the curves are their core lines and the framing
points nowhere away from the direction across the band.  The parametrisations of the curves do not
matter for this: it is enough that the framed points of the tangle follow the bands one by one.

## Main definitions and results

* `Published2.Links.SurfaceGluing.FollowsCore`: a framed point follows the bands.
* `Published2.Links.SurfaceGluing.exists_param_along`: bands run along a tangle when its framed
  points follow them.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open Published2.Links.StatedTangle
open scoped Manifold ContDiff

namespace Published2.Links.SurfaceGluing

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The framed point `w` follows the bands `c`, `a` at a point of a core line. -/
def FollowsCore (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (w : FramedPoint F) :
    Prop :=
  (∃ i t, Follows w (c i (t, 0)) (loopVel (c i) (t, 0)) (loopAcross (c i) (t, 0))) ∨
    ∃ j, ∃ t ∈ Icc (0 : ℝ) 1,
      Follows w (a j (t, 0)) (bandVel (a j) (t, 0)) (bandAcross (a j) (t, 0))

/-- The points of the core lines of bands. -/
def corePoints (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) : Set (F × ℝ) :=
  curvePoints (fun i t => c i (t, 0)) fun j t => a j (t, 0)

/-- The core lines of the bands of a tangle are a system of curves. -/
theorem isCurveSystem_core (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) :
    IsCurveSystem thickeningModel (thickeningModel.boundary (F × ℝ)) (fun i t => c i (t, 0))
      fun j t => a j (t, 0) := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩, -, -, -⟩ := h
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hb : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect := fun ht =>
    ⟨ht, by norm_num, zero_le_one⟩
  have hι : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hne : ((1, 0) : ℝ × ℝ) ≠ 0 := by simp
  refine ⟨fun i => (h1 i).comp hι, fun i t => h2 i t 0, fun i t e => ?_, fun i j s t e => ?_,
    fun i t hm => ?_, fun j => (h6 j).comp hι.contMDiffOn fun t ht => hb ht, fun j t ht e => ?_,
    fun i j s hs t ht e => ?_, fun j t ht => h9 j _ (hb ht), fun i j s t ht e => ?_⟩
  · have e' : loopVel (c i) (t, 0) = 0 := (curveVelocity_core (h1 i) t).symm.trans e
    exact hne (h3 i t 0 h0 (e'.trans (map_zero _).symm))
  · exact ⟨(h4 i j s 0 t 0 h0 h0 e).1, (h4 i j s 0 t 0 h0 h0 e).2.2⟩
  · exact (thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h5 i t 0 h0) hm
  · have e' : bandVel (a j) (t, 0) = 0 :=
      (arcVelocity_core (h6 j) ht).symm.trans (DFunLike.congr_fun e (1 : ℝ))
    exact hne (h7 j _ (hb ht) (e'.trans (map_zero _).symm))
  · have := h8 i j _ (hb hs) _ (hb ht) e
    exact ⟨this.1, congrArg Prod.fst this.2⟩
  · exact disjoint_left.1 h10 ⟨i, s, 0, h0, rfl⟩ (mem_iUnion.2 ⟨j, _, hb ht, e.symm⟩)

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The curves of a tangle are a system of curves. -/
theorem isCurveSystem_tangle (T : Canon.Skein.Tangle F) :
    IsCurveSystem thickeningModel (thickeningModel.boundary (F × ℝ)) (fun i t => (T.loop i t).proj)
      fun j t => (T.arc j t).proj := by
  have h := T.isTangleBand
  have hpos : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ≠ 0 → t ≠ 1 → t ∈ Ioo (0 : ℝ) 1 :=
    fun ht h0 h1 => ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩
  refine ⟨fun i => ?_, fun i t => congrArg Bundle.TotalSpace.proj (h.loops.periodic i t),
    fun i t e => (h.loops.independent i t).ne_zero 0 e, h.loops.injective, fun i t hm => ?_,
    fun j => ?_, fun j t ht e => ?_, h.injective, fun j t ht => ⟨fun hm => ?_, ?_⟩, h.disjoint⟩
  · exact (Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp (h.loops.smooth i)
  · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.loop_interior i t)
      (TangleStack.mem_boundary_prod_real_iff.1 hm)
  · exact T.contMDiffOn_arcCurve j
  · exact (h.independent j t ht).ne_zero 0 (DFunLike.congr_fun e (1 : ℝ))
  · by_contra hn
    push Not at hn
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.arc_interior j t (hpos ht hn.1 hn.2)) (TangleStack.mem_boundary_prod_real_iff.1 hm)
  · rintro (rfl | rfl)
    · exact TangleStack.mem_boundary_prod_real_iff.2 (h.end_boundary j false)
    · exact TangleStack.mem_boundary_prod_real_iff.2 (h.end_boundary j true)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a closed band has the period of the band. -/
theorem mfderiv_add_int {f : ℝ × ℝ → F × ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ f)
    (hper : ∀ s t, f (s + 1, t) = f (s, t)) (s : ℝ) (k : ℤ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel f (s + k, 0) v : Vec3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel f (s, 0) v := by
  have h := mfderiv_comp_fst_apply (f := f) (r := fun s => s + k) (s := s)
    (hf.mdifferentiable (by simp) _) (differentiableAt_id.add_const _) v
  have e : (fun p : ℝ × ℝ => f (p.1 + k, p.2)) = f :=
    funext fun p => apply_add_int_of_periodic hper k p.1 p.2
  have hd : deriv (fun s : ℝ => s + k) s = 1 := by simp
  rw [e, hd, one_mul] at h
  exact h.symm

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A framing which follows the bands at a point of a closed band follows this band. -/
theorem FollowsCore.loop (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {w : FramedPoint F}
    (hw : FollowsCore c a w) {i : Fin n} {s t : ℝ} (ht : |t| ≤ 1) (e : w.proj = c i (s, t)) :
    t = 0 ∧ Follows w (c i (s, 0)) (loopVel (c i) (s, 0)) (loopAcross (c i) (s, 0)) := by
  rcases hw with ⟨i', t', h'⟩ | ⟨j, t', ht', h'⟩
  · obtain ⟨rfl, rfl, k, rfl⟩ := h.1.1.2.2.2.1 i' i t' 0 s t (by simp) ht (h'.1.symm.trans e)
    refine ⟨rfl, e, fun x y hxy => h'.2 x y (hxy.trans ?_)⟩
    rw [loopVel, loopAcross, mfderiv_add_int (h.1.1.1 i') (h.1.1.2.1 i'),
      mfderiv_add_int (h.1.1.1 i') (h.1.1.2.1 i')]
    rfl
  · exact absurd (e.symm.trans h'.1) fun he => disjoint_left.1 h.1.2.2.2.2.2 ⟨i, s, t, ht, rfl⟩
      (mem_iUnion.2 ⟨j, _, ⟨ht', by norm_num, zero_le_one⟩, he.symm⟩)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A framing which follows the bands at a point of a band with ends follows this band. -/
theorem FollowsCore.arc (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {w : FramedPoint F}
    (hw : FollowsCore c a w) {j : Fin m} {p : ℝ × ℝ} (hp : p ∈ bandRect) (e : w.proj = a j p) :
    p.2 = 0 ∧ Follows w (a j (p.1, 0)) (bandVel (a j) (p.1, 0)) (bandAcross (a j) (p.1, 0)) := by
  rcases hw with ⟨i, t', h'⟩ | ⟨j', t', ht', h'⟩
  · exact absurd (h'.1.symm.trans e) fun he => disjoint_left.1 h.1.2.2.2.2.2
      ⟨i, t', 0, by simp, rfl⟩ (mem_iUnion.2 ⟨j, p, hp, he.symm⟩)
  · obtain ⟨rfl, rfl⟩ := h.1.2.2.2.1 j' j _ ⟨ht', by norm_num, zero_le_one⟩ p hp
      (h'.1.symm.trans e)
    exact ⟨rfl, h'⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A framing which follows a band follows it when the band is read with other parameters, of the
same direction across the band. -/
theorem follows_comp {p : FramedPoint F} {z z' : F × ℝ} {f g : ℝ × ℝ →L[ℝ] Vec3} {r w : ℝ}
    (hw : 0 < w) (h : Follows p z (f (1, 0)) (f (0, 1))) (hz : p.proj = z')
    (hg : ∀ v, g v = f (r * v.1, w * v.2)) : Follows p z' (g (1, 0)) (g (0, 1)) := by
  refine ⟨hz, fun x y e => (mul_pos_iff_of_pos_left hw).1 (h.2 (r * x) (w * y) ?_)⟩
  rw [e, ← map_smul, ← map_smul, ← map_add, hg, ← map_smul, ← map_smul, ← map_add]
  simp

/-- **Bands which the framed points of a tangle follow run along the tangle**, when they are read
with other parameters. -/
theorem exists_param_along [T2Space F] (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    {T : Canon.Skein.Tangle F} (hT : ∀ w ∈ T.support, FollowsCore c a w)
    (hc : corePoints c a ⊆ T.image) :
    ∃ (c' : Fin T.numLoops → ℝ × ℝ → F × ℝ) (a' : Fin T.numArcs → ℝ × ℝ → F × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a' ∧ bandSystemSet c' a' = bandSystemSet c a ∧
      (∀ i t, Follows (T.loop i t) (c' i (t, 0)) (loopVel (c' i) (t, 0))
        (loopAcross (c' i) (t, 0))) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Follows (T.arc j t) (a' j (t, 0)) (bandVel (a' j) (t, 0))
        (bandAcross (a' j) (t, 0)) := by
  have hcore := isCurveSystem_core h
  have himage : T.image =
      curvePoints (fun i t => (T.loop i t).proj) fun j t => (T.arc j t).proj := by
    simp only [Canon.Skein.Tangle.image, Canon.Skein.Tangle.support, curvePoints, image_union,
      image_iUnion, ← range_comp, image_image]
    rfl
  have hset : curvePoints (fun i t => (T.loop i t).proj) (fun j t => (T.arc j t).proj) =
      corePoints c a := by
    rw [← himage]
    refine Subset.antisymm ?_ hc
    rintro _ ⟨w, hw, rfl⟩
    rcases hT w hw with ⟨i, t, ht⟩ | ⟨j, t, ht, h'⟩
    · exact .inl (mem_iUnion.2 ⟨i, t, ht.1.symm⟩)
    · exact .inr (mem_iUnion.2 ⟨j, t, ht, h'.1.symm⟩)
  obtain ⟨σ, τ, ρ, κ, hρ, hκ, hl, hg⟩ := (isCurveSystem_tangle T).exists_reparam hcore hset
  obtain ⟨hp, hs, -⟩ := Skein.IsTangleParam.reparam.{0, 0, _, 0} h σ τ hρ hκ
  refine ⟨_, _, hp, hs, fun i t => ?_, fun j t ht => ?_⟩
  · refine follows_comp (r := deriv (ρ i) t) one_pos ((hT _ (.inl (mem_iUnion.2
      ⟨i, t, rfl⟩))).loop h (by simp) (hl i t).symm).2 (hl i t).symm fun v => ?_
    rw [one_mul]
    exact mfderiv_comp_fst_apply ((h.1.1.1 (σ i)).mdifferentiable (by simp) (ρ i t, 0))
      ((hρ i).1.differentiable (by simp) t) v
  · have hm : ∀ {p : ℝ × ℝ}, p ∈ bandRect → (κ j p.1, p.2) ∈ bandRect := fun hp =>
      ⟨(hκ j).2.2 ▸ mem_image_of_mem _ hp.1, hp.2⟩
    have h0 : ((κ j t, 0) : ℝ × ℝ) ∈ bandRect := hm (p := (t, 0)) ⟨ht, by norm_num, zero_le_one⟩
    refine follows_comp (r := deriv (κ j) t) one_pos ((hT _ (.inr (mem_iUnion.2
      ⟨j, t, ht, rfl⟩))).arc h h0 (hg j t ht).symm).2 (hg j t ht).symm fun v => ?_
    rw [one_mul]
    refine (mfderivWithin_comp_prodMap_apply (f := a (τ j)) (k := κ j) (χ := id) ht
      ((h.1.2.1 _).mdifferentiableOn (by simp) _ h0) ((hκ j).1.differentiable (by simp) t)
      differentiableAt_id (fun p hp => hm hp) v).trans ?_
    rw [deriv_id, one_mul]
    rfl

end Published2.Links.SurfaceGluing
