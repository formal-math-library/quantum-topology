/-
Isotopies of stated tangles which change the framing or the heights.
-/
import Canon.Bridge.Proofs.Skein.Marked.HeightCurves
import Canon.Bridge.Proofs.Skein.Marked.Normals
import Canon.Lemmas.Links2.Proofs.StatedTangle.Tall

/-!
# Changes of framing and of height of stated tangles

Two stated tangles with the same curves are isotopic when their framings nowhere point away from
each other, and a stated tangle may be moved by a change of height.

## Main results

* `Published2.Links.StatedTangle.isIsotopic_of_framing`: framings which are nowhere opposite.
* `Published2.Links.StatedTangle.isTallTangle_of_isTangleBand`: tangles are framed curves in
  `F × ℝ`.
* `Published2.Links.StatedTangle.isIsotopic_lower`: the change of height of a tangle.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

section Vectors

/-- The vectors between two vectors `v`, `w` that do not point away from each other along the line
of `u` are not multiples of `u`. -/
theorem linearIndependent_between {u v w : Vec3} (h : LinearIndependent ℝ ![u, v])
    (hw : ∀ x y : ℝ, w = x • u + y • v → 0 < y) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![u, (1 - r) • w + r • v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  have key : ∀ x : ℝ, (1 - r) • w + r • v ≠ x • u := by
    intro x e
    rcases hr.2.eq_or_lt with rfl | hr1
    · rw [sub_self, zero_smul, zero_add, one_smul] at e
      have := (h x (-1) (by rw [e]; module)).2
      norm_num at this
    · have hr' : 0 < 1 - r := sub_pos.2 hr1
      have hy := hw (x / (1 - r)) (-(r / (1 - r))) (by
        rw [← inv_smul_smul₀ hr'.ne' w, eq_sub_of_add_eq e]
        module)
      have := div_nonneg hr.1 hr'.le
      linarith
  intro s t e
  have ht : t = 0 := by
    by_contra ht
    refine key (-(s / t)) ?_
    rw [← inv_smul_smul₀ ht ((1 - r) • w + r • v), eq_neg_of_add_eq_zero_right e]
    module
  subst ht
  rw [zero_smul, add_zero] at e
  exact ⟨(h s 0 (by rw [e]; simp)).1, rfl⟩

end Vectors

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The velocity of a closed curve in `F × ℝ`. -/
def loopVelocity (γ : ℝ → F × ℝ) (t : ℝ) : Vec3 := curveVelocity thickeningModel γ t

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **Two framings which nowhere point away from each other give isotopic tangles.** -/
theorem isIsotopic_of_framing (α : Canon.Skein.StatedTangle F)
    {loop : Fin α.numLoops → ℝ → FramedPoint F} {arc : Fin α.numArcs → ℝ → FramedPoint F}
    (h : IsTangleBand loop arc) (hl : ∀ i t, (α.loop i t).proj = (loop i t).proj)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj = (arc j t).proj)
    (hlv : ∀ i t, ∀ x y : ℝ, (α.loop i t).vector =
      x • loopVelocity (fun u => (loop i u).proj) t + y • (loop i t).vector → 0 < y)
    (hav : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, (α.arc j t).vector =
      x • arcVelocity (fun u => (arc j u).proj) t + y • (arc j t).vector → 0 < y) :
    α.IsIsotopic ⟨⟨α.numLoops, α.numArcs, loop, arc, h⟩, α.state⟩ := by
  have hα := α.isTangleBand
  let Φ : Fin α.numLoops → ℝ × ℝ → FramedPoint F := fun i p =>
    ⟨(loop i p.2).proj, (1 - p.1) • (α.loop i p.2).vector + p.1 • (loop i p.2).vector⟩
  let Ψ : Fin α.numArcs → ℝ × ℝ → FramedPoint F := fun j p =>
    ⟨(arc j p.2).proj, (1 - p.1) • (α.arc j p.2).vector + p.1 • (arc j p.2).vector⟩
  have hloop : ∀ i t, (⟨(loop i t).proj, (α.loop i t).vector⟩ : FramedPoint F) = α.loop i t :=
    fun i t => framedPoint_ext (hl i t).symm rfl
  have harc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (⟨(arc j t).proj, (α.arc j t).vector⟩ : FramedPoint F) = α.arc j t :=
    fun j t ht => framedPoint_ext (ha j t ht).symm rfl
  have hΦ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i) univ := fun i => by
    refine contMDiffOn_combination (y := fun p : ℝ × ℝ => (loop i p.2).proj) ?_
      ((h.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn
      (contDiff_const.sub contDiff_fst).contDiffOn contDiffOn_fst
    simp only [hloop]
    exact ((hα.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn
  have hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (univ ×ˢ Icc 0 1) :=
    fun j => by
      refine contMDiffOn_combination (y := fun p : ℝ × ℝ => (arc j p.2).proj) ?_
        ((h.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
        (contDiff_const.sub contDiff_fst).contDiffOn contDiffOn_fst
      exact ((hα.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2).congr
        fun p hp => harc j p.2 hp.2
  refine isIsotopic_of_family α _ (Φ := Φ) (Ψ := Ψ) (fun i => (hΦ i).mono (subset_univ _))
    (fun j => (hΨ j).mono (prod_mono_left (subset_univ _))) (fun u hu => ?_)
    (fun i t => ?_) (fun j t ht => ?_) (Equiv.refl _) (fun _ => false) (Equiv.refl _)
    (fun _ => false) (fun i t => ?_) (fun j t ht => ?_) fun j b => by cases b <;> rfl
  · refine ⟨⟨fun i => ?_, fun i t => ?_, h.loops.injective, fun i t =>
        linearIndependent_between (h.loops.independent i t) (hlv i t) hu⟩, fun j => ?_, h.injective,
      h.disjoint, h.loop_height, h.arc_height, h.loop_interior, h.arc_interior, h.end_boundary,
      h.transverse, fun j t ht => linearIndependent_between (h.independent j t ht) (hav j t ht) hu,
      fun j b => ?_, h.heights_ne⟩
    · rw [← contMDiffOn_univ]
      exact (hΦ i).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn fun _ _ => mem_univ _
    · have e : (loop i (t + 1)).proj = (loop i t).proj :=
        congrArg Bundle.TotalSpace.proj (h.loops.periodic i t)
      refine framedPoint_ext e ?_
      show (1 - u) • (α.loop i (t + 1)).vector + u • (loop i (t + 1)).vector = _
      rw [h.loops.periodic i t, hα.loops.periodic i t]
      rfl
    · exact (hΨ j).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn fun t ht =>
        ⟨mem_univ _, ht⟩
    · obtain ⟨x, hx, ex⟩ := hα.vertical j b
      obtain ⟨y, hy, ey⟩ := h.vertical j b
      refine ⟨(1 - u) * x + u * y, ?_, ?_⟩
      · rcases hu.2.eq_or_lt with rfl | hu1
        · simpa using hy
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hu1) hx) (mul_nonneg hu.1 hy.le)
      · show (1 - u) • (α.arc j (endTime b)).vector + u • (arc j (endTime b)).vector = _
        rw [ex, ey]
        ext <;> simp
  · refine framedPoint_ext (hl i t).symm ?_
    show (1 - (0 : ℝ)) • (α.loop i t).vector + (0 : ℝ) • (loop i t).vector = _
    module
  · refine framedPoint_ext (ha j t ht).symm ?_
    show (1 - (0 : ℝ)) • (α.arc j t).vector + (0 : ℝ) • (arc j t).vector = _
    module
  · refine framedPoint_ext rfl ?_
    show (1 - (1 : ℝ)) • (α.loop i t).vector + (1 : ℝ) • (loop i t).vector = (loop i t).vector
    module
  · refine framedPoint_ext rfl ?_
    show (1 - (1 : ℝ)) • (α.arc j t).vector + (1 : ℝ) • (arc j t).vector = (arc j t).vector
    module

/-- A tangle consists of framed curves in `F × ℝ`. -/
theorem isTallTangle_of_isTangleBand {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc) : IsTallTangle loop arc :=
  ⟨⟨h.loops, h.smooth, h.injective, h.disjoint, h.loop_interior, h.arc_interior, h.end_boundary,
    fun _ _ => mem_univ _, h.transverse, h.independent, h.vertical⟩, h.heights_ne⟩

/-- A change of height keeps tangles. -/
theorem isTangleBand_height {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hd : ∀ t, 0 < deriv k t) (hm : MapsTo k (Ioo 0 1) (Ioo 0 1)) :
    IsTangleBand (fun i t => heightPoint k (loop i t)) fun j t => heightPoint k (arc j t) := by
  have h' := (isTallTangle_of_isTangleBand h).isMarkedCurves.height hk hd
  exact ⟨h'.loops, h'.smooth, h'.injective, h'.disjoint, fun i t => hm (h.loop_height i t),
    fun j t ht => hm (h.arc_height j t ht), h'.loop_interior, h'.arc_interior, h'.end_boundary,
    h'.transverse, h'.independent, h'.vertical, fun p q hpq he =>
      (strictMono_of_deriv_pos hd).injective.ne (h.heights_ne p q hpq he)⟩

/-- **The change of height `h ↦ sigmoid h` moves a tangle by an isotopy.** -/
theorem isIsotopic_lower (α : Canon.Skein.StatedTangle F) :
    α.IsIsotopic
      (lower (isTallTangle_of_isTangleBand α.isTangleBand) fun j b => α.state (j, b)) := by
  let K : ℝ → ℝ → ℝ := fun u h => (1 - u) * h + u * Real.sigmoid h
  have hK : ContDiff ℝ ∞ fun z : ℝ × ℝ => K z.1 z.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((contDiff_sigmoid.of_le le_top).comp contDiff_snd))
  have hd : ∀ u h, HasDerivAt (K u) ((1 - u) + u * squashSpeed h) h := fun u h => by
    simpa using! ((hasDerivAt_id h).const_mul (1 - u)).add ((Real.hasDerivAt_sigmoid h).const_mul u)
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ h, 0 < deriv (K u) h := by
    intro u hu h
    rw [(hd u h).deriv]
    have := squashSpeed_pos h
    rcases hu.2.eq_or_lt with rfl | hu1
    · simpa using this
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 hu1) (mul_nonneg hu.1 this.le)
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, MapsTo (K u) (Ioo 0 1) (Ioo 0 1) := fun u hu h hh =>
    convex_Ioo (0 : ℝ) 1 hh ⟨Real.sigmoid_pos h, Real.sigmoid_lt_one h⟩ (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 u)
  have h0 : ∀ p : FramedPoint F, heightPoint (K 0) p = p := fun p =>
    framedPoint_ext (Prod.ext rfl (by simp [K, heightPoint])) (Prod.ext rfl (by
      show deriv (K 0) p.proj.2 * p.vector.2 = p.vector.2
      rw [(hd 0 _).deriv]
      ring))
  have h1 : ∀ p : FramedPoint F, heightPoint (K 1) p = squashPoint p := fun p =>
    framedPoint_ext (Prod.ext rfl (by simp [K, heightPoint, squashPoint]))
      (Prod.ext rfl (by
        show deriv (K 1) p.proj.2 * p.vector.2 = squashSpeed p.proj.2 * p.vector.2
        rw [(hd 1 _).deriv]
        ring))
  refine isIsotopic_of_family α _ (Φ := fun i p => heightPoint (K p.1) (α.loop i p.2))
    (Ψ := fun j p => heightPoint (K p.1) (α.arc j p.2)) (fun i => ?_) (fun j => ?_)
    (fun u hu => isTangleBand_height α.isTangleBand (hK.comp (contDiff_prodMk_right u))
      (hpos u hu) (hm u hu))
    (fun i t => h0 _) (fun j t _ => h0 _) (Equiv.refl _) (fun _ => false) (Equiv.refl _)
    (fun _ => false) (fun i t => h1 _) (fun j t _ => h1 _) fun j b => by cases b <;> rfl
  · exact contMDiffOn_heightPoint ((α.isTangleBand.loops.smooth i).comp
      contDiff_snd.contMDiff).contMDiffOn hK contDiffOn_fst
  · exact contMDiffOn_heightPoint ((α.isTangleBand.smooth j).comp
      contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2) hK contDiffOn_fst

end Published2.Links.StatedTangle
