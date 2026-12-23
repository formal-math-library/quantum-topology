/-
The framed core lines of bands in terms of the transversals.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Existence

/-!
# Framed points of transversals

The framed point of a band at a point of its core line is the middle point of the transversal
there, with the velocity of the transversal.

## Main definitions and results

* `Published2.Links.StatedTangle.crossPoint`: the framed point of a transversal.
* `Published2.Links.StatedTangle.support_lower_core`: the framed points of the core lines of a germ.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- The framed point of a transversal: its middle point with the velocity there. -/
def crossPoint (τ : ℝ → F × ℝ) : FramedPoint F :=
  tangentMap 𝓘(ℝ) thickeningModel τ ⟨0, (1 : ℝ)⟩

/-- The framed point depends on the middle of the transversal alone. -/
theorem crossPoint_congr {τ τ' : ℝ → F × ℝ} (h : τ =ᶠ[𝓝 0] τ') : crossPoint τ = crossPoint τ' :=
  Canon.Skein.framedPoint_ext h.eq_of_nhds (congrArg (fun f : ℝ →L[ℝ] Vec3 => f 1) h.mfderiv_eq)

/-- The framed point of a transversal after the change of height. -/
theorem squashPoint_crossPoint {τ : ℝ → F × ℝ} (h : MDifferentiableAt 𝓘(ℝ) thickeningModel τ 0) :
    squashPoint (crossPoint τ) = crossPoint (squashMap ∘ τ) := by
  rw [← tangentMap_squashMap, crossPoint, crossPoint]
  exact (tangentMap_comp_at (p := ⟨0, (1 : ℝ)⟩) (hasMFDerivAt_squashMap _).mdifferentiableAt h).symm

/-- The framed point of a vertical transversal. -/
theorem crossPoint_vertical (x : F) (h k : ℝ) :
    crossPoint (fun t => (x, h + k * t)) = ⟨(x, h), ((0 : EuclideanSpace ℝ (Fin 2)), k)⟩ := by
  have hd : HasDerivAt (fun t : ℝ => h + k * t) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).const_add h
  refine Canon.Skein.framedPoint_ext (by simp [crossPoint]) ?_
  exact (DFunLike.congr_fun ((hasMFDerivAt_const x (0 : ℝ)).prodMk
    hd.hasFDerivAt.hasMFDerivAt).mfderiv (1 : ℝ)).trans (Prod.ext rfl (one_smul ℝ k))

/-- The framed core line of a closed band. -/
theorem loopCurve_eq_crossPoint {c : ℝ × ℝ → F × ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ c) (t : ℝ) :
    loopCurve c t = crossPoint fun s => c (t, s) := by
  refine Canon.Skein.framedPoint_ext rfl ?_
  have hd : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
  have h := (hc.mdifferentiable (by simp) (t, 0)).hasMFDerivAt.comp (0 : ℝ)
    hd.hasFDerivAt.hasMFDerivAt
  let D : ℝ × ℝ →L[ℝ] Vec3 := mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel c (t, 0)
  exact ((DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans
    (congrArg D (one_smul ℝ ((0 : ℝ), (1 : ℝ))))).symm

/-- The framed core line of a band with ends. -/
theorem arcCurve_eq_crossPoint {a : ℝ × ℝ → F × ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ a bandRect) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcCurve a t = crossPoint fun s => a (t, s) := by
  refine Canon.Skein.framedPoint_ext rfl ?_
  have hd : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
  have h := ((ha.mdifferentiableOn (by simp) (t, 0)
    ⟨ht, by norm_num, zero_le_one⟩).hasMFDerivWithinAt.comp (0 : ℝ)
      (hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := Icc (-1) 1))
        fun s hs => ⟨ht, hs⟩).hasMFDerivAt (Icc_mem_nhds (by norm_num) one_pos)
  let D : ℝ × ℝ →L[ℝ] Vec3 := mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel a bandRect (t, 0)
  exact ((DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans
    (congrArg D (one_smul ℝ ((0 : ℝ), (1 : ℝ))))).symm

variable [IsManifold (𝓡∂ 2) ∞ F] {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- **The framed points of the core lines of a germ**, with the framing stretched by `k`, after the
change of height. -/
theorem support_lower_core (hg : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {k : ℝ} (hk : 0 < k)
    (ht : IsTallTangle (fun i => loopCurve (thinBand k c i)) fun j => arcCurve (thinBand k a j))
    (σ : Fin m → Bool → ℤˣ) :
    (lower ht σ).support = {z | ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x,
      z = crossPoint fun t => squashMap (Sum.elim c a x (s, k * t))} := by
  have hgk := hg.thinBand hk
  have hl : ∀ i s, squashPoint (loopCurve (thinBand k c i) s) =
      crossPoint fun t => squashMap (c i (s, k * t)) := fun i s => by
    have hs : ContMDiff 𝓘(ℝ) thickeningModel ∞ fun t => thinBand k c i (s, t) :=
      (hgk.closed.1 i).comp (contDiff_prodMk_right s).contMDiff
    rw [loopCurve_eq_crossPoint (hgk.closed.1 i),
      squashPoint_crossPoint (hs.mdifferentiable (by simp) 0)]
    simp only [comp_def, thinBand_apply]
  have ha : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, squashPoint (arcCurve (thinBand k a j) s) =
      crossPoint fun t => squashMap (a j (s, k * t)) := fun j s hs => by
    have hs' : ContMDiff 𝓘(ℝ) thickeningModel ∞ fun t => thinBand k a j (s, t) :=
      contMDiffOn_univ.1 ((hgk.contMDiffOn j).comp (contDiff_prodMk_right s).contMDiff.contMDiffOn
        fun t _ => ⟨hs, mem_univ _⟩)
    rw [arcCurve_eq_crossPoint (contMDiffOn_bandRect hgk j) hs,
      squashPoint_crossPoint (hs'.mdifferentiable (by simp) 0)]
    simp only [comp_def, thinBand_apply]
  ext z
  constructor
  · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨s, rfl⟩ := hi
      exact ⟨.inl i, s, mem_univ _, hl i s⟩
    · obtain ⟨s, hs, rfl⟩ := hi
      exact ⟨.inr i, s, hs, ha i s hs⟩
  · rintro ⟨i | j, s, hs, rfl⟩
    · exact .inl (mem_iUnion.2 ⟨i, s, hl i s⟩)
    · exact .inr (mem_iUnion.2 ⟨j, s, hs, ha j s hs⟩)

/-- The stated ends of the core lines of a germ. -/
theorem statedEnds_lower_core {k : ℝ}
    (ht : IsTallTangle (fun i => loopCurve (thinBand k c i)) fun j => arcCurve (thinBand k a j))
    (σ : Fin m → Bool → ℤˣ) :
    (lower ht σ).statedEnds =
      {q | ∃ j b, q = (squashMap (a j (endTime b, 0)), σ j b)} := by
  have h : ∀ j b, (arcCurve (thinBand k a j) (endTime b)).proj = a j (endTime b, 0) := fun j b => by
    show thinBand k a j (endTime b, 0) = _
    rw [thinBand_apply, mul_zero]
  ext q
  constructor
  · rintro ⟨⟨j, b⟩, rfl⟩
    exact ⟨j, b, Prod.ext (congrArg squashMap (h j b)) rfl⟩
  · rintro ⟨j, b, rfl⟩
    exact ⟨(j, b), Prod.ext (congrArg squashMap (h j b)) rfl⟩

/-- Two stated tangles with the same curves, whose framings are positive multiples of each other,
are isotopic. -/
theorem isIsotopic_of_smul (α : Canon.Skein.StatedTangle F)
    {loop : Fin α.numLoops → ℝ → FramedPoint F} {arc : Fin α.numArcs → ℝ → FramedPoint F}
    (h : IsTangleBand loop arc) {k : ℝ} (hk : 0 < k)
    (hl : ∀ i t, (α.loop i t).proj = (loop i t).proj ∧
      (α.loop i t).vector = k • (loop i t).vector)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj = (arc j t).proj ∧
      (α.arc j t).vector = k • (arc j t).vector) :
    α.IsIsotopic ⟨⟨α.numLoops, α.numArcs, loop, arc, h⟩, α.state⟩ :=
  isIsotopic_of_framing α h (fun i t => (hl i t).1) (fun j t ht => (ha j t ht).1)
    (fun i t => (follows_of_smul hk rfl (hl i t).2 (h.loops.independent i t) :
      Follows (α.loop i t) _ (loopVelocity (fun u => (loop i u).proj) t) _).2)
    fun j t ht => (follows_of_smul hk rfl (ha j t ht).2 (h.independent j t ht) :
      Follows (α.arc j t) _ (arcVelocity (fun u => (arc j u).proj) t) _).2

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Thinner or wider arcs enter the surface transversally when the arcs do. -/
theorem EntersAcross.thinBand (h : EntersAcross a)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ univ)) (k : ℝ) :
    EntersAcross (Skein.thinBand k a) := fun j b => by
  have e := mfderivWithin_thinBand (ha j) k (endTime_mem_Icc b) (1, 0)
  rw [mul_zero] at e
  exact (congrArg (fun v : Vec3 => v.1 0 ≠ 0) e).mpr (h j b)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The framed core line of a thinner or wider closed band, after the change of height. -/
theorem squashPoint_loopCurve_thinBand {i : Fin n}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c i)) (k t : ℝ) :
    squashPoint (loopCurve (Skein.thinBand k c i) t) =
      ⟨squashMap (c i (t, 0)), k • squashLinear (c i (t, 0)).2 (loopAcross (c i) (t, 0))⟩ := by
  have h0 : Skein.thinBand k c i (t, 0) = c i (t, 0) := by rw [thinBand_apply, mul_zero]
  have h1 : loopAcross (Skein.thinBand k c i) (t, 0) = k • loopAcross (c i) (t, 0) := by
    refine (mfderiv_thinBand hc k t (0, 1)).trans ?_
    let D : ℝ × ℝ →L[ℝ] Vec3 := mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0)
    show D (0, k * 1) = k • D (0, 1)
    rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul]
  refine Canon.Skein.framedPoint_ext (congrArg squashMap h0) ?_
  rw [← map_smul, ← h1, ← h0]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The framed core line of a thinner or wider band with ends, after the change of height. -/
theorem squashPoint_arcCurve_thinBand {j : Fin m}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ univ)) (k : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    squashPoint (arcCurve (Skein.thinBand k a j) t) =
      ⟨squashMap (a j (t, 0)), k • squashLinear (a j (t, 0)).2 (bandAcross (a j) (t, 0))⟩ := by
  have h0 : Skein.thinBand k a j (t, 0) = a j (t, 0) := by rw [thinBand_apply, mul_zero]
  have h1 : bandAcross (Skein.thinBand k a j) (t, 0) = k • bandAcross (a j) (t, 0) := by
    refine (mfderivWithin_thinBand ha k ht (0, 1)).trans ?_
    let D : ℝ × ℝ →L[ℝ] Vec3 := mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) bandRect (t, 0)
    show D (0, k * 1) = k • D (0, 1)
    rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul]
  refine Canon.Skein.framedPoint_ext (congrArg squashMap h0) ?_
  rw [← map_smul, ← h1, ← h0]
  rfl

/-- **Bands represent the framed core lines of a pushed germ.**  The framing may be stretched. -/
theorem represents_lower_core [T2Space F]
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (σ : Fin m → Bool → ℤˣ)
    {A : ℝ → Fin m → ℝ × ℝ → F × ℝ} (hA0 : A 0 = clampArc a)
    (hA : IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun _ => c) A) (hent : EntersAcross (A 1))
    {k : ℝ} (hk : 0 < k) (ht : IsTallTangle (fun i => loopCurve (thinBand k c i))
      fun j => arcCurve (thinBand k (A 1) j)) :
    Represents (lower ht σ) (StatedTangle.ofParam hp σ) := by
  obtain ⟨w₁, hw₁, h₁⟩ := hA.thinIsotopic (L := ℤˣ)
  obtain ⟨w₂, hw₂, h₂⟩ := hA.exists_pos_forall_isTangleParam_thinBand
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hw : 0 < min (min w₁ w₂) (1 / 2) := lt_min (lt_min hw₁ hw₂) (by norm_num)
  set w := min (min w₁ w₂) (1 / 2)
  obtain ⟨hp₀, i₀⟩ := hp.exists_isotopicB_thinBand_clampArc σ (T := StatedTangle.ofParam hp σ) rfl
    hw (min_le_right _ _)
  have hp₁ := h₂ 1 ho _ hw ((min_le_left _ _).trans (min_le_right _ _))
  have hg := hA.isTangleGerm ho
  have ht' := isTallTangle_core (hg.thinBand hw) (hent.thinBand hg.contMDiffOn w)
  obtain ⟨β, T', hβ, hT', hi⟩ := represents_core hp₁ ht' σ (StatedTangle.ofParam_val hp₁ σ)
  have key : ∀ {p q : FramedPoint F} {z : F × ℝ} {v : Vec3}, p = ⟨z, k • v⟩ → q = ⟨z, w • v⟩ →
      p.proj = q.proj ∧ p.vector = (k / w) • q.vector := by
    rintro _ _ z v rfl rfl
    refine ⟨rfl, ?_⟩
    show k • v = (k / w) • w • v
    rw [smul_smul, div_mul_cancel₀ _ hw.ne']
  have hiso : (lower ht σ).IsIsotopic (lower ht' σ) := by
    refine isIsotopic_of_smul (lower ht σ) (lower ht' σ).isTangleBand (div_pos hk hw)
      (fun i t => ?_) fun j t ht => ?_
    · exact key (squashPoint_loopCurve_thinBand (hg.closed.1 i) k t)
        (squashPoint_loopCurve_thinBand (hg.closed.1 i) w t)
    · exact key (squashPoint_arcCurve_thinBand (hg.contMDiffOn j) k ht)
        (squashPoint_arcCurve_thinBand (hg.contMDiffOn j) w ht)
  refine ⟨β, T', hiso.trans _ _ _ hβ, hT', hi.trans (StatedTangle.IsotopicB.symm (i₀.trans
    (h₁ _ hw ((min_le_left _ _).trans (min_le_left _ _)) σ _ (StatedTangle.ofParam hp₁ σ) ?_
      rfl)))⟩
  rw [hA0]
  rfl

end Published2.Links.StatedTangle
