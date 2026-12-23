/-
A boundary triple of stated tangles fills an outlet.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.EdgeOutlet
import Canon.Lemmas.Links2.Proofs.StatedTangle.Stretch
import Canon.Lemmas.Skein.StatedInsertion
import Canon.Other.Proofs.Lemmas.Manifold.TangentBundleTopology

/-!
# Boundary triples fill an outlet

After a change of the lengths of the framing vectors the tangles of a boundary triple fill one
outlet with two strands and with their turnback.

## Main results

* `Published2.Links.StatedTangle.isPositiveHalfPlaneChart_coords`: charts after changes of the two
  coordinates.
* `Published2.Links.StatedTangle.exists_outlet_of_isBoundaryTriple`.
-/

noncomputable section

open Set Function Canon Canon.Skein Canon.Skein.Splitting Skein.MarkedBridge
open Canon.Skein.Bigon (coordSet mem_coordSet_arcs)
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

/-- A chart at a boundary point after changes of the two coordinates. -/
theorem isPositiveHalfPlaneChart_coords (hψ : IsPositiveHalfPlaneChart o ψ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf' : ∀ t, 0 < deriv f t)
    (hg' : ∀ t, 0 < deriv g t) (h0 : f 0 = 0) :
    IsPositiveHalfPlaneChart o fun p => ψ (planeCoords (f (p.1 0)) (g (p.1 1))) := by
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => !₂[f (v 0), g (v 1)]
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [hf.comp (contDiff_piLp_apply 2), hg.comp (contDiff_piLp_apply 2)]
  have hmf := strictMono_of_deriv_pos hf'
  have hmg := strictMono_of_deriv_pos hg'
  refine hψ.comp (isPositiveHalfPlaneChart_planeCoords (f := Φ) hΦ (fun v w e => ?_) (fun v => ?_)
    fun v => ?_)
  · ext i
    fin_cases i
    exacts [hmf.injective (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) e),
      hmg.injective (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) e)]
  · have := hmf.le_iff_le (a := 0) (b := v 0)
    rwa [h0] at this
  · have key : ∀ e : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ Φ v e = !₂[deriv f (v 0) * e 0, deriv g (v 1) * e 1] := fun e => by
      have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
      have hi : ∀ i, HasDerivAt (fun s : ℝ => (v + s • e) i) (e i) 0 := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
      have hd : ∀ {h : ℝ → ℝ} (i), ContDiff ℝ ∞ h →
          HasDerivAt (fun s : ℝ => h ((v + s • e) i)) (deriv h (v i) * e i) 0 := fun i hh =>
        (hh.differentiable (by simp) (v i)).hasDerivAt.comp_of_eq 0 (hi i) (by simp)
      have hP := (hΦ.differentiable (by simp) v).hasFDerivAt
      refine PiLp.ext fun i => ?_
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v hP).comp_hasDerivAt_of_eq
        (0 : ℝ) hl (by simp)
      fin_cases i
      exacts [h.unique (hd 0 hf), h.unique (hd 1 hg)]
    simpa [key, SmoothDisc.cross] using mul_pos (hf' _) (hg' _)

/-- The framed points of a tangle are a compact set. -/
theorem isCompact_support (T : Tangle F) : IsCompact T.support := by
  refine (isCompact_iUnion fun i => ?_).union (isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (T.isTangleBand.smooth i).continuousOn)
  rw [← (T.isTangleBand.loops.periodic i).image_Icc one_pos 0]
  exact isCompact_Icc.image (T.isTangleBand.loops.smooth i).continuous

variable [T2Space F]

/-- **A boundary triple fills an outlet** with two strands and their turnback, once the framing
vectors are half as long. -/
theorem exists_outlet_of_isBoundaryTriple {α α' β : Canon.Skein.StatedTangle F}
    (h : IsBoundaryTriple o α α' β) :
    ∃ (O : Outlet o) (a a' b : Canon.Skein.StatedTangle F), α.IsIsotopic a ∧ α'.IsIsotopic a' ∧
      β.IsIsotopic b ∧ O.IsFilled (fun i : Fin 0 => i.elim0) (strandArcs (1 / 2)) ![-1, 1] ![1, 1] a ∧
      O.IsFilled (fun i : Fin 0 => i.elim0) (strandArcs (1 / 2)) ![1, -1] ![1, 1] a' ∧
      O.IsFilled (fun i : Fin 0 => i.elim0) (turnArc (1 / 2) modelTurn) 1 1 b := by
  obtain ⟨ψ, c, r, K, E, hψ, ⟨hr, h0, h1, hK⟩, hgap, hα, hα', hβ⟩ := h
  let M : ℝ → ℝ := Skein.scaledCompress 0 (1 / 12) 1
  have hM : ∀ {y : ℝ}, |y| ≤ 1 / 4 → M y = y := fun hy =>
    Skein.scaledCompress_of_abs_le (by norm_num) one_pos (by rw [sub_zero]; linarith)
  have hM1 : ∀ y, |M y| < 1 := fun y => by
    have := Skein.abs_scaledCompress_sub_lt (m := 0) (w := 1 / 12) (ε := 1) (by norm_num) one_pos y
    rw [sub_zero] at this
    exact this.trans (by norm_num)
  let W : Slot o :=
    { chart := fun p => ψ (planeCoords (id (p.1 0)) (M (p.1 1)))
      center := c
      size := 2 * r
      positive := isPositiveHalfPlaneChart_coords hψ contDiff_id (Skein.contDiff_scaledCompress _ _ _)
        (by simp) (Skein.deriv_scaledCompress_pos (by norm_num) one_pos) rfl
      size_pos := by positivity
      bottom := by linarith
      top := by linarith }
  have hcol : ∀ {q : ℝ × ℝ × ℝ}, 0 ≤ q.1 → W.point q =
      column (ψ ∘ halfPlanePoint) c r !₂[q.1, M q.2.1, 2 * q.2.2 - 1] := fun {q} hq => by
    refine Prod.ext ?_ ?_
    · show ψ (planeCoords (id ((planeCoords q.1 q.2.1).1 0)) (M ((planeCoords q.1 q.2.1).1 1))) = _
      rw [planeCoords_zero hq, planeCoords_one hq]
      simp [column, planeCoords, halfPlanePoint]
    · show c + 2 * r * (q.2.2 - 1 / 2) = c + r * (2 * q.2.2 - 1)
      ring
  have hin : ∀ z ∈ W.inner, z ∈ column (ψ ∘ halfPlanePoint) c r '' halfBox := by
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    refine ⟨_, ⟨by simpa using hq.1, fun i => ?_⟩, (hcol hq.1).symm⟩
    fin_cases i
    · simpa [abs_of_nonneg hq.1] using hq.2
    · simpa using hM1 q.2.1
    · simpa [abs_lt] using ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
  have hout : ∀ k ∈ K, k.proj ∉ W.inner := fun k hk hm =>
    disjoint_left.1 hK (mem_image_of_mem _ hk) (hin _ hm)
  let O : Outlet o :=
    { toSlot := W
      rest := stretch (1 / 2) '' K
      restEnds := E
      avoids := by
        rintro _ ⟨k, hk, rfl⟩
        exact hout k hk
      avoids_ends := fun e he => by
        obtain ⟨p, rfl⟩ : e ∈ β.statedEnds := hβ.2.symm ▸ .inl he
        have hs := β.endPoint_mem_support p
        rw [hβ.1] at hs
        rcases hs with hk | ⟨q, ⟨hq, -⟩, e⟩
        · exact hout _ hk
        · have hq0 := one_half_pos.trans_le (le_of_mem_turnbackModel hq)
          have hi : (𝓡∂ 2).IsInteriorPoint (β.endPoint p).proj.1 := by
            rw [← e]
            exact (hψ.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
              (hψ.bijective_differential _).2 ((isInteriorPoint_halfPlane _).2 (by
                simpa [halfPlanePoint] using hq0))
          exact absurd (β.isTangleBand.end_boundary p.1 p.2)
            ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi)
      gap := by
        rintro _ ⟨k, hk, rfl⟩ he hh
        have e : W.surf 0 0 = ψ (halfPlanePoint 0) := by
          refine (congrArg Prod.fst (hcol (q := (0, 0, 0)) le_rfl)).trans ?_
          simp [column, halfPlanePoint, hM]
        refine hgap k hk (e ▸ he) (Ioo_subset_Ioo ?_ ?_ hh) <;> simp only [W] <;> linarith }
  have hpt : ∀ {p : EuclideanSpace ℝ (Fin 3)}, 0 ≤ p 0 → |p 1| ≤ 1 / 4 →
      column (ψ ∘ halfPlanePoint) c r p = O.point (slotPoint (1 / 2) p) := fun {p} hp hp' => by
    refine Eq.trans (congrArg (column (ψ ∘ halfPlanePoint) c r) ?_)
      (hcol (q := slotPoint (1 / 2) p) hp).symm
    ext i
    fin_cases i
    · rfl
    · exact (hM hp').symm
    · simp [slotPoint]
      ring
  -- the tangles with the shorter framing vectors
  have key : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))} {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
      {γ : Canon.Skein.StatedTangle F}, (∀ p ∈ S, |p 1| ≤ 1 / 4) →
      AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ →
      ∃ g : Canon.Skein.StatedTangle F, γ.IsIsotopic g ∧
        g.support = O.rest ∪ O.frame '' (slotPoint (1 / 2) '' (S ∩ halfBox)) ∧
        g.statedEnds = O.restEnds ∪ columnEnds (ψ ∘ halfPlanePoint) c r e := by
    intro S e γ hS hγ
    obtain ⟨g, hg, hs, he⟩ := exists_stretch γ one_half_pos
    refine ⟨g, hg, ?_, he.trans hγ.2⟩
    rw [hs, hγ.1, image_union, columnPiece, image_image, image_image]
    refine congrArg _ (image_congr fun p hp => Canon.Skein.framedPoint_ext
      (hpt hp.2.1 (hS p hp.1)) (Prod.ext (smul_zero _) ?_))
    show 1 / 2 * r = 2 * r / 4
    ring
  have hstr : ∀ p ∈ strandsModel, |p 1| ≤ 1 / 4 := fun p hp =>
    abs_le_of_sq_le_sq (by rw [hp.1]; norm_num) (by norm_num)
  have htur : ∀ p ∈ turnbackModel, |p 1| ≤ 1 / 4 := by
    rintro p ⟨θ, -, h, -⟩
    rw [h]
    exact abs_turnWidth_le _
  obtain ⟨a, ha, has, hae⟩ := key hstr hα
  obtain ⟨a', ha', has', hae'⟩ := key hstr hα'
  obtain ⟨b, hb, hbs, hbe⟩ := key htur hβ
  -- the ends of the strands far from the edge
  have hfar : O.frame '' farPoints (1 / 2) ⊆ O.rest := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    let γ : ℝ → ℝ × ℝ × ℝ := fun t => (t, strandPos i, 1 / 2 - 1 / 2 * strandPos i)
    have hγ : ContinuousWithinAt (fun t => O.frame (γ t)) (Icc 0 1) 1 :=
      (O.contMDiffWithinAt_frame (s := Icc (0 : ℝ) 1) ⟨zero_le_one, le_rfl⟩
        (contDiffWithinAt_id.prodMk contDiffWithinAt_const) fun t ht => ht.1).continuousWithinAt
    have hmem : MapsTo (fun t => O.frame (γ t)) (Ico 0 1) a.support := fun t ht => by
      have hm : γ t ∈ coordSet (fun i : Fin 0 => i.elim0) (strandArcs (1 / 2)) :=
        mem_coordSet_arcs.2 ⟨i, t, Ico_subset_Icc_self ht, rfl⟩
      rw [coordSet_strandArcs] at hm
      rcases hm with ⟨j, e⟩ | hm
      · exact absurd (congrArg Prod.fst e) ht.2.ne'
      · exact has ▸ .inr (mem_image_of_mem _ hm)
    have : T2Space (FramedPoint F) := t2Space_tangentBundle
    have h1 : O.frame (γ 1) ∈ a.support := (isCompact_support a.toTangle).isClosed.closure_subset
      ((hγ.mono Ico_subset_Icc_self).mem_closure (by rw [closure_Ico zero_ne_one]; simp) hmem)
    rw [has] at h1
    rcases h1 with h1 | ⟨_, ⟨p, hp, rfl⟩, e⟩
    · exact h1
    · have := congrArg Prod.fst (O.frame_injOn hp.2.1 (zero_le_one (α := ℝ)) e)
      exact absurd this (abs_lt.1 (hp.2.2 0)).2.ne
  have hfill : ∀ A, O.rest ∪ O.frame '' A = O.rest ∪ O.frame '' (farPoints (1 / 2) ∪ A) := fun A => by
    rw [image_union, ← union_assoc, union_eq_self_of_subset_right hfar]
  have hends : ∀ ε ε' : ℤˣ, columnEnds (ψ ∘ halfPlanePoint) c r
      {(strandHighEnd, ε), (strandLowEnd, ε')} =
        Prod.map O.point id '' edgeEnds (strandArcs (1 / 2)) ![ε, ε'] ![1, 1] := fun ε ε' => by
    rw [edgeEnds_strandArcs, image_image, columnEnds]
    refine image_congr ?_
    rintro q (rfl | rfl) <;> refine Prod.ext (hpt ?_ ?_) rfl <;>
      norm_num [strandHighEnd, strandLowEnd]
  refine ⟨O, a, a', b, ha, ha', hb, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [has, hfill, coordSet_strandArcs]
  · rw [hae, hends]
  · rw [has', hfill, coordSet_strandArcs]
  · rw [hae', hends]
  · rw [hbs, hfill, coordSet_turnArc]
  · rw [hbe, edgeEnds_turnArc, columnEnds, image_empty, image_empty]

end Published2.Links.StatedTangle
