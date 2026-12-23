/-
Links of a marked surface which are drawn flat and with their ends in collars.
-/
import Canon.Lemmas.FurtherTheorems.DiagramSkein.DiagramChange
import Canon.Lemmas.FurtherTheorems.DiagramSkein.EndDirection
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.MixedLemmas.Skein.FlattenedDrawing
import Canon.Lemmas.MixedLemmas.Skein.LevelPush
import Canon.Lemmas.MixedLemmas.Skein.Proofs.LinkClassMap

/-!
# Drawings with collared ends

A marked link with a given diagram is isotopic to one whose bands lie flat in the thickened surface
after the same push along the boundary, each end in a half-plane chart of its own, where the band is
a straight strip.

## Main results

* `MixedLemmas.Skein.IsDrawnBy.exists_isCollared`: the isotopic link and its charts.
-/

open scoped Manifold ContDiff Topology
open Set Function _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- The ends of a rectangle, read from the end inwards. -/
def endRect {W : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → W) : Fin m ⊕ Fin m → ℝ × ℝ → W :=
  Sum.elim (fun j q => a j (q.1, -q.2)) fun j q => a j (1 - q.1, q.2)

/-- At the end itself, the rectangle read from an end is the end. -/
theorem endRect_zero {W : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → W) (x : Fin m ⊕ Fin m) (t : ℝ) :
    endRect a x (0, t) = bandEnd a x t := by
  rcases x with j | j
  · rfl
  · show a j (1 - 0, t) = a j (1, t)
    rw [sub_zero]

/-- The rectangle read from one of its ends is a part of the rectangle. -/
theorem exists_endRect_eq (m : ℕ) (x : Fin m ⊕ Fin m) : ∃ (j : Fin m) (Λ : ℝ × ℝ → ℝ × ℝ),
    ContDiff ℝ ∞ Λ ∧ IsSubStrip (Icc 0 1) Λ ∧
      ∀ {W : Type _} (a : Fin m → ℝ × ℝ → W), endRect a x = a j ∘ Λ := by
  rcases x with j | j
  · refine ⟨j, fun q => (q.1, -1 * q.2), by fun_prop, isSubStrip_speed (l := id) contDiff_id
      (fun t => by simp) (mapsTo_id _) (injOn_id _) (by norm_num) (by norm_num), fun a => ?_⟩
    funext q
    show a j (q.1, -q.2) = a j (q.1, -1 * q.2)
    rw [neg_one_mul]
  · refine ⟨j, fun q => (1 - q.1, 1 * q.2), by fun_prop, isSubStrip_speed (l := fun t => 1 - t)
      (by fun_prop) (fun t => ?_) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t _ s _ h => by linarith [show 1 - t = 1 - s from h]) one_ne_zero (by norm_num),
      fun a => ?_⟩
    · rw [deriv_const_sub, deriv_id'']
      norm_num
    · funext q
      show a j (1 - q.1, q.2) = a j (1 - q.1, 1 * q.2)
      rw [one_mul]

variable [T2Space F]

/-- **Drawings with collared ends**: a marked link with a given diagram is isotopic to a link with
the same diagram whose rectangles run straight into the surface, at the middle level, in half-plane
charts around their ends. -/
theorem IsDrawnBy.exists_isCollared (hκ : IsEndCharts o B κ) {L : MarkedLink (𝓡∂ 2) B}
    {D : SurfaceDiagram B} (h : IsDrawnBy o L D) :
    ∃ (L' : MarkedLink (𝓡∂ 2) B) (φ : ℝ → F → F) (η : F → ℝ) (n m k : ℕ)
      (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (ξ : Fin k → ℝ → F × ℝ)
      (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (δ : ℝ),
      MarkedLinkClass.mk L' = MarkedLinkClass.mk L ∧ IsForwardFlow o B φ ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧
      IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ c a ∧ L'.1 = bandSet c ∪ arcSet a ∧
      IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ ∧ (∀ e, IsMarkedEnd B κ (ξ e)) ∧
      (∀ e, (ξ e 0).1 ∈ B) ∧
      (∀ e, ∀ t ∈ Icc (-1 : ℝ) 1,
        levelPush φ η (ξ e t) = ((χ e).symm (halfPoint 0 t), unitInterval.half)) ∧
      IsStandardEnds (fun x => (x, unitInterval.half))
        (fun e t => ((χ e).symm (halfPoint 0 t), unitInterval.half)) χ ∧
      (∀ e, ∃ x₀, (χ e).source ⊆ (chartAt (EuclideanHalfSpace 2) x₀).source) ∧
      (∀ e, ∀ x ∈ (χ e).source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (χ e) x) ∧
      IsCollared (fun x => (x, unitInterval.half)) χ δ (fun j p => levelPush φ η (a j p)) ∧
      IsDiagramOf o D (fun i p => fibrePush φ η (c i p)) fun j p => fibrePush φ η (a j p) := by
  obtain ⟨φ, η, n, m, c, a₀, hφ, hη, hp₀, hL₀, hends₀, hdia₀⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨h0, h00⟩
  have hΨ := (hφ.fibreDiffeo hη).contMDiff
  -- the rectangles are directed
  obtain ⟨g, hg, hdir⟩ := exists_hasDirectedEnds hκ hp₀
  have hg0 : ∀ j, g j ≠ 0 := fun j h => by
    have := hg j
    rw [h, abs_zero] at this
    exact zero_ne_one this
  have hid : ∀ t : ℝ, 0 < deriv id t := fun t => by
    rw [deriv_id]
    exact one_pos
  obtain ⟨L₁, hL₁, hp₁, hLL₁⟩ := exists_mk_eq_speed hp₀ hends₀ hL₀ contDiff_id hid rfl rfl hg0
    fun j => (hg j).le
  have hdia₁ := hdia₀.speed (fun j => hΨ.comp_contMDiffOn (hp₀.1.2.1 j)) contDiff_id hid rfl rfl hg0
    fun j => (hg j).le
  set a : Fin m → ℝ × ℝ → F × ℝ := fun j q => a₀ j (id q.1, g j * q.2)
  have hends : ∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B := fun j => by
    show (a₀ j (0, g j * 0)).1 ∈ B ∧ (a₀ j (1, g j * 0)).1 ∈ B
    rw [mul_zero]
    exact hends₀ j
  have hdir' : HasDirectedEnds κ a := hdir
  have hfam := IsEndFamily.of_isMarkedLinkParam (TangleStack.isSmoothBandDeformation_const hp₁.1)
    fun _ _ => hp₁
  -- the rectangles read from their ends
  choose J Λ hΛ hΛs hΛG using exists_endRect_eq m
  set G := endRect a
  have hG : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (G x) bandRect := fun x => by
    rw [show G x = _ from hΛG x a]
    exact (hp₁.1.2.1 (J x)).comp (hΛ x).contMDiff.contMDiffOn (hΛs x).mapsTo
  have hGi : ∀ x, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => push φ (G x q)) bandRect
      (0, 0)) := fun x => by
    rw [show G x = _ from hΛG x a]
    exact isFlatBand_comp (hΨ.comp_contMDiffOn (hp₁.1.2.1 (J x))) (hdia₁.2.1 (J x)) (hΛ x) (hΛs x)
      _ hz
  have hG0 : ∀ x t, G x (0, t) = bandEnd a x t := endRect_zero a
  have hGb : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, (G x (0, t)).1 ∈ (𝓡∂ 2).boundary F := fun x t ht => by
    rw [hG0]
    exact (hfam.isMovingEnd x).mem_boundary 0 h0 t ht
  have hGm : ∀ x, IsMarkedEnd B κ fun t => G x (0, t) := fun x => by
    simp only [hG0]
    exact ⟨(hfam.isMovingEnd x).snd_eq 0 h0, (hfam.isMovingEnd x).existsUnique 0 h0, hdir' x⟩
  have hGB : ∀ x, (G x (0, 0)).1 ∈ B := by
    rintro (j | j)
    · rw [hG0, bandEnd, Sum.elim_inl, neg_zero]
      exact (hends j).1
    · rw [hG0]
      exact (hends j).2
  -- their heights after the push
  have hGz : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, (fibrePush φ η (G x (0, t))).2 = 0 := by
    rintro (j | j) t ht
    · exact hdia₁.2.2.1 j (0, -t) ⟨h0, neg_le_neg ht.2, neg_le.1 ht.1⟩ (Or.inl rfl)
    · rw [hG0]
      exact hdia₁.2.2.1 j (1, t) ⟨by norm_num, ht⟩ (Or.inr rfl)
  have hinj : Injective fun x => push φ (G x (0, 0)) := fun x y hxy => by
    have h1 : fibrePush φ η (G x (0, 0)) = fibrePush φ η (G y (0, 0)) :=
      Prod.ext hxy ((hGz x 0 h00).trans (hGz y 0 h00).symm)
    have h2 := (hφ.fibreDiffeo hη).injective h1
    rw [hG0, hG0] at h2
    exact (eq_of_bandEnd_eq hp₁.1 h00 h00 h2).1
  obtain ⟨f, hf, hfb, ε, hε, hfG⟩ := exists_contMDiff_height
    (f := fun x q => push φ (G x q)) (fun x => contMDiff_fst.comp_contMDiffOn
      (hΨ.comp_contMDiffOn (hG x))) hGi (fun x t ht => (hφ.mem_boundary_iff _).2 (hGb x t ht)) hinj
    (H := fun x q => (fibrePush φ η (G x q)).2) (fun x => contMDiffOn_iff_contDiffOn.1
      (contMDiff_snd.comp_contMDiffOn (hΨ.comp_contMDiffOn (hG x)))) hGz
  -- charts at the ends
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range fun x => push φ (G x (0, 0))).t2_separation
  choose ε' hε' hχ using fun x => hκ.exists_forall_isSmoothChart hφ (hG x) (hGi x) (hGb x) (hGm x)
    (hGB x) ((hU (push φ (G x (0, 0)))).2.inter
      (chartAt (EuclideanHalfSpace 2) (push φ (G x (0, 0)))).open_source)
    ⟨(hU (push φ (G x (0, 0)))).1, mem_chart_source _ _⟩
  have hev : ∀ᶠ d in 𝓝[>] 0, ∀ x, d ∈ Ioc 0 (ε' x) :=
    Filter.eventually_all.2 fun x => Ioc_mem_nhdsGT (hε' x)
  obtain ⟨d, ⟨⟨hd0, hdε⟩, -, hd1⟩, hd⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Filter.inter_mem (Ioo_mem_nhdsGT hε) (Ioc_mem_nhdsGT one_pos)) hev)
  choose χ hχs hχt hχU hχG hχo using fun x => hχ x d (hd x)
  have hflat : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      levelPush φ (fun y => η y + f y) (G x (d * s, d * t)) =
        ((χ x).symm (halfPoint s t), unitInterval.half) := fun x s hs t ht => by
    have h1 : halfPoint s t ∈ (χ x).target :=
      (hχt x).superset (norm_halfPoint_lt hs.2 ((abs_le.2 ht).trans (by norm_num)))
    obtain ⟨h2, h3⟩ := hχG x _ h1
    have h4 : (halfPoint s t).1 0 = s := max_eq_left hs.1
    have h5 : (halfPoint s t).1 1 = t := rfl
    rw [h4, h5] at h2 h3
    refine Prod.ext h3.symm ?_
    have h6 := hfG x _ h2 ?_
    · show unitInterval.sigmoid ((G x (d * s, d * t)).2 - (η _ + f _)) = _
      rw [← sub_sub, h6]
      show unitInterval.sigmoid (_ - _ - (_ - _)) = _
      rw [sub_self, sigmoid_zero_eq_half]
    · refine (max_lt ?_ ?_ : max ‖d * s‖ ‖d * t‖ < ε)
      · rw [norm_mul, Real.norm_of_nonneg hd0.le, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_right hd0.le hs.2).trans_lt hdε
      · rw [norm_mul, Real.norm_of_nonneg hd0.le]
        exact (mul_le_of_le_one_right hd0.le (abs_le.2 ht)).trans_lt hdε
  -- the rectangles are made thin
  obtain ⟨l, hl, hld, hl0, hl1, δ, hδ, hδ2, hlδ⟩ := exists_speed hd0
  obtain ⟨L₂, hL₂, hp₂, hLL₂⟩ := exists_mk_eq_speed hp₁ hends hL₁ hl hld hl0 hl1
    (γ := fun _ => d) (fun _ => hd0.ne') fun _ => (abs_of_pos hd0).le.trans hd1
  have hdia₂ := (hdia₁.speed (fun j => hΨ.comp_contMDiffOn (hp₁.1.2.1 j)) hl hld hl0 hl1
    (γ := fun _ => d) (fun _ => hd0.ne') fun _ => (abs_of_pos hd0).le.trans hd1).lower
    hf.continuous fun j p hp hpe => hfb _ ((hφ.mem_boundary_iff _).2 ?_)
  · set a' : Fin m → ℝ × ℝ → F × ℝ := fun j q => a j (l q.1, d * q.2)
    have hfam' := IsEndFamily.of_isMarkedLinkParam
      (TangleStack.isSmoothBandDeformation_const hp₂.1) fun _ _ => hp₂
    have hend : ∀ x t, bandEnd a' x t = G x (0, d * t) := by
      rintro (j | j) t
      · show a j (l 0, d * -t) = a j (0, -(d * t))
        rw [hl0, mul_neg]
      · show a j (l 1, d * t) = a j (1 - 0, d * t)
        rw [hl1, sub_zero]
    let σ : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm
    refine ⟨L₂, φ, fun y => η y + f y, n, m, m + m, c, a', fun e => bandEnd a' (σ e),
      fun e => χ (σ e), δ, hLL₂.trans hLL₁, hφ, hη.add hf, isRelLinkParam_bandEnd hp₂.1 σ, ?_,
      hfam'.isFramedPoints h0 σ, fun e => ?_, fun e => ?_, fun e t ht => ?_,
      ⟨fun e => hχs _, fun e => ?_, fun e e' he => ?_, fun e t ht => rfl⟩, fun e => ?_,
      fun e => hχo _, ⟨hδ, hδ2, fun j => ?_⟩, ?_⟩
    · exact hL₂.trans (bandSystemSet_eq_bandSet_union_arcSet _ _)
    · have hψ : IsSubArcParam fun t => d * t := by
        simpa using IsSubArcParam.affine (c := d) (d := 0) hd0 (by linarith) (by linarith)
      have h1 := (hGm (σ e)).comp hκ ((hG (σ e)).comp
        (contDiff_prodMk_right 0).contMDiff.contMDiffOn fun t ht => ⟨h0, ht⟩) hψ
        ⟨0, h00, by rw [mul_zero]; exact hGB _⟩
      rwa [← funext (hend (σ e))] at h1
    · show (bandEnd a' (σ e) 0).1 ∈ B
      rw [hend, mul_zero]
      exact hGB _
    · have h1 := hflat (σ e) 0 h0 t ht
      rwa [mul_zero, ← hend] at h1
    · exact (hχt _).ge
    · exact (hUd (mem_range_self _) (mem_range_self _) (hinj.ne (σ.injective.ne he))).mono
        (fun x hx => (hχU _ hx).1) fun x hx => (hχU _ hx).1
    · exact ⟨_, fun x hx => (hχU _ hx).2⟩
    · refine ⟨σ.symm (.inl j), σ.symm (.inr j), fun s hs t ht => ?_⟩
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      obtain ⟨h1, h2⟩ := hlδ s hs
      simp only [Equiv.apply_symm_apply]
      refine ⟨?_, ?_⟩
      · have h3 := hflat (.inl j) s hs1 (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
        have h4 : G (.inl j) (d * s, d * -t) = a' j (s, t) := by
          show a j (d * s, -(d * -t)) = a j (l s, d * t)
          rw [h1, mul_neg, neg_neg]
        rwa [h4] at h3
      · have h3 := hflat (.inr j) s hs1 t ht
        have h4 : G (.inr j) (d * s, d * t) = a' j (1 - s, t) := by
          show a j (1 - d * s, d * t) = a j (l (1 - s), d * t)
          rw [h2]
        rwa [h4] at h3
    · have hlow : ∀ z, ((fibrePush φ η z).1, (fibrePush φ η z).2 - f (fibrePush φ η z).1) =
          fibrePush φ (fun y => η y + f y) z := fun z => Prod.ext rfl (sub_sub _ _ _)
      simp only [hlow] at hdia₂
      exact hdia₂
  · exact TangleStack.mem_boundary_prod_real_iff.1 ((hp₂.1.2.2.2.2.1 j p hp).2 hpe)

end MixedLemmas.Skein
