/-
Maps to the circle have degree zero along a separating curve.
-/
import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.Lemmas.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension

/-!
# Degrees along separating curves

An embedded circle of a closed orientable surface is smooth for some complex structure.  When it
separates, the characteristic function of a side has one jump along it, not zero; so the degree
relation of a domain makes the degree of every map to the circle along it vanish.

## Main results

* `FurtherProofs.LensRecognition.degree_eq_zero_of_not_isPreconnected_compl`.
-/

noncomputable section

open Set Metric Topology Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open scoped Manifold ContDiff Real

namespace FurtherProofs.LensRecognition

/-- A separating regular curve of a closed Riemann surface: maps to the circle have degree zero
along it. -/
theorem degree_eq_zero_of_isCurveFamily {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [PreconnectedSpace S] {c : Fin 1 → Circle → S}
    (hc : IsCurveFamily c) (hsep : ¬ IsPreconnected (circleSet c)ᶜ) (u : C(S, Circle)) :
    Circle.degree (u.comp ⟨c 0, hc.continuous 0⟩) = 0 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hcl : IsClosed (circleSet c) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed
  -- two sides
  obtain ⟨y₀, hy₀, y₁, hy₁, hne⟩ : ∃ y₀ ∈ (circleSet c)ᶜ, ∃ y₁ ∈ (circleSet c)ᶜ,
      y₀ ∉ connectedComponentIn (circleSet c)ᶜ y₁ := by
    by_contra! h
    refine hsep ?_
    rcases (circleSet c)ᶜ.eq_empty_or_nonempty with h0 | ⟨y₁, hy₁⟩
    · exact h0 ▸ isPreconnected_empty
    · rw [← Subset.antisymm (connectedComponentIn_subset _ y₁) fun y hy => h y hy y₁ hy₁]
      exact isPreconnected_connectedComponentIn
  set V := connectedComponentIn (circleSet c)ᶜ y₁ with hV
  let g : S → ℤ := fun q => if q ∈ V then 1 else 0
  have hg : ∀ p ∈ (circleSet c)ᶜ, ∀ q ∈ connectedComponentIn (circleSet c)ᶜ p, g q = g p := by
    intro p hp q hq
    have h : q ∈ V ↔ p ∈ V :=
      ⟨fun h => ((connectedComponentIn_eq h).trans (connectedComponentIn_eq hq).symm).superset
        (mem_connectedComponentIn hp), fun h => (connectedComponentIn_eq h).superset hq⟩
    simp only [g, h]
  have hloc : ∀ p ∈ (circleSet c)ᶜ, ∀ᶠ q in 𝓝 p, g q = g p := fun p hp =>
    eventually_of_mem (hcl.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp))
      (hg p hp)
  obtain ⟨N, hN⟩ := Surgery.exists_hasJump_of_isSplit hc isClosed_empty (by simp) (φ := g)
    (fun p => ⟨univ, isOpen_univ, mem_univ p, g, 0, fun q hq =>
      (tendsto_nhds_of_eventually_eq (hloc q hq.2)).mono_left nhdsWithin_le_nhds,
        continuousOn_const, fun q _ => by simp⟩) 0
  have hN0 : N ≠ 0 := by
    rintro rfl
    have h := HS.eq_zero_of_hasJump_zero (C := fun _ : Unit => c) (fun _ => hc) finite_empty
      (fun i j h => absurd (Subsingleton.elim i j) h) (g := g) (by rwa [iUnion_const])
      (fun _ k θ _ => by rw [Subsingleton.elim k 0]; exact hN θ (notMem_empty _))
      (y₀ := y₀) (by simpa using hy₀) (notMem_empty _) (if_neg hne) y₁ (by simpa using hy₁)
    simp [g, hV, mem_connectedComponentIn hy₁] at h
  -- the relation
  obtain ⟨H, hH⟩ := Surgery.exists_isCircleLift u (hc.continuous 0)
  have h := sum_jump_mul_degree_eq_zero (m := 1) (c := fun _ => c) (fun _ => hc)
    (fun i j h => absurd (Subsingleton.elim i j) h) (f := g)
    (fun p hp => hloc p (by rwa [iUnion_const] at hp)) (A := fun _ _ => N)
    (fun _ k θ _ => by rw [Subsingleton.elim k 0]; exact hN θ (notMem_empty _)) u
    (H := fun _ _ => H) (fun _ k => by rw [Subsingleton.elim k 0]; exact hH)
    (n := fun _ _ => Circle.degree (u.comp ⟨c 0, hc.continuous 0⟩))
    fun _ _ θ => Circle.lift_add_two_pi hH.1 hH.2 θ
  simpa [hN0] using h

/-- **Along a separating curve of the standard surface every map to the circle has degree
zero.** -/
theorem degree_eq_zero_of_not_isPreconnected_compl {g : ℕ} {c : C(Circle, Surface.standard g)}
    (hc : IsEmbedding c) (hsep : ¬ IsPreconnected (range c)ᶜ)
    (u : C(Surface.standard g, Circle)) : Circle.degree (u.comp c) = 0 := by
  have hX : Surface.IsOfType (Surface.standard g) g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hX.isSurfaceOfType.compactSpace
  -- a small circle off the curve
  obtain ⟨b, hb, hbc⟩ : ∃ b : Circle → Surface.standard g, IsEmbedding b ∧
      Disjoint (range c) (range b) := by
    obtain ⟨x, hx⟩ : (range c)ᶜ.Nonempty := nonempty_iff_ne_empty.2 fun h =>
      hsep (h ▸ isPreconnected_empty)
    let e := (chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
    have hxe : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 2)) x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm
      (isCompact_range c.continuous).isClosed.isOpen_compl) (e x)
      ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
    have hmem : ∀ z : Circle, e x + (r / 2 : ℝ) * (z : ℂ) ∈ ball (e x) r := fun z => by
      rw [mem_ball, dist_self_add_left, norm_mul, Circle.norm_coe, Complex.norm_real, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hbc : Continuous fun z : Circle => e.symm (e x + (r / 2 : ℝ) * (z : ℂ)) :=
      e.continuousOn_symm.comp_continuous (by fun_prop) fun z => (hball (hmem z)).1
    refine ⟨_, (hbc.isClosedEmbedding fun z w h => ?_).isEmbedding, disjoint_right.2 ?_⟩
    · have h' := e.symm.injOn (hball (hmem z)).1 (hball (hmem w)).1 h
      have hr' : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      exact Subtype.ext (mul_left_cancel₀ hr' (add_left_cancel h'))
    · rintro _ ⟨z, rfl⟩
      exact (hball (hmem z)).2
  obtain ⟨cs, hman, o, hA, -⟩ := Bridge.exists_smooth_curveSystem hX.isSurfaceOfType
    (fun _ : Fin 1 => c) (fun _ => b) (Fin.elim0 : Fin 0 → _) (fun _ => hc) (fun _ => hb)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun i j h => absurd (Subsingleton.elim i j) h)
    fun p ⟨hp, hp'⟩ => by
      simp only [iUnion_const] at hp hp'
      exact (disjoint_left.1 hbc hp hp').elim
  obtain ⟨f, hf, hfc⟩ := hA 0
  -- the curve on a Riemann surface
  obtain ⟨S, _, _, _, _, _, _, _, -, Φ, -, -, -, -⟩ := Diag.exists_generic_complexStructure hX
    (Manifold.Orientation.ofOther o) (finite_empty (α := Surface.standard g))
  have hS := Diag.isCurveFamily_of_isSmoothEmbedding
    (fun _ : Fin 1 => Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm hf)
    fun i j h => absurd (Subsingleton.elim i j) h
  have h0 := degree_eq_zero_of_isCurveFamily hS ?_
    (u.comp ⟨Φ, Φ.continuous⟩)
  · let h : C(Circle, Circle) := ⟨fun z => hf.isEmbedding.toHomeomorph.symm
      ⟨c z, hfc.symm.subset (mem_range_self z)⟩, by fun_prop⟩
    have hh : ∀ z, f (h z) = c z := fun z =>
      congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply _)
    rw [← zero_mul (Circle.degree h), ← h0, ← Circle.degree_comp]
    exact congrArg _ (ContinuousMap.ext fun z => by simp [hh])
  · refine fun h => hsep ?_
    convert h.image Φ Φ.continuous.continuousOn
    rw [show ⇑Φ = ⇑Φ.toEquiv from rfl, image_compl_eq Φ.toEquiv.bijective, circleSet, iUnion_const,
      ← range_comp, ← hfc]
    exact congrArg (fun k => (range k)ᶜ) (funext fun z => (Φ.apply_symm_apply (f z)).symm)

end FurtherProofs.LensRecognition

end
