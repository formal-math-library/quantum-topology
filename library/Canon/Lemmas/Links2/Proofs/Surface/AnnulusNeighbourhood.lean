/-
Embedded closed annuli of a surface have orientable neighbourhoods.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.Manifold.OrientationCover.OrientableOpen
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Surface.SmoothMulticurve
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Orientable neighbourhoods of annuli

An embedded closed annulus of a surface, orientable or not, has an orientable neighbourhood.  Its
interior is open and orientable, so the annulus lifts to the orientation double cover, whose
projection is injective near the lift.

## Main results

* `Published2.Links.Surface.isOpen_image_openAnnulus`: the interior of an embedded closed annulus
  is open.
* `Published2.Links.Surface.exists_isOrientableB_opens_annulus`: the orientable neighbourhood.
-/

open scoped Manifold ContDiff
open Set Metric Topology TopologicalSpace

noncomputable section

namespace Published2.Links.Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- The interior of an embedded closed annulus of a surface is open, by invariance of domain. -/
theorem isOpen_image_openAnnulus {f : Circle × unitInterval → F} (hf : IsEmbedding f) :
    IsOpen (f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1}) := by
  have : IsManifold (𝓡∂ 2) 1 F := .of_le (n := ∞) (by simp)
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨z, t⟩, ⟨ht0, ht1⟩, rfl⟩
  obtain ⟨s₀, rfl⟩ := Circle.exp_surjective z
  obtain ⟨b, hb⟩ : ∃ b, Real.sigmoid b = (t : ℝ) := by
    have : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm),
        lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩
    rwa [← Real.range_sigmoid] at this
  -- the plane as an open box around the point
  let j : EuclideanSpace ℝ (Fin 2) → F := fun v =>
    f (Circle.exp (s₀ + (Real.sigmoid (v 0) - 1 / 2)),
      ⟨Real.sigmoid (v 1), Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩)
  have hj : Continuous j := hf.continuous.comp (by fun_prop)
  have hji : Function.Injective j := fun v w h => by
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 (hf.injective h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h0
    have hm0 : m = 0 := by
      have h2 : |(m : ℝ) * (2 * Real.pi)| < 1 := by
        have := Real.sigmoid_pos (v 0)
        have := Real.sigmoid_lt_one (v 0)
        have := Real.sigmoid_pos (w 0)
        have := Real.sigmoid_lt_one (w 0)
        rw [abs_lt]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
      have h3 : |(m : ℝ)| < 1 := by
        have := Real.pi_gt_three
        nlinarith [abs_nonneg (m : ℝ)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [hm0] at hm
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨Real.sigmoid_strictMono.injective (by linarith [hm]),
      Real.sigmoid_strictMono.injective (congrArg Subtype.val h1)⟩)
  have hplane : ∀ v, Surface.IsPlanarAt (j v) := fun v =>
    Surface.isPlanarAt_of_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin
      (Manifold.isInteriorPoint_of_continuous_injective (I := 𝓡 2) hj hji
        BoundarylessManifold.isInteriorPoint)
  let L := Complex.orthonormalBasisOneI.repr
  have hopen := BordismPresentation.Markings.isOpen_image_of_injOn (g := j ∘ L) isOpen_univ
    (hj.comp L.continuous).continuousOn (hji.comp L.injective).injOn fun a _ => hplane (L a)
  refine Filter.mem_of_superset (hopen.mem_nhds (x := f (Circle.exp s₀, t))
    ⟨L.symm !₂[0, b], trivial, ?_⟩) ?_
  · have h0 : (!₂[0, b] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h1 : (!₂[0, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, j, h0, h1, hb,
      Real.sigmoid_zero]
    congr 2
    norm_num
  · rintro _ ⟨a, -, rfl⟩
    exact ⟨_, ⟨fun h => (Real.sigmoid_pos _).ne' (congrArg Subtype.val h),
      fun h => (Real.sigmoid_lt_one _).ne (congrArg Subtype.val h)⟩, rfl⟩

omit [T2Space F] in
/-- The interior of an embedded closed annulus of a surface is orientable. -/
theorem isOrientableB_openAnnulus {f : Circle × unitInterval → F} (hf : IsEmbedding f)
    {U : Opens F} (hU : (U : Set F) ⊆ range f) : Manifold.IsOrientableB (𝓡∂ 2) U := by
  have : IsManifold (𝓡∂ 2) 1 F := .of_le (n := ∞) (by simp)
  let r : U → Circle × unitInterval := fun u => hf.toHomeomorph.symm ⟨u, hU u.2⟩
  have hr : Continuous r :=
    hf.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hri : Function.Injective r := fun u v h =>
    Subtype.ext (Subtype.mk.inj (hf.toHomeomorph.symm.injective h))
  let L := Complex.orthonormalBasisOneI.repr
  refine .of_continuous_injective (I' := 𝓡 2)
    (f := fun u => L ((1 + ((r u).2 : ℝ) : ℂ) * (r u).1)) (by fun_prop) (fun u v h => hri ?_)
    ⟨Manifold.Orientation.ofModel (𝓡 2) (Module.finBasis ℝ _).orientation⟩
  have h1 := L.injective h
  have hn : ∀ p : Circle × unitInterval, ‖(1 + (p.2 : ℝ) : ℂ) * p.1‖ = 1 + p.2 := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one]
    have : (1 + (p.2 : ℝ) : ℂ) = ((1 + p.2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith [p.2.2.1])]
  have h2 : (r u).2 = (r v).2 := Subtype.ext (by
    have := (hn (r u)).symm.trans ((congrArg norm h1).trans (hn (r v)))
    linarith)
  refine Prod.ext (Circle.ext ?_) h2
  rw [h2] at h1
  refine mul_left_cancel₀ (fun h0 => ?_) h1
  have h3 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at h3
  linarith [(r v).2.2.1]

open Manifold.TwistedIBundle in
/-- An embedded closed annulus of a surface, orientable or not, has an orientable neighbourhood:
it lifts to the orientation double cover, since its interior is orientable, and the projection of
the cover is injective near the lift. -/
theorem exists_isOrientableB_opens_annulus {f : Circle × unitInterval → F} (hf : IsEmbedding f) :
    ∃ U : Opens F, range f ⊆ U ∧ Manifold.IsOrientableB (𝓡∂ 2) U := by
  have : IsManifold (𝓡∂ 2) 1 F := .of_le (n := ∞) (by simp)
  have hp := Cover.isCoveringMap_proj (I := 𝓡∂ 2) (S := F)
  -- the strip over the annulus and its lift
  let c : ℝ × ℝ → Circle × unitInterval := fun q =>
    (Circle.exp (2 * Real.pi * q.1), projIcc 0 1 zero_le_one q.2)
  have hc : Continuous c := by fun_prop
  obtain ⟨ξ, hξ⟩ := Cover.surjective_proj (I := 𝓡∂ 2) (f (c (0, 1 / 2)))
  obtain ⟨g, ⟨-, hg⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun q => f (c q), hf.continuous.comp hc⟩ (0, 1 / 2) ξ hξ
  have hgp : ∀ q, Cover.proj (g q) = f (c q) := fun q => congrFun hg q
  have hcp : ∀ s t, c (s + 1, t) = c (s, t) := fun s t => by
    simp only [c, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  -- the lift is periodic, since the interior of the annulus is orientable
  have hper : ∀ s t, g (s + 1, t) = g (s, t) := by
    have key : g (0 + 1, 1 / 2) = g (0, 1 / 2) := by
      refine (Cover.eq_or_eq_deck_of_proj_eq (by rw [hgp, hgp, hcp])).resolve_right fun h => ?_
      have hW : IsPreconnected (g '' (univ ×ˢ Ioo (0 : ℝ) 1)) :=
        (isPreconnected_univ.prod isPreconnected_Ioo).image _ g.continuous.continuousOn
      have hd := Cover.disjoint_image_deck_of_isPreconnected ⟨_, isOpen_image_openAnnulus hf⟩
        (isOrientableB_openAnnulus hf (image_subset_range _ _)) hW (by
          rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
          have hq' : (c q).2 = ⟨q.2, hq.1.le, hq.2.le⟩ := projIcc_of_mem zero_le_one _
          exact ⟨c q, ⟨fun h0 => hq.1.ne (congrArg Subtype.val (h0.symm.trans hq')),
            fun h1 => hq.2.ne (congrArg Subtype.val (hq'.symm.trans h1))⟩, (hgp q).symm⟩)
      exact disjoint_left.1 hd ⟨(0 + 1, 1 / 2), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩
        ⟨_, ⟨(0, 1 / 2), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩, h.symm⟩
    exact fun s t => congrFun (hp.eq_of_comp_eq (g₁ := fun q => g (q.1 + 1, q.2)) (g₂ := g)
      (by fun_prop) g.continuous (funext fun q => by simp [hgp, hcp]) (0, 1 / 2) key) (s, t)
  -- the projection is injective on the lift of the annulus, hence near it
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 with hK
  have hinj : InjOn (Cover.proj (I := 𝓡∂ 2) (S := F)) (g '' K) := by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
    rw [hgp, hgp] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.injective h)
    have h3 : q.2 = q'.2 := by
      have := (projIcc_of_mem zero_le_one hq.2).symm.trans
        (h2.trans (projIcc_of_mem zero_le_one hq'.2))
      exact congrArg Subtype.val this
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have h4 : q.1 = q'.1 + m * 1 := by
      have := Real.two_pi_pos.ne'
      field_simp at hm
      linarith
    have h5 : Function.Periodic (fun s => g (s, q'.2)) 1 := fun s => hper s _
    rw [show q = (q'.1 + m * 1, q'.2) from Prod.ext h4 h3]
    exact h5.int_mul m q'.1
  obtain ⟨O, hO, hKO, hOi⟩ := hinj.exists_isOpen_superset
    ((isCompact_Icc.prod isCompact_Icc).image g.continuous)
    (fun _ _ => Cover.continuous_proj.continuousAt) fun ζ _ => by
      obtain ⟨e, he, hep⟩ := hp.isLocalHomeomorph ζ
      exact ⟨e.source, e.open_source.mem_nhds he, hep ▸ e.injOn⟩
  have he : IsOpenEmbedding fun ζ : O => Cover.proj (ζ : Cover (𝓡∂ 2) F) :=
    (hp.isLocalHomeomorph.comp hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      |>.isOpenEmbedding_of_injective (injOn_iff_injective.1 hOi)
  refine ⟨⟨_, he.isOpen_range⟩, ?_, .of_continuous_injective (I' := 𝓡∂ 2)
    (f := fun u => (he.toHomeomorph.symm u : Cover (𝓡∂ 2) F)) ?_ ?_ ⟨Cover.orientation⟩⟩
  · rintro _ ⟨⟨z, t⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    obtain ⟨s, hs, has⟩ : ∃ s ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * s) = Circle.exp a := by
      refine ⟨Int.fract (a / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        Circle.exp_eq_exp.2 ⟨-⌊a / (2 * Real.pi)⌋, ?_⟩⟩
      have := Real.two_pi_pos.ne'
      rw [Int.fract]
      push_cast
      field_simp
      ring
    have hq : ((s, (t : ℝ)) : ℝ × ℝ) ∈ K := ⟨hs, t.2⟩
    refine ⟨⟨g (s, t), hKO (mem_image_of_mem g hq)⟩, (hgp _).trans ?_⟩
    exact congrArg f (Prod.ext has (projIcc_val zero_le_one t))
  · exact continuous_subtype_val.comp he.toHomeomorph.symm.continuous
  · exact Subtype.val_injective.comp he.toHomeomorph.symm.injective

end Published2.Links.Surface
