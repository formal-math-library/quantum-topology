/-
The surface of a link cobordism as an embedded bordism from the circle to the circle.
-/
import Canon.Bordism.Circle
import Canon.Lemmas.Bordism.CollaredEmbedding
import Canon.Lemmas.Bordism.CollarSlabChart
import Canon.Lemmas.Knot.Cobordism.ChartOrientation
import Canon.Lemmas.Knot.Cobordism.SurfaceAtlas
import Canon.Lemmas.Knot.SpanBordism
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.TypeOrientable

/-!
# The surface of a link cobordism as a bordism

The surface of a cobordism between two knots of `ℝ³`, when it is a connected orientable surface
with two boundary circles, is the carrier of a bordism from the circle to the circle embedded in
`ℝ³ × ℝ` with collared height.  The orientation is the one that the coordinates in positive
parametrizations reverse: with the convention that (velocity of the knot, upward vector) is a
positive frame at both ends, it makes the collar at the bottom preserve and the collar at the top
reverse the orientation.

## Main results

* `Knot.preserves_endCollar`: the orientation along a cylindrical end.
* `Knot.LinkCobordism.exists_bordism`: the bordism, whose height is a Morse function if the
  height of the cobordism has nondegenerate critical points.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold PlanarDomain

noncomputable section

namespace Knot

variable {C F : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {co : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **The orientation along a cylindrical end.**  Let `o` be an orientation of a surface which
all coordinates in positive parametrizations reverse.  A collar which, near the edge, runs over
the cylinder over a link, in the direction of the link and upwards, preserves it; one which runs
downwards reverses it. -/
theorem preserves_endCollar (hFC : F ⊆ C)
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3) × ℝ))
    {o : Manifold.Orientation (𝓡∂ 2) F}
    (ho : ∀ (V : Set (ℝ × ℝ)) (χ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      IsPositiveChart C co V χ → ∀ (g : F → ℂ) (x : F),
        MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g x → Complex.equivRealProdCLM (g x) ∈ V →
        (∀ᶠ y : F in 𝓝 x,
          (y.1 : EuclideanSpace ℝ (Fin 3) × ℝ) = χ (Complex.equivRealProdCLM (g y))) →
        o.PreservesAt (-planeOrientation) g x)
    {l : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {J : Set ℝ}
    (hJ : IsOpen J) (hcol : IsCollarOn C co J l) {e σ δ : ℝ} (hδ : 0 < δ)
    (hJδ : ∀ s, 0 < s → s < δ → e + σ * s ∈ J)
    {c : EuclideanHalfSpace 1 × Circle → F}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c)
    (hval : ∀ (a : EuclideanHalfSpace 1) (θ : ℝ), halfLineCoord a ≤ δ →
      (c (a, Circle.exp θ)).1 = (l 0 θ, e + σ * halfLineCoord a)) :
    (σ = 1 → (BordismB.halfLine.prod BordismB.circle.orientation).Preserves o c) ∧
      (σ = -1 → (BordismB.halfLine.prod BordismB.circle.orientation).Reverses o c) := by
  -- a point near the edge
  set z₁ : ℂ := ((1 - δ / 2 : ℝ) : ℂ) with hz₁
  have hz₁re : z₁.re < 1 := by
    rw [hz₁, Complex.ofReal_re]
    linarith
  set A : ℂ → EuclideanHalfSpace 1 × Circle :=
    fun z => (halfLineMk (1 - z.re), Circle.exp z.im) with hA
  have hnear : ∀ᶠ z : ℂ in 𝓝 z₁,
      0 < 1 - z.re ∧ 1 - z.re < δ ∧ |z.im| < Real.pi := by
    have h : IsOpen {z : ℂ | 0 < 1 - z.re ∧ 1 - z.re < δ ∧ |z.im| < Real.pi} :=
      (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) continuous_const (by fun_prop)).inter
        ((isOpen_lt (f := fun z : ℂ => 1 - z.re) (by fun_prop) continuous_const).inter
          (isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const))
    refine h.mem_nhds ⟨?_, ?_, ?_⟩ <;> simp [hz₁, Real.pi_pos] <;> linarith
  have hcA : ∀ᶠ z : ℂ in 𝓝 z₁,
      (c (A z)).1 = (l 0 z.im, e + σ * (1 - z.re)) ∧ e + σ * (1 - z.re) ∈ J ∧
        |z.im| < Real.pi := by
    filter_upwards [hnear] with z hz
    have h0 : halfLineCoord (halfLineMk (1 - z.re)) = 1 - z.re :=
      halfLineCoord_mk_of_nonneg hz.1.le
    refine ⟨?_, hJδ _ hz.1 hz.2.1, hz.2.2⟩
    rw [hA, hval _ _ (by rw [h0]; exact hz.2.1.le), h0]
  -- the parametrization by the cylinder
  set V : Set (ℝ × ℝ) := Ioo (0 - Real.pi) (0 + Real.pi) ×ˢ J with hV
  set χ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (l 0 q.1, q.2) with hχ
  have hch : IsPositiveChart C co V χ := by
    refine (isPositiveChart_cylinderMap l co 0 hJ 0 le_rfl fun τ hτ s => ?_).of_inter_eq
      (U₀ := {p | p.2 ∈ J}) (hJ.preimage continuous_snd) ?_ (fun q hq => hq.2) (fun _ _ => rfl)
    · rw [(hcol τ hτ).2 0 s]
      exact wedge_collarCoframe_pos (l.deriv_ne_zero 0 s)
    · ext q
      constructor
      · rintro ⟨hq1, hq2⟩
        exact ⟨((hcol q.2 hq2).1 q.1).2 hq1, hq2⟩
      · rintro ⟨hq1, hq2⟩
        exact ⟨((hcol q.2 hq2).1 q.1).1 hq1, hq2⟩
  have hmem : ∀ z : ℂ, e + σ * (1 - z.re) ∈ J → |z.im| < Real.pi →
      (z.im, e + σ * (1 - z.re)) ∈ V := fun z h1 h2 => by
    have h := abs_lt.1 h2
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h1⟩
  obtain ⟨hx₁, hJ₁, him₁⟩ := hcA.self_of_nhds
  obtain ⟨g, hg⟩ := hch.exists_coordinate hFC hι (x := c (A z₁))
    ⟨_, hmem _ hJ₁ him₁, hx₁.symm⟩
  have hAd : MDifferentiableAt 𝓘(ℝ, ℂ) ((𝓡∂ 1).prod (𝓡 1)) A z₁ :=
    (BordismB.isLocalDiffeomorphAt_halfLineMk_circleExp hz₁re).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (A z₁) :=
    (hc (A z₁)).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g (c (A z₁)) :=
    hg.self_of_nhds.1.mdifferentiableAt (by simp)
  have hgo : o.PreservesAt (-planeOrientation) g (c (A z₁)) :=
    ho V χ hch g _ hgd hg.self_of_nhds.2.1 (hg.mono fun y hy => hy.2.2)
  -- the coordinate along the collar
  have hΨ : (fun z : ℂ => g (c (A z))) =ᶠ[𝓝 z₁]
      fun z => Complex.equivRealProdCLM.symm (z.im, e + σ * (1 - z.re)) := by
    filter_upwards [hcA, (hcd.continuousAt.comp hAd.continuousAt).eventually hg] with z hz hgz
    apply Complex.equivRealProdCLM.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hch.injOn hgz.2.1 (hmem z hz.2.1 hz.2.2) (hgz.2.2.symm.trans hz.1)
  set M : ℂ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    (Complex.imCLM.prod (-(σ • Complex.reCLM))) with hM
  have hdΨ : fderiv ℝ (fun z : ℂ => g (c (A z))) z₁ = M := by
    rw [hΨ.fderiv_eq]
    refine ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp z₁
      (Complex.imCLM.hasFDerivAt.prodMk ?_)).fderiv
    have h := ((Complex.reCLM.hasFDerivAt (x := z₁)).const_sub 1).const_mul σ
    refine (h.const_add e).congr_fderiv ?_
    exact smul_neg σ Complex.reCLM
  have hdet : LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) = σ := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hM, Complex.equivRealProdCLM_symm_apply]
  have hΨd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (c ∘ A) z₁ := hcd.comp z₁ hAd
  have hAo := BordismB.preservesAt_neg_halfLineMk_circleExp hz₁re
  have hloc : ∀ p ∈ (univ : Set (EuclideanHalfSpace 1 × Circle)),
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c p := fun p _ => hc p
  have hpl : ∀ {o' : Manifold.Orientation (𝓡∂ 2) F},
      planeOrientation.PreservesAt o' (c ∘ A) z₁ →
        ∀ p, (-(BordismB.halfLine.prod BordismB.circle.orientation)).PreservesAt o' c p := by
    intro o' h p
    exact (Orientation.PreservesAt.of_comp_right (M' := EuclideanHalfSpace 1 × Circle) hAo h hcd
      hAd).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ_halfLine_prod_circle hloc (mem_univ _) (mem_univ p)
  constructor <;> intro hσ1
  · have hpres : planeOrientation.PreservesAt planeOrientation (g ∘ (c ∘ A)) z₁ :=
      (exists_linearEquiv_mfderiv_map_eq_iff _ z₁ complexOrientation complexOrientation).2
        (Or.inl ⟨by rw [show fderiv ℝ (g ∘ (c ∘ A)) z₁ = M from hdΨ, hdet, hσ1]; exact one_pos,
          rfl⟩)
    have hgo' : (-o).PreservesAt planeOrientation g (c (A z₁)) := by
      have h := hgo.neg
      rwa [Manifold.Orientation.neg_neg] at h
    intro p
    exact Manifold.Orientation.preservesAt_neg_neg_iff.1
      (hpl (Orientation.PreservesAt.of_comp_left hgo' hpres hgd hΨd) p)
  · have hpres : planeOrientation.PreservesAt (-planeOrientation) (g ∘ (c ∘ A)) z₁ :=
      (exists_linearEquiv_mfderiv_map_eq_iff _ z₁ complexOrientation (-complexOrientation)).2
        (Or.inr ⟨by
          rw [show fderiv ℝ (g ∘ (c ∘ A)) z₁ = M from hdΨ, hdet, hσ1]
          exact neg_one_lt_zero, rfl⟩)
    intro p
    have h := hpl (Orientation.PreservesAt.of_comp_left hgo hpres hgd hΨd) p
    have h' := h.neg
    rwa [Manifold.Orientation.neg_neg] at h'

namespace LinkCobordism

variable {k₀ k₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The surface of a cobordism between two knots as a bordism.**  If the surface of the
cobordism is a connected orientable surface with two boundary circles, it is the carrier of a
bordism from the circle to the circle for which the inclusion in `ℝ³ × ℝ` is an embedding with
collared height between `0` and `1`, whose collars run, near the edge, over the cylinders over
the knots in their directions.  If the height of the cobordism has nondegenerate critical points
only, it is a Morse function on this bordism. -/
theorem exists_bordism (S : LinkCobordism k₀ k₁) {g : ℕ}
    (hg : Surface.IsOfType S.surface g 2 0) :
    ∃ (W : BordismB BordismB.circle BordismB.circle) (e : W.carrier ≃ₜ S.surface) (δ : ℝ),
      0 < δ ∧
      W.IsCollaredEmbedding (fun x => (e x : EuclideanSpace ℝ (Fin 3) × ℝ)) 0 1 ∧
      (∀ (a : EuclideanHalfSpace 1) (θ : ℝ), halfLineCoord a ≤ δ →
        (e (W.inCollar (a, Circle.exp θ)) : EuclideanSpace ℝ (Fin 3) × ℝ) =
          (k₀ 0 θ, halfLineCoord a)) ∧
      (∀ (a : EuclideanHalfSpace 1) (θ : ℝ), halfLineCoord a ≤ δ →
        (e (W.outCollar (a, Circle.exp θ)) : EuclideanSpace ℝ (Fin 3) × ℝ) =
          (k₁ 0 θ, 1 - halfLineCoord a)) ∧
      ((∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
          fderiv ℝ (fun r => (φ r).2) q = 0 →
            Function.Injective (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q)) →
        BordismB.IsMorseOn W (fun x => (e x : EuclideanSpace ℝ (Fin 3) × ℝ).2) 0 1) := by
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := S.exists_chartedSpace
  let _ := cs
  have _ := hm
  have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
  have : ConnectedSpace S.surface := hg.connectedSpace
  have hι := hsd.contMDiff
  have hFC : S.surface ⊆ S.carrier := inter_subset_left
  obtain ⟨o, ho⟩ := exists_orientation_of_positiveChart (F := S.surface) hFC hι hinj
    hg.isOrientable fun x => by
      obtain ⟨V, χ, h1, h2⟩ := S.exists_chart' x.1 x.2.1
      exact ⟨V, χ, h1, h2⟩
  obtain ⟨ε, hε, hε2, hb₀, hb₁⟩ := S.exists_end_bands
  obtain ⟨η₀, hη₀, hcol₀⟩ := S.bottom'
  obtain ⟨η₁, hη₁, hcol₁⟩ := S.top'
  obtain ⟨c₀, hc₀, hc₀i, hc₀r, hc₀v, hc₀e⟩ :=
    exists_cylinderEndCollar hsd (one_mul (1 : ℝ)) hε hb₀
  obtain ⟨c₁, hc₁, hc₁i, hc₁r, hc₁v, hc₁e⟩ :=
    exists_cylinderEndCollar hsd (σ := -1) (by norm_num) hε hb₁
  set δ : ℝ := min (ε / 4) (min η₀ η₁) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min hη₀ hη₁)
  have hv₀ : ∀ (a : EuclideanHalfSpace 1) (θ : ℝ), halfLineCoord a ≤ δ →
      (c₀ (a, Circle.exp θ)).1 = (k₀ 0 θ, halfLineCoord a) := fun a θ ha => by
    rw [hc₀v a θ (ha.trans (min_le_left _ _)), zero_add, one_mul]
  have hv₁ : ∀ (a : EuclideanHalfSpace 1) (θ : ℝ), halfLineCoord a ≤ δ →
      (c₁ (a, Circle.exp θ)).1 = (k₁ 0 θ, 1 - halfLineCoord a) := fun a θ ha => by
    rw [hc₁v a θ (ha.trans (min_le_left _ _)), neg_one_mul, ← sub_eq_add_neg]
  have hpres : (BordismB.halfLine.prod BordismB.circle.orientation).Preserves o c₀ :=
    (preserves_endCollar hFC hι ho isOpen_Iio hcol₀ (e := 0) (σ := 1) hδ0 (fun s _ hs => by
        show 0 + 1 * s < η₀
        linarith [(min_le_right (ε / 4) (min η₀ η₁)).trans (min_le_left η₀ η₁)])
      hc₀ fun a θ ha => by rw [hv₀ a θ ha, zero_add, one_mul]).1 rfl
  have hrev : (BordismB.halfLine.prod BordismB.circle.orientation).Reverses o c₁ :=
    (preserves_endCollar hFC hι ho isOpen_Ioi hcol₁ (e := 1) (σ := -1) hδ0 (fun s _ hs => by
        show 1 - η₁ < 1 + -1 * s
        linarith [(min_le_right (ε / 4) (min η₀ η₁)).trans (min_le_right η₀ η₁)])
      hc₁ fun a θ ha => by rw [hv₁ a θ ha, neg_one_mul, ← sub_eq_add_neg]).2 rfl
  have hedge : (𝓡∂ 2).boundary S.surface =
      c₀ '' {p | p.1.1 0 = 0} ∪ c₁ '' {p | p.1.1 0 = 0} := by
    rw [hbd, hc₀e, hc₁e]
    rfl
  let W : BordismB BordismB.circle BordismB.circle :=
    { carrier := S.surface
      orientation := o
      inCollar := c₀
      outCollar := c₁
      isLocalDiffeomorph_inCollar := hc₀
      injective_inCollar := hc₀i
      preserves_inCollar := hpres
      isLocalDiffeomorph_outCollar := hc₁
      injective_outCollar := hc₁i
      reverses_outCollar := hrev
      disjoint_range := Set.disjoint_left.2 fun x h0 h1 => by
        obtain ⟨p, rfl⟩ := h0
        obtain ⟨p', hp'⟩ := h1
        have hr0 := abs_lt.1 (hc₀r p)
        have hr1 := abs_lt.1 (hc₁r p')
        rw [hp'] at hr1
        linarith [hr0.2, hr1.1]
      boundary_eq := hedge }
  have hheight₀ : ∀ p : EuclideanHalfSpace 1 × Circle, p.1.1 0 < δ → (c₀ p).1.2 = 0 + p.1.1 0 := by
    rintro ⟨a, w⟩ hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    rw [hv₀ a θ (le_of_lt hp), zero_add]
    rfl
  have hheight₁ : ∀ p : EuclideanHalfSpace 1 × Circle, p.1.1 0 < δ → (c₁ p).1.2 = 1 - p.1.1 0 := by
    rintro ⟨a, w⟩ hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    rw [hv₁ a θ (le_of_lt hp)]
    rfl
  have hint : ∀ x : S.surface, x ∉ (𝓡∂ 2).boundary S.surface →
      (x : EuclideanSpace ℝ (Fin 3) × ℝ).2 ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    rw [hbd] at hx
    exact ⟨lt_of_le_of_ne x.2.2.1 fun h => hx (Or.inl h.symm),
      lt_of_le_of_ne x.2.2.2 fun h => hx (Or.inr h)⟩
  have hW : W.IsCollaredEmbedding
      (fun x => (x : EuclideanSpace ℝ (Fin 3) × ℝ)) 0 1 :=
    ⟨hι, Subtype.val_injective, hinj, zero_lt_one, ⟨δ, hδ0, hheight₀⟩, ⟨δ, hδ0, hheight₁⟩, hint⟩
  refine ⟨W, Homeomorph.refl _, δ, hδ0, hW, hv₀, hv₁, fun hnd => hW.isMorseOn fun x hx => ?_⟩
  -- critical points are interior
  have hxb : x ∉ (𝓡∂ 2).boundary S.surface := by
    rw [hedge]
    rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have hp0 : p.1.1 0 = 0 := hp
      refine not_isCriticalPoint_of_comp_eventuallyEq (a := (0 : ℝ)) (σ := 1) one_ne_zero
        ((hc₀ p).mdifferentiableAt (by simp)) ?_ hx
      filter_upwards [((isOpen_lt (f := fun q : EuclideanHalfSpace 1 × Circle => halfLineCoord q.1)
        (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
          (show halfLineCoord p.1 < δ from hp0.trans_lt hδ0))] with q hq
      show (c₀ q).1.2 = 0 + 1 * halfLineCoord q.1
      rw [one_mul]
      exact hheight₀ q hq
    · have hp0 : p.1.1 0 = 0 := hp
      refine not_isCriticalPoint_of_comp_eventuallyEq (a := (1 : ℝ)) (σ := -1) (by norm_num)
        ((hc₁ p).mdifferentiableAt (by simp)) ?_ hx
      filter_upwards [((isOpen_lt (f := fun q : EuclideanHalfSpace 1 × Circle => halfLineCoord q.1)
        (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
          (show halfLineCoord p.1 < δ from hp0.trans_lt hδ0))] with q hq
      show (c₁ q).1.2 = 1 + -1 * halfLineCoord q.1
      rw [neg_one_mul, ← sub_eq_add_neg]
      exact hheight₁ q hq
  have hxi : (𝓡∂ 2).IsInteriorPoint x :=
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right hxb
  -- the coordinate in a parametrization
  obtain ⟨V, χ, hχ, hxV⟩ := S.exists_chart' x.1 x.2.1
  obtain ⟨w, hw⟩ := hχ.exists_coordinate (F := S.surface) hFC hι hxV
  obtain ⟨hws, hwV, -⟩ := hw.self_of_nhds
  have hwd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) w x := hws.mdifferentiableAt (by simp)
  have hbij := (ho V χ hχ w x hwd hwV (hw.mono fun y hy => hy.2.2)).bijective_mfderiv
  let ι : S.surface → ℝ × ℝ := fun y => Complex.equivRealProdCLM (w y)
  have hιd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Complex.equivRealProdCLM (w x) :=
    Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  have hιbij : Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ι x) := by
    rw [show ι = Complex.equivRealProdCLM ∘ w from rfl, mfderiv_comp x hιd hwd,
      mfderiv_eq_fderiv, Complex.equivRealProdCLM.fderiv]
    exact Complex.equivRealProdCLM.bijective.comp hbij
  have hιsurf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) 2 ι x :=
    (Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffAt.comp x hws).of_le (by decide)
  have hgC : ContDiffAt ℝ 2 (fun r => (χ r).2) (ι x) :=
    ((hχ.contDiffOn.contDiffAt (hχ.isOpen.mem_nhds hwV)).snd).of_le (by decide)
  have heq : (fun y : S.surface => (y : EuclideanSpace ℝ (Fin 3) × ℝ).2) =ᶠ[𝓝 x]
      (fun r => (χ r).2) ∘ ι := hw.mono fun y hy => congrArg Prod.snd hy.2.2
  have hd0 : fderiv ℝ (fun r => (χ r).2) (ι x) = 0 := by
    refine (isCriticalPoint_comp_iff (I := 𝓡∂ 2) (hιsurf.mdifferentiableAt (by decide)) hιbij.2
      (hgC.differentiableAt (by decide))).1 ?_
    exact ⟨hx.1.congr_of_eventuallyEq heq.symm, (heq.mfderiv_eq).symm.trans hx.2⟩
  have hinj₂ := hnd V χ hχ (ι x) hwV hd0
  refine isNondegenerateCriticalPoint_of_eventuallyEq_comp hxi hιsurf hιbij hgC hd0
    (fun v hv => ?_) heq
  by_contra hcon
  refine hv (hinj₂ ?_)
  rw [map_zero]
  exact ContinuousLinearMap.ext fun u => not_not.1 fun h => hcon ⟨u, h⟩

end LinkCobordism

end Knot
