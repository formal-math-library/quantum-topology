/-
Transitions of bordered fields under maps, disjoint unions, reversal and cuts.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Transition
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush

/-!
# Transitions under maps of bordered fields

Classifying maps and indices of bordered fields correspond under maps, disjoint unions, reversal
of the orientation and cuts by their classifying maps, the images of the cycles of the surfaces
and the images of the cycles of the circles under the sections. Transitions between corresponding
points have the same values, so the generators of the lines have constant ratios.

## Main results

* `ChernSimons.UniversalData.IsImage.exists_isTransition`
* `ChernSimons.UniversalData.IsJoin.exists_isTransition`
* `ChernSimons.UniversalData.IsTransition.neg`
* `ChernSimons.UniversalData.IsGlued.exists_isTransition`
-/

open Bundle MulOpposite Manifold Manifold.SmoothSimplex Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

namespace UniversalData

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  (β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ))

/-- Points of two bordered fields that correspond under a map of the fields. -/
def IsImage {W' W : BorderedField I G} (h : W'.Hom W) (a' : D.Point W') (a : D.Point W) : Prop :=
  a'.1.1 = a.1.1 ∘ h.map ∧
    a.2.surface.chain = pushChain h.contMDiff_base 2 a'.2.surface.chain ∧
    pushChain W.contMDiff_boundarySection 1 a.2.boundary.chain =
      pushChain (h.mem_connectionMaps.1.comp W'.contMDiff_boundarySection) 1 a'.2.boundary.chain

/-- Points of three bordered fields that correspond under two maps into the third. -/
def IsJoin {W₁ W₂ W : BorderedField I G} (h₁ : W₁.Hom W) (h₂ : W₂.Hom W) (a₁ : D.Point W₁)
    (a₂ : D.Point W₂) (a : D.Point W) : Prop :=
  a₁.1.1 = a.1.1 ∘ h₁.map ∧ a₂.1.1 = a.1.1 ∘ h₂.map ∧
    a.2.surface.chain = pushChain h₁.contMDiff_base 2 a₁.2.surface.chain +
      pushChain h₂.contMDiff_base 2 a₂.2.surface.chain ∧
    pushChain W.contMDiff_boundarySection 1 a.2.boundary.chain =
      pushChain (h₁.mem_connectionMaps.1.comp W₁.contMDiff_boundarySection) 1
          a₁.2.boundary.chain +
        pushChain (h₂.mem_connectionMaps.1.comp W₂.contMDiff_boundarySection) 1
          a₂.2.boundary.chain

/-- Points of a bordered field and of a cut of it that correspond. -/
def IsGlued {W : BorderedField I G} (C : W.Cut) (a' : D.Point C.cut) (a : D.Point W) : Prop :=
  a'.1.1 = a.1.1 ∘ C.glueMap ∧
    a.2.surface.chain = pushChain C.isCutAlong.2.2.2.2.2.1.1 2 a'.2.surface.chain ∧
    pushChain W.contMDiff_boundarySection 1 a.2.boundary.chain =
      pushChain (C.glueMap_mem.1.comp C.cut.contMDiff_boundarySection) 1 a'.2.boundary.chain

/-- The point of the field with the opposite orientations. -/
def Point.neg {W : BorderedField I G} (a : D.Point W) : D.Point W.reverse :=
  (a.1, a.2.neg)

variable {D β}

/-- Transitions are negated by reversal of the orientation. -/
theorem IsTransition.neg {W : BorderedField I G} {a b : D.Point W} {x : AddCircle (1 : ℝ)}
    (h : D.IsTransition β a b x) : D.IsTransition β (Point.neg D a) (Point.neg D b) (-x) := by
  obtain ⟨K, k, hK, hk, w, v, h0, h1, hkK, hw, hv, rfl⟩ := h
  refine ⟨K, k, hK, hk, -w, -v, h0, h1, hkK, ?_, ?_, ?_⟩
  · show chainBoundary 2 (-w) + pushChain W.contMDiff_incl 2 (-v) =
      -b.2.surface.chain - -a.2.surface.chain
    rw [map_neg, map_neg, ← neg_add, hw]
    abel
  · show chainBoundary 1 (-v) = -b.2.boundary.chain - -a.2.boundary.chain
    rw [map_neg, hv]
    abel
  · show _ = D.value β hK.1 hk (-a.2.surface.chain)
      (pushChain W.contMDiff_boundarySection 1 (-a.2.boundary.chain)) (-w)
      (pushChain W.contMDiff_boundarySection 2 (-v))
    rw [map_neg, map_neg, value_neg]

/-- A transition of a field restricts along a map of bundles: its value at the images of chains
is that of a transition of the source. -/
theorem isTransition_restrict {W' W : BorderedField I G} {φ : W'.carrier → W.carrier}
    (hφ : ContMDiff W'.IY W.IY ∞ φ) {ψ : W'.bundle.E → W.bundle.E}
    (hψ : ψ ∈ PrincipalBundle.connectionMaps W.connection W'.connection)
    (hproj : ∀ q, W.bundle.proj (ψ q) = φ (W'.bundle.proj q)) {a b : D.Point W}
    {a' b' : D.Point W'} (ha : a'.1.1 = a.1.1 ∘ ψ) (hb : b'.1.1 = b.1.1 ∘ ψ)
    {K : ℝ × W.bundle.E → D.bundle.E} {k : ℝ × W.carrier → D.B}
    (hK : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection W.connection K)
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod W.IY) D.IB ∞ k) (h0 : ∀ q, K (0, q) = a.1.1 q)
    (h1 : ∀ q, K (1, q) = b.1.1 q) (hkK : ∀ t q, k (t, W.bundle.proj q) = D.bundle.proj (K (t, q)))
    {w : SmoothSimplex W'.IY W'.carrier 3 →₀ ℤ}
    {v : SmoothSimplex (𝓡 1) W'.circles.carrier 2 →₀ ℤ}
    (hw : chainBoundary 2 w + pushChain W'.contMDiff_incl 2 v =
      b'.2.surface.chain - a'.2.surface.chain)
    (hv : chainBoundary 1 v = b'.2.boundary.chain - a'.2.boundary.chain) :
    D.IsTransition β a' b' (D.value β hK.1 hk (pushChain hφ 2 a'.2.surface.chain)
      (pushChain (hψ.1.comp W'.contMDiff_boundarySection) 1 a'.2.boundary.chain)
      (pushChain hφ 3 w) (pushChain (hψ.1.comp W'.contMDiff_boundarySection) 2 v)) := by
  refine ⟨fun z => K (z.1, ψ z.2), fun z => k (z.1, φ z.2),
    PrincipalBundle.PullsBackToProd.comp_bundleMap hK hψ.1 hψ.2.1 hψ.2.2,
    hk.comp (contMDiff_id.prodMap hφ), w, v, fun q => ?_, fun q => ?_, fun t q => ?_, hw, hv, ?_⟩
  · rw [ha]; exact h0 _
  · rw [hb]; exact h1 _
  · show k (t, φ (W'.bundle.proj q)) = _
    rw [← hproj, hkK]
  · rw [← pushChain_pushChain W'.contMDiff_boundarySection hψ.1,
      ← pushChain_pushChain W'.contMDiff_boundarySection hψ.1]
    exact (value_comp hφ hψ.1 hK.1 hk _ _ _ _).symm

/-- Corresponding points under a map are joined by transitions of the same value. -/
theorem IsImage.exists_isTransition {W' W : BorderedField I G} {h : W'.Hom W} {a b : D.Point W}
    {a' b' : D.Point W'} (ha : D.IsImage h a' a) (hb : D.IsImage h b' b) :
    ∃ x, D.IsTransition β a b x ∧ D.IsTransition β a' b' x := by
  have := W.secondCountableTopology_carrier
  obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ :=
    (D.bordered_exists_path W.finrank_eq.le W.isConnection).2 a.1 b.1
  obtain ⟨w, v, hw, hv⟩ := W'.exists_relation a'.2 b'.2
  obtain ⟨κ, hκ, -, hκi, hκs, -⟩ := h.exists_circleMap
  have hs : ∀ (n : ℕ) (c : SmoothSimplex (𝓡 1) W'.circles.carrier n →₀ ℤ),
      pushChain W.contMDiff_boundarySection n (pushChain hκ n c) =
        pushChain (h.mem_connectionMaps.1.comp W'.contMDiff_boundarySection) n c := fun n c => by
    rw [pushChain_pushChain]
    exact pushChain_congr _ _ (fun x => (congrFun hκs x).symm) n c
  refine ⟨_, ⟨K, k, hK, hk, pushChain h.contMDiff_base 3 w, pushChain hκ 2 v, h0, h1, hkK, ?_, ?_,
    ?_⟩, isTransition_restrict h.contMDiff_base h.mem_connectionMaps h.proj_map ha.1 hb.1 hK hk
      h0 h1 hkK hw hv⟩
  · rw [ha.2.1, hb.2.1, ← map_sub, ← hw, map_add, chainBoundary_pushChain, pushChain_pushChain,
      pushChain_pushChain]
    exact congrArg _ (pushChain_congr _ _ (congrFun hκi) 2 v)
  · refine pushChain_injective W.contMDiff_boundarySection W.boundarySection_injective 1 ?_
    rw [← chainBoundary_pushChain, hs, chainBoundary_pushChain, hv, map_sub, map_sub, ha.2.2,
      hb.2.2]
  · rw [ha.2.1, ha.2.2, hs]

/-- Corresponding points under two maps are joined by transitions whose values add. -/
theorem IsJoin.exists_isTransition {W₁ W₂ W : BorderedField I G} {h₁ : W₁.Hom W} {h₂ : W₂.Hom W}
    {a b : D.Point W} {a₁ b₁ : D.Point W₁} {a₂ b₂ : D.Point W₂}
    (ha : D.IsJoin h₁ h₂ a₁ a₂ a) (hb : D.IsJoin h₁ h₂ b₁ b₂ b) :
    ∃ x₁ x₂, D.IsTransition β a b (x₁ + x₂) ∧ D.IsTransition β a₁ b₁ x₁ ∧
      D.IsTransition β a₂ b₂ x₂ := by
  have := W.secondCountableTopology_carrier
  obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ :=
    (D.bordered_exists_path W.finrank_eq.le W.isConnection).2 a.1 b.1
  obtain ⟨w₁, v₁, hw₁, hv₁⟩ := W₁.exists_relation a₁.2 b₁.2
  obtain ⟨w₂, v₂, hw₂, hv₂⟩ := W₂.exists_relation a₂.2 b₂.2
  obtain ⟨κ₁, hκ₁, -, hκi₁, hκs₁, -⟩ := h₁.exists_circleMap
  obtain ⟨κ₂, hκ₂, -, hκi₂, hκs₂, -⟩ := h₂.exists_circleMap
  have hs : ∀ {W' : BorderedField I G} (h : W'.Hom W) {κ : W'.circles.carrier → W.circles.carrier}
      (hκ : ContMDiff (𝓡 1) (𝓡 1) ∞ κ)
      (_ : h.map ∘ W'.boundarySection = W.boundarySection ∘ κ) (n : ℕ)
      (c : SmoothSimplex (𝓡 1) W'.circles.carrier n →₀ ℤ),
      pushChain W.contMDiff_boundarySection n (pushChain hκ n c) =
        pushChain (h.mem_connectionMaps.1.comp W'.contMDiff_boundarySection) n c :=
    fun h κ hκ hκs n c => by
      rw [pushChain_pushChain]
      exact pushChain_congr _ _ (fun x => (congrFun hκs x).symm) n c
  refine ⟨_, _, ⟨K, k, hK, hk, pushChain h₁.contMDiff_base 3 w₁ + pushChain h₂.contMDiff_base 3 w₂,
      pushChain hκ₁ 2 v₁ + pushChain hκ₂ 2 v₂, h0, h1, hkK, ?_, ?_, ?_⟩,
    isTransition_restrict h₁.contMDiff_base h₁.mem_connectionMaps h₁.proj_map ha.1 hb.1 hK hk
      h0 h1 hkK hw₁ hv₁,
    isTransition_restrict h₂.contMDiff_base h₂.mem_connectionMaps h₂.proj_map ha.2.1 hb.2.1 hK hk
      h0 h1 hkK hw₂ hv₂⟩
  · rw [ha.2.2.1, hb.2.2.1, add_sub_add_comm, ← map_sub, ← map_sub, ← hw₁, ← hw₂]
    simp only [map_add, chainBoundary_pushChain, pushChain_pushChain]
    rw [pushChain_congr _ (h₁.contMDiff_base.comp W₁.contMDiff_incl) (congrFun hκi₁) 2 v₁,
      pushChain_congr _ (h₂.contMDiff_base.comp W₂.contMDiff_incl) (congrFun hκi₂) 2 v₂]
    abel
  · refine pushChain_injective W.contMDiff_boundarySection W.boundarySection_injective 1 ?_
    rw [← chainBoundary_pushChain, map_add, hs h₁ hκ₁ hκs₁, hs h₂ hκ₂ hκs₂, map_add,
      chainBoundary_pushChain, chainBoundary_pushChain, hv₁, hv₂, map_sub, map_sub, map_sub,
      ha.2.2.2, hb.2.2.2]
    abel
  · rw [map_add, hs h₁ hκ₁ hκs₁, hs h₂ hκ₂ hκs₂, ha.2.2.1, ha.2.2.2, value_add]

/-- Corresponding points of a field and of a cut are joined by transitions of the same value. -/
theorem IsGlued.exists_isTransition (hβ : D.IsPotential β) {W : BorderedField I G} {C : W.Cut}
    {a b : D.Point W} {a' b' : D.Point C.cut} (ha : D.IsGlued C a' a) (hb : D.IsGlued C b' b) :
    ∃ x, D.IsTransition β a b x ∧ D.IsTransition β a' b' x := by
  have := W.secondCountableTopology_carrier
  obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ :=
    (D.bordered_exists_path W.finrank_eq.le W.isConnection).2 a.1 b.1
  obtain ⟨w, v, hw, hv⟩ := C.cut.exists_relation a'.2 b'.2
  obtain ⟨old, Φ, hold, hgold, hΦ, -, hso, hsp, hsm⟩ := C.exists_boundary_decomposition
  have hplus : ContMDiff (𝓡 1) (𝓡 1) ∞ C.plus :=
    BorderedField.contMDiff_circles_of_comp C.isCutAlong.2.2.1.1
  have hminus : ContMDiff (𝓡 1) (𝓡 1) ∞ C.minus :=
    BorderedField.contMDiff_circles_of_comp C.isCutAlong.2.2.2.1.1
  have he : ContMDiff (𝓡 1) W.IY ∞ C.embedding := C.isCutAlong.2.1.1
  have hglue : ContMDiff C.cut.IY W.IY ∞ C.glue := C.isCutAlong.2.2.2.2.2.1.1
  obtain ⟨v₀, v₁, v₂, rfl⟩ := exists_split₃_pushChain hΦ hold hplus hminus 2 v
  have hs : pushChain (C.glueMap_mem.1.comp C.cut.contMDiff_boundarySection) 2
      (pushChain hold 2 v₀ + pushChain hplus 2 v₁ + pushChain hminus 2 v₂) =
        pushChain W.contMDiff_boundarySection 2 v₀ +
          pushChain C.contMDiff_curveSection 2 (v₁ + v₂) := by
    rw [map_add, map_add, map_add, pushChain_pushChain, pushChain_pushChain, pushChain_pushChain,
      add_assoc]
    exact congrArg₂ (· + ·) (pushChain_congr _ _ hso 2 v₀)
      (congrArg₂ (· + ·) (pushChain_congr _ _ hsp 2 v₁) (pushChain_congr _ _ hsm 2 v₂))
  set vc := v₁ + v₂ with hvc
  set v' := pushChain hold 2 v₀ + pushChain hplus 2 v₁ + pushChain hminus 2 v₂ with hv'
  have hincl : pushChain hglue 2 (pushChain C.cut.contMDiff_incl 2 v') =
      pushChain W.contMDiff_incl 2 v₀ + pushChain he 2 vc := by
    obtain ⟨-, -, -, -, -, -, ⟨hp, hm, -, -⟩, -⟩ := C.isCutAlong
    simp only [hv', hvc, map_add, pushChain_pushChain]
    rw [add_assoc]
    exact congrArg₂ (· + ·) (pushChain_congr _ _ (congrFun hgold) 2 v₀)
      (congrArg₂ (· + ·) (pushChain_congr _ _ (congrFun hp) 2 v₁)
        (pushChain_congr _ _ (congrFun hm) 2 v₂))
  have hsplit : chainBoundary 1 v₀ = b.2.boundary.chain - a.2.boundary.chain ∧
      chainBoundary 1 vc = 0 := by
    have hinj : Injective (Sum.elim W.boundarySection C.curveSection) := by
      refine W.boundarySection_injective.sumElim (fun x y e => ?_) fun x y e => ?_
      · exact C.isCutAlong.2.1.2.1.injective (by rw [← C.proj_curveSection, e, C.proj_curveSection])
      · refine Set.disjoint_left.1 (W.IY.disjoint_interior_boundary (M := W.carrier))
          (C.isCutAlong.2.1.2.2.2 ⟨y, rfl⟩) ?_
        rw [← C.proj_curveSection, ← e, W.proj_boundarySection, ← W.range_incl]
        exact Set.mem_range_self x
    have hsum : ∀ (y : SmoothSimplex (𝓡 1) W.circles.carrier 1 →₀ ℤ)
        (z : SmoothSimplex (𝓡 1) C.curve.carrier 1 →₀ ℤ),
        pushChain (W.contMDiff_boundarySection.sumElim C.contMDiff_curveSection) 1
            (pushChain (f := Sum.inl) ContMDiff.inl 1 y +
              pushChain (f := Sum.inr) ContMDiff.inr 1 z) =
          pushChain W.contMDiff_boundarySection 1 y + pushChain C.contMDiff_curveSection 1 z :=
      fun y z => by
        rw [map_add, pushChain_pushChain, pushChain_pushChain]
        exact congrArg₂ (· + ·) (pushChain_congr _ _ (fun _ => rfl) 1 y)
          (pushChain_congr _ _ (fun _ => rfl) 1 z)
    have h := congrArg (chainBoundary 1) hs
    rw [chainBoundary_pushChain, hv, map_sub, ← ha.2.2, ← hb.2.2, ← map_sub, map_add,
      chainBoundary_pushChain, chainBoundary_pushChain, ← hsum] at h
    rw [← add_zero (pushChain W.contMDiff_boundarySection 1 _),
      ← map_zero (pushChain C.contMDiff_curveSection 1), ← hsum] at h
    exact (split_pushChain_inj (Φ := Diffeomorph.refl (𝓡 1) _ _)
      (funext fun x => by cases x <;> rfl) ContMDiff.inl ContMDiff.inr 1).1
        (pushChain_injective _ hinj 1 h.symm)
  obtain ⟨d, hd⟩ := exists_chainBoundary_eq_curve vc hsplit.2
  refine ⟨_, ⟨K, k, hK, hk, pushChain hglue 3 w + pushChain he 3 d, v₀, h0, h1, hkK, ?_,
    hsplit.1, ?_⟩, isTransition_restrict hglue C.glueMap_mem C.proj_glueMap ha.1 hb.1 hK hk
      h0 h1 hkK hw hv⟩
  · rw [ha.2.1, hb.2.1, ← map_sub, ← hw, map_add, map_add, chainBoundary_pushChain,
      chainBoundary_pushChain, hd, hincl]
    abel
  · rw [ha.2.1, ← ha.2.2, hs]
    simp only [value, map_add, ← hd]
    suffices hkey : D.cochainMod (pushChain (f := fun x => k (1, x))
        (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 (pushChain he 3 d)) =
        β (pushChain (f := fun q => K (1, q)) (hK.1.comp (contMDiff_const.prodMk contMDiff_id)) 2
          (pushChain C.contMDiff_curveSection 2 (chainBoundary 2 d))) by
      rw [hkey]
      abel
    have hg : ContMDiff (𝓡 1) D.IP ∞ ((fun q => K (1, q)) ∘ C.curveSection) :=
      (hK.1.comp (contMDiff_const.prodMk contMDiff_id)).comp C.contMDiff_curveSection
    rw [pushChain_pushChain, pushChain_pushChain, ← chainBoundary_pushChain, hβ,
      chainIntegral_pushChain, D.pullback_chernSimonsForm_curve_eq_zero hg, pushChain_pushChain,
      pushChain_congr (f := D.bundle.proj ∘ (fun q => K (1, q)) ∘ C.curveSection) _
        ((hk.comp (contMDiff_const.prodMk contMDiff_id)).comp he)
        (fun x => by
          show D.bundle.proj (K (1, C.curveSection x)) = k (1, C.embedding x)
          rw [← hkK, C.proj_curveSection]) 3 d]
    rw [chainIntegral_zero, AddCircle.coe_zero, sub_zero]
    rfl

end UniversalData

end ChernSimons
