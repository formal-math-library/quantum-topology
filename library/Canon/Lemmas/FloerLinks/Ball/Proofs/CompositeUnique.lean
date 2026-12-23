/-
Composites of morphisms of linked balls up to isotopies that carry the inner ball along.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.CarriedTo
import Canon.Lemmas.FloerLinks.Ball.Coordinate
import Canon.Lemmas.FloerLinks.Ball.Proofs.CompositeUniqueCore
import Canon.Lemmas.FoamCategories.Ball.Framing
import Canon.Lemmas.Lasagna.UnitBall.Image

/-!
# Uniqueness of composites of linked balls

Composites of morphisms of linked balls are well defined up to isotopies of the outer ball that are
fixed near its boundary and carry the inner ball along: whatever isotopies straighten the two
collars at the middle sphere, and whichever morphisms that differ by such isotopies are composed, so
do the composites.

In coordinates of the middle ball, extended to the space of the outer one, both composites are
unions of the same two pieces, so they are carried to each other by
`FloerLinks.LinkedBall.exists_family_carrying`.

## Main results

* `FloerLinks.LinkedBall.isCarriedTo_of_isComposite`: composites are well defined up to such
  isotopies.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Filter Manifold Module FoamCat AdditionalLemmas.LinkedBalls

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Composites

variable {E E' E'' H H' H'' M M' M'' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {f : M → M'} {g : M' → M''}

/-- The map on tangent vectors of a composite of smooth maps. -/
theorem tangentMap_comp_of_contMDiff (hg : ContMDiff I' I'' ∞ g) (hf : ContMDiff I I' ∞ f) :
    tangentMap I I'' (g ∘ f) = tangentMap I' I'' g ∘ tangentMap I I' f :=
  tangentMap_comp (hg.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))

/-- The map on pairs of tangent vectors of a composite. -/
theorem frameMap_comp (hg : ContMDiff I' I'' ∞ g) (hf : ContMDiff I I' ∞ f) :
    frameMap I I'' (g ∘ f) = frameMap I' I'' g ∘ frameMap I I' f := by
  rw [frameMap, frameMap, frameMap, tangentMap_comp_of_contMDiff hg hf, Prod.map_comp_map]

end Composites

/-- An injective immersion carries the framing of a cobordism, if there is one, to a framing of the
image of its surface. -/
theorem exists_framed_image {X Z : BallLink} {framed : Bool} (k : BallCobordism X Z framed)
    {G : Z.space → E4} (hG : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ G) (hi : Injective G)
    (hd : ∀ z, Injective (mfderiv (𝓡∂ 4) (𝓡 4) G z)) :
    tangentMap (𝓡∂ 4) (𝓡 4) G '' k.framing = ∅ ∨ ∃ F : Lasagna.Surface (𝓡 4) E4,
      F.carrier = G '' k.surface.carrier ∧
      F.frames = frameMap (𝓡∂ 4) (𝓡 4) G '' k.surface.frames ∧
      F.normal = tangentMap (𝓡∂ 4) (𝓡 4) G '' k.framing := by
  cases framed with
  | false => exact Or.inl (by rw [k.isFraming'.2.2, image_empty])
  | true =>
    obtain ⟨S, hc, hf, hn⟩ := k.isFraming'.2.2.1
    obtain ⟨F, h1, -, h2, h3⟩ := S.exists_image uniqueMDiffOn_univ (subset_univ _) hG.contMDiffOn
      hi.injOn fun x _ => by
        rw [mfderivWithin_univ]
        exact hd x
    rw [tangentMapWithin_univ] at h2 h3
    exact Or.inr ⟨F, hc ▸ h1, hf ▸ h2, hn ▸ h3⟩

/-- **Composites are well defined up to isotopies that carry the inner ball along.** -/
theorem isCarriedTo_of_isComposite {X Y Z : BallLink} {framed : Bool}
    {f f' : BallCobordism X Y framed} {g g' : BallCobordism Y Z framed}
    {h h' : BallCobordism X Z framed} (hf : IsCarriedTo f f')
    (hg : IsCarriedTo g g') (hh : BallCobordism.IsComposite h f g)
    (hh' : BallCobordism.IsComposite h' f' g') : IsCarriedTo h h' := by
  obtain ⟨cY, rY, hY⟩ := exists_isCoordinate Y.exists_parametrization'
  obtain ⟨cZ, rZ, hZ⟩ := exists_isCoordinate Z.exists_parametrization'
  -- the two isotopies, in coordinates
  obtain ⟨Uf, ψf, hUf, hbUf, hψf, hfe, hfs, hff, hfn⟩ := hf
  obtain ⟨Φ, hΦ, hΦe⟩ := hY.exists_supportedFamily hUf hbUf hψf
  obtain ⟨Φi, hΦi, hΦinv⟩ := hΦ.exists_inverse
  obtain ⟨Ug, ψg, hUg, hbUg, hψg, hge, hgs, hgf, hgn⟩ := hg
  obtain ⟨Ψ, hΨ, hΨe⟩ := hZ.exists_supportedFamily hUg hbUg hψg
  obtain ⟨Ψi, hΨi, hΨinv⟩ := hΨ.exists_inverse
  obtain ⟨U, V, φ, χ, -, hrf, hφ, hV, hbV, hχ, he, hc, hfr, hn⟩ := hh
  obtain ⟨U', V', φ', χ', -, hrf', hφ', hV', hbV', hχ', he', hc', hfr', hn'⟩ := hh'
  -- the outer space in the coordinate of the middle ball
  have hgd : ∀ y, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) g.embedding y) := fun y => by
    obtain ⟨L, hL, -⟩ := g.preserves_embedding' y
    have e : (mfderiv (𝓡∂ 4) (𝓡∂ 4) g.embedding y : _ → _) = L := funext fun v => (hL v).symm
    rw [e]
    exact L.bijective
  obtain ⟨J, J', hJ, hJ', hJi, hJi', hJg⟩ := exists_diffeomorph_extending hY hZ
    g.contMDiff_embedding' g.injective_embedding' hgd
  set O : Set E4 := J ⁻¹' ball 0 1 with hOdef
  have hO : IsOpen O := isOpen_ball.preimage hJ.continuous
  have hintW : ∀ {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      {c : W → E4} {r : E4 → W}, IsCoordinate c r →
      ∀ w ∈ (𝓡∂ 4).interior W, ‖c w‖ < 1 := fun hc w hw => (hc.norm_le w).lt_of_ne fun h1 =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw ((hc.norm_eq_one_iff w).1 h1)
  have hgint : ∀ y, ‖cZ (g.embedding y)‖ < 1 := fun y =>
    hintW hZ _ (g.range_subset_interior' (mem_range_self y))
  have hfint : ∀ x, ‖cY (f.embedding x)‖ < 1 := fun x =>
    hintW hY _ (f.range_subset_interior' (mem_range_self x))
  have hBO : closedBall (0 : E4) 1 ⊆ O := fun y hy => by
    rw [← hY.right_inv y hy]
    exact mem_ball_zero_iff.2 ((hJg _).symm ▸ hgint _)
  have hbO : ball (0 : E4) 1 ⊆ O := ball_subset_closedBall.trans hBO
  have hback : ∀ y, J' (cZ (g.embedding y)) = cY y := fun y => by rw [← hJg, hJi]
  have hsph : ∀ u ∈ sphere (0 : E4) 1, ∃ y ∈ (𝓡∂ 4).boundary Y.space, cY y = u := fun u hu =>
    ⟨rY u, (hY.norm_eq_one_iff _).1 (by
      rw [hY.right_inv u (sphere_subset_closedBall hu)]
      exact mem_sphere_zero_iff_norm.1 hu), hY.right_inv u (sphere_subset_closedBall hu)⟩
  have hoff : ∀ {F : ℝ → E4 → E4}, IsSupportedFamily (ball 0 1) F →
      ∀ t, ∀ u : E4, ‖u‖ = 1 → F t u = u := fun hF t u hu =>
    hF.eq_of_notMem t fun hb => (mem_ball_zero_iff.1 hb).ne hu
  -- the data of the first composite
  obtain ⟨χc, hχc, hχe⟩ := hZ.exists_supportedFamily hV hbV
    ⟨hχ.1, hχ.2.1, fun t x hx => hχ.2.2 t x (Or.inl hx)⟩
  set A : ℝ → E4 → E4 := fun t y => J' (χc t (J y)) with hA
  have hAs : IsSupportedFamily O A := isSupportedFamily_pullback hχc hJ hJ' hJi hJi'
  have hAf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A t u = u := fun t u hu => by
    obtain ⟨y, hy, rfl⟩ := hsph u hu
    simp only [hA, hJg, hχe, hχ.2.2 t _ (Or.inr (mem_image_of_mem _ hy)), hback]
  obtain ⟨B, hB, hBf, hBP, hBe⟩ := hY.exists_extension hrf hφ hO hBO
  -- the data of the second
  obtain ⟨χc', hχc', hχe'⟩ := hZ.exists_supportedFamily hV' hbV'
    ⟨hχ'.1, hχ'.2.1, fun t x hx => hχ'.2.2 t x (Or.inl hx)⟩
  have hΨb : Ψ 1 ⁻¹' ball (0 : E4) 1 = ball 0 1 := ext fun z => hΨ.mem_iff 1 z
  set A' : ℝ → E4 → E4 := fun t y => Φi t (J' (Ψi 1 (χc' t (Ψ 1 (J y))))) with hA'
  have hAs' : IsSupportedFamily O A' := (hΦi.mono hbO).comp
    (isSupportedFamily_pullback (hΨb ▸ isSupportedFamily_pullback hχc' (hΨ.contDiff 1)
      (hΨi.contDiff 1) (fun z => (hΨinv 1 z).1) fun z => (hΨinv 1 z).2) hJ hJ' hJi hJi')
  have hAf' : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A' t u = u := fun t u hu => by
    obtain ⟨y, hy, rfl⟩ := hsph u hu
    have hn : ‖cY y‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have e : Ψ 1 (cZ (g.embedding y)) = cZ (g'.embedding y) := by rw [hΨe, hge]
    simp only [hA', hJg, e, hχe', hχ'.2.2 t _ (Or.inr (mem_image_of_mem _ hy))]
    rw [← e, (hΨinv 1 _).1, hback, hoff hΦi t _ hn]
  obtain ⟨B₀, hB₀, hBf₀, hBP₀, hBe₀⟩ := hY.exists_extension hrf' hφ' hO hBO
  set B' : ℝ → E4 → E4 := fun t y => Φi 1 (B₀ t (Φ 1 y)) with hB'
  have hBs' : IsSupportedFamily O B' := by
    have e : Φ 1 ⁻¹' O = O := ext fun z => (hΦ.mono hbO).mem_iff 1 z
    exact e ▸ isSupportedFamily_pullback hB₀ (hΦ.contDiff 1) (hΦi.contDiff 1)
      (fun z => (hΦinv 1 z).1) fun z => (hΦinv 1 z).2
  have hBf' : ∀ t, ∀ u ∈ sphere (0 : E4) 1, B' t u = u := fun t u hu => by
    simp only [hB', hoff hΦ 1 u (mem_sphere_zero_iff_norm.1 hu), hBf₀ t u hu,
      hoff hΦi 1 u (mem_sphere_zero_iff_norm.1 hu)]
  set P : Set E4 := cY '' range f.embedding with hP
  have hΦf : ∀ x, Φ 1 (cY (f.embedding x)) = cY (f'.embedding x) := fun x => by rw [hΦe, hfe]
  have hBP' : ∀ t, ∀ x ∈ P, B' t x = x := by
    rintro t _ ⟨_, ⟨x, rfl⟩, rfl⟩
    simp only [hB', hΦf, hBP₀ t _ (mem_image_of_mem _ (mem_range_self x))]
    rw [← hΦf, (hΦinv 1 _).1]
  -- the correction by the two equivalences
  have hKball : J' ⁻¹' ball (0 : E4) 1 ⊆ ball 0 1 := fun z hz => by
    have := hbO hz
    rwa [hOdef, mem_preimage, hJi'] at this
  set M : ℝ → E4 → E4 := fun t z => Ψ t (J (Φ t (J' z))) with hM
  have hMs : IsSupportedFamily (ball 0 1) M :=
    hΨ.comp ((isSupportedFamily_pullback hΦ hJ' hJ hJi' hJi).mono hKball)
  set m : E4 → E4 := fun z => Φi 1 (J' (Ψi 1 z)) with hm
  have hm1 : ∀ z, M 1 (J (m z)) = z := fun z => by
    simp only [hM, hm, hJi, (hΦinv 1 _).2, hJi', (hΨinv 1 z).2]
  -- both composites in the coordinate
  set K : Z.space → E4 := fun z => J' (cZ z) with hK
  set K' : Z.space → E4 := fun z => m (cZ z) with hK'
  have hKs : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ K := hJ'.contMDiff.comp hZ.contMDiff
  have hms : ContDiff ℝ ∞ m := (hΦi.contDiff 1).comp (hJ'.comp (hΨi.contDiff 1))
  have hKs' : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ K' := hms.contMDiff.comp hZ.contMDiff
  have hKd : ∀ z, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) K z) := fun z => by
    rw [show K = J' ∘ cZ from rfl, mfderiv_comp z (hJ'.contMDiff.mdifferentiableAt (by simp))
      ((hZ.contMDiff z).mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_of_inverse hJ' hJ hJi' _).comp (hZ.bijective_mfderiv z)
  have hKd' : ∀ z, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) K' z) := fun z => by
    rw [show K' = m ∘ cZ from rfl, mfderiv_comp z (hms.contMDiff.mdifferentiableAt (by simp))
      ((hZ.contMDiff z).mdifferentiableAt (by simp))]
    refine (bijective_mfderiv_of_inverse hms ((hMs.contDiff 1).comp hJ) hm1 _).comp
      (hZ.bijective_mfderiv z)
  have hKi : Injective K := (LeftInverse.injective hJi').comp hZ.injective
  have hKi' : Injective K' :=
    (LeftInverse.injective (g := fun y => M 1 (J y)) hm1).comp hZ.injective
  let S := h.surface.mapImmersion K hKs hKi fun z => (hKd z).1
  let S' := h'.surface.mapImmersion K' hKs' hKi' fun z => (hKd' z).1
  set Sg : Set E4 := K '' g.surface.carrier with hSg
  set Sf : Set E4 := cY '' f.surface.carrier with hSf
  set Fg := frameMap (𝓡∂ 4) (𝓡 4) K '' g.surface.frames with hFg
  set Ff := frameMap (𝓡∂ 4) (𝓡 4) cY '' f.surface.frames with hFf
  have hgφ : ∀ φ₀ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space,
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y => g.embedding (φ₀ y) := fun φ₀ =>
    g.contMDiff_embedding'.comp φ₀.contMDiff
  have e1 : ∀ z, K (χ 1 z) = A 1 (K z) := fun z => by simp only [hK, hA, hJi', hχe]
  have e2 : ∀ y, K (g.embedding (φ 1 y)) = B 1 (cY y) := fun y => by simp only [hK, hback, hBe]
  have e1' : ∀ z, K' (χ' 1 (ψg 1 z)) = A' 1 (K z) := fun z => by
    simp only [hK', hm, hA', hK, hJi', hΨe, hχe']
  have e2' : ∀ y, K' (g'.embedding (φ' 1 (ψf 1 y))) = B' 1 (cY y) := fun y => by
    simp only [hK', hm, hB', hΦe, hBe₀]
    rw [← hge, ← hΨe, (hΨinv 1 _).1, hback]
  have hfd : ∀ {F : ℝ → E4 → E4}, IsSupportedFamily O F → ContMDiff (𝓡 4) (𝓡 4) ∞ (F 1) :=
    fun hF => (hF.contDiff 1).contMDiff
  have hS : S.carrier = A 1 '' Sg ∪ B 1 '' Sf := by
    show K '' h.surface.carrier = _
    rw [hc, image_union, hSg, hSf, image_image, image_image, image_image, image_image]
    simp only [e1, e2]
  have hSF : S.frames =
      frameMap (𝓡 4) (𝓡 4) (A 1) '' Fg ∪ frameMap (𝓡 4) (𝓡 4) (B 1) '' Ff := by
    show frameMap (𝓡∂ 4) (𝓡 4) K '' h.surface.frames = _
    rw [hfr, image_union, hFg, hFf]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · rw [← image_comp, ← image_comp, ← frameMap_comp hKs (χ 1).contMDiff,
        ← frameMap_comp (hfd hAs) hKs, show K ∘ χ 1 = A 1 ∘ K from funext e1]
    · rw [← image_comp, ← image_comp, ← frameMap_comp hKs (hgφ (φ 1)),
        ← frameMap_comp (hfd hB) hY.contMDiff,
        show (K ∘ fun y => g.embedding (φ 1 y)) = B 1 ∘ cY from funext e2]
  have hS' : S'.carrier = A' 1 '' Sg ∪ B' 1 '' Sf := by
    show K' '' h'.surface.carrier = _
    rw [hc', ← hgs, ← hfs, image_union, hSg, hSf, image_image, image_image, image_image,
      image_image, image_image, image_image]
    simp only [e1', e2']
  have hg'φ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y => g'.embedding (φ' 1 y) :=
    g'.contMDiff_embedding'.comp (φ' 1).contMDiff
  have hSF' : S'.frames =
      frameMap (𝓡 4) (𝓡 4) (A' 1) '' Fg ∪ frameMap (𝓡 4) (𝓡 4) (B' 1) '' Ff := by
    show frameMap (𝓡∂ 4) (𝓡 4) K' '' h'.surface.frames = _
    rw [hfr', ← hgf, ← hff, image_union, hFg, hFf]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · rw [← image_comp, ← image_comp, ← image_comp, ← frameMap_comp (hfd hAs') hKs,
        ← frameMap_comp hKs' (χ' 1).contMDiff,
        ← frameMap_comp (hKs'.comp (χ' 1).contMDiff) (ψg 1).contMDiff,
        show (K' ∘ χ' 1) ∘ ψg 1 = A' 1 ∘ K from funext e1']
    · rw [← image_comp, ← image_comp, ← image_comp, ← frameMap_comp (hfd hBs') hY.contMDiff,
        ← frameMap_comp hKs' hg'φ, ← frameMap_comp (hKs'.comp hg'φ) (ψf 1).contMDiff,
        show (K' ∘ fun y => g'.embedding (φ' 1 y)) ∘ ψf 1 = B' 1 ∘ cY from funext e2']
  -- the framings
  set Ng := tangentMap (𝓡∂ 4) (𝓡 4) K '' g.framing with hNg
  set Nf := tangentMap (𝓡∂ 4) (𝓡 4) cY '' f.framing with hNf
  have hN : tangentMap (𝓡∂ 4) (𝓡 4) K '' h.framing =
      tangentMap (𝓡 4) (𝓡 4) (A 1) '' Ng ∪ tangentMap (𝓡 4) (𝓡 4) (B 1) '' Nf := by
    rw [hn, image_union, hNg, hNf]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · rw [← image_comp, ← image_comp, ← tangentMap_comp_of_contMDiff hKs (χ 1).contMDiff,
        ← tangentMap_comp_of_contMDiff (hfd hAs) hKs, show K ∘ χ 1 = A 1 ∘ K from funext e1]
    · rw [← image_comp, ← image_comp, ← tangentMap_comp_of_contMDiff hKs (hgφ (φ 1)),
        ← tangentMap_comp_of_contMDiff (hfd hB) hY.contMDiff,
        show (K ∘ fun y => g.embedding (φ 1 y)) = B 1 ∘ cY from funext e2]
  have hN' : tangentMap (𝓡∂ 4) (𝓡 4) K' '' h'.framing =
      tangentMap (𝓡 4) (𝓡 4) (A' 1) '' Ng ∪ tangentMap (𝓡 4) (𝓡 4) (B' 1) '' Nf := by
    rw [hn', ← hgn, ← hfn, image_union, hNg, hNf]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · rw [← image_comp, ← image_comp, ← image_comp, ← tangentMap_comp_of_contMDiff (hfd hAs') hKs,
        ← tangentMap_comp_of_contMDiff hKs' (χ' 1).contMDiff,
        ← tangentMap_comp_of_contMDiff (hKs'.comp (χ' 1).contMDiff) (ψg 1).contMDiff,
        show (K' ∘ χ' 1) ∘ ψg 1 = A' 1 ∘ K from funext e1']
    · rw [← image_comp, ← image_comp, ← image_comp,
        ← tangentMap_comp_of_contMDiff (hfd hBs') hY.contMDiff,
        ← tangentMap_comp_of_contMDiff hKs' hg'φ,
        ← tangentMap_comp_of_contMDiff (hKs'.comp hg'φ) (ψf 1).contMDiff,
        show (K' ∘ fun y => g'.embedding (φ' 1 y)) ∘ ψf 1 = B' 1 ∘ cY from funext e2']
  have hNt : ∀ v ∈ Ng ∪ Nf, ‖v.proj‖ = 1 → ⟪v.proj, (v.2 : E4)⟫ = 0 := by
    have hin : ∀ {v : TangentBundle (𝓡∂ 4) Y.space},
        v.2 ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) v.1 →
        ⟪cY v.1, ((tangentMap (𝓡∂ 4) (𝓡 4) cY v).2 : E4)⟫ = 0 :=
      inner_eq_zero_of_mem_boundaryTangentSpace hY.contMDiff fun y hy => (hY.norm_eq_one_iff y).2 hy
    rintro _ (⟨⟨x, v⟩, hv, rfl⟩ | ⟨v, hv, rfl⟩) h1
    · obtain ⟨y, -, hy⟩ := hsph _ (mem_sphere_zero_iff_norm.2 h1)
      obtain rfl : g.embedding y = x := hKi ((hback y).trans hy)
      obtain ⟨w, rfl⟩ := (hgd y).2 v
      have e : tangentMap (𝓡∂ 4) (𝓡 4) cY ⟨y, w⟩ = tangentMap (𝓡∂ 4) (𝓡 4) K
          (tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding ⟨y, w⟩) := by
        rw [← show K ∘ g.embedding = cY from funext hback,
          tangentMap_comp_of_contMDiff hKs g.contMDiff_embedding']
        rfl
      have h2 := hin (v := ⟨y, w⟩)
        (g.mem_boundaryTangentSpace_of_mem_inner (g.inner_eq.ge hv)).1
      rwa [e, ← hback] at h2
    · exact hin (f.mem_boundaryTangentSpace_of_mem_outer
        (f.outer_eq.ge ⟨hv, (hY.norm_eq_one_iff _).1 h1⟩)).1
  -- the middle sphere
  set cc : Fin Y.numComponents → ℝ → E4 := fun i t => cY (Y.link i t) with hcc
  have hlb : ∀ i t, Y.link i t ∈ (𝓡∂ 4).boundary Y.space := fun i t =>
    Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hgl : ∀ i t, g.embedding (Y.link i t) ∈ g.embedding '' (𝓡∂ 4).boundary Y.space :=
    fun i t => mem_image_of_mem _ (hlb i t)
  have hgcar := carrier_inter_of_collared g.collar_inner' hgl
  have hfcar := carrier_inter_of_collared f.collar_outer' hlb
  have hSg1 : ∀ x ∈ Sg, 1 ≤ ‖x‖ := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hlt
    have hlt' : ‖K z‖ < 1 := not_le.1 hlt
    refine g.surface_subset' hz ⟨rY (K z), hY.isInteriorPoint hlt', hZ.injective ?_⟩
    rw [← hJg, hY.right_inv _ (mem_closedBall_zero_iff.2 hlt'.le), hK]
    exact hJi' _
  have hSgL : Sg ∩ sphere 0 1 = ⋃ i, range (cc i) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      obtain ⟨y, hy, hyx⟩ := hsph _ hx
      obtain rfl : g.embedding y = z := hZ.injective (by rw [← hJg, hyx, hK]; exact hJi' _)
      obtain ⟨i, t, hit⟩ := mem_iUnion.1 (hgcar.subset ⟨hz, mem_image_of_mem _ hy⟩)
      exact mem_iUnion.2 ⟨i, t, by simp only [hcc, ← hback, hK, hit]⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨⟨_, (hgcar.ge (mem_iUnion.2 ⟨i, t, rfl⟩)).1, hback _⟩,
        mem_sphere_zero_iff_norm.2 ((hY.norm_eq_one_iff _).2 (hlb i t))⟩
  have hSfL : Sf ∩ sphere 0 1 = ⋃ i, range (cc i) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1
        (hfcar.subset ⟨hy, (hY.norm_eq_one_iff y).1 (mem_sphere_zero_iff_norm.1 hx)⟩)
      exact mem_iUnion.2 ⟨i, t, rfl⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨⟨_, (hfcar.ge (mem_iUnion.2 ⟨i, t, rfl⟩)).1, rfl⟩,
        mem_sphere_zero_iff_norm.2 ((hY.norm_eq_one_iff _).2 (hlb i t))⟩
  have htr : ∀ x ∈ ⋃ i, range (cc i),
      ∃ p ∈ Fg, p.1.proj = x ∧ ⟪x, (p.1.2 : E4)⟫ ≠ 0 := fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, hqx, hqv⟩ := exists_frame_transverse g.collar_inner' hgl hKs hKd
      (by
        rintro _ ⟨y, hy, rfl⟩
        simp only [hK, hback, (hY.norm_eq_one_iff y).2 hy]) i t
    refine ⟨_, mem_image_of_mem _ hq, ?_, ?_⟩
    · show K q.1.proj = cY (Y.link i t)
      rw [hqx]
      exact hback _
    · rwa [show K (g.embedding (Y.link i t)) = cc i t from hback _] at hqv
  have houter : ∀ z ∈ Z.link.carrier, ‖cZ z‖ = 1 := fun z hz =>
    (hZ.norm_eq_one_iff z).2 (Z.link_subset_boundary' hz)
  have houter' : ∀ z : E4, ‖z‖ = 1 → J' z ∉ sphere (0 : E4) 1 := fun z hz hs => by
    have := hBO (sphere_subset_closedBall hs)
    rw [hOdef, mem_preimage, hJi', mem_ball_zero_iff] at this
    exact this.ne hz
  have hSb : Disjoint S.boundary (sphere 0 1) := disjoint_left.2 fun x hx hs => by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [h.boundary_eq'] at hz
    obtain hz | ⟨v, -, rfl⟩ := hz
    · exact houter' _ (houter z hz) hs
    · simp only [hK, he, hback, mem_sphere_zero_iff_norm] at hs
      exact (hfint v).ne hs
  have hinner : ∀ v, K' (h'.embedding v) = cY (f.embedding v) := fun v => by
    simp only [hK', hm, he']
    rw [← hge, ← hΨe, (hΨinv 1 _).1, hback, ← hΦf, (hΦinv 1 _).1]
  have hSb' : Disjoint S'.boundary (sphere 0 1) := disjoint_left.2 fun x hx hs => by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [h'.boundary_eq'] at hz
    obtain hz | ⟨v, -, rfl⟩ := hz
    · have h1 := houter z hz
      have h2 : ¬ J' (cZ z) ∈ ball (0 : E4) 1 := fun hb => by
        have := hKball hb
        exact (mem_ball_zero_iff.1 this).ne h1
      refine houter' _ h1 ?_
      simpa [hK', hm, hJi, hoff hΨi 1 _ h1, hΦi.eq_of_notMem 1 h2] using hs
    · rw [hinner, mem_sphere_zero_iff_norm] at hs
      exact (hfint v).ne hs
  obtain ⟨Θ, hΘ, hΘP, hΘc, hΘf, hΘn⟩ := exists_family_carrying (c := cc) hO hBO
    (P := P) (by
      obtain ⟨cX, rX, hX⟩ := exists_isCoordinate X.exists_parametrization'
      have := hX.compactSpace
      exact (isCompact_range f.contMDiff_embedding'.continuous).image hY.contMDiff.continuous)
    (by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact hfint x)
    (fun i => (hY.contMDiff.comp (Y.link.contMDiff i)).contDiff)
    (fun i => (Y.link.periodic i).comp cY)
    (fun i t hd0 => by
      refine Y.link.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring
        ((hY.bijective_mfderiv _).1 ?_))
      have e := mfderiv_comp t ((hY.contMDiff _).mdifferentiableAt (by simp))
        ((Y.link.contMDiff i t).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at e
      exact (DFunLike.congr_fun e (1 : ℝ)).symm.trans (hd0.trans (map_zero _).symm))
    (fun i j s t hst => Y.link.injective (hY.injective hst))
    hSg1 (by rintro _ ⟨y, -, rfl⟩; exact hY.norm_le y)
    (by rw [union_inter_distrib_right, hSgL, hSfL, union_self])
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := proj_of_mem_frames _ hq
      exact ⟨congrArg K h1, hSg1 _ (mem_image_of_mem K h2)⟩)
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨congrArg cY (proj_of_mem_frames _ hq).1, hY.norm_le _⟩)
    htr hAs hAs' hB hBs' hAf hAf' hBf hBf' hBP hBP' hS hSF hSb hS' hSF' hSb'
    (by
      rintro _ ⟨v, hv, rfl⟩
      exact hSg1 _ (mem_image_of_mem K (g.proj_mem_carrier hv)))
    (by
      rintro _ ⟨v, -, rfl⟩
      exact hY.norm_le _)
    hNt hN hN' (exists_framed_image h hKs hKi fun z => (hKd z).1)
    (exists_framed_image h' hKs' hKi' fun z => (hKd' z).1)
  -- back in the outer ball
  set Ω : ℝ → E4 → E4 := fun t z => M t (J (Θ t (J' z))) with hΩ
  have hΩs : IsSupportedFamily (ball 0 1) Ω := hMs.comp
    ((show J' ⁻¹' O = ball (0 : E4) 1 from ext fun z => by
      simp only [hOdef, mem_preimage, hJi']) ▸ isSupportedFamily_pullback hΘ hJ' hJ hJi' hJi)
  obtain ⟨Uo, ψ, hUo, hbUo, hψ, hψe⟩ := hZ.exists_isotopy hΩs
  have hMJ : ContMDiff (𝓡 4) (𝓡 4) ∞ fun y => M 1 (J y) :=
    ((hMs.contDiff 1).comp hJ).contMDiff
  have hψK : ∀ z, cZ (ψ 1 z) = M 1 (J (Θ 1 (K z))) := fun z => hψe 1 z
  have hback' : ∀ z, M 1 (J (K' z)) = cZ z := fun z => hm1 _
  refine ⟨Uo, ψ, hUo, hbUo, hψ, fun x => hZ.injective ?_,
    hZ.injective.image_injective ?_,
    (hZ.injective_tangentMap.prodMap hZ.injective_tangentMap).image_injective ?_,
    hZ.injective_tangentMap.image_injective ?_⟩
  · rw [hψK, hK, he]
    simp only [hback, hΘP 1 _ (mem_image_of_mem _ (mem_range_self x))]
    rw [← hinner, hback']
  · rw [image_image]
    simp only [hψK]
    rw [← image_image (fun y => M 1 (J y)) (fun z => Θ 1 (K z)),
      ← image_image (Θ 1) K,
      show Θ 1 '' (K '' h.surface.carrier) = K' '' h'.surface.carrier from hΘc,
      image_image]
    simp only [hback']
  · show frameMap (𝓡∂ 4) (𝓡 4) cZ '' (frameMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) '' h.surface.frames) =
      frameMap (𝓡∂ 4) (𝓡 4) cZ '' h'.surface.frames
    rw [← image_comp, ← frameMap_comp hZ.contMDiff (ψ 1).contMDiff,
      show cZ ∘ ψ 1 = (fun y => M 1 (J y)) ∘ (Θ 1 ∘ K) from funext hψK,
      frameMap_comp hMJ ((hfd hΘ).comp hKs), frameMap_comp (hfd hΘ) hKs, image_comp, image_comp,
      show frameMap (𝓡 4) (𝓡 4) (Θ 1) '' (frameMap (𝓡∂ 4) (𝓡 4) K '' h.surface.frames) =
        frameMap (𝓡∂ 4) (𝓡 4) K' '' h'.surface.frames from hΘf,
      ← image_comp, ← frameMap_comp hMJ hKs',
      show (fun y => M 1 (J y)) ∘ K' = cZ from funext hback']
  · rw [← image_comp, ← tangentMap_comp_of_contMDiff hZ.contMDiff (ψ 1).contMDiff,
      show cZ ∘ ψ 1 = (fun y => M 1 (J y)) ∘ (Θ 1 ∘ K) from funext hψK,
      tangentMap_comp_of_contMDiff hMJ ((hfd hΘ).comp hKs),
      tangentMap_comp_of_contMDiff (hfd hΘ) hKs, image_comp, image_comp, hΘn, ← image_comp,
      ← tangentMap_comp_of_contMDiff hMJ hKs',
      show (fun y => M 1 (J y)) ∘ K' = cZ from funext hback']

end FloerLinks.LinkedBall

end
