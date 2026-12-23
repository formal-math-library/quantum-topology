import Canon.Lemmas.FurtherNotions.CouponTurn.SurfaceTurn
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.Locality.GenericPosition
import Canon.Lemmas.RibbonGraph.Surface.Locality.RegularValue

/-!
# The parameters of coupons and the values of lists of levels

Two diagrams over a surface that differ by the parameters of their coupons only have the same
points, the same cuts and the same regular levels, and their lists of regular levels have the same
values.

## Main results

* `FurtherNotions.SurfaceDeformation.hasValue_of_forgetParameters_eq`: the values of lists of regular
  levels.
* `FurtherNotions.SurfaceDeformation.exists_figure_eq_mapSpace`: a map of space that carries a diagram
  onto a diagram carries it so with other parameters on its coupons too, as long as these climb.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace RibbonGraphB
open RibbonGraphB.SurfaceDiagram FurtherNotions.CouponTurn
open scoped ContDiff Manifold

universe w v u v' u'

noncomputable section

namespace FurtherNotions.SurfaceDeformation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {P : Opens M → Prop}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] in
/-- The slabs of a figure without the parameters of its coupons. -/
theorem forgetParameters_slabPart (a b : ℝ) (T : SurfaceFigure M C) :
    forgetParameters (T.slabPart a b) = SurfaceFigure.slabPart a b (forgetParameters T) := by
  refine (forgetParameters_mapSpace _ _).trans
    (congrArg (SurfaceFigure.mapSpace _) (Prod.ext rfl (Set.ext fun w => ⟨?_, ?_⟩)))
  · rintro ⟨ρ, hρ, hw, h⟩
    exact ⟨⟨ρ, hρ, hw⟩, ρ.surjective.range_comp w.1 ▸ h⟩
  · rintro ⟨⟨ρ, hρ, hw⟩, h⟩
    exact ⟨ρ, hρ, hw, (ρ.surjective.range_comp w.1).symm ▸ h⟩

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] in
/-- The sections of a figure do not depend on the parameters of its coupons. -/
theorem isSection_of_forgetParameters_eq {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {T T' : SurfaceFigure M C} {t : ℝ} (hX : X.IsSection T t)
    (h : forgetParameters T = forgetParameters T') : X.IsSection T' t := by
  rw [SurfaceBoundary.IsSection, ← (forgetParameters_eq_iff.1 h).1]
  exact hX

section Levels

variable {S S' : SurfaceDiagram U A B} (h : forgetParameters S.figure = forgetParameters S'.figure)
include h

/-- Diagrams that differ by the parameters of their coupons have the same points. -/
theorem support_eq_of_forgetParameters_eq : S.support = S'.support := by
  rw [support_eq_figure, support_eq_figure, ← iUnion_range_forgetParameters S.figure, h,
    iUnion_range_forgetParameters, (forgetParameters_eq_iff.1 h).1]

/-- Diagrams that differ by the parameters of their coupons have the same cuts. -/
theorem isCut_of_forgetParameters_eq {t : ℝ} (ht : S.IsCut t) : S'.IsCut t := by
  obtain ⟨X, δ, hδ, h1, h2⟩ := ht
  refine ⟨X, δ, hδ, (forgetParameters_eq_iff.1 h).1 ▸ h1, fun w hw q => ?_⟩
  have h3 : w.1 q ∈ ⋃ w ∈ S.figure.2, range w.1 := by
    rw [← iUnion_range_forgetParameters, h, iUnion_range_forgetParameters]
    exact mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩
  obtain ⟨w', hw', q', e⟩ := mem_iUnion₂.1 h3
  exact e ▸ h2 w' hw' q'

/-- Diagrams that differ by the parameters of their coupons have the same regular levels. -/
theorem isRegularLevel_of_forgetParameters_eq {t : ℝ} (ht : S.IsRegularLevel t) :
    S'.IsRegularLevel t := by
  obtain ⟨ρ, H, hH⟩ := exists_turn h
  exact IsRegularLevel.congr (S := turn S H)
    ⟨fun c q hq => ht.avoid c _ ((H.isSquareMap c).bijOn.mapsTo hq), ht.speed_ne⟩ hH.symm

/-- Diagrams that differ by the parameters of their coupons have the same lists of levels. -/
theorem isSlabList_of_forgetParameters_eq {Q Q' : ℝ → Prop} (hQ : ∀ t, Q t → Q' t)
    {l : List (Opens M × ℝ)} {a b : ℝ} (hl : S.IsSlabList P Q a l b) : S'.IsSlabList P Q' a l b :=
  hl.transfer fun t ht => by
    obtain ⟨-, -, -, -, -, -, h₁, h₂, h₃⟩ := hl.of_mem_slabs ht
    exact ⟨hQ _ h₁, hQ _ h₂, support_eq_of_forgetParameters_eq h ▸ h₃⟩

end Levels

/-- A map of space that carries a diagram onto a diagram keeps the coupons climbing. -/
theorem fderiv_plaque_pos_of_figure_eq {S D : SurfaceDiagram U A B} {G : M × ℝ → M × ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ G)
    (hD : D.figure = S.figure.mapSpace G) (c : Fin S.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : 0 < fderiv ℝ (fun p => (G (S.plaque c p)).2) q (0, 1) := by
  have hw : (G ∘ unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)) ∈
      D.figure.2 := hD ▸ ⟨_, ⟨c, rfl⟩, rfl⟩
  obtain ⟨c', hc'⟩ := hw
  have e : fderiv ℝ (fun p => (D.plaque c' p).2) q = fderiv ℝ (fun p => (G (S.plaque c p)).2) q :=
    CouponTurn.fderiv_eq_of_eqOn ((D.plaque_contMDiff c').2.differentiable (by simp) q)
      ((contMDiff_snd.comp (hG.comp (S.contMDiff_plaque c))).contDiff.differentiable (by simp) q)
      (fun p hp => congrArg (fun w => (w.1 ⟨p, hp⟩).2) hc') hq
  exact e ▸ D.plaque_upward c' q hq

/-- **A map of space that carries a diagram onto a diagram** carries the diagram with other
parameters on its coupons onto a diagram too, as long as the images of these coupons climb. -/
theorem exists_figure_eq_mapSpace {S S' D : SurfaceDiagram U A B}
    (h : forgetParameters S.figure = forgetParameters S'.figure) {G : M × ℝ → M × ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ G)
    (hGS : InjOn G S.support) (hD : D.figure = S.figure.mapSpace G)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (G (S'.plaque c p)).2) q (0, 1)) :
    ∃ D' : SurfaceDiagram U A B, D'.figure = S'.figure.mapSpace G := by
  obtain ⟨ρ, H, hH⟩ := exists_turn h
  have hρ : ∀ c, MapsTo (ρ c) unitSquare unitSquare := fun c => (H.isSquareMap c).bijOn.mapsTo
  have h1 : ∀ c', ∃ c, (∀ q ∈ unitSquare, D.plaque c' q = G (S.plaque c q)) ∧
      Arrow.mk (D.colouring.coupon c') = Arrow.mk (S.colouring.coupon c) := fun c' => by
    have hw : (unitSquare.domRestrict (D.plaque c'), Arrow.mk (D.colouring.coupon c')) ∈
        (S.figure.mapSpace G).2 := hD ▸ mem_range_self c'
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hw
    exact ⟨c, fun q hq => congrArg (fun w => w.1 ⟨q, hq⟩) hc.symm, congrArg Prod.snd hc.symm⟩
  choose f hf hf' using h1
  have H' : IsTurn D fun c' => ρ (f c') := ⟨fun c' => H.isSquareMap _, fun c' q hq => by
    obtain ⟨c, hc⟩ : ∃ c, ∀ p ∈ unitSquare, S'.plaque c p = S.plaque (f c') (ρ (f c') p) := by
      have hw : (unitSquare.domRestrict ((turn S H).plaque (f c')),
          Arrow.mk (S.colouring.coupon (f c'))) ∈ S'.figure.2 := hH ▸ ⟨f c', rfl⟩
      obtain ⟨c, hc⟩ := hw
      exact ⟨c, fun p hp => congrArg (fun w => w.1 ⟨p, hp⟩) hc⟩
    have e : fderiv ℝ (fun p => (D.plaque c' (ρ (f c') p)).2) q =
        fderiv ℝ (fun p => (G (S'.plaque c p)).2) q :=
      CouponTurn.fderiv_eq_of_eqOn
        (((D.plaque_contMDiff c').2.comp (H.isSquareMap _).smooth).differentiable (by simp) q)
        ((contMDiff_snd.comp (hG.comp (S'.contMDiff_plaque c))).contDiff.differentiable (by simp) q)
        (fun p hp => congrArg Prod.snd ((hf c' _ (hρ _ hp)).trans (congrArg G (hc p hp).symm))) hq
    exact e ▸ hup c q hq⟩
  have h2 : ∀ c', (unitSquare.domRestrict ((turn D H').plaque c'),
      Arrow.mk (D.colouring.coupon c')) = (G ∘ unitSquare.domRestrict ((turn S H).plaque (f c')),
        Arrow.mk (S.colouring.coupon (f c'))) := fun c' =>
    Prod.ext (funext fun q => hf c' _ (hρ _ q.2)) (hf' c')
  refine ⟨turn D H', hH ▸ Prod.ext (congrArg Prod.fst hD :) (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨c', rfl⟩
    exact ⟨_, ⟨f c', rfl⟩, (h2 c').symm⟩
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    have hw : (G ∘ unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)) ∈
        D.figure.2 := hD ▸ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨c', hc'⟩ := hw
    have hq : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    have h3 : ∀ c, S.plaque c (0, 0) ∈ S.support := fun c =>
      Or.inr (mem_iUnion.2 ⟨c, _, hq, rfl⟩)
    obtain ⟨rfl, -⟩ := S.plaque_injective (f c') c _ _ hq hq (hGS (h3 _) (h3 c)
      ((hf c' _ hq).symm.trans (congrArg (fun w => w.1 ⟨_, hq⟩) hc')))
    exact ⟨c', h2 c'⟩

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} [T2Space M]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

variable (Ψ : SkeinSystem k θ E P) (hP : IsFineBasisOn U P) {S S' : SurfaceDiagram U A B}

/-- The values of lists of cuts do not depend on the parameters of the coupons. -/
theorem cutValue_eq_of_forgetParameters_eq
    (h : forgetParameters S.figure = forgetParameters S'.figure) {b : ℝ}
    {Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hZ : Z.IsSection S.figure b)
    (hZ' : Z.IsSection S'.figure b) : ∀ {l : List (Opens M × ℝ)} {a : ℝ}
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hX : X.IsSection S.figure a)
    (hX' : X.IsSection S'.figure a) (hl : S.IsCutList P a l b) (hl' : S'.IsCutList P a l b),
    Ψ.cutValue hP hX hZ hl = Ψ.cutValue hP hX' hZ' hl'
  | [], a, X, hX, hX', hl, _ => by
    obtain rfl : a = b := hl
    exact (Ψ.cutValue_nil hP hX hZ).trans (Ψ.cutValue_nil hP hX' hZ').symm
  | (W, c) :: l, a, X, hX, hX', hl, hl' => by
    obtain ⟨hW, h0, hac, hc, hca, hcc, hover, h₂⟩ := id hl
    obtain ⟨-, -, -, -, hca', hcc', hover', h₂'⟩ := id hl'
    obtain ⟨Y, hY⟩ := hcc.exists_isSection ⟨h0.trans hac.le, hc⟩
    have hY' : Y.IsSection S'.figure c := isSection_of_forgetParameters_eq hY h
    have hXW := hX.mem_of_slab hover ⟨le_rfl, hac.le⟩
    have hYW := hY.mem_of_slab hover ⟨hac.le, le_rfl⟩
    obtain ⟨T, hT⟩ := S.exists_figure_eq_slabPart hca hcc h0 hac hc (W := W) hover
      (X := X.restrict W hXW) (Y := Y.restrict W hYW) hX hY
    obtain ⟨T', hT'⟩ := S'.exists_figure_eq_slabPart hca' hcc' h0 hac hc (W := W) hover'
      (X := X.restrict W hXW) (Y := Y.restrict W hYW) hX' hY'
    have hTT : SkeinCat.homMk k θ T = SkeinCat.homMk k θ T' :=
      SkeinCat.homMk_eq_of_forgetParameters_eq k θ (by
        rw [hT, hT', forgetParameters_slabPart, h, forgetParameters_slabPart])
    have h₁ : S.IsCutList P a [(W, c)] c := ⟨hW, h0, hac, hc, hca, hcc, hover, rfl⟩
    have h₁' : S'.IsCutList P a [(W, c)] c := ⟨hW, h0, hac, hc, hca', hcc', hover', rfl⟩
    refine (Ψ.cutValue_append hP hX hZ (l₁ := [(W, c)]) (l₂ := l) hY h₁ h₂ hl).trans
      (Eq.trans ?_ (Ψ.cutValue_append hP hX' hZ' (l₁ := [(W, c)]) (l₂ := l) hY' h₁' h₂' _).symm)
    rw [cutValue_eq_of_forgetParameters_eq h hZ hZ' hY hY' h₂ h₂',
      Ψ.cutValue_singleton hP hX hY T hT h₁, Ψ.cutValue_singleton hP hX' hY' T' hT' h₁',
      Ψ.chainValue_single hP, Ψ.chainValue_single hP, hTT]

/-- **The values of lists of regular levels do not depend on the parameters of the coupons.** -/
theorem hasValue_of_forgetParameters_eq
    (h : forgetParameters S.figure = forgetParameters S'.figure) {l : List (Opens M × ℝ)}
    {v : Ψ.base hP A ⟶ Ψ.base hP B} (hv : Ψ.HasValue hP S l v) : Ψ.HasValue hP S' l v := by
  obtain ⟨V, ε, hR, hv⟩ := hv
  have hR' : S'.IsRoom P l V ε :=
    ⟨isSlabList_of_forgetParameters_eq h (fun _ => isRegularLevel_of_forgetParameters_eq h)
        hR.isSlabList, hR.pos, hR.gap,
      fun p hp hp1 t ht => isRegularLevel_of_forgetParameters_eq h (hR.regular p hp hp1 t ht),
      hR.member, hR.le, support_eq_of_forgetParameters_eq h ▸ hR.band⟩
  refine ⟨V, ε, hR', fun δ hδ D' hD' => ?_⟩
  obtain ⟨F, K, hF, hK, hFD', hKp⟩ := hD'.motion
  obtain ⟨D, -, hFD⟩ := S.exists_isomorphic_of_horizontalMotion hF hK
  have hDD' : forgetParameters D'.figure = forgetParameters D.figure := by
    rw [hFD', hFD, forgetParameters_mapSpace, ← h, forgetParameters_mapSpace]
  have hD : S.IsStraightened P l V δ D :=
    ⟨isSlabList_of_forgetParameters_eq hDD' (fun _ => isCut_of_forgetParameters_eq hDD')
      hD'.isCutList, F, K, hF, hK, hFD, hKp⟩
  exact (cutValue_eq_of_forgetParameters_eq Ψ hP hDD' _ _ _ _ _ _).trans (hv δ hδ D hD)

end FurtherNotions.SurfaceDeformation

end
