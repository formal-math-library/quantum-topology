import Canon.Lemmas.Links2.BordismCut
import Canon.Lemmas.Links2.Proofs.Morse.Adapted
import Canon.Lemmas.Links2.Proofs.TwoDim.Hom
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CutHalves
import Canon.Published2.BordismCut

/-!
# The two halves of a surface at a regular level

The official halves of a surface at a regular level of an adapted Morse function are halves in the
sense of the proofs: the two pieces, the level and the inclusions are the same.

The official notion asks for more. Halves in the sense of the proofs are official exactly when their
pieces are glued smoothly along the level and the function has one critical point on either side of
the level and none on it.
-/

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff
open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

namespace Published2.Links.TwoDim

open Bordism BordismB

section Gluing

variable {X Y mid : Canon.ClosedOrientedManifold 1} {W : Canon.Bordism X Y}
  {L : Canon.Bordism X mid} {U : Canon.Bordism mid Y}
  {j₁ : (official L).carrier → (official W).carrier}
  {j₂ : (official U).carrier → (official W).carrier}
  {F : AdaptedMorseFunction (official W)} {t : ℝ}

/-- A bordism with an official adapted Morse function with one critical point has a standard Morse
function of the proofs with one critical point. -/
theorem exists_isStandardMorse {X Y : Canon.ClosedOrientedManifold 1} {V : Canon.Bordism X Y}
    (h : ∃ g : AdaptedMorseFunction (official V),
      ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun x) :
    ∃ g, Canon.TQFT.IsStandardMorse V g ∧
      ∃ z, {q | Canon.IsCriticalPoint (Canon.collarModel 1) g q} = {z} := by
  obtain ⟨g, z, hz, hu⟩ := h
  obtain ⟨g', hg', hmod, -⟩ := Canon.Bordism.exists_isStandardMorse_isModification
    ((Morse.isAdaptedMorseFunction_iff V _).2 ⟨g, rfl⟩) isOpen_univ
    (subset_univ _) (subset_univ _) (subset_univ _) finite_empty fun _ _ => notMem_empty _
  let φ := officialDiffeomorph V
  refine ⟨g', hg', φ.symm z, ?_⟩
  ext q
  refine ((hmod.isCriticalPoint_iff q).trans (Canon.isCriticalPoint_comp_diffeomorph_iff φ)).trans
    ⟨fun hq => φ.eq_symm_apply.2 (hu _ hq), fun hq => ?_⟩
  rw [mem_singleton_iff.1 hq]
  exact (φ.apply_symm_apply z).symm ▸ hz

variable (hG : IsGluing (official L) (official U) (official W) j₁ j₂)
  (h₁ : range j₁ = {x | F.toFun x ≤ t}) (h₂ : range j₂ = {x | t ≤ F.toFun x})
  (hL : ∃ g : AdaptedMorseFunction (official L), ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun x)
  (hU : ∃ g : AdaptedMorseFunction (official U), ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun x)

include hG in
/-- The inclusion of the first piece of a gluing is an embedding. -/
theorem isEmbedding_left : IsEmbedding ((officialPoint W).symm ∘ j₁ ∘ officialPoint L) :=
  (officialDiffeomorph W).symm.toHomeomorph.isEmbedding.comp
    ((hG.continuous_left.isClosedEmbedding hG.injective_left).isEmbedding.comp
      (officialDiffeomorph L).toHomeomorph.isEmbedding)

include hG in
/-- The inclusion of the second piece of a gluing is an embedding. -/
theorem isEmbedding_right : IsEmbedding ((officialPoint W).symm ∘ j₂ ∘ officialPoint U) :=
  (officialDiffeomorph W).symm.toHomeomorph.isEmbedding.comp
    ((hG.continuous_right.isClosedEmbedding hG.injective_right).isEmbedding.comp
      (officialDiffeomorph U).toHomeomorph.isEmbedding)

/-- The image of a map between bordisms, read in the proofs. -/
theorem range_officialPoint {V : Canon.Bordism X Y} {X' Y' : Canon.ClosedOrientedManifold 1}
    {K : Canon.Bordism X' Y'} {j : (official K).carrier → (official V).carrier}
    {s : Set (official V).carrier} (h : range j = s) :
    range ((officialPoint V).symm ∘ j ∘ officialPoint K) = officialPoint V ⁻¹' s := by
  rw [← Function.comp_assoc, (officialPoint K).surjective.range_comp, range_comp, h]
  exact (officialPoint V).symm.image_eq_preimage_symm s

/-- A point of the half line with coordinate `0` is the end point. -/
theorem eq_zero_of_apply_eq_zero {s : EuclideanHalfSpace 1} (h : s.1 0 = 0) : s = 0 :=
  Subtype.ext (by ext i; rw [Fin.fin_one_eq_zero i]; exact h)

include hG h₁ h₂ in
/-- The outgoing end of the first piece lies on the level. -/
theorem image_outBoundary_left : (officialPoint W).symm ∘ j₁ ∘ officialPoint L '' L.outBoundary =
    (F.toFun ∘ officialPoint W) ⁻¹' {t} := by
  have key := BordismCut.apply_inclFirst_eq_iff (d := ⟨ofOther mid, official L, official U, j₁, j₂,
    hG⟩) h₁ h₂
  ext w
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine (congrArg F.toFun ((officialPoint W).apply_symm_apply _)).trans
      ((key _).2 ⟨(0, y), rfl, rfl⟩)
  · intro hw
    have hw : F.toFun (officialPoint W w) = t := hw
    obtain ⟨u, hu⟩ := h₁.superset (show F.toFun (officialPoint W w) ≤ t from hw.le)
    obtain ⟨⟨s, y⟩, hs, rfl⟩ := (key u).1 ((congrArg F.toFun hu).trans hw)
    obtain rfl := eq_zero_of_apply_eq_zero hs
    exact ⟨_, ⟨y, rfl⟩, (officialPoint W).symm_apply_eq.2 hu⟩

include hG h₁ h₂ in
/-- The incoming end of the second piece lies on the level. -/
theorem image_inBoundary_right : (officialPoint W).symm ∘ j₂ ∘ officialPoint U '' U.inBoundary =
    (F.toFun ∘ officialPoint W) ⁻¹' {t} := by
  have key := BordismCut.apply_inclSecond_eq_iff (d := ⟨ofOther mid, official L, official U, j₁, j₂,
    hG⟩) h₁ h₂
  ext w
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine (congrArg F.toFun ((officialPoint W).apply_symm_apply _)).trans
      ((key _).2 ⟨(0, y), rfl, rfl⟩)
  · intro hw
    have hw : F.toFun (officialPoint W w) = t := hw
    obtain ⟨u, hu⟩ := h₂.superset (show t ≤ F.toFun (officialPoint W w) from hw.ge)
    obtain ⟨⟨s, y⟩, hs, rfl⟩ := (key u).1 ((congrArg F.toFun hu).trans hw)
    obtain rfl := eq_zero_of_apply_eq_zero hs
    exact ⟨_, ⟨y, rfl⟩, (officialPoint W).symm_apply_eq.2 hu⟩

include hG h₁ h₂ hL hU in
/-- Two bordisms with one critical point each that are glued to the sublevel and the superlevel of
an official adapted Morse function are halves in the sense of the proofs. -/
def halvesOfGluing : Canon.TQFT.Halves W (F.toFun ∘ officialPoint W) t where
  mid := mid
  lower := L
  upper := U
  homMk_eq := (toOfficial 1).map_injective ((Hom.mk_comp_mk_eq_of_isGluing hG).symm.trans
    (officialHom_comp (Canon.Bord.homMk (X := ⟨X⟩) (Y := ⟨mid⟩) L)
      (Canon.Bord.homMk (X := ⟨mid⟩) (Y := ⟨Y⟩) U)).symm)
  exists_lowerFun := exists_isStandardMorse hL
  exists_upperFun := exists_isStandardMorse hU
  lowerVal := (officialPoint W).symm ∘ j₁ ∘ officialPoint L
  upperVal := (officialPoint W).symm ∘ j₂ ∘ officialPoint U
  isEmbedding_lowerVal := isEmbedding_left hG
  isEmbedding_upperVal := isEmbedding_right hG
  range_lowerVal := range_officialPoint h₁
  range_upperVal := range_officialPoint h₂
  lowerVal_inCollar x :=
    let ⟨_, hε, h⟩ := hG.exists_inCollar
    (officialPoint W).symm_apply_eq.2 (h (0, x) hε)
  upperVal_outCollar y :=
    let ⟨_, hε, h⟩ := hG.exists_outCollar
    (officialPoint W).symm_apply_eq.2 (h (0, y) hε)
  lowerVal_outBoundary := image_outBoundary_left hG h₁ h₂
  upperVal_inBoundary := image_inBoundary_right hG h₁ h₂

end Gluing

/-- Being a gluing depends only on the two pieces and the two maps. -/
theorem isGluing_congr {M N P : BordismB.ClosedOrientedManifold 1} {V : BordismB M P}
    {W₁ W₁' : BordismB M N} {W₂ W₂' : BordismB N P} (e₁ : W₁' = W₁) (e₂ : W₂' = W₂)
    {j₁ : W₁.carrier → V.carrier} {j₁' : W₁'.carrier → V.carrier} (h₁ : HEq j₁' j₁)
    {j₂ : W₂.carrier → V.carrier} {j₂' : W₂'.carrier → V.carrier} (h₂ : HEq j₂' j₂)
    (h : IsGluing W₁ W₂ V j₁ j₂) : IsGluing W₁' W₂' V j₁' j₂' := by
  subst e₁ e₂
  cases h₁
  cases h₂
  exact h

/-- Having a Morse function with one critical point depends only on the bordism. -/
theorem exists_adaptedMorseFunction_congr {M N : BordismB.ClosedOrientedManifold 1}
    {V V' : BordismB M N} (e : V' = V)
    (h : ∃ g : AdaptedMorseFunction V, ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun x) :
    ∃ g : AdaptedMorseFunction V', ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun x := by
  subst e
  exact h

variable {X Y : Canon.ClosedOrientedManifold 1} {W : Canon.Bordism X Y}
  {F : AdaptedMorseFunction (official W)} {t : ℝ}

/-- **The two halves of a surface.** Official halves are halves in the sense of the proofs, with the
same middle manifold, the same pieces and the same inclusions. -/
def ofOfficialHalves (H : BordismCut.Halves F t) :
    Canon.TQFT.Halves W (F.toFun ∘ officialPoint W) t :=
  halvesOfGluing (mid := H.cut.toOther) (L := ofOfficial H.first) (U := ofOfficial H.second)
    (j₁ := H.inclFirst) (j₂ := H.inclSecond)
    (isGluing_congr (official_ofOfficial H.first) (official_ofOfficial H.second) HEq.rfl HEq.rfl
      H.isGluing) H.range_inclFirst H.range_inclSecond
    (exists_adaptedMorseFunction_congr (official_ofOfficial H.first) ⟨H.lower, H.existsUnique_lower⟩)
    (exists_adaptedMorseFunction_congr (official_ofOfficial H.second)
      ⟨H.upper, H.existsUnique_upper⟩)

/-- The halves of a gluing depend only on the two pieces and the two maps. -/
theorem halvesOfGluing_congr {mid : Canon.ClosedOrientedManifold 1} {L L' : Canon.Bordism X mid}
    {U U' : Canon.Bordism mid Y} (eL : L' = L) (eU : U' = U)
    {j₁ : (official L).carrier → (official W).carrier}
    {j₁' : (official L').carrier → (official W).carrier} (h₁ : HEq j₁' j₁)
    {j₂ : (official U).carrier → (official W).carrier}
    {j₂' : (official U').carrier → (official W).carrier} (h₂ : HEq j₂' j₂) (hG hG' h h' k k' hL hL' hU hU') :
    halvesOfGluing (F := F) (t := t) (L := L') (U := U') (j₁ := j₁') (j₂ := j₂') hG' h' k' hL' hU' =
      halvesOfGluing (F := F) (t := t) (L := L) (U := U) (j₁ := j₁) (j₂ := j₂) hG h k hL hU := by
  subst eL eU
  cases h₁
  cases h₂
  rfl

/-- The image of the inclusion of a half, read officially. -/
theorem range_comp_officialPoint {X' Y' : Canon.ClosedOrientedManifold 1} {K : Canon.Bordism X' Y'}
    {j : K.carrier → W.carrier} {s : Set (official W).carrier} (h : range j = officialPoint W ⁻¹' s) :
    range (officialPoint W ∘ j ∘ (officialPoint K).symm) = s := by
  rw [range_comp, (officialPoint K).symm.surjective.range_comp, h]
  exact image_preimage_eq _ (officialPoint W).surjective

/-- Halves of the proofs are recovered from the gluing that they form. -/
theorem halvesOfGluing_official (K : Canon.TQFT.Halves W (F.toFun ∘ officialPoint W) t)
    (hG : IsGluing (official K.lower) (official K.upper) (official W)
      (officialPoint W ∘ K.lowerVal ∘ (officialPoint K.lower).symm)
      (officialPoint W ∘ K.upperVal ∘ (officialPoint K.upper).symm)) (h₁ h₂ hL hU) :
    halvesOfGluing (F := F) (t := t) hG h₁ h₂ hL hU = K := by
  have e₁ : (officialPoint W).symm ∘ (officialPoint W ∘ K.lowerVal ∘ (officialPoint K.lower).symm) ∘
      officialPoint K.lower = K.lowerVal := by
    funext x
    simp
  have e₂ : (officialPoint W).symm ∘ (officialPoint W ∘ K.upperVal ∘ (officialPoint K.upper).symm) ∘
      officialPoint K.upper = K.upperVal := by
    funext x
    simp
  cases K
  simp only [halvesOfGluing, Canon.TQFT.Halves.mk.injEq, heq_eq_eq, true_and]
  exact ⟨e₁, e₂⟩

/-- An adapted Morse function lies strictly between `0` and `1` at an interior point. -/
theorem apply_mem_Ioo {A B : BordismB.ClosedOrientedManifold 1} {V : BordismB A B}
    (g : AdaptedMorseFunction V) {x : V.carrier} (hx : x ∉ (𝓡∂ 2).boundary V.carrier) :
    g.toFun x ∈ Ioo (0 : ℝ) 1 := by
  rw [V.boundary_eq, ← g.preimage_zero, ← g.preimage_one, mem_union, not_or] at hx
  exact ⟨(g.mem_Icc x).1.lt_of_ne' hx.1, (g.mem_Icc x).2.lt_of_ne hx.2⟩

/-- If a surface has official halves at a level, its Morse function has no critical point on the
level, one below it and one above it. -/
theorem existsUnique_isCriticalPoint (H : BordismCut.Halves F t) :
    (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x → F.toFun x ≠ t) ∧
      (∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x ∧ F.toFun x < t) ∧
      ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x ∧ t < F.toFun x := by
  have hreg : ∀ x, F.toFun x = t → ¬ Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x := fun x =>
    BordismCut.not_isCriticalPoint H.isRegularValue
  obtain ⟨p, hp, hpu⟩ := H.existsUnique_lower
  obtain ⟨q, hq, hqu⟩ := H.existsUnique_upper
  have hp' := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (H.lower.isInteriorPoint p hp)
  have hq' := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (H.upper.isInteriorPoint q hq)
  have h0 : 0 < t := by
    have h := (apply_mem_Ioo F fun hb => hp' ((H.isGluing.left_mem_boundary_iff p).1 hb).1).1
    rw [H.apply_inclFirst] at h
    exact (pos_iff_pos_of_mul_pos h).2 (apply_mem_Ioo H.lower hp').1
  have h1 : t < 1 := by
    have h := (apply_mem_Ioo F fun hb => hq' ((H.isGluing.right_mem_boundary_iff q).1 hb).1).2
    rw [H.apply_inclSecond] at h
    nlinarith [(apply_mem_Ioo H.upper hq').2]
  obtain ⟨g, hg, hc⟩ := BordismCut.exists_lower H.range_inclFirst H.range_inclSecond hreg h0
  obtain ⟨g', hg', hc'⟩ := BordismCut.exists_upper H.range_inclFirst H.range_inclSecond hreg h1
  rw [← show H.lower.toFun = g.toFun from funext fun x =>
    mul_left_cancel₀ h0.ne' ((H.apply_inclFirst x).symm.trans (hg x))] at hc
  rw [← show H.upper.toFun = g'.toFun from funext fun x => mul_left_cancel₀ (sub_pos.2 h1).ne'
    (add_left_cancel ((H.apply_inclSecond x).symm.trans (hg' x)))] at hc'
  refine ⟨fun x hx hxt => hreg x hxt hx, ⟨H.inclFirst p, ⟨(hc p).1 hp, ?_⟩, fun x ⟨hx, hxt⟩ => ?_⟩,
    ⟨H.inclSecond q, ⟨(hc' q).1 hq, ?_⟩, fun x ⟨hx, hxt⟩ => ?_⟩⟩
  · exact (H.range_inclFirst.subset (mem_range_self p)).lt_of_ne fun h => hreg _ h ((hc p).1 hp)
  · obtain ⟨w, rfl⟩ := H.range_inclFirst.superset hxt.le
    rw [hpu w ((hc w).2 hx)]
  · exact (H.range_inclSecond.subset (mem_range_self q)).lt_of_ne' fun h => hreg _ h ((hc' q).1 hq)
  · obtain ⟨w, rfl⟩ := H.range_inclSecond.superset hxt.le
    rw [hqu w ((hc' w).2 hx)]

/-- **Which halves of the proofs are official**: those whose pieces are glued smoothly along the
level, if the function has one critical point on either side of the level and none on it. -/
theorem exists_ofOfficialHalves_eq_iff (K : Canon.TQFT.Halves W (F.toFun ∘ officialPoint W) t) :
    (∃ H : BordismCut.Halves F t, ofOfficialHalves H = K) ↔
      IsGluing (official K.lower) (official K.upper) (official W)
        (officialPoint W ∘ K.lowerVal ∘ (officialPoint K.lower).symm)
        (officialPoint W ∘ K.upperVal ∘ (officialPoint K.upper).symm) ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x → F.toFun x ≠ t) ∧
      (∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x ∧ F.toFun x < t) ∧
      ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x ∧ t < F.toFun x := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨isGluing_congr (official_ofOfficial H.first) (official_ofOfficial H.second)
      (heq_of_eq (funext fun x => (officialPoint W).apply_symm_apply (H.inclFirst x)))
      (heq_of_eq (funext fun x => (officialPoint W).apply_symm_apply (H.inclSecond x)))
      H.isGluing, existsUnique_isCriticalPoint H⟩
  · rintro ⟨hG, hne, ⟨p, ⟨hp, hpt⟩, hpu⟩, q, ⟨hq, hqt⟩, hqu⟩
    have hreg : ∀ x, F.toFun x = t → ¬ Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x := fun x hx hc =>
      hne x hc hx
    have h₁ := range_comp_officialPoint (s := {x | F.toFun x ≤ t}) K.range_lowerVal
    have h₂ := range_comp_officialPoint (s := {x | t ≤ F.toFun x}) K.range_upperVal
    let d : Decomposition (official W) := ⟨ofOther K.mid, official K.lower, official K.upper, _, _, hG⟩
    obtain ⟨g, hg, hgc⟩ := BordismCut.exists_lower (d := d) h₁ h₂ hreg ((F.mem_Icc p).1.trans_lt hpt)
    obtain ⟨g', hg', hgc'⟩ := BordismCut.exists_upper (d := d) h₁ h₂ hreg
      (hqt.trans_le (F.mem_Icc q).2)
    obtain ⟨w, rfl⟩ := h₁.superset hpt.le
    obtain ⟨w', rfl⟩ := h₂.superset hqt.le
    have hL : ∃! y, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun y := ⟨w, (hgc w).2 hp, fun y hy => by
      have hy' := (hgc y).1 hy
      exact d.isGluing.injective_left (hpu _ ⟨hy', lt_of_le_of_ne (h₁.subset (mem_range_self y))
        (hne _ hy')⟩)⟩
    have hU : ∃! y, Manifold.IsCriticalPoint (𝓡∂ 2) g'.toFun y := ⟨w', (hgc' w').2 hq, fun y hy => by
      have hy' := (hgc' y).1 hy
      exact d.isGluing.injective_right (hqu _ ⟨hy', lt_of_le_of_ne (h₂.subset (mem_range_self y))
        (hne _ hy').symm⟩)⟩
    exact ⟨⟨⟨d, BordismCut.isRegularValue F.contMDiff_toFun hreg, h₁, h₂⟩, g, g', hg, hg', hL, hU⟩,
      (halvesOfGluing_congr (ofOfficial_official K.lower) (ofOfficial_official K.upper)
        HEq.rfl HEq.rfl hG _ h₁ _ h₂ _ ⟨g, hL⟩ _ ⟨g', hU⟩ _).trans
        (halvesOfGluing_official K hG h₁ h₂ ⟨g, hL⟩ ⟨g', hU⟩)⟩

end Published2.Links.TwoDim
