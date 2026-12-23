/-
Framed tangles without disks are carried to drawn ones.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Moved
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.RibbonIsotopy
import Canon.Lemmas.StatementNotions.KirbyOperations
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnDisks
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnExists
import Canon.Lemmas.StatementNotions.RelativeCobordism.PresentedUndotted
import Canon.Lemmas.Tangle.ProductFreeIsotopy

/-!
# Framed tangles without disks are drawable

Every framed tangle is isotopic to one that is drawn by a diagram.  The end points of the latter are
moved by a planar isotopy to those of the former; then the isotopy can be taken with compact support
in the open box.

## Main results

* `Kirby.exists_draws_freeEndIsotopic`: the drawn tangle.
* `Kirby.isDrawable_of_hasVerticalEnds`: a framed tangle in normal form near its ends is drawable.
-/

open Function Metric Set TangleB Manifold StatementNotions StatementNotions.KirbyDrawing
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c b d : ℕ} {T : FramedTangleB a c} {K : FramedTangleB b d}

/-- A map that carries the directions and the framing of a framed tangle to those of another one
carries the half planes. -/
theorem image_halfPlanes {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Injective f)
    (ho : pushPair f '' T.orientedCarrier = K.orientedCarrier)
    (hF : pushPair f '' T.framing = K.framing) : pushPair f '' halfPlanes T = halfPlanes K := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, ⟨ν, v, hν, hv, s, r, hs, e⟩, rfl⟩
    refine ⟨_, _, hF.subset ⟨_, hν, rfl⟩, ho.subset ⟨_, hv, rfl⟩, s, r, hs, ?_⟩
    simp only [pushPair, e, map_add, map_smul]
  · rintro ⟨_, _⟩ ⟨_, _, hν, hv, s, r, hs, rfl⟩
    obtain ⟨⟨p, ν⟩, hν', e⟩ := hF.symm.subset hν
    obtain ⟨⟨p', v⟩, hv', e'⟩ := ho.symm.subset hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e'
    obtain rfl := hf e₁
    exact ⟨(p', s • ν + r • v), ⟨ν, v, hν', hv', s, r, hs, rfl⟩, by simp [pushPair]⟩

theorem numDots_eraseDots {p q : ℕ} (D : KirbyDiagram p q) :
    numDots (KirbyReading.eraseDots D) = 0 := by
  have h : ∀ {p q : ℕ} (h : p = q), numDots (KirbyDiagram.strands h) = 0 := fun h => by
    subst h
    rfl
  induction D with
  | comp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ => simp [KirbyReading.eraseDots, numDots, ih₁, ih₂]
  | ring n => simp [KirbyReading.eraseDots, KirbyDiagram.meridianCircle, numDots, h]
  | _ => rfl

/-- **Every framed tangle is isotopic to one that a diagram draws**, with vertical ends. -/
theorem exists_draws_freeEndIsotopic (T : FramedTangleB a c) :
    ∃ (p q : ℕ) (D : KirbyDiagram p q) (K : KirbyTangle a c 0), Draws D K ∧
      K.toTangleB.HasVerticalEnds ∧ K.toFramedTangleB.FreeEndIsotopic T := by
  obtain ⟨f, hf⟩ := FT.exists_classFunctor_map_eq (v := RibbonCat.ofList T.botWord)
    (w := RibbonCat.ofList T.topWord) (FramedHom.mk T ⟨rfl, rfl⟩)
  obtain ⟨p, q, D, -, -, h⟩ := KirbyReading.exists_draws f
  rw [hf] at h
  obtain ⟨a', c', m, K, hD, hv, hK⟩ := h.eraseDots.exists_draws
  obtain rfl : 0 = m := (numDots_eraseDots D).symm.trans hD.numDots_eq
  have hT := FramedHom.isClassOf_mk T ⟨rfl, rfl⟩
  replace hK := hK.of_freeEndIsotopic
    K.isReparam_eraseDots.symm.fixedEndIsotopic.isotopic.freeEndIsotopic
  obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hK hT
  exact ⟨p, q, _, K, hD, hv, FramedHom.IsClassOf.freeEndIsotopic hK hT⟩

/-- **Framed tangles in normal form near their ends are drawable.** -/
theorem isDrawable_of_hasVerticalEnds (hv : T.toTangleB.HasVerticalEnds)
    (hb : T.HasBlackboardEnds) : IsDrawable T ∅ := by
  obtain ⟨p, q, D, K, hD, hK, hT⟩ := exists_draws_freeEndIsotopic T
  -- the box of `T`
  have hf := FramedTangleB.isIncrDiffeo_const_mul (div_pos T.width_pos K.width_pos)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (div_pos T.height_pos K.height_pos)
  have hR := K.isRescaling_rescale hf hg (mul_zero _) (mul_zero _)
  have hD' := hD.planarIsotopy (isPlanarIsotopic_of_isReparam (hasRegularProjection_of_draws hD) hR
    (.refl _) rfl)
  set R := K.rescale hf hg (mul_zero _) (mul_zero _)
  have hRv : R.toTangleB.HasVerticalEnds := hK.rescale hf hg (mul_zero _) (mul_zero _)
  have hw : R.width = T.width := div_mul_cancel₀ _ K.width_pos.ne'
  have hh : R.height = T.height := div_mul_cancel₀ _ K.height_pos.ne'
  have hRT : R.toFramedTangleB.FreeEndIsotopic T :=
    (K.toFramedTangleB.isotopic_rescale hf hg (mul_zero _)
      (mul_zero _)).freeEndIsotopic.symm.trans hT
  obtain ⟨χ, hχ, hlo, hhi, hi⟩ := hRT.exists_xShear_fixedEndIsotopic hw hh
  have hRL := KirbyTangle.isPlanarIsotopic_xShear (hasRegularProjection_of_draws hD') hχ
  set L := R.xShear hχ
  have hLv : L.toTangleB.HasVerticalEnds := by
    exact hRv.xShear hχ (div_pos R.height_pos three_pos) hlo fun x z hz => hhi x z (by linarith)
  obtain ⟨Θ, -, hΘ, -, ho, hF, -⟩ :=
    FurtherNotions.RelativeHandlebody.exists_supportedFamily_of_isInnerIsotopic
      (FramedTangleB.IsInnerIsotopic.of_fixedEndIsotopic hi.symm hv hLv hb
        L.isBlackboard.hasBlackboardEnds)
  exact ⟨p, q, D, a, c, 0, L, hD'.planarIsotopy hRL, hLv, hi.toTangleB.width_eq,
    hi.toTangleB.height_eq, Θ, hΘ, ho, image_halfPlanes (hΘ.bijective 1).1 ho hF, by simp⟩

end Kirby

end
