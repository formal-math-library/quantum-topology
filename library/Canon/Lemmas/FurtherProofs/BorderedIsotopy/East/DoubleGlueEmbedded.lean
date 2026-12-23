/-
The glued curves of two merging sheets of a twisted curve are embedded.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueEmbedded
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.CurveIndex
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitCurve
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoublePair

/-!
# The glued curves of a twisted curve are embedded

Gluing the double cover into two sheets does not lower the ramification over the open strip.  If the
index of the glued class is one more than that of an embedded twisted curve with as many levels on
the old source, the adjunction leaves no room for double points or critical points: a simple twisted
curve on the glued surface is then embedded.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.ramification_le`: the ramification does not drop.
* `BorderedFloer.Isotopy.East.DoublePair.isCurve_of_isGlued`: the glued curve is embedded.
* `BorderedFloer.Isotopy.East.DoublePair.eventually_isCurve`: so it is at all small parameters.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover AlgebraicTopology FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East
open Strips.East.DoublePair (gluedProj)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {D : DoublePair M t₀}
  {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ}
  {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ}
  {i : X → X'} {j : ℂ → X'}
  {Js K : H.StructureFamily} {x y : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}
  {E' : Set X'} {U : X' → H.Surface}

/-- **The ramification does not drop.** -/
theorem ramification_le [CompactSpace X] (h : D.IsGlued b β s f i j)
    (hw : let w := M.data.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        @BorderedRiemannSurface X _ C ∧ @IsStripMap X _ C w Pm Pp)
    (hP : Pm.ncard = H.genus)
    (hU : IsSimpleCurve H K x y ρs (i '' Pm) (i '' Pp) E' U (gluedProj f)) :
    ramification H.1 Pm Pp (M.data.deform b) {w | w.re ∈ Ioo (0 : ℝ) 1} ≤
      ramification H.1 (i '' Pm) (i '' Pp) (gluedProj f) {w | w.re ∈ Ioo (0 : ℝ) 1} := by
  classical
  obtain ⟨d, hd, -, hle, -, B, hB, hBd⟩ :=
    hw.elim fun C hC => @IsStripMap.exists_degree X _ C _ _ _ hC.2 hC.1 _
  obtain rfl : d = H.genus := hd ▸ hP
  obtain ⟨-, -, hfin⟩ := hU.fibre_bounds
  set S := {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1}
  set T := ((hB.union hfin).inter_of_left S).toFinset with hT
  have hsub : (T : Set ℂ) ⊆ S := fun w hw => by
    rw [hT, Finite.coe_toFinset] at hw
    exact hw.2
  rw [ramification, ramification, finsum_mem_eq_sum_of_subset _ ?_ hsub,
    finsum_mem_eq_sum_of_subset _ ?_ hsub]
  · exact Finset.sum_le_sum fun w hw => Nat.sub_le_sub_left
      (h.ncard_fibre_le (hle w (Ioo_subset_Icc_self (hsub hw))).1) _
  · rintro w ⟨hw, hne⟩
    rw [hT, Finite.coe_toFinset]
    refine ⟨.inr ⟨Ioo_subset_Icc_self hw, fun heq => hne ?_⟩, hw⟩
    show _ - _ = _
    rw [heq, Nat.sub_self]
  · rintro w ⟨hw, hne⟩
    rw [hT, Finite.coe_toFinset]
    refine ⟨.inl (by_contra fun hwB => hne ?_), hw⟩
    show _ - _ = _
    rw [hBd w (Ioo_subset_Icc_self hw) hwB, Nat.sub_self]

/-- **The glued curve is embedded.**  A simple curve on the glued surface in a class of index one
more than that of an embedded curve on the old source with as many levels is embedded. -/
theorem isCurve_of_isGlued (h : D.IsGlued b β s f i j)
    (hw : let w := M.data.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        @BorderedRiemannSurface X _ C ∧ @IsStripMap X _ C w Pm Pp)
    (hV : V ∈ 𝓝 H.puncture) {A : H.Surface → ℂ} (hA : IsAngularField H A)
    (hJs : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hc : H.IsCurve Js x y ρs' Pm Pp E u v) (hn : H.IsDomain Pm Pp u v n)
    (hU : IsSimpleCurve H K x y ρs (i '' Pm) (i '' Pp) E' U (gluedProj f))
    (hnU : H.IsDomain (i '' Pm) (i '' Pp) U (gluedProj f) n) (hlen : ρs.length = ρs'.length)
    (hindex : H.embeddedIndex x y n ρs = H.embeddedIndex x y n ρs' + 1)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) :
    H.IsCurve K x y ρs (i '' Pm) (i '' Pp) E' U (gluedProj f) := by
  have hs := isSimpleCurve_of_isCurve hc
  have := hc.source.1
  have := hc.source.2
  obtain ⟨D₀, hid₀, hD₀⟩ := hs.exists_embeddedIndex_eq hV hJs hA hn
  obtain ⟨D₁, hid₁, hD₁⟩ := hU.exists_embeddedIndex_eq hV hK hA hnU
  obtain rfl : D₀ = 0 := hD₀.2 ⟨hc.embedded, fun _ _ e he z hz ht _ =>
    ((hc.holomorphic e he).2.2 z ⟨hz, ht⟩).2⟩
  have hP := hs.ncard_bot
  have hle := ramification_le h hw hP hU
  have hχ := hw.elim fun C hC => @eulerCharacteristic_eq_of_isStripMap
    k Z H X _ C Pm Pp _ hC.1 _ hC.2 hP
  have hχ₀ := hs.eulerCharacteristic_eq
  rw [hid₀, hid₁, hlen] at hindex
  push_cast at hindex
  set R := ramification H.1 (i '' Pm) (i '' Pp) (gluedProj f) {w | w.re ∈ Ioo (0 : ℝ) 1}
  set R₀ := ramification H.1 Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1}
  have hkey : ((R + 2 * D₁ : ℕ) : ℚ) = ((R₀ + 1 : ℕ) : ℚ) := by
    push_cast
    linarith
  have hkey' : R + 2 * D₁ = R₀ + 1 := by exact_mod_cast hkey
  obtain ⟨hinj, himm⟩ := hD₁.1 (by omega)
  exact hU.isCurve hinj himm hne

variable (D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The glued curves near the degenerate curve are embedded.** -/
theorem eventually_isCurve (hV : V ∈ 𝓝 H.puncture) {A : H.Surface → ℂ} (hA : IsAngularField H A)
    (hJs : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hc : H.IsCurve Js x y ρs' Pm Pp E u v) (hn : H.IsDomain Pm Pp u v n)
    (hlen : ρs.length = ρs'.length)
    (hindex : H.embeddedIndex x y n ρs = H.embeddedIndex x y n ρs' + 1)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) (η₀ : Fin M.cover.size → TR.StripSections 1 p) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
      ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
        (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
      ∀ (E' : Set X') (U : X' → H.Surface),
        IsSimpleCurve H (J a.2.1.1) x y ρs (i '' Pm) (i '' Pp) E' U (gluedProj f) →
        H.IsDomain (i '' Pm) (i '' Pp) U (gluedProj f) n →
        H.IsCurve (J a.2.1.1) x y ρs (i '' Pm) (i '' Pp) E' U (gluedProj f) := by
  have hs := isSimpleCurve_of_isCurve hc
  have := hc.source.1
  have := hc.source.2
  have hz : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.1) (𝓝 ((0 : ℝ × ℝ), (M.base, η₀)))
      (𝓝 M.base) := (continuous_fst.comp continuous_snd).continuousAt.tendsto
  filter_upwards [hz.eventually ((continuous_fst.tendsto M.base).eventually
      (M.isOpen_params.1.mem_nhds M.isOpen_params.2.1)),
    hz.eventually ((continuous_snd.tendsto M.base).eventually
      (M.data.eventually_exists_adapted hs.isStripMap))]
    with a hU₀ hw β X' _ _ f i j h E' U hU hnU
  exact isCurve_of_isGlued h (hw.imp fun C hC =>
      ⟨@BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC.1, hC.2⟩) hV hA hJs
    (M.split _ hU₀) hc hn hU hnU hlen hindex hne

end BorderedFloer.Isotopy.East.DoublePair

end
