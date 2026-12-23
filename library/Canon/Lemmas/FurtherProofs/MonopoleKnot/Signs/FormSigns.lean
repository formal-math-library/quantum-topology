/-
Signs of operators on one-forms and diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedTwice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartSymbols

/-!
# Signs of operators on one-forms

The linearised monopole equations are a sum of an operator on one-forms and of a complex linear one,
up to terms of order zero.  So their signs are those of operators on one-forms, which have nothing
to do with the spin-c structure.  They are given for all metrics.

A diffeomorphism carries operators on one-forms along.  If the classes of operators correspond, then
the signs agree up to one factor, which is the same for all metrics.  The factors of diffeomorphisms
multiply.

## Main definitions

* `FurtherProofs.MonopoleKnot.FormSigns T`: classes of operators on one-forms, with signs.
* `FurtherProofs.MonopoleKnot.FormSigns.AgreesAlong o o' j c`: the signs agree along `j` up to
  the factor `c`.

## Main results

* `FurtherProofs.MonopoleKnot.FormSigns.exists_agreesAlong`: **the factor** exists.
* `FurtherProofs.MonopoleKnot.FormSigns.AgreesAlong.unique`,
  `FurtherProofs.MonopoleKnot.FormSigns.AgreesAlong.trans`,
  `FurtherProofs.MonopoleKnot.FormSigns.AgreesAlong.eq_one`: its laws.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L] [ChartedSpace H'' L]
  [IsManifold I'' ∞ L] [MeasurableSpace L] [BorelSpace L]

/-- **Classes of operators on one-forms**, with signs, for all metrics. -/
structure FormSigns (T : MetricFrame I M 4) where
  /-- The operators for a metric. -/
  operators : T.Metric → Set ((trivial T ℝ).forms.jets →L[ℝ]
    Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)
  /-- Their signs. -/
  sign : T.Metric → BorderFunction (trivial T ℝ).forms.jets
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)
  orientsMoving : OrientsMoving formOperator operators sign

variable {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {T'' : MetricFrame I'' L 4}
  {j : OpenPartialHomeomorph N M} {j' : OpenPartialHomeomorph L N}

namespace FormSigns

/-- The operators correspond along the diffeomorphism `j`, and their signs agree up to the factor
`c`, for all metrics. -/
structure AgreesAlong (o : FormSigns T) (o' : FormSigns T') (j : OpenPartialHomeomorph N M)
    (c : ℤˣ) : Prop where
  exists_isEquivalence : ∃ K, (trivial T' ℝ).IsEquivalence (trivial T ℝ) j (fun _ => .refl ℝ ℝ) K
  comp_comp_mem {G : T.Metric} {G' : T'.Metric} {a b} :
    (T'.stretch G'.toStretch).IsIsometry (T.stretch G.toStretch) j →
      CarriesForms a b j (fun _ => .refl ℝ ℝ) G G' → ∀ D ∈ o.operators G,
        b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap ∈ o'.operators G'
  isMultiple {G : T.Metric} {G' : T'.Metric} {a b} :
    (T'.stretch G'.toStretch).IsIsometry (T.stretch G.toStretch) j →
      CarriesForms a b j (fun _ => .refl ℝ ℝ) G G' →
        IsMultiple c (o.operators G) (o.sign G) ((o'.sign G').carried a.symm b.symm)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {o : FormSigns T} {o' : FormSigns T'} {o'' : FormSigns T''}
  {c c' : ℤˣ}

/-- **Signs agree along a diffeomorphism** up to one factor, if the operators correspond. -/
theorem exists_agreesAlong {K : Set N}
    (h : (trivial T' ℝ).IsEquivalence (trivial T ℝ) j (fun _ => .refl ℝ ℝ) K)
    (hj : ∀ {G : T.Metric} {a b}, CarriesForms a b j (fun _ => .refl ℝ ℝ) G (h.comap G) →
      ∀ D ∈ o.operators G, b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap ∈
        o'.operators (h.comap G)) : ∃ c : ℤˣ, o.AgreesAlong o' j c := by
  obtain ⟨c, hc, h1⟩ := h.exists_isMultiple (hs := continuous_formSymbol) o.orientsMoving
    o'.orientsMoving hj
  refine ⟨⟨c, c, hc, hc⟩, ⟨K, h⟩, fun hG hab => ?_, fun hG hab => ?_⟩
  · obtain rfl := h.comap_eq hG
    exact hj hab
  · obtain rfl := h.comap_eq hG
    exact h1 hab

namespace AgreesAlong

/-- The factor is unique. -/
theorem unique (h : o.AgreesAlong o' j c) (h' : o.AgreesAlong o' j c') : c = c' := by
  obtain ⟨K, hj⟩ := h.exists_isEquivalence
  obtain ⟨a, ha⟩ := hj.exists_carriesForms
  obtain ⟨b, hb⟩ := ha 1
  exact Units.ext <| (h.isMultiple (hj.isIsometry_comap 1) hb).unique
    (h'.isMultiple (hj.isIsometry_comap 1) hb) (o.orientsMoving.orients 1)
      (o.orientsMoving.isOperatorClass 1)

/-- **The factors multiply** if diffeomorphisms are composed. -/
theorem trans [BoundarylessManifold I'' L] [SigmaCompactSpace L] [T2Space L]
    (h : o.AgreesAlong o' j c) (h' : o'.AgreesAlong o'' j' c')
    (hj : ∃ K, (trivial T'' ℝ).IsEquivalence (trivial T ℝ) (j'.trans j) (fun _ => .refl ℝ ℝ) K) :
    o.AgreesAlong o'' (j'.trans j) (c' * c) := by
  obtain ⟨K, k⟩ := h.exists_isEquivalence
  obtain ⟨K', k'⟩ := h'.exists_isEquivalence
  obtain ⟨a, ha⟩ := k.exists_carriesForms
  obtain ⟨a', ha'⟩ := k'.exists_carriesForms
  obtain ⟨K'', k''⟩ := hj
  have h1 {G : T.Metric} {G'' : T''.Metric} {e f}
      (hG : (T''.stretch G''.toStretch).IsIsometry (T.stretch G.toStretch) (j'.trans j))
      (hef : CarriesForms e f (j'.trans j) (fun _ => .refl ℝ ℝ) G G'') : ∃ b b',
        CarriesForms a b j (fun _ => .refl ℝ ℝ) G (k.comap G) ∧
        CarriesForms a' b' j' (fun _ => .refl ℝ ℝ) (k.comap G) G'' ∧
        (T''.stretch G''.toStretch).IsIsometry (T'.stretch (k.comap G).toStretch) j' ∧
        a.trans a' = e ∧ b.trans b' = f := by
    have h2 := k.isIsometry_comap G
    have h3 := k'.isIsometry_comap (k.comap G)
    obtain rfl : k'.comap (k.comap G) = G'' :=
      (k''.comap_eq (h3.trans h2)).symm.trans (k''.comap_eq hG)
    obtain ⟨b, hb⟩ := ha G
    obtain ⟨b', hb'⟩ := ha' (k.comap G)
    exact ⟨b, b', hb, hb', h3, (hb.trans hb' k.source_eq k'.source_eq h2 h3).unique hef⟩
  refine ⟨⟨K'', k''⟩, fun hG hef => ?_, fun hG hef => ?_⟩
  · obtain ⟨b, b', hb, hb', hG', rfl, rfl⟩ := h1 hG hef
    exact fun D hD => h'.comp_comp_mem hG' hb' _ (h.comp_comp_mem (k.isIsometry_comap _) hb D hD)
  · obtain ⟨b, b', hb, hb', hG', rfl, rfl⟩ := h1 hG hef
    rw [Units.val_mul]
    exact (h.isMultiple (k.isIsometry_comap _) hb).carried_trans (h'.isMultiple hG' hb')
      (h.comp_comp_mem (k.isIsometry_comap _) hb)

/-- The factor of the identity. -/
theorem eq_one (h : o.AgreesAlong o (.refl M) c) : c = 1 := by
  have h1 := h.trans h (by simpa using h.exists_isEquivalence)
  rw [OpenPartialHomeomorph.refl_trans] at h1
  exact mul_eq_left.1 (h1.unique h)

end AgreesAlong

end FormSigns

end FurtherProofs.MonopoleKnot
