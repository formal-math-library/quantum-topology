/-
Holomorphic maps that tend to Reeb chords at the punctures are discs.
-/
import Canon.KnotContact.ConormalDGA.Links
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ExponentialEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Data

/-!
# Convergence to the chords

The discs of a Legendrian algebra are the holomorphic maps that are asymptotic to Reeb chords at the
punctures.  `KnotContact.ConeDisc` and `KnotContact.LinkDisc` ask for exponential convergence with
all derivatives.  If the chords are nondegenerate this is no further condition: a holomorphic map
that only tends to the cylinders over the chords, uniformly, converges in this way.

## Main definitions

* `KnotContact.TendsToCylinder`: uniform convergence to a translate of a cylinder.
* `KnotContact.IsPuncturedCurve`: holomorphic maps of the punctured half plane.

## Main results

* `KnotContact.isDisc_iff_tendsToCylinder`
* `KnotContact.exists_coneDisc_iff`, `KnotContact.exists_linkDisc_iff`
-/

open Set Filter Topology Metric Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- Near the end `σ` of the strip at the puncture `x` the map `u` tends to a translate in the
symplectisation of the cylinder `U`, uniformly; covectors are compared with those of `U`. -/
def TendsToCylinder (u : ℂ → Phase) (x σ : ℝ) (U : ℂ → Phase) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Tendsto (fun w => ((u (x + Complex.exp w)).1 - (U w).1,
      ‖(U w).2‖⁻¹ • ((u (x + Complex.exp w)).2 - a • (U w).2)))
    (comap (fun w => σ * w.re) atTop ⊓ 𝓟 endStrip) (𝓝 0)

theorem IsAsymptoticToCylinder.tendsToCylinder {u U : ℂ → Phase} {x σ : ℝ}
    (h : IsAsymptoticToCylinder u x σ U) : TendsToCylinder u x σ U :=
  let ⟨a, ha, h⟩ := h
  ⟨a, ha, h.tendsto.1⟩

theorem TendsToCylinder.exists_tendsto_relDist {u U : ℂ → Phase} {x σ : ℝ}
    (h : TendsToCylinder u x σ U) :
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun w => relDist (u (x + Complex.exp w)) (scaleFibre s (U w)))
      (stripEnd σ) (𝓝 0) := by
  obtain ⟨s, hs, h1⟩ := h
  refine ⟨s, hs, ?_⟩
  have h2 := h1.fst_nhds.norm.add (h1.snd_nhds.norm.const_mul s⁻¹)
  simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, mul_zero, add_zero] at h2
  refine h2.congr fun w => ?_
  simp only [relDist, scaleFibre, norm_smul, norm_inv, norm_norm, mul_inv,
    Real.norm_of_nonneg hs.le, mul_assoc]

variable {L : Set Phase} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}

/-- The map `u` of the half plane without the real points `x i`, listed in increasing order, is
smooth, off the zero section and holomorphic, and sends the boundary into `L`. -/
structure IsPuncturedCurve (J : Phase → Phase →L[ℝ] Phase) (L : Set Phase) (x : Fin k → ℝ)
    (u : ℂ → Phase) : Prop where
  strictMono : StrictMono x
  contDiffOn : ContDiffOn ℝ ∞ u (puncturedHalf x)
  fibre_ne_zero : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0
  holomorphic : ∀ z ∈ puncturedHalf x,
    fderivWithin ℝ u upperHalf z 1 + J (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0
  boundary : ∀ s : ℝ, (∀ i, s ≠ x i) → u s ∈ L

theorem IsPuncturedCurve.isCurve (hu : IsPuncturedCurve J L x u) {D : Set ℂ} (hD : IsOpen D)
    (h : ∀ z ∈ D, ∀ j, z ≠ (x j : ℂ)) : IsCurve J L upperHalf D u where
  isOpen := hD
  contDiffOn := hu.contDiffOn.mono fun z hz => ⟨hz.2, h z hz.1⟩
  mapsTo z hz := hu.fibre_ne_zero z ⟨hz.2, h z hz.1⟩
  holomorphic z hz := hu.holomorphic z ⟨hz.2, h z hz.1⟩
  boundary z hz := by
    have hz0 : z = (z.re : ℂ) := Complex.ext rfl (frontier_upperHalf.subset hz.2)
    rw [hz0]
    exact hu.boundary z.re fun i hi => h z hz.1 i (hz0.trans (congrArg _ hi))

/-- **A holomorphic map that tends to cylinders over nondegenerate chords is a disc**: it converges
exponentially, with all derivatives. -/
theorem isDisc_iff_tendsToCylinder (hJ : IsCylindrical J) (hL : IsLagrangianCone L) {R : ℝ}
    (hR : ∀ y ∈ L, ‖y.1‖ ≤ R) {c : Chord L × Bool} {e : Fin k → Chord L × Bool}
    (hc : c.1.IsNondegenerate) (he : ∀ j, (e j).1.IsNondegenerate) :
    IsDisc L J x u (stripCylinder c) (fun j => stripCylinder (e j)) ↔
      IsPuncturedCurve J L x u ∧ TendsToCylinder u 0 1 (stripCylinder c) ∧
        ∀ j, TendsToCylinder u (x j) (-1) (stripCylinder (e j)) := by
  have hT : ⟨J, fun x => ‖x.2‖⁻¹⟩ ∈ cylindricalTargets J := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨fun h => ⟨⟨h.strictMono, h.contDiffOn, h.fibre_ne_zero, h.holomorphic, h.boundary⟩,
    h.asymptotic_top.tendsToCylinder, fun j => (h.asymptotic j).tendsToCylinder⟩, ?_⟩
  rintro ⟨hu, h0, h⟩
  refine ⟨hu.strictMono, hu.contDiffOn, hu.fibre_ne_zero, hu.holomorphic, hu.boundary, ?_,
    fun j => ?_⟩
  · obtain ⟨s, hs, h1⟩ := h0.exists_tendsto_relDist
    have hl : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ upperHalf ∧ z ≠ ((0 : ℝ) : ℂ) :=
      (eventually_inf_principal.2 (.of_forall fun _ => id)).and
        ((eventually_ne_cobounded _).filter_mono inf_le_left)
    have h2 := tendsto_relDist_map h1 (by simpa using tendsto_log_infinity) hl
    obtain ⟨r, -, hr⟩ := ((hasBasis_cobounded_compl_closedBall (0 : ℂ)).inf_principal
      upperHalf).eventually_iff.1 ((eventually_norm_le hR h2 hl one_pos).and
        ((eventually_all.2 fun j => eventually_ne_cobounded (x j : ℂ)).filter_mono inf_le_left))
    refine isAsymptoticToCylinder_of_tendsto_infinity (r := r) hJ hL hc hT hs
      ⟨hu.isCurve isClosed_closedBall.isOpen_compl fun z hz j hj => ?_, fun z hz => (hr hz).1⟩
      (by simpa using h2)
    exact (hr ⟨hz, hj ▸ (by simp [upperHalf] : (x j : ℂ) ∈ upperHalf)⟩).2 j hj
  · obtain ⟨s, hs, h1⟩ := (h j).exists_tendsto_relDist
    have hl : ∀ᶠ z in 𝓝[upperHalf \ {(x j : ℂ)}] (x j : ℂ), z ∈ upperHalf ∧ z ≠ (x j : ℂ) :=
      self_mem_nhdsWithin
    have h2 := tendsto_relDist_map h1 (tendsto_log_sub _) hl
    have h3 : ∀ᶠ z in 𝓝 (x j : ℂ), ∀ i, i ≠ j → z ≠ (x i : ℂ) := eventually_all.2 fun i =>
      eventually_imp_distrib_left.2 fun hi => eventually_ne_nhds (by
        exact_mod_cast hu.strictMono.injective.ne hi.symm)
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhdsWithin_iff.1 ((eventually_norm_le hR h2 hl one_pos).and
      (h3.filter_mono nhdsWithin_le_nhds))
    refine isAsymptoticToCylinder_of_tendsto hJ hL (he j) hT hr hs
      ⟨hu.isCurve (isOpen_ball.sdiff isClosed_singleton) fun z hz i hi => ?_,
        fun z hz => (h4 ⟨hz.1.1, hz.2, hz.1.2⟩).1⟩ h2
    by_cases hij : i = j
    · exact hz.2 (hij ▸ hi)
    · exact (h4 ⟨hz.1, hi ▸ (by simp [upperHalf] : (x i : ℂ) ∈ upperHalf), hz.2⟩).2 i hij hi

/-- **The discs of the Legendrian algebra of a knot are the holomorphic maps that tend to Reeb
chords at the punctures**, if the chords are nondegenerate: the exponential convergence that
`KnotContact.ConeDisc` asks for follows. -/
theorem exists_coneDisc_iff (hJ : IsCylindrical J) (hK : HasNondegenerateChords K)
    {c : ReebChord K} {q : Fin k → ReebChord K} :
    (∃ D : ConeDisc K J, D.toFun = u ∧ D.positive = c ∧ ∃ h : D.arity = k,
      ∀ i, D.puncture i = x (Fin.cast h i) ∧ D.negative i = q (Fin.cast h i)) ↔
    IsPuncturedCurve J (conormalCone K) x u ∧ TendsToCylinder u 0 1 (chordCylinder c) ∧
      ∀ i, TendsToCylinder u (x i) (-1) (chordCylinder (q i)) := by
  obtain ⟨R, hR⟩ := (((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isBounded).exists_norm_le
  have h1 := isDisc_iff_tendsToCylinder (x := x) (u := u) hJ (isLagrangianCone_conormalCone K)
    (fun y ⟨_, s, hs, _⟩ => hR y.1 ⟨s, hs⟩) (c := (.ofReebChord c, false))
    (e := fun i => (.ofReebChord (q i), false))
    (Chord.isNondegenerate hK.hasMorseChords _) fun i => Chord.isNondegenerate hK.hasMorseChords _
  refine Iff.trans ⟨?_, fun h => ?_⟩ h1
  · rintro ⟨D, rfl, rfl, rfl, h⟩
    obtain rfl : D.puncture = x := funext fun i => (h i).1
    obtain rfl : D.negative = q := funext fun i => (h i).2
    exact D.isDisc
  · exact ⟨⟨k, x, h.strictMono, u, c, q, h.contDiffOn, h.fibre_ne_zero, h.holomorphic, h.boundary,
      isAsymptoticToCylinder_chordCylinder_iff.1 h.asymptotic_top,
      fun i => isAsymptoticToCylinder_chordCylinder_iff.1 (h.asymptotic i), hJ⟩, rfl, rfl, rfl,
      fun i => ⟨rfl, rfl⟩⟩

/-- **The same for the link of the conormal of a knot and a fibre**: the discs `LinkDisc` are the
holomorphic maps that tend to Reeb chords at the punctures, with one positive puncture or two, as
the sources count them. -/
theorem exists_linkDisc_iff {p : Space} (hJ : IsCylindrical J) (hK : HasNondegenerateLinkChords K p)
    {a : LinkChord K p} {q : Fin k → LinkChord K p} {s : Fin k → Bool}
    (hs : (∀ i, s i = false) ∨ a.IsToKnot ∧ ∃ i : Fin k, (i : ℕ) + 1 = k ∧ s i = true ∧
      (q i).IsFromKnot ∧ ∀ j ≠ i, s j = false ∧ (q j).IsPure) :
    (∃ D : LinkDisc K p J, D.toFun = u ∧ D.top = a ∧ ∃ h : D.arity = k,
      ∀ i, D.puncture i = x (Fin.cast h i) ∧ D.chord i = q (Fin.cast h i) ∧
        D.isPositive i = s (Fin.cast h i)) ↔
    IsPuncturedCurve J (conormalCone K ∪ fibreCone p) x u ∧
      TendsToCylinder u 0 1 (a.cylinder false) ∧
        ∀ i, TendsToCylinder u (x i) (-1) ((q i).cylinder (s i)) := by
  obtain ⟨R, hR⟩ := ((((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).insert p).isBounded).exists_norm_le
  have h1 := isDisc_iff_tendsToCylinder (x := x) (u := u) hJ (isLagrangianCone_union hK.notMem)
    (fun y hy => hR y.1 (hy.elim (fun ⟨_, s, hs, _⟩ => .inr ⟨s, hs⟩) fun hy => .inl hy.1))
    (c := (.ofLinkChord a, false)) (e := fun i => (.ofLinkChord (q i), s i))
    (Chord.isNondegenerate_union hK.hasMorseLinkChords _)
    fun i => Chord.isNondegenerate_union hK.hasMorseLinkChords _
  refine Iff.trans ⟨?_, fun h => ?_⟩ h1
  · rintro ⟨D, rfl, rfl, rfl, h⟩
    obtain rfl : D.puncture = x := funext fun i => (h i).1
    obtain rfl : D.chord = q := funext fun i => (h i).2.1
    obtain rfl : D.isPositive = s := funext fun i => (h i).2.2
    exact D.isDisc
  · exact ⟨⟨k, x, h.strictMono, s, u, a, q, hs, h.contDiffOn, h.fibre_ne_zero, h.holomorphic,
      h.boundary, h.asymptotic_top, h.asymptotic, hJ⟩, rfl, rfl, rfl, fun i => ⟨rfl, rfl, rfl⟩⟩

end KnotContact
