/-
The split of a level of a model of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsSplit
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsDisc
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsRegular

/-!
# The split of a level of a twisted curve

On a twisted curve whose chords at one level are the join of two sets with no chord lost, every
puncture of that level carries at most one chord of each set.  The small discs about these
punctures with the exponents of these chords split the level.

## Main results

* `BorderedFloer.Isotopy.East.exists_levelSplit`: the split.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover BorderedFloer.Strips BorderedFloer.Strips.East

noncomputable section

namespace BorderedFloer.Isotopy.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))}

/-- **The split.**  It has the level, for each puncture there the chords `a` and `b` of the two
sets, their exponents, and rays of arcs at offsets in the order of the sets. -/
theorem exists_levelSplit
    (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
    (h : IsSimpleCurve H Js x y ρs' Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {t : Fin ρs'.length → ℝ} {lab : E → Fin ρs'.length × (Fin (4 * k) × Fin (4 * k))}
    (ht : StrictMono t) (hlab : BijOn lab univ {l | l.2 ∈ ρs'[(l.1 : ℕ)]})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    {i₀ : Fin ρs'.length} (hi₀ : ρs'[(i₀ : ℕ)] = joinChordSets ρ σ)
    (hρ : InjOn Prod.snd (ρ : Set (Fin (4 * k) × Fin (4 * k))))
    (hσ : InjOn Prod.fst (σ : Set (Fin (4 * k) × Fin (4 * k))))
    (hinc : ∀ e ∈ ρ ∪ σ, e.1 < e.2)
    (hcard : (joinChordSets ρ σ).card + (composablePairs ρ σ).card = ρ.card + σ.card)
    (hnonempty : (joinChordSets ρ σ).Nonempty) :
    ∃ (S : LevelSplit M (t i₀)) (a b : X → Option (Fin (4 * k) × Fin (4 * k))),
      S.level = {q | ∃ hq : q ∈ E, (lab ⟨q, hq⟩).1 = i₀} ∧
      (∀ q ∈ S.level, S.exps q = pairExponent H.1 (a q) (b q)) ∧
      (∀ q : E, (lab q).1 = i₀ → S.angle q = H.angle (lab q).2.2) ∧
      (∀ q : E, (lab q).1 = i₀ → (∀ e e', a q = some e → b q = some e' → e.2 = e'.1) ∧
        Option.merge (fun e e' => (e.1, e'.2)) (a q) (b q) = some (lab q).2) ∧
      (∀ e, e ∈ ρ ↔ ∃ q ∈ S.level, a q = some e) ∧ (∀ e, e ∈ σ ↔ ∃ q ∈ S.level, b q = some e) ∧
      (∀ q ∈ S.level, ∀ q' ∈ S.level, ∀ e, a q = some e → a q' = some e → q = q') ∧
      (∀ q ∈ S.level, ∀ q' ∈ S.level, ∀ e, b q = some e → b q' = some e → q = q') ∧
      ∀ δ : Fin 2 → ℝ, δ 0 < δ 1 → S.IsRayOffset δ := by
  classical
  obtain ⟨a₀, b₀, hra, hrb, ha, hb, hsame, hmerge⟩ := exists_chordSplit hρ hσ hcard
  -- the joined chord of a puncture of the level
  let at₀ : X → Option {f // f ∈ joinChordSets ρ σ} := fun q =>
    if hq : ∃ hq : q ∈ E, (lab ⟨q, hq⟩).1 = i₀ then
      some ⟨(lab ⟨q, hq.choose⟩).2, by
        have h1 : (lab ⟨q, hq.choose⟩).2 ∈ ρs'[((lab ⟨q, hq.choose⟩).1 : ℕ)] :=
          hlab.mapsTo (mem_univ _)
        simp only [hq.choose_spec] at h1
        rwa [hi₀] at h1⟩
    else none
  have hat : ∀ q : E, (lab q).1 = i₀ → ∃ f, at₀ q = some f ∧ f.1 = (lab q).2 := fun q hq => by
    have hq' : ∃ hq' : (q : X) ∈ E, (lab ⟨q, hq'⟩).1 = i₀ := ⟨q.2, hq⟩
    exact ⟨_, dif_pos hq', rfl⟩
  set a : X → Option (Fin (4 * k) × Fin (4 * k)) := fun q => (at₀ q).bind a₀
  set b : X → Option (Fin (4 * k) × Fin (4 * k)) := fun q => (at₀ q).bind b₀
  have hab : ∀ q : E, (lab q).1 = i₀ → ∃ f, a q = a₀ f ∧ b q = b₀ f ∧ f.1 = (lab q).2 := fun q hq
      => by
    obtain ⟨f, hf, hf'⟩ := hat q hq
    exact ⟨f, by simp [a, hf], by simp [b, hf], hf'⟩
  have hsameq : ∀ q : E, (lab q).1 = i₀ →
      (∀ e e', a q = some e → b q = some e' → e.2 = e'.1) ∧
        Option.merge (fun e e' => (e.1, e'.2)) (a q) (b q) = some (lab q).2 := fun q hq => by
    obtain ⟨f, h1, h2, h3⟩ := hab q hq
    refine ⟨fun e e' he he' => hsame f e e' (h1 ▸ he) (h2 ▸ he'), ?_⟩
    rw [h1, h2, ← h3]
    exact hmerge f
  have hincq : ∀ q : E, (lab q).1 = i₀ →
      (∀ e, a q = some e → e.1 < e.2) ∧ ∀ e, b q = some e → e.1 < e.2 := fun q hq => by
    obtain ⟨f, h1, h2, -⟩ := hab q hq
    exact ⟨fun e he => hinc e (Finset.mem_union_left _ ((hra e).2 ⟨f, h1 ▸ he⟩)),
      fun e he => hinc e (Finset.mem_union_right _ ((hrb e).2 ⟨f, h2 ▸ he⟩))⟩
  have hlev : ∀ q, (q ∈ E ∧ v q = 1 + t i₀ * Complex.I) ↔ ∃ hq : q ∈ E, (lab ⟨q, hq⟩).1 = i₀ :=
    fun q => ⟨fun ⟨hq, e⟩ => ⟨hq, ht.injective (by
        simpa using congrArg Complex.im ((hch ⟨q, hq⟩).1.symm.trans e))⟩,
      fun ⟨hq, e⟩ => ⟨hq, e ▸ (hch ⟨q, hq⟩).1⟩⟩
  -- the discs
  have hdisc : ∀ q : E, ∃ (i : Fin M.cover.size) (g : ℂ → ℂ), (lab q).1 = i₀ →
      ∀ᶠ R in 𝓝[>] (0 : ℝ),
        IsMergeDisc M.toCurveModel (t i₀) q i R (H.angle (lab q).2.2) (exponent H.1 (lab q).2)
          g := fun q => by
    by_cases hq : (lab q).1 = i₀
    · have := h.source.2
      obtain ⟨i, g, -, hg⟩ := eventually_isMergeDisc M h hV hJ q.2 (hq ▸ (hch q).1) (hch q).2
      exact ⟨i, g, fun _ => hg⟩
    · obtain ⟨j, -⟩ : ∃ j, (q : X) ∈ M.cover.nbhd j :=
        mem_iUnion.1 (M.cover.covers ▸ mem_univ (q : X))
      exact ⟨j, fun _ => 0, fun hh => absurd hh hq⟩
  choose i g hg using hdisc
  have hfin : E.Finite := h.punctures.1.subset subset_union_right
  have : Finite E := hfin.to_subtype
  obtain ⟨R, hR, hR0⟩ := ((eventually_all.2 fun q : E => show ∀ᶠ R in 𝓝[>] (0 : ℝ),
      (lab q).1 = i₀ →
        IsMergeDisc M.toCurveModel (t i₀) q (i q) R (H.angle (lab q).2.2)
          (exponent H.1 (lab q).2) (g q) by
    by_cases hq : (lab q).1 = i₀
    · exact (hg q hq).mono fun R hR _ => hR
    · exact .of_forall fun R hh => absurd hh hq).and self_mem_nhdsWithin).exists
  obtain ⟨q₁, -⟩ : ∃ q₁ : E, (lab q₁).1 = i₀ := by
    obtain ⟨f, hf⟩ := hnonempty
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show (i₀, f) ∈ {l | l.2 ∈ ρs'[(l.1 : ℕ)]} by simpa [hi₀]
        using hf)
    exact ⟨q, congrArg Prod.fst hq⟩
  let ext : ∀ {α : Type}, α → (E → α) → X → α := fun d f q => if hq : q ∈ E then f ⟨q, hq⟩ else d
  let S : LevelSplit M (t i₀) :=
    { chart := ext (i q₁) i
      angle := ext 0 fun q => H.angle (lab q).2.2
      holo := ext (fun _ => 0) g
      exps := fun q => pairExponent H.1 (a q) (b q)
      radius := R
      cut := ⟨R / 4, R / 2, by linarith [show (0 : ℝ) < R from hR0],
        by linarith [show (0 : ℝ) < R from hR0]⟩
      cut_lt := by show R / 2 < R; linarith [show (0 : ℝ) < R from hR0]
      spec := fun q hq hv => by
        obtain ⟨_, hl⟩ := (hlev q).1 ⟨hq, hv⟩
        obtain ⟨hs, hm⟩ := hsameq ⟨q, hq⟩ hl
        refine ⟨?_, fun j => pairExponent_nonneg (hincq ⟨q, hq⟩ hl).1 (hincq ⟨q, hq⟩ hl).2 j⟩
        rw [sum_pairExponent hs hm]
        simp only [ext, dif_pos hq]
        exact hR ⟨q, hq⟩ hl }
  have hlevel : S.level = {q | ∃ hq : q ∈ E, (lab ⟨q, hq⟩).1 = i₀} := Set.ext hlev
  have hof : ∀ f : {f // f ∈ joinChordSets ρ σ}, ∃ q ∈ S.level, a q = a₀ f ∧ b q = b₀ f :=
    fun f => by
      obtain ⟨q, -, hq⟩ := hlab.surjOn (show (i₀, f.1) ∈ {l | l.2 ∈ ρs'[(l.1 : ℕ)]} by
        simp [hi₀])
      obtain ⟨f', h1, h2, h3⟩ := hab q (congrArg Prod.fst hq)
      obtain rfl : f' = f := Subtype.ext (h3.trans (congrArg Prod.snd hq))
      exact ⟨q, (hlev q).2 ⟨q.2, congrArg Prod.fst hq⟩, h1, h2⟩
  have hunique : ∀ q ∈ S.level, ∀ q' ∈ S.level, ∀ f, at₀ q = some f → at₀ q' = some f → q = q' := by
    intro q hq q' hq' f hf hf'
    obtain ⟨hqE, hl⟩ := (hlev q).1 hq
    obtain ⟨hqE', hl'⟩ := (hlev q').1 hq'
    obtain ⟨g₁, hg₁, e₁⟩ := hat ⟨q, hqE⟩ hl
    obtain ⟨g₂, hg₂, e₂⟩ := hat ⟨q', hqE'⟩ hl'
    obtain rfl : g₁ = f := Option.some.inj (hg₁.symm.trans hf)
    obtain rfl : g₂ = g₁ := Option.some.inj (hg₂.symm.trans hf')
    exact congrArg Subtype.val (hlab.injOn (mem_univ _) (mem_univ _)
      (Prod.ext (hl.trans hl'.symm) (e₁.symm.trans e₂)))
  refine ⟨S, a, b, hlevel, fun q _ => rfl, fun q _ => dif_pos q.2, hsameq, fun e => ⟨fun he => ?_,
      ?_⟩,
    fun e => ⟨fun he => ?_, ?_⟩, fun q hq q' hq' e he he' => ?_, fun q hq q' hq' e he he' => ?_,
    fun δ hδ q hq s _ => ?_⟩
  · obtain ⟨f, hf⟩ := (hra e).1 he
    obtain ⟨q, hq, h1, -⟩ := hof f
    exact ⟨q, hq, h1.trans hf⟩
  · rintro ⟨q, -, he⟩
    obtain ⟨f, -, hf⟩ := Option.bind_eq_some_iff.1 he
    exact (hra e).2 ⟨f, hf⟩
  · obtain ⟨f, hf⟩ := (hrb e).1 he
    obtain ⟨q, hq, -, h2⟩ := hof f
    exact ⟨q, hq, h2.trans hf⟩
  · rintro ⟨q, -, he⟩
    obtain ⟨f, -, hf⟩ := Option.bind_eq_some_iff.1 he
    exact (hrb e).2 ⟨f, hf⟩
  · obtain ⟨f, hf, hfe⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨f', hf', hfe'⟩ := Option.bind_eq_some_iff.1 he'
    exact hunique q hq q' hq' f hf (ha f f' e hfe hfe' ▸ hf')
  · obtain ⟨f, hf, hfe⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨f', hf', hfe'⟩ := Option.bind_eq_some_iff.1 he'
    exact hunique q hq q' hq' f hf (hb f f' e hfe hfe' ▸ hf')
  · obtain ⟨hqE, hl⟩ := (hlev q).1 hq
    obtain ⟨hs, hm⟩ := hsameq ⟨q, hqE⟩ hl
    obtain ⟨c, hc⟩ := exists_angle_pairExponent (H := H.1) hs hm hδ s
    refine ⟨c, ?_⟩
    show Complex.exp (((ext 0 (fun q : E => H.angle (lab q).2.2) q + π * ∑ j,
      if s < δ j then pairExponent H.1 (a q) (b q) j else 0 : ℝ) : ℂ) * Complex.I) = _
    simp only [ext, dif_pos hqE]
    rw [hc]

end BorderedFloer.Isotopy.East
