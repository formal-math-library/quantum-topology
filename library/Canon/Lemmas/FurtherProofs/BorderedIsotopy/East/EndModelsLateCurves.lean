/-
Late zeros through a collision are twisted curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsLateCurves
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsCarried
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsPerturbation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsSeparation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.ChartInjective
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.PerturbedMap

/-!
# Late zeros through a collision are twisted curves

Late zeros of the equations with offsets in order, tending to no offset and to the family of the
merged twisted curve, are in the structures of their deformed sources embedded twisted curves with
the chords of the sequence and with the domain of the merged curve.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.eventually_isCurve`: the curves.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis BorderedRiemannSurface
open BorderedFloer.Strips BorderedFloer.Strips.East BorderedFloer.Strips.East.LevelSplit

noncomputable section

namespace BorderedFloer.Isotopy.East.LevelSplit

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [CompactSpace X] {Js : H.StructureFamily} {x y : H.Generator}

/-- **Late zeros are curves** with the chords of the sequence and the domain of the merged curve,
in all adapted structures of their deformed sources. -/
theorem eventually_isCurve {L ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ}
    (hc : H.IsCurve Js x y L Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJ₀ : J p₀ = Js) {pt md tp : X → Fin (4 * k)} (hl : l + 1 < ρs.length)
    (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    {J' : Finset (Fin (4 * k) × Fin (4 * k))}
    (hL : L = ρs.take l ++ J' :: ρs.drop (l + 2)) {t : Fin L.length → ℝ}
    {lab : E → Fin L.length × (Fin (4 * k) × Fin (4 * k))} (ht : StrictMono t)
    (hlab : BijOn lab univ {c | c.2 ∈ L[(c.1 : ℕ)]'c.1.isLt})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hlL : l < L.length) (ht₀ : t ⟨l, hlL⟩ = t₀) {n₀ : H.Surface → ℤ}
    (hn₀ : H.IsDomain Pm Pp u v n₀) (hp : 2 < p) (hp' : p ≠ ⊤) {r c : ℝ}
    (hr : M.IsChangeRadius r) (hcr : c < r)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) {δ : ℕ → Fin 2 → ℝ}
    {z : ℕ → (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hδ : Tendsto δ atTop (𝓝 0)) (hord : ∀ n, δ n 0 < δ n 1) (hray : ∀ n, S.IsRayOffset (δ n))
    (hz : Tendsto z atTop (𝓝 (M.base, η₀))) (hJz : ∀ n, J (z n).1.1 = Js)
    (hzero : ∀ n, S.SolvesEquations (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary (δ n)
      (z n)) :
    ∀ᶠ n in atTop,
      H.IsDomain Pm Pp (S.splitCurve (δ n) (z n).2) (M.data.deform (z n).1.2) n₀ ∧
      let w := M.data.deform (z n).1.2
      let E' := S.splitEast (δ n)
      let U := S.splitCurve (δ n) (z n).2
      (∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w) ∧
      ∀ C : ChartedSpace (EuclideanHalfSpace 2) X, BorderedRiemannSurface.IsAdapted C (cy := cs) w →
        @TwistedDiagram.IsCurve k Z H X _ C Js x y ρs Pm Pp E' U w := by
  have hv := (isSimpleCurve_of_isCurve hc).isStripMap
  have hfin : E.Finite := hc.punctures.1.subset subset_union_right
  have hR := isEmbeddedReference_of_isCurve M.data hc hV (P₀ := J p₀) (by rwa [hJ₀]) hJ₀.symm
  have hEb : E ⊆ (𝓡∂ 2).boundary X := fun q hq => hc.punctures.2.1 (.inr hq)
  obtain ⟨c', hc', hc'r⟩ := exists_between (max_lt hcr hr.pos)
  have hlim : Tendsto (fun n => (z n).2) atTop (𝓝 η₀) := (continuous_snd.tendsto _).comp hz
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually
    (M.eventually_rep_le hv hc.boundary hp hp' (le_max_right c 0) hc'
      fun i x => (hη₀ i x).trans (le_max_left c 0)))
  obtain ⟨N₀, hU₀⟩ := S.exists_isPerturbation hv hc.boundary hV hEb hfin hp hp' hr hcr hη₀ hu δ z
    hδ hz (by simp only [hJz, hJ₀]; exact tendsto_const_nhds) hray hzero
  have hU := hU₀.shift N₁
  have hsh : Tendsto (fun n => n + N₁ + N₀) atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp (tendsto_add_atTop_nat N₁)
  have hexp' := S.isExpNear_splitCurve hfin (fun n => δ (n + N₁ + N₀))
    (M.isExpNear_curve hv hc.boundary hc.punctures.2.2.2 hp hp' hr hc'r
      (fun i x => (hη₀ i x).trans ((le_max_left c 0).trans hc'.le)) hu (hlim.comp hsh)
      fun n i x => hN₁ _ (Nat.le_add_left N₁ n |>.trans (Nat.le_add_right _ N₀)) i x)
  have hη₀' := fun i x => (hη₀ i x).trans_lt (hcr.trans_le hr.le_radius)
  have hcur := hU.eventually_isCurve hR
    (fun q hq q' hq' hne' hvv => separates hv hc.boundary hfin hp hp' hη₀' (hδ.comp hsh)
      (hlim.comp hsh) hS (fun n => hord _) hU.toIsPerturbationFamily hR hexp' hq hq' hne' hvv)
    (fun i q hq q' hq' hne' hvv => arcs hv hc.boundary hfin hp hp' hη₀' (hδ.comp hsh)
      (hlim.comp hsh) hS (fun n => hord _) hU.toIsPerturbationFamily hR hexp' i hq hq' hne' hvv) hne
    (eventually_chords hv hc.boundary hfin hp hp' hη₀' (hδ.comp hsh) (hlim.comp hsh) hS
      (fun n => hord _) hU hR hl rfl rfl hL ht hlab hch hlL ht₀ hexp')
  have hadapt := hU.tendsto_param.eventually (M.data.eventually_exists_adapted hv)
  have hdom := hR.eventually_isDomain hU.toIsPerturbationFamily
    (isSimpleCurve_of_isCurve hc) hn₀ (by
    filter_upwards [hcur, hadapt] with n hn ⟨C, hC, _⟩ using ⟨C, hn C hC⟩)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hcur.and (hadapt.and hdom))
  refine eventually_atTop.2 ⟨N₂ + (N₁ + N₀), fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + N₁ + N₀ := ⟨n - (N₁ + N₀), by omega⟩
  obtain ⟨h1, ⟨C, hC, -⟩, h3⟩ := hN₂ m (by omega)
  exact ⟨h3, ⟨C, hC⟩, fun C hC => by simpa only [hJz] using h1 C hC⟩

end BorderedFloer.Isotopy.East.LevelSplit
