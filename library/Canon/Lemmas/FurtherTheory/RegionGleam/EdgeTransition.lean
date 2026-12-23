/-
The turning of pairs along an edge, with bridges at its interior ends, in two charts.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.JoinNear
import Canon.Lemmas.FurtherTheory.RegionGleam.PairTurn
import Canon.Lemmas.FurtherTheory.RegionGleam.SideLift

/-!
# Edges in two charts

Along an edge the turning of a pair of pushed points, closed up at the interior ends by bridges to
given points, changes from one chart to another by the sign of the sheet's map and by a quantity
that does not depend on the pair.  So the difference of two line fields on an edge only changes by
that sign.

## Main definitions

* `FurtherTheory.RegionGleam.normalPair`: the product of two normal coordinates.
* `FurtherTheory.RegionGleam.IsBridge`: bridges.
* `FurtherTheory.RegionGleam.bridgeTurn`: their turning.

## Main results

* `FurtherTheory.RegionGleam.IsSheetChart.exists_edge_interior`: edges off the boundary.
* `FurtherTheory.RegionGleam.IsSheetChart.exists_edge_boundary`: edges from a boundary point.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- The product of the normal coordinates of two points in a chart. -/
def normalPair {E : Type*} (g : (Fin 4 → ℝ) → E) (e e' : E) : ℂ :=
  normalCoord (cubeCoord g e) * normalCoord (cubeCoord g e')

/-- The turning of the normal coordinates along two curves. -/
def bridgeTurn {E : Type*} (g : (Fin 4 → ℝ) → E) (p q : unitInterval → E) : ℝ :=
  (Complex.logChange fun t => normalPair g (p t) (q t)).im

/-- The curves `p`, `q` lead from the points of the pair `π` to `c` inside `U` off `X`. -/
structure IsBridge {E : Type*} [TopologicalSpace E] (U X : Set E) (π : Sym2 E) (c : E)
    (p q : unitInterval → E) : Prop where
  continuous_fst : Continuous p
  continuous_snd : Continuous q
  mem : ∀ t, (p t ∈ U ∧ p t ∉ X) ∧ q t ∈ U ∧ q t ∉ X
  start : π = s(p 0, q 0)
  finish : p 1 = c ∧ q 1 = c

/-- Bridges may be exchanged. -/
theorem IsBridge.symm {E : Type*} [TopologicalSpace E] {U X : Set E} {π : Sym2 E} {c : E}
    {p q : unitInterval → E} (h : IsBridge U X π c p q) : IsBridge U X π c q p :=
  ⟨h.continuous_snd, h.continuous_fst, fun t => (h.mem t).symm, h.start.trans Sym2.eq_swap,
    h.finish.symm⟩

/-- The turning of bridges is symmetric. -/
theorem bridgeTurn_symm {E : Type*} (g : (Fin 4 → ℝ) → E) (p q : unitInterval → E) :
    bridgeTurn g q p = bridgeTurn g p q := by
  simp only [bridgeTurn, normalPair, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3} {O O' : Set E} {N N' : Set (Fin k → ℝ)}
  {U : Set E} {e : E}

/-- A point off the polyhedron has nonzero side values. -/
theorem IsSidePatch.sideValue_ne (h : IsSidePatch ω X g κ O) (he : e ∈ O ∩ W.space) (heX : e ∉ X)
    {σ : ℝ} (hσ : |σ| = 1) : sideValue g κ σ e ≠ 0 := fun e0 => heX <| by
  obtain ⟨hge, -, hc⟩ := h.coord_spec he
  rw [← hge]
  exact (h.mem_iff _ hc).2 (inModel_of_sideCoord hσ e0)

/-- The turning of a pair of curves is that of the product of their side values. -/
theorem IsSidePatch.pairTurn_eq (h : IsSidePatch ω X g κ O) {α β : unitInterval → E}
    (hα : Continuous α) (hβ : Continuous β) (hαO : ∀ t, α t ∈ O ∩ W.space)
    (hβO : ∀ t, β t ∈ O ∩ W.space) (hα0 : ∀ t, sideValue g κ 1 (α t) ≠ 0)
    (hβ0 : ∀ t, sideValue g κ (-1) (β t) ≠ 0) :
    pairTurn g κ α β =
      (Complex.logChange fun t => sideValue g κ 1 (α t) * sideValue g κ (-1) (β t)).im := by
  rw [pairTurn, sideTurn, sideTurn, Complex.logChange_mul (γ := fun t => sideValue g κ 1 (α t))
    (γ' := fun t => sideValue g κ (-1) (β t))
    ((h.continuousOn_sideValue 1).comp_continuous hα hαO) hα0
    ((h.continuousOn_sideValue (-1)).comp_continuous hβ hβO) hβ0, Complex.add_im]

/-- The points with coordinates over the core of a chart. -/
def coreRegion (g : (Fin 4 → ℝ) → E) (κ : Fin 3) : Set E :=
  {e | planeCoord (cubeCoord g e) ∈ sheetCore κ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- Over the core the side values are the normal coordinates. -/
theorem sideValue_eq_normalCoord (he : e ∈ coreRegion g κ) (σ : ℝ) :
    sideValue g κ σ e = normalCoord (cubeCoord g e) :=
  sideCoord_eq_normalCoord he σ

/-- Near an interior point of the surface the coordinates lie over the core. -/
theorem IsSheetChart.coreRegion_mem_nhds (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) {z : Fin k → ℝ} (hz : z ∈ N)
    (hzB : z ∉ (C.boundary 2).space) : coreRegion g κ ∈ 𝓝[W.space] f z := by
  have hfz : f z ∈ O ∩ W.space := ⟨(hc.mem z hz).1.1, hc.patch.subset (hc.mem z hz).1.2⟩
  refine (hc.patch.eventually_coord hfz (p := fun q => planeCoord q ∈ sheetCore κ) ?_).mono
    fun x hx => hx.2
  rw [(hc.param_spec hz).1]
  refine ((isOpen_sheetCore κ).preimage continuous_planeCoord).eventually_mem ?_
  show planeCoord (sheetPoint _) ∈ sheetCore κ
  rw [planeCoord_sheetPoint]
  exact not_not.1 fun hn => hzB ((hc.mem_boundary_iff h hz).2 hn)

/-- In a chart the turning of bridges over the core is a sum of side turnings. -/
theorem IsSidePatch.bridgeTurn_eq (h : IsSidePatch ω X g κ O) {π : Sym2 E} {c : E}
    {p q : unitInterval → E} (hb : IsBridge U X π c p q)
    (hU : U ⊆ O ∩ W.space ∩ coreRegion g κ) :
    bridgeTurn g p q = pairTurn g κ p q := by
  rw [h.pairTurn_eq hb.continuous_fst hb.continuous_snd (fun t => (hU (hb.mem t).1.1).1)
    (fun t => (hU (hb.mem t).2.1).1)
    (fun t => h.sideValue_ne (hU (hb.mem t).1.1).1 (hb.mem t).1.2 abs_one)
    (fun t => h.sideValue_ne (hU (hb.mem t).2.1).1 (hb.mem t).2.2 (by norm_num)), bridgeTurn]
  congr 2
  funext t
  rw [sideValue_eq_normalCoord (hU (hb.mem t).1.1).2,
    sideValue_eq_normalCoord (hU (hb.mem t).2.1).2, normalPair]

/-- Bridges in two charts, with their first points labelled as `a₀`, `b₀`. -/
theorem bridgeTurn_change (h : IsSidePatch ω X g κ O) (h' : IsSidePatch ω X g' κ' O') {η m : ℝ}
    (hη : η = 1 ∨ η = -1) {Λ Λ' : E → ℝ} {U₁ U₂ : Set E}
    (hl : TurnLaw g g' κ κ' 1 (η * 1) m U₁ Λ) (hl' : TurnLaw g g' κ κ' (-1) (η * -1) m U₂ Λ')
    (hU : U ⊆ U₁ ∩ U₂ ∩ (O ∩ W.space ∩ coreRegion g κ) ∩ (O' ∩ W.space ∩ coreRegion g' κ'))
    {a₀ b₀ c : E} {p q : unitInterval → E} (hb : IsBridge U X s(a₀, b₀) c p q) :
    bridgeTurn g' p q = m * bridgeTurn g p q + ((Λ c + Λ' c) - (Λ a₀ + Λ' b₀)) := by
  have key : ∀ {p q : unitInterval → E}, IsBridge U X s(a₀, b₀) c p q → p 0 = a₀ → q 0 = b₀ →
      bridgeTurn g' p q = m * bridgeTurn g p q + ((Λ c + Λ' c) - (Λ a₀ + Λ' b₀)) := by
    intro p q hb hp hq
    rw [h'.bridgeTurn_eq hb fun x hx => (hU hx).2, h.bridgeTurn_eq hb fun x hx => (hU hx).1.2]
    have hs : ∀ {σ : ℝ}, |σ| = 1 → ∀ t, sideValue g κ σ (p t) ≠ 0 ∧ sideValue g κ σ (q t) ≠ 0 :=
      fun hσ t => ⟨h.sideValue_ne (hU (hb.mem t).1.1).1.2.1 (hb.mem t).1.2 hσ,
        h.sideValue_ne (hU (hb.mem t).2.1).1.2.1 (hb.mem t).2.2 hσ⟩
    have heq : ∀ {x : E}, x ∈ U → sideValue g' κ' 1 x = sideValue g' κ' (-1) x := fun hx => by
      rw [sideValue_eq_normalCoord (hU hx).2.2, sideValue_eq_normalCoord (hU hx).2.2]
    have e := pairTurn_transition (α' := p) (β' := q) hl hl' hb.continuous_fst hb.continuous_snd
      (fun t => ⟨(hU (hb.mem t).1.1).1.1.1, (hs abs_one t).1⟩)
      (fun t => ⟨(hU (hb.mem t).2.1).1.1.2, (hs (σ := -1) (by norm_num) t).2⟩) hη
      (Or.inr (Or.inr ⟨fun t => heq (hb.mem t).1.1, fun t => heq (hb.mem t).2.1,
        Or.inl ⟨rfl, rfl⟩⟩))
    rw [e, hp, hq, hb.finish.1, hb.finish.2]
  rcases Sym2.eq_iff.1 hb.start with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key hb h1.symm h2.symm
  · rw [← bridgeTurn_symm g', ← bridgeTurn_symm g]
    exact key hb.symm h1.symm h2.symm

/-- The two laws of a common part of the surface and a set on which both hold in both charts. -/
theorem IsSheetChart.exists_laws (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f) {η : ℝ}
    {A : Set (Fin k → ℝ)} (hA : IsCompact A) (hAN : A ⊆ N ∩ N')
    (hAc : Convex ℝ (sheetParam g f '' A))
    (hmatch : ∀ z ∈ A, SidesMatch g g' κ κ' (sheetParam g f z) η) {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ A)
    (hz₀B : z₀ ∉ (C.boundary 2).space)
    (hint : sheetParam g f z₀ ∈ interior (sheetParam g f '' A)) (a : ℂ →ᵃ[ℝ] ℂ)
    (ha : LinearMap.det a.linear ≠ 0)
    (hparam : ∀ z ∈ A, sheetParam g' f z = a (sheetParam g f z)) :
    ∃ (U : Set E) (Λ Λ' : E → ℝ), U ⊆ O ∩ O' ∩ W.space ∧ (∀ z ∈ A, U ∈ 𝓝[W.space] f z) ∧
      TurnLaw g g' κ κ' 1 (η * 1) (if 0 < LinearMap.det a.linear then 1 else -1) U Λ ∧
      TurnLaw g g' κ κ' (-1) (η * -1) (if 0 < LinearMap.det a.linear then 1 else -1) U Λ' := by
  obtain ⟨U₁, Λ, hU₁, hn₁, hne₁, hlaw₁⟩ := hc.exists_turn_transition hc' h hA hAN hAc hmatch hz₀
    hz₀B hint a ha hparam abs_one
  obtain ⟨U₂, Λ', hU₂, hn₂, hne₂, hlaw₂⟩ := hc.exists_turn_transition hc' h hA hAN hAc hmatch hz₀
    hz₀B hint a ha hparam (σ := -1) (by norm_num)
  exact ⟨U₁ ∩ U₂, Λ, Λ', inter_subset_left.trans hU₁,
    fun z hz => inter_mem (hn₁ z hz) (hn₂ z hz),
    (TurnLaw.mk hne₁ hlaw₁).mono inter_subset_left,
    (TurnLaw.mk hne₂ hlaw₂).mono inter_subset_right⟩

/-- **An edge off the boundary.**  Near it the turning of pairs of curves closed up by bridges
changes with the chart by the sign of the map of the sheet and a function of the ends of the
bridges alone. -/
theorem IsSheetChart.exists_edge_interior (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    {A : Set (Fin k → ℝ)} (hA : IsCompact A) (hAN : A ⊆ N ∩ N')
    (hAc : Convex ℝ (sheetParam g f '' A)) (hAB : Disjoint A (C.boundary 2).space)
    {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ A) (hint : sheetParam g f z₀ ∈ interior (sheetParam g f '' A))
    (a : ℂ →ᵃ[ℝ] ℂ) (ha : LinearMap.det a.linear ≠ 0)
    (hparam : ∀ z ∈ A, sheetParam g' f z = a (sheetParam g f z)) :
    ∃ (U : Set E) (R : E → E → ℝ), (∀ z ∈ A, U ∈ 𝓝[W.space] f z) ∧
      ∀ (α β : unitInterval → E), Continuous α → Continuous β →
        (∀ t, (α t ∈ U ∧ α t ∉ X) ∧ β t ∈ U ∧ β t ∉ X) →
        ∀ (c d : E) (p q p' q' : unitInterval → E), IsBridge U X s(α 0, β 0) c p q →
          IsBridge U X s(α 1, β 1) d p' q' →
          bridgeTurn g' α β + bridgeTurn g' p' q' - bridgeTurn g' p q =
            (if 0 < LinearMap.det a.linear then 1 else -1 : ℝ) *
              (bridgeTurn g α β + bridgeTurn g p' q' - bridgeTurn g p q) + R c d := by
  obtain ⟨U₀, Λ, Λ', hU₀, hn, hl, hl'⟩ := hc.exists_laws hc' h (η := 1) hA hAN hAc
    (fun z hz => hc.sidesMatch_of_notMem_boundary hc' h (hAN hz).1 (hAN hz).2
      (disjoint_left.1 hAB hz) 1) hz₀ (disjoint_left.1 hAB hz₀) hint a ha hparam
  set U := U₀ ∩ (coreRegion g κ ∩ coreRegion g' κ')
  have hUsub : U ⊆ U₀ ∩ U₀ ∩ (O ∩ W.space ∩ coreRegion g κ) ∩
      (O' ∩ W.space ∩ coreRegion g' κ') := fun x hx =>
    ⟨⟨⟨hx.1, hx.1⟩, ⟨(hU₀ hx.1).1.1, (hU₀ hx.1).2⟩, hx.2.1⟩,
      ⟨(hU₀ hx.1).1.2, (hU₀ hx.1).2⟩, hx.2.2⟩
  refine ⟨U, fun c d => Λ d + Λ' d - (Λ c + Λ' c), fun z hz => inter_mem (hn z hz) (inter_mem
    (hc.coreRegion_mem_nhds h (hAN hz).1 (disjoint_left.1 hAB hz))
    (hc'.coreRegion_mem_nhds h (hAN hz).2 (disjoint_left.1 hAB hz))),
    fun α β hα hβ hmem c d p q p' q' hb hb' => ?_⟩
  have hb0 := bridgeTurn_change hc.patch hc'.patch (Or.inl rfl) hl hl' hUsub hb
  have hb1 := bridgeTurn_change hc.patch hc'.patch (Or.inl rfl) hl hl' hUsub hb'
  have hg : bridgeTurn g α β = pairTurn g κ α β ∧ bridgeTurn g' α β = pairTurn g' κ' α β := by
    have hne : ∀ {x : E}, x ∈ U → x ∉ X → ∀ {σ : ℝ}, |σ| = 1 →
        sideValue g κ σ x ≠ 0 ∧ sideValue g' κ' σ x ≠ 0 := fun {x} hx hxX {σ} hσ =>
      ⟨hc.patch.sideValue_ne (hUsub hx).1.2.1 hxX hσ, hc'.patch.sideValue_ne (hUsub hx).2.1 hxX hσ⟩
    constructor <;> rw [bridgeTurn]
    · rw [hc.patch.pairTurn_eq hα hβ (fun t => (hUsub (hmem t).1.1).1.2.1)
        (fun t => (hUsub (hmem t).2.1).1.2.1) (fun t => (hne (hmem t).1.1 (hmem t).1.2 abs_one).1)
        (fun t => (hne (hmem t).2.1 (hmem t).2.2 (σ := -1) (by norm_num)).1)]
      simp only [normalPair, ← sideValue_eq_normalCoord (hmem _).1.1.2.1 1,
        ← sideValue_eq_normalCoord (hmem _).2.1.2.1 (-1)]
    · rw [hc'.patch.pairTurn_eq hα hβ (fun t => (hUsub (hmem t).1.1).2.1)
        (fun t => (hUsub (hmem t).2.1).2.1) (fun t => (hne (hmem t).1.1 (hmem t).1.2 abs_one).2)
        (fun t => (hne (hmem t).2.1 (hmem t).2.2 (σ := -1) (by norm_num)).2)]
      simp only [normalPair, ← sideValue_eq_normalCoord (hmem _).1.1.2.2 1,
        ← sideValue_eq_normalCoord (hmem _).2.1.2.2 (-1)]
  have e := pairTurn_transition (α' := α) (β' := β) hl hl' hα hβ
    (fun t => ⟨(hmem t).1.1.1, hc.patch.sideValue_ne (hUsub (hmem t).1.1).1.2.1 (hmem t).1.2
      abs_one⟩)
    (fun t => ⟨(hmem t).2.1.1, hc.patch.sideValue_ne (hUsub (hmem t).2.1).1.2.1 (hmem t).2.2
      (by norm_num)⟩) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩)
  rw [hg.1, hg.2, e, hb0, hb1]
  ring

/-- **An edge from the boundary.**  Near an edge from a boundary point `z₁` to an interior one,
two labelled pairs of curves closed up by bridges to one point differ in the second chart by the
sign of the map of the sheet times their difference in the first, the labels following `η`. -/
theorem IsSheetChart.exists_edge_boundary (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f) {η : ℝ}
    (hη : η = 1 ∨ η = -1) {A : Set (Fin k → ℝ)} (hA : IsCompact A) (hAN : A ⊆ N ∩ N')
    (hAc : Convex ℝ (sheetParam g f '' A))
    (hmatch : ∀ z ∈ A, SidesMatch g g' κ κ' (sheetParam g f z) η)
    {z₀ z₁ z₂ : Fin k → ℝ} (hz₀ : z₀ ∈ A) (hz₁ : z₁ ∈ A) (hz₂ : z₂ ∈ A)
    (hz₀B : z₀ ∉ (C.boundary 2).space) (hz₁B : z₁ ∈ (C.boundary 2).space)
    (hz₂B : z₂ ∉ (C.boundary 2).space)
    (hint : sheetParam g f z₀ ∈ interior (sheetParam g f '' A)) (a : ℂ →ᵃ[ℝ] ℂ)
    (ha : LinearMap.det a.linear ≠ 0)
    (hparam : ∀ z ∈ A, sheetParam g' f z = a (sheetParam g f z)) :
    ∃ U V₁ V₂ : Set E, (∀ z ∈ A, U ∈ 𝓝[W.space] f z) ∧ V₁ ∈ 𝓝[W.space] f z₁ ∧
      V₂ ∈ 𝓝[W.space] f z₂ ∧
      ∀ (π π' : Bool → unitInterval → E) (P Q : Bool → unitInterval → E) (c : E)
        (α' β' : Bool → unitInterval → E),
        (∀ i t, π i t ∈ U ∧ sideValue g κ 1 (π i t) ≠ 0 ∧
          π' i t ∈ U ∧ sideValue g κ (-1) (π' i t) ≠ 0) →
        (∀ i, Continuous (π i) ∧ Continuous (π' i)) →
        (∀ i, (π i 0 ∈ V₁ ∧ π i 0 ∈ X) ∧ π' i 0 ∈ V₁ ∧ π' i 0 ∈ X) →
        (∀ i, IsBridge V₂ X s(π i 1, π' i 1) c (P i) (Q i)) →
        (∀ i, η = 1 ∧ α' i = π i ∧ β' i = π' i ∨ η = -1 ∧ α' i = π' i ∧ β' i = π i) →
        pairTurn g' κ' (α' true) (β' true) + bridgeTurn g' (P true) (Q true) -
            (pairTurn g' κ' (α' false) (β' false) + bridgeTurn g' (P false) (Q false)) =
          (if 0 < LinearMap.det a.linear then 1 else -1 : ℝ) *
            (pairTurn g κ (π true) (π' true) + bridgeTurn g (P true) (Q true) -
              (pairTurn g κ (π false) (π' false) + bridgeTurn g (P false) (Q false))) := by
  obtain ⟨U, Λ, Λ', hU, hn, hl, hl'⟩ := hc.exists_laws hc' h hA hAN hAc hmatch hz₀ hz₀B hint a ha
    hparam
  obtain ⟨U₁, hU₁, hjoin⟩ := hc.exists_joined_wing h (hAN hz₁).1 hz₁B (hn z₁ hz₁) abs_one
  obtain ⟨U₁', hU₁', hjoin'⟩ := hc.exists_joined_wing h (hAN hz₁).1 hz₁B (hn z₁ hz₁) (σ := -1)
    (by norm_num)
  set V₂ := U ∩ (coreRegion g κ ∩ coreRegion g' κ')
  have hV₂ : V₂ ⊆ U ∩ U ∩ (O ∩ W.space ∩ coreRegion g κ) ∩ (O' ∩ W.space ∩ coreRegion g' κ') :=
    fun x hx => ⟨⟨⟨hx.1, hx.1⟩, ⟨(hU hx.1).1.1, (hU hx.1).2⟩, hx.2.1⟩,
      ⟨(hU hx.1).1.2, (hU hx.1).2⟩, hx.2.2⟩
  refine ⟨U, U₁ ∩ U₁', V₂, hn, inter_mem hU₁ hU₁', inter_mem (hn z₂ hz₂) (inter_mem
    (hc.coreRegion_mem_nhds h (hAN hz₂).1 hz₂B) (hc'.coreRegion_mem_nhds h (hAN hz₂).2 hz₂B)),
    fun π π' P Q c α' β' hmem hcont hstart hbridge hlab => ?_⟩
  -- real values along the wings
  have hconst : ∀ {σ τ : ℝ} {M : E → ℝ}, |σ| = 1 →
      TurnLaw g g' κ κ' σ τ (if 0 < LinearMap.det a.linear then 1 else -1) U M →
      ∀ {e e' : E}, JoinedIn {x | x ∈ U ∧ x ∈ X ∧ x ∈ O ∧ sideValue g κ σ x ≠ 0} e e' →
        M e' = M e := by
    intro σ τ M hσ hlaw e e' hj
    have hmem' := hj.somePath_mem
    have him : ∀ {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} (σ : ℝ), IsSidePatch ω X g κ O →
        ∀ x ∈ O ∩ W.space, x ∈ X → (sideValue g κ σ x).im = 0 := fun σ hp x hx hxX => by
      obtain ⟨hgx, -, hxc⟩ := hp.coord_spec hx
      exact ((hp.mem_iff _ hxc).1 (hgx.symm ▸ hxX)).1
    have hOW : ∀ t, hj.somePath t ∈ O ∩ W.space ∧ hj.somePath t ∈ O' ∩ W.space := fun t =>
      ⟨⟨(hU (hmem' t).1).1.1, (hU (hmem' t).1).2⟩, (hU (hmem' t).1).1.2, (hU (hmem' t).1).2⟩
    simpa using hlaw.eq_of_real hj.somePath.continuous (fun t => ⟨(hmem' t).1, (hmem' t).2.2.2⟩)
      ((hc.patch.continuousOn_sideValue σ).comp_continuous hj.somePath.continuous
        fun t => (hOW t).1)
      ((hc'.patch.continuousOn_sideValue τ).comp_continuous hj.somePath.continuous
        fun t => (hOW t).2)
      (fun t => him σ hc.patch _ (hOW t).1 (hmem' t).2.1)
      fun t => him τ hc'.patch _ (hOW t).2 (hmem' t).2.1
  have hΛ : Λ (π true 0) = Λ (π false 0) ∧ Λ' (π' true 0) = Λ' (π' false 0) :=
    ⟨hconst abs_one hl (hjoin _ ⟨(hstart false).1.1.1, (hstart false).1.2⟩ _
      ⟨(hstart true).1.1.1, (hstart true).1.2⟩ (hmem false 0).2.1 (hmem true 0).2.1),
    hconst (by norm_num) hl' (hjoin' _ ⟨(hstart false).2.1.2, (hstart false).2.2⟩ _
      ⟨(hstart true).2.1.2, (hstart true).2.2⟩ (hmem false 0).2.2.2 (hmem true 0).2.2.2)⟩
  have key : ∀ i, pairTurn g' κ' (α' i) (β' i) + bridgeTurn g' (P i) (Q i) =
      (if 0 < LinearMap.det a.linear then 1 else -1 : ℝ) *
        (pairTurn g κ (π i) (π' i) + bridgeTurn g (P i) (Q i)) +
          ((Λ c + Λ' c) - (Λ (π i 0) + Λ' (π' i 0))) := fun i => by
    rw [pairTurn_transition hl hl' (hcont i).1 (hcont i).2
      (fun t => ⟨(hmem i t).1, (hmem i t).2.1⟩) (fun t => (hmem i t).2.2) hη
      ((hlab i).elim Or.inl fun h' => Or.inr (Or.inl h')),
      bridgeTurn_change hc.patch hc'.patch hη hl hl' hV₂ (hbridge i)]
    ring
  rw [key, key, hΛ.1, hΛ.2]
  ring

end FurtherTheory.RegionGleam

end
