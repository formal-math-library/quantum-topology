/-
Cobordisms and their instantons with other marking data.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible

/-!
# Other marking data

The marking data of a cobordism with cylindrical ends may be changed between the ends.  The
equations do not see this: a connection with another marking, that has the pieces of the old one at
the ends, stays an instanton of the same index.

## Main definitions

* `GaugeAnalysis.WebDoors.remark`: the cobordism with other marking data.
* `GaugeAnalysis.WebDoors.remarked`: the connection with another marking.

## Main results

* `GaugeAnalysis.WebDoors.hasLimits_remark`, `GaugeAnalysis.WebDoors.isInstanton_remark`,
  `GaugeAnalysis.WebDoors.hasIndex_remark`: limits, instantons and the index.
-/

open scoped Manifold
open Set InstantonWeb GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

noncomputable section

namespace GaugeAnalysis.WebDoors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' U'' w'' : Set M} {S₄ U₄ w₄ U₅ w₅ : Set (ℝ × M)} {A₃ : BifoldAtlas 3 I M S}
  {A₃' : BifoldAtlas 3 I M S'} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}

/-- An isomorphism of connections which extends to their markings over `T`. -/
def IsIsoOver {n : ℕ} {A : BifoldAtlas n I M S} (T : Set M) (c : MarkedConnection A U w)
    (c' : MarkedConnection A U' w') (τ : FrameZeroForm A) : Prop :=
  c.bundle.IsBundleIso c'.bundle τ ∧ Carries τ c.form c'.form ∧ c.spin.IsCompatible c'.spin T τ

section Isomorphism

variable {n : ℕ} {A : BifoldAtlas n I M S} {T : Set M} {c : MarkedConnection A U w}
  {c' : MarkedConnection A U' w'} {c'' : MarkedConnection A U'' w''} {τ τ' : FrameZeroForm A}

/-- Inverses. -/
theorem IsIsoOver.symm (h : IsIsoOver T c c' τ) : IsIsoOver T c' c fun i x => star (τ i x) :=
  ⟨isBundleIso_star h.1, carries_symm h.1.1 h.1.2.1 h.2.1, isCompatible_symm h.1 h.2.2⟩

/-- Composites. -/
theorem IsIsoOver.trans (h : IsIsoOver T c c' τ) (hT : T ⊆ U' \ (S ∪ w'))
    (h' : IsIsoOver T c' c'' τ') : IsIsoOver T c c'' fun i x => τ' i x * τ i x :=
  ⟨isBundleIso_trans h.1 h'.1, carries_trans h.1.1 h'.1.1 h.2.1 h'.2.1,
    isCompatible_trans h'.1 hT h.2.2 h'.2.2⟩

end Isomorphism

/-- The connection with another marking. -/
def remarked {n : ℕ} {A : BifoldAtlas n I M S} (c : MarkedConnection A U w)
    {L : SpinLift c.bundle (U' \ (S ∪ w'))} (hL : L.IsMarking U' w') : MarkedConnection A U' w' :=
  ⟨c.bundle, c.form, c.isConnection, L, hL⟩

/-- The limit on an end is kept with the pieces there. -/
theorem isAsymptotic_remarked {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T T' : Set ℝ}
    {e : ProductEnd g g₃ T} {c : MarkedConnection A U₄ w₄} {α : MarkedConnection A₃ U w}
    (h : e.IsAsymptotic c α T') {L : SpinLift c.bundle (U₅ \ (S₄ ∪ w₅))} (hL : L.IsMarking U₅ w₅)
    (hp : ∀ p ∈ α.spin.pieces, (e.index p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2}) ∈ L.pieces)
    (hl : ∀ p ∈ c.spin.pieces, ∀ q ∈ c.spin.pieces, L.lift p q = c.spin.lift p q) :
    e.IsAsymptotic (remarked c hL) α T' :=
  ⟨h.1, hp, fun p hp q hq x hx y hy hxy t ht => (congrFun₂ (hl _ (h.2.1 p hp) _ (h.2.1 q hq)) _
    _).trans (h.2.2.1 p hp q hq x hx y hy hxy t ht), h.2.2.2⟩

variable {g₀ : BifoldMetric A₃} {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'}
  {π₁ : Perturbation A₃' U' w'} (X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄)

/-- The cobordism with other marking data. -/
def remark (hl : ∀ t : ℝ, t < 0 → {p | (t, p) ∈ U₅} = U ∧ {p | (t, p) ∈ w₅} = w)
    (hr : ∀ t : ℝ, 1 < t → {p | (t, p) ∈ U₅} = U' ∧ {p | (t, p) ∈ w₅} = w') :
    CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₅ w₅ :=
  { X with
    marking_left := hl
    marking_right := hr }

variable {X} {hl : ∀ t : ℝ, t < 0 → {p | (t, p) ∈ U₅} = U ∧ {p | (t, p) ∈ w₅} = w}
  {hr : ∀ t : ℝ, 1 < t → {p | (t, p) ∈ U₅} = U' ∧ {p | (t, p) ∈ w₅} = w'} {T : X.Triple}
  {L : SpinLift T.1.bundle (U₅ \ (S₄ ∪ w₅))} (hL : L.IsMarking U₅ w₅)

/-- The marking has the pieces of the limits at the ends. -/
def HasEndPieces (T : X.Triple) (L : SpinLift T.1.bundle (U₅ \ (S₄ ∪ w₅))) : Prop :=
  (∀ p ∈ T.2.1.spin.pieces,
      (X.left.index p.1, {z | z 0 ∈ Iio (0 : ℝ) ∧ spacePart z ∈ p.2}) ∈ L.pieces) ∧
    (∀ p ∈ T.2.2.spin.pieces,
      (X.right.index p.1, {z | z 0 ∈ Ioi (1 : ℝ) ∧ spacePart z ∈ p.2}) ∈ L.pieces) ∧
    ∀ p ∈ T.1.spin.pieces, ∀ q ∈ T.1.spin.pieces, L.lift p q = T.1.spin.lift p q

/-- The limits are kept. -/
theorem hasLimits_remark (h : X.HasLimits T) (hp : HasEndPieces T L) :
    (remark X hl hr).HasLimits (remarked T.1 hL, T.2) :=
  ⟨h.1, h.2.1, isAsymptotic_remarked h.2.2.1 hL hp.1 hp.2.2,
    isAsymptotic_remarked h.2.2.2 hL hp.2.1 hp.2.2⟩

/-- **Instantons stay instantons.** -/
theorem isInstanton_remark (h : X.IsInstanton T) (hp : HasEndPieces T L) :
    (remark X hl hr).IsInstanton (remarked T.1 hL, T.2) :=
  have h' := hasLimits_remark (hl := hl) (hr := hr) hL ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ hp
  ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, h.2.2.2.2⟩

/-- **The index is kept.** -/
theorem hasIndex_remark {d : ℤ} (h : X.HasIndex T d) (hp : HasEndPieces T L) :
    (remark X hl hr).HasIndex (remarked T.1 hL, T.2) d :=
  ⟨hasLimits_remark hL h.1 hp, h.2⟩

end GaugeAnalysis.WebDoors

end
