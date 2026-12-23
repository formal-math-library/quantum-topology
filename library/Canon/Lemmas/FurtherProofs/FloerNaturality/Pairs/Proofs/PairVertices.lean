/-
The complexes of a pair of handlebodies over a Riemann surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ReadExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CircleSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedReferences

/-!
# The complexes of a pair of handlebodies

A pair of handlebodies with the values of a Chern class is read on the surface of a diagram.  Its
generators are the tuples with this label, its settings the families of circles of the two
handlebodies with guarded periodic domains.  So the complexes of the pair are a transitive system.

## Main definitions

* `FurtherProofs.FloerNaturality.bodyCircles`: circles of a handlebody;
* `FurtherProofs.FloerNaturality.pairTuples`: the generators of a pair;
* `FurtherProofs.FloerNaturality.IsPairSetting`: the settings of a pair;
* `FurtherProofs.FloerNaturality.PairVertex`: circles of a pair with a path.

## Main results

* `FurtherProofs.FloerNaturality.isSidedClass_isPairSetting`,
  `FurtherProofs.FloerNaturality.hasReferences_isPairSetting`: the settings are a class with
  references;
* `FurtherProofs.FloerNaturality.nonempty_pairVertex`: there are circles with a path.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k}

/-- **Circles of a handlebody** on a surface that is read on its boundary. -/
theorem Body.exists_isSystem_isReadBy (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) {V : Body F}
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a) :
    ∃ c : CircleFamily E, MOV.IsSystem {E.w m} c ∧ V.IsReadBy d c := by
  obtain ⟨g, a, ha⟩ := hV
  have := E.isOfType.compactSpace
  obtain rfl : g = E.d := by
    have := ha.isOfType.genus_unique (E.isOfType.of_homeomorph d.toHomeomorph)
    have := E.d_add_one
    omega
  let C : MinusParity.Target := { Surface := E.Surface }
  choose c hc hr using fun i => MinusParity.exists_circle_image (C := C) d.symm (a i)
  refine ⟨c, ?_, a, ha, fun i => ?_⟩
  · have := ha.isOfSystem.isSystem d.symm hc hr
    rwa [← hd.map_point, d.symm_apply_apply] at this
  · rw [hr, ← image_comp]
    exact (image_id' _).symm.trans (image_congr fun x _ => (d.apply_symm_apply x).symm)

variable (d m) in
/-- Circles of the handlebody `V` on a surface that is read on its boundary. -/
def bodyCircles (V : Body F) : CircleFamily E :=
  have : Nonempty (CircleFamily E) := ⟨E.lower⟩
  Classical.epsilon fun c => MOV.IsSystem {E.w m} c ∧ V.IsReadBy d c

/-- They are a system that is read by the handlebody. -/
theorem bodyCircles_spec (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) {V : Body F}
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a) :
    MOV.IsSystem {E.w m} (bodyCircles d m V) ∧ V.IsReadBy d (bodyCircles d m V) :=
  Classical.epsilon_spec (Body.exists_isSystem_isReadBy hk hd hV)

/-- Circles that read a handlebody are related to its chosen ones. -/
theorem Body.IsReadBy.areEquivalentFamilies_bodyCircles (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    {V : Body F} {a : CircleFamily E} (h : V.IsReadBy d a)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) :
    AreEquivalentFamilies (E.w m) (bodyCircles d m V) a := by
  have := E.isOfType.compactSpace
  have hV := bodyCircles_spec hk hd (V := V) (let ⟨a, ha, _⟩ := h; ⟨_, a, ha⟩)
  exact hV.2.areEquivalentFamilies h hd hV.1.isSmoothEmbedding ha

variable (d m) in
/-- The tuples of points with the label of the pair `P`. -/
def pairTuples (P : BodyPair F) : TupleSystem E := fun a b =>
  {x | ∃ κ, P.label = chernLabel P.lower P.upper κ ∧
    x ∈ chernTuples m (pullback (d.toHomeomorph : C(E.Surface, F)) κ) a b}

variable (d) in
/-- The pairings with a class of the pair `P`. -/
def pairPairings (P : BodyPair F) : Set (C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ) :=
  {χ | ∃ κ, P.label = chernLabel P.lower P.upper κ ∧
    IsClassPairing χ (pullback (d.toHomeomorph : C(E.Surface, F)) κ)}

variable (d m) in
/-- Families of circles of the two handlebodies of the pair `P` with guarded periodic domains. -/
def IsPairSetting (P : BodyPair F) {N : ℕ} (f : Flavour) (c : Fin N → CircleFamily E)
    (T T' : Set (Fin N)) : Prop :=
  ∃ χ ∈ pairPairings d P,
    IsGuardedSetting χ m (bodyCircles d m P.lower) (bodyCircles d m P.upper) f c T T'

variable (d m) in
/-- Circles of the two handlebodies of the pair `P`, with a path over a marked surface. -/
abbrev PairVertex (f : Flavour) (P : BodyPair F) : Type _ :=
  CircleVertex m f (pairTuples d m P) (IsPairSetting d m P) (bodyCircles d m P.lower)
    (bodyCircles d m P.upper)

variable {P : BodyPair F}

/-- The windings that related circles of the two handlebodies have in common are those of the
pair. -/
theorem apply_pullback_eq {κ κ' : H1 F} (hκ : P.label = chernLabel P.lower P.upper κ)
    (hκ' : P.label = chernLabel P.lower P.upper κ') {a b : CircleFamily E}
    (ha : P.lower.IsReadBy d a) (hb : P.upper.IsReadBy d b) {L : H1 E.Surface →ₗ[ℤ] ℤ}
    (hL : L ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b))) :
    L (pullback (d.toHomeomorph : C(E.Surface, F)) κ) =
      L (pullback (d.toHomeomorph : C(E.Surface, F)) κ') := by
  have key : ∀ {V : Body F} {c : CircleFamily E}, V.IsReadBy d c →
      L ∈ windingSpan (range (range ∘ c)) →
        L.comp (pullback (d.toHomeomorph : C(E.Surface, F))) ∈ V.windings := by
    rintro V c ⟨a, ha, hr⟩ h
    have e : (range fun i => (a i).range) = range (range ∘ fun i => d ∘ c i) :=
      congrArg range (funext fun i => (hr i).trans (range_comp d (c i)).symm)
    rw [ha.isOfSystem.windings_eq, e]
    exact comp_pullback_mem_windingSpan d.toHomeomorph _ h
  have h : (L.comp (pullback (d.toHomeomorph : C(E.Surface, F))),
      L (pullback (d.toHomeomorph : C(E.Surface, F)) κ)) ∈ P.label :=
    hκ ▸ ⟨⟨key ha hL.1, key hb hL.2⟩, rfl⟩
  rw [hκ'] at h
  exact h.2.symm

/-- Sets of tuples for a paired system matter for crossing families of the two sides only. -/
theorem IsPairedSystem.congr {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {a₀ b₀ : CircleFamily E}
    {S S' : TupleSystem E} (h : IsPairedSystem χ m a₀ b₀ S)
    (hS : ∀ {a b}, IsDiagramFamily E a → IsDiagramFamily E b → CurveFamily.Crosses a b →
      AreEquivalentFamilies (E.w m) a₀ a → AreEquivalentFamilies (E.w m) b₀ b → S' a b = S a b) :
    IsPairedSystem χ m a₀ b₀ S' := by
  have e : ∀ {N} {c : Fin N → CircleFamily E} (H : AreFamilies E c) {a b : Fin N}, a ≠ b →
      AreEquivalentFamilies (E.w m) a₀ (c a) → AreEquivalentFamilies (E.w m) b₀ (c b) →
        H.gens S' a b = H.gens S a b := fun H a b hab ha hb => by
    simp only [AreFamilies.gens, hS (H.isDiagramFamily a) (H.isDiagramFamily b) (H.crosses a b hab)
      ha hb]
  refine ⟨fun H a b hab ha hb => ?_, fun H a' a b h₁ h₂ h₃ ha' ha hb => ?_,
    fun H a b b' h₁ h₂ h₃ ha hb hb' => ?_, fun H a b hab ha hb => ?_⟩
  · rw [e H hab ha hb]
    exact h.closed H hab ha hb
  · rw [e H h₂ ha hb, e H h₃ ha' hb]
    exact h.mem_lower H h₁ h₂ h₃ ha' ha hb
  · rw [e H h₁ ha hb, e H h₃ ha hb']
    exact h.mem_upper H h₁ h₂ h₃ ha hb hb'
  · rw [e H hab ha hb]
    exact h.pairing H hab ha hb

section Settings

variable (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- **The generators of a pair** are the tuples with the label of one class. -/
theorem pairTuples_eq {κ : H1 F} (hκ : P.label = chernLabel P.lower P.upper κ)
    {a b : CircleFamily E} (ha : IsDiagramFamily E a) (hb : IsDiagramFamily E b)
    (hab : CurveFamily.Crosses a b)
    (ha' : AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) a)
    (hb' : AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) b) :
    pairTuples d m P a b = chernTuples m (pullback (d.toHomeomorph : C(E.Surface, F)) κ) a b := by
  have := E.isOfType.compactSpace
  refine Subset.antisymm ?_ fun x hx => ⟨κ, hκ, hx⟩
  rintro x ⟨κ', hκ', hx⟩
  refine HasLabel.congr (isAttachingFamily_of_isDiagramFamily hk ha m).isCurveFamily
    (isAttachingFamily_of_isDiagramFamily hk hb m).isCurveFamily hab
    (fun k => (ha.isSmoothEmbedding k).isEmbedding) (fun k => (hb.isSmoothEmbedding k).isEmbedding)
    (fun L hL => ?_) hx
  rw [← FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies ha',
    ← FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies hb'] at hL
  exact apply_pullback_eq hκ' hκ (bodyCircles_spec hk hd P.exists_lower).2
    (bodyCircles_spec hk hd P.exists_upper).2 hL

/-- The generators of a pair are a paired system for each of its pairings. -/
theorem isPairedSystem_pairTuples {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : χ ∈ pairPairings d P) :
    IsPairedSystem χ m (bodyCircles d m P.lower) (bodyCircles d m P.upper) (pairTuples d m P) := by
  obtain ⟨κ, hκ, hχ⟩ := hχ
  exact (hχ.isPairedSystem hk m _ _).congr (pairTuples_eq hk hd hκ)

/-- **The settings of a pair** are a class of settings. -/
theorem isSidedClass_isPairSetting :
    IsSidedClass m (pairTuples d m P) (IsPairSetting d m P) where
  isSided := fun ⟨_, hχ, h⟩ => h.isSided hk (hχ.choose_spec.2.apply_realClass)
    (bodyCircles_spec hk hd P.exists_lower).1 (bodyCircles_spec hk hd P.exists_upper).1
    (isPairedSystem_pairTuples hk hd hχ)
  comp := fun ⟨χ, hχ, h⟩ he hn hT hT' => ⟨χ, hχ, h.comp he hn hT hT'⟩
  of_minus := fun ⟨χ, hχ, h⟩ => ⟨χ, hχ, h.of_minus⟩

/-- **The settings of a pair** have references. -/
theorem hasReferences_isPairSetting :
    HasReferences m (IsPairSetting d m P) (bodyCircles d m P.lower) (bodyCircles d m P.upper) :=
  hasReferences_exists_isGuardedSetting hk (fun _ hχ => hχ.choose_spec.2.apply_realClass)
    (bodyCircles_spec hk hd P.exists_lower).1 (bodyCircles_spec hk hd P.exists_upper).1

variable (P) in
omit hd in
/-- A pair has pairings. -/
theorem nonempty_pairPairings : (pairPairings d P).Nonempty := by
  have := E.isOfType.compactSpace
  obtain ⟨κ, hκ⟩ := P.exists_label
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
    (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
  obtain ⟨χ, hχ⟩ := exists_isClassPairing hS (isAttachingFamily_of_isDiagramFamily hk
    (isDiagramFamily_lower E) ⟨0, by omega⟩) (pullback (d.toHomeomorph : C(E.Surface, F)) κ)
  exact ⟨χ, κ, hκ, hχ⟩

variable (P) in
/-- **There are circles of a pair** with a path. -/
theorem nonempty_pairVertex (f : Flavour) (Z : MarkedSurface E.Surface) :
    ∃ v : PairVertex d m f P, v.surface = Z := by
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings P hk
  obtain ⟨a, b, h⟩ := exists_isGuardedSetting hk hχ.choose_spec.2.apply_realClass
    (bodyCircles_spec hk hd P.exists_lower).1 (bodyCircles_spec hk hd P.exists_upper).1
  obtain ⟨t⟩ := nonempty_pathDatum (D := withCircles (h.areFamilies.isDiagramFamily 0)
    (h.areFamilies.isDiagramFamily 1) (h.areFamilies.crosses 0 1 (by decide)))
    {x | x.1 ∈ pairTuples d m P a b} Z
  exact ⟨⟨a, b, _, _, _, h.lower 0 rfl, h.upper 1 rfl, ⟨χ, hχ, h.of_minus⟩, Z, t⟩, rfl⟩

end Settings

end FurtherProofs.FloerNaturality
