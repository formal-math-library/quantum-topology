/-
One pair of families with a top generator gives those of all guarded families.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.MarkedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.FamilyPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.MultiLifts

/-!
# Diagrams with a top generator

A top generator of a pointed diagram over one marked surface gives such over all of them, so it is a
property of the diagram.  If one admissible pair of families of two handlebodies has it, then so
have all pairs in guarded families of these handlebodies.  This holds for every property of diagrams
that is kept by changes of the complex structure and of the families of an exchange.

## Main definitions

* `FurtherProofs.FloerNaturality.HasTopClass`: diagrams with a top generator.
* `FurtherProofs.FloerNaturality.IsKeptByChanges`: properties that are kept by changes.

## Main results

* `FurtherProofs.FloerNaturality.isKeptByChanges_hasTopClass`: top generators.
* `FurtherProofs.FloerNaturality.IsKeptByChanges.of_isGuardedFamily`: guarded families.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FloerAnalysis.Isotopy
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Diagram

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The diagram has a top generator over a marked surface. -/
def HasTopClass (D : PointedDiagram) (m : Fin D.k) : Prop :=
  ∃ (Z : MarkedSurface D.Surface) (r : PathDatum (diagramTorsion D m) Z),
    HasTop (markedDiagram D Z) m r.2.1

/-- Top generators with another complex structure. -/
theorem HasTopClass.of_marked {D : PointedDiagram} {m : Fin D.k} {X : MarkedSurface D.Surface}
    (h : HasTopClass (markedDiagram D X) m) : HasTopClass D m := by
  have key : ∀ {S : Set (markedDiagram D X).Generator},
      markedGenerator D X '' diagramTorsion D m = S →
      (∃ (Z : MarkedSurface X.Carrier) (r : PathDatum (D := markedDiagram D X) S Z),
        HasTop (markedDiagram (markedDiagram D X) Z) m r.2.1) → HasTopClass D m := by
    rintro _ rfl ⟨Z, r, hr⟩
    exact ⟨markedThrough X Z, throughDatum r, hr⟩
  exact key (image_markedGenerator_torsion X) h

/-- The top generator of a regular path. -/
theorem hasTopClass_of_isRegularPath {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {a b : Fin N}
    {hab : a ≠ b} {Δ : MultiAnalyticData D} {P : D.PathOn} (hP : Δ.IsRegularPath 3 a b hab P)
    (hθ : ∃ θ, IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P θ) :
    HasTopClass (D.pair a b hab) m := by
  obtain ⟨Δ₀, rfl⟩ := exists_markedMultiData_eq (MarkedSurface.refl D.Surface) Δ
  exact ⟨MarkedSurface.refl D.Surface, ⟨Δ₀.pairData a b hab, lowPathOf _ hP⟩, hθ⟩

end Diagram

variable {E : PointedDiagram} {ι : Type*} {N n : ℕ} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  {m : Fin E.k} {f : Flavour} {c : Fin N → CircleFamily E} {β : ι → CircleFamily E} {o i j : ι}
  {σ : Fin N → ι}

/-- **The families of an admissible multi-diagram** are guarded as upper ones. -/
theorem AreFamilies.areGuarded (hk : E.k = 1) (h : AreFamilies E c) (hadm : h.multi.IsAdmissible)
    (T : Set (Fin N)) : AreGuarded χ m f c ∅ T := by
  choose F hF using fun i => exists_cutFamily_of_circles (h.isDiagramFamily i).isSmoothEmbedding
    (h.isDiagramFamily i).disjoint
  have hFu : ∀ i, (F i).union = circleSet (c i) := fun i => iUnion_congr (hF i)
  refine ⟨F, hFu, fun q hq _ k hk' _ hle => h.eq_zero_of_cutValue hF fun x hx => ?_⟩
  have h0 : (k : ℝ) = 0 := by
    have : (2 : ℝ) * k = 0 := hk'.trans (sidePairing_eq_zero_of_upper fun _ h => h.elim)
    linarith
  obtain ⟨φ, hφ, hv⟩ := h.exists_isMultiPeriodicDomain hk hFu hq
  rw [hv]
  by_contra hne
  obtain ⟨-, y, hy, hlt⟩ := hadm φ hφ ⟨x, hx, fun h => hne (by rw [h, Int.cast_zero])⟩
  have := hle y (by rw [iUnion_congr hFu]; exact hy)
  rw [h0, hv] at this
  exact absurd hlt (not_lt.2 (by exact_mod_cast this))

/-- Two families of an admissible diagram are guarded as upper ones. -/
theorem AreFamilies.areGuarded_pair (hk : E.k = 1) {a b : CircleFamily E}
    (h : AreFamilies E ![a, b]) (hadm : (h.pair zero_ne_one).IsAdmissible) (T : Set (Fin 2)) :
    AreGuarded χ m f ![a, b] ∅ T :=
  h.areGuarded hk (isAdmissible_twoFamilies hadm) T

/-- Properties of diagrams that hold over all complex structures together, and for all pairs of a
first and a second upper family of an exchange together. -/
structure IsKeptByChanges (Q : ∀ D : PointedDiagram, Fin D.k → Prop) : Prop where
  /-- Another complex structure. -/
  of_marked {D : PointedDiagram} {m : Fin D.k} {X : MarkedSurface D.Surface}
    (h : Q (markedDiagram D X) m) : Q D m
  /-- Other families of an exchange. -/
  of_isExchangeSetting {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {T T' T'' : Set (Fin N)}
    {S : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsExchangeSetting D m .minus T T' T'' S)
    {a b a' b' : Fin N} (ha : a ∈ T') (hb : b ∈ T'') (ha' : a' ∈ T') (hb' : b' ∈ T'') {hab : a ≠ b}
    (hab' : a' ≠ b') (h : Q (D.pair a b hab) m) : Q (D.pair a' b' hab') m

/-- **Top generators** are kept by changes. -/
theorem isKeptByChanges_hasTopClass [Fact (1 ≤ (3 : ℝ≥0∞))] : IsKeptByChanges HasTopClass where
  of_marked := HasTopClass.of_marked
  of_isExchangeSetting {N D m T T' T'' S} H a b a' b' ha hb ha' hb' hab hab' h := by
    obtain ⟨Z, q, hq⟩ := h
    obtain ⟨Δ⟩ := nonempty_multiAnalyticData D
    obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hab'
    exact ⟨Z, ⟨Δ.pairData a' b' hab', lowPathOf _ hP⟩,
      H.haveTops_marked ha hb q hq Z Δ a' ha' b' hb' hab' P hP⟩

variable {Q : ∀ D : PointedDiagram, Fin D.k → Prop}

/-- A property of the diagram of two families depends on the two families only. -/
theorem AreFamilies.pair_congr {h : AreFamilies E c} {a b : Fin N} {hab : a ≠ b}
    (ht : Q (h.pair hab) m) {c' : Fin n → CircleFamily E} (h' : AreFamilies E c') {a' b' : Fin n}
    (hab' : a' ≠ b') (ha : c a = c' a') (hb : c b = c' b') : Q (h'.pair hab') m := by
  have key : ∀ {x y x' y' : CircleFamily E} (h : AreFamilies E ![x, y])
      (h' : AreFamilies E ![x', y']), x = x' → y = y' → Q (h.pair zero_ne_one) m →
        Q (h'.pair zero_ne_one) m := by
    rintro _ _ _ _ _ _ rfl rfl h
    exact h
  exact key (comp_pair c a b ▸ h.comp (injective_pair hab) le_rfl)
    (comp_pair c' a' b' ▸ h'.comp (injective_pair hab') le_rfl) ha hb ht

/-- **One admissible pair with the property** gives those of all guarded families. -/
theorem IsKeptByChanges.of_isGuardedFamily (hQ : IsKeptByChanges Q) {S : TupleSystem E}
    (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0) (hβ : ∀ i, MOV.IsSystem {E.w m} (β i))
    (hi : i ≠ o) (hj : j ≠ o) (hij : i ≠ j) (hspan : HasExchangeSpan (β o) (β i) (β j))
    (hS : IsPairedSystem χ m (β o) (β i) S) (hS' : IsPairedSystem χ m (β o) (β j) S)
    (h : IsGuardedFamily χ m β o c σ) {b b' : CircleFamily E}
    (hb : AreEquivalentFamilies (E.w m) (β i) b) (hb' : AreEquivalentFamilies (E.w m) (β j) b')
    (hbb : AreFamilies E ![b, b']) (hadm : (hbb.pair zero_ne_one).IsAdmissible)
    (ht : Q (hbb.pair zero_ne_one) m) {a a' : Fin N} (ha : σ a = i) (ha' : σ a' = j)
    (haa : a ≠ a') : Q (h.areFamilies.pair haa) m := by
  have h₀ : IsGuardedFamily χ m β o ![b, b'] ![i, j] := by
    refine ⟨hbb, Fin.forall_fin_two.2 ⟨hb, hb'⟩, ?_⟩
    have e : (![i, j] : Fin 2 → ι) ⁻¹' {o} = ∅ :=
      eq_empty_of_forall_notMem (Fin.forall_fin_two.2 ⟨hi, hj⟩)
    rw [e]
    exact hbb.areGuarded_pair hk hadm _
  -- one family of each side joins both
  obtain ⟨r, h₁, h₁'⟩ := h₀.exists_common h hk hχ hχ (hβ i)
  obtain ⟨r', h₂, h₂'⟩ := h₁.exists_common h₁' hk hχ hχ (hβ j)
  have h3 := hQ.of_isExchangeSetting
    (h₂.isExchangeSetting hk hχ hβ hi hj hij hspan hS hS' .minus) (a := 0) (b := 1) (a' := 2)
    (b' := 3) rfl rfl rfl rfl (hab := by decide) (by decide)
    (AreFamilies.pair_congr ht h₂.areFamilies _ rfl rfl)
  have h4 := hQ.of_isExchangeSetting
    (h₂'.isExchangeSetting hk hχ hβ hi hj hij hspan hS hS' .minus)
    (a := (Fin.last N).castSucc) (b := Fin.last (N + 1)) (a' := a.castSucc.castSucc)
    (b' := a'.castSucc.castSucc) (by simp) (by simp) (by simpa) (by simpa)
    (hab := (Fin.castSucc_lt_last _).ne)
    (fun e => haa (Fin.castSucc_injective _ (Fin.castSucc_injective _ e)))
    (AreFamilies.pair_congr h3 h₂'.areFamilies _ (by simp [Fin.snoc]) (by simp [Fin.snoc]))
  exact AreFamilies.pair_congr h4 h.areFamilies haa (by simp) (by simp)

end FurtherProofs.FloerNaturality
