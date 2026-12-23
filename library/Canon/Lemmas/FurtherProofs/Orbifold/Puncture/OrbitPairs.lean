/-
Pairs of solutions on the halves of a neck, without some points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.AllPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CarriedPulls
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.MatchedSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ReindexedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricSolutions

/-!
# Pairs of solutions without some points

A four-orbifold is cut along a neck, and finitely many points off the neck are taken away.  The
pairs of solutions on the halves which have the same limit on the neck are then those on all pairs
of bundles which are the same without these points.

## Main result

* `FurtherProofs.Orbifold.LongNeck.ncard_orbitPairs_eq_sum`
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle.Ends
open QuaternionBundle (areSymmetric_of_isGaugeEquivalent equivalence_areSymmetric
  innerAutomorphisms_le_symmetries isGaugeEquivalent_coarsen_iff)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M'] {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ ι : Type}
  [Finite ι] {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} {ε : κ → ℝ}
  {T T₁ T₂ : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {C D : Set M}

section Classes

variable {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {A A₁ A₂ : M → FormSpace}

/-- Bounded connections without the points. -/
private theorem isField_pull (p : Puncture W' W j q D) (hA : F.theory.IsField A) :
    F'.theory.IsField (p.pull A) :=
  ⟨p.isConnection_pull hA.1, (p.exists_norm_pull_le_iff hA.1).2 hA.2⟩

variable [J.Boundaryless]

omit [Finite ι] in
/-- **Connections with the same class** on one bundle. -/
private theorem quot_mk_eq_iff (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hA₁ : F.theory.IsField A₁) (hA₂ : F.theory.IsField A₂) :
    Quot.mk (F.AreSymmetric (W.symmetries G)) A₁ = Quot.mk _ A₂ ↔ W.AreCarried W G A₂ A₁ :=
  (equivalence_areSymmetric.quot_mk_eq_iff _ _).trans <|
    (isGaugeEquivalent_coarsen_iff (innerAutomorphisms_le_symmetries hG) hA₁ hA₂).symm.trans
      (areCarried_iff hG hA₁ hA₂).symm

end Classes

section Half

variable [T2Space M] [T2Space M'] [J.Boundaryless] {K : SliceDatum J} {σ : ℝ}
  {W : F.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => σ) ε)}
  {W' : F'.Ends (Sum.elim (Sum.elim (fun _ : Fin 1 => K) N) N₀)
    (Sum.elim (Sum.elim (fun _ => σ) ε) fun _ => 1)}
  {W₁ : F'.Ends (Sum.elim (fun _ : Fin 1 => K) (Sum.elim N N₀))
    (Sum.elim (fun _ => σ) (Sum.elim ε fun _ => 1))}
  (hW₁ : W₁.IsReindexed W' (Equiv.sumAssoc _ _ _).symm)
  {GK : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {GN : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  (hGK : K.bundle.innerAutomorphisms ≤ GK) (hGN : ∀ k, (N k).bundle.innerAutomorphisms ≤ GN k)
include hGK hGN

omit [Finite ι] [T2Space M] in
/-- **Connections with the same class** on a half of a neck. -/
private theorem quot_mk_half_eq_iff {A₁ A₂ : M → FormSpace} (hA₁ : F.theory.IsField A₁)
    (hA₂ : F.theory.IsField A₂) :
    Quot.mk (F.AreSymmetric (W.symmetries (Sum.rec (fun _ => GK) GN))) A₁ = Quot.mk _ A₂ ↔
      W.AreCarried W (Sum.rec (fun _ => GK) GN) A₂ A₁ :=
  quot_mk_eq_iff (Sum.rec (fun _ => hGK) hGN) hA₁ hA₂

include hW₁

/-- **Connections with the same class without the points** on a half of a neck. -/
private theorem quot_mk_pull_eq_iff {hWC : ∀ x, 0 < W.time x → x ∈ C} {h₁ : F₁.IsRelative F C}
    {h₂ : F₂.IsRelative F C} (p₁ : Puncture W' (h₁.ends W hWC) j q D)
    (p₂ : Puncture W' (h₂.ends W hWC) j q D) {A₁ A₂ : M → FormSpace} (hA₁ : F₁.theory.IsField A₁)
    (hA₂ : F₂.theory.IsField A₂) :
    Quot.mk (F'.AreSymmetric (W₁.symmetries (Sum.rec (fun _ => GK) (outerGroups N₀ GN))))
      (p₁.pull A₁) = Quot.mk _ (p₂.pull A₂) ↔
        (h₂.ends W hWC).AreCarried (h₁.ends W hWC) (Sum.rec (fun _ => GK) GN) A₂ A₁ := by
  have h1 : T₂.IsIdentification T₁ (.refl M) := by
    simpa using h₂.isIdentification_frame.trans h₁.isIdentification_frame.symm
  have h2 : W₁.symmetries (Sum.rec (fun _ => GK) (outerGroups N₀ GN)) =
      W'.symmetries (outerGroups N₀ (Sum.rec (fun _ => GK) GN)) :=
    hW₁.symmetries_eq (Sum.rec (fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl))
  rw [h2, quot_mk_eq_iff (Sum.rec (Sum.rec (fun _ => hGK) hGN) fun i =>
    (N₀ i).bundle.innerAutomorphisms_le) (isField_pull p₁ hA₁) (isField_pull p₂ hA₂)]
  exact p₂.areCarried_pull_iff p₁ (fun _ => rfl) (fun _ => rfl) h1
    F'.toMetricBundle.isIdentification_refl.toIsIdentification hA₂.1 hA₁.1

variable [MeasurableSpace E] [BorelSpace E] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M'] [MeasurableSpace M'] [BorelSpace M'] [Finite κ]
  {Q : Family F Unit} {Q' : Family F' Unit} {p : Puncture W' W j q D} (hK : K.IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN₀ : ∀ k, (N₀ k).IsMorse) (h0 : ∀ k A y, (N₀ k).term.toFun A y = 0)
  (hM : ∀ V : Set M, IsClopen V → V.Nonempty → ∃ y ∈ V, 0 < W.time y) (hQ : p.IsPulled Q' Q)
  (hQc : Q.IsCylindrical W) (hQc' : Q'.IsCylindrical W') {u : Fin 1 → K.CriticalClass}
include hK hN hN₀ h0 hM hQ hQc hQc'

/-- A regular solution on a half of a neck without the points. -/
private theorem exists_isRegularSolution_outer {x a} {A : M → FormSpace}
    (h : W.IsRegularSolution Q () (Sum.rec u x) a A) : ∃ A' y C,
      Quot.mk (F'.AreSymmetric (W₁.symmetries (Sum.rec (fun _ => GK) (outerGroups N₀ GN))))
        (p.pull A) = Quot.mk _ A' ∧ W₁.IsRegularSolution Q' () (Sum.rec u (Sum.rec x y))
          (Sum.rec (fun k => a (.inl k)) (Sum.rec (fun k => a (.inr k)) C)) A' := by
  obtain ⟨A', y, C, hA, h1⟩ := hQ.exists_isRegularSolution_pull h0 (Sum.rec (fun _ => hK) hN) hN₀ hM
    hQc hQc' h
  exact ⟨A', y, C, Quot.sound (areSymmetric_of_isGaugeEquivalent (innerAutomorphisms_le_symmetries
    (Sum.rec (fun _ => hGK) (Sum.rec hGN fun i => (N₀ i).bundle.innerAutomorphisms_le)))
      (isField_pull p h.isSolution.isField) h1.isSolution.isField hA), (hW₁.isRegularSolution_iff
        (Sum.rec (fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl))
          (Sum.rec (fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl))).2 h1⟩

/-- A regular solution on a half of a neck with the points. -/
private theorem exists_isRegularSolution_inner
    (ht : ∀ i, Subsingleton ((N₀ i).Orbit (N₀ i).bundle.automorphisms)) (hC : IsClosed C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (hCD : Disjoint C D) (hQC : Q.IsWithin C)
    {x a} {A' : M' → FormSpace} (h : W₁.IsRegularSolution Q' () (Sum.rec u x) a A') :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h : F₁.IsRelative F C)
      (p₁ : Puncture W' (h.ends W hWC) j q D) (A : M → FormSpace),
      Quot.mk (F'.AreSymmetric (W₁.symmetries (Sum.rec (fun _ => GK) (outerGroups N₀ GN)))) A' =
        Quot.mk _ (p₁.pull A) ∧ (h.ends W hWC).IsRegularSolution (h.carryFamily hC hQC) ()
          (Sum.rec u fun k => x (.inl k)) (Sum.rec (fun k => a (.inl k)) fun k => a (.inr (.inl k)))
            A := by
  have h1 := (hW₁.isRegularSolution_iff
    (x := Sum.rec (Sum.rec u fun k => x (.inl k)) fun k => x (.inr k))
    (B := Sum.rec (Sum.rec (fun k => a (.inl k)) fun k => a (.inr (.inl k)))
      fun k => a (.inr (.inr k)))
    (Sum.rec (fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl))
      (Sum.rec (fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl))).1 h
  obtain ⟨T₁, F₁, h₁, p₁, A, hA, h2⟩ := hQ.exists_isRegularSolution h0 (Sum.rec (fun _ => hK) hN)
    hN₀ hM hQc hQc' ht hC hWC hCD hQC h1
  exact ⟨T₁, F₁, h₁, p₁, A, Quot.sound (areSymmetric_of_isGaugeEquivalent
    (innerAutomorphisms_le_symmetries (Sum.rec (fun _ => hGK)
      (Sum.rec hGN fun i => (N₀ i).bundle.innerAutomorphisms_le))) h.isSolution.isField
        (isField_pull p₁ h2.isSolution.isField) hA.symm), h2⟩

end Half

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {L R L' R' : Type*} [TopologicalSpace L] [OrbifoldSpace I L] [T2Space L]
  [SigmaCompactSpace L] [MeasurableSpace L] [BorelSpace L] [TopologicalSpace R] [OrbifoldSpace I R]
  [T2Space R] [SigmaCompactSpace R] [MeasurableSpace R] [BorelSpace R] [TopologicalSpace L']
  [OrbifoldSpace I L'] [T2Space L'] [SigmaCompactSpace L'] [MeasurableSpace L'] [BorelSpace L']
  [TopologicalSpace R'] [OrbifoldSpace I R'] [T2Space R'] [SigmaCompactSpace R']
  [MeasurableSpace R'] [BorelSpace R'] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' ι ι' : Type} [Finite κ] [Finite κ']
  [Finite ι] [Finite ι'] {K : SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {N₀ : ι → SliceDatum J} {N₀' : ι' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  -- the two parts
  {T : MetricFrame I L 4} {S : MetricFrame I R 4} {F : QuaternionBundle T} {G : QuaternionBundle S}
  {W : F.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {U : G.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {Q : Family F Unit} {P : Family G Unit} {GK : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {GN : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {GN' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  -- the two parts without some points
  {T' : MetricFrame I L' 4} {S' : MetricFrame I R' 4} {F' : QuaternionBundle T'}
  {G' : QuaternionBundle S'}
  {W' : F'.Ends (Sum.elim (Sum.elim (fun _ : Fin 1 => K) N) N₀)
    (Sum.elim (Sum.elim (fun _ => 1) ε) fun _ => 1)}
  {U' : G'.Ends (Sum.elim (Sum.elim (fun _ : Fin 1 => K) N') N₀')
    (Sum.elim (Sum.elim (fun _ => -1) ε') fun _ => 1)}
  {i : OpenPartialHomeomorph L' L} {j : OpenPartialHomeomorph R' R} {p : ι → L} {q : ι' → R}
  {C D : Set L} {C' D' : Set R}

omit [T2Space L] [SigmaCompactSpace L] [T2Space R] [SigmaCompactSpace R] [Finite κ] [Finite κ'] in
/-- **Pairs of regular solutions** with the same limit on the neck. -/
private theorem mem_orbitPairs_iff {s t p} : p ∈ orbitPairs W U Q P GK GN GN' s t ↔
    ∃ x y u a b A B, (∀ k, SliceDatum.orbit (GN k) (x k) = s k) ∧
      (∀ k, SliceDatum.orbit (GN' k) (y k) = t k) ∧ W.IsRegularSolution Q () (Sum.rec u x) a A ∧
        U.IsRegularSolution P () (Sum.rec u y) b B ∧ (∀ k, a (.inl k) = b (.inl k)) ∧
          p = (Quot.mk _ A, Quot.mk _ B) := by
  refine ⟨fun ⟨x, y, u, A, B, hx, hy, ⟨h1, h2, h3, h4, a, b, ha, hb, hab⟩, hp⟩ =>
    ⟨x, y, u, a, b, A, B, hx, hy, ⟨h1.1, h3, h1.2.1, ha⟩, ⟨h2.1, h4, h2.2.1, hb⟩, hab, hp⟩,
    fun ⟨x, y, u, a, b, A, B, hx, hy, h1, h2, hab, hp⟩ => ⟨x, y, u, A, B, hx, hy,
      ⟨⟨h1.1, h1.3, trivial⟩, ⟨h2.1, h2.3, trivial⟩, h1.2, h2.2, a, b, h1.4, h2.4, hab⟩, hp⟩⟩

omit [T2Space L] [SigmaCompactSpace L] [T2Space R] [SigmaCompactSpace R] [Finite κ] [Finite κ'] in
/-- Pairs of classes of solutions are those of bounded connections. -/
private theorem isField_of_mem_orbitPairs {s t} {A : L → FormSpace} {B : R → FormSpace}
    (h : (Quot.mk _ A, Quot.mk _ B) ∈ orbitPairs W U Q P GK GN GN' s t) :
    F.theory.IsField A ∧ G.theory.IsField B := by
  obtain ⟨x, y, u, a, b, A₁, B₁, -, -, h1, h2, -, h3⟩ := mem_orbitPairs_iff.1 h
  obtain ⟨⟨-, -, c, hc, rfl⟩, -, -, d, hd, rfl⟩ := And.intro
    ((equivalence_areSymmetric.quot_mk_eq_iff _ _).1 (congrArg Prod.fst h3).symm)
    ((equivalence_areSymmetric.quot_mk_eq_iff _ _).1 (congrArg Prod.snd h3).symm)
  exact ⟨hc.isField_carry.2 h1.isSolution.isField, hd.isField_carry.2 h2.isSolution.isField⟩

variable (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
  (hN₀ : ∀ k, (N₀ k).IsMorse) (hN₀' : ∀ k, (N₀' k).IsMorse)
  (h0 : ∀ k A y, (N₀ k).term.toFun A y = 0) (h0' : ∀ k A y, (N₀' k).term.toFun A y = 0)
  (ht : ∀ k, Subsingleton ((N₀ k).Orbit (N₀ k).bundle.automorphisms))
  (ht' : ∀ k, Subsingleton ((N₀' k).Orbit (N₀' k).bundle.automorphisms))
  (hL : ∀ V : Set L, IsClopen V → V.Nonempty → ∃ y ∈ V, 0 < W.time y)
  (hR : ∀ V : Set R, IsClopen V → V.Nonempty → ∃ y ∈ V, 0 < U.time y)
  (hQc : Q.IsCylindrical W) (hPc : P.IsCylindrical U) {hp : Puncture W' W i p D}
  {hq : Puncture U' U j q D'} {Q' : Family F' Unit} {P' : Family G' Unit} (hQ' : hp.IsPulled Q' Q)
  (hQc' : Q'.IsCylindrical W') (hP' : hq.IsPulled P' P) (hPc' : P'.IsCylindrical U')
  {W₁ : F'.Ends (Sum.elim (fun _ : Fin 1 => K) (Sum.elim N N₀))
    (Sum.elim (fun _ => 1) (Sum.elim ε fun _ => 1))}
  {U₁ : G'.Ends (Sum.elim (fun _ : Fin 1 => K) (Sum.elim N' N₀'))
    (Sum.elim (fun _ => -1) (Sum.elim ε' fun _ => 1))}
  (hW₁ : W₁.IsReindexed W' (Equiv.sumAssoc _ _ _).symm)
  (hU₁ : U₁.IsReindexed U' (Equiv.sumAssoc _ _ _).symm)
  (hGK : K.bundle.innerAutomorphisms ≤ GK) (hGN : ∀ k, (N k).bundle.innerAutomorphisms ≤ GN k)
  (hGN' : ∀ k, (N' k).bundle.innerAutomorphisms ≤ GN' k)
include hK hN hN' hN₀ hN₀' h0 h0' ht ht' hL hR hQc hPc hQ' hQc' hP' hPc' hW₁ hU₁ hGK hGN hGN'

/-- Pairs of regular solutions are such pairs without the points. -/
private theorem exists_pull_mem_orbitPairs {s s' t t' ω}
    (hω : ω ∈ orbitPairs W U Q P GK GN GN' s s') : ∃ A B, F.theory.IsField A ∧
      G.theory.IsField B ∧ ω = (Quot.mk _ A, Quot.mk _ B) ∧
        (Quot.mk _ (hp.pull A), Quot.mk _ (hq.pull B)) ∈ orbitPairs W₁ U₁ Q' P' GK
          (outerGroups N₀ GN) (outerGroups N₀' GN') (fun k => k.rec s t) fun k => k.rec s' t' := by
  obtain ⟨x, y, u, a, b, A, B, hx, hy, hA, hB, hab, rfl⟩ := mem_orbitPairs_iff.1 hω
  obtain ⟨A', x', a', hA', h1⟩ :=
    exists_isRegularSolution_outer hW₁ hGK hGN hK hN hN₀ h0 hL hQ' hQc hQc' hA
  obtain ⟨B', y', b', hB', h2⟩ :=
    exists_isRegularSolution_outer hU₁ hGK hGN' hK hN' hN₀' h0' hR hP' hPc hPc' hB
  exact ⟨A, B, hA.isSolution.isField, hB.isSolution.isField, rfl, mem_orbitPairs_iff.2
    ⟨Sum.rec x x', Sum.rec y y', u, _, _, A', B', Sum.rec hx fun i => (ht i).elim _ _,
      Sum.rec hy fun i => (ht' i).elim _ _, h1, h2, hab, Prod.ext hA' hB'⟩⟩

variable (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C) (hQ : Q.IsWithin C) (hC' : IsClosed C')
  (hU : ∀ x, 0 < U.time x → x ∈ C') (hP : P.IsWithin C') (hCD : Disjoint C D)
  (hCD' : Disjoint C' D')
include hCD hCD'

/-- Pairs of regular solutions without the points are such pairs with them. -/
private theorem exists_mem_orbitPairs {s s' t t' ω}
    (hω : ω ∈ orbitPairs W₁ U₁ Q' P' GK (outerGroups N₀ GN) (outerGroups N₀' GN')
      (fun k => k.rec s t) fun k => k.rec s' t') :
    ∃ (T₂ : MetricFrame I L 4) (F₂ : QuaternionBundle T₂) (h : F₂.IsRelative F C)
      (S₂ : MetricFrame I R 4) (G₂ : QuaternionBundle S₂) (h' : G₂.IsRelative G C')
      (p₂ : Puncture W' (h.ends W hW) i p D) (q₂ : Puncture U' (h'.ends U hU) j q D')
      (A : L → FormSpace) (B : R → FormSpace), (Quot.mk _ A, Quot.mk _ B) ∈
        orbitPairs (h.ends W hW) (h'.ends U hU) (h.carryFamily hC hQ) (h'.carryFamily hC' hP) GK GN
          GN' s s' ∧ ω = (Quot.mk _ (p₂.pull A), Quot.mk _ (q₂.pull B)) := by
  obtain ⟨x, y, u, a, b, A', B', hx, hy, hA', hB', hab, rfl⟩ := mem_orbitPairs_iff.1 hω
  obtain ⟨T₂, F₂, h, p₂, A, hA, h1⟩ := exists_isRegularSolution_inner hW₁ hGK hGN hK hN hN₀ h0 hL
    hQ' hQc hQc' ht hC hW hCD hQ hA'
  obtain ⟨S₂, G₂, h', q₂, B, hB, h2⟩ := exists_isRegularSolution_inner hU₁ hGK hGN' hK hN' hN₀' h0'
    hR hP' hPc hPc' ht' hC' hU hCD' hP hB'
  exact ⟨T₂, F₂, h, S₂, G₂, h', p₂, q₂, A, B, mem_orbitPairs_iff.2 ⟨_, _, u, _, _, A, B,
    fun k => hx (.inl k), fun k => hy (.inl k), h1, h2, hab, rfl⟩, Prod.ext hA hB⟩

/-- **The pairs of solutions without some points** are those on all pairs of bundles which are the
same without these points. -/
theorem ncard_orbitPairs_eq_sum {β : Type} [Fintype β] {T₁ : β → MetricFrame I L 4}
    {F₁ : ∀ k, QuaternionBundle (T₁ k)} {hF : ∀ k, (F₁ k).IsRelative F C}
    {S₁ : β → MetricFrame I R 4} {G₁ : ∀ k, QuaternionBundle (S₁ k)}
    {hG : ∀ k, (G₁ k).IsRelative G C'} (hF₁ : ∀ k, Nonempty (Puncture W' ((hF k).ends W hW) i p D))
    (hG₁ : ∀ k, Nonempty (Puncture U' ((hG k).ends U hU) j q D'))
    (h : AreAllPairs W U GK GN GN' W' U' i j p q D D' hC hW hQ hC' hU hP hF hG) (s s' t t')
    (hfin : (orbitPairs W₁ U₁ Q' P' GK (outerGroups N₀ GN) (outerGroups N₀' GN')
      (fun k => k.rec s t) fun k => k.rec s' t').Finite) :
    (orbitPairs W₁ U₁ Q' P' GK (outerGroups N₀ GN) (outerGroups N₀' GN') (fun k => k.rec s t)
        fun k => k.rec s' t').ncard =
      ∑ k, (orbitPairs ((hF k).ends W hW) ((hG k).ends U hU) ((hF k).carryFamily hC hQ)
        ((hG k).carryFamily hC' hP) GK GN GN' s s').ncard := by
  set S := fun k => orbitPairs ((hF k).ends W hW) ((hG k).ends U hU) ((hF k).carryFamily hC hQ)
    ((hG k).carryFamily hC' hP) GK GN GN' s s'
  set S' := orbitPairs W₁ U₁ Q' P' GK (outerGroups N₀ GN) (outerGroups N₀' GN') (fun k => k.rec s t)
    fun k => k.rec s' t'
  let p₁ (k) := (hF₁ k).some
  let q₁ (k) := (hG₁ k).some
  choose A B hA hB hAB hmem using fun k (ω : S k) => exists_pull_mem_orbitPairs
    (W := (hF k).ends W hW) (U := (hG k).ends U hU) (hp := p₁ k) (hq := q₁ k) (t := t) (t' := t') hK
    hN hN' hN₀ hN₀' h0 h0' ht ht' hL hR (hQc.carry_of_isRelative (hF k) hC hQ hW)
    (hPc.carry_of_isRelative (hG k) hC' hP hU) (hQ'.carry_of_isRelative (hF k) hC hW hCD hQ _) hQc'
    (hP'.carry_of_isRelative (hG k) hC' hU hCD' hP _) hPc' hW₁ hU₁ hGK hGN hGN' ω.2
  have hf : Function.Bijective fun ω : Σ k, S k => (⟨_, hmem ω.1 ω.2⟩ : S') := by
    refine ⟨fun ⟨k, ω⟩ ⟨l, ω'⟩ h1 => ?_, fun ω => ?_⟩
    · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h1)
      rw [quot_mk_pull_eq_iff hW₁ hGK hGN (p₁ k) (p₁ l) (hA k ω) (hA l ω')] at h2
      rw [quot_mk_pull_eq_iff hU₁ hGK hGN' (q₁ k) (q₁ l) (hB k ω) (hB l ω')] at h3
      obtain rfl := h.eq_of_areCarried (hAB l ω' ▸ ω'.2) (hAB k ω ▸ ω.2) h2 h3
      rw [← quot_mk_half_eq_iff hGK hGN (hA l ω) (hA l ω')] at h2
      rw [← quot_mk_half_eq_iff hGK hGN' (hB l ω) (hB l ω')] at h3
      exact congrArg (Sigma.mk l)
        (Subtype.ext ((hAB l ω).trans (.trans (Prod.ext h2 h3) (hAB l ω').symm)))
    · obtain ⟨T₂, F₂, h₂, S₂, G₂, h₂', p₂, q₂, A₂, B₂, h1, h2⟩ := exists_mem_orbitPairs hK hN hN'
        hN₀ hN₀' h0 h0' ht ht' hL hR hQc hPc hQ' hQc' hP' hPc' hW₁ hU₁ hGK hGN hGN' hC hW hQ hC' hU
        hP hCD hCD' ω.2
      obtain ⟨k, A₃, B₃, h3, h4, h5⟩ := h.exists_areCarried h₂ h₂' ⟨p₂⟩ ⟨q₂⟩ h1
      obtain ⟨hA₂, hB₂⟩ := isField_of_mem_orbitPairs h1
      obtain ⟨hA₃, hB₃⟩ := isField_of_mem_orbitPairs h3
      obtain ⟨h6, h7⟩ := Prod.ext_iff.1 (hAB k ⟨_, h3⟩).symm
      rw [quot_mk_half_eq_iff hGK hGN (hA k _) hA₃] at h6
      rw [quot_mk_half_eq_iff hGK hGN' (hB k _) hB₃] at h7
      exact ⟨⟨k, _, h3⟩, Subtype.ext (.trans (Prod.ext
        ((quot_mk_pull_eq_iff hW₁ hGK hGN (p₁ k) p₂ (hA k _) hA₂).2 (h4.trans h6))
        ((quot_mk_pull_eq_iff hU₁ hGK hGN' (q₁ k) q₂ (hB k _) hB₂).2 (h5.trans h7))) h2.symm)⟩
  have : Finite S' := hfin
  have := Finite.of_injective _ hf.1
  have : ∀ k, Finite (S k) := fun k => .of_injective _ (sigma_mk_injective (β := fun k => S k))
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_sigma]
  exact Finset.sum_congr rfl fun k _ => Nat.card_coe_set_eq _

end LongNeck

end FurtherProofs.Orbifold
