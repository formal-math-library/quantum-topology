/-
Guards at the torsion generators of admissible multi-diagrams, and the triples of triangle steps.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.GuardedProduct
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.PeriodicSplitting
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame

/-!
# Guards at torsion generators

In an admissible multi-diagram with one basepoint every pair of families has, at its torsion
generators, a guard against the periodic domains of all pairs: the domain of a loop less half its
index is a periodic domain there.  For a structure with torsion first Chern class the pair of an
admissible diagram and the triple of a triangle step are admissible multi-diagrams.

## Main definitions

* `FurtherProofs.FloerNaturality.twoFamilies`: the two families of a diagram.

## Main results

* `FurtherProofs.FloerNaturality.hasDomainGuard_of_isAdmissible`: the guard.
* `FurtherProofs.FloerNaturality.isAdmissible_pointed`,
  `FurtherProofs.FloerNaturality.isAdmissible_twoFamilies`: the pair of an admissible diagram.
* `FurtherProofs.FloerNaturality.isAdmissible_triple_upper`,
  `FurtherProofs.FloerNaturality.isAdmissible_triple_lower`: the triples of triangle steps.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FurtherTheory.FloerNaturality FloerTheory.TriangleEdges
open FloerTheory (mem_offCurves_of_notMem)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Guard

variable {N : ℕ} {D : MultiDiagram N} {i j : Fin N} {T : Set (Fin N)}

/-- Sums of periodic domains of pairs are multi-periodic. -/
theorem isMultiPeriodicDomain_of_blockDomains {P : D.Surface → ℤ} (hP : P ∈ blockDomains D T) :
    D.IsMultiPeriodicDomain P := by
  induction hP using AddSubgroup.closure_induction with
  | mem P hP =>
    obtain ⟨a, -, b, -, hab, hP⟩ := hP
    exact D.isMultiPeriodicDomain_of_pair hab hP
  | zero => exact fun _ => SpinAdmissible.isPeriodicDomain_zero
  | add P P' _ _ h h' => exact fun i => SpinAdmissible.isPeriodicDomain_add (h i) (h' i)
  | neg P _ h => exact h.neg

/-- **The guard of an admissible multi-diagram** against the periodic domains of all its pairs, for
torsion generators of any pair. -/
theorem hasDomainGuard_of_isAdmissible (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j)
    (hadm : D.IsAdmissible) {B : AddSubgroup (D.Surface → ℤ)} (hB : B ≤ blockDomains D univ)
    (W : Set D.Surface) {S : Set (D.Generator i j)} (hS : S ⊆ torsionGenerators D m i j) :
    HasDomainGuard D B W S := by
  intro x hx φ n g P hP hμ hg _ hle
  have hn : 2 * n = 2 * g (D.w m) := hS hx φ _ _ hμ ((hg _ (mem_offCurves_of_notMem
    (fun k => D.w_notMem_circle' m i k) fun k => D.w_notMem_circle' m j k) _).2 rfl)
  have hQ := isMultiPeriodicDomain_of_blockDomains (add_mem (sub_const_mem_blockDomains hk m hij
    (mem_univ i) (mem_univ j) hg) (hB hP))
  by_contra! hne
  obtain ⟨p, hp, hne⟩ := hne
  obtain ⟨-, q, hq, hlt⟩ := hadm _ hQ ⟨p, hp, by simp only [Pi.add_apply]; omega⟩
  have := hle q hq
  simp only [Pi.add_apply] at hlt
  omega

end Guard

/-- The two families of a diagram as a multi-diagram. -/
abbrev twoFamilies (D : PointedDiagram) : MultiDiagram 2 where
  two_le := le_rfl
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve := ![D.lower, D.upper]
  w := D.w
  curve_isSmoothEmbedding i m := by
    fin_cases i
    exacts [D.lower_isSmoothEmbedding m, D.upper_isSmoothEmbedding m]
  curve_disjoint i := by
    fin_cases i
    exacts [D.lower_disjoint, D.upper_disjoint]
  transverse i j hij := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, D.transverse, Isotopy.crosses_swap D.transverse, absurd rfl hij]
  no_triple_point i j l hij hjl hil := by omega
  w_injective := D.w_injective
  w_notMem m i h := by
    fin_cases i
    exacts [D.w_notMem m (Or.inl h), D.w_notMem m (Or.inr h)]
  component i := by
    fin_cases i
    exacts [D.lower_component, D.upper_component]

/-- It is admissible when the diagram is. -/
theorem isAdmissible_twoFamilies {D : PointedDiagram} (h : D.IsAdmissible) :
    (twoFamilies D).IsAdmissible := by
  refine isAdmissible_of_nonneg fun φ hφ hpos p hp => ?_
  have hother : (⋃ j ∈ {j : Fin 2 | j ≠ 0}, ⋃ c, range ((twoFamilies D).curve j c)) =
      circleSet D.upper := by
    ext x
    simp [circleSet, Fin.exists_fin_two]
  have hset : ∀ x, x ∉ (⋃ i, ⋃ c, range ((twoFamilies D).curve i c)) ↔
      x ∈ univ \ (circleSet D.lower ∪ circleSet D.upper) := fun x => by
    simp [circleSet, Fin.exists_fin_two]
  exact h φ (hother ▸ hφ 0) (fun x hx => hpos x ((hset x).2 hx)) p ((hset p).1 hp)

variable {X : BasedThreeManifold} {fl : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- A structure with torsion first Chern class pairs to zero with the periodic domains of a
diagram. -/
theorem hasChernPairing_zero_of_torsion (ht : HasTorsionChernClass X.orientation s)
    (E : AnalyticDiagram X.orientation) {b : Set X.carrier} {φ : X.carrier → ℤ}
    (hφ : IsPeriodicDomain (E.lowerBody ∩ E.upperBody) (circleSet fun i => E.inclusion ∘ E.lower i)
      (circleSet fun i => E.inclusion ∘ E.upper i) b φ) :
    HasChernPairing X.orientation E.lowerBody E.upperBody (fun i => E.inclusion ∘ E.lower i)
      (fun i => E.inclusion ∘ E.upper i) φ s 0 := by
  obtain ⟨e, he, ho⟩ := DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame X.orientation
  obtain ⟨θ, hθ⟩ := DInvariant.FloerAnalysis.Orientation.exists_isDual_of_isPeriodicDomain
    X.orientation
    E.isDiagram.isPointed hφ
  obtain ⟨k, hk⟩ := DInvariant.FloerAnalysis.SpinAdmissible.exists_hasChernPairing X.orientation he
    ho
    (continuous_subtype_val.comp θ.continuous) (fun y => Circle.norm_coe _) hθ s
  obtain ⟨e', he', u, hu, θ', ho', hus, hu', hθ', hθ1, -, hk'⟩ := id hk
  rw [ht e' he' u hu θ' ho' hus hu' hθ' hθ1, mul_zero, Int.cast_eq_zero] at hk'
  exact hk' ▸ hk

/-- **An admissible diagram is admissible as a pair** for a structure with torsion first Chern
class. -/
theorem isAdmissible_pointed (ht : HasTorsionChernClass X.orientation s)
    {E : AnalyticDiagram X.orientation} (hE : E.IsAdmissibleFor fl s) (hd : 0 < E.genus + 1 - 1) :
    (AnalyticBridge.pointed E hd).IsAdmissible := by
  have hC := E.isDiagram.complexStructure
  have hb : E.inclusion '' range (AnalyticBridge.pointed E hd).w = {E.inclusion E.basepoint} := by
    rw [← image_singleton]
    exact congrArg _ range_const
  refine (isAdmissibleDiagram_image_iff hC.isEmbedding (S := univ)).1 ?_
  rw [image_univ, hC.range_eq, hb]
  intro φ hφ hpos y hy
  by_contra hne
  by_cases hneg : (-1 : ℤ) ∈ fl.levels
  · obtain ⟨q, hq, hlt⟩ := hE.1 hneg (-φ) hφ.neg ⟨y, hy, neg_ne_zero.2 hne⟩ 0
      (hasChernPairing_zero_of_torsion ht E hφ.neg)
    exact (neg_pos.1 hlt).not_ge (hpos q hq)
  · obtain ⟨-, q, hq, hlt⟩ := hE.2 hneg φ hφ ⟨y, hy, hne⟩ (hasChernPairing_zero_of_torsion ht E hφ)
    exact hlt.not_ge (hpos q hq)

variable {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {D' : AnalyticDiagram X.orientation} {J' : D'.StructurePath} (hd : 0 < D.genus + 1 - 1)

/-- **The triple of a change of the upper circles is admissible** for a structure with torsion first
Chern class when the two upper families have a generator. -/
theorem isAdmissible_triple_upper (ht : HasTorsionChernClass X.orientation s)
    (σ : UpperTriangleStep fl s D J D' J') (y : (triple σ.toTripleData hd).Generator 1 2) :
    (triple σ.toTripleData hd).IsAdmissible := by
  have hC := D.isDiagram.complexStructure
  have hset := fun {q} => (notMem_triple_iff (hd := hd) σ.toTripleData (q := q)).1
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  refine isAdmissible_of_nonneg fun φ hφ hpos p hp => ?_
  obtain ⟨P, P', hP, hP', hsum⟩ := exists_add_of_isMultiPeriodicDomain (i := 0) (j := 1) (l := 2)
    rfl (by decide) (by decide) (by decide) (by decide)
    (windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent) y hφ
  have h0 : φ D.basepoint = 0 := (hφ 0).2.1 _ ⟨0, rfl⟩
  exact (eq_of_le_of_isAdmissibleForPairings (k₂ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings (hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0))
    (hw ▸ hP.neg) (hw ▸ hP'.neg) SpinAdmissible.isPeriodicDomain_zero
    (hasChernPairing_zero_of_torsion ht D
      (isPeriodicDomain_extend hC.isEmbedding hC.range_eq (hw ▸ hP.neg))) rfl
    (hasChernPairing_zero (upperOutput hd σ) s) (f := fun _ => 0) (f₀ := φ) (by simp [h0])
    (fun w hw => by
      have := hsum w (hset.2 hw)
      simp only [h0]
      omega) (fun w hw => hpos w (hset.2 hw))
    (Or.inl h0.symm) (fun _ => h0.symm) p (hset.1 hp)).symm

/-- **The triple of a change of the lower circles is admissible** for a structure with torsion first
Chern class when the two lower families have a generator. -/
theorem isAdmissible_triple_lower (ht : HasTorsionChernClass X.orientation s)
    (σ : LowerTriangleStep fl s D J D' J') (y : (triple σ.toTripleData hd).Generator 2 0) :
    (triple σ.toTripleData hd).IsAdmissible := by
  have hC := D.isDiagram.complexStructure
  have hset := fun {q} => (notMem_triple_iff (hd := hd) σ.toTripleData (q := q)).2
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  refine isAdmissible_of_nonneg fun φ hφ hpos p hp => ?_
  obtain ⟨P, P', hP, hP', hsum⟩ := exists_add_of_isMultiPeriodicDomain (i := 1) (j := 0) (l := 2)
    rfl (by decide) (by decide) (by decide) (by decide)
    (windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent) ⟨y.1, y.2.symm⟩ hφ
  have h0 : φ D.basepoint = 0 := (hφ 0).2.1 _ ⟨0, rfl⟩
  exact (eq_of_le_of_isAdmissibleForPairings (k₁ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings (hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0))
    (hw ▸ (isPeriodicDomain_swap hP').neg) (hw ▸ (isPeriodicDomain_swap hP).neg)
    SpinAdmissible.isPeriodicDomain_zero rfl
    (hasChernPairing_zero_of_torsion ht D (isPeriodicDomain_extend hC.isEmbedding hC.range_eq
      (hw ▸ (isPeriodicDomain_swap hP).neg)))
    (hasChernPairing_zero (lowerOutput hd σ) s) (f := fun _ => 0) (f₀ := φ) (by simp [h0])
    (fun w hw => by
      have := hsum w (hset.2 hw)
      simp only [h0]
      omega) (fun w hw => hpos w (hset.2 hw))
    (Or.inl h0.symm) (fun _ => h0.symm) p (hset.1 hp)).symm

end FurtherProofs.FloerNaturality
