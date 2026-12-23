/-
The representation of a Drinfeld series by horizontal chord diagrams.
-/
import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Links2.Proofs.HorizontalChord.DrinfeldSeries
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Representation
import Canon.Published2.AssociatorBraid.Representation

/-!
# The representation of a Drinfeld series

A Drinfeld series in two noncommuting variables gives a homomorphism from the braid group to the
pairs of an invertible series of horizontal chord diagrams and a permutation of the strands.  The
proofs build it over their own braid group, their own algebra of diagrams and their own notion of a
Drinfeld series.  Along the isomorphisms of these with the official ones it is the representation
`Published2.AssociatorBraid.representation` of a Drinfeld associator with parameter `1`.

## Main results

* `Published2.Links.HorizontalChord.unitsEquiv_relabelUnits`: the action of the permutations.
* `Published2.Links.HorizontalChord.permutedSeriesEquiv`: the group of the pairs.
* `Published2.Links.HorizontalChord.seriesEquiv_crossing`: the series of a crossing.
* `Published2.Links.HorizontalChord.permutedSeriesEquiv_representation`: the representation.
* `Published2.Links.HorizontalChord.seriesEquiv_braidSeries`: the series of a braid.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open _root_.ChordDiagram Published2.Links.ChordDiagram
open Canon (chord)
open Canon.BraidGroup (left right)
open Canon.FiniteType (IsDrinfeldSeries)
open Canon.FiniteType.StrandBlocks
open Canon.HorizontalChordAlgebra (degree)
open SemidirectProduct (inl inr)
open StrandChord.BraidRep (cab pair)

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Renaming the strands of a series of the proofs is the official permutation of the strands. -/
theorem seriesEquiv_relabel (s : Equiv.Perm (Fin m)) (x : Canon.gradedCompletion (degree R m)) :
    seriesEquiv R m (relabel s x) = AssociatorBraid.relabel R s (seriesEquiv R m x) := by
  refine GradedCompletion.ext fun d => ?_
  rw [AssociatorBraid.relabel, GradedCompletion.component_map, seriesEquiv,
    Completion.component_equiv, Completion.component_equiv, relabel,
    Canon.HorizontalChordAlgebra.component_strandMapSeries']
  refine DFunLike.congr_fun (f := (horizontalEquiv R m).toAlgHom.comp
    (Canon.HorizontalChordAlgebra.strandMap _)) (g := (HorizontalAlgebra.permute R s).comp
      (horizontalEquiv R m).toAlgHom)
    (Canon.HorizontalChordAlgebra.algHom_ext fun i j => ?_) _
  by_cases h : i = j
  · rw [h, Canon.chord_self, map_zero, map_zero]
  · change horizontalEquiv R m (Canon.HorizontalChordAlgebra.strandMap _ (chord i j)) =
      HorizontalAlgebra.permute R s (horizontalEquiv R m (chord i j))
    rw [horizontalEquiv_chord R h, HorizontalAlgebra.permute_chord, ← horizontalEquiv_chord,
      Canon.HorizontalChordAlgebra.strandMap_chord, Canon.HorizontalChordAlgebra.blockChord,
      if_neg h]
    simp [Equiv.symm_apply_eq, Finset.filter_eq']

variable (R m) in
/-- The groups of invertible series of horizontal chord diagrams are isomorphic. -/
def unitsEquiv : (Canon.gradedCompletion (degree R m))ˣ ≃*
    (GradedCompletion (HorizontalAlgebra.gradedPart R m))ˣ :=
  Units.mapEquiv (seriesEquiv R m).toMulEquiv

/-- **The action of the permutations** on the invertible series of horizontal chord diagrams is the
official one. -/
theorem unitsEquiv_relabelUnits (s : Equiv.Perm (Fin m))
    (x : (Canon.gradedCompletion (degree R m))ˣ) :
    unitsEquiv R m (relabelUnits s x) = AssociatorBraid.relabelUnits R m s (unitsEquiv R m x) :=
  Units.ext (seriesEquiv_relabel s x.val)

variable (R m) in
/-- **Series with permutations.** The group of the pairs of an invertible series of horizontal chord
diagrams and a permutation of the strands is isomorphic to the official semidirect product. -/
def permutedSeriesEquiv : PermutedSeries R m ≃*
    (GradedCompletion (HorizontalAlgebra.gradedPart R m))ˣ ⋊[AssociatorBraid.relabelUnits R m]
      Equiv.Perm (Fin m) :=
  SemidirectProduct.congr (unitsEquiv R m) (MulEquiv.refl _) fun s =>
    MulEquiv.ext (unitsEquiv_relabelUnits s)

variable [Algebra ℚ R] {Φ : Canon.FreeSeries R (Fin 2)}

/-- **The series of a crossing.** For a Drinfeld series and an odd exponent `c`, the series of the
proofs with `c` half-twists is the first component of the power of exponent `c` of the official
element of the crossing.  So it is the series of the crossing for `c = 1` and the series of the
opposite crossing for `c = -1`. -/
theorem seriesEquiv_crossing (hΦ : IsDrinfeldSeries Φ) (i : Fin (m - 1)) {c : ℤ} (hc : Odd c) :
    seriesEquiv R m (crossing Φ i c) =
      (AssociatorBraid.crossing ((isDrinfeldSeries_iff Φ).1 hΦ) m i ^ c).left.val := by
  have h3 (a : Fin m) : (cab m i.val a = some 0 ↔ a ∈ Finset.Iio (left i)) ∧
      (cab m i.val a = some 1 ↔ a ∈ ({left i} : Finset (Fin m))) ∧
      (cab m i.val a = some 2 ↔ a ∈ ({right i} : Finset (Fin m))) :=
    AssociatorBraid.cab_eq_some_iff (by omega) (by omega) a
  have h2 (a : Fin m) : (pair m i.val a = some 0 ↔ a ∈ ({left i} : Finset (Fin m))) ∧
      (pair m i.val a = some 1 ↔ a ∈ ({right i} : Finset (Fin m))) :=
    AssociatorBraid.pair_eq_some_iff (by omega) (by omega) a
  let s := Braid.BraidGroup.adjSwap m i
  let u := AssociatorBraid.associatorUnit ((isDrinfeldSeries_iff Φ).1 hΦ) (cab m i.val)
  let b := StrandBlocks.blockBraiding R (pair m i.val)
  have hs : s ^ c = s := by
    obtain ⟨k, rfl⟩ := hc
    rw [zpow_add, zpow_mul, zpow_one, zpow_ofNat, sq,
      show s * s = 1 from Equiv.swap_mul_self _ _, one_zpow, one_mul]
  have hb : AssociatorBraid.relabelUnits R m s b = b := Units.ext <| by
    have h := seriesEquiv_halfBraid R (fun a => (h2 a).1) (fun a => (h2 a).2) 1
    rw [zpow_one] at h
    change AssociatorBraid.relabel R (Equiv.swap (left i) (right i)) b.val = b.val
    rw [← h, ← seriesEquiv_relabel, relabel_halfBraid, Finset.map_singleton, Finset.map_singleton,
      halfBraid_comm]
    simp
  have hbs : Commute (inl b) (inr s : _ ⋊[AssociatorBraid.relabelUnits R m] _) := by
    refine SemidirectProduct.ext ?_ ?_
    · simp [hb]
    · simp
  have h0 (b) : ((inl u)⁻¹ * (inl b * inr s) * (inl u)⁻¹⁻¹ :
      _ ⋊[AssociatorBraid.relabelUnits R m] _) =
        ⟨u⁻¹ * b * AssociatorBraid.relabelUnits R m s u, s⟩ :=
    SemidirectProduct.ext (by simp) (by simp)
  have h1 : AssociatorBraid.crossing ((isDrinfeldSeries_iff Φ).1 hΦ) m i =
      (inl u)⁻¹ * (inl b * inr s) * (inl u)⁻¹⁻¹ := (h0 b).symm
  have h4 : assoc (Finset.Iio (left i)) {right i} {left i} Φ =
      relabel (Equiv.swap (left i) (right i))
        (assoc (Finset.Iio (left i)) {left i} {right i} Φ) := by
    rw [relabel_assoc, image_Iio_swap le_rfl, Finset.map_singleton, Finset.map_singleton]
    simp
  have h5 (j : Fin 3) (a : Fin m) := AssociatorBraid.map_rev_eq_some_iff (cab m i.val a) j
  rw [h1, conj_zpow, hbs.mul_zpow, ← map_zpow, ← map_zpow, hs, h0, crossing, map_mul, map_mul, h4,
    seriesEquiv_relabel, seriesEquiv_halfBraid R (fun a => (h2 a).1) (fun a => (h2 a).2),
    seriesEquiv_assoc R (fun a => (h5 0 a).trans (h3 a).2.2) (fun a => (h5 1 a).trans (h3 a).2.1)
      (fun a => (h5 2 a).trans (h3 a).1),
    seriesEquiv_assoc R (fun a => (h3 a).1) (fun a => (h3 a).2.1) (fun a => (h3 a).2.2)]
  rfl

/-- The value of the proofs at a generator of the braid group is the official element of the
crossing. -/
theorem permutedSeriesEquiv_generatorValue (hΦ : IsDrinfeldSeries Φ) (i : Fin (m - 1)) :
    permutedSeriesEquiv R m (generatorValue hΦ i) =
      AssociatorBraid.crossing ((isDrinfeldSeries_iff Φ).1 hΦ) m i := by
  refine SemidirectProduct.ext (Units.ext ?_) rfl
  exact (seriesEquiv_crossing hΦ i odd_one).trans (by rw [zpow_one])

/-- **The representation of the braid group** of the proofs for a Drinfeld series is the official
representation of the Drinfeld associator, at every braid. -/
theorem permutedSeriesEquiv_representation (hΦ : IsDrinfeldSeries Φ)
    (β : Braid.BraidGroup m) :
    permutedSeriesEquiv R m (representation hΦ (Bridge.Braid.groupEquiv m β)) =
      AssociatorBraid.representation ((isDrinfeldSeries_iff Φ).1 hΦ) m β := by
  refine DFunLike.congr_fun (f := (permutedSeriesEquiv R m).toMonoidHom.comp
    ((representation hΦ).comp (Bridge.Braid.groupEquiv m).toMonoidHom))
    (Braid.BraidGroup.hom_ext fun i => ?_) β
  refine (congrArg (fun x => permutedSeriesEquiv R m (representation hΦ x))
    (Bridge.Braid.groupEquiv_σ i)).trans ?_
  rw [representation, Canon.BraidGroup.lift_σ, permutedSeriesEquiv_generatorValue,
    AssociatorBraid.representation, Braid.BraidGroup.lift_σ]

/-- **The series of a braid** of the proofs for a Drinfeld series is the first component of the
image of the braid under the official representation. -/
theorem seriesEquiv_braidSeries (hΦ : IsDrinfeldSeries Φ) (β : Braid.BraidGroup m) :
    seriesEquiv R m (braidSeries hΦ (Bridge.Braid.groupEquiv m β)) =
      (AssociatorBraid.representation ((isDrinfeldSeries_iff Φ).1 hΦ) m β).left.val :=
  congrArg (fun x => x.left.val) (permutedSeriesEquiv_representation hΦ β)

end Published2.Links.HorizontalChord

end
