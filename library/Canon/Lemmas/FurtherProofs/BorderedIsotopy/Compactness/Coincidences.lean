/-
The embedded twisted curves of one class have uniformly few exceptional points.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelLimits
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.Adjunction
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.CurveMap
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.EdgeRadius
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CurveClasses

/-!
# The embedded twisted curves of a class

The multiplicities of a class are bounded, and by the adjunction all embedded curves of a class
with given chords have the same ramification over the open strip.  So their tautological maps
have uniformly few coincidences: outside the branch values and the heights of the punctures the
tuples are of distinct points and miss the puncture.

## Main results

* `BorderedFloer.Isotopy.exists_domain_bound`: bounded multiplicities.
* `BorderedFloer.Isotopy.exists_ramification_eq`: the ramification of a class.
* `BorderedFloer.Isotopy.exists_coincidences`: few coincidences.
* `BorderedFloer.Isotopy.exists_curveMap_bounds`: the bounds for sequences of tautological maps.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer FloerAnalysis
open Metric (closedBall)

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {N : Set H.Surface} {V : H.Surface → ℂ}

variable (H) in
/-- The multiplicities of a class take finitely many values, so they are bounded. -/
theorem exists_domain_bound (n : H.Surface → ℤ) : ∃ M : ℕ,
    ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
      {J : H.StructureFamily} {x y : H.Generator}
      {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
      {u : X → H.Surface} {v : X → ℂ}, IsSimpleCurve H J x y ρs Pm Pp E u v →
        H.IsDomain Pm Pp u v n → ∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M := by
  obtain ⟨B, hB, -, hmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H.1
  refine ⟨∑ z ∈ hB.toFinset, (n z).toNat, fun h hn a ha => ?_⟩
  obtain ⟨z, hz, hzc⟩ := hmeet a ha
  rw [← Adjunction.domain_eq_of_mem h hn ha hzc]
  calc n z ≤ ((n z).toNat : ℤ) := Int.self_le_toNat _
    _ ≤ _ := by
      exact_mod_cast Finset.single_le_sum (f := fun z => (n z).toNat) (fun _ _ => Nat.zero_le _)
        (hB.mem_toFinset.2 hz)

/-- **The ramification of a class.** The embedded curves of a class with given chords have one
ramification over the open strip. -/
theorem exists_ramification_eq (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    ∃ r : ℕ, ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
      (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ),
      H.IsCurve J x y ρs Pm Pp E u v → H.IsDomain Pm Pp u v n →
        ramification H.1 Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1} = r := by
  classical
  let m : H.Surface → ℤ := fun a =>
    if h : ∃ m, H.HasQuadrantSum n a m then h.choose else 0
  refine ⟨((2 * ((∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) + 2 * twiceIotaSequence ρs -
    2 * Strips.Adjunction.maslovNumber H.1 V n x y)) / 8).toNat, fun X _ _ Pm Pp E u v hc hn => ?_⟩
  have hs := isSimpleCurve_of_isCurve hc
  have hd := hs.isChordDomain hN hJ hn
  have hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a) := fun a ha => by
    have hab : a ∈ H.alphaSet ∩ H.betaSet := ha.elim
      (fun h => ⟨(x.2.1 h).1.1, (x.2.1 h).2⟩) fun h => ⟨(y.2.1 h).1.1, (y.2.1 h).2⟩
    have hex := IndexAdditivity.exists_hasQuadrantSum hd.corners hab
    simp only [m, dif_pos hex]
    exact hex.choose_spec
  have hid := Adjunction.adjunction_of_isCurve hc hN hJ hV hn hd hm
  rw [hs.eulerCharacteristic_eq] at hid
  omega

/-- Over the open strip off the branch values the values of an embedded curve are distinct, and
over the edge at one it meets the puncture only at the heights of its punctures. -/
theorem exists_coincidences (h : H.IsCurve J x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w) :
    HasFewCoincidences H.1
      (ramification H.1 Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1} + (ρs.map Finset.card).sum) w := by
  classical
  have hs := isSimpleCurve_of_isCurve h
  obtain ⟨hle, -, hfin⟩ := hs.fibre_bounds
  obtain ⟨w', hw', hpts, -⟩ := hs.exists_isTautological
  obtain rfl := hw.unique hw'
  set fib : ℂ → Set X := fun z => {q | q ∉ Pm ∪ Pp ∧ v q = z}
  obtain ⟨T, hT, hram⟩ := hs.exists_ramification_eq_sum (S := {w | w.re ∈ Ioo (0 : ℝ) 1})
    fun z hz => Ioo_subset_Icc_self hz
  have hE : E.Finite := h.punctures.1.subset subset_union_right
  refine ⟨T ∪ v '' E, T.finite_toSet.union (hE.image v), ?_, fun z hz hzS => ?_,
    fun t ht hp => ?_⟩
  · refine (ncard_union_le _ _).trans (add_le_add ?_ ((ncard_image_le hE).trans ?_))
    · rw [hram, ncard_coe_finset, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun z hz => Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt ?_)
      obtain ⟨hz1, hz2⟩ := (hT z).1 hz
      exact (hle z (Ioo_subset_Icc_self hz1)).2.lt_of_ne hz2
    · obtain ⟨t, lab, -, hlab, -⟩ := h.chords
      rw [← Nat.card_coe_set_eq, ← Set.ncard_univ, ← hlab.injOn.ncard_image, hlab.image_eq]
      have hset : ({l | l.2 ∈ ρs[(l.1 : ℕ)]} : Set (Fin ρs.length × _)) =
          ((Finset.univ.filter fun l : Fin ρs.length × (Fin (4 * k) × Fin (4 * k)) =>
            l.2 ∈ ρs[(l.1 : ℕ)]) : Set _) := by simp
      rw [hset, ncard_coe_finset, Finset.card_filter, Fintype.sum_prod_type,
        ← Fin.sum_univ_fun_getElem]
      refine (Finset.sum_congr rfl fun i _ => ?_).le
      rw [← Finset.card_filter]
      exact congrArg Finset.card (Finset.ext fun c => by simp)
  · rw [mem_union, not_or] at hzS
    have hg : (fib z).ncard = H.genus := by_contra fun e => hzS.1 ((hT z).2 ⟨hz, e⟩)
    have hinj : InjOn u (fib z) := fun q hq q' hq' e => h.embedded
      (fun hh => hh.elim hq.1 fun hE' => hzS.2 ⟨q, hE', hq.2⟩)
      (fun hh => hh.elim hq'.1 fun hE' => hzS.2 ⟨q', hE', hq'.2⟩)
      (Prod.ext e (hq.2.trans hq'.2.symm))
    set s := SymmetricProductSpace.points (atPoint H.1 w z)
    have hmem : (s.toFinset : Set H.Surface) = u '' fib z := by
      ext a
      simp only [Finset.mem_coe, Multiset.mem_toFinset, s, atPoint]
      rw [hpts (z.re, z.im) (Ioo_subset_Icc_self hz)]
      simp [fib, and_assoc]
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, ← ncard_coe_finset, hmem, hinj.ncard_image,
      hg, SymmetricProductSpace.card_points]
  · obtain ⟨q, hq, hqv, hqu⟩ := (hpts (1, t) (by simp) _).1 hp
    refine ht (.inr ⟨q, (h.eq_puncture_iff q).1 hqu, ?_⟩)
    simpa using hqv

/-- **Bounds for sequences in a class.**  The tautological maps of the embedded curves of a class
with given chords have bounded multiplicities and few coincidences. -/
theorem exists_curveMap_bounds (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    ∃ M K : ℕ, ∀ w ∈ tautMaps H J x y n ρs,
      IsCurveMap H J x y ρs M w ∧ HasFewCoincidences H.1 K w := by
  obtain ⟨M, hM⟩ := exists_domain_bound H n
  obtain ⟨r, hr⟩ := exists_ramification_eq hN hJ hV x y n ρs
  refine ⟨M, r + (ρs.map Finset.card).sum, ?_⟩
  rintro w ⟨hwn, X, _, _, Pm, Pp, E, u, v, hc, hw⟩
  have hn : H.IsDomain Pm Pp u v n := ⟨w, hw, hwn⟩
  refine ⟨⟨X, _, _, Pm, Pp, E, u, v, n, hc, hn, hM (isSimpleCurve_of_isCurve hc) hn, hw⟩, ?_⟩
  rw [← hr X Pm Pp E u v hc hn]
  exact exists_coincidences hc hw

end BorderedFloer.Isotopy
