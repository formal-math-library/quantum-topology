/-
The namings of the chord diagram of a singular knot.
-/
import Canon.Jacobi.OneTermPart
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.Jacobi.Invariance.FaceWeight
import Canon.Lemmas.Jacobi.Invariance.InsertBlock
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Vassiliev.Symbol
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The namings of the chord diagram of a singular knot

A graph of `n` chords with `2 n` legs in cyclic order is counted once for each way to send its
legs, increasingly on the circle, to the parameters of `n` double points with the two ends of a
chord at one point.  There are as many ways as namings, and each gives the chord diagram.

## Main definitions

* `Jacobi.Universality.IsNaming`, `Jacobi.Universality.namingCount`,
  `Jacobi.Universality.branchParam`.

## Main results

* `Jacobi.Universality.sum_namingCount_smul_closedClass`,
  `Jacobi.Universality.mk_sum_namingCount_smul_closedClass`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold Classical

noncomputable section

namespace Jacobi.Universality

variable {n : ℕ}

/-- The legs are sent to the parameters `q` increasingly on the circle, the two ends of each
chord to one double point. -/
def IsNaming (q : Fin n → Bool → ℝ) (D : Diagram (Fin 0) (Fin (2 * n)))
    (φ : Fin (2 * n) ≃ Fin n × Bool) : Prop :=
  (∀ l, D.pair (Sum.inr l) = Sum.inr (φ.symm ((φ l).1, !(φ l).2))) ∧
    ∃ r : List (Fin (2 * n)), r.IsRotated (List.finRange (2 * n)) ∧
      r.Pairwise fun a b => q (φ a).1 (φ a).2 < q (φ b).1 (φ b).2

/-- The number of the namings of a graph of chords by the parameters `q`. -/
def namingCount (q : Fin n → Bool → ℝ) (D : Diagram (Fin 0) (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter (IsNaming q D)).card

/-- The parameters in `[0, 2π)` of the double points of a singular knot. -/
def branchParam (K : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1 n) (j : Fin n) (b : Bool) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (K.branch j b).2

/-- The `2 n` parameters are distinct. -/
theorem branchParam_injective (K : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1 n) :
    Function.Injective (fun x : Fin n × Bool => branchParam K x.1 x.2) := by
  rintro ⟨j, b⟩ ⟨j', b'⟩ e
  have h : Knot.SameParam (K.branch j b) (K.branch j' b') := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    obtain ⟨m, hm⟩ := (toIcoMod_eq_toIcoMod _).1 e
    exact ⟨-m, by rw [zsmul_eq_mul] at hm; push_cast; linarith⟩
  obtain ⟨rfl, rfl⟩ := K.branch_injective j b j' b' h
  rfl

/-- A naming gives the chord diagram of the parameters. -/
theorem closedClass_eq_of_isNaming {q : Fin n → Bool → ℝ} {D : Diagram (Fin 0) (Fin (2 * n))}
    {φ : Fin (2 * n) ≃ Fin n × Bool} (h : IsNaming q D φ) :
    D.closedClass ℝ = TangleSpace.of ℝ _ (ofChordDiagram
      (ChordDiagram.ofEndpoints fun j b => ((0 : Fin 1), q j b))) := by
  obtain ⟨hpair, r, hr, hinc⟩ := h
  set e : Fin n → Bool → Fin 1 × ℝ := fun j b => (0, q j b)
  set τ : Fin (2 * n) → Fin (2 * n) := fun l => φ.symm ((φ l).1, !(φ l).2) with hτd
  have hτ : Function.Involutive τ := fun l => by simp [hτd]
  have hτ' : ∀ l, τ l ≠ l := fun l hl => by
    simpa [hτd] using congrArg (fun x => (φ x).2) hl
  have hrnd : r.Nodup := hr.nodup_iff.2 (List.nodup_finRange _)
  have hrmem : ∀ l, l ∈ r := fun l => hr.mem_iff.2 (List.mem_finRange l)
  have hlink : D.IsLegLinked := fun v => v.elim0
  have hword : ∀ c, ChordDiagram.endpointWords e c = r.map fun l => ((φ l).1 : ℕ) := fun c => by
    rw [ChordDiagram.endpointWords_eq_map_of_pairwise_lt e c (l := r.map φ)
      (fun x => iff_of_true (List.mem_map.2 ⟨φ.symm x, hrmem _, φ.apply_symm_apply x⟩)
        (Subsingleton.elim _ _)) (List.pairwise_map.2 hinc), List.map_map]
    rfl
  have hcode := ChordDiagram.isCode_endpointWords e
  have hcount : ∀ a ∈ r.map (fun l => ((φ l).1 : ℕ)),
      (r.map fun l => ((φ l).1 : ℕ)).count a = 2 := by
    rw [← hword 0]
    exact count_eq_two_of_isCode hcode
  rw [Diagram.closedClass, dif_pos hlink]
  rw [show ChordDiagram.ofEndpoints e = ChordDiagram.OnCircles.mk _ hcode from rfl,
    ofChordDiagram_eq_of_chordTangle ℝ hcode]
  refine (TangleSpace.of_iso ?_).symm
  refine TangleDiagram.Iso.trans (E := pairingTangle τ hτ hτ' r hrnd hrmem) ?_ ?_
  · refine TangleDiagram.Iso.trans (E := pairingTangle τ hτ hτ' (List.finRange (2 * n))
      (List.nodup_finRange _) List.mem_finRange) ?_
        (pairingTangle_iso_of_isRotated hτ hτ' hr _ _ _ _)
    refine TangleDiagram.Iso.of_pair (D := D.toTangleDiagram hlink)
      (E := pairingTangle τ hτ hτ' (List.finRange (2 * n)) (List.nodup_finRange _)
        List.mem_finRange)
      (Equiv.refl (Fin 0))
      (Equiv.refl (Fin (2 * n))) ?_ fun _ => SiteKind.SameLegs.of_eq _ (List.map_id _).symm
    rintro (⟨v, _⟩ | (l : Fin (2 * n)))
    · exact v.elim0
    · show Sum.inr (τ l) = Sum.map _ _ (D.pair (Sum.inr l))
      rw [hpair l]
      rfl
  · have h' := pairingTangle_iso_chordTangle hτ hτ' r hrnd hrmem (fun l => ((φ l).1 : ℕ))
      (fun l => by simp [hτd]) hcount
    convert h' using 2
    exact hword 0

/-- The namings by distinct parameters are as many as the legs, and one without legs. -/
theorem card_increasing (q : Fin n → Bool → ℝ) (hq : Function.Injective fun x : Fin n × Bool =>
    q x.1 x.2) :
    (Finset.univ.filter fun φ : Fin (2 * n) ≃ Fin n × Bool =>
      ∃ r : List (Fin (2 * n)), r.IsRotated (List.finRange (2 * n)) ∧
        r.Pairwise fun a b => q (φ a).1 (φ a).2 < q (φ b).1 (φ b).2).card = max 1 (2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show max 1 (2 * 0) = 1 from rfl, Finset.card_eq_one]
    have : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨Equiv.equivOfIsEmpty _ _, ?_⟩
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact iff_of_true ⟨[], by simp, List.Pairwise.nil⟩ (Equiv.ext fun l => l.elim0)
  have : NeZero (2 * n) := NeZero.of_pos (by omega)
  rw [max_eq_right (by omega)]
  set Q : Fin n × Bool → ℝ := fun x => q x.1 x.2
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin (2 * n) ≃ Fin n × Bool, StrictMono (Q ∘ e₀) := by
    obtain ⟨e₁⟩ := (Fintype.card_eq (α := Fin (2 * n)) (β := Fin n × Bool)).1
      (by simp [mul_comm])
    exact ⟨(Tuple.sort (Q ∘ e₁)).trans e₁, (Tuple.monotone_sort (Q ∘ e₁)).strictMono_of_injective
      (hq.comp (e₁.injective.comp (Tuple.sort (Q ∘ e₁)).injective))⟩
  -- a rotation of the increasing naming
  have key : ∀ (φ : Fin (2 * n) ≃ Fin n × Bool), (∃ r : List (Fin (2 * n)),
      r.IsRotated (List.finRange (2 * n)) ∧
        r.Pairwise fun a b => q (φ a).1 (φ a).2 < q (φ b).1 (φ b).2) ↔
      ∃ i, (finCycle i).trans φ = e₀ := by
    intro φ
    constructor
    · rintro ⟨r, hr, hp⟩
      obtain ⟨m, rfl⟩ := hr.symm
      refine ⟨Fin.ofNat (2 * n) m, ?_⟩
      have hmono : StrictMono (Q ∘ (finCycle (Fin.ofNat (2 * n) m)).trans φ) := fun a b hab => by
        have h := List.pairwise_iff_getElem.1 hp a b (by simp) (by simp) hab
        simp only [List.getElem_rotate, List.getElem_finRange] at h
        simpa [Q, Fin.add_def, Fin.ofNat, List.length_finRange] using h
      exact Equiv.ext fun a => hq (congrFun (hmono.range_inj he₀ |>.1 (by
        rw [Set.range_comp, Set.range_comp, Equiv.range_eq_univ, Equiv.range_eq_univ])) a)
    · rintro ⟨i, hi⟩
      refine ⟨(List.finRange (2 * n)).map (finCycle i), Invariance.isRotated_map_finCycle i, ?_⟩
      rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange _).imp fun {a b} h => ?_
      have := he₀ h
      rwa [← hi] at this
  have himage : (Finset.univ.filter fun φ : Fin (2 * n) ≃ Fin n × Bool =>
      ∃ r : List (Fin (2 * n)), r.IsRotated (List.finRange (2 * n)) ∧
        r.Pairwise fun a b => q (φ a).1 (φ a).2 < q (φ b).1 (φ b).2) =
      Finset.univ.image fun i : Fin (2 * n) => (finCycle i).symm.trans e₀ := by
    ext φ
    simp only [key, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact exists_congr fun i => ⟨fun h => h ▸ Equiv.ext fun x => by simp,
      fun h => h ▸ Equiv.ext fun x => by simp⟩
  rw [himage, Finset.card_image_of_injective _ fun i j h => ?_, Finset.card_univ, Fintype.card_fin]
  have h' := congrArg (fun f : Fin (2 * n) ≃ Fin n × Bool => f.symm (e₀ 0)) h
  simpa using h'

/-- Each increasing naming belongs to exactly one graph, and this has no small loop. -/
theorem existsUnique_pairing (φ : Fin (2 * n) ≃ Fin n × Bool) :
    ∃ D : Diagram (Fin 0) (Fin (2 * n)), ∀ D', D' = D ↔
      ∀ l, D'.pair (Sum.inr l) = Sum.inr (φ.symm ((φ l).1, !(φ l).2)) := by
  set τ : Fin (2 * n) → Fin (2 * n) := fun l => φ.symm ((φ l).1, !(φ l).2) with hτd
  have hτ : Function.Involutive (pairingFun τ) := pairingFun_involutive fun l => by simp [hτd]
  refine ⟨⟨hτ.toPerm, hτ, ?_⟩, fun D' => ⟨fun h => h ▸ fun l => rfl, fun h => ?_⟩⟩
  · rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · intro h
      have h' : τ l = l := Sum.inr_injective h
      simpa [hτd] using congrArg (fun x => (φ x).2) h'
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, _⟩ | l
    · exact v.elim0
    · exact h l

/-- A graph of chords has no small loop. -/
theorem isLoopFree_chords (D : Diagram (Fin 0) (Fin (2 * n))) : D.IsLoopFree := by
  rintro (⟨v, _⟩ | l)
  · exact v.elim0
  · rcases hx : D.pair (Sum.inr l) with ⟨v, _⟩ | m
    · exact v.elim0
    · intro h
      exact D.pair_ne (Sum.inr l) (hx.trans (congrArg Sum.inr (Sum.inr_injective h)))

/-- **The weighted namings sum to the chord diagram.** -/
theorem sum_namingCount_smul_closedClass (q : Fin n → Bool → ℝ)
    (hq : Function.Injective fun x : Fin n × Bool => q x.1 x.2) :
    ∑ D ∈ Invariance.loopFree 0 (2 * n),
        (((Diagram.circleNamingCount 0 (2 * n) : ℕ) : ℝ)⁻¹ * (namingCount q D : ℝ)) •
          D.closedClass ℝ =
      TangleSpace.of ℝ _ (ofChordDiagram
        (ChordDiagram.ofEndpoints fun j b => ((0 : Fin 1), q j b))) := by
  set X := TangleSpace.of ℝ (fun _ : Unit => SiteKind.circle) (ofChordDiagram
    (ChordDiagram.ofEndpoints fun j b => ((0 : Fin 1), q j b)))
  have hterm : ∀ D : Diagram (Fin 0) (Fin (2 * n)), (namingCount q D : ℝ) • D.closedClass ℝ =
      (namingCount q D : ℝ) • X := fun D => by
    rcases (Finset.univ.filter (IsNaming q D)).eq_empty_or_nonempty with h | ⟨φ, hφ⟩
    · simp [namingCount, h]
    · rw [closedClass_eq_of_isNaming (Finset.mem_filter.1 hφ).2]
  have htotal : ∑ D ∈ Invariance.loopFree 0 (2 * n), namingCount q D =
      Diagram.circleNamingCount 0 (2 * n) := by
    rw [Diagram.circleNamingCount, Nat.factorial_zero, pow_zero, one_mul, one_mul,
      ← card_increasing q hq]
    choose Dφ hDφ using existsUnique_pairing (n := n)
    rw [Finset.card_eq_sum_card_fiberwise (f := Dφ) (t := Invariance.loopFree 0 (2 * n))
      fun φ _ => Invariance.mem_loopFree.2 (isLoopFree_chords _)]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [namingCount, Finset.filter_filter]
    congr 1
    exact Finset.filter_congr fun φ _ => by
      rw [eq_comm (b := D), hDφ φ D]
      exact and_comm
  simp only [mul_smul, ← Finset.smul_sum, hterm, ← Finset.sum_smul, ← Nat.cast_sum, htotal]
  rw [inv_smul_smul₀]
  exact Nat.cast_ne_zero.2 (by rw [Diagram.circleNamingCount]; positivity)

/-- **The weighted namings of a singular knot sum to the class of its chord diagram.** -/
theorem mk_sum_namingCount_smul_closedClass
    (K : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 n) (hn : K.chordDiagram.order = n)
    (hmem : ∑ D ∈ Invariance.loopFree 0 (2 * n),
      (((Diagram.circleNamingCount 0 (2 * n) : ℕ) : ℝ)⁻¹ * (namingCount (branchParam K) D : ℝ)) •
        D.closedClass ℝ ∈ TangleSpace.degreePart ℝ (fun _ : Unit => SiteKind.circle) n) :
    ClosedSpace.FIQuotient.mk ℝ n ⟨_, hmem⟩ = oneTermChordClass ℝ n ⟨K.chordDiagram, hn⟩ := by
  rw [oneTermChordClass]
  congr 1
  refine Subtype.ext ?_
  show _ = ofChordSpace ℝ (ChordDiagram.Space.of ℝ K.chordDiagram)
  rw [show ofChordSpace ℝ (ChordDiagram.Space.of ℝ K.chordDiagram) =
      TangleSpace.of ℝ _ (ofChordDiagram K.chordDiagram) by
    change Finsupp.lift (ClosedSpace ℝ) ℝ (ChordDiagram.OnCircles 1)
      (fun D => TangleSpace.of ℝ _ (ofChordDiagram D)) (Finsupp.single K.chordDiagram 1) = _
    rw [Finsupp.lift_apply, Finsupp.sum_single_index (by rw [zero_smul]), one_smul]]
  refine (sum_namingCount_smul_closedClass _ (branchParam_injective K)).trans ?_
  congr 3
  funext j b
  exact Prod.ext (Subsingleton.elim _ _) rfl

end Jacobi.Universality
