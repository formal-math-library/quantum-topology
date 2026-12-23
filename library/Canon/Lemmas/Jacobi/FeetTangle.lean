import Canon.Lemmas.Jacobi.Restrict
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.SubEndpoints
import Canon.Lemmas.ChordDiagram.TwoChords

/-!
# The closed diagram of a configuration of chords and its parts

The chord diagram of a configuration of chords on one circle, read as a closed diagram, is the
class of the diagram without trivalent vertices whose legs are the feet of the chords, met
along the circle in the order of their coordinates. Its connected components are the chords: a
colouring of its legs that is constant along the edges is a colouring of the chords, and the
part of one colour is the closed diagram of the configuration of the chords of that colour.

## Main definitions and results

* `Jacobi.feetTangle e`: the closed diagram of the configuration `e`.
* `Jacobi.ofChordDiagram_ofEndpoints`: its class is the class of the closed diagram of the chord
  diagram.
* `Jacobi.of_part_feetTangle`: the class of the part of one colour.
-/

noncomputable section

namespace Jacobi

open ChordDiagram TangleDiagram

variable {m : ℕ}

/-- The closed diagram of a configuration `e` of `m` chords on one circle: no trivalent
vertices, the legs are the `2 m` feet of the chords, the two feet of each chord are joined by an
edge, and the legs are met along the circle by increasing coordinate. -/
def feetTangle (e : Fin m → Bool → Fin 1 × ℝ) : TangleDiagram Unit :=
  pairingTangle (fun x : Fin m × Bool => (x.1, !x.2)) (fun x => by simp)
    (fun x h => by simpa using congrArg Prod.snd h)
    (((List.finRange m).flatMap fun j => [(j, false), (j, true)]).insertionSort
      fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2)
    ((List.perm_insertionSort _ _).nodup_iff.mpr nodup_allFeet)
    (fun x => (List.perm_insertionSort _ _).mem_iff.mpr (mem_allFeet x))

/-- The class of the closed diagram of the chord diagram of a configuration of chords on one
circle is the class of the diagram of its feet. -/
theorem ofChordDiagram_ofEndpoints (R : Type*) [CommRing R] (e : Fin m → Bool → Fin 1 × ℝ) :
    TangleSpace.of R (fun _ : Unit => SiteKind.circle) (ofChordDiagram (ofEndpoints e)) =
      TangleSpace.of R _ (feetTangle e) := by
  have hw : endpointWords e 0 =
      (((List.finRange m).flatMap fun j => [(j, false), (j, true)]).insertionSort
        fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2).map fun x : Fin m × Bool => (x.1 : ℕ) := by
    unfold endpointWords
    rw [List.filter_eq_self.mpr fun x _ => by simpa using Subsingleton.elim _ _]
  have hv := count_eq_two_of_isCode (isCode_endpointWords e)
  unfold ofEndpoints
  rw [ofChordDiagram_eq_of_chordTangle R (isCode_endpointWords e),
    chordTangle_eq_of_eq hw hv (hw ▸ hv)]
  exact TangleSpace.of_iso (pairingTangle_iso_chordTangle
    (τ := fun x : Fin m × Bool => (x.1, !x.2)) _ _ _ _ _ (fun x => (x.1 : ℕ)) (fun _ => rfl) _)

/-- A colouring of the feet of a configuration of chords is constant along the edges of the
diagram of the feet exactly when it gives the two feet of every chord the same colour. -/
theorem isNodeColoring_feetTangle_iff (e : Fin m → Bool → Fin 1 × ℝ) {ι : Type*}
    (c : (feetTangle e).V ⊕ (feetTangle e).L → ι) :
    (feetTangle e).IsNodeColoring c ↔
      ∀ j : Fin m, c (Sum.inr (j, true)) = c (Sum.inr (j, false)) := by
  constructor
  · intro hc j
    exact hc (Sum.inr (j, false))
  · rintro hc (⟨v, _⟩ | ⟨j, b⟩)
    · exact v.elim0
    · cases b
      · exact hc j
      · exact (hc j).symm

/-- The part of colour `i` of the diagram of the feet of a configuration of chords is empty
exactly when no chord has the colour `i`. -/
theorem card_part_feetTangle_eq_zero_iff (e : Fin m → Bool → Fin 1 × ℝ) {ι : Type*}
    [DecidableEq ι] (c : (feetTangle e).V ⊕ (feetTangle e).L → ι)
    (h : (feetTangle e).IsNodeColoring c) (i : ι) :
    Fintype.card ((feetTangle e).part c h i).V + Fintype.card ((feetTangle e).part c h i).L = 0 ↔
      (Finset.univ.filter fun l : Fin m => c (Sum.inr (l, false)) = i).card = 0 := by
  have hc := (isNodeColoring_feetTangle_iff e c).mp h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Nat.add_eq_zero_iff,
    Fintype.card_eq_zero_iff, Fintype.card_eq_zero_iff]
  constructor
  · rintro ⟨-, hL⟩ l - hl
    exact hL.false (⟨(l, false), hl⟩ : {x : Fin m × Bool // c (Sum.inr x) = i})
  · intro hJ
    refine ⟨⟨fun v => v.1.elim0⟩, ⟨fun x => ?_⟩⟩
    obtain ⟨⟨l, b⟩, hx⟩ := x
    refine hJ (Finset.mem_univ l) ?_
    cases b
    · exact hx
    · rw [← hc l]
      exact hx

/-- The list of all feet of a configuration with different coordinates, sorted by coordinate,
has strictly increasing coordinates. -/
private theorem pairwise_lt_sorted_allFeet (e : Fin m → Bool → Fin 1 × ℝ)
    (hinj : Function.Injective fun x : Fin m × Bool => (e x.1 x.2).2) :
    (((List.finRange m).flatMap fun j => [(j, false), (j, true)]).insertionSort
      fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2).Pairwise
        fun x y => (e x.1 x.2).2 < (e y.1 y.2).2 := by
  have : Std.Total fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b => le_total _ _⟩
  have : IsTrans (Fin m × Bool) fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  have h1 := List.pairwise_insertionSort
    (fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2)
    ((List.finRange m).flatMap fun j => [(j, false), (j, true)])
  have h2 : (((List.finRange m).flatMap fun j => [(j, false), (j, true)]).insertionSort
      fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.mpr nodup_allFeet
  exact (h1.and h2).imp fun hxy => lt_of_le_of_ne hxy.1 fun heq => hxy.2 (hinj heq)

/-- The sorted list of the feet of the chords named by a set `J`, with the chords renamed, is
the sorted list of all feet with the feet of the other chords left out. -/
private theorem map_sorted_subEndpoints (e : Fin m → Bool → Fin 1 × ℝ)
    (hinj : Function.Injective fun x : Fin m × Bool => (e x.1 x.2).2) (J : Finset (Fin m)) :
    ((((List.finRange J.card).flatMap fun j => [(j, false), (j, true)]).insertionSort
        fun x y => (subEndpoints e J x.1 x.2).2 ≤ (subEndpoints e J y.1 y.2).2).map
          fun x => (J.orderEmbOfFin rfl x.1, x.2)) =
      (((List.finRange m).flatMap fun j => [(j, false), (j, true)]).insertionSort
        fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2).filter fun x => x.1 ∈ J := by
  have hφ : Function.Injective fun x : Fin J.card × Bool => (J.orderEmbOfFin rfl x.1, x.2) := by
    intro x y hxy
    have hxy' : (J.orderEmbOfFin rfl x.1, x.2) = (J.orderEmbOfFin rfl y.1, y.2) := hxy
    exact Prod.ext ((J.orderEmbOfFin rfl).injective (Prod.mk.inj hxy').1) (Prod.mk.inj hxy').2
  have hinj' : Function.Injective
      fun x : Fin J.card × Bool => (subEndpoints e J x.1 x.2).2 := fun x y hxy =>
    hφ (hinj hxy)
  have h1 : ((((List.finRange J.card).flatMap fun j => [(j, false), (j, true)]).insertionSort
      fun x y => (subEndpoints e J x.1 x.2).2 ≤ (subEndpoints e J y.1 y.2).2).map
        fun x => (J.orderEmbOfFin rfl x.1, x.2)).Pairwise
          fun x y : Fin m × Bool => (e x.1 x.2).2 < (e y.1 y.2).2 :=
    List.pairwise_map.mpr (pairwise_lt_sorted_allFeet (subEndpoints e J) hinj')
  have h2 : ((((List.finRange m).flatMap fun j => [(j, false), (j, true)]).insertionSort
      fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2).filter fun x => x.1 ∈ J).Pairwise
        fun x y : Fin m × Bool => (e x.1 x.2).2 < (e y.1 y.2).2 :=
    (pairwise_lt_sorted_allFeet e hinj).filter _
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (not_lt_of_gt hba)) h1 h2 ?_
  rw [List.perm_ext_iff_of_nodup (h1.imp fun hxy => fun heq => by
    rw [heq] at hxy; exact lt_irrefl _ hxy) (h2.imp fun hxy => fun heq => by
    rw [heq] at hxy; exact lt_irrefl _ hxy)]
  intro x
  rw [List.mem_map, List.mem_filter, List.mem_insertionSort]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨mem_allFeet _, by simp⟩
  · rintro ⟨-, hx⟩
    have hx' : x.1 ∈ J := by simpa using hx
    have hr : x.1 ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx'
    obtain ⟨j, hj⟩ := hr
    exact ⟨(j, x.2), (List.mem_insertionSort _).mpr (mem_allFeet _), Prod.ext hj rfl⟩

/-- Reading the elements of a list that satisfy a condition as elements of the subtype and
forgetting the proofs again leaves the list of the elements that satisfy the condition. -/
private theorem map_val_filterMap_dite {α : Type*} (p : α → Prop) [DecidablePred p]
    (l : List α) :
    (l.filterMap fun a => if h : p a then some (⟨a, h⟩ : {a : α // p a}) else none).map
      Subtype.val = l.filter fun a => p a := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : p a
    · rw [List.filterMap_cons_some (dif_pos h), List.map_cons, ih,
        List.filter_cons_of_pos (by simpa using h)]
    · rw [List.filterMap_cons_none (dif_neg h), ih, List.filter_cons_of_neg (by simpa using h)]

/-- A diagram whose vertices and legs are named by the vertices and legs of a part of a diagram
`D`, with the edges of `D` and with the legs of the part listed in the order of `D`, is
identified with the restriction of `D` to the part. -/
private theorem iso_restrict {S : Type} {κ : S → SiteKind} (D E : TangleDiagram S)
    (P : D.V ⊕ D.L → Prop) [DecidablePred P] (hP : D.IsPart P)
    (f : E.V ≃ {v : D.V // P (Sum.inl v)}) (g : E.L ≃ {l : D.L // P (Sum.inr l)})
    (hpair : ∀ x, D.graph.pair (D.partIncl P (halfEdgeEquiv f g x)) =
      D.partIncl P (halfEdgeEquiv f g (E.graph.pair x)))
    (hlegs : ∀ s, (E.legs s).map (fun x => (g x).1) =
      (D.legs s).filter fun l => P (Sum.inr l)) :
    Iso κ E (D.restrict P hP) := by
  refine Iso.of_pair (D := E) (E := D.restrict P hP) f g (fun x => ?_)
    fun s => SiteKind.SameLegs.of_eq _ ?_
  · apply D.partIncl_injective P
    exact (D.partIncl_restrictGraph_pair P hP _).trans (hpair x)
  · apply List.map_injective_iff.mpr Subtype.val_injective
    exact (map_val_filterMap_dite (fun l => P (Sum.inr l)) (D.legs s)).trans
      ((hlegs s).symm.trans (List.map_map).symm)

/-- **The parts of a chord diagram.** Let `e` be a configuration of chords on one circle whose
feet have different coordinates, and `c` a colouring of the feet that is constant along the
chords. The class of the part of colour `i` of the diagram of the feet is the closed diagram of
the chord diagram of the configuration of the chords of colour `i`. -/
theorem of_part_feetTangle (R : Type*) [CommRing R] (e : Fin m → Bool → Fin 1 × ℝ)
    (hinj : Function.Injective fun x : Fin m × Bool => (e x.1 x.2).2) {ι : Type*}
    [DecidableEq ι] (c : (feetTangle e).V ⊕ (feetTangle e).L → ι)
    (h : (feetTangle e).IsNodeColoring c) (i : ι) :
    TangleSpace.of R (fun _ : Unit => SiteKind.circle) ((feetTangle e).part c h i) =
      TangleSpace.of R _ (ofChordDiagram (ofEndpoints
        (subEndpoints e (Finset.univ.filter fun l : Fin m => c (Sum.inr (l, false)) = i)))) := by
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin m),
      J = Finset.univ.filter fun l : Fin m => c (Sum.inr (l, false)) = i := ⟨_, rfl⟩
  rw [← hJ, ofChordDiagram_ofEndpoints]
  have hc := (isNodeColoring_feetTangle_iff e c).mp h
  have hmemJ : ∀ (l : Fin m) (b : Bool), c (Sum.inr (l, b)) = i ↔ l ∈ J := by
    intro l b
    rw [hJ, Finset.mem_filter]
    cases b
    · simp
    · rw [hc l]
      simp
  -- the legs of the diagram of the chords of colour `i` are the legs of colour `i`
  let g : (feetTangle (subEndpoints e J)).L ≃ {l : (feetTangle e).L // c (Sum.inr l) = i} :=
    { toFun := fun x =>
        ⟨(J.orderEmbOfFin rfl x.1, x.2), (hmemJ _ _).mpr (J.orderEmbOfFin_mem rfl x.1)⟩
      invFun := fun y => ((J.orderIsoOfFin rfl).symm ⟨y.1.1, (hmemJ _ _).mp y.2⟩, y.1.2)
      left_inv := fun x => by
        refine Prod.ext ?_ rfl
        exact (J.orderIsoOfFin rfl).symm_apply_apply x.1
      right_inv := fun y => by
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact congrArg Subtype.val
          ((J.orderIsoOfFin rfl).apply_symm_apply ⟨y.1.1, (hmemJ _ _).mp y.2⟩) }
  let f : (feetTangle (subEndpoints e J)).V ≃ {v : (feetTangle e).V // c (Sum.inl v) = i} :=
    { toFun := fun v => Fin.elim0 v
      invFun := fun v => Fin.elim0 v.1
      left_inv := fun v => Fin.elim0 v
      right_inv := fun v => Fin.elim0 v.1 }
  refine TangleSpace.of_iso (iso_restrict (feetTangle e) (feetTangle (subEndpoints e J))
    (fun a => c a = i) (h.isPart i) f g ?_ fun s => ?_)
  · rintro (⟨v, _⟩ | ⟨j, b⟩)
    · exact Fin.elim0 v
    · rfl
  · exact (map_sorted_subEndpoints e hinj J).trans
      (List.filter_congr fun x _ => by simp [hmemJ])

end Jacobi
