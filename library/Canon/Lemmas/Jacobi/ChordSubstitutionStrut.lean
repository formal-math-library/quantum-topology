/-
The substitution of the strut for chords.
-/
import Canon.Jacobi.ChordSubstitution
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.Jacobi.StrutPairing
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The substitution of the strut for chords

Putting the strut in the place of every chord changes nothing: the frame of a word glued to one
strut of each colour gives `2 ^ n` times the chord diagram of the word, so the identity is the
substitution of the strut for chords.

## Main statements

* `Jacobi.frameGluing_of`: a diagram glued into the frame of a word is the sum over the orders of
  its legs that follow the word.
* `Jacobi.substitutedChords_self`: the term of lowest degree that a series gives on a chord
  diagram.
* `Jacobi.isPerChordSubstitution_id`: the identity is the substitution of the strut.
-/

noncomputable section

/-- Two maps to a finite type, the equivalences compatible with them, and their number. -/
theorem Fintype.card_equiv_comp_eq {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] (f : α → ι) (g : β → ι)
    (h : ∀ y, Fintype.card {a // f a = y} = Fintype.card {b // g b = y}) :
    Fintype.card {e : α ≃ β // ∀ a, g (e a) = f a} =
      ∏ y, (Fintype.card {a // f a = y}).factorial := by
  let E : {e : α ≃ β // ∀ a, g (e a) = f a} ≃ ∀ y, {a // f a = y} ≃ {b // g b = y} :=
    { toFun := fun e y => e.1.subtypeEquiv fun a => by rw [e.2]
      invFun := fun F => ⟨Equiv.ofFiberEquiv F, Equiv.ofFiberEquiv_map F⟩
      left_inv := fun e => Subtype.ext (Equiv.ext fun a => rfl)
      right_inv := fun F => funext fun y => Equiv.ext fun ⟨a, ha⟩ => by
        subst ha
        rfl }
  rw [Fintype.card_congr E, Fintype.card_pi]
  exact Finset.prod_congr rfl fun y _ => Fintype.card_equiv (Fintype.equivOfCardEq (h y))

namespace Jacobi

open TangleSpace TangleDiagram

variable (k : Type*) [Field k] [CharZero k]

/-- In a word of `2 n` places in `n` letters that is a code every letter has two places. -/
theorem card_fiber_eq_two_of_isCode {n : ℕ} (c : Fin (2 * n) → Fin n)
    (h : ChordDiagram.IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ)) (y : Fin n) :
    Fintype.card {p // c p = y} = 2 := by
  classical
  have key : ∀ y, (∃ p, c p = y) → Fintype.card {p // c p = y} = 2 := by
    rintro y ⟨p, rfl⟩
    have := count_eq_two_of_isCode h (c p : ℕ) (List.mem_ofFn.mpr ⟨p, rfl⟩)
    rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)] at this
    refine Eq.trans ?_ this
    rw [Fintype.card_subtype]
    congr 1
    ext q
    simp [Fin.ext_iff]
  by_contra hy
  have hy0 : Fintype.card {p // c p = y} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun p => hy (key y ⟨p.1, p.2⟩)⟩
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv c)
  rw [Fintype.card_sigma, Fintype.card_fin] at hsum
  have hlt : ∑ z, Fintype.card {p // c p = z} < ∑ _z : Fin n, 2 := by
    refine Finset.sum_lt_sum (fun z _ => ?_) ⟨y, Finset.mem_univ y, hy0 ▸ Nat.zero_lt_two⟩
    by_cases hz : ∃ p, c p = z
    · exact (key z hz).le
    · have : IsEmpty {p // c p = z} := ⟨fun p => hz ⟨p.1, p.2⟩⟩
      simp
  rw [hsum] at hlt
  simp [mul_comm] at hlt

/-- A diagram with one leg for each point of the word, glued into its frame, gives the sum over
the orders of the legs along the circle in which the colour at each point is the letter of the
word. -/
theorem frameGluing_of {n : ℕ} (c : Fin (2 * n) → Fin n) (D : TangleDiagram (Colour n))
    [DecidablePred fun β : D.L ≃ Fin (2 * n) => ∀ y, ∀ l ∈ D.legs y, c (β l) = y]
    (hD : Fintype.card D.L = 2 * n) :
    frameGluing k c (of k (colourKinds n) D) =
      ∑ β ∈ Finset.univ.filter (fun β : D.L ≃ Fin (2 * n) => ∀ y, ∀ l ∈ D.legs y, c (β l) = y),
        of k (fun _ : Unit => SiteKind.circle)
          (D.forgetColours.setLegs () (List.ofFn β.symm)) := by
  classical
  rw [frameGluing]
  refine (gluingPairing_of_of k (frameKinds n) (frameKinds_inr n) (chordFrame c) D).trans ?_
  rw [joinSum, map_sum, Finset.sum_filter]
  let emb : (D.L ≃ Fin (2 * n)) → (D.L ↪ (chordFrame c).L) := fun β =>
    D.forgetColours.strutEmb (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr β
  have hmem : ∀ (y : Colour n) (p : Fin (2 * n)),
      (Sum.inr p : Fin (2 * n) ⊕ Fin (2 * n)) ∈ (chordFrame c).legs (Sum.inr y) ↔ c p = y :=
    fun y p => by
      refine (List.mem_map_of_injective Sum.inr_injective).trans ?_
      simp
  have hcond : ∀ β, D.IsJoining (chordFrame c) (emb β) ↔ ∀ y, ∀ l ∈ D.legs y, c (β l) = y :=
    fun β => ⟨fun h y l hl => (hmem y (β l)).mp (h.1 y l hl), fun h =>
      ⟨fun y l hl => (hmem y (β l)).mpr (h y l hl),
        D.forgetColours.glueAdmissible_strutEmb _ _ Sum.inl_ne_inr β⟩⟩
  refine (Fintype.sum_of_injective emb
    (fun _ _ h => D.forgetColours.strutEmb_injective _ _ _ h) _ _ (fun φ hφ => ?_) fun β => ?_).symm
  · rw [dif_neg, map_zero]
    intro h
    obtain ⟨β, hβ⟩ := D.forgetColours.exists_strutEmb_eq (Sum.inl () : Unit ⊕ Colour 1)
      (Sum.inr 0) Sum.inl_ne_inr hD φ fun l => by
        obtain ⟨y, hy⟩ := D.legs_cover l
        obtain ⟨p, -, hp⟩ := List.mem_map.mp (h.1 y l hy)
        have hm : φ l ∈ (List.finRange (2 * n)).map Sum.inr :=
          List.mem_map.mpr ⟨p, List.mem_finRange _, hp⟩
        exact (congrArg (φ l ∈ ·) (struts_legs_right (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0)
          Sum.inl_ne_inr (2 * n))).mpr hm
    exact hφ ⟨β, hβ⟩
  · by_cases hβ : ∀ y, ∀ l ∈ D.legs y, c (β l) = y
    · rw [if_pos hβ, dif_pos ((hcond β).mpr hβ)]
      have h0 : ∀ y, (D.forgetColours.glueInto (chordFrame c) (emb β)
          ((hcond β).mpr hβ).2).numLegs (Sum.inr y) = 0 := fun y => by
        refine List.length_eq_zero_iff.mpr (List.filterMap_eq_nil_iff.mpr fun l hl => ?_)
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hl
        refine dif_neg fun h2 => Sum.inl_ne_inr
          ((D.forgetColours.matching_strutEmb_inr_inr (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0)
            Sum.inl_ne_inr β p).symm.trans h2)
      rw [skeletonPart_of, dif_pos h0]
      refine (of_iso ⟨(Equiv.sumEmpty D.V Empty).symm,
        D.forgetColours.strutLegEquiv (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr β,
        D.forgetColours.glue_strutEmb _ _ _ β _, fun u => SiteKind.SameLegs.of_eq _ ?_⟩).symm
      have hsrc : (D.forgetColours.setLegs () (List.ofFn β.symm)).legs u = List.ofFn β.symm :=
        setLegs_legs_self _ (D.forgetColours.ofFn_symm_perm_legs β)
      refine List.filterMap_map.trans ?_
      refine ((List.filterMap_eq_map_iff_forall_eq_some (g := D.forgetColours.strutLeg
        (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr β)).mpr fun p _ =>
          dif_pos (D.forgetColours.matching_strutEmb_inr_inl
            (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr β p)).trans ?_
      rw [hsrc, List.ofFn_eq_map]
      refine Eq.trans ?_ (List.map_map (f := β.symm) (g := D.forgetColours.strutLegEquiv
        (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr β)).symm
      exact List.map_congr_left fun p _ => congrArg
        (D.forgetColours.strutLeg (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr β)
          (β.apply_symm_apply p).symm
    · rw [if_neg hβ, dif_neg fun h => hβ ((hcond β).mp h), map_zero]
      rfl


omit [CharZero k] in
/-- A diagram on the circle without trivalent vertices is the chord diagram of the word read along
its legs, for every naming of the legs by letters that gives both ends of an edge one letter. -/
theorem of_circle_eq_chordTangle_of_isEmpty (E : TangleDiagram Unit) [IsEmpty E.V] (w : List ℕ)
    (c : E.L → ℕ) (hw : (E.legs ()).map c = w)
    (hc : ∀ a b, E.graph.pair (Sum.inr a) = Sum.inr b → c b = c a)
    (hv : ∀ a ∈ w, w.count a = 2) :
    of k (fun _ : Unit => SiteKind.circle) E =
      of k (fun _ : Unit => SiteKind.circle) (chordTangle w hv) := by
  classical
  subst hw
  have hsome : ∀ a, ∃ b, E.graph.pair (Sum.inr a) = Sum.inr b := fun a => by
    rcases h : E.graph.pair (Sum.inr a) with ⟨v, i⟩ | b
    · exact isEmptyElim v
    · exact ⟨b, rfl⟩
  choose τ hτ using hsome
  have hinv : Function.Involutive τ := fun a => by
    have h := E.graph.pair_pair (Sum.inr a)
    rw [hτ, hτ] at h
    exact Sum.inr_injective h
  have hne : ∀ a, τ a ≠ a := fun a h => E.graph.pair_ne (Sum.inr a) (by rw [hτ, h])
  have hiso : Iso (fun _ : Unit => SiteKind.circle) E
      (pairingTangle τ hinv hne (E.legs ()) (E.legs_nodup ()) E.mem_legs_unit) := by
    refine Iso.of_pair (D := E)
      (E := pairingTangle τ hinv hne (E.legs ()) (E.legs_nodup ()) E.mem_legs_unit)
      (Equiv.equivOfIsEmpty E.V (Fin 0)) (Equiv.refl E.L) ?_ ?_
    · rintro (⟨v, _⟩ | (a : E.L))
      · exact isEmptyElim v
      · change Sum.inr (τ a) = halfEdgeEquiv _ _ (E.graph.pair (Sum.inr a))
        rw [hτ]
        rfl
    · intro u
      exact SiteKind.SameLegs.of_eq _ (List.map_id _).symm
  exact (of_iso hiso).symm.trans (of_iso (pairingTangle_iso_chordTangle hinv hne (E.legs ())
    (E.legs_nodup ()) E.mem_legs_unit c (fun a => hc a (τ a) (hτ a)) hv)).symm

/-- The product of one strut for each colour of a list is a diagram without trivalent vertices
with two joined legs at each entry of the list. -/
theorem exists_prod_atChord_strut {n : ℕ} (s : List (Colour n)) :
    ∃ D : TangleDiagram (Colour n), IsEmpty D.V ∧
      (∀ y, (D.legs y).length = 2 * s.count y) ∧
      (∀ a b y, D.graph.pair (Sum.inr a) = Sum.inr b → a ∈ D.legs y → b ∈ D.legs y) ∧
      (s.map fun i => atChord k i (of k _ SmallDiagram.strut)).prod =
        of k (colourKinds n) D := by
  induction s with
  | nil =>
    exact ⟨empty _, inferInstanceAs (IsEmpty Empty), fun y => rfl, fun a => Empty.elim a, rfl⟩
  | cons i t ih =>
    obtain ⟨D, hV, hlen, hedge, hprod⟩ := ih
    refine ⟨(SmallDiagram.strut.colourLegs i).stack D, ?_, fun y => ?_, ?_, ?_⟩
    · exact inferInstanceAs (IsEmpty (Empty ⊕ D.V))
    · change (((if y = i then [0, 1] else []) : List (Fin 2)).map Sum.inl ++
        (D.legs y).map Sum.inr).length = _
      rcases eq_or_ne y i with rfl | h
      · simp [hlen]; omega
      · simp [hlen, h, Ne.symm h]
    · rintro (a | a) b y h hy
      · have h' := (Diagram.sum_pair_inl (SmallDiagram.strut.colourLegs i).graph D.graph
          (Sum.inr a)).symm.trans h
        obtain rfl := Sum.inr_injective h'
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨a', ha, e⟩ := List.mem_map.mp hy
          refine List.mem_append_left _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)
          by_cases hyi : y = i
          · exact (congrArg (Equiv.swap (0 : Fin 2) 1 a ∈ ·) (if_pos hyi)).mpr
              (SmallDiagram.strut.mem_legs_unit _)
          · exact absurd ((congrArg (a' ∈ ·) (if_neg hyi)).mp ha) List.not_mem_nil
        · obtain ⟨a', -, e⟩ := List.mem_map.mp hy
          exact (Sum.inr_ne_inl e).elim
      · obtain ⟨a', ha⟩ : ∃ a', D.graph.pair (Sum.inr a) = Sum.inr a' := by
          rcases e : D.graph.pair (Sum.inr a) with ⟨v, j⟩ | a'
          · exact (hV.false v).elim
          · exact ⟨a', rfl⟩
        have h' := (Diagram.sum_pair_inr (SmallDiagram.strut.colourLegs i).graph D.graph
          (Sum.inr a)).symm.trans h
        rw [ha] at h'
        obtain rfl := Sum.inr_injective h'
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨a'', -, e⟩ := List.mem_map.mp hy
          exact (Sum.inl_ne_inr e).elim
        · obtain ⟨a'', hy', e⟩ := List.mem_map.mp hy
          obtain rfl := Sum.inr_injective e
          exact List.mem_append_right _ (List.mem_map.mpr ⟨a', hedge _ _ y ha hy', rfl⟩)
    · rw [List.map_cons, List.prod_cons, hprod, show atChord k i (of k _ SmallDiagram.strut) =
        of k (colourKinds n) (SmallDiagram.strut.colourLegs i) from lift_of _ _ _ _ _ _ _]
      exact colouredOpenAlgebra.of_mul_of k n _ _

/-- The frame of a word glued to one strut of each colour is `2 ^ n` times the chord diagram of
the word. -/
theorem frameGluing_prod_atChord_strut {n : ℕ} (c : Fin (2 * n) → Fin n)
    (h : ChordDiagram.IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ)) :
    frameGluing k c (List.ofFn fun i => atChord k i (of k _ SmallDiagram.strut)).prod =
      ((2 : k) ^ n) •
        ofChordSpace k (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk _ h)) := by
  classical
  obtain ⟨D, hV, hlen, hedge, hprod⟩ := exists_prod_atChord_strut k (List.finRange n)
  simp only [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange _), mul_one]
    at hlen
  rw [← List.ofFn_eq_map] at hprod
  have hcard : Fintype.card D.L = 2 * n := by
    rw [← sum_numLegs_eq_card D]
    exact (Finset.sum_congr rfl fun y _ => hlen y).trans (by simp [mul_comm])
  have hv : ∀ a ∈ List.ofFn fun p => (c p : ℕ), (List.ofFn fun p => (c p : ℕ)).count a = 2 :=
    count_eq_two_of_isCode h
  have hfib : ∀ y, Fintype.card {p // c p = y} = 2 := card_fiber_eq_two_of_isCode c h
  choose col hcol using D.legs_cover
  have hmem : ∀ l y, l ∈ D.legs y ↔ col l = y := fun l y =>
    ⟨fun hl => by_contra fun he => D.legs_disjoint (col l) y he (hcol l) hl,
      fun e => e ▸ hcol l⟩
  have hLfib : ∀ y, Fintype.card {l // col l = y} = 2 := fun y => by
    rw [Fintype.card_of_subtype (D.legs y).toFinset fun l => List.mem_toFinset.trans (hmem l y),
      List.toFinset_card_of_nodup (D.legs_nodup y)]
    exact hlen y
  have hN : (Finset.univ.filter fun β : D.L ≃ Fin (2 * n) =>
      ∀ y, ∀ l ∈ D.legs y, c (β l) = y).card = 2 ^ n := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight
      (q := fun β : D.L ≃ Fin (2 * n) => ∀ l, c (β l) = col l) fun β =>
        ⟨fun hβ l => hβ _ l (hcol l), fun hβ y l hl => (hβ l).trans ((hmem l y).mp hl)⟩),
      Fintype.card_equiv_comp_eq col c fun y => (hLfib y).trans (hfib y).symm]
    simp [hLfib]
  rw [hprod, frameGluing_of k c D hcard, Finset.sum_congr rfl fun β hβ =>
    show of k (fun _ : Unit => SiteKind.circle)
        (D.forgetColours.setLegs () (List.ofFn β.symm)) =
      of k (fun _ : Unit => SiteKind.circle) (chordTangle _ hv) from ?_, Finset.sum_const, hN,
    ← Nat.cast_smul_eq_nsmul k, Nat.cast_pow, Nat.cast_ofNat]
  · refine congrArg _ ?_
    refine (ofChordDiagram_eq_of_chordTangle k h).symm.trans ?_
    simp only [ofChordSpace, ChordDiagram.Space.of]
    refine Eq.trans ?_ (Submodule.liftQ_apply _ _ _).symm
    rw [Finsupp.lift_apply, Finsupp.sum_single_index, one_smul]
    exact zero_smul k _
  · have : IsEmpty (D.forgetColours.setLegs () (List.ofFn β.symm)).V := hV
    have hls : (D.forgetColours.setLegs () (List.ofFn β.symm)).legs () = List.ofFn β.symm :=
      setLegs_legs_self _ (D.forgetColours.ofFn_symm_perm_legs β)
    have hβ' := (Finset.mem_filter.mp hβ).2
    refine of_circle_eq_chordTangle_of_isEmpty k _ _ (fun l => (c (β l) : ℕ)) ?_ (fun a b hab => ?_)
      hv
    · refine (congrArg (List.map (fun l : D.L => (c (β l) : ℕ))) hls).trans ?_
      refine (List.map_ofFn (f := β.symm) (g := fun l : D.L => (c (β l) : ℕ))).trans ?_
      exact congrArg List.ofFn (funext fun p => congrArg (fun q => (c q : ℕ))
        (β.apply_symm_apply p))
    · exact congrArg Fin.val ((hβ' _ b (hedge a b _ hab (hcol a))).trans
        (hβ' _ a (hcol a)).symm)

/-- The terms of the strut. -/
theorem component_openStrut (d : ℕ) : GradedCompletion.component _ d (openStrut k) =
    if d = 1 then of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut else 0 :=
  GradedCompletion.component_ofHomogeneous 1 d _

section

variable {k} {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
  (h0 : GradedCompletion.component _ 0 β = 0) {n : ℕ} (c : Fin (2 * n) → Fin n)

include h0 in
/-- Without a term of degree zero a series puts nothing in the degrees below the number of
chords. -/
theorem substitutedChords_of_lt {N : ℕ} (hN : N < n) : substitutedChords k β c N = 0 := by
  rw [substitutedChords, Finset.sum_eq_zero fun d hd => ?_, map_zero, smul_zero]
  obtain ⟨i, hi⟩ : ∃ i, d i = 0 := by
    by_contra hne
    have h1 : ∑ _i : Fin n, 1 ≤ ∑ i, d i :=
      Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr fun h => hne ⟨i, h⟩
    rw [Finset.Nat.mem_antidiagonalTuple.mp hd, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by rw [hi, h0, map_zero]⟩)

include h0 in
/-- In the degree of a chord diagram a series `r s + ⋯` gives the diagram, multiplied by `r` for
each chord. -/
theorem substitutedChords_self {r : k}
    (h1 : GradedCompletion.component _ 1 β = r • of k _ SmallDiagram.strut)
    (h : ChordDiagram.IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ)) :
    substitutedChords k β c n =
      r ^ n • ofChordSpace k (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk _ h)) := by
  rw [substitutedChords, Finset.sum_eq_single (fun _ => 1) (fun d hd hne => ?_)
    fun hd => absurd (Finset.Nat.mem_antidiagonalTuple.mpr (by simp)) hd]
  · have e : (List.ofFn fun i : Fin n => atChord k i (GradedCompletion.component _ 1 β)).prod =
        r ^ n • (List.ofFn fun i : Fin n => atChord k i (of k _ SmallDiagram.strut)).prod := by
      have hr := List.smul_prod (List.ofFn fun i : Fin n =>
        atChord k i (of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut)) r
      rw [List.length_ofFn, List.map_ofFn] at hr
      rw [hr, h1]
      exact congrArg List.prod (congrArg List.ofFn (funext fun i => map_smul _ _ _))
    rw [e, map_smul, frameGluing_prod_atChord_strut k c h, smul_comm,
      inv_smul_smul₀ (pow_ne_zero _ two_ne_zero)]
  · obtain ⟨i, hi⟩ : ∃ i, d i = 0 := by
      by_contra hall
      have hle : ∀ i ∈ Finset.univ, 1 ≤ d i := fun i _ =>
        Nat.one_le_iff_ne_zero.mpr fun h => hall ⟨i, h⟩
      refine hne (funext fun i => ((Finset.sum_eq_sum_iff_of_le hle).mp ?_ i
        (Finset.mem_univ i)).symm)
      rw [Finset.Nat.mem_antidiagonalTuple.mp hd, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by rw [hi, h0, map_zero]⟩)

end

/-- **The identity is the substitution of the strut**: each chord is replaced by a chord. -/
theorem isPerChordSubstitution_id : IsPerChordSubstitution k (openStrut k) LinearMap.id := by
  refine ⟨fun _ _ hx => hx, fun n c h x hx hx' N => ?_⟩
  have h0 : GradedCompletion.component _ 0 (openStrut k) = 0 := component_openStrut k 0
  rw [LinearMap.id_apply]
  rcases lt_trichotomy N n with hN | rfl | hN
  · rw [hx' N hN.ne, substitutedChords_of_lt h0 c hN]
  · rw [hx, substitutedChords_self h0 c (r := 1) (by rw [one_smul]; exact component_openStrut k 1)
      h, one_pow, one_smul]
  · rw [hx' N hN.ne', substitutedChords, Finset.sum_eq_zero fun d hd => ?_, map_zero, smul_zero]
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 1 := by
      by_contra hall
      have e : ∑ i, d i = N := Finset.Nat.mem_antidiagonalTuple.mp hd
      rw [Finset.sum_congr rfl fun i _ => not_not.mp fun h => hall ⟨i, h⟩, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at e
      omega
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by
      rw [component_openStrut, if_neg hi, map_zero]⟩)

end Jacobi

end
