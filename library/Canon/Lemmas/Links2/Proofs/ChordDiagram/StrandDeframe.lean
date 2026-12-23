/-
The deframing of Jacobi diagrams on strands and the official deframing operators.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordParts
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Writhe
import Canon.Lemmas.Jacobi.Forest.Deframe
import Canon.Lemmas.Jacobi.StrandResolution.Closure
import Canon.Lemmas.Links2.Proofs.ChordDiagram.PartialDeframe
import Canon.Lemmas.Links2.Proofs.StrandTerm.Omega
import Canon.Lemmas.StrandChord.ClosureBijective
import Canon.Lemmas.StrandChord.ClosuresBead
import Canon.Lemmas.StrandChord.ClosuresComul

/-!
# The deframing of Jacobi diagrams on strands

`Jacobi.TangleSpace.deframe R A` deframes the Jacobi diagrams on a set of strands along the strands
of a subset `A`.  The official operators act on chord diagrams on circles: the deframing projector
`ChordDiagram.deframingProjector` for one circle and `ChordDiagram.deframe` for several.  The two
sides are compared by closing each strand to a circle of its own, `closeStrands`.

## Main results

* `Published2.Links.StrandDeframe.deframe_eq_deframingProjector`: on one strand, where closing is a
  bijection, the deframing along the strand is the deframing projector.
* `Published2.Links.StrandDeframe.deframe_closeStrands`: closing turns the deframing along all
  strands into `ChordDiagram.deframe`, for every number of strands.
* `Published2.Links.StrandDeframe.deframe_closeStrands_iff`: this holds for no smaller set of
  strands, if the ring of coefficients is not zero.
* `Published2.Links.StrandDeframe.deframeOn_closeStrands`: the deframing along some of the strands
  becomes the deframing along their circles.
-/

noncomputable section

open Finset StrandChord Jacobi Jacobi.TangleSpace Jacobi.StrandResolution FiniteTypeFoundations
open scoped TensorProduct

namespace Published2.Links.StrandDeframe

variable (R : Type*) [CommRing R]

section Strands

variable {X : Type} [DecidableEq X]

/-- The factor of a chord: minus the isolated chord for a chord with both feet on one strand of `T`,
and zero for the other chords. -/
def factor (T : Finset X) (e : Sym2 (X × ℕ)) :
    Subalgebra.center R (TangleSpace R (fun _ : X => SiteKind.interval)) :=
  ∑ s ∈ T, if e.map Prod.fst = s(s, s) then -chordCenter R s else 0

/-- The factor of a chord depends on the strands of its feet only. -/
theorem factor_map (T : Finset X) {g : X × ℕ → X × ℕ} (hg : ∀ z, (g z).1 = z.1)
    (e : Sym2 (X × ℕ)) : factor R T (e.map g) = factor R T e := by
  unfold factor
  rw [Sym2.map_map, show Prod.fst ∘ g = Prod.fst from funext hg]

/-- Renumbering the end points along the strands keeps the product of the factors. -/
theorem prod_factor_ofRaw (T : Finset X) {C : Finset (Sym2 (X × ℕ))} (hC : Raw.IsValid C) :
    ∏ e ∈ (Diagram.ofRaw C).chords, factor R T e = ∏ e ∈ C, factor R T e := by
  rw [Diagram.chords_ofRaw_of_isValid hC, Raw.normalize,
    prod_image (Raw.map_injOn (Raw.rank_injOn _))]
  exact prod_congr rfl fun e _ => factor_map R T (g := Raw.rank (Raw.points C)) (fun _ => rfl) e

/-- Turning the strands keeps the product of the factors. -/
theorem prod_factor_turn (T : Finset X) (D : StrandChord.Diagram X) :
    ∏ e ∈ (D.glue (fun x : X => (x, 0)) fun _ => true).chords, factor R T e =
      ∏ e ∈ D.chords, factor R T e := by
  have hi : Set.InjOn (StrandChord.Diagram.gluePt (fun x : X => (x, 0)) (fun _ => true)
      (2 * D.degree)) (Raw.points D.chords : Set (X × ℕ)) := fun _ hx _ hy h =>
    Diagram.gluePt_injOn piece_injective _ (D.snd_lt_two_mul_degree hx)
      (D.snd_lt_two_mul_degree hy) h
  rw [StrandChord.Diagram.glue, prod_factor_ofRaw R T (D.isValid_chords.image hi),
    prod_image (Raw.map_injOn hi)]
  exact prod_congr rfl fun e _ => factor_map R T
    (g := Diagram.gluePt (fun x : X => (x, 0)) (fun _ => true) (2 * D.degree)) (fun _ => rfl) e

/-- The factor of a chord with both feet on a strand of `T`. -/
theorem factor_of_self {T : Finset X} {s : X} (hs : s ∈ T) {e : Sym2 (X × ℕ)}
    (he : e.map Prod.fst = s(s, s)) : factor R T e = -chordCenter R s := by
  unfold factor
  rw [he, sum_eq_single s (fun t _ ht => if_neg fun h => ht ?_) fun h => absurd hs h, if_pos rfl]
  simpa using h.symm

/-- The factor of the other chords. -/
theorem factor_of_not {T : Finset X} {e : Sym2 (X × ℕ)}
    (he : ∀ s ∈ T, e.map Prod.fst ≠ s(s, s)) : factor R T e = 0 :=
  sum_eq_zero fun s hs => if_neg (he s hs)

/-- A strand on which all chords with a foot there have both feet has twice as many end points as
chords. -/
theorem count_eq_two_mul_card (D : StrandChord.Diagram X) (s : X)
    (h : ∀ e ∈ D.chords, ∀ z ∈ e, z.1 = s → e.map Prod.fst = s(s, s)) :
    D.count s = 2 * (D.chords.filter fun e => e.map Prod.fst = s(s, s)).card := by
  have hp : (Raw.points D.chords).filter (fun z => z.1 = s) =
      Raw.points (D.chords.filter fun e => e.map Prod.fst = s(s, s)) := by
    ext z
    simp only [mem_filter, Raw.mem_points]
    refine ⟨fun ⟨⟨e, he, hz⟩, hs⟩ => ⟨e, ⟨he, h e he z hz hs⟩, hz⟩,
      fun ⟨e, ⟨he, hs⟩, hz⟩ => ⟨⟨e, he, hz⟩, ?_⟩⟩
    have : z.1 ∈ e.map Prod.fst := Sym2.mem_map.mpr ⟨z, hz, rfl⟩
    rw [hs] at this
    simpa using this
  rw [StrandChord.Diagram.count, hp, Raw.points,
    card_biUnion fun c hc c' hc' hne => D.isValid_chords.2 c (mem_filter.1 hc).1 c'
      (mem_filter.1 hc').1 hne,
    sum_congr rfl fun c hc => by
      rw [Sym2.card_toFinset, if_neg (D.isValid_chords.1 c (mem_filter.1 hc).1)],
    sum_const, smul_eq_mul, mul_comm]

variable [Fintype X]

/-- The character of self-chords of a chord diagram is the product of the factors of its chords. -/
theorem selfChordCharacter_chordTangle (T : Finset X) (D : StrandChord.Diagram X) :
    selfChordCharacter R (T : Set X) (of R _ (chordTangle D)) =
      ((∏ e ∈ D.chords, factor R T e : Subalgebra.center R (TangleSpace R _)) :
        TangleSpace R (fun _ : X => SiteKind.interval)) := by
  by_cases h : ∀ e ∈ D.chords, ∃ s ∈ T, e.map Prod.fst = s(s, s)
  · have hself : ∀ s, ∀ e ∈ D.chords, ∀ z ∈ e, z.1 = s → s ∈ T ∧ e.map Prod.fst = s(s, s) := by
      rintro s e he z hz rfl
      obtain ⟨t, ht, het⟩ := h e he
      have : z.1 ∈ e.map Prod.fst := Sym2.mem_map.mpr ⟨z, hz, rfl⟩
      rw [het] at this
      obtain rfl : z.1 = t := by simpa using this
      exact ⟨ht, het⟩
    rw [selfChordCharacter_of_of_isSelfChords, chordPower]
    · refine congrArg _ ?_
      have hU : D.chords = univ.biUnion fun s => D.chords.filter fun e =>
          e.map Prod.fst = s(s, s) := by
        ext e
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun he => (h e he).imp fun s hs => ⟨he, hs.2⟩, fun ⟨_, he, _⟩ => he⟩
      conv_rhs => rw [hU]
      rw [prod_biUnion]
      · refine prod_congr rfl fun s _ => ?_
        rw [QTangleDecomposition.numLegs_chordTangle_eq_count,
          count_eq_two_mul_card D s fun e he z hz hs => (hself s e he z hz hs).2,
          Nat.mul_div_cancel_left _ two_pos, prod_congr rfl fun e he => ?_, prod_const]
        obtain ⟨he, hes⟩ := mem_filter.1 he
        obtain ⟨t, ht, het⟩ := h e he
        obtain rfl : t = s := by simpa using het.symm.trans hes
        exact factor_of_self R ht het
      · intro s _ t _ hst
        refine disjoint_left.2 fun e he he' => hst ?_
        simpa using (mem_filter.1 he).2.symm.trans (mem_filter.1 he').2
    · refine ⟨inferInstanceAs (IsEmpty (Fin 0)),
        fun s (l : {z // z ∈ Raw.points D.chords}) hl => ?_⟩
      have hl' := (mem_sortByHeight _).1 hl
      obtain ⟨hs, he⟩ := hself s _ (mk_partner_mem l) l.1 (Sym2.mem_mk_left _ _) hl'
      refine ⟨hs, partner l, (mem_sortByHeight _).2 ?_, rfl⟩
      have : (partner l).1.1 ∈ Sym2.map Prod.fst s(l.1, (partner l).1) :=
        Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_right _ _, rfl⟩
      rw [he] at this
      simpa using this
  · push Not at h
    obtain ⟨e, he, hne⟩ := h
    rw [selfChordCharacter_of_of_not, prod_eq_zero he (factor_of_not R hne)]
    · rfl
    · rintro ⟨-, hD⟩
      induction e using Sym2.ind with
      | _ a b =>
        let l : {z // z ∈ Raw.points D.chords} :=
          ⟨a, Raw.mem_points.2 ⟨_, he, Sym2.mem_mk_left a b⟩⟩
        let l' : {z // z ∈ Raw.points D.chords} :=
          ⟨b, Raw.mem_points.2 ⟨_, he, Sym2.mem_mk_right a b⟩⟩
        obtain ⟨hs, m, hm, hp⟩ := hD a.1 l ((mem_sortByHeight _).2 rfl)
        have hm' : m = l' := (Sum.inr.inj hp).symm.trans
          (partner_eq D.isValid_chords (z := l) (w := l') he)
        have hb : b.1 = a.1 := by
          rw [hm'] at hm
          exact (mem_sortByHeight _).1 hm
        exact hne a.1 hs (by rw [Sym2.map_mk, hb])

/-- The character of self-chords of a chord diagram read downwards. -/
theorem selfChordCharacter_downEquiv (T : Finset X) (D : StrandChord.Diagram X) :
    selfChordCharacter R (T : Set X) (downEquiv R X (ChordAlgebra.of R X D)) =
      ((∏ e ∈ D.chords, factor R T e : Subalgebra.center R (TangleSpace R _)) :
        TangleSpace R (fun _ : X => SiteKind.interval)) := by
  rw [downEquiv_apply, turnAll_of, chordsToJacobi_of, ← prod_factor_turn R T D]
  exact selfChordCharacter_chordTangle R T _

/-- The deframing of Jacobi diagrams on strands through the coproduct of chord diagrams. -/
theorem deframe_downEquiv (A : Set X) (x : ChordAlgebra R X) :
    deframe R A (downEquiv R X x) =
      LinearMap.mul' R _ (TensorProduct.map (selfChordCharacter R A ∘ₗ (downEquiv R X).toLinearMap)
        (downEquiv R X).toLinearMap (ChordAlgebra.comul R X x)) := by
  let J : ChordAlgebra R X →ₗ[R] TangleSpace R (fun _ : X => SiteKind.interval) :=
    chordsToJacobi R fun _ : X => false
  have h : deframe R A ∘ₗ J =
      LinearMap.mul' R _ ∘ₗ TensorProduct.map (selfChordCharacter R A ∘ₗ J) J ∘ₗ
        ChordAlgebra.comul R X := by
    refine LinearMap.ext_on_range (ChordAlgebra.span_range_of R) fun D => ?_
    have hJ : ∀ E, J (ChordAlgebra.of R X E) = of R _ (chordTangle E) :=
      chordsToJacobi_of R fun _ : X => false
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, ChordAlgebra.comul_of,
      map_sum, map_sum, hJ, deframe, lift_of, splitSum_chordTangle]
    refine sum_congr rfl fun C _ => ?_
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply, hJ, hJ,
      deframePairing_apply]
  have e : (downEquiv R X).toLinearMap = J ∘ₗ turnAll := rfl
  rw [e, ← LinearMap.comp_assoc, TensorProduct.map_comp, LinearMap.comp_apply,
    ← ChordAlgebra.comul_glue]
  exact LinearMap.congr_fun h (turnAll x)

/-- The deframing of a chord diagram on strands is a sum over the sets of its chords: the product of
the factors of the chords in the set times the diagram of the other chords. -/
theorem deframe_downEquiv_ofRaw (T : Finset X) {U : Finset (Sym2 (X × ℕ))} (hU : Raw.IsValid U) :
    deframe R (T : Set X) (downEquiv R X (ChordAlgebra.of R X (Diagram.ofRaw U))) =
      ∑ C ∈ U.powerset,
        ((∏ e ∈ C, factor R T e : Subalgebra.center R (TangleSpace R _)) :
          TangleSpace R (fun _ : X => SiteKind.interval)) *
        downEquiv R X (ChordAlgebra.of R X (Diagram.ofRaw (U \ C))) := by
  rw [deframe_downEquiv, ChordAlgebra.comul_of_ofRaw R hU, map_sum, map_sum]
  refine sum_congr rfl fun C hC => ?_
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply]
  refine congrArg₂ _ ?_ rfl
  rw [← prod_factor_ofRaw R T (hU.subset (mem_powerset.1 hC))]
  exact selfChordCharacter_downEquiv R T _

end Strands

section Closing

variable {m : ℕ}

/-- The chord diagram with one chord on one circle. -/
abbrev circleChord : ChordDiagram.Space R 1 :=
  ChordDiagram.Space.of R (ChordDiagram.OnCircles.mk ![[0, 0]] (by decide))

variable (m) in
/-- Closing every one of `m` strands to a circle of its own. -/
def closeStrands :
    TangleSpace R (fun _ : Fin m => SiteKind.interval) →ₗ[R] ChordDiagram.Space R m :=
  ChordAlgebra.closures R id (fun i => [i]) ∘ₗ (downEquiv R (Fin m)).symm.toLinearMap

/-- Closing the Jacobi diagrams of chord diagrams. -/
theorem closeStrands_downEquiv (z : ChordAlgebra R (Fin m)) :
    closeStrands R m (downEquiv R (Fin m) z) = ChordAlgebra.closures R id (fun i => [i]) z :=
  congrArg _ ((downEquiv R (Fin m)).symm_apply_apply z)

/-- The chord on one strand closes to the chord on the circle. -/
theorem closure_chord :
    ChordAlgebra.closure R [0] (ChordAlgebra.of R (Fin 1) (Diagram.chord 0 0)) = circleChord R := by
  have ho : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := by decide
  rw [ChordAlgebra.closure_of_eq_ofWords R ho, circleChord, ← ChordDiagram.Space.ofWords_of_isCode]
  congr 1
  funext i
  rw [Diagram.closureWord_eq_firstPlaces ho (List.nodup_singleton 0), Subsingleton.elim i 0]
  decide

/-- An isolated chord on a strand becomes an isolated chord on its circle. -/
theorem closeStrands_chordCenter_mul (s : Fin m)
    (x : TangleSpace R (fun _ : Fin m => SiteKind.interval)) :
    closeStrands R m ((chordCenter R s : TangleSpace R _) * x) =
      ChordDiagram.Space.connectedSum s (circleChord R) (closeStrands R m x) := by
  obtain ⟨y, rfl⟩ := (downEquiv R (Fin m)).surjective x
  have h1 : (chordCenter R s : TangleSpace R (fun _ : Fin m => SiteKind.interval)) =
      downEquiv R (Fin m) (ChordAlgebra.of R (Fin m) (Diagram.chord s s)) :=
    (StrandTerm.downAlgEquiv_chord R s s).symm
  have h2 : ChordAlgebra.of R (Fin m) (Diagram.chord s s) =
      ChordAlgebra.pull R (beadOn s) (ChordAlgebra.of R (Fin 1) (Diagram.chord 0 0)) := by
    have : (univ.filter fun a => beadOn s a = some (0 : Fin 1)) = {s} := by
      ext a
      simp [beadOn]
    rw [ChordAlgebra.pull_of_chord_self, this, sum_singleton, sum_singleton]
  rw [h1, ← downEquiv_mul, closeStrands_downEquiv, closeStrands_downEquiv, h2,
    (ChordAlgebra.commute_of_mem_supportedOn_singleton s y
      (ChordAlgebra.pull_beadOn_mem_supportedOn s _)).symm.eq,
    ChordAlgebra.closures_mul_pull_beadOn R (comp := id) (fun s i => List.mem_singleton)
      List.nodup_singleton, closure_chord]
  rfl

/-- Closing strands and seeing only the diagrams with all chords on one circle. -/
theorem onlyOn_closures {V : Type*} [AddCommGroup V] [Module R V] (c : Fin m) (g : ℕ → V)
    (D : StrandChord.Diagram (Fin m)) :
    ChordDiagram.onlyOn R c g (ChordAlgebra.closures R id (fun i => [i])
        (ChordAlgebra.of R (Fin m) D)) =
      if ∀ e ∈ D.chords, e.map Prod.fst = s(c, c) then g D.degree else 0 := by
  have ho : ∀ s i : Fin m, s ∈ [i] ↔ id s = i := fun s i => List.mem_singleton
  have hnd : ∀ i : Fin m, [i].Nodup := List.nodup_singleton
  have he : Set.InjOn D.chords.toList.idxOf (D.chords : Set (Sym2 (Fin m × ℕ))) :=
    fun x hx y _ h => (List.idxOf_inj (mem_toList.mpr hx)).1 h
  have hlen : ∀ d : Fin m, (([d] : List (Fin m)).flatMap fun x => (D.strandLetters x).map
      fun L => (L.image D.chords.toList.idxOf).sup id).length = D.count d := fun d => by
    simp [StrandChord.Diagram.strandLetters]
  have hiff : (∀ d, d ≠ c → D.count d = 0) ↔ ∀ e ∈ D.chords, e.map Prod.fst = s(c, c) := by
    constructor
    · intro h e he
      have hz : ∀ z ∈ e, z.1 = c := fun z hz => by
        by_contra hc
        have := (D.mem_points_iff z.1 z.2).1 (Raw.mem_points.2 ⟨e, he, hz⟩)
        rw [h _ hc] at this
        exact absurd this (Nat.not_lt_zero _)
      induction e using Sym2.ind with
      | _ a b => rw [Sym2.map_mk, hz a (Sym2.mem_mk_left a b), hz b (Sym2.mem_mk_right a b)]
    · intro h d hd
      by_contra hc
      obtain ⟨e, he, hz⟩ := Raw.mem_points.1 ((D.mem_points_iff d 0).2 (Nat.pos_of_ne_zero hc))
      have : d ∈ e.map Prod.fst := Sym2.mem_map.mpr ⟨_, hz, rfl⟩
      rw [h e he] at this
      exact hd (by simpa using this)
  rw [ChordAlgebra.closures_of_eq_of R ho hnd D he, ← ChordDiagram.Space.ofWords_of_isCode,
    ChordDiagram.onlyOn_ofWords R c g (D.isCode_flatMap_strandLetters ho hnd he),
    ChordDiagram.onlyWords, hlen]
  simp only [← List.length_eq_zero_iff, hlen, hiff]
  split_ifs with h
  · rw [count_eq_two_mul_card D c fun e he _ _ _ => h e he, filter_true_of_mem h,
      Nat.mul_div_cancel_left _ two_pos]
    rfl
  · rfl

/-- Powers of an isolated chord with the opposite sign. -/
theorem closeStrands_neg_chordCenter_pow_mul (c : Fin m) (n : ℕ)
    (x : TangleSpace R (fun _ : Fin m => SiteKind.interval)) :
    closeStrands R m ((((-chordCenter R c) ^ n : Subalgebra.center R (TangleSpace R _)) :
        TangleSpace R (fun _ : Fin m => SiteKind.interval)) * x) =
      ChordDiagram.Space.connectedSum c ((-circleChord R) ^ n) (closeStrands R m x) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, OneMemClass.coe_one, one_mul]
    exact (ChordDiagram.Space.connectedSum_of_empty c _).symm
  | succ n ih =>
    have h : ChordDiagram.Space.connectedSum c (-circleChord R * (-circleChord R) ^ n)
        (closeStrands R m x) = ChordDiagram.Space.connectedSum c (-circleChord R)
          (ChordDiagram.Space.connectedSum c ((-circleChord R) ^ n) (closeStrands R m x)) :=
      ChordDiagram.Space.connectedSum_assoc c _ _ _
    rw [pow_succ', pow_succ', h, ← ih, MulMemClass.coe_mul, NegMemClass.coe_neg, mul_assoc,
      neg_mul, map_neg, closeStrands_chordCenter_mul, map_neg, LinearMap.neg_apply]

/-- Chords with both feet on one strand, split off before closing or after it. -/
theorem connectedSum_onlyOn_closures (c : Fin m) (D : StrandChord.Diagram (Fin m))
    (x : TangleSpace R (fun _ : Fin m => SiteKind.interval)) :
    ChordDiagram.Space.connectedSum c (ChordDiagram.onlyOn R c (fun j => (-circleChord R) ^ j)
        (ChordAlgebra.closures R id (fun i => [i]) (ChordAlgebra.of R (Fin m) D)))
        (closeStrands R m x) =
      closeStrands R m (((∏ e ∈ D.chords, factor R {c} e : Subalgebra.center R (TangleSpace R _)) :
        TangleSpace R (fun _ : Fin m => SiteKind.interval)) * x) := by
  rw [onlyOn_closures]
  split_ifs with h
  · rw [prod_congr rfl fun e he => factor_of_self R (mem_singleton_self c) (h e he), prod_const,
      closeStrands_neg_chordCenter_pow_mul]
    rfl
  · push Not at h
    obtain ⟨e, he, hc⟩ := h
    rw [prod_eq_zero he (factor_of_not R fun s hs => mem_singleton.1 hs ▸ hc), map_zero,
      LinearMap.zero_apply, ZeroMemClass.coe_zero, zero_mul, map_zero]

/-- Adding a strand to the set of strands adds the factors. -/
theorem factor_insert {X : Type} [DecidableEq X] {T : Finset X} {c : X} (hc : c ∉ T)
    (e : Sym2 (X × ℕ)) : factor R (insert c T) e = factor R {c} e + factor R T e := by
  unfold factor
  rw [sum_insert hc, sum_singleton]

/-- Without strands nothing is deframed. -/
theorem deframe_empty {X : Type} [DecidableEq X] [Fintype X]
    (x : TangleSpace R (fun _ : X => SiteKind.interval)) : deframe R ∅ x = x := by
  induction x using induction_on with
  | h0 => simp
  | hof D => exact deframe_of_eq_self R D fun _ h => absurd h (Set.notMem_empty _)
  | hadd x y hx hy => rw [map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, hx]

/-- **Some of the strands.**  Closing the strands turns the deframing along the strands of a list
into the deframing along the circles of the list. -/
theorem deframeOn_closeStrands {l : List (Fin m)} (hl : l.Nodup)
    (x : TangleSpace R (fun _ : Fin m => SiteKind.interval)) :
    ChordDiagram.deframeOn R l (closeStrands R m x) =
      closeStrands R m (deframe R {s | s ∈ l} x) := by
  induction l generalizing x with
  | nil =>
    have : {s : Fin m | s ∈ ([] : List (Fin m))} = ∅ := by simp
    rw [this, deframe_empty]
    rfl
  | cons c l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨y, rfl⟩ := (downEquiv R (Fin m)).surjective x
    induction y using ChordAlgebra.induction_smul_of with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul_of r D =>
      simp only [map_smul]
      refine congrArg _ ?_
      have hset : {s : Fin m | s ∈ c :: l} = ((insert c l.toFinset : Finset (Fin m)) : Set _) := by
        ext s
        simp
      have hset' : {s : Fin m | s ∈ l} = ((l.toFinset : Finset (Fin m)) : Set _) := by
        ext s
        simp
      have hD := D.isValid_chords
      rw [hset, closeStrands_downEquiv, ChordDiagram.deframeOn, LinearMap.comp_apply,
        LinearMap.comp_apply, ChordAlgebra.comul_closures, ChordAlgebra.comul_of, map_sum, map_sum,
        map_sum]
      conv_rhs => rw [← D.ofRaw_chords, deframe_downEquiv_ofRaw R _ hD, map_sum]
      let G (B B' C : Finset (Sym2 (Fin m × ℕ))) : ChordDiagram.Space R m :=
        closeStrands R m (((((∏ e ∈ B, factor R {c} e) * ∏ e ∈ B', factor R l.toFinset e :
          Subalgebra.center R (TangleSpace R _)) :
            TangleSpace R (fun _ : Fin m => SiteKind.interval))) *
          downEquiv R (Fin m) (ChordAlgebra.of R (Fin m) (Diagram.ofRaw C)))
      have hr : ∀ C ∈ D.chords.powerset, closeStrands R m
          (((∏ e ∈ C, factor R (insert c l.toFinset) e : Subalgebra.center R (TangleSpace R _)) :
              TangleSpace R (fun _ : Fin m => SiteKind.interval)) *
            downEquiv R (Fin m) (ChordAlgebra.of R (Fin m) (Diagram.ofRaw (D.chords \ C)))) =
          ∑ B ∈ C.powerset, G B (C \ B) (D.chords \ C) := fun C _ => by
        rw [prod_congr rfl fun e _ => factor_insert R (T := l.toFinset) (by simpa using hl.1) e,
          prod_add, AddSubmonoidClass.coe_finsetSum, sum_mul, map_sum]
      rw [sum_congr rfl hr, Raw.sum_powerset_sum_powerset_sdiff D.chords G]
      refine sum_congr rfl fun C hC => ?_
      have hC' := hD.subset (mem_powerset.1 hC)
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        ← closeStrands_downEquiv R (ChordAlgebra.of R _ (Diagram.ofRaw (D.chords \ C))), ih hl.2,
        connectedSum_onlyOn_closures, prod_factor_ofRaw R _ hC', hset',
        deframe_downEquiv_ofRaw R _ (hD.subset sdiff_subset), mul_sum, map_sum]
      refine sum_congr rfl fun B _ => ?_
      rw [← mul_assoc]
      rfl

/-- **All strands.**  Closing the strands turns the deframing along all strands into the official
deframing of chord diagrams on circles. -/
theorem deframe_closeStrands (x : TangleSpace R (fun _ : Fin m => SiteKind.interval)) :
    ChordDiagram.deframe R m (closeStrands R m x) = closeStrands R m (deframe R Set.univ x) := by
  have h : {s : Fin m | s ∈ List.finRange m} = Set.univ := by
    ext s
    simp
  rw [ChordDiagram.deframe_eq_deframeOn, deframeOn_closeStrands R (List.nodup_finRange m), h]

/-- The deframing along a set `A` of strands becomes the official deframing exactly if `A` contains
every strand, for a nonzero ring of coefficients. -/
theorem deframe_closeStrands_iff [Nontrivial R] (A : Set (Fin m)) :
    (∀ x, ChordDiagram.deframe R m (closeStrands R m x) = closeStrands R m (deframe R A x)) ↔
      A = Set.univ := by
  refine ⟨fun h => ?_, fun h x => h ▸ deframe_closeStrands R x⟩
  by_contra hA
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem A).1 hA
  have h1 := h (of R _ (SmallDiagram.strandChord c c))
  rw [deframe_closeStrands, deframe_strandChord R (Set.mem_univ c), map_zero,
    deframe_of_eq_self R _ fun s hs l hl => ?_] at h1
  · have h2 := closeStrands_downEquiv R (ChordAlgebra.of R (Fin m) (Diagram.chord c c))
    rw [show downEquiv R (Fin m) _ = _ from StrandTerm.downAlgEquiv_chord R c c] at h2
    have h3 := congrArg (ChordDiagram.onlyOn R c fun _ => (1 : R)) (h1.trans h2)
    rw [map_zero, onlyOn_closures, if_pos] at h3
    · exact zero_ne_one h3
    · simp [Diagram.chords_chord_same]
  · rw [TangleDiagram.strandChord_self_legs_of_ne fun hsc : s = c => hc (hsc ▸ hs)] at hl
    exact absurd hl List.not_mem_nil

/-- The two ways to close one strand of a chord diagram agree. -/
theorem closures_one_strand (y : ChordAlgebra R (Fin 1)) :
    ChordAlgebra.closures R id (fun i : Fin 1 => [i]) y = ChordAlgebra.closure R [0] y := by
  have h1 := ChordAlgebra.closures_mul_pull_beadOn R (comp := id) (o := fun i : Fin 1 => [i])
    (fun s i => List.mem_singleton) List.nodup_singleton 0 1 y
  have h2 : beadOn (0 : Fin 1) = some := by
    funext a
    rw [Subsingleton.elim a 0]
    rfl
  rw [one_mul, h2, ChordAlgebra.pull_some, ChordAlgebra.closures_one R (comp := id)
    (fun s i => List.mem_singleton) List.nodup_singleton] at h1
  refine h1.trans ((ChordDiagram.Space.connectedSum_comm _ _).trans ?_)
  exact ChordDiagram.Space.connectedSum_of_empty 0 _

/-- Closing one strand is bijective. -/
theorem closeStrands_one_bijective : Function.Bijective (closeStrands R 1) := by
  have e : ⇑(closeStrands R 1) = ChordAlgebra.closure R [0] ∘ (downEquiv R (Fin 1)).symm :=
    funext fun x => closures_one_strand R _
  rw [e]
  exact (ChordAlgebra.closure_single_bijective R).comp (downEquiv R (Fin 1)).symm.bijective

/-- Closing one strand to a circle, as a linear bijection. -/
def closeStrand : TangleSpace R (fun _ : Fin 1 => SiteKind.interval) ≃ₗ[R] ChordDiagram.Space R 1 :=
  LinearEquiv.ofBijective (closeStrands R 1) (closeStrands_one_bijective R)

/-- **One strand.**  Under the bijection that closes the strand, the deframing of Jacobi diagrams on
one strand is the official deframing projector. -/
theorem deframe_eq_deframingProjector (x : TangleSpace R (fun _ : Fin 1 => SiteKind.interval)) :
    deframe R Set.univ x =
      (closeStrand R).symm (ChordDiagram.deframingProjector R (closeStrand R x)) := by
  rw [LinearEquiv.eq_symm_apply, ChordDiagram.deframingProjector_eq_deframe]
  exact (deframe_closeStrands R x).symm

/-- As a closed Jacobi diagram, the chord diagram of a closed strand is the strand joined end to
start. -/
theorem ofChordSpace_closeStrand (x : TangleSpace R (fun _ : Fin 1 => SiteKind.interval)) :
    ofChordSpace R (closeStrand R x) =
      circleJoin R (List.nodup_singleton (0 : Fin 1)) (by decide) x := by
  obtain ⟨y, rfl⟩ := (downEquiv R (Fin 1)).surjective x
  rw [← ofChordSpace_closure, ← closures_one_strand]
  exact congrArg (ofChordSpace R) (closeStrands_downEquiv R y)

end Closing

end Published2.Links.StrandDeframe

end
