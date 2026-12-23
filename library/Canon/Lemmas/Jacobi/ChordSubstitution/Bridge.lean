/-
The substitution for chords in closed diagrams and in the algebra of chord diagrams on one strand.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.ClosureJoin
import Canon.Lemmas.Jacobi.ChordSubstitution.Exists
import Canon.Lemmas.Jacobi.ChordSubstitution.Placement
import Canon.Lemmas.Jacobi.ChordSubstitution.UnknotCrossing
import Canon.Lemmas.StrandChord.Substitution.Numbering

/-!
# The substitution for chords before and after closing a strand

Let the element `a` on two strands be the two-legged series `β` with one leg on each strand
(`Jacobi.IsInsertion`).  Then putting `β` in the place of the chords of closed diagrams is putting
`a` in the place of the chords on one strand and closing it
(`Jacobi.IsPerChordSubstitution.map_closedOfStrand`).
-/

noncomputable section

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace FiniteTypeFoundations GradedCompletion
  ChordDiagram

variable (k : Type*) [Field k] [CharZero k]

/-- The series `a` of chord diagrams on two strands is the two-legged series `β` with one leg on
each of two intervals, both placings being averaged. -/
def IsInsertion (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (a : CompletedChordAlgebra k (Fin 2)) : Prop :=
  ∀ d, chordsToJacobi k (fun _ : Fin 2 => false)
      (component (ChordAlgebra.degreePart k (Fin 2)) d a) =
    placeLegs (skeletonKinds fun _ : Fin 2 => false)
      (FiniteTypeFoundations.chordTangle (StrandChord.Diagram.chord 0 1)) (component _ d β)

variable {k} {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
  {a : CompletedChordAlgebra k (Fin 2)} {n : ℕ}

omit [CharZero k] in
/-- The legs of the diagram of the chord of two strands: one on each. -/
theorem exists_legs_chord :
    ∃ x : Fin 2 ≃ (FiniteTypeFoundations.chordTangle (StrandChord.Diagram.chord (0 : Fin 2) 1)).L,
      ∀ j, (FiniteTypeFoundations.chordTangle (StrandChord.Diagram.chord (0 : Fin 2) 1)).legs j =
        [x j] := by
  have hpts : ∀ z : Fin 2 × ℕ, z ∈ StrandChord.Raw.points
      (StrandChord.Diagram.chord (0 : Fin 2) 1).chords ↔ z.2 = 0 := by
    rintro ⟨i, h⟩
    rw [StrandChord.Diagram.chords_chord (show (0 : Fin 2) ≠ 1 by decide),
      StrandChord.Raw.points_singleton]
    fin_cases i <;> simp
  let x : Fin 2 ≃
      (FiniteTypeFoundations.chordTangle (StrandChord.Diagram.chord (0 : Fin 2) 1)).L :=
    { toFun := fun i => ⟨(i, 0), (hpts _).mpr rfl⟩
      invFun := fun z => z.1.1
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext rfl ((hpts _).mp z.2).symm) }
  refine ⟨x, fun j => List.Perm.eq_of_length_le_one
    ((List.perm_ext_iff_of_nodup (nodup_sortByHeight _ _) (List.nodup_singleton _)).mpr fun z => ?_)
    le_rfl⟩
  refine Iff.trans (mem_sortByHeight _) (Iff.trans ?_ List.mem_singleton.symm)
  constructor
  · rintro rfl
    exact (x.apply_symm_apply z).symm
  · rintro rfl
    rfl

omit [CharZero k] in
/-- Moving a series on two strands to two of the short strands is joining its intervals. -/
theorem chordsToJacobi_pull_pair {e : Fin 2 ↪ Fin (2 * n)} (u : ChordAlgebra k (Fin 2)) :
    chordsToJacobi k (fun _ : Fin (2 * n) => false)
        (ChordAlgebra.pull k (pairOn (e 0) (e 1)) u) =
      joinSpace k (isJoining_pair e) (chordsToJacobi k (fun _ => false) u) := by
  have hne : e 0 ≠ e 1 := fun h => absurd (e.injective h) (by decide)
  have hf : ∀ p i, pairOn (e 0) (e 1) p = some i ↔ e i = p := fun p i => by
    rw [pairOn_eq_some_iff hne]
    fin_cases i <;> simp
  rw [ChordAlgebra.pull_eq_glue_of_injective hf]
  refine chordsToJacobi_glue (fun u v huv => e.injective (Prod.mk.inj huv).1) _
    (fun p j hj => (mem_embedPieces.mp hj : e j = p))
    (fun p => ⟨_, SiteKind.SameLegs.refl _ _, ?_⟩) k u
  match embedPieces e p, length_embedPieces_le e.injective p with
  | [], _ => exact List.Pairwise.nil
  | [_], _ => exact List.pairwise_singleton _ _

variable (hβ : IsTwoLegged k β) (ha : IsInsertion k β a) {c : Fin (2 * n) → Fin n}
  (e : Fin n → Fin 2 ↪ Fin (2 * n)) (he : ∀ i p, c p = i ↔ ∃ j, e i j = p)

include hβ ha he in
/-- The factors at some colours and the copies on their chords form a pair. -/
theorem prod_mem_placementPairs (d : Fin n → ℕ) {l : List (Fin n)} (hl : l.Nodup) :
    (((l.map fun i => atChord k i (component _ (d i) β)).prod : colouredOpenAlgebra k n),
      ((2 : k) ^ l.length) • chordsToJacobi k (fun _ : Fin (2 * n) => false)
        (l.map fun i => ChordAlgebra.pull k (pairOn (e i 0) (e i 1))
          (component (ChordAlgebra.degreePart k (Fin 2)) (d i) a)).prod) ∈
      placementPairs k c l.toFinset := by
  induction l with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, List.length_nil, pow_zero,
      one_smul]
    exact one_mem_placementPairs c
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hsingle : (atChord k i (component _ (d i) β),
        (2 : k) • chordsToJacobi k (fun _ : Fin (2 * n) => false)
          (ChordAlgebra.pull k (pairOn (e i 0) (e i 1))
            (component (ChordAlgebra.degreePart k (Fin 2)) (d i) a))) ∈
        placementPairs k c {i} := by
      rw [chordsToJacobi_pull_pair, ha (d i)]
      obtain ⟨x, hx⟩ := exists_legs_chord
      have key : ∀ D : TangleDiagram Unit, Fintype.card D.L = 2 →
          (atChord k i (of k _ D), (2 : k) • joinSpace k (isJoining_pair (e i))
            (placeLegs (skeletonKinds fun _ : Fin 2 => false)
              (FiniteTypeFoundations.chordTangle (StrandChord.Diagram.chord 0 1))
              (of k _ D))) ∈ placementPairs k c {i} :=
        fun D hD => atChord_mem_placementPairs (he i) _ x hx D hD
      have hmem := hβ (d i)
      generalize component (degreePart k fun _ : Unit => SiteKind.asterisk) (d i) β = w at hmem ⊢
      induction hmem using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨D, -, hD, -, rfl⟩ := hw
        exact key D hD
      | zero =>
        simp only [map_zero, smul_zero]
        exact Submodule.zero_mem _
      | add u v _ _ hu hv =>
        simp only [map_add, smul_add]
        exact Submodule.add_mem _ hu hv
      | smul r u _ hu =>
        simp only [map_smul, smul_comm (2 : k) r]
        exact Submodule.smul_mem _ r hu
    have h := mul_mem_placementPairs (Finset.disjoint_singleton_left.mpr
      (mt List.mem_toFinset.mp hi)) hsingle (ih hl)
    rw [List.toFinset_cons, ← Finset.singleton_union]
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [chordsToJacobi_mul k (fun _ => Or.inl rfl)]
    simp only [map_smul, LinearMap.smul_apply, smul_smul] at h
    rw [pow_succ']
    exact h

include hβ ha he in
/-- **The term of a numbered chord diagram.** -/
theorem ofChordSpace_closure_glue_eq_substitutedChords (N : ℕ)
    {pos : Fin (2 * n) → Fin 1 × ℕ} (hpos : ∀ p q, p < q → (pos q).2 < (pos p).2) :
    ofChordSpace k (ChordAlgebra.closure k [0]
        (component (ChordAlgebra.degreePart k (Fin 1)) N
          (CompletedChordAlgebra.glue k pos (fun _ => true)
            (List.ofFn fun i => CompletedChordAlgebra.pull k (pairOn (e i 0) (e i 1)) a).prod))) =
      substitutedChords k β c N := by
  have hinj : Function.Injective pos := fun p q hpq => by
    rcases lt_trichotomy p q with hlt | heq | hlt
    · exact absurd (congrArg Prod.snd hpq).symm (hpos p q hlt).ne
    · exact heq
    · exact absurd (congrArg Prod.snd hpq) (hpos q p hlt).ne
  have ho : ∀ p : Fin (2 * n), p ∈ List.finRange (2 * n) := List.mem_finRange
  rw [glue_eq_glue_turn hinj, component_glue, component_glue,
    ChordAlgebra.closure_glue k hinj (o := List.finRange (2 * n)) ho
      (fun s => by rw [Subsingleton.elim s 0]; exact List.mem_singleton_self _) fun p q hpq => ?_,
    ofChordSpace_closure_glue_turn k ho (List.nodup_finRange _),
    GradedCompletion.component_ofFn_prod]
  · simp only [substitutedChords, component_pull, map_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd := prod_mem_placementPairs hβ ha e he d (List.nodup_finRange n)
    rw [List.length_finRange, List.toFinset_finRange] at hd
    rw [List.ofFn_eq_map, List.ofFn_eq_map, ← join_eq_frameGluing hd, map_smul, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  · refine Or.inr ⟨Subsingleton.elim _ _, hpos p q ?_⟩
    simpa [List.idxOf_finRange] using hpq

/-- The chords of a diagram on one strand, numbered with their end points downwards. -/
theorem exists_numbering (D : StrandChord.Diagram (Fin 1)) :
    ∃ e : Fin D.degree → Fin 2 ↪ Fin (2 * D.degree),
      (Function.Bijective fun x : Fin D.degree × Fin 2 => e x.1 x.2) ∧
      D.chords = Finset.univ.image fun i =>
        s(((0 : Fin 1), 2 * D.degree - 1 - (e i 0 : ℕ)),
          ((0 : Fin 1), 2 * D.degree - 1 - (e i 1 : ℕ))) := by
  set m := D.degree with hm
  let g : ↥D.chords ≃ Fin m := Finset.equivFinOfCardEq rfl
  let q : Fin m → Fin 2 → Fin 1 × ℕ := fun i => ![(g.symm i).1.out.1, (g.symm i).1.out.2]
  have hout : ∀ i, s(q i 0, q i 1) = (g.symm i).1 := fun i => Quot.out_eq _
  have hq : ∀ i j, q i j ∈ (g.symm i).1 := fun i j => by
    rw [← hout i, Sym2.mem_iff]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlt : ∀ i j, (q i j).2 < 2 * m := fun i j =>
    D.snd_lt_two_mul_degree (StrandChord.Raw.mem_points.mpr ⟨_, (g.symm i).2, hq i j⟩)
  have hne : ∀ i, q i 0 ≠ q i 1 := fun i hh =>
    D.isValid_chords.1 _ (g.symm i).2 (by rw [← hout i, Sym2.mk_isDiag_iff]; exact hh)
  let v : Fin m → Fin 2 → Fin (2 * m) := fun i j =>
    ⟨2 * m - 1 - (q i j).2, by have := hlt i j; omega⟩
  have hval : ∀ i j, q i j = ((0 : Fin 1), 2 * m - 1 - (v i j : ℕ)) := fun i j =>
    Prod.ext (Subsingleton.elim _ _) (by
      have := hlt i j
      show (q i j).2 = 2 * m - 1 - (2 * m - 1 - (q i j).2)
      omega)
  have hinj : Function.Injective fun x : Fin m × Fin 2 => v x.1 x.2 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hh
    have hqq : q i j = q i' j' := by
      rw [hval i j, hval i' j']
      exact congrArg (fun z : Fin (2 * m) => ((0 : Fin 1), 2 * m - 1 - (z : ℕ))) hh
    obtain rfl : i = i' := g.symm.injective (Subtype.ext
      (D.isValid_chords.eq_of_mem (g.symm i).2 (g.symm i').2 (hq i j) (hqq ▸ hq i' j')))
    fin_cases j <;> fin_cases j'
    · rfl
    · exact absurd hqq (hne i)
    · exact absurd hqq.symm (hne i)
    · rfl
  refine ⟨fun i => ⟨v i, fun j j' hjj => (Prod.mk.inj (hinj (a₁ := (i, j)) (a₂ := (i, j')) hjj)).2⟩,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [mul_comm]⟩, ?_⟩
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hz
    exact ⟨g ⟨z, hz⟩, by
      show s(((0 : Fin 1), 2 * m - 1 - (v _ 0 : ℕ)), ((0 : Fin 1), 2 * m - 1 - (v _ 1 : ℕ))) = z
      rw [← hval, ← hval, hout, g.symm_apply_apply]⟩
  · rintro ⟨i, rfl⟩
    show s(((0 : Fin 1), 2 * m - 1 - (v _ 0 : ℕ)), ((0 : Fin 1), 2 * m - 1 - (v _ 1 : ℕ))) ∈ _
    rw [← hval, ← hval, hout]
    exact (g.symm i).2

omit [CharZero k] in
/-- The closure of a diagram on one strand is the chord diagram of its word read downwards. -/
theorem closure_eq_of_numbering {e : Fin n → Fin 2 ↪ Fin (2 * n)} {c : Fin (2 * n) → Fin n}
    (he : ∀ i p, c p = i ↔ ∃ j, e i j = p) {pos : Fin (2 * n) → Fin 1 × ℕ}
    (hpos : ∀ p q, p < q → (pos q).2 < (pos p).2) {D : StrandChord.Diagram (Fin 1)}
    (hD : D.chords = Finset.univ.image fun i => s(pos (e i 0), pos (e i 1))) :
    ∃ h : IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ),
      ChordAlgebra.closure k [0] (ChordAlgebra.of k (Fin 1) D) =
        ChordDiagram.Space.of k (OnCircles.mk _ h) := by
  classical
  have hcnt : ∀ i ∈ List.ofFn c, (List.ofFn c).count i = 2 := by
    intro i _
    rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    refine (congrArg Finset.card ?_).trans
      ((Finset.card_map ⟨e i, (e i).injective⟩).trans (Finset.card_fin 2))
    ext p
    simp [he i p]
  have hcode : IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ) := by
    have := isCode_map_of_count (fun i : Fin n => (i : ℕ)) (fun _ _ _ _ h => Fin.ext h) hcnt
    rwa [List.map_ofFn] at this
  refine ⟨hcode, ?_⟩
  have ho : ∀ s : Fin 1, s ∈ ([0] : List (Fin 1)) := fun s => by
    rw [Subsingleton.elim s 0]; exact List.mem_singleton_self _
  have hchord : ∀ p, chordsAt D.chords (pos p) = {s(pos (e (c p) 0), pos (e (c p) 1))} :=
    fun p => by
      refine D.isChordSet_chords.chordsAt_eq (hD ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_
      obtain ⟨j, hj⟩ := (he (c p) p).mp rfl
      rw [Sym2.mem_iff]
      fin_cases j
      · exact Or.inl (congrArg pos hj.symm)
      · exact Or.inr (congrArg pos hj.symm)
  have hmem : ∀ x ∈ List.ofFn pos, x ∈ chordPoints D.chords := fun x hx => by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
    have := hchord p
    rw [Finset.eq_singleton_iff_unique_mem] at this
    exact mem_chordPoints.mpr ⟨_, (Finset.mem_filter.mp this.1).1, (Finset.mem_filter.mp this.1).2⟩
  have hsort : ((chordPoints D.chords).image (walkKey [0])).sort (· ≤ ·) =
      (List.ofFn pos).map (walkKey [0]) := by
    refine sort_eq_of_pairwise_lt ?_ fun z => ?_
    · rw [List.pairwise_map, List.pairwise_ofFn]
      intro p q hpq
      rw [walkKey_lt_walkKey]
      exact Or.inr ⟨by rw [Subsingleton.elim (pos p).1 (pos q).1], hpos p q hpq⟩
    · rw [List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hmem x hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨s, hs, hxs⟩ := mem_chordPoints.mp hx
        rw [hD] at hs
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
        rcases Sym2.mem_iff.mp hxs with rfl | rfl <;>
          exact ⟨_, List.mem_ofFn.mpr ⟨_, rfl⟩, rfl⟩
  have hinj : ∀ p q, s(pos (e (c p) 0), pos (e (c p) 1)) = s(pos (e (c q) 0), pos (e (c q) 1)) →
      c p = c q := by
    intro p q hpq
    have hpe : ∀ u v, pos u = pos v → u = v := fun u v huv => by
      rcases lt_trichotomy u v with hlt | heq | hlt
      · exact absurd (congrArg Prod.snd huv).symm (hpos u v hlt).ne
      · exact heq
      · exact absurd (congrArg Prod.snd huv) (hpos v u hlt).ne
    have h0 := (he (c p) (e (c p) 0)).mpr ⟨0, rfl⟩
    rcases Sym2.eq_iff.mp hpq with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      · rw [hpe _ _ h1] at h0
        exact h0.symm.trans ((he (c q) _).mpr ⟨_, rfl⟩)
  let name : Finset (Sym2 (Fin 1 × ℕ)) → ℕ := fun T =>
    if hT : ∃ p, T = {s(pos (e (c p) 0), pos (e (c p) 1))} then c hT.choose else 0
  have hname : ∀ p, name (chordsAt D.chords (pos p)) = c p := fun p => by
    have hT : ∃ p', chordsAt D.chords (pos p) = {s(pos (e (c p') 0), pos (e (c p') 1))} :=
      ⟨p, hchord p⟩
    simp only [name, dif_pos hT]
    exact congrArg Fin.val (hinj _ _ (Finset.singleton_injective
      (hT.choose_spec.symm.trans (hchord p))))
  rw [ChordAlgebra.closure_of_eq_ofWords k ho, StrandChord.Diagram.closureWord,
    lineWord_image_of_sort (walkKey_injective ho).injOn hmem hsort,
    Space.ofWords_firstPlaces k _ name ?_]
  · rw [List.map_ofFn, List.map_ofFn, ← Space.ofWords_of_isCode k hcode]
    exact congrArg (fun f : Fin (2 * n) → ℕ => Space.ofWords k fun _ : Fin 1 => List.ofFn f)
      (funext hname)
  · intro T hT T' hT' hTT
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hT
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hT'
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hy
    rw [hname, hname, Fin.val_inj] at hTT
    rw [hchord, hchord, hTT]

namespace IsPerChordSubstitution

variable {Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
  GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}

include hβ ha in
/-- **Substituting and closing.**  Putting `β` in the place of the chords of a closed series is
putting the insertion of `β` in the place of the chords of the strand and closing it. -/
theorem map_closedOfStrand (hΦ : IsPerChordSubstitution k β Φ) (h : IsChordValue a)
    (x : CompletedChordAlgebra k (Fin 1)) :
    Φ (closedOfStrand k x) = closedOfStrand k (subst h x) := by
  have hdiag : ∀ (D : StrandChord.Diagram (Fin 1)) (N : ℕ),
      component _ N (Φ (closedOfStrand k (ofDiagram k D))) =
        component _ N (closedOfStrand k (subst h (ofDiagram k D))) := by
    intro D N
    obtain ⟨e, hbij, hD⟩ := exists_numbering D
    let E := Equiv.ofBijective _ hbij
    let c : Fin (2 * D.degree) → Fin D.degree := fun p => (E.symm p).1
    have he : ∀ i p, c p = i ↔ ∃ j, e i j = p := fun i p =>
      ⟨fun hc => ⟨(E.symm p).2, by rw [← hc]; exact E.apply_symm_apply p⟩,
        fun ⟨j, hj⟩ => by rw [← hj]; exact congrArg Prod.fst (E.symm_apply_apply (i, j))⟩
    let pos : Fin (2 * D.degree) → Fin 1 × ℕ := fun p => (0, 2 * D.degree - 1 - (p : ℕ))
    have hpos : ∀ p q, p < q → (pos q).2 < (pos p).2 := fun p q hpq => by
      have := q.2
      show 2 * D.degree - 1 - (q : ℕ) < 2 * D.degree - 1 - (p : ℕ)
      omega
    have hinj : Function.Injective pos := fun p q hpq => Fin.ext (by
      have := congrArg Prod.snd hpq
      have := p.2
      have := q.2
      simp only [pos] at *
      omega)
    obtain ⟨hcode, hclo⟩ := closure_eq_of_numbering (k := k) he hpos (D := D) hD
    rw [hΦ.2 _ c hcode _ ?_ ?_ N, component_closedOfStrand, subst_ofDiagram, hD,
      substRaw_numbered h (fun i => ⇑(e i)) hbij hinj,
      ofChordSpace_closure_glue_eq_substitutedChords hβ ha e he N hpos]
    · rw [component_closedOfStrand, component_ofDiagram, if_pos rfl, hclo]
    · intro d hd
      rw [component_closedOfStrand, component_ofDiagram, if_neg hd, map_zero, map_zero]
  have hfil : ∀ {d : ℕ} {y : CompletedChordAlgebra k (Fin 1)},
      y ∈ GradedCompletion.degreeGE _ d → closedOfStrand k y ∈ GradedCompletion.degreeGE _ d :=
    fun {d y} hy => mem_degreeGE.mpr fun m hm => by
      rw [component_closedOfStrand, mem_degreeGE.mp hy m hm, map_zero, map_zero]
  refine GradedCompletion.ext fun N => ?_
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ Submodule.span k (Set.range (ofDiagram k (ι := Fin 1))),
      x - z ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart k (Fin 1)) (N + 1) := by
    refine ⟨∑ d ∈ Finset.range (N + 1), ofHomogeneous _ d ⟨component _ d x, component_mem d x⟩,
      Submodule.sum_mem _ fun d _ => ?_, mem_degreeGE.mpr fun m hm => ?_⟩
    · suffices key : ∀ y (hy : y ∈ ChordAlgebra.degreePart k (Fin 1) d),
          ofHomogeneous (ChordAlgebra.degreePart k (Fin 1)) d ⟨y, hy⟩ ∈
            Submodule.span k (Set.range (ofDiagram k (ι := Fin 1))) from key _ _
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨D, hD, rfl⟩ := hy
        refine Submodule.subset_span ⟨D, ?_⟩
        subst hD
        rfl
      | zero => exact (map_zero (ofHomogeneous (ChordAlgebra.degreePart k (Fin 1)) d)).symm ▸
          Submodule.zero_mem _
      | add u v hu hv ihu ihv =>
        rw [show (⟨u + v, _⟩ : ChordAlgebra.degreePart k (Fin 1) d) = ⟨u, hu⟩ + ⟨v, hv⟩ from rfl,
          map_add]
        exact Submodule.add_mem _ ihu ihv
      | smul r u hu ihu =>
        rw [show (⟨r • u, _⟩ : ChordAlgebra.degreePart k (Fin 1) d) = r • ⟨u, hu⟩ from rfl,
          map_smul]
        exact Submodule.smul_mem _ r ihu
    · rw [map_sub, map_sum, Finset.sum_eq_single m (fun d _ hd => by
          rw [component_ofHomogeneous, if_neg hd.symm])
        (fun h' => absurd (Finset.mem_range.mpr hm) h'), component_ofHomogeneous_self, sub_self]
  have e1 := mem_degreeGE.mp (hΦ.1 _ _ (hfil hzx)) N N.lt_succ_self
  have e2 := mem_degreeGE.mp (hfil (subst_mem_degreeGE h hzx)) N N.lt_succ_self
  rw [map_sub, map_sub_completion, component_sub_completion, sub_eq_zero] at e1
  rw [map_sub, map_sub, component_sub_completion, sub_eq_zero] at e2
  rw [e1, e2]
  clear e1 e2 hzx
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨D, rfl⟩ := hz; exact hdiag D N
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, hu, hv]
  | smul r u _ hu => simp only [map_smul, hu]

end IsPerChordSubstitution

end Jacobi

end
