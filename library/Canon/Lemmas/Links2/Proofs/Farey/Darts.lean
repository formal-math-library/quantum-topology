/-
The darts of a triangulation of the Farey model.
-/
import Canon.Lemmas.Links2.Farey.Reverse
import Canon.Lemmas.Links2.Proofs.Farey.Flip

/-!
# The combinatorial map of a triangulation of the Farey model

The proofs triangulate surfaces by chords between the cusps of the Farey tessellation, one set of
chords for each component of the surface, kept by a group of words (`Canon.Farey.Triangulation`).
The sides of the triangles downstairs, the darts, are orbits of directed chords.  The official darts
come from a labelling of the pairs of cusps, of which the labelled ones are the edges.  With the
chords labelled by the edges below them, both kinds of darts agree, and so do the steps round the
triangles, the reversal and the faces.  This holds for all triangulations of the model.

## Main definitions

* `Published2.Links.Farey.label P i`: the labelling of the chords of the component `i`.
* `Published2.Links.Farey.dartEquiv`, `Published2.Links.Farey.orbitEquiv`: the darts agree, upstairs
  and downstairs.

## Main results

* `Published2.Links.Farey.next_dartEquiv`, `Published2.Links.Farey.next_orbitEquiv`: the steps round
  the triangles agree, upstairs and downstairs.
* `Published2.Links.Farey.rev_orbitEquiv`: the reversals agree.
* `Published2.Links.Farey.faceSetoid_iff`: the faces agree.
-/

open Canon (FareyCusp ModularWord)
open Canon.Farey (Triangulation)
open Published2.Farey (Dart dartSetoid faceNext reverse)

namespace Published2.Links.Farey

variable {I : Type*} {G : I → Subgroup ModularWord} (P : Triangulation G) {i : I} {a b : FareyCusp}

open Classical in
/-- The labelling of the pairs of cusps for one component of a triangulation of the model: a chord
of the component has the edge below it as its label, and other pairs have none. -/
noncomputable def label (i : I) : Sym2 FareyCusp → Option P.Edge :=
  Sym2.lift ⟨fun a b => if h : P.chord i a b then some (P.edgeAt ⟨i, a, b, h⟩) else none,
    fun a b => by
      by_cases h : P.chord i a b
      · refine (dif_pos h).trans (Eq.trans ?_ (dif_pos (P.symm _ _ _ h)).symm)
        exact congrArg some (Triangulation.edgeAt_eq_iff.2
          ⟨rfl, 1, one_mem _, .inr ⟨one_smul _ _, one_smul _ _⟩⟩)
      · have h' : ¬ P.chord i b a := fun h' => h (P.symm _ _ _ h')
        simp only [dif_neg h, dif_neg h']⟩

variable {P}

/-- The label of a chord. -/
theorem label_of_chord (h : P.chord i a b) : label P i s(a, b) = some (P.edgeAt ⟨i, a, b, h⟩) :=
  dif_pos h

/-- Other pairs have no label. -/
theorem label_of_not_chord (h : ¬ P.chord i a b) : label P i s(a, b) = none :=
  dif_neg h

/-- The labelled pairs are the chords. -/
theorem isSome_label : (label P i s(a, b)).isSome ↔ P.chord i a b := by
  by_cases h : P.chord i a b
  · simp [label_of_chord h, h]
  · simp [label_of_not_chord h, h]

/-- Chords that the group of the component carries to each other have the same label. -/
theorem label_map_smul (g : G i) (s : Sym2 FareyCusp) :
    label P i (s.map fun x => g • x) = label P i s := by
  induction s using Sym2.ind with
  | _ a b =>
    by_cases h : P.chord i a b
    · rw [label_of_chord h]
      refine (label_of_chord (P.invariant i g g.2 _ _ h)).trans
        (congrArg some (Triangulation.edgeAt_eq_iff.2 ⟨rfl, g⁻¹, inv_mem g.2,
          .inl ⟨inv_smul_smul g a, inv_smul_smul g b⟩⟩))
    · refine (label_of_not_chord fun h' => h ?_).trans (label_of_not_chord h).symm
      have := P.invariant i _ (inv_mem g.2) _ _ h'
      change P.chord i (g⁻¹ • g • a) (g⁻¹ • g • b) at this
      rwa [inv_smul_smul, inv_smul_smul] at this

/-- The triangles of the labelling are those of the triangulation. -/
theorem isCorner_iff {c : FareyCusp} :
    FareySet.IdealTriangulation.IsCorner (label P i) a b c ↔ P.IsTriangle i a b c :=
  and_congr_right fun _ => and_congr isSome_label (and_congr isSome_label isSome_label)

variable (P)

/-- **The darts upstairs agree**: the directed chords of a triangulation of the model are the
official darts of its components. -/
noncomputable def dartEquiv : (Σ i, Dart (label P i)) ≃ P.Dart where
  toFun d := ⟨d.1, d.2.source, d.2.target, isSome_label.1 d.2.isCorner.2.1⟩
  invFun x := ⟨x.idx, x.src, x.dst, x.apex, isCorner_iff.2 x.isTriangle⟩
  left_inv := fun ⟨i, d⟩ => congrArg (Sigma.mk i) (Dart.ext rfl rfl
    ((Triangulation.Dart.isTriangle _).apex_unique (isCorner_iff.1 d.isCorner)))
  right_inv _ := rfl

/-- **The steps round a triangle upstairs agree.** -/
theorem next_dartEquiv (i : I) (d : Dart (label P i)) :
    (dartEquiv P ⟨i, d⟩).next = dartEquiv P ⟨i, Dart.next (label P i) d⟩ := by
  have h : (dartEquiv P ⟨i, d⟩).apex = d.apex :=
    (Triangulation.Dart.isTriangle _).apex_unique (isCorner_iff.1 d.isCorner)
  simp only [Triangulation.Dart.next, h]
  rfl

/-- The orbit of the directed chord below which an official dart lies. -/
noncomputable def orbit (d : Σ i, Quotient (dartSetoid (G i) (label P i))) : P.DartOrbit :=
  Quotient.lift (fun x => P.mkDart (dartEquiv P ⟨d.1, x⟩)) (by
    rintro x y ⟨g, h⟩
    exact Triangulation.mkDart_eq_iff.2
      ⟨rfl, g, g.2, congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩) d.2

/-- **The darts downstairs agree**: the orbits of the directed chords of a triangulation of the
model are the official darts of the quotients of its components. -/
noncomputable def orbitEquiv : (Σ i, Quotient (dartSetoid (G i) (label P i))) ≃ P.DartOrbit :=
  Equiv.ofBijective (orbit P) <| by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      induction x using Quotient.ind with | _ x
      induction y using Quotient.ind with | _ y
      obtain ⟨h0, g, hg, h1, h2⟩ := Triangulation.mkDart_eq_iff.1 h
      obtain rfl : i = j := h0
      have h3 := (isCorner_iff.1 x.isCorner).smul hg
      refine congrArg (Sigma.mk i) (Quotient.sound ⟨⟨g, hg⟩, Prod.ext h1 (Prod.ext h2 ?_)⟩)
      have h4 := isCorner_iff.1 y.isCorner
      change g • x.source = y.source at h1
      change g • x.target = y.target at h2
      rw [h1, h2] at h3
      exact h3.apex_unique h4
    · intro o
      induction o using Quotient.ind with
      | _ x => exact ⟨⟨x.idx, Quotient.mk _ ((dartEquiv P).symm x).2⟩, rfl⟩

/-- **The steps round a triangle downstairs agree.** -/
theorem next_orbitEquiv (i : I) (d : Quotient (dartSetoid (G i) (label P i))) :
    Triangulation.next (orbitEquiv P ⟨i, d⟩) =
      orbitEquiv P ⟨i, faceNext (G i) (label P i) d⟩ := by
  induction d using Quotient.ind with
  | _ x => exact congrArg P.mkDart (next_dartEquiv P i x)

/-- **The reversals agree.** -/
theorem rev_orbitEquiv (i : I) (d : Quotient (dartSetoid (G i) (label P i))) :
    Triangulation.rev (orbitEquiv P ⟨i, d⟩) = orbitEquiv P ⟨i, reverse (G i) (label P i) d⟩ := by
  induction d using Quotient.ind with
  | _ x =>
    let y : Dart (label P i) := ((dartEquiv P).symm (dartEquiv P ⟨i, x⟩).rev).2
    have h : reverse (G i) (label P i) (Quotient.mk _ x) = Quotient.mk _ y :=
      Published2.Farey.reverse_mk label_map_smul
        (fun g _ _ _ => (ModularWord.sbtw_smul (g : ModularWord)).2) (fun s t => by
          induction s using Sym2.ind with | _ a b
          induction t using Sym2.ind with | _ c d
          rw [isSome_label, isSome_label, crosses_iff]
          exact P.noncrossing i a b c d) rfl rfl
    rw [h]
    rfl

/-- Repeated steps round a triangle agree. -/
theorem iterate_next_orbitEquiv (i : I) (d : Quotient (dartSetoid (G i) (label P i))) (n : ℕ) :
    Triangulation.next^[n] (orbitEquiv P ⟨i, d⟩) =
      orbitEquiv P ⟨i, (faceNext (G i) (label P i) ^ n) d⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, next_orbitEquiv, pow_succ']; rfl

/-- **The faces agree**: two darts belong to the same face of the triangulation exactly when they
are official darts of one component on the same official face. -/
theorem faceSetoid_iff (x y : Σ i, Quotient (dartSetoid (G i) (label P i))) :
    P.faceSetoid (orbitEquiv P x) (orbitEquiv P y) ↔ ∃ i d e, x = ⟨i, d⟩ ∧ y = ⟨i, e⟩ ∧
      Published2.Farey.faceSetoid (G i) (label P i) d e := by
  constructor
  · rintro ⟨n, hn⟩
    rw [iterate_next_orbitEquiv, EmbeddingLike.apply_eq_iff_eq] at hn
    exact ⟨x.1, x.2, _, rfl, hn.symm, n, rfl⟩
  · rintro ⟨i, d, e, rfl, rfl, n, rfl⟩
    have h3 : faceNext (G i) (label P i) ^ (3 : ℤ) = 1 := Equiv.ext fun d => by
      have h := iterate_next_orbitEquiv P i d 3
      rw [show Triangulation.next^[3] (orbitEquiv P ⟨i, d⟩) = _ from Triangulation.next_next_next _,
        EmbeddingLike.apply_eq_iff_eq] at h
      exact (sigma_mk_injective h).symm
    refine ⟨⟨(n % 3).toNat, by omega⟩, ?_⟩
    rw [iterate_next_orbitEquiv, zpow_eq_zpow_emod n h3, ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg n three_ne_zero)]

end Published2.Links.Farey
