/-
A closed diagram with a box on every arc and with one on every component.
-/
import Canon.BarNatan.LinkCode
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.FurtherTheory.ColouredLink.CutCableGrids
import Canon.Lemmas.FurtherTheory.ColouredLink.KeptBoxes

/-!
# Closed diagrams

The cable of a tangle diagram carries a box on every arc.  When the diagram has no ends, it is a
link diagram, and one box on every component is enough, at any arc: following a strand back from a
box one comes to the box at the cut of its component, and every box on the way is absorbed by the
one before it.

## Main definitions

* `FurtherTheory.ColouredLink.prevPlace`: one step back along a strand.

## Main results

* `FurtherTheory.ColouredLink.exists_iterate_prevPlace`: the steps lead to the cut.
* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_boxedBracketAlong`: the two complexes.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan BarNatan.ArcDiagram CategoryTheory Diagram Diagram.PD

section Strand

variable {P : PD} (o : P.Orientation) (cut : P.CutPoints o)

/-- The places for boxes: a strand leaving a crossing, or a closed curve without crossings. -/
abbrev BoxPlace : Type := {d : P.Dart // o.out d = true} ⊕ Fin P.loops

/-- The place before a place on the strand. -/
def prevPlace : BoxPlace o → BoxPlace o :=
  Sum.map (fun d => ⟨P.edge (P.opp d.1), by rw [o.out_edge, o.out_opp, d.2]; rfl⟩) id

/-- The place of the cut on a component. -/
def cutPlace : P.Component → BoxPlace o :=
  Sum.map (fun q => ⟨cut.dart q, cut.out_dart q⟩) id

/-- Different components are cut at different places. -/
theorem cutPlace_injective : Function.Injective (cutPlace o cut) :=
  Sum.map_injective.2 ⟨fun q q' h => (cut.mk_dart q).symm.trans
    ((congrArg (Quotient.mk _) (congrArg Subtype.val h)).trans (cut.mk_dart q')),
      Function.injective_id⟩

/-- Steps along a strand are undone by steps back. -/
theorem iterate_prevPlace (n : ℕ) : ∀ (d d' : P.Dart) (hd : o.out d = true)
    (hd' : o.out d' = true), P.strandStep^[n] d = d' →
      (prevPlace o)^[n] (Sum.inl ⟨d', hd'⟩) = Sum.inl ⟨d, hd⟩ := by
  induction n with
  | zero =>
    rintro d _ hd hd' rfl
    rfl
  | succ n ih =>
    intro d d' hd hd' h
    rw [Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply]
    exact ih _ _ hd _ ((P.edge_opp_strandStep _).symm.trans (congrArg (P.edge ∘ P.opp) h))

/-- **Following a strand back** one comes to the cut of its component. -/
theorem exists_iterate_prevPlace (j : BoxPlace o) :
    ∃ n i, (prevPlace o)^[n] j = cutPlace o cut i := by
  rcases j with ⟨d, hd⟩ | l
  · have hc : P.componentOf (cut.dart (Quotient.mk _ d)) = P.componentOf d :=
      congrArg Sum.inl (cut.mk_dart _)
    have hpow : ∀ n x, ((P.oppPerm * P.edgePerm) ^ n) x = P.strandStep^[n] x := fun n x => by
      rw [← Equiv.Perm.iterate_eq_pow]
      rfl
    have ho := cut.out_dart (Quotient.mk _ d)
    rcases (P.componentOf_eq_iff_sameCycle _ _).1 hc with h | h <;>
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq <;> rw [hpow] at hn
    · exact ⟨n, Sum.inl (Quotient.mk _ d), iterate_prevPlace o n _ d ho hd hn⟩
    · have h' := out_iterate_strandStep o (cut.dart (Quotient.mk _ d)) n
      rw [hn, o.out_edge, hd, ho] at h'
      exact absurd h' Bool.false_ne_true
  · exact ⟨0, Sum.inr l, rfl⟩

end Strand

noncomputable section

open OrientedTangleDiagram

variable (T : OrientedTangleDiagram [])

/-- The darts of the link diagram, as the marked points of the tangle diagram. -/
def dartEquiv : (toPD T).Dart ≃ Fin (([] : List Bool).length + T.numCrossings * 4) where
  toFun d := TangleDiagram.pointEquiv _ _ (dartEnd d)
  invFun i := dartOf ((TangleDiagram.pointEquiv _ _).symm i)
  left_inv _ := congrArg dartOf (Equiv.symm_apply_apply _ _)
  right_inv _ := (congrArg _ (inr_dartOf _)).trans (Equiv.apply_symm_apply _ _)

/-- The boxes of the cabled diagram stand at the places. -/
def placeEquiv : BoxPlace (toOrientation T) ≃ T.ArcBox :=
  (Equiv.sumCongr ((dartEquiv T).subtypeEquiv fun d => iff_of_eq (congrArg (· = true)
    (congrArg T.start (Equiv.symm_apply_apply (TangleDiagram.pointEquiv _ _) (dartEnd d)).symm)))
      (Equiv.refl _)).trans toLex

/-- The arc that carries a box. -/
theorem boxArc_placeEquiv (d : {d : (toPD T).Dart // (toOrientation T).out d = true}) :
    T.boxArc (placeEquiv T (Sum.inl d)) = some fun _ => dartEnd d.1 :=
  congrArg some (funext fun _ =>
    Equiv.symm_apply_apply (TangleDiagram.pointEquiv _ _) (dartEnd d.1))

/-- Homotopy equivalent complexes stay so when the points of the disk are renumbered. -/
theorem nonempty_homotopyEquiv_cast {R : Type} [CommRing R] {sh : ComplexShape ℤ} {k k' : ℕ}
    (h : k = k') {K L : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh}
    (e : Nonempty (HomotopyEquiv K L)) : Nonempty (HomotopyEquiv
      (h ▸ K : HomologicalComplex (Mat_ (ShiftedDotted R k')) sh)
      (h ▸ L : HomologicalComplex (Mat_ (ShiftedDotted R k')) sh)) := by
  subst h
  exact e

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} (hc : StepsByOne sh) {m k : ℕ} (hm : 0 < m)
  (e : (toPD T).Component ≃ Fin k) (cut : (toPD T).CutPoints (toOrientation T))

/-- **The complex of a closed diagram** with a box on every arc is that of its link diagram with a
box on every component. -/
theorem nonempty_homotopyEquiv_boxedBracketAlong
    {X : Bool → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
    {hX : ∀ o, boundedAbove (X o)} {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
    {hC : boundedAbove C} (hs : Absorbs hc X hX C hC) {d : ℤ} (hd : sh.Rel 0 d)
    (hXd : ∀ ov, Nonempty (HomotopyEquiv (X ov) ((gridArcs m).aboveComplexOp
      (isDrawable_gridArcs m) hc (fun _ => crossingHole R hd ov)
        fun _ => boundedAbove_crossingHole R hd ov))) :
    Nonempty (HomotopyEquiv
      (Nat.zero_mul m ▸ T.boxedBracketAlong R m X C hc hX hC :
        HomologicalComplex (Mat_ (ShiftedDotted R 0)) sh)
      (cableBoxComplex e (fun _ => m) (fun _ => hm) cut hc hd (fun _ => C) fun _ => hC)) := by
  have hb := T.isParallel_boxArc.isCut
  have hA := T.isRegions.1
  have hpair : ∀ d : (toPD T).Dart, T.arcs.pair (dartEnd d) = dartEnd ((toPD T).edge d) :=
    fun _ => (inr_dartOf _).symm
  have hodd : ∀ c, (toPD T).oddOver c = T.oddOver c := fun c =>
    (show ∀ b, (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b) = b by decide) (T.oddOver c)
  let place : (toPD T).Component → T.ArcBox := fun i => placeEquiv T (cutPlace _ cut i)
  have hplace : Function.Injective place :=
    (placeEquiv T).injective.comp (cutPlace_injective _ cut)
  let S₀ : Finset T.ArcBox := Finset.univ.image place
  have hmem : ∀ i, place i ∈ S₀ := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  -- the steps back along the strands
  let prev : T.ArcBox → T.ArcBox := fun j =>
    placeEquiv T (prevPlace _ ((placeEquiv T).symm j))
  have hstep : ∀ j, placeEquiv T (prevPlace _ j) = prev (placeEquiv T j) := fun j =>
    congrArg (fun j => placeEquiv T (prevPlace _ j)) ((placeEquiv T).symm_apply_apply j).symm
  have hreach : ∀ j, ∃ n, prev^[n] j ∈ S₀ := fun j => by
    obtain ⟨j, rfl⟩ := (placeEquiv T).surjective j
    obtain ⟨n, i, h⟩ := exists_iterate_prevPlace _ cut j
    refine ⟨n, ?_⟩
    rw [← (Function.Semiconj.iterate_right hstep n) j, h]
    exact hmem i
  have hprev : ∀ j ∉ S₀, ∃ f f' c p, T.boxArc j = some f ∧ T.boxArc (prev j) = some f' ∧
      f 0 = Sum.inr ⟨c, p⟩ ∧ T.arcs.pair (f' 0) = Sum.inr ⟨c, (p + 2 : Fin 4)⟩ := fun j hj => by
    obtain ⟨d | l, rfl⟩ := (placeEquiv T).surjective j
    · rw [← hstep]
      refine ⟨_, _, d.1.1, d.1.2, boxArc_placeEquiv T d, boxArc_placeEquiv T _, rfl, ?_⟩
      refine (hpair _).trans (congrArg dartEnd ((toPD T).edge_edge _))
    · exact absurd (hmem (Sum.inr l)) hj
  have hfill : ∀ Ω (hΩ : ∀ i, boundedAbove (Ω i)), Ω = boxFill (fun i => X (T.oddOver i)) C →
      Nonempty ((T.colouredArcs m).aboveComplexOp (T.isDrawable_colouredArcs m) hc Ω hΩ ≅
        keptComplex hc hb hA Finset.univ (fun i => X (T.oddOver i)) (fun i => hX _) C hC) := by
    rintro _ _ rfl
    exact nonempty_keptComplex_univ_iso hc hb hA (T.isDrawable_colouredArcs m)
      (fun i => X (T.oddOver i)) (fun i => hX _) C hC
  obtain ⟨e₁⟩ := hfill (T.colouredHoles R m X C) (T.boundedAbove_colouredHoles R m X C hX hC)
    (funext (by rintro (i | j) <;> rfl))
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_keptComplex_univ hc hb hA hs T.oddOver prev hreach hprev
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_keptComplex hc hb hA S₀ (fun i => hX (T.oddOver i))
    (fun i => boundedAbove_aboveComplexOp (gridArcs m) (isDrawable_gridArcs m) hc
      fun _ => boundedAbove_crossingHole R hd ((toPD T).oddOver i)) hC fun i => by
        rw [hodd i]
        exact hXd (T.oddOver i)
  -- the boxes that are left, numbered like the components
  let kept : (toPD T).Component ≃ {x // x ∈ S₀} := Equiv.ofBijective (fun i => ⟨place i, hmem i⟩)
    ⟨fun i i' h => hplace (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨i, rfl⟩⟩
  have hkept : ∀ x i, e.symm ((kept.symm.trans e) x) = i → x.1 = place i := fun x i h => by
    rw [← h]
    exact congrArg Subtype.val ((kept.apply_symm_apply x).symm.trans
      (congrArg kept (e.symm_apply_apply _).symm))
  obtain ⟨e₄⟩ := nonempty_homotopyEquiv_cableBoxComplex e hm cut (kept.symm.trans e) hpair
    (fun x q h => (congrArg T.boxArc (hkept x _ h)).trans (boxArc_placeEquiv T _))
    (fun x l h => congrArg T.boxArc (hkept x _ h)) hc (isCut_kept hb S₀)
    (isDrawable_cable _ (isDrawable_keptArcs hb hA S₀)) hd C hC
  obtain ⟨e₅⟩ := nonempty_homotopyEquiv_cast (Nat.zero_mul m)
    (K := T.boxedBracketAlong R m X C hc hX hC)
    ⟨((HomotopyEquiv.ofIso e₁).trans e₂).trans e₃⟩
  exact ⟨e₅.trans e₄.symm⟩

end

end ColouredLink

end FurtherTheory
