import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Links3.Proofs.Diagram.CodeCounts
import Canon.Lemmas.Links3.Proofs.Diagram.OrientedMoves
import Canon.Lemmas.Links3.Proofs.Diagram.UnorientedMoves
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Triangle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TriangleSum
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleNormalise

/-!
# Single oriented Reidemeister moves in the two codes of link diagrams

An official code with an orientation is written as a code `Canon.LinkDiagram` by
`Diagram.PD.toLinkDiagram`. Two official codes differ by a single oriented Reidemeister move exactly
when the other codes do; and the moves of the other codes do not depend on the numbering of the
crossings.

## Main results

* `Published3.Links.OrientedMoveCodes.exists_addsOrientedCurl_iff`,
  `exists_addsOrientedBigon_iff`, `exists_flipsOrientedTriangle_iff`: the three moves.
* `Published3.Links.OrientedMoveCodes.isOmega3_iff`: third moves of codes without orientation.
* `Published3.Links.OrientedMoveCodes.isReidemeisterOne_congr`, `isReidemeisterTwo_congr`,
  `isReidemeisterThree_congr`: the numbering is immaterial.
-/

namespace Published3.Links.OrientedMoveCodes

open Diagram Diagram.PD
open Canon (LinkDiagram UnorientedDiagram)

/-! ### The numbering of the crossings -/

section Renumber

variable {D D' E E' : LinkDiagram}

/-- Isomorphic codes are renumberings of one another. -/
theorem exists_eq_renumber (h : D.IsIso E) :
    ∃ (m : ℕ) (σ : Fin D.numCrossings ≃ Fin m), E = D.renumber σ := by
  obtain ⟨⟨n, l, e, h₁, h₂⟩, p, h₃⟩ := E
  obtain ⟨rfl, σ, hp, he⟩ := h
  refine ⟨n, σ, CodeCounts.linkDiagram_ext (Equiv.ext fun x => ?_) (funext fun c => ?_)⟩
  · obtain ⟨y, rfl⟩ : ∃ y, Prod.map σ id y = x :=
      ⟨(σ.symm x.1, x.2), Prod.ext (σ.apply_symm_apply _) rfl⟩
    exact (he y).symm.trans (LinkDiagram.renumber_edge σ y).symm
  · exact (congrArg p (σ.apply_symm_apply c)).symm.trans (hp _)

/-- An erasure stays one when the crossings of both codes are renumbered. -/
theorem isErasure_renumber {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings} {m m' : ℕ} (σ : Fin D.numCrossings ≃ Fin m)
    (τ : Fin D'.numCrossings ≃ Fin m') (h : D.IsErasure S D'.toUnorientedDiagram e) :
    (D.renumber σ).IsErasure (S.map σ.toEmbedding) (D'.renumber τ).toUnorientedDiagram
      fun c => σ (e (τ.symm c)) := by
  have h' := LinkDiagram.isErasure_renumber σ h
  refine ⟨h'.1.comp τ.symm.injective, fun c => Iff.trans ?_ (h'.2.1 c), fun x => ?_,
    (LinkDiagram.numComponents_renumber τ).trans h'.2.2.2⟩
  · exact ⟨fun ⟨y, hy⟩ => ⟨τ.symm y, hy⟩,
      fun ⟨y, hy⟩ => ⟨τ y, (congrArg (σ ∘ e) (τ.symm_apply_apply y)).trans hy⟩⟩
  · have h := h'.2.2.1 (τ.symm x.1, x.2)
    have hx : Prod.map (fun c => σ (e (τ.symm c))) id ((D'.renumber τ).edge x) =
        Prod.map (σ ∘ e) id (D'.edge (τ.symm x.1, x.2)) :=
      Prod.ext (congrArg (σ ∘ e) (τ.symm_apply_apply _)) rfl
    exact hx ▸ h

/-- First moves do not depend on the numbering of the crossings. -/
theorem isReidemeisterOne_congr (h : D.IsIso E) (h' : D'.IsIso E')
    (hm : D.IsReidemeisterOne D') : E.IsReidemeisterOne E' := by
  obtain ⟨m, σ, rfl⟩ := exists_eq_renumber h
  obtain ⟨m', τ, rfl⟩ := exists_eq_renumber h'
  obtain ⟨c, s, e, hk, he, hp⟩ := hm
  refine ⟨σ c, s, fun c => σ (e (τ.symm c)), ?_, ?_, fun x => ?_⟩
  · exact (LinkDiagram.renumber_edge σ (c, s)).trans (congrArg (Prod.map σ id) hk)
  · have hS : ({c} : Finset _).map σ.toEmbedding = {σ c} := Finset.map_singleton _ _
    exact hS ▸ isErasure_renumber σ τ he
  · exact (hp (τ.symm x)).trans (congrArg D.isPositive (σ.symm_apply_apply _)).symm

/-- Second moves do not depend on the numbering of the crossings. -/
theorem isReidemeisterTwo_congr (h : D.IsIso E) (h' : D'.IsIso E')
    (hm : D.IsReidemeisterTwo D') : E.IsReidemeisterTwo E' := by
  obtain ⟨m, σ, rfl⟩ := exists_eq_renumber h
  obtain ⟨m', τ, rfl⟩ := exists_eq_renumber h'
  obtain ⟨c, d, s, t, e, ⟨hcd, h₁, h₂, hst⟩, he, hp⟩ := hm
  refine ⟨σ c, σ d, s, t, fun c => σ (e (τ.symm c)), ⟨σ.injective.ne hcd, ?_, ?_, hst⟩, ?_,
    fun x => ?_⟩
  · exact (LinkDiagram.renumber_edge σ (c, s)).trans (congrArg (Prod.map σ id) h₁)
  · exact (LinkDiagram.renumber_edge σ (c, s + 3)).trans (congrArg (Prod.map σ id) h₂)
  · have hS : ({c, d} : Finset _).map σ.toEmbedding = {σ c, σ d} := by
      rw [Finset.map_insert, Finset.map_singleton]
      rfl
    exact hS ▸ isErasure_renumber σ τ he
  · exact (hp (τ.symm x)).trans (congrArg D.isPositive (σ.symm_apply_apply _)).symm

/-- Third moves do not depend on the numbering of the crossings. -/
theorem isReidemeisterThree_congr (h : D.IsIso E) (h' : D'.IsIso E')
    (hm : D.IsReidemeisterThree D') : E.IsReidemeisterThree E' := by
  obtain ⟨m, σ, rfl⟩ := exists_eq_renumber h
  obtain ⟨m', τ, rfl⟩ := exists_eq_renumber h'
  obtain ⟨hl, a, b, c, s, t, u, e, ⟨hab, hbc, hca, h₁, h₂, h₃, hs, ht⟩, hp, he⟩ := hm
  refine ⟨hl, σ a, σ b, σ c, s, t, u, σ.symm.trans (e.trans τ), ⟨σ.injective.ne hab,
    σ.injective.ne hbc, σ.injective.ne hca, ?_, ?_, ?_, hs, ht⟩, fun x => ?_, fun x => ?_⟩
  · exact (LinkDiagram.renumber_edge σ (a, s)).trans (congrArg (Prod.map σ id) h₁)
  · exact (LinkDiagram.renumber_edge σ (b, t + 1)).trans (congrArg (Prod.map σ id) h₂)
  · exact (LinkDiagram.renumber_edge σ (c, u + 1)).trans (congrArg (Prod.map σ id) h₃)
  · exact (congrArg D'.isPositive (τ.symm_apply_apply _)).trans (hp _)
  · obtain ⟨y, rfl⟩ : ∃ y, Prod.map σ id y = x :=
      ⟨(σ.symm x.1, x.2), Prod.ext (σ.apply_symm_apply _) rfl⟩
    have key : ∀ z, Prod.map (σ.symm.trans (e.trans τ)) id
        ((D.renumber σ).triangleSlide (σ a) (σ b) (σ c) s t u (Prod.map σ id z)) =
          Prod.map τ id (Prod.map e id (D.triangleSlide a b c s t u z)) := fun z => by
      have := UnorientedDiagram.triangleSlide_map (D := D.toUnorientedDiagram)
        (D' := (D.renumber σ).toUnorientedDiagram) (f := fun x => σ x) σ.injective a b c s t u z
      refine (congrArg _ this).trans (Prod.ext ?_ rfl)
      exact congrArg (fun c => τ (e c)) (σ.symm_apply_apply _)
    exact (congrArg (fun z => Prod.map (σ.symm.trans (e.trans τ)) id ((D.renumber σ).triangleSlide
      (σ a) (σ b) (σ c) s t u z)) (LinkDiagram.renumber_edge σ y)).trans ((key _).trans
        ((congrArg (Prod.map τ id) (he y)).trans ((LinkDiagram.renumber_edge τ _).symm.trans
          (congrArg (D'.renumber τ).edge (key y).symm))))

/-- The ends at a triangle change places in the same way when the slots at its corners are counted
from the opposite ends. -/
theorem triangleSlide_add_two {a b c : Fin D.numCrossings} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (s t u : Fin 4) :
    D.triangleSlide a b c (s + 2) (t + 2) (u + 2) = D.triangleSlide a b c s t u := by
  have hcomm : ∀ {a b : Fin D.numCrossings} (s t : Fin 4), a ≠ b →
      Equiv.swap (a, s) (b, t) * Equiv.swap (a, s + 2) (b, t + 2) =
        Equiv.swap (a, s + 2) (b, t + 2) * Equiv.swap (a, s) (b, t) := fun {a b} s t h => by
    refine (Equiv.Perm.disjoint_swap_swap ?_).commute.eq
    have hs : ∀ s : Fin 4, s ≠ s + 2 := by decide
    simp [Prod.ext_iff, h, h.symm, hs]
  have h : ∀ s t u : Fin 4, D.triangleSlide a b c s t u =
      Equiv.swap (a, s + 2) (b, t) * Equiv.swap (a, s) (b, t + 2) *
        (Equiv.swap (b, t + 3) (c, u) * Equiv.swap (b, t + 1) (c, u + 2)) *
        (Equiv.swap (c, u + 3) (a, s + 3) * Equiv.swap (c, u + 1) (a, s + 1)) :=
    fun _ _ _ => rfl
  have hk : ∀ s : Fin 4, s + 2 + 2 = s ∧ s + 2 + 1 = s + 3 ∧ s + 2 + 3 = s + 1 ∧
      s + 1 + 2 = s + 3 ∧ s + 3 + 2 = s + 1 := by decide
  have h₁ := hcomm s (t + 2) hab
  have h₂ := hcomm (t + 1) (u + 2) hbc
  have h₃ := hcomm (u + 1) (s + 1) hca
  simp only [hk] at h₁ h₂ h₃
  simp only [h, hk, h₁, h₂, h₃]

/-- A triangle that has been slid can be slid back. -/
theorem isReidemeisterThree_symm (h : D.IsReidemeisterThree D') : D'.IsReidemeisterThree D := by
  obtain ⟨hl, a, b, c, s, t, u, e, ht, hp, he⟩ := h
  refine ⟨hl.symm, e a, e b, e c, s + 2, t + 2, u + 2, e.symm, ht.slide e he, fun x => ?_,
    fun x => ?_⟩
  · exact (hp (e.symm x)).symm.trans (congrArg D'.isPositive (e.apply_symm_apply x))
  · have key : ∀ z, D'.triangleSlide (e a) (e b) (e c) (s + 2) (t + 2) (u + 2) (Prod.map e id z) =
        Prod.map e id (D.triangleSlide a b c s t u z) := fun z => by
      rw [← triangleSlide_add_two ht.1 ht.2.1 ht.2.2.1 s t u]
      exact UnorientedDiagram.triangleSlide_map (D := D.toUnorientedDiagram)
        (D' := D'.toUnorientedDiagram) (f := fun x => e x) e.injective a b c _ _ _ z
    have hτ := UnorientedDiagram.triangleSlide_involutive s t u ht.1 ht.2.1 ht.2.2.1
    have hφ : ∀ z : Fin D.numCrossings × Fin 4, Prod.map e.symm id (Prod.map e id z) = z :=
      fun z => Prod.ext (e.symm_apply_apply _) rfl
    obtain ⟨y, rfl⟩ : ∃ y, Prod.map e id (D.triangleSlide a b c s t u y) = x :=
      ⟨D.triangleSlide a b c s t u (e.symm x.1, x.2), (congrArg (Prod.map e id) (hτ _)).trans
        (Prod.ext (e.apply_symm_apply _) rfl)⟩
    rw [← he, key, key, hτ, hτ, hφ, hφ]

end Renumber

/-! ### The moves of the two codes -/

section Slots

variable {P Q : PD} {o : P.Orientation} {p : Q.Orientation}

/-- The upper strands lie on the odd slots when these are counted from the incoming lower end. -/
theorem isOver_one_add_underInPos (c : P.Crossing) :
    P.isOver (c, 1 + P.underInPos o c) = true :=
  (congrArg (fun i => P.isOver (c, i)) (add_comm _ _)).trans (P.isOver_slotDart o (c, 1))

/-- A map of crossings that keeps the signs carries directions to directions when the slots are
counted from the incoming lower ends. -/
theorem out_relabel {f : P.Crossing → Q.Crossing}
    (hp : ∀ x, P.isPositiveAt o x = Q.isPositiveAt p (f x)) (x : P.Crossing) (i : ZMod 4) :
    p.out (f x, i + (Q.underInPos p (f x) - P.underInPos o x)) = o.out (x, i) := by
  obtain ⟨⟨x', t⟩, ht⟩ := (P.slotDart o).surjective (x, i)
  obtain rfl : x' = x := congrArg Prod.fst ht
  obtain rfl : P.underInPos o x' + (ZMod.finEquiv 4) t = i := congrArg Prod.snd ht
  have h : ((f x', P.underInPos o x' + (ZMod.finEquiv 4) t +
      (Q.underInPos p (f x') - P.underInPos o x')) : Q.Dart) = Q.slotDart p (f x', t) :=
    Prod.ext rfl (by simp only [slotDart, Equiv.coe_fn_mk]; ring)
  refine (congrArg p.out h).trans ((Q.out_slotDart p _).trans (Eq.trans ?_
    (P.out_slotDart o (x', t)).symm))
  rw [hp x']

end Slots

variable {X Y : Σ D : PD, D.Orientation}

/-- **First moves**: an oriented official code is another one with a curl added exactly when the
translated codes differ by taking out a kink. -/
theorem exists_addsOrientedCurl_iff : (∃ ccw first, AddsOrientedCurl ccw first X Y) ↔
    (Y.1.toLinkDiagram Y.2).IsReidemeisterOne (X.1.toLinkDiagram X.2) := by
  refine ⟨fun ⟨_, _, h⟩ => OrientedMoves.isReidemeisterOne_of_addsOrientedCurl h, ?_⟩
  rintro ⟨c, s, e, hk, he, hp⟩
  exact ⟨_, _, Y.1.slotAt (Y.1.underInPos Y.2) (c, s),
    (UnorientedMoves.isKink_slotCode_iff (Y.1.underInPos Y.2) c s).1 hk, rfl, rfl, e, _,
    Erasure.erasesVia_of_isErasure (List.nodup_singleton _) isOver_one_add_underInPos
      isOver_one_add_underInPos he, out_relabel hp⟩

/-- **Second moves**: an oriented official code is another one with one strand pushed over another
exactly when the translated codes differ by taking out a removable bigon. -/
theorem exists_addsOrientedBigon_iff : (∃ parallel first, AddsOrientedBigon parallel first X Y) ↔
    (Y.1.toLinkDiagram Y.2).IsReidemeisterTwo (X.1.toLinkDiagram X.2) := by
  refine ⟨fun ⟨_, _, h⟩ => OrientedMoves.isReidemeisterTwo_of_addsOrientedBigon h, ?_⟩
  rintro ⟨c, d, s, t, e, hb, he, hp⟩
  obtain ⟨s, rfl⟩ : ∃ s', s' + 1 = s := ⟨s - 1, sub_add_cancel s 1⟩
  obtain ⟨hcd, h₁, h₂, hover⟩ :=
    (UnorientedMoves.isBigon_slotCode_iff isOver_one_add_underInPos c d s t).1 hb
  have key : ∀ a b : Y.1.Dart, a.1 ≠ b.1 → Y.1.edge (Y.1.rot a) = b → Y.1.edge (Y.1.rot b) = a →
      Y.1.isOver a = true → Y.1.isOver b = false →
      (Y.1.toLinkDiagram Y.2).IsErasure {a.1, b.1} (X.1.toLinkDiagram X.2).toUnorientedDiagram e →
      ∃ parallel first, AddsOrientedBigon parallel first X Y := by
    intro a b hab h₁ h₂ ha hb he
    have hS : ([a.1, b.1] : List Y.1.Crossing).toFinset = {a.1, b.1} := by simp
    exact ⟨decide (Y.2.out a ≠ Y.2.out b),
      decide (Y.1.sign Y.2 (if Y.2.out a then a.1 else b.1) = 1), a, b, hab, h₁, h₂, ha, hb,
      decide_eq_true_iff, decide_eq_true_iff, e, _,
      Erasure.erasesVia_of_isErasure (cs := [a.1, b.1]) (by simpa using hab)
        isOver_one_add_underInPos isOver_one_add_underInPos (hS ▸ he), out_relabel hp⟩
  cases ha : Y.1.isOver (Y.1.slotAt (Y.1.underInPos Y.2) (c, s))
  · exact key _ _ hcd.symm h₂ h₁ (by simpa [ha] using hover) ha (Finset.pair_comm c d ▸ he)
  · exact key _ _ hcd h₁ h₂ ha (by simpa [ha] using hover) he

/-- **Third moves**: an oriented official code is another one with a strand moved across a crossing
exactly when the translated codes differ by sliding a triangle. -/
theorem exists_flipsOrientedTriangle_iff :
    (∃ tm tb mb, FlipsOrientedTriangle tm tb mb X Y) ↔
      (X.1.toLinkDiagram X.2).IsReidemeisterThree (Y.1.toLinkDiagram Y.2) := by
  refine ⟨fun ⟨_, _, _, h⟩ => OrientedMoves.isReidemeisterThree_of_flipsOrientedTriangle h, ?_⟩
  rintro ⟨hl, a, b, c, s, t, u, e, ht, hp, he⟩
  obtain ⟨s, rfl⟩ : ∃ s', s' + 1 = s := ⟨s - 1, sub_add_cancel s 1⟩
  set ρ := X.1.underInPos X.2
  set ρ' := Y.1.underInPos Y.2
  obtain ⟨hab, hbc, hac, h₁, h₂, h₃, ha, hb⟩ :=
    (UnorientedMoves.isTriangle_slotCode_iff isOver_one_add_underInPos a b c s t u).1 ht
  have hm : ∀ x : Fin X.1.numCrossings × Fin 4, Y.1.slotAt ρ' (Prod.map e id x) =
      (e (X.1.slotAt ρ x).1,
        (X.1.slotAt ρ x).2 + (ρ' (e (X.1.slotAt ρ x).1) - ρ (X.1.slotAt ρ x).1)) :=
    fun x => Prod.ext rfl (by simp [slotAt]; ring)
  have hτ : ∀ x, X.1.slotAt ρ ((X.1.slotCode ρ).triangleSlide a b c (s + 1) t u x) =
      X.1.trianglePerm (X.1.slotAt ρ (b, t)) (X.1.slotAt ρ (c, u)) (X.1.slotAt ρ (a, s))
        (X.1.slotAt ρ x) := fun x => by
    rw [X.1.trianglePerm_rotate hab hbc hac]
    exact UnorientedMoves.slotAt_triangleSlide ρ hab hbc hac s t u x
  refine ⟨decide _, decide _, decide _, X.1.slotAt ρ (b, t), X.1.slotAt ρ (c, u),
    X.1.slotAt ρ (a, s), hbc, hac.symm, hab.symm, h₂, h₃, h₁, hb, ha, decide_eq_true_iff,
    decide_eq_true_iff, decide_eq_true_iff, hl.symm, e, fun x => ρ' (e x) - ρ x, fun x i => ?_,
    fun x i => ?_, out_relabel fun x => (hp x).symm⟩
  · obtain ⟨z, hz⟩ := (X.1.slotAt ρ).surjective (x, i)
    obtain ⟨w, rfl⟩ := ((X.1.slotCode ρ).triangleSlide a b c (s + 1) t u).surjective z
    have hz' := hm ((X.1.slotCode ρ).triangleSlide a b c (s + 1) t u w)
    rw [hz] at hz'
    refine (congrArg Y.1.edge hz').symm.trans ((Y.1.slotAt_edge ρ' _).symm.trans ?_)
    refine (congrArg (Y.1.slotAt ρ') (he w)).symm.trans ((hm _).trans ?_)
    refine congrArg (fun d : X.1.Dart => ((e d.1, d.2 + (ρ' (e d.1) - ρ d.1)) : Y.1.Dart)) ?_
    rw [← hz, hτ, flipEdge, Equiv.symm_apply_apply]
    exact (hτ _).trans (congrArg _ (X.1.slotAt_edge ρ w))
  · obtain ⟨z, hz⟩ := (X.1.slotAt ρ).surjective (x, i)
    have hz' := hm z
    rw [hz] at hz'
    exact (congrArg Y.1.isOver hz').symm.trans ((Erasure.isOver_slotAt isOver_one_add_underInPos
      _).trans ((Erasure.isOver_slotAt isOver_one_add_underInPos z).symm.trans
        (congrArg X.1.isOver hz)))

section Unoriented

variable {P Q : PD}

/-- The translations of two official codes that differ by a third move differ by one, for any
orientation of the first code and some orientation of the second. -/
theorem exists_isReidemeisterThree_of_flipsTriangle (h : P.FlipsTriangle Q) (o : P.Orientation) :
    ∃ p : Q.Orientation, (P.toLinkDiagram o).IsReidemeisterThree (Q.toLinkDiagram p) := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hover, hiso⟩ := flipsTriangle_iff.1 h
  obtain ⟨o', τ, hτ⟩ := exists_isOrientedMove_flipTriangle hab hbc hac h₁ h₂ h₃ hover o
  obtain ⟨e, r, hv⟩ := (iso_iff _ _).1 hiso
  refine ⟨hv.mapOrientation o', isReidemeisterThree_congr (LinkDiagram.isIso_refl _)
    (hv.isIso_toLinkDiagram (hv.mapOrientation_out o')) ((exists_flipsOrientedTriangle_iff
      (X := ⟨P, o⟩) (Y := ⟨P.flipTriangle a b c, o'⟩)).1 ?_)⟩
  have hcurl : ∀ {cs : List P.Crossing} {f : P.Crossing → P.Crossing} {d : P.Crossing}, d ∈ cs →
      Function.Injective f → (∀ b, b ∈ cs ↔ ∀ x, f x ≠ b) → False := fun hd hf h =>
    let ⟨x, hx⟩ := Finite.injective_iff_surjective.1 hf _
    (h _).1 hd x hx
  rcases τ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨d, -, -, -, f, r, hf, -⟩ := hτ
    exact (hcurl List.mem_cons_self hf.2.1 hf.2.2.1).elim
  · obtain ⟨⟨a, b, -, -, -, -, -, -, -, f, r, hf, -⟩, -⟩ := hτ
    exact (hcurl List.mem_cons_self hf.2.1 hf.2.2.1).elim
  · exact ⟨tm, tb, mb, hτ⟩

/-- **Third moves of unoriented codes**: two official codes differ by a third move exactly when
their translations do, for some orientations. -/
theorem isOmega3_iff : P.IsOmega3 Q ↔ ∃ (o : P.Orientation) (p : Q.Orientation),
    (P.toLinkDiagram o).IsReidemeisterThree (Q.toLinkDiagram p) := by
  constructor
  · rintro (h | h)
    · obtain ⟨o⟩ := P.nonempty_orientation
      exact ⟨o, exists_isReidemeisterThree_of_flipsTriangle h o⟩
    · obtain ⟨p⟩ := Q.nonempty_orientation
      obtain ⟨o, h⟩ := exists_isReidemeisterThree_of_flipsTriangle h p
      exact ⟨o, p, isReidemeisterThree_symm h⟩
  · rintro ⟨o, p, h⟩
    exact .inl (UnorientedMoves.flipsTriangle_of_isReidemeisterThree isOver_one_add_underInPos
      isOver_one_add_underInPos h.toUnoriented)

end Unoriented

end Published3.Links.OrientedMoveCodes
