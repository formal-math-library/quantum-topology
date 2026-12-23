import Canon.FoamCategories.Kirby.TangleWord
import Canon.Lemmas.Links2.Proofs.SlicedTangle.NamedCurves

/-!
# Framed tangles with named closed components

An official framed tangle (`FoamCat.FramedTangle`) is a sliced diagram without coupons in which each
of `r` names is the colour of one closed curve and the arcs have no name. Framed isotopy of such
tangles is isotopy of the sliced diagrams.

## Main definitions

* `Published2.Links.SlicedTangle.framedTangleEquiv`

## Main results

* `Published2.Links.SlicedTangle.isFramedIsotopic_iff`
-/

namespace Published2.Links.SlicedTangle

open Canon (TangleEnd)
open Canon.SlicedTangle (Generator Slice NoCoupon)
open FoamCat
open LayeredIsotopy

variable {r : ℕ}

/-- Diagrams without coupons have no nodes. -/
def noCouponEquiv (κ : Type*) : (Σ s t, NoCoupon κ s t) ≃ PEmpty.{1} where
  toFun p := p.2.2.elim
  invFun p := p.elim
  left_inv p := p.2.2.elim
  right_inv p := p.elim

theorem map_layerSegments (x : Slice (Option (Fin r)) (NoCoupon (Option (Fin r)))) (j : ℕ) :
    (layerSegments (layerEquiv (.refl _) (noCouponEquiv _) x) j).map (Prod.map Prod.fst _root_.id) =
      segments x j := by
  have key : ∀ (a : TangleEnd (Option (Fin r))) (y z : ℕ × ℕ),
      Prod.map Prod.fst _root_.id (Segment.ofUpward a y z) = segment a y z := by
    rintro ⟨k, _ | _⟩ y z <;> rfl
  have hl : ∀ (l : List (TangleEnd (Option (Fin r)))) (y z : ℕ → ℕ × ℕ),
      (l.mapIdx fun i a => Segment.ofUpward a (y i) (z i)).map (Prod.map Prod.fst _root_.id) =
        l.mapIdx fun i a => segment a (y i) (z i) := fun l y z => by
    refine List.ext_getElem? fun i => ?_
    simp [key, Function.comp_def]
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact box.elim
  | _ =>
    simp only [layerSegments, layerEquiv, List.map_append, Equiv.coe_refl, List.map_id]
    refine congrArg₂ _ (congrArg₂ _ (hl _ _ _) ?_) (hl _ _ _)
    simp [pieceEquiv, Diagram.Layered.Piece.cross, Diagram.Layered.Piece.cup,
      Diagram.Layered.Piece.cap, generatorSegments, key]

variable {w : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r))))} {a b : ℕ × ℕ}

theorem map_segmentAt : (segmentAt (w.map (layerEquiv (.refl _) (noCouponEquiv _))) a).map
    (Prod.map Prod.fst _root_.id) = wordSegment w a := by
  rw [segmentAt, wordSegment, List.getElem?_map]
  rcases w[a.1]? with _ | x
  · rfl
  · simp [← map_layerSegments]

theorem follows_iff :
    Follows (w.map (layerEquiv (.refl _) (noCouponEquiv _))) a b ↔ Meets w a b := by
  simp only [Follows, Meets, ← map_segmentAt, Option.map_eq_some_iff]
  constructor
  · rintro ⟨σ, τ, hσ, hτ, h⟩
    exact ⟨_, _, ⟨σ, hσ, rfl⟩, ⟨τ, hτ, rfl⟩, h⟩
  · rintro ⟨_, _, ⟨σ, hσ, rfl⟩, ⟨τ, hτ, rfl⟩, h⟩
    exact ⟨σ, τ, hσ, hτ, h⟩

theorem exists_segmentAt_iff {P : Option (Fin r) → Prop} :
    (∃ σ, segmentAt (w.map (layerEquiv (.refl _) (noCouponEquiv _))) a = some σ ∧ P σ.strand.1) ↔
      ∃ σ, wordSegment w a = some σ ∧ P σ.1 := by
  simp only [← map_segmentAt, Option.map_eq_some_iff]
  constructor
  · rintro ⟨σ, hσ, h⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, h⟩
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, h⟩
    exact ⟨σ, hσ, h⟩

theorem isCycle_iff {k : Option (Fin r)} {l : List (ℕ × ℕ)} :
    IsCycle (w.map (layerEquiv (.refl _) (noCouponEquiv _))) k l ↔ IsClosedCurve w k l := by
  simp only [IsCycle, IsClosedCurve, exists_segmentAt_iff (P := (· = k))]
  rw [show Follows (w.map (layerEquiv (.refl _) (noCouponEquiv _))) = Meets w from
    funext fun a => funext fun b => propext follows_iff]

theorem isCircuit_iff {i : Fin r} {l : List (ℕ × ℕ)} :
    IsCircuit (w.map (layerEquiv (.refl _) (noCouponEquiv _))) i l ↔
      IsClosedCurve w (some i) l ∧ ∀ a σ, wordSegment w a = some σ → σ.1 = some i → a ∈ l := by
  refine and_congr isCycle_iff (forall_congr' fun a => ?_)
  have := exists_segmentAt_iff (w := w) (a := a) (P := (· = some i))
  constructor
  · intro h σ hσ e
    obtain ⟨σ', hσ', e'⟩ := this.2 ⟨σ, hσ, e⟩
    exact h σ' hσ' e'
  · intro h σ hσ e
    obtain ⟨σ', hσ', e'⟩ := this.1 ⟨σ, hσ, e⟩
    exact h σ' hσ' e'

/-- A diagram has named curves when its layers satisfy the two conditions on framed tangles. -/
theorem hasNamedCurves_iff_layers : HasNamedCurves w ↔
    (∀ i, ∃ path, IsCircuit (w.map (layerEquiv (.refl _) (noCouponEquiv _))) i path) ∧
      ∀ path, ¬ IsCycle (w.map (layerEquiv (.refl _) (noCouponEquiv _))) none path := by
  simp only [HasNamedCurves, isCycle_iff, isCircuit_iff]

theorem isPath_iff {s t : List (TangleEnd (Option (Fin r)))} :
    Diagram.Layered.IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim s
      (w.map (layerEquiv (.refl _) (noCouponEquiv _))) t ↔ Canon.SlicedTangle.IsPath s w t := by
  simpa using isPath_map_layerEquiv (φ := .refl (TangleStrand r)) (e := noCouponEquiv _)
    (τ := TangleStrand.reverse) (d := PEmpty.elim) (c := PEmpty.elim) (fun _ => rfl)
    (fun p => p.2.2.elim) (fun p => p.2.2.elim) (s := s) (w := w) (t := t)

/-- **Framed tangles are the sliced diagrams without coupons whose closed curves have names.** -/
def framedTangleEquiv (u v : List Bool) :
    FramedTangle r u v ≃ {D : Canon.SlicedTangle (Option (Fin r)) (NoCoupon (Option (Fin r)))
      (u.map fun b => (none, b)) (v.map fun b => (none, b)) // HasNamedCurves D.slices} where
  toFun T := ⟨⟨T.layers.map (layerEquiv (.refl _) (noCouponEquiv _)).symm,
    isPath_iff.1 (by simpa [Function.comp_def] using T.isPath)⟩,
    hasNamedCurves_iff_layers.2 (by
      simpa [Function.comp_def] using ⟨T.exists_circuit, T.not_isCycle_none⟩)⟩
  invFun D := ⟨D.1.slices.map (layerEquiv (.refl _) (noCouponEquiv _)), isPath_iff.2 D.1.isPath,
    (hasNamedCurves_iff_layers.1 D.2).1, (hasNamedCurves_iff_layers.1 D.2).2⟩
  left_inv T := by
    cases T
    simp [Function.comp_def]
  right_inv D := by
    ext
    simp [Function.comp_def]

/-- The official moves of framed tangles are those of regular isotopy and the framed first move. -/
theorem tangleStep_iff {A A' : List (TangleLayer r)} :
    TangleStep A A' ↔ Replaces (Framed TangleStrand.reverse PEmpty.elim PEmpty.elim) A A' := by
  constructor
  · rintro (⟨B, C, M, M', p, q, h, e⟩ | ⟨B, C, M, M', p, q, h, e⟩)
    · exact ⟨B, C, M, M', p, q, .inl h, e⟩
    · exact ⟨B, C, M, M', p, q, .inr h, e⟩
  · rintro ⟨B, C, M, M', p, q, h | h, e⟩
    · exact .inl ⟨B, C, M, M', p, q, h, e⟩
    · exact .inr ⟨B, C, M, M', p, q, h, e⟩

/-- Isotopy of sliced diagrams by the official moves of framed tangles. -/
theorem equivalent_iff_generated {s t : List (TangleEnd (Option (Fin r)))}
    (D D' : Canon.SlicedTangle (Option (Fin r)) (NoCoupon (Option (Fin r))) s t) :
    Canon.SlicedTangle.Equivalent D D' ↔ Generated TangleStrand.reverse PEmpty.elim PEmpty.elim
      (Framed TangleStrand.reverse PEmpty.elim PEmpty.elim) s t
      (D.slices.map (layerEquiv (.refl _) (noCouponEquiv _)))
      (D'.slices.map (layerEquiv (.refl _) (noCouponEquiv _))) := by
  have h := equivalent_iff (φ := .refl (TangleStrand r)) (e := noCouponEquiv _)
    (τ := TangleStrand.reverse) (d := PEmpty.elim) (c := PEmpty.elim) (fun _ => rfl)
    (fun p => p.2.2.elim) (fun p => p.2.2.elim) D D'
  change _ ↔ Generated _ _ _ _ (s.map _root_.id) (t.map _root_.id) (D.slices.map _)
    (D'.slices.map _) at h
  rwa [List.map_id, List.map_id] at h

/-- A diagram that is equivalent to a framed tangle is one. -/
theorem exists_framedTangle {u v : List Bool} {A : List (TangleLayer r)} (T : FramedTangle r u v)
    (h : Generated TangleStrand.reverse PEmpty.elim PEmpty.elim
      (Framed TangleStrand.reverse PEmpty.elim PEmpty.elim) (u.map fun b => (none, b))
      (v.map fun b => (none, b)) T.layers A) : ∃ T' : FramedTangle r u v, T'.layers = A := by
  obtain ⟨D, rfl⟩ := (framedTangleEquiv u v).symm.surjective T
  obtain ⟨w, rfl⟩ := (layerEquiv (.refl (TangleStrand r)) (noCouponEquiv _)).surjective.list_map A
  let D' : Canon.SlicedTangle (Option (Fin r)) (NoCoupon (Option (Fin r)))
    (u.map fun b => (none, b)) (v.map fun b => (none, b)) := ⟨w, isPath_iff.1 h.2.1⟩
  have hD' := (hasNamedCurves_iff_of_equivalent (by aesop)
    ((equivalent_iff_generated D.1 D').2 h)).1 D.2
  exact ⟨(framedTangleEquiv u v).symm ⟨D', hD'⟩, rfl⟩

/-- **Framed isotopy of framed tangles is isotopy of their sliced diagrams.** -/
theorem isFramedIsotopic_iff {u v : List Bool} (T T' : FramedTangle r u v) :
    T.IsFramedIsotopic T' ↔
      Canon.SlicedTangle.Equivalent (framedTangleEquiv u v T).1 (framedTangleEquiv u v T').1 := by
  have layers : ∀ T : FramedTangle r u v, (framedTangleEquiv u v T).1.slices.map
      (layerEquiv (.refl _) (noCouponEquiv _)) = T.layers := fun T =>
    congrArg FramedTangle.layers ((framedTangleEquiv u v).symm_apply_apply T)
  rw [equivalent_iff_generated, layers, layers]
  constructor
  · intro h
    induction h with
    | rel T T' h => exact .of_replaces (tangleStep_iff.1 h) T.isPath T'.isPath
    | refl T => exact .refl T.isPath
    | symm T T' _ ih => exact ih.symm
    | trans T T' T'' _ _ ih ih' => exact ih.trans ih'
  · rintro ⟨hA, hA', H⟩
    suffices ∀ A A' : {A : List (TangleLayer r) // Diagram.Layered.IsPath TangleStrand.reverse
        PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) A (v.map fun b => (none, b))},
        Relation.EqvGen (fun A A' => Replaces (Framed TangleStrand.reverse PEmpty.elim PEmpty.elim)
          A.1 A'.1) A A' → ∀ T T' : FramedTangle r u v, T.layers = A.1 → T'.layers = A'.1 →
            T.IsFramedIsotopic T' from this _ _ H T T' rfl rfl
    intro A A' H
    induction H with
    | rel A A' h => exact fun T T' e e' => .rel _ _ (tangleStep_iff.2 (by rwa [e, e']))
    | refl A =>
      rintro ⟨A, _, _, _⟩ ⟨A', _, _, _⟩ e e'
      obtain rfl : A = A' := e.trans e'.symm
      exact .refl _
    | symm A A' _ ih => exact fun T T' e e' => .symm _ _ (ih T' T e' e)
    | trans A A' A'' h _ ih ih' =>
      intro T T'' e e'
      obtain rfl : A = ⟨T.layers, T.isPath⟩ := Subtype.ext e.symm
      obtain ⟨T', e''⟩ := exists_framedTangle T ⟨T.isPath, A'.2, h⟩
      exact .trans _ T' _ (ih T T' e e'') (ih' T' T'' e'' e')

end Published2.Links.SlicedTangle
