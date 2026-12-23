import Canon.Lemmas.Topology.TetrahedralGluing.Patch

/-!
# Patches without ports

The lemmas on moves of gluings use patches, gluings in which some faces are left to the
surroundings, with isomorphisms and 2–3 moves of their own.  A patch without ports is a gluing of
tetrahedra, and on such patches the two notions are the official ones.

## Main results

* `Published2.Links.GluingPatch.closed`: patches without ports are gluings.
* `Published2.Links.GluingPatch.isIso_iff`: isomorphisms of patches without ports are isomorphisms
  of gluings.
* `Published2.Links.GluingPatch.isTwoThreeMove_iff`: 2–3 moves of patches without ports are 2–3
  moves of gluings.
-/

universe u v w

open Equiv TetrahedralGluing

namespace Published2.Links.GluingPatch

/-- Two patches with the same pairing and the same bijections of labels are one patch. -/
theorem patch_ext {α : Type u} {B : Type v} {P Q : Patch α B} (h : P.partner = Q.partner)
    (h' : P.map = Q.map) : P = Q := by
  obtain ⟨⟨p, m, _, _, _, _⟩, _⟩ := P
  obtain ⟨⟨q, n, _, _, _, _⟩, _⟩ := Q
  obtain rfl : p = q := h
  obtain rfl : m = n := h'
  rfl

variable {α : Type u} {α' : Type w} {B : Type v} [IsEmpty B]

/-- Without ports every face is a face of the patch. -/
theorem inl_sumEmpty (x : α × Fin 4 ⊕ B) : Sum.inl (sumEmpty _ B x) = x :=
  (sumEmpty _ B).symm_apply_apply x

/-- A patch without ports is a gluing of its tetrahedra. -/
def closed : Patch α B ≃ TetrahedralGluing α where
  toFun P :=
    { partner := fun f => sumEmpty _ B (P.partner (.inl f))
      vertexMap := fun f => P.map (.inl f)
      partner_partner := fun f => by
        rw [inl_sumEmpty, P.partner_partner]
        rfl
      partner_ne := fun f h => P.partner_ne (.inl f) ((sumEmpty _ B).injective h)
      vertexMap_self := fun f => by
        have h := P.map_self (.inl f)
        rwa [← inl_sumEmpty (P.partner (.inl f))] at h
      vertexMap_partner := fun f => by rw [inl_sumEmpty, P.map_partner] }
  invFun K :=
    { partner := Sum.elim (fun f => .inl (K.partner f)) isEmptyElim
      map := Sum.elim K.vertexMap isEmptyElim
      partner_partner := Sum.rec (fun f => congrArg Sum.inl (K.partner_partner f)) isEmptyElim
      partner_ne := Sum.rec (fun f h => K.partner_ne f (Sum.inl_injective h)) isEmptyElim
      map_self := Sum.rec K.vertexMap_self isEmptyElim
      map_partner := Sum.rec K.vertexMap_partner isEmptyElim
      isLeft_port := isEmptyElim }
  left_inv P := patch_ext (funext (Sum.rec (fun f => inl_sumEmpty (P.partner (.inl f))) isEmptyElim))
    (funext (Sum.rec (fun _ => rfl) isEmptyElim))
  right_inv _ := rfl

/-- The pairing of a patch without ports is that of its gluing. -/
theorem partner_inl (P : Patch α B) (f : α × Fin 4) :
    P.partner (.inl f) = .inl ((closed P).partner f) := (inl_sumEmpty _).symm

/-- Patches without ports are isomorphic exactly when they are isomorphic as gluings. -/
theorem isIso_iff (P : Patch α B) (Q : Patch α' B) :
    P.IsIso Q ↔ (closed P).IsIso (closed Q) := by
  refine exists_congr fun e => exists_congr fun π => forall_congr' fun f => ?_
  simp only [partner_inl, Sum.elim_inl, Sum.inl.injEq]
  rfl

/-- One patch without ports arises from another by a 2–3 move, with the bookkeeping of that move,
exactly when this holds for their gluings. -/
theorem isMove23_iff (P : Patch (α ⊕ Fin 2) B) (Q : Patch (α ⊕ Fin 3) B) :
    P.IsMove23 Q ↔ IsMove23 (closed P) (closed Q) := by
  simp only [Patch.IsMove23, IsMove23, partner_inl, Patch.moveFace, Sum.inl.injEq]
  rfl

/-- One patch without ports arises from another by a 2–3 move, up to isomorphism, exactly when this
holds for their gluings. -/
theorem isTwoThreeMove_iff {α α' : Type} (P : Patch α B) (Q : Patch α' B) :
    P.IsTwoThreeMove Q ↔ (closed P).IsTwoThreeMove (closed Q) := by
  refine exists_congr fun γ => ?_
  simp only [isMove23_iff, isIso_iff]
  rw [closed.exists_congr_left]
  refine exists_congr fun K => ?_
  rw [closed.exists_congr_left]
  simp

end Published2.Links.GluingPatch
