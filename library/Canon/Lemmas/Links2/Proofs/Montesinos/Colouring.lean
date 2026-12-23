/-
Colourings of codes by involutions as colourings by symmetric quandles.
-/
import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Montesinos.Colouring
import Canon.Published2.InvolutionColouring.Class
import Canon.Published2.SymmetricQuandle.Map
import Canon.Published2.SymmetricQuandle.Region

/-!
# Colourings by involutions

The proofs colour the codes of unoriented links by the involutions of a group in a class that is
closed under conjugation, and the regions by the elements of the group.  Officially such a class is
a quandle, its colourings are those of a quandle with a good involution, and the regions are
coloured by a set on which the quandle acts, here the group with the multiplication on the right.
The notions agree for all groups and all planar codes, those for regions for the connected ones.

## Main results

* `Published2.Links.Montesinos.involutionClassEquiv`: the classes of involutions.
* `Published2.Links.Montesinos.colouringEquiv`: the colourings.
* `Published2.Links.Montesinos.colouringEquiv_map`: the push-forward along a homomorphism.
* `Published2.Links.Montesinos.isRegion_iff`: the colourings of the regions.
-/

open Quandles Diagram
open _root_.Diagram.PD (ofUnoriented)
open Published2.InvolutionColouring (keiInvolution)

namespace Published2.Links.Montesinos

variable {G H : Type*} [Group G] [Group H]

/-- **Classes of involutions agree**, for all groups: those of the proofs are the unions of
conjugacy classes of elements of order two. -/
def involutionClassEquiv : Canon.InvolutionClass G ≃
    {S : InvolutionColouring.ClassUnion G // ∀ s ∈ S.carrier, orderOf s = 2} where
  toFun M := ⟨⟨M.carrier, fun g x hx => by simpa using M.conj_mem x hx g⁻¹⟩,
    fun x hx => orderOf_eq_prime (by rw [sq, M.mul_self x hx]) (M.ne_one x hx)⟩
  invFun S := ⟨S.1.carrier, fun x hx => by rw [← sq, ← S.2 x hx, pow_orderOf_eq_one],
    fun x hx h => by simpa [h] using S.2 x hx, fun x hx g => by simpa using S.1.conj_mem g⁻¹ x hx⟩

variable (M : Canon.InvolutionClass G) (N : Canon.InvolutionClass H)

/-- The quandle of a class of involutions of the proofs, with the identity as good involution. -/
abbrev good : SymmetricQuandle.GoodInvolution (involutionClassEquiv M).1.carrier :=
  keiInvolution _ ((involutionClassEquiv M).1.isInvolutory (involutionClassEquiv M).2)

variable {M N} {D : Canon.UnorientedDiagram}

/-- The rule of the proofs at a crossing, for the two directions of the under strand. -/
theorem slot_under_inv (C : D.Colouring M) (c : Fin D.numCrossings) :
    C.slot (c, 2) = (C.slot (c, 1))⁻¹ * C.slot (c, 0) * C.slot (c, 1) ∧
      C.slot (c, 0) = (C.slot (c, 3))⁻¹ * C.slot (c, 2) * C.slot (c, 3) := by
  have h₁ : C.slot (c, 1) * C.slot (c, 1) = 1 := M.mul_self _ (C.slot_mem _)
  rw [← C.slot_over c, C.slot_under, M.inv_eq (C.slot_mem _)]
  refine ⟨rfl, ?_⟩
  rw [mul_assoc, mul_assoc, mul_assoc, h₁, mul_one, ← mul_assoc, h₁, one_mul]

variable (h : D.IsPlanar)

/-- **Colourings agree**, for all planar codes: the colours at the edge-ends and of the free circles
are kept. -/
def colouringEquiv : D.Colouring M ≃ SymmetricQuandle.Colouring (ofUnoriented D h) (good M) where
  toFun C :=
    { dart x := ⟨C.slot x, C.slot_mem x⟩
      loop i := ⟨C.circle i, C.circle_mem i⟩
      dart_edge x := Subtype.ext (C.slot_edge x)
      dart_over := by
        rintro ⟨c, i⟩ hi
        have key : ∀ i : ZMod 4, (decide (i = 1 ∨ i = 3) == true) = true → i = 1 ∨ i = 3 := by
          decide
        rcases key i hi with rfl | rfl
        · exact Subtype.ext (C.slot_over c).symm
        · exact Subtype.ext (C.slot_over c)
      dart_under := by
        rintro ⟨c, i⟩ hi
        have key : ∀ i : ZMod 4, (decide (i = 1 ∨ i = 3) == true) = false → i = 0 ∨ i = 2 := by
          decide
        rcases key i hi with rfl | rfl
        exacts [Subtype.ext (slot_under_inv C c).1, Subtype.ext (slot_under_inv C c).2] }
  invFun K :=
    { slot x := (K.dart x).1
      circle i := (K.loop i).1
      slot_mem x := (K.dart x).2
      circle_mem i := (K.loop i).2
      slot_edge x := congrArg Subtype.val (K.dart_edge x)
      slot_over c := (congrArg Subtype.val (K.dart_over (c, 1) rfl)).symm
      slot_under c := (congrArg Subtype.val (K.dart_under (c, 0) rfl)).trans <| by
        change (K.dart (c, 1)).1⁻¹ * (K.dart (c, 0)).1 * (K.dart (c, 1)).1 = _
        rw [M.inv_eq (K.dart (c, 1)).2]
        rfl }

/-- The restriction of a homomorphism of groups to classes of involutions, as a homomorphism of
quandles. -/
def restrict (f : G →* H) (hf : ∀ x ∈ M.carrier, f x ∈ N.carrier) :
    (involutionClassEquiv M).1.carrier →◃ (involutionClassEquiv N).1.carrier where
  toFun x := ⟨f x, hf x x.2⟩
  map_act' {y x} := Subtype.ext (by
    change f (y.1⁻¹ * x.1 * y.1) = (f y)⁻¹ * f x * f y
    simp)

/-- **Push-forwards agree**, for all planar codes and all homomorphisms that carry the involutions
into involutions. -/
theorem colouringEquiv_map (f : G →* H) (hf : ∀ x ∈ M.carrier, f x ∈ N.carrier)
    (C : D.Colouring M) :
    colouringEquiv h (C.map (N := N) f hf) =
      (colouringEquiv h C).map (restrict f hf) fun _ => rfl :=
  rfl

variable (M) in
/-- The action of a class of involutions on the group, by multiplication on the right. -/
def mulAction : SymmetricQuandle.SetAction (good M) G where
  toPerm x := Equiv.mulRight x.1
  map_good x := Equiv.ext fun r => congrArg (r * ·) (M.inv_eq x.2).symm
  map_act x y := Equiv.ext fun r => by
    change r * (y.1⁻¹ * x.1 * y.1) = r * y.1⁻¹ * x.1 * y.1
    simp only [mul_assoc]

/-- **Regions agree**, for all connected planar codes: a function is a colouring of the regions in
the sense of the proofs exactly when its values are the colours of an official one.  Of the two
edge-ends beside a corner, in counterclockwise order, the proofs name the corner by the first one
and the official notion by the second one. -/
theorem isRegion_iff (hD : (ofUnoriented D h).IsConnected) (C : D.Colouring M)
    (R : Fin D.numCrossings × Fin 4 → G) :
    C.IsRegion R ↔ ∃ r : SymmetricQuandle.RegionColouring hD (colouringEquiv h C) (mulAction M),
      ∀ x, r.corner x = R (D.prevSlot x) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have k₁ x : R (D.prevSlot (D.turn (D.edge x))) = R (D.prevSlot x) := by
      rw [D.prevSlot_turn, h₂]
    have k₂ x : R (D.prevSlot (D.edge x)) = R (D.prevSlot x) * C.slot x := by
      rw [← h₂, D.edge_edge, h₁]
    exact ⟨⟨fun x => R (D.prevSlot x), fun _ => 1, k₁, k₂⟩, fun _ => rfl⟩
  · rintro ⟨r, hr⟩
    have h₂ x : R (D.edge x) = R (D.prevSlot x) := by
      have e := r.corner_next x
      rw [hr x] at e
      rw [← e, ← D.prevSlot_turn (D.edge x)]
      exact (hr _).symm
    refine ⟨fun x => ?_, h₂⟩
    have e := r.corner_edge x
    rw [hr x] at e
    rw [← D.edge_edge x, h₂ (D.edge x), D.edge_edge]
    exact (hr (D.edge x)).symm.trans e

end Published2.Links.Montesinos
