import Canon.Lemmas.Jacobi.BasedSpace
import Canon.Lemmas.Jacobi.SupportSlide

/-!
# Closing intervals of the skeleton

Attaching the two endpoints of some intervals of the skeleton turns them into circles. A diagram
based on the skeleton and a set of labels is then a diagram based on the new skeleton, and
identified diagrams stay identified, since lists that are equal are equal up to rotation. This
gives a linear map between the spaces of diagrams, which sends a diagram to itself and is onto.

When there are no labels and the other components of the skeleton are circles, the map that
closes the last interval is an isomorphism. Its inverse cuts the circle: the first univalent
vertex on the interval can be moved to the end without changing the class, so that the class
does not depend on the place of the cut.

## Main definitions

* `Jacobi.BasedSpace.closing`: the map that closes intervals of the skeleton.
* `Jacobi.SupportSpace.cut`: the map that cuts the circle closing the last interval.
* `Jacobi.BasedSpace.closingEquiv`: closing the last interval, as a linear equivalence.
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

variable {X Y : Type}

/-- Two diagrams that are identified on a skeleton stay identified when some of its intervals are
closed to circles. -/
theorem BasedIso.of_le {closed closed' : X → Bool} (h : ∀ x, closed x = true → closed' x = true)
    {D E : ListedDiagram (X ⊕ Y)} (hDE : BasedIso closed D E) : BasedIso closed' D E := by
  obtain ⟨f, g, hg, hx, hy⟩ := hDE
  refine ⟨f, g, hg, fun x => ?_, hy⟩
  have h1 := hx x
  by_cases hc : closed x = true
  · rw [if_pos hc] at h1
    rw [if_pos (h x hc)]
    exact h1
  · rw [if_neg hc] at h1
    split_ifs
    · rw [h1]
    · exact h1

end ListedDiagram

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {X : Type} [DecidableEq X]
  {closed : X → Bool}

/-- On an interval whose complement in the support consists of circles, the first univalent
vertex may be moved to the end. -/
theorem of_setSite_rotate_one (F : ListedDiagram X) (s : X) (hs : ∀ t, t ≠ s → closed t = true)
    {l : List F.L} (hp : l.Perm (F.legs s)) :
    of k closed (F.setSite s (l.rotate 1)) = of k closed (F.setSite s l) := by
  rcases l with _ | ⟨a, r⟩
  · rfl
  · have h := of_setSite_slide (k := k) (closed := closed) F s a [] r []
      (by simpa using hp) Set.univ (fun _ _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
      (fun v hv => by simp at hv) (fun t ht v _ _ => ⟨hs t ht, fun _ _ => Set.mem_univ _⟩)
    simpa using h

/-- On an interval whose complement in the support consists of circles, the list of the
univalent vertices may be rotated. -/
theorem of_setSite_rotate_of_closed (F : ListedDiagram X) (s : X)
    (hs : ∀ t, t ≠ s → closed t = true) {l l' : List F.L} (hp : l.Perm (F.legs s))
    (hr : l'.IsRotated l) : of k closed (F.setSite s l') = of k closed (F.setSite s l) := by
  obtain ⟨n, rfl⟩ := hr.symm
  clear hr
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    rw [← List.rotate_rotate, of_setSite_rotate_one F s hs ((List.rotate_perm l n).trans hp), ih]

variable (k closed)

/-- Cutting the circle that closes an interval: when the other components of the support are
circles, the chord diagrams on the support in which the interval is closed are the chord diagrams
on the support itself, and this gives a linear map between the spaces. -/
def cut (s : X) (hs : ∀ t, t ≠ s → closed t = true) :
    SupportSpace k (fun _ : X => true) →ₗ[k] SupportSpace k closed :=
  lift (of k closed)
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := h
      have hp : ((D.legs s).map g).Perm (E.legs s) := (hl s).perm.symm
      have h1 : of k closed E = of k closed (E.setSite s ((D.legs s).map g)) := by
        have := of_setSite_rotate_of_closed (k := k) E s hs hp (hl s)
        rwa [E.setSite_self] at this
      rw [h1]
      refine of_iso ⟨f, g, hg, fun x => ?_⟩
      by_cases hx : x = s
      · subst hx
        rw [E.setSite_legs_self hp]
        split_ifs
        exacts [List.IsRotated.refl _, rfl]
      · rw [E.setSite_legs_of_ne _ hx, if_pos (hs x hx)]
        exact hl x)
    (fun D v _ _ hij => of_swapSlots D v hij) (fun D _ _ hvw hD => of_ihx D hvw hD)
    fun D _ _ _ _ _ hpq hl => of_stu D hpq hl

@[simp]
theorem cut_of (s : X) (hs : ∀ t, t ≠ s → closed t = true) (D : ListedDiagram X) :
    cut k closed s hs (of k (fun _ : X => true) D) = of k closed D :=
  lift_of _ _ _ _ _ D

end SupportSpace

namespace BasedSpace

section closing

variable (k : Type*) [CommRing k] {X : Type} (closed closed' : X → Bool) (Y : Type)

/-- The linear map between the spaces of diagrams given by closing to circles some intervals of
the skeleton: a diagram is sent to itself. -/
def closing (h : ∀ x, closed x = true → closed' x = true) :
    BasedSpace k closed Y →ₗ[k] BasedSpace k closed' Y :=
  lift k closed Y (of k closed' Y) (fun _ _ hDE => of_iso (hDE.of_le h))
    (fun D v _ _ hij => of_swapSlots D v hij) (fun D _ _ hvw hD => of_ihx D hvw hD)
    fun D _ _ _ _ _ hpq hl => of_stu D hpq hl

variable {k closed closed' Y}

@[simp]
theorem closing_of (h : ∀ x, closed x = true → closed' x = true) (D : ListedDiagram (X ⊕ Y)) :
    closing k closed closed' Y h (of k closed Y D) = of k closed' Y D :=
  lift_of _ _ _ _ _ D

/-- Closing intervals of the skeleton is onto: every diagram on the new skeleton is a diagram on
the old one. -/
theorem closing_surjective (h : ∀ x, closed x = true → closed' x = true) :
    Function.Surjective (closing k closed closed' Y h) := by
  intro a
  induction a using induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hof D => exact ⟨of k closed Y D, closing_of h D⟩
  | hadd a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩
  | hsmul r a ha =>
    obtain ⟨a, rfl⟩ := ha
    exact ⟨r • a, map_smul _ _ _⟩

end closing

section closingEquiv

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {X : Type} [DecidableEq X]
  (closed : X → Bool) (Y : Type) [IsEmpty Y]

/-- With no labels, closing an interval of the skeleton whose other components are circles is an
isomorphism of the spaces of diagrams: its inverse cuts the new circle. -/
def closingEquiv (s : X) (hs : ∀ t, t ≠ s → closed t = true) :
    BasedSpace k closed Y ≃ₗ[k] BasedSpace k (fun _ : X => true) Y :=
  LinearEquiv.ofLinearMap (closing k closed (fun _ => true) Y fun _ _ => rfl)
    ((ofSupport k closed Y).comp
      ((SupportSpace.cut k closed s hs).comp (toSupport k (fun _ : X => true) Y)))
    (hom_ext fun D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        toSupport_of D fun y => isEmptyElim y, SupportSpace.cut_of, ofSupport_of,
        ListedDiagram.based_unbased, closing_of])
    (hom_ext fun D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        closing_of, toSupport_of D fun y => isEmptyElim y, SupportSpace.cut_of, ofSupport_of,
        ListedDiagram.based_unbased])

variable {k closed Y}

@[simp]
theorem closingEquiv_of (s : X) (hs : ∀ t, t ≠ s → closed t = true)
    (D : ListedDiagram (X ⊕ Y)) :
    closingEquiv k closed Y s hs (of k closed Y D) = of k (fun _ : X => true) Y D :=
  closing_of (fun _ _ => rfl) D

end closingEquiv

end BasedSpace

end Jacobi
