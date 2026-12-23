/-
Subgroups of the fundamental group which come from a map and an arc.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Peripheral homomorphisms

A continuous map `f : S → M`, a point `s` of `S` and an arc from the base point `a` of `M` to
`f s` give a homomorphism of the fundamental group of `S` at `s` to that of `M` at `a`: the image
of a loop is preceded by the arc and followed by its reverse.  For the boundary of a manifold,
with one point and one arc for each component, these are the peripheral homomorphisms.  Another
arc gives a conjugate homomorphism, and every conjugate is that of an arc.

At the end two groups inside a third one are compared, with families of peripheral homomorphisms
which are conjugate there: when both are the same subgroup and the conjugating elements lie in
it, an isomorphism carries one family to the other after a change of arcs.

## Main definitions

* `UniversalPairing.peripheral`: the peripheral homomorphism of an arc.

## Main results

* `UniversalPairing.exists_peripheral_eq_conj`: every conjugate is that of another arc.
* `UniversalPairing.peripheral_eq_conj`: two arcs give conjugate homomorphisms.
* `UniversalPairing.exists_mulEquiv_of_range_eq`: the comparison of two groups in a third one.
* `UniversalPairing.exists_mulEquiv_peripheral`: the same for spaces.
-/

open CategoryTheory Function

noncomputable section

namespace UniversalPairing

section Arc

variable {S M N : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace N]

/-- The homomorphism of fundamental groups given by a map and an arc from the base point to
the image of a point: the image of a loop is conjugated by the arc. -/
def peripheral (f : C(S, M)) {a : M} {s : S} (g : Path a (f s)) :
    FundamentalGroup S s →* FundamentalGroup M a :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath g).symm.toMonoidHom.comp
    (FundamentalGroup.map f s)

variable (f : C(S, M)) {a : M} {s : S}

/-- The value on a loop: along the arc, around the image of the loop, and back. -/
theorem peripheral_apply (g : Path a (f s)) (c : FundamentalGroup S s) :
    peripheral f g c = FundamentalGroup.fromArrow (FundamentalGroupoid.fromPath (.mk g) ≫
      (FundamentalGroup.map f s c).toArrow ≫ inv (FundamentalGroupoid.fromPath (.mk g))) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- The peripheral homomorphism of an arc is injective exactly when the map is injective on
fundamental groups. -/
theorem peripheral_injective_iff (g : Path a (f s)) :
    Injective (peripheral f g) ↔ Injective (FundamentalGroup.map f s) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath g).symm.injective.of_comp_iff _

/-- **The peripheral homomorphisms of two arcs are conjugate**, by the loop along the first and
back along the second. -/
theorem peripheral_eq_conj (g g' : Path a (f s)) (c : FundamentalGroup S s) :
    peripheral f g' c = FundamentalGroup.fromPath (.mk (g.trans g'.symm)) * peripheral f g c *
      (FundamentalGroup.fromPath (.mk (g.trans g'.symm)))⁻¹ := by
  set u : FundamentalGroupoid.mk a ⟶ .mk (f s) := FundamentalGroupoid.fromPath (.mk g)
  set v : FundamentalGroupoid.mk a ⟶ .mk (f s) := FundamentalGroupoid.fromPath (.mk g')
  have h : FundamentalGroup.fromPath (.mk (g.trans g'.symm)) = u ≫ Groupoid.inv v := rfl
  rw [peripheral_apply, peripheral_apply, h]
  change v ≫ _ ≫ inv v = Groupoid.inv (u ≫ Groupoid.inv v) ≫ (u ≫ _ ≫ inv u) ≫
    u ≫ Groupoid.inv v
  simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, Category.assoc,
    IsIso.inv_hom_id_assoc]

/-- **Every conjugate of a peripheral homomorphism is that of another arc.** -/
theorem exists_peripheral_eq_conj (g : Path a (f s)) (q : FundamentalGroup M a) :
    ∃ g' : Path a (f s), ∀ c, peripheral f g' c = q * peripheral f g c * q⁻¹ := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective q.toPath
  refine ⟨p.symm.trans g, fun c => ?_⟩
  have hq : FundamentalGroup.fromPath (.mk (g.trans (p.symm.trans g).symm)) = q := by
    rw [← show FundamentalGroup.fromPath (.mk p) = q from hp]
    set u : FundamentalGroupoid.mk a ⟶ .mk (f s) := FundamentalGroupoid.fromPath (.mk g)
    set v : FundamentalGroupoid.mk a ⟶ .mk a := FundamentalGroupoid.fromPath (.mk p)
    change u ≫ Groupoid.inv (Groupoid.inv v ≫ u) = v
    simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, IsIso.hom_inv_id_assoc]
  rw [peripheral_eq_conj f g, hq]

/-- Continuous maps carry peripheral homomorphisms to peripheral homomorphisms. -/
theorem map_peripheral (h : C(M, N)) (g : Path a (f s)) (c : FundamentalGroup S s) :
    FundamentalGroup.map h a (peripheral f g c) =
      peripheral (h.comp f) (s := s) (g.map h.continuous) c := by
  have hc : (FundamentalGroupoid.map h).map (FundamentalGroup.map f s c).toArrow =
      (FundamentalGroup.map (h.comp f) s c).toArrow := Path.Homotopic.Quotient.map_comp.symm
  rw [peripheral_apply]
  refine Eq.trans ?_ (peripheral_apply (h.comp f) (g.map h.continuous) c).symm
  change (FundamentalGroupoid.map h).map (_ ≫ _ ≫ _) = _
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, hc]
  rfl

end Arc

section Comparison

variable {X Y P I : Type*} [Group X] [Group Y] [Group P] {C : I → Type*} [∀ k, Group (C k)]

/-- **Two groups in a third one.**  If two groups embed with the same image, and two families of
homomorphisms to them are conjugate by elements of this image, then an isomorphism carries one
family to conjugates of the other. -/
theorem exists_mulEquiv_of_range_eq (i : X →* P) (j : Y →* P) (hi : Injective i)
    (hj : Injective j) (h : i.range = j.range) (a : ∀ k, C k →* X) (b : ∀ k, C k →* Y)
    (q : I → P) (hq : ∀ k, q k ∈ j.range)
    (hab : ∀ k c, j (b k c) = q k * i (a k c) * (q k)⁻¹) :
    ∃ (e : X ≃* Y) (r : I → Y), (∀ x, j (e x) = i x) ∧
      ∀ k c, e (a k c) = r k * b k c * (r k)⁻¹ := by
  set e : X ≃* Y := (MonoidHom.ofInjective hi).trans
    ((MulEquiv.subgroupCongr h).trans (MonoidHom.ofInjective hj).symm) with he
  have hje : ∀ x, j (e x) = i x := fun x => MonoidHom.apply_ofInjective_symm hj _
  choose r hr using hq
  refine ⟨e, fun k => (r k)⁻¹, hje, fun k c => hj ?_⟩
  simp only [map_mul, map_inv, hje, hr, hab, inv_inv, mul_assoc, inv_mul_cancel,
    inv_mul_cancel_left, mul_one]

/-- **Two spaces with fundamental groups in a third group.**  If both fundamental groups embed
with the same image, and the peripheral homomorphisms are conjugate by elements of this image,
then an isomorphism of the fundamental groups respects the peripheral homomorphisms after a
change of the arcs in the second space. -/
theorem exists_mulEquiv_peripheral {S M N : Type*} [TopologicalSpace S] [TopologicalSpace M]
    [TopologicalSpace N] (f : C(S, M)) (f' : C(S, N)) {a : M} {b : N} {s : I → S}
    (g : ∀ k, Path a (f (s k))) (d : ∀ k, Path b (f' (s k))) (i : FundamentalGroup M a →* P)
    (j : FundamentalGroup N b →* P) (hi : Injective i) (hj : Injective j)
    (h : i.range = j.range) (q : I → P) (hq : ∀ k, q k ∈ j.range)
    (hab : ∀ k c, j (peripheral f' (d k) c) = q k * i (peripheral f (g k) c) * (q k)⁻¹) :
    ∃ (d' : ∀ k, Path b (f' (s k))) (e : FundamentalGroup M a ≃* FundamentalGroup N b),
      ∀ k c, e (peripheral f (g k) c) = peripheral f' (d' k) c := by
  obtain ⟨e, r, -, he⟩ := exists_mulEquiv_of_range_eq i j hi hj h
    (fun k => peripheral f (g k)) (fun k => peripheral f' (d k)) q hq hab
  choose d' hd' using fun k => exists_peripheral_eq_conj f' (d k) (r k)
  exact ⟨d', e, fun k c => (he k c).trans (hd' k c).symm⟩

end Comparison

end UniversalPairing
