import Canon.Lemmas.FurtherTheorems.CylinderLieRing.Existence

/-!
# The graded Lie ring of homology cylinders is the sum of the quotients

A Lie ring with classes is the graded Lie ring of a filtered monoid exactly when it is isomorphic,
as a Lie ring with classes, to the direct sum of the quotients of the filtration.

## Main results

* `FurtherTheorems.isGradedLieRing_iff_exists_lieEquiv`: for a filtered monoid.
* `FurtherTheorems.isCylinderLieRing_iff_exists_lieEquiv`: for the homology cylinders.
-/

namespace FurtherTheorems

open FiniteTypeFoundations.CylinderLie FurtherTheory.HomologyCylinders
open CongruenceFiltration.Aux (unitsMk_eq_iff)

section FilteredMonoid

variable {M : Type*} [Monoid M] {T : CongruenceFiltration M} {r : ℕ → M → M → Prop}
  {L L' : Type*} [LieRing L] [LieRing L'] {cl : ∀ k : ℕ+, {x // r k x 1} → L}
  {cl' : ∀ k : ℕ+, {x // r k x 1} → L'}

namespace IsGradedLieRing

/-- Elements have the same class exactly if they are equivalent in the next degree. -/
theorem eq_iff (hcl : IsGradedLieRing r cl) (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y) (k : ℕ+)
    (x y : {x // r k x 1}) : cl k x = cl k y ↔ r (k + 1) x y := by
  have h1 (k : ℕ+) : r k 1 1 := (h k 1 1).1 ((T.rel k).refl 1)
  have h0 := hcl.1 k ⟨1, h1 k⟩ ⟨1, h1 k⟩ ⟨1, h1 k⟩
  have e := hcl.1 k x ⟨1, h1 k⟩ y
  rw [mul_one] at h0 e
  rwa [add_eq_left.1 (h0.2 (h1 (k + 1))), add_zero] at e

/-- Additive maps that agree on the classes are equal. -/
theorem addHom_ext (hcl : IsGradedLieRing r cl) {B : Type*} [AddCommGroup B] {φ ψ : L →+ B}
    (e : ∀ k x, φ (cl k x) = ψ (cl k x)) : φ = ψ := by
  obtain ⟨A, hA, hint⟩ := hcl.2.1
  have e' : φ.comp (DirectSum.coeAddMonoidHom A) = ψ.comp (DirectSum.coeAddMonoidHom A) :=
    DirectSum.addHom_ext fun k b => by
      obtain ⟨x, hx⟩ := (hA k).le b.2
      simp [← hx, e]
  exact AddMonoidHom.ext fun a => (hint.2 a).elim fun v hv => hv ▸ DFunLike.congr_fun e' v

/-- The classes of one graded Lie ring are carried to those of another by an additive map. -/
theorem exists_addHom (hcl : IsGradedLieRing r cl) (hcl' : IsGradedLieRing r cl')
    (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y) :
    ∃ φ : L →+ L', ∀ k x, φ (cl k x) = cl' k x := by
  obtain ⟨A, hA, hint⟩ := hcl.2.1
  choose s hs using fun (k : ℕ+) (a : A k) => (hA k).le a.2
  have hs' (k : ℕ+) (x : {x // r k x 1}) (a : A k) (e : a.1 = cl k x) : cl' k (s k a) = cl' k x :=
    (hcl'.eq_iff h k _ _).2 ((hcl.eq_iff h k _ _).1 ((hs k a).trans e))
  let f (k : ℕ+) : A k →+ L' := .mk' (fun a => cl' k (s k a)) fun a b =>
    ((hcl'.1 k _ _ _).2 ((hcl.1 k _ _ _).1 (by rw [hs, hs, hs]; rfl))).symm
  refine ⟨(DirectSum.toAddMonoid f).comp
    (AddEquiv.ofBijective (DirectSum.coeAddMonoidHom A) hint).symm.toAddMonoidHom, fun k x => ?_⟩
  let a : A k := ⟨cl k x, (hA k).ge ⟨x, rfl⟩⟩
  have e : (AddEquiv.ofBijective (DirectSum.coeAddMonoidHom A) hint).symm (cl k x) =
      DirectSum.of (fun k => A k) k a :=
    (AddEquiv.symm_apply_eq _).2 (DirectSum.coeAddMonoidHom_of A k a).symm
  exact (congrArg (DirectSum.toAddMonoid f) e).trans
    ((DirectSum.toAddMonoid_of f k a).trans (hs' k x a rfl))

/-- **The relations of a filtration have only one graded Lie ring.** -/
theorem exists_lieEquiv (hcl : IsGradedLieRing r cl) (hcl' : IsGradedLieRing r cl')
    (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y) :
    ∃ e : L ≃ₗ⁅ℤ⁆ L', ∀ k x, e (cl k x) = cl' k x := by
  obtain ⟨φ, hφ⟩ := hcl.exists_addHom hcl' h
  obtain ⟨ψ, hψ⟩ := hcl'.exists_addHom hcl h
  have h₁ : ψ.comp φ = .id L := hcl.addHom_ext fun k x => by simp [hφ, hψ]
  have h₂ : φ.comp ψ = .id L' := hcl'.addHom_ext fun k x => by simp [hφ, hψ]
  have hr (k : ℕ+) (x y : M) : T.unitsMk k x = T.unitsMk k y ↔ r (k + 1) x y :=
    unitsMk_eq_iff.trans (h (k + 1) x y)
  have hc (i j : ℕ+) (x y) : φ ⁅cl i x, cl j y⁆ = ⁅φ (cl i x), φ (cl j y)⁆ := by
    obtain ⟨c, hc, e⟩ := hcl.2.2 i j x y
    obtain ⟨c', hc', e'⟩ := hcl'.2.2 i j x y
    rw [e, hφ, hφ, hφ, e']
    refine (hcl'.eq_iff h _ _ _).2 ((hr _ _ _).1 ?_)
    have e₁ := ((hr (i + j) _ _).2 hc).trans ((hr (i + j) _ _).2 hc').symm
    rw [map_mul, map_mul _ c'.1] at e₁
    exact mul_right_cancel e₁
  have hb (j : ℕ+) (y) (a : L) : φ ⁅a, cl j y⁆ = ⁅φ a, φ (cl j y)⁆ :=
    DFunLike.congr_fun (hcl.addHom_ext (φ := φ.comp (.mk' (⁅·, cl j y⁆) fun _ _ => add_lie ..))
      (ψ := (AddMonoidHom.mk' (⁅·, φ (cl j y)⁆) fun _ _ => add_lie ..).comp φ)
      fun i x => hc i j x y) a
  have hb (a b : L) : φ ⁅a, b⁆ = ⁅φ a, φ b⁆ :=
    DFunLike.congr_fun (hcl.addHom_ext (φ := φ.comp (.mk' (⁅a, ·⁆) fun _ _ => lie_add ..))
      (ψ := (AddMonoidHom.mk' (⁅φ a, ·⁆) fun _ _ => lie_add ..).comp φ) fun j y => hb j y a) b
  exact ⟨{ (φ.toAddEquiv ψ h₁ h₂).toIntLinearEquiv with map_lie' := fun {a b} => hb a b }, hφ⟩

end IsGradedLieRing

/-- **The graded Lie ring is the sum of the quotients.** The relations `r k` of a filtration of a
monoid have the graded Lie ring `L` with the classes `cl` exactly when an isomorphism of Lie rings
from the direct sum of the groups `{x | r k x 1}` modulo `r (k + 1)` to `L` carries the class of `x`
to `cl k x`. -/
theorem isGradedLieRing_iff_exists_lieEquiv (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y) :
    IsGradedLieRing r cl ↔ ∃ e : T.AssociatedGraded ≃ₗ⁅ℤ⁆ L,
      ∀ (k : ℕ+) (x : {x // r k x 1}), e (pieceClass T k x.1 ((h k x 1).2 x.2)) = cl k x := by
  have h0 := isGradedLieRing_pieceClass h
  refine ⟨fun hcl => h0.exists_lieEquiv hcl h, fun ⟨e, he⟩ => ?_⟩
  let ε := e.toLinearEquiv.toAddEquiv
  have hε (k : ℕ+) (x : {x // r k x 1}) : ε (pieceClass T k x.1 ((h k x 1).2 x.2)) = cl k x :=
    he k x
  obtain ⟨hadd, ⟨A, hA, hint⟩, hlie⟩ := h0
  refine ⟨fun k x y z => ?_, ⟨fun k => (A k).map ε.toAddMonoidHom, fun k => ?_, ?_⟩,
    fun i j x y => ?_⟩
  · rw [← hε, ← hε, ← hε, ← map_add, ε.injective.eq_iff]
    exact hadd k x y z
  · rw [AddSubgroup.coe_map, hA, ← Set.range_comp]
    exact congrArg Set.range (funext (hε k))
  · let f (k : ℕ+) := ε.toAddMonoidHom.addSubgroupMap (A k)
    have hf : Function.Surjective (DirectSum.map f) := (DirectSum.map_surjective _).2 fun k =>
      AddMonoidHom.addSubgroupMap_surjective _ _
    have hc : (DirectSum.coeAddMonoidHom fun k => (A k).map ε.toAddMonoidHom).comp
        (DirectSum.map f) = ε.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom A) :=
      DirectSum.addHom_ext fun k a => by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DirectSum.map_of,
          DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        rfl
    have hb : Function.Bijective ((DirectSum.coeAddMonoidHom fun k =>
        (A k).map ε.toAddMonoidHom) ∘ DirectSum.map f) := by
      rw [← AddMonoidHom.coe_comp, hc]
      exact ε.bijective.comp hint
    exact ⟨hb.1.of_comp_right hf, hb.2.of_comp⟩
  · obtain ⟨c, hc, e'⟩ := hlie i j x y
    exact ⟨c, hc, by rw [← he, ← he, ← he, ← e.map_lie, e']⟩

end FilteredMonoid

/-- **The graded Lie ring of the homology cylinders is `⨁ C[k]/Y_{k+1}`.** A Lie ring `L` with
classes `cl` is this ring exactly when an isomorphism of Lie rings carries the classes of the
cylinders in the direct sum of the groups `C[k]/Y_{k+1}`, whose bracket comes from commutators, to
those in `L`. -/
theorem isCylinderLieRing_iff_exists_lieEquiv {g : ℕ} {T : CongruenceFiltration (Cylinder g)}
    (hT : IsYFiltration T) {L : Type*} [LieRing L] {cl : ∀ k : ℕ+, yTerm g k → L} :
    IsCylinderLieRing cl ↔ ∃ e : T.AssociatedGraded ≃ₗ⁅ℤ⁆ L,
      ∀ (k : ℕ+) (x : yTerm g k), e (gradedClass hT k x x.2) = cl k x :=
  isGradedLieRing_iff_exists_lieEquiv fun k x y => hT.2 k x y

end FurtherTheorems
