/-
The braided functor from framed tangles to the skein category with coupons.
-/
import Canon.Homfly.CouponSkein
import Canon.Lemmas.TensorCat.IdealMate
import Canon.TensorCat.QuotientBraided

/-!
# Framed tangles in the skein category with coupons

The class of a tangle without coupons is a braided functor from framed tangles to the skein
category with coupons; its values satisfy the framed HOMFLY-PT relations and the pair of coupons
is the value of the antisymmetriser.

* `Homfly.couponSkeinIdeal_le`: the second coupon relation follows from the other relations.
* `Homfly.CouponSkeinCategory.inclusion`: the functor.
* `Homfly.CouponSkeinCategory.map_crossing`, `Homfly.CouponSkeinCategory.map_kink`,
  `Homfly.CouponSkeinCategory.map_circle`, `Homfly.CouponSkeinCategory.couponIn_comp_couponOut`:
  the relations.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace Homfly

variable {k : Type w} [Field k] {N : ℕ}

/-- An ideal with the relations between tangles and the first coupon relation as members has all
members of the ideal of the relations: in it the second coupon relation follows from the first. -/
theorem couponSkeinIdeal_le {x s : kˣ} {I : TensorIdeal k (FreeLinear k (CouponTangle k N))}
    (ht : ∀ {X Y : FreeLinear k FT} {f : X ⟶ Y},
      SkeinRelator x (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k)) (QuantumGroup.qInt s N) f →
        ofTangles f ∈ I.hom (withCouponObj X) (withCouponObj Y))
    (hp : couponPair k N - ofTangles (antisymmetriser x s (wordObj k [false]) N) ∈ I.hom _ _)
    (X Y : FreeLinear k (CouponTangle k N)) :
    (couponSkeinIdeal k N x s).hom X Y ≤ I.hom X Y := by
  refine TensorIdeal.generate_le (fun A B g hg => ?_) X Y
  change CouponSkeinRelator x s g at hg
  cases hg with
  | tangle h => exact ht h
  | couponPair => exact hp
  | couponPairTurned => exact TensorIdeal.rightAdjointMate_sub_mem hp

namespace CouponSkeinCategory

variable (x s : kˣ)

variable (k N) in
/-- A sign word in the linearised tangles with coupons. -/
abbrev couponWord (u : FT) : FreeLinear k (CouponTangle k N) :=
  withCouponObj (⟨u⟩ : FreeLinear k FT)

/-- The class of a tangle without coupons, as a functor. -/
def inclusion : FT ⥤ CouponSkeinCategory k N x s where
  obj u := (couponSkeinIdeal k N x s).quotientFunctor.obj (couponWord k N u)
  map {a b} T := (couponSkeinIdeal k N x s).quotientFunctor.map
    (FreeLinear.single (X := couponWord k N a) (Y := couponWord k N b)
      ((TensorCat.WithCoupons.inclusion (C := FT)).map T))
  map_id u := (couponSkeinIdeal k N x s).quotientFunctor.map_id (couponWord k N u)
  map_comp {a b c} f g := (congrArg (couponSkeinIdeal k N x s).quotientFunctor.map
      ((congrArg FreeLinear.single (TensorCat.WithCoupons.inclusion.map_comp f g)).trans
        (FreeLinear.single_comp_single (X := couponWord k N a) (Y := couponWord k N b)
          (Z := couponWord k N c) _ _).symm)).trans
    ((couponSkeinIdeal k N x s).quotientFunctor.map_comp _ _)

/-- The class of a tangle is strict monoidal. -/
instance inclusionMonoidal : (inclusion (k := k) (N := N) x s).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {a b} f u => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (congrArg (couponSkeinIdeal k N x s).quotientFunctor.map
          ((FreeLinear.single_whiskerRight (X := couponWord k N a) (Y := couponWord k N b) _
            (couponWord k N u)).trans
            (congrArg FreeLinear.single
              (TensorCat.WithCoupons.of_whiskerRight (X := TensorCat.WithCoupons.inclusion.obj a)
                (Y := TensorCat.WithCoupons.inclusion.obj b) f
                (TensorCat.WithCoupons.inclusion.obj u)))))
      μIso_hom_natural_right := fun {a b} u f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (congrArg (couponSkeinIdeal k N x s).quotientFunctor.map
          ((FreeLinear.whiskerLeft_single (couponWord k N u) (Y := couponWord k N a)
            (Z := couponWord k N b) _).trans
            (congrArg FreeLinear.single
              (TensorCat.WithCoupons.whiskerLeft_of (TensorCat.WithCoupons.inclusion.obj u)
                (Y := TensorCat.WithCoupons.inclusion.obj a)
                (Z := TensorCat.WithCoupons.inclusion.obj b) f))))
      associativity := fun a b c => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.comp_id]
        rfl
      left_unitality := fun a => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun a => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

/-- The class of a tangle is a braided functor. -/
instance inclusionBraided : (inclusion (k := k) (N := N) x s).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- A tangle relation holds between the values of the inclusion. -/
theorem map_ofTangles_eq_zero {X Y : FreeLinear k FT} {f : X ⟶ Y}
    (h : SkeinRelator x (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k)) (QuantumGroup.qInt s N) f) :
    (couponSkeinIdeal k N x s).quotientFunctor.map (ofTangles f) = 0 :=
  ((couponSkeinIdeal k N x s).quotientFunctor_map_eq_zero_iff _).2
    (TensorIdeal.subset_generate _ _ _ (CouponSkeinRelator.tangle h))

/-- The value of a combination of tangles, as a linear map. -/
def combValue (X Y : FreeLinear k FT) :
    (X ⟶ Y) →ₗ[k]
      ((inclusion (k := k) (N := N) x s).obj X.obj ⟶ (inclusion x s).obj Y.obj) :=
  ((couponSkeinIdeal k N x s).quotientFunctor.mapLinearMap k).comp
    (Finsupp.lmapDomain k k (TensorCat.WithCoupons.inclusion.map (X := X.obj) (Y := Y.obj)))

theorem combValue_single {X Y : FreeLinear k FT} (g : X.obj ⟶ Y.obj) :
    combValue x s X Y (FreeLinear.single g) = (inclusion (k := k) (N := N) x s).map g :=
  congrArg (couponSkeinIdeal k N x s).quotientFunctor.map Finsupp.mapDomain_single

theorem combValue_relator {X Y : FreeLinear k FT} {f : X ⟶ Y}
    (h : SkeinRelator x (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k)) (QuantumGroup.qInt s N) f) :
    combValue (N := N) x s X Y f = 0 :=
  map_ofTangles_eq_zero x s h

/-- The crossing relation. -/
theorem map_crossing :
    (↑x⁻¹ : k) • (inclusion (k := k) (N := N) x s).map
        (β_ (FT.of [false]) (FT.of [false])).hom -
      (x : k) • (inclusion x s).map (β_ (FT.of [false]) (FT.of [false])).inv =
        ((s : k) - (↑s⁻¹ : k)) • 𝟙 ((inclusion x s).obj (FT.of [false] ⊗ FT.of [false])) := by
  have h := combValue_relator x s (N := N) SkeinRelator.crossing
  rw [map_sub, map_sub, map_smul, map_smul, map_smul, combValue_single, combValue_single,
    ← FreeLinear.single_id, combValue_single, sub_eq_zero] at h
  exact h.trans (congrArg (_ • ·) ((inclusion x s).map_id _))

/-- The value of a positive kink. -/
theorem map_kink :
    (inclusion (k := k) (N := N) x s).map (FT.twist.hom.app (FT.of [false])) =
      ((x : k) * (↑((s ^ N)⁻¹)⁻¹ : k)) • 𝟙 ((inclusion x s).obj (FT.of [false])) := by
  have h := combValue_relator x s (N := N) SkeinRelator.kink
  rw [map_sub, map_smul, combValue_single, ← FreeLinear.single_id, combValue_single,
    sub_eq_zero] at h
  exact h.trans (congrArg (_ • ·) ((inclusion x s).map_id _))

/-- The value of a trivial circle. -/
theorem map_circle :
    (inclusion (k := k) (N := N) x s).map Homfly.circle =
      QuantumGroup.qInt s N • 𝟙 ((inclusion x s).obj (FT.of [])) := by
  have h := combValue_relator x s (N := N) SkeinRelator.circle
  rw [map_sub, map_smul, combValue_single, ← FreeLinear.single_id, combValue_single,
    sub_eq_zero] at h
  exact h.trans (congrArg (_ • ·) ((inclusion x s).map_id _))

/-- The coupon into which `N` strands go. -/
def couponIn : (inclusion (k := k) (N := N) x s).obj (couponPoints k N) ⟶
    𝟙_ (CouponSkeinCategory k N x s) :=
  (couponSkeinIdeal k N x s).quotientFunctor.map
    (FreeLinear.single (X := (couponWord k N (couponPoints k N))) (Y := (couponWord k N (FT.of [])))
      (TensorCat.WithCoupons.coupon (dom := couponSource k N)
        (cod := couponTarget k N) true))

/-- The coupon out of which `N` strands come. -/
def couponOut : 𝟙_ (CouponSkeinCategory k N x s) ⟶
    (inclusion (k := k) (N := N) x s).obj (couponPoints k N) :=
  (couponSkeinIdeal k N x s).quotientFunctor.map
    (FreeLinear.single (X := (couponWord k N (FT.of []))) (Y := (couponWord k N (couponPoints k N)))
      (TensorCat.WithCoupons.coupon (dom := couponSource k N)
        (cod := couponTarget k N) false))

/-- **A pair of coupons is the value of the antisymmetriser.** -/
theorem couponIn_comp_couponOut :
    couponIn (k := k) (N := N) x s ≫ couponOut x s =
      combValue x s _ _ (antisymmetriser x s (wordObj k [false]) N) := by
  have h := ((couponSkeinIdeal k N x s).quotientFunctor_map_eq_zero_iff _).2
    (TensorIdeal.subset_generate _ _ _ (CouponSkeinRelator.couponPair (k := k) (N := N) (x := x)
      (s := s)))
  rw [Functor.map_sub, sub_eq_zero] at h
  refine Eq.trans ?_ h
  exact ((couponSkeinIdeal k N x s).quotientFunctor.map_comp _ _).symm.trans
    (congrArg (couponSkeinIdeal k N x s).quotientFunctor.map (FreeLinear.single_comp_single _ _))

end CouponSkeinCategory

end Homfly

end
