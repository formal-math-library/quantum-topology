/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.BottMap
import Canon.Lemmas.KTheory.Banach.OnePointK0
import Canon.Lemmas.KTheory.Banach.Rotation
import Canon.Lemmas.KTheory.Banach.ZeroAtInftyMaps

/-!
# Periodicity for the line of a character

For an action on a complex Banach algebra `A` and a continuous character, multiplication by the
Bott element is an isomorphism from the equivariant `K_0` of `A` to that of the functions
vanishing at infinity on the line of the character with values in `A`.  It is injective by the
index on the projective line and surjective because the exchange of two copies of the line is
homotopic to the identity.

## Main results

* `KTheory.AlgAction.bottHom`: multiplication by the Bott element.
* `KTheory.AlgAction.bottHom_bijective`: periodicity.
* `KTheory.AlgAction.bottEquiv`: the isomorphism.
* `KTheory.AlgAction.bottHom_k0Map`: its naturality.
-/

open Filter Matrix Topology
open scoped ZeroAtInfty OnePoint

namespace KTheory

namespace AlgAction

section Unit

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

variable (A) in
/-- The algebra with a unit adjoined as a normed algebra. -/
noncomputable def toL1Hom : Unitization ℂ A →ₐ[ℂ] WithLp 1 (Unitization ℂ A) :=
  (WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := A) ℂ).symm.toAlgHom

variable (A) in
/-- The normed algebra with a unit adjoined as the algebra. -/
noncomputable def ofL1Hom : WithLp 1 (Unitization ℂ A) →ₐ[ℂ] Unitization ℂ A :=
  (WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := A) ℂ).toAlgHom

/-- The two algebras are identified by the values. -/
@[simp]
theorem toL1Hom_apply (x : Unitization ℂ A) : toL1Hom A x = WithLp.toLp 1 x := rfl

/-- The two algebras are identified by the values. -/
@[simp]
theorem ofL1Hom_apply (x : WithLp 1 (Unitization ℂ A)) : ofL1Hom A x = WithLp.ofLp x := rfl

/-- The identifications are inverse. -/
theorem ofL1Hom_toL1Hom (x : Unitization ℂ A) : ofL1Hom A (toL1Hom A x) = x := rfl

variable (α : AlgAction G A)

/-- The identification is equivariant. -/
theorem toL1Hom_equivariant (g : G) (x : Unitization ℂ A) :
    toL1Hom A (α.unitAction g x) = α.l1Action g (toL1Hom A x) := rfl

/-- The inverse identification is equivariant. -/
theorem ofL1Hom_equivariant (g : G) (x : WithLp 1 (Unitization ℂ A)) :
    ofL1Hom A (α.l1Action g x) = α.unitAction g (ofL1Hom A x) := rfl

/-- The classes over the algebra with a unit adjoined as classes over the normed algebra. -/
noncomputable def k0ToL1 : equivariantK0 α.unitAction →+ equivariantK0 α.l1Action :=
  equivariantK0.map (toL1Hom A) α.toL1Hom_equivariant

/-- The classes over the normed algebra as classes over the algebra with a unit adjoined. -/
noncomputable def k0OfL1 : equivariantK0 α.l1Action →+ equivariantK0 α.unitAction :=
  equivariantK0.map (ofL1Hom A) α.ofL1Hom_equivariant

/-- The identifications of the classes are inverse. -/
theorem k0OfL1_k0ToL1 (x : equivariantK0 α.unitAction) : α.k0OfL1 (α.k0ToL1 x) = x :=
  (k0_map_map (toL1Hom A) α.toL1Hom_equivariant (ofL1Hom A) α.ofL1Hom_equivariant
      (fun _ _ => rfl) x).trans
    ((k0_map_congr (f' := AlgHom.id ℂ _) (AlgHom.ext fun _ => rfl) _ (fun _ _ => rfl) x).trans
      (k0_map_id _ x))

/-- The identifications of the classes are inverse. -/
theorem k0ToL1_k0OfL1 (x : equivariantK0 α.l1Action) : α.k0ToL1 (α.k0OfL1 x) = x :=
  (k0_map_map (ofL1Hom A) α.ofL1Hom_equivariant (toL1Hom A) α.toL1Hom_equivariant
      (fun _ _ => rfl) x).trans
    ((k0_map_congr (f' := AlgHom.id ℂ _) (AlgHom.ext fun _ => rfl) _ (fun _ _ => rfl) x).trans
      (k0_map_id _ x))

/-- The scalar part of the normed algebra with a unit adjoined, inside the algebra. -/
noncomputable def l1ScalarEmb :
    WithLp 1 (Unitization ℂ A) →ₐ[ℂ] WithLp 1 (Unitization ℂ A) :=
  (Algebra.ofId ℂ (WithLp 1 (Unitization ℂ A))).comp l1Scalar

/-- The scalar part inside the algebra is continuous. -/
theorem continuous_l1ScalarEmb : Continuous (l1ScalarEmb (A := A)) :=
  (continuous_algebraMap ℂ _).comp (continuous_fst_ofLp (A := A))

/-- The scalar part inside the algebra is equivariant. -/
theorem l1ScalarEmb_equivariant (g : G) (x : WithLp 1 (Unitization ℂ A)) :
    l1ScalarEmb (α.l1Action g x) = α.l1Action g (l1ScalarEmb x) := by
  refine Eq.trans ?_ ((α.l1Action g).commutes (l1Scalar x)).symm
  exact congrArg (algebraMap ℂ _) (α.l1Scalar_l1Action g x)

/-- The classes of rank zero are the classes killed by the scalar part inside the algebra. -/
theorem map_l1ScalarEmb_k0ToL1_eq_zero_iff (x : equivariantK0 α.unitAction) :
    equivariantK0.map l1ScalarEmb α.l1ScalarEmb_equivariant (α.k0ToL1 x) = 0 ↔ x ∈ α.k0 := by
  have hof : ∀ g z, (toL1Hom A).comp (Algebra.ofId ℂ (Unitization ℂ A))
      ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g z) =
        α.l1Action g ((toL1Hom A).comp (Algebra.ofId ℂ (Unitization ℂ A)) z) := fun g z => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ofId_unitAction (α := α), toL1Hom_equivariant]
  have h₁ : equivariantK0.map l1ScalarEmb α.l1ScalarEmb_equivariant (α.k0ToL1 x) =
      equivariantK0.map ((toL1Hom A).comp (Algebra.ofId ℂ (Unitization ℂ A))) hof
        (α.augmentation x) := by
    rw [k0ToL1, augmentation,
      k0_map_map _ _ _ _ (fun g z => (congrArg l1ScalarEmb (α.toL1Hom_equivariant g z)).trans
        (α.l1ScalarEmb_equivariant g _)),
      k0_map_map _ _ _ _ (fun g z => (congrArg _ (α.fstHom_unitAction g z)).trans (hof g _))]
    exact k0_map_congr (AlgHom.ext fun _ => rfl) _ _ x
  rw [h₁]
  refine ⟨fun h => ?_, fun h => by rw [show α.augmentation x = 0 from h, map_zero]⟩
  have h₂ := congrArg (equivariantK0.map (l1Scalar (A := A)) α.l1Scalar_l1Action) h
  have hid : ∀ g z, AlgHom.id ℂ ℂ ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g z) =
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (AlgHom.id ℂ ℂ z) := fun _ _ => rfl
  have hcomp : ∀ g z, l1Scalar.comp ((toL1Hom A).comp (Algebra.ofId ℂ (Unitization ℂ A)))
      ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g z) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g
        (l1Scalar.comp ((toL1Hom A).comp (Algebra.ofId ℂ (Unitization ℂ A))) z) := fun g z =>
    (congrArg l1Scalar (hof g z)).trans (α.l1Scalar_l1Action g _)
  rw [map_zero, k0_map_map _ _ _ _ hcomp,
    k0_map_congr (f' := AlgHom.id ℂ ℂ) (Subsingleton.elim _ _) hcomp hid, k0_map_id] at h₂
  exact h₂

end Unit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (χ : G →ₜ* Circle) (α : AlgAction G A)

/-- The product of a class of rank zero with the Bott element is killed by the value at infinity
and by the scalar part. -/
theorem bottMul_k0ToL1_mem (y : α.k0) :
    ∃ w, α.sectionsHom (WeightLine χ) w =
      bottMul χ α.l1Action α.continuous_l1Action (α.k0ToL1 y) :=
  α.exists_sectionsHom_eq (WeightLine χ) _ (map_infty_bottMul χ _ _ _ _) <| by
    have h : equivariantK0.map (l1ScalarEmb.compLeftContinuous ℂ continuous_l1ScalarEmb)
        (compLeft_onePointAction (hσ := α.continuous_l1Action) (hτ := α.continuous_l1Action)
          l1ScalarEmb continuous_l1ScalarEmb α.l1ScalarEmb_equivariant)
        (bottMul χ α.l1Action α.continuous_l1Action (α.k0ToL1 y)) = 0 := by
      rw [map_bottMul (hφ := α.l1ScalarEmb_equivariant),
        (α.map_l1ScalarEmb_k0ToL1_eq_zero_iff _).2 y.2, map_zero]
    exact h

/-- **Multiplication by the Bott element** on equivariant `K_0`. -/
noncomputable def bottHom : α.k0 →+ (α.zeroAtInftySpace (WeightLine χ)).k0 :=
  (AddMonoidHom.ofInjective (α.sectionsHom_injective (WeightLine χ))).symm.toAddMonoidHom.comp
    (((bottMul χ α.l1Action α.continuous_l1Action).comp
      (α.k0ToL1.comp α.k0.subtype)).codRestrict _ (α.bottMul_k0ToL1_mem χ))

/-- The image of a product with the Bott element. -/
theorem sectionsHom_bottHom (y : α.k0) :
    α.sectionsHom (WeightLine χ) (α.bottHom χ y) =
      bottMul χ α.l1Action α.continuous_l1Action (α.k0ToL1 y) :=
  AddMonoidHom.apply_ofInjective_symm (α.sectionsHom_injective (WeightLine χ))
    ⟨_, α.bottMul_k0ToL1_mem χ y⟩

variable [CompleteSpace A]

/-- Multiplication by the Bott element is injective. -/
theorem bottHom_injective : Function.Injective (α.bottHom χ) := fun y y' h => by
  refine Subtype.ext (Function.LeftInverse.injective α.k0OfL1_k0ToL1
    (bottMul_injective χ α.l1Action α.continuous_l1Action ?_))
  rw [← sectionsHom_bottHom, ← sectionsHom_bottHom, h]

section Flat

variable (X : Type*) [TopologicalSpace X] [T2Space X]

omit [CompleteSpace A] in
/-- The norm of a function extended by zero at infinity is at most that of the function. -/
theorem norm_extendHom_le (f : C₀(X, A)) : ‖extendHom (A := A) X f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun z => ?_
  induction z using OnePoint.rec with
  | infty => simp [extendHom]
  | coe x => simpa [extendHom, WithLp.unitization_norm_inr] using norm_zeroAtInfty_apply_le f x

omit [CompleteSpace A] in
/-- The inclusion in the functions on the one-point compactification is continuous. -/
theorem continuous_onePointHom_comp_ofL1Hom :
    Continuous ((onePointHom (A := A) X).comp (ofL1Hom C₀(X, A))) := by
  have h : Continuous (extendHom (A := A) X) :=
    AddMonoidHomClass.continuous_of_bound (extendHom (A := A) X) 1 fun f => by
      simpa using norm_extendHom_le X f
  exact ((continuous_algebraMap ℂ _).comp (continuous_fst_ofLp (A := C₀(X, A)))).add
    (h.comp (continuous_snd_ofLp (A := C₀(X, A))))

end Flat

/-- The image of the functions of two variables in the functions on two compactified lines. -/
noncomputable def pairSectionsMap :
    Unitization ℂ C₀(WeightLine χ, C₀(WeightLine χ, A)) →ₐ[ℂ]
      C(OnePoint (WeightLine χ), C(OnePoint (WeightLine χ), WithLp 1 (Unitization ℂ A))) :=
  (((onePointHom (WeightLine χ)).comp (ofL1Hom C₀(WeightLine χ, A))).compLeftContinuous ℂ
    (continuous_onePointHom_comp_ofL1Hom (A := A) (WeightLine χ))).comp
      (onePointHom (WeightLine χ))

omit [CompleteSpace A] [IsTopologicalGroup G] in
/-- The image of an exchanged function is the exchanged image. -/
theorem exchangeFun_pairSectionsMap
    (W : Unitization ℂ C₀(WeightLine χ, C₀(WeightLine χ, A))) :
    exchangeFun χ (pairSectionsMap χ W) = pairSectionsMap χ (unitMap (exchangeHom (A := A) χ) W) := by
  refine ContinuousMap.ext fun u => ContinuousMap.ext fun v => WithLp.ofLp_injective 1 ?_
  induction u using OnePoint.rec <;> induction v using OnePoint.rec <;>
    simp [pairSectionsMap, ofLp_onePointHom_infty, ofLp_onePointHom_coe]

omit [CompleteSpace A] in
/-- The image of the functions of two variables is equivariant. -/
theorem pairSectionsMap_equivariant (g : G)
    (W : Unitization ℂ C₀(WeightLine χ, C₀(WeightLine χ, A))) :
    pairSectionsMap χ
        (((α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace (WeightLine χ)).unitAction g W) =
      lineValuesAction χ (lineValuesAction χ α.l1Action α.continuous_l1Action)
        (continuous_lineValuesAction χ α.l1Action α.continuous_l1Action) g
        (pairSectionsMap χ W) :=
  (congrArg (((onePointHom (WeightLine χ)).comp
      (ofL1Hom C₀(WeightLine χ, A))).compLeftContinuous ℂ
        (continuous_onePointHom_comp_ofL1Hom (A := A) (WeightLine χ)))
    ((α.zeroAtInftySpace (WeightLine χ)).onePointHom_equivariant (WeightLine χ) g W)).trans
    (compLeft_onePointAction (hσ := (α.zeroAtInftySpace (WeightLine χ)).continuous_l1Action) _ _
      (fun g r => α.onePointHom_equivariant (WeightLine χ) g (WithLp.ofLp r)) g _)

omit [CompleteSpace A] in
/-- The product of a class over the line with the Bott element in a second variable is the image
of its product in the functions of two variables. -/
theorem bottMul_sectionsHom (x : (α.zeroAtInftySpace (WeightLine χ)).k0) :
    bottMul χ (lineValuesAction χ α.l1Action α.continuous_l1Action)
        (continuous_lineValuesAction χ α.l1Action α.continuous_l1Action)
        (α.sectionsHom (WeightLine χ) x) =
      equivariantK0.map (pairSectionsMap χ) (α.pairSectionsMap_equivariant χ)
        ((α.zeroAtInftySpace (WeightLine χ)).bottHom χ x :
          equivariantK0 ((α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace
            (WeightLine χ)).unitAction) := by
  have hκ : ∀ g r, (onePointHom (A := A) (WeightLine χ)).comp (ofL1Hom C₀(WeightLine χ, A))
      ((α.zeroAtInftySpace (WeightLine χ)).l1Action g r) =
      lineValuesAction χ α.l1Action α.continuous_l1Action g
        ((onePointHom (A := A) (WeightLine χ)).comp (ofL1Hom C₀(WeightLine χ, A)) r) :=
    fun g r => α.onePointHom_equivariant (WeightLine χ) g (WithLp.ofLp r)
  have hκc := continuous_onePointHom_comp_ofL1Hom (A := A) (WeightLine χ)
  have hx : equivariantK0.map _ hκ ((α.zeroAtInftySpace (WeightLine χ)).k0ToL1 x) =
      α.sectionsHom (WeightLine χ) x :=
    k0_map_map_eq _ _ _ hκ (onePointHom (WeightLine χ))
      (α.onePointHom_equivariant (WeightLine χ))
      (fun r => by rw [AlgHom.comp_apply, ofL1Hom_toL1Hom]) _
  have hnat := map_bottMul χ (α.zeroAtInftySpace (WeightLine χ)).l1Action
    (α.zeroAtInftySpace (WeightLine χ)).continuous_l1Action
    (lineValuesAction χ α.l1Action α.continuous_l1Action)
    (continuous_lineValuesAction χ α.l1Action α.continuous_l1Action) _ hκc hκ
    ((α.zeroAtInftySpace (WeightLine χ)).k0ToL1 x)
  rw [hx, ← sectionsHom_bottHom] at hnat
  refine hnat.symm.trans ?_
  exact k0_map_map_eq _ _ _ _ (pairSectionsMap χ) (α.pairSectionsMap_equivariant χ)
    (fun W => by rw [pairSectionsMap, AlgHom.comp_apply]) _

/-- That product is unchanged by the exchange of the variables. -/
theorem map_exchangeFun_bottMul_sectionsHom (x : (α.zeroAtInftySpace (WeightLine χ)).k0) :
    equivariantK0.map (exchangeFun χ) (exchangeFun_equivariant χ α.l1Action α.continuous_l1Action)
        (bottMul χ (lineValuesAction χ α.l1Action α.continuous_l1Action)
          (continuous_lineValuesAction χ α.l1Action α.continuous_l1Action)
          (α.sectionsHom (WeightLine χ) x)) =
      bottMul χ (lineValuesAction χ α.l1Action α.continuous_l1Action)
        (continuous_lineValuesAction χ α.l1Action α.continuous_l1Action)
        (α.sectionsHom (WeightLine χ) x) := by
  have hsq : ∀ g W, (exchangeFun χ).comp (pairSectionsMap χ)
      (((α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace (WeightLine χ)).unitAction g W) =
        lineValuesAction χ (lineValuesAction χ α.l1Action α.continuous_l1Action)
          (continuous_lineValuesAction χ α.l1Action α.continuous_l1Action) g
          ((exchangeFun χ).comp (pairSectionsMap χ) W) := fun g W => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, α.pairSectionsMap_equivariant χ g W]
    exact exchangeFun_equivariant χ α.l1Action α.continuous_l1Action g _
  rw [bottMul_sectionsHom]
  refine ((k0_map_map_eq (pairSectionsMap χ) (α.pairSectionsMap_equivariant χ) (exchangeFun χ)
    (exchangeFun_equivariant χ α.l1Action α.continuous_l1Action) _ hsq
    (fun W => (AlgHom.comp_apply _ _ W).symm) _).trans (k0_map_map_eq _
      (α.isEquivariant_exchangeHom χ).unitMap _ (α.pairSectionsMap_equivariant χ) _ hsq
      (fun W => ((AlgHom.comp_apply _ _ W).trans (exchangeFun_pairSectionsMap χ W)).symm)
      _).symm).trans ?_
  exact congrArg (equivariantK0.map _ (α.pairSectionsMap_equivariant χ))
    (congrArg Subtype.val
      (α.k0Map_exchangeHom χ ((α.zeroAtInftySpace (WeightLine χ)).bottHom χ x)))

/-- A class whose product with the Bott element vanishes on the scalar part has rank zero. -/
theorem k0OfL1_mem {r : equivariantK0 α.l1Action} {x : (α.zeroAtInftySpace (WeightLine χ)).k0}
    (hr : bottMul χ α.l1Action α.continuous_l1Action r = α.sectionsHom (WeightLine χ) x) :
    α.k0OfL1 r ∈ α.k0 := by
  rw [← map_l1ScalarEmb_k0ToL1_eq_zero_iff, k0ToL1_k0OfL1]
  refine bottMul_injective χ α.l1Action α.continuous_l1Action ?_
  rw [← map_bottMul χ α.l1Action α.continuous_l1Action α.l1Action α.continuous_l1Action
    l1ScalarEmb continuous_l1ScalarEmb α.l1ScalarEmb_equivariant, hr, map_zero, sectionsHom,
    AddMonoidHom.comp_apply]
  have hsplit : ∀ g c, (onePointHom (A := A) (WeightLine χ)).comp (Algebra.ofId ℂ _)
      ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g c) = lineValuesAction χ α.l1Action α.continuous_l1Action g
        ((onePointHom (A := A) (WeightLine χ)).comp (Algebra.ofId ℂ _) c) := fun g c =>
    (congrArg (onePointHom (WeightLine χ)) (ofId_unitAction
      (α := α.zeroAtInftySpace (WeightLine χ)) g c)).trans
      (α.onePointHom_equivariant (WeightLine χ) g _)
  have hk : ∀ g F, (scalarEmb A (WeightLine χ)).comp (onePointHom (WeightLine χ))
      ((α.zeroAtInftySpace (WeightLine χ)).unitAction g F) =
        lineValuesAction χ α.l1Action α.continuous_l1Action g
          ((scalarEmb A (WeightLine χ)).comp (onePointHom (WeightLine χ)) F) := fun g F =>
    (congrArg (scalarEmb A (WeightLine χ))
      (α.onePointHom_equivariant (WeightLine χ) g F)).trans
        (α.scalarEmb_equivariant (WeightLine χ) g _)
  refine (k0_map_map_eq _ (α.onePointHom_equivariant (WeightLine χ)) _ _ _ hk
    (fun _ => rfl) _).trans ((k0_map_map_eq (Unitization.fstHom ℂ C₀(WeightLine χ, A))
      (α.zeroAtInftySpace (WeightLine χ)).fstHom_unitAction _ hsplit _ hk
      (fun F => (scalarEmb_onePointHom (WeightLine χ) F).symm) _).symm.trans ?_)
  exact (congrArg _ (show (α.zeroAtInftySpace (WeightLine χ)).augmentation x = 0 from x.2)).trans
    (map_zero _)

/-- Multiplication by the Bott element is surjective. -/
theorem bottHom_surjective : Function.Surjective (α.bottHom χ) := fun x => by
  obtain ⟨r, hr⟩ := exists_bottMul_eq_of_exchange χ α.l1Action α.continuous_l1Action
    (α.sectionsHom (WeightLine χ) x) (α.map_exchangeFun_bottMul_sectionsHom χ x)
  refine ⟨⟨α.k0OfL1 r, α.k0OfL1_mem χ hr⟩, α.sectionsHom_injective (WeightLine χ) ?_⟩
  rw [sectionsHom_bottHom, k0ToL1_k0OfL1, hr]

/-- **Periodicity.** Multiplication by the Bott element of the line of a character is bijective
on equivariant `K_0`. -/
theorem bottHom_bijective : Function.Bijective (α.bottHom χ) :=
  ⟨α.bottHom_injective χ, α.bottHom_surjective χ⟩

/-- The periodicity isomorphism. -/
noncomputable def bottEquiv : α.k0 ≃+ (α.zeroAtInftySpace (WeightLine χ)).k0 :=
  AddEquiv.ofBijective (α.bottHom χ) (α.bottHom_bijective χ)

section Natural

open ZeroAtInftyContinuousMap (mapValues)

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] {α} {β : AlgAction G B} {f : A →ₙₐ[ℂ] B}

omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] in
/-- A map of the values commutes with translations and values. -/
theorem IsEquivariant.mapValuesSpace (hf : α.IsEquivariant β f) (hc : Continuous f)
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [LocallyCompactSpace X] :
    (α.zeroAtInftySpace X).IsEquivariant (β.zeroAtInftySpace X)
      (ZeroAtInftyContinuousMap.mapValues X f hc) :=
  fun g φ => ZeroAtInftyContinuousMap.ext fun x => hf g (φ (g⁻¹ • x))

omit [CompleteSpace A] [IsTopologicalGroup G] in
/-- A continuous map extends continuously to the normed algebras with a unit adjoined. -/
theorem continuous_toL1Hom_unitMap (hc : Continuous f) :
    Continuous ((toL1Hom B).comp ((unitMap f).comp (ofL1Hom A))) :=
  continuous_toLp_unitization (by simpa using continuous_fst_ofLp (A := A))
    (by simpa [Function.comp_def] using hc.comp (continuous_snd_ofLp (A := A)))

omit [CompleteSpace A] in
/-- **Multiplication by the Bott element is natural.** -/
theorem bottHom_k0Map (hf : α.IsEquivariant β f) (hc : Continuous f) (y : α.k0) :
    β.bottHom χ (k0Map f hf y) =
      k0Map (mapValues (WeightLine χ) f hc) (hf.mapValuesSpace hc) (α.bottHom χ y) := by
  refine β.sectionsHom_injective (WeightLine χ) ?_
  set l := (toL1Hom B).comp ((unitMap f).comp (ofL1Hom A)) with hldef
  have hl : ∀ g r, l (α.l1Action g r) = β.l1Action g (l r) := fun g r =>
    congrArg (toL1Hom B) (hf.unitMap g (WithLp.ofLp r))
  have hk : ∀ g r, (toL1Hom B).comp (unitMap f) (α.unitAction g r) =
      β.l1Action g ((toL1Hom B).comp (unitMap f) r) := fun g r =>
    congrArg (toL1Hom B) (hf.unitMap g r)
  have hy : β.k0ToL1 (k0Map f hf y) = equivariantK0.map l hl (α.k0ToL1 y) := by
    refine (k0_map_map_eq (unitMap f) hf.unitMap (toL1Hom B) β.toL1Hom_equivariant _ hk
      (fun r => by rw [AlgHom.comp_apply]) _).trans
      (k0_map_map_eq (toL1Hom A) α.toL1Hom_equivariant l hl _ hk (fun r => ?_) _).symm
    simp only [hldef, AlgHom.comp_apply, ofL1Hom_toL1Hom]
  have hsq : ∀ F, l.compLeftContinuous ℂ (continuous_toL1Hom_unitMap hc)
      (onePointHom (WeightLine χ) F) =
        onePointHom (WeightLine χ) (unitMap (mapValues (WeightLine χ) f hc) F) := fun F => by
    refine ContinuousMap.ext fun z => WithLp.ofLp_injective 1 ?_
    induction z using OnePoint.rec <;>
      simp [hldef, ofLp_onePointHom_infty, ofLp_onePointHom_coe] <;> ext <;> simp
  have hnat := map_bottMul χ α.l1Action α.continuous_l1Action β.l1Action β.continuous_l1Action l
    (continuous_toL1Hom_unitMap hc) hl (α.k0ToL1 y)
  rw [← sectionsHom_bottHom] at hnat
  rw [sectionsHom_bottHom, hy]
  refine hnat.symm.trans ?_
  have hcomp : ∀ g F, (onePointHom (A := B) (WeightLine χ)).comp (unitMap (mapValues (WeightLine χ) f hc))
      ((α.zeroAtInftySpace (WeightLine χ)).unitAction g F) =
        lineValuesAction χ β.l1Action β.continuous_l1Action g
          ((onePointHom (A := B) (WeightLine χ)).comp (unitMap (mapValues (WeightLine χ) f hc)) F) :=
    fun g F => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, (hf.mapValuesSpace hc).unitMap g F]
      exact β.onePointHom_equivariant (WeightLine χ) g _
  exact (k0_map_map_eq _ (α.onePointHom_equivariant (WeightLine χ)) _ _ _ hcomp
    (fun F => (hsq F).trans (AlgHom.comp_apply _ _ F).symm) _).trans
    (k0_map_map_eq _ (hf.mapValuesSpace hc).unitMap _ (β.onePointHom_equivariant (WeightLine χ))
      _ hcomp (fun F => (AlgHom.comp_apply _ _ F).symm) _).symm

end Natural

end AlgAction

end KTheory
