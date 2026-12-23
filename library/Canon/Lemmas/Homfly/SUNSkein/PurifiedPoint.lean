/-
The upward point in a purified completion of the skein category with coupons.
-/
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.Homfly.YoungMorphismSum
import Canon.Lemmas.CategoryTheory.KaroubiBraided
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.QuotientBraided
import Canon.Lemmas.VerlindeSL.ModularTransport
import Canon.Lemmas.VerlindeSL.SkeinFunctor
import Canon.TensorCat.IdempotentCompletion

/-!
# Traces in a quotient of an idempotent completion, and a category that is not zero

* `Homfly.youngMorphism_of_card_eq_one`: the Young morphism of a single cell is the identity.
* `TensorCat.ribbonDim_quotientCompletion`, `TensorCat.ribbonDim_quotientCompletion_idem`,
  `TensorCat.sPairing_quotientCompletion`: dimensions
  and Hopf pairings that are scalars pass to a quotient of the idempotent completion.
* `Homfly.CouponSkeinCategory.id_unit_ne_zero`: at the parameters of `H^{N,K}` the skein category
  with coupons is not zero.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace Homfly

/-- The Young morphism of a single cell is the identity. -/
theorem youngMorphism_of_card_eq_one {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] (x s : kˣ) (Y : C)
    {μ : YoungDiagram} (h : μ.cells.card = 1) :
    youngMorphism x s Y μ = 𝟙 (BraidRep.tensorPow Y μ.cells.card) := by
  classical
  have hP : Subsingleton (Equiv.Perm (Fin μ.cells.card)) := by rw [h]; infer_instance
  have hB : Subsingleton (Braid.BraidGroup μ.cells.card) :=
    Braid.BraidGroup.subsingleton_of_le_one h.le
  have hr : ∀ (c : k) (ν : YoungDiagram) (hν : ν.cells.card = μ.cells.card),
      rowSum c ν hν = 1 := fun c ν hν => by
    rw [rowSum, Finset.sum_eq_single (1 : Equiv.Perm (Fin μ.cells.card))
      (fun π _ hπ => absurd (Subsingleton.elim π 1) hπ)
      (fun h1 => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem _⟩) h1),
      Subsingleton.elim (Hecke.positivePermBraid _) 1, Garside.Perm.invCount_one, pow_zero,
      MonoidAlgebra.one_def]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h
  have hc0 : c = (0, 0) := by
    have h0 : ((0, 0) : ℕ × ℕ) ∈ μ.cells :=
      μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2)
        (show c ∈ μ.cells by rw [hc]; exact Finset.mem_singleton_self c)
    rw [hc, Finset.mem_singleton] at h0
    exact h0.symm
  subst hc0
  have hhook : μ.hookLength (0, 0) = 1 := by
    have h1 : ∀ z : ℕ × ℕ, z ∈ μ ↔ z = (0, 0) := fun z => by
      rw [← YoungDiagram.mem_cells, hc, Finset.mem_singleton]
    have hl : μ.rowLen 0 = 1 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) (YoungDiagram.mem_iff_lt_rowLen.1 ((h1 _).2 rfl))
      exact absurd ((h1 _).1 (YoungDiagram.mem_iff_lt_rowLen.2 hlt)) (by simp)
    have hk : μ.colLen 0 = 1 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) (YoungDiagram.mem_iff_lt_colLen.1 ((h1 _).2 rfl))
      exact absurd ((h1 _).1 (YoungDiagram.mem_iff_lt_colLen.2 hlt)) (by simp)
    simp [YoungDiagram.hookLength, hl, hk]
  have hsum : (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) = 0 := by rw [hc]; simp
  have hprod : hookProduct s μ = 1 := by
    rw [hookProduct, hc, Finset.prod_singleton, hhook]
    simp [QuantumGroup.qInt]
  rw [youngMorphism_eq_braidSum, hprod, hsum, aistonMortonSum, hr, hr, Subsingleton.elim (Hecke.positivePermBraid (μ.transposeReading rfl)) 1,
    inv_one, ← MonoidAlgebra.one_def]
  simp only [mul_one, inv_one, neg_zero, zpow_zero, Units.val_one, map_one, one_smul,
    ← MonoidAlgebra.one_def]
  rfl

end Homfly

namespace TensorCat

open Idempotents Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  Karoubi.braidedCategory Karoubi.rightRigidCategory

variable {k : Type w} [Field k] {C : LinearMonoidalCat.{w, v, u} k} [BraidedCategory C]

/-- An endomorphism of the unit of a quotient of the idempotent completion that comes from a scalar
of `C` is that scalar. -/
theorem quotientCompletion_smul (I : TensorIdeal k (idempotentCompletion C)) (c : k) :
    let T : C ⥤ idempotentCompletion C := toKaroubi C
    letI : T.Braided := Karoubi.toKaroubiBraided
    let F := T ⋙ I.quotientFunctor
    ε F ≫ F.map (c • 𝟙 (𝟙_ C)) ≫ η F = c • 𝟙 (𝟙_ I.Quotient) := by
  intro T F
  let _ : T.Braided := Karoubi.toKaroubiBraided
  have : T.Linear k := { map_smul := fun _ _ => Karoubi.Hom.ext rfl }
  change ε F ≫ I.quotientFunctor.map (T.map (c • 𝟙 (𝟙_ C))) ≫ η F = _
  rw [T.map_smul, I.quotientFunctor.map_smul, T.map_id, I.quotientFunctor.map_id,
    Linear.smul_comp, Linear.comp_smul]
  exact congrArg (c • ·) ((congrArg (ε F ≫ ·) (Category.id_comp (η F))).trans
    (Functor.Monoidal.ε_η F))

variable [RightRigidCategory C]

/-- A dimension that is a scalar in `C` is the same scalar in a quotient of the completion. -/
theorem ribbonDim_quotientCompletion (θ : 𝟭 C ≅ 𝟭 C)
    (I : TensorIdeal k (idempotentCompletion C)) [RightRigidCategory I.Quotient] (X : C) (a : k)
    (ha : ribbonDim θ X = a • 𝟙 (𝟙_ C)) :
    ribbonDim (TensorIdeal.Quotient.natIsoId I (karoubiTwist θ))
        (I.quotientFunctor.obj (idempotentCompletion.mk X (𝟙 X) (Category.id_comp _))) =
      a • 𝟙 (𝟙_ I.Quotient) := by
  let T : C ⥤ idempotentCompletion C := toKaroubi C
  let _ : T.Braided := Karoubi.toKaroubiBraided
  let F := T ⋙ I.quotientFunctor
  have hF : PreservesTwist F θ (TensorIdeal.Quotient.natIsoId I (karoubiTwist θ)) := fun Z =>
    congrArg I.quotientFunctor.map (Karoubi.Hom.ext (Category.id_comp _).symm)
  refine (ribbonDim_map F hF X).trans ?_
  rw [ha]
  exact quotientCompletion_smul I a

/-- The dimension of the image of an idempotent in a quotient of the completion is the trace of
the idempotent in `C`, where that is a scalar. -/
theorem ribbonDim_quotientCompletion_idem (θ : 𝟭 C ≅ 𝟭 C)
    (I : TensorIdeal k (idempotentCompletion C)) [RightRigidCategory I.Quotient] (X : C)
    (p : X ⟶ X) (hp : p ≫ p = p) (a : k) (ha : ribbonTrace θ p = a • 𝟙 (𝟙_ C)) :
    ribbonDim (TensorIdeal.Quotient.natIsoId I (karoubiTwist θ))
        (I.quotientFunctor.obj (idempotentCompletion.mk X p hp)) =
      a • 𝟙 (𝟙_ I.Quotient) := by
  let T : C ⥤ idempotentCompletion C := toKaroubi C
  let _ : T.Braided := Karoubi.toKaroubiBraided
  let F := T ⋙ I.quotientFunctor
  have hF : PreservesTwist F θ (TensorIdeal.Quotient.natIsoId I (karoubiTwist θ)) := fun Z =>
    congrArg I.quotientFunctor.map (Karoubi.Hom.ext (Category.id_comp _).symm)
  let i : idempotentCompletion.mk X p hp ⟶ T.obj X :=
    ⟨p, show p ≫ p ≫ 𝟙 X = p by rw [Category.comp_id, hp]⟩
  let r : T.obj X ⟶ idempotentCompletion.mk X p hp :=
    ⟨p, show 𝟙 X ≫ p ≫ p = p by rw [Category.id_comp, hp]⟩
  have hir : i ≫ r = 𝟙 _ := Karoubi.Hom.ext hp
  have hri : r ≫ i = T.map p := Karoubi.Hom.ext hp
  rw [ribbonDim, ← I.quotientFunctor.map_id, ← hir, I.quotientFunctor.map_comp, ribbonTrace_comm,
    ← I.quotientFunctor.map_comp, hri]
  refine (ribbonTrace_map F hF p).trans ?_
  rw [ha]
  exact quotientCompletion_smul I a


/-- A Hopf pairing that is a scalar in `C` is the same scalar in a quotient of the completion. -/
theorem sPairing_quotientCompletion (θ : 𝟭 C ≅ 𝟭 C)
    (I : TensorIdeal k (idempotentCompletion C)) [RightRigidCategory I.Quotient] (X Y : C) (a : k)
    (ha : sPairing θ X Y = a • 𝟙 (𝟙_ C)) :
    sPairing (TensorIdeal.Quotient.natIsoId I (karoubiTwist θ))
        (I.quotientFunctor.obj (idempotentCompletion.mk X (𝟙 X) (Category.id_comp _)))
        (I.quotientFunctor.obj (idempotentCompletion.mk Y (𝟙 Y) (Category.id_comp _))) =
      a • 𝟙 (𝟙_ I.Quotient) := by
  let T : C ⥤ idempotentCompletion C := toKaroubi C
  let _ : T.Braided := Karoubi.toKaroubiBraided
  let F := T ⋙ I.quotientFunctor
  have hF : PreservesTwist F θ (TensorIdeal.Quotient.natIsoId I (karoubiTwist θ)) := fun Z =>
    congrArg I.quotientFunctor.map (Karoubi.Hom.ext (Category.id_comp _).symm)
  refine (sPairing_map F hF X Y).trans ?_
  rw [ha]
  exact quotientCompletion_smul I a

end TensorCat

namespace Homfly.CouponSkeinCategory

/-- At the parameters of `H^{N,K}` the skein category with coupons is not zero. -/
theorem id_unit_ne_zero {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ} (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    𝟙 (𝟙_ (CouponSkeinCategory ℂ N x s)) ≠ 0 := by
  have hx' : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) :=
    hx.map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  have hq : (s : ℂ) = ((x : ℂ) ^ N)⁻¹ := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val, hxs, inv_inv]
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [hq, mul_inv_cancel₀ (pow_ne_zero _ x.ne_zero)]
  have hl : orderOf (s ^ 2) = N + K :=
    VerlindeSL.orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx' hq
  have hF : TensorCat.IsFusion ℂ (VerlindeSL.Ver s N).1 :=
    VerlindeSL.Ver.isFusion s N hN (by omega)
  obtain ⟨hR⟩ := hF.toIsMultitensor.rigid
  let _ := VerlindeSL.Ver.braided hc
  obtain ⟨G, hGb, hGa, hGl, -, -⟩ :=
    VerlindeSL.Ver.exists_couponSkeinFunctor hc hN (by omega) hR.toRightRigidCategory
  intro h
  have h' : (1 : ℂ) • 𝟙 (𝟙_ (VerlindeSL.Ver s N).1) = (0 : ℂ) • 𝟙 (𝟙_ (VerlindeSL.Ver s N).1) := by
    rw [one_smul, zero_smul, ← Functor.Monoidal.ε_η G,
      ← Category.comp_id (Functor.LaxMonoidal.ε G), ← G.map_id, h, G.map_zero, Limits.comp_zero,
      Limits.zero_comp]
  exact hF.unit_end.1.ne (one_ne_zero (α := ℂ)) (by
    rw [map_one, map_zero]
    simpa using h')

end Homfly.CouponSkeinCategory

end
