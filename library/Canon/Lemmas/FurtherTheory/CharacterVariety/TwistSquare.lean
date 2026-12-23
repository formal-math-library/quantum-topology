import Canon.Lemmas.FurtherTheory.CharacterVariety.RMatrixBraided
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.QuantumGroup.LusztigRep.Twist

/-!
# The inverse square of the twist

The inverse square `θ⁻²` of the twist of the braiding of the R-matrix is an isomorphism of the
identity functor with `θ⁻² (R₂₁ R)² = θ⁻² ⊗ θ⁻²` on products.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

universe u

noncomputable section

namespace FurtherTheory.CharacterVariety

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- A combination of the projections to the weight spaces, on one weight space. -/
theorem finsum_smul_proj_apply (V : FreeLusztigRep G k q) (c : Λ → k) {y : Λ} {w : V.obj.V}
    (hw : w ∈ V.obj.weight y) : (∑ᶠ x : Λ, c x • V.obj.proj x) w = c y • w := by
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  have hs : (Function.support fun x : Λ => c x • V.obj.proj x) ⊆ S := fun x hx => by
    by_contra hxS
    refine hx ?_
    dsimp only
    rw [V.obj.linearMap_ext_of_finset (f := V.obj.proj x) (g := 0) hS fun z hz w' hw' =>
      V.obj.proj_of_mem_of_ne hw' fun e => hxS (e ▸ hz), smul_zero]
  refine (map_finsum (LinearMap.applyₗ (R := k) w) (S.finite_toSet.subset hs)).trans
    ((finsum_eq_single _ y fun x hx => ?_).trans ?_)
  · simp [V.obj.proj_of_mem_of_ne hw hx.symm]
  · simp [V.obj.proj_of_mem hw]

variable (D : RibbonDatum G k q)

/-- The twist of the braiding of the R-matrix, with the trivial sign. -/
def braidTwist : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q) :=
  letI := braided (isRMatrixFamily_rFamily D)
  FreeLusztigRep.twist (0 : Λ →+ ZMod 2) fun _ => rfl

theorem drinfeldOperator_braidTwist (V : FreeLusztigRep G k q) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) :
    drinfeldOperator D V (((braidTwist D).hom.app V).hom.1 v) =
      ((D.bicharacter x G.twoRho : kˣ) : k) • v := by
  let _ := braided (isRMatrixFamily_rFamily D)
  have : Module.Finite k V.obj.V := V.property.1
  have : Module.Free k V.obj.V := V.property.2
  refine (Module.evalEquiv k V.obj.V).injective
    (LinearMap.ext fun (f : Module.Dual k V.obj.V) => ?_)
  have h1 := FreeLusztigRep.drinfeldMorphism_apply V (((braidTwist D).hom.app V).hom.1 v) f
  have h2 : (TensorCat.drinfeldMorphism V).hom.1 (((braidTwist D).hom.app V).hom.1 v) =
      (FreeLusztigRep.pivotalIso (0 : Λ →+ ZMod 2) (fun _ => rfl) V).hom.hom.1 v :=
    congrArg (fun g : V ⟶ ((Vᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q) => g.hom.1 v)
      (FreeLusztigRep.twist_hom_app_comp_drinfeldMorphism (0 : Λ →+ ZMod 2) (fun _ => rfl) V)
  rw [h2, FreeLusztigRep.pivotalIso_hom_apply] at h1
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · refine (Module.apply_evalEquiv_symm_apply k V.obj.V f _).trans ?_
    exact congrArg (ε_ V (Vᘁ : FreeLusztigRep G k q)).hom.1
      (braiding_apply (isRMatrixFamily_rFamily D) V (Vᘁ : FreeLusztigRep G k q) _).symm
  · refine congrArg f ?_
    rw [V.obj.pivot_apply_of_mem _ hv, ReductiveDatum.pivotUnit,
      ReductiveDatum.zpow_twoRhoCoweight D.qRoot_zpow D.form_root]
    simp [weightSign, RibbonDatum.bicharacter, ReductiveDatum.twoRho]

/-- **The inverse square of the twist**, as a morphism. -/
theorem twistSqInv_eq (V : FreeLusztigRep G k q) :
    twistSqInv D V = ((braidTwist D).inv.app V ≫ (braidTwist D).inv.app V).hom.1 := by
  let u : V ⟶ V := (braidTwist D).inv.app V
  let v : V ⟶ V := (braidTwist D).hom.app V
  have h : (∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj x) *
      drinfeldOperator D V = u.hom.1 := by
    refine left_inv_eq_right_inv (a := v.hom.1) (V.obj.linearMap_ext fun x w hw => ?_)
      (congrArg (fun f : V ⟶ V => f.hom.1) ((braidTwist D).inv_hom_id_app V))
    rw [Module.End.mul_apply, Module.End.mul_apply, drinfeldOperator_braidTwist D V hw,
      map_smul, finsum_smul_proj_apply V _ hw, smul_smul, Units.mul_inv, one_smul]
    rfl
  rw [twistSqInv, h]
  rfl

theorem isUnit_twistSqInv (V : FreeLusztigRep G k q) : IsUnit (twistSqInv D V) := by
  let e : V ≅ V := (braidTwist D).app V ≪≫ (braidTwist D).app V
  exact ⟨⟨twistSqInv D V, e.hom.hom.1,
    (congrArg (· * e.hom.hom.1) (twistSqInv_eq D V)).trans
      (congrArg (fun f : V ⟶ V => f.hom.1) e.hom_inv_id),
    (congrArg (e.hom.hom.1 * ·) (twistSqInv_eq D V)).trans
      (congrArg (fun f : V ⟶ V => f.hom.1) e.inv_hom_id)⟩, rfl⟩

/-- The inverse square of the twist commutes with morphisms. -/
theorem twistSqInv_natural {V W : FreeLusztigRep G k q} (f : V ⟶ W) :
    f.hom.1 ∘ₗ twistSqInv D V = twistSqInv D W ∘ₗ f.hom.1 := by
  rw [twistSqInv_eq, twistSqInv_eq]
  have h : ((braidTwist D).inv.app V ≫ (braidTwist D).inv.app V) ≫ f =
      f ≫ (braidTwist D).inv.app W ≫ (braidTwist D).inv.app W := by
    have hn : f ≫ (braidTwist D).inv.app W = (braidTwist D).inv.app V ≫ f :=
      (braidTwist D).inv.naturality f
    rw [← Category.assoc f, hn, Category.assoc, Category.assoc, hn]
  exact congrArg (fun g : V ⟶ W => g.hom.1) h

/-- The inverse square of the twist is `1` on the unit object. -/
theorem twistSqInv_unit : twistSqInv D (𝟙_ (FreeLusztigRep G k q)) = 1 := by
  let _ := braided (isRMatrixFamily_rFamily D)
  have h : (braidTwist D).hom.app (𝟙_ (FreeLusztigRep G k q)) = 𝟙 _ :=
    (FreeLusztigRep.isTwist_twist (k := k) (q := q) (0 : Λ →+ ZMod 2) (fun _ => rfl)).app_unit
  have h' : (braidTwist D).inv.app (𝟙_ (FreeLusztigRep G k q)) = 𝟙 _ := by
    have := (braidTwist D).inv_hom_id_app (𝟙_ (FreeLusztigRep G k q))
    rwa [h, Category.comp_id] at this
  rw [twistSqInv_eq, h']
  rfl

/-- **The twist of a product**. -/
theorem braidTwist_tensor (V W : FreeLusztigRep G k q) :
    ((braidTwist D).hom.app (V ⊗ W)).hom.1 =
      TensorProduct.map ((braidTwist D).hom.app V).hom.1 ((braidTwist D).hom.app W).hom.1 ∘ₗ
        (rMatrixOp D V W * rMatrix D V W) := by
  let _ := braided (isRMatrixFamily_rFamily D)
  have h := congrArg (fun f : V ⊗ W ⟶ V ⊗ W => f.hom.1)
    (FreeLusztigRep.isTwist_twist (k := k) (q := q) (0 : Λ →+ ZMod 2) (fun _ => rfl) V W)
  refine h.trans (LinearMap.ext fun t => ?_)
  refine congrArg (TensorProduct.map ((braidTwist D).hom.app V).hom.1
    ((braidTwist D).hom.app W).hom.1) ?_
  refine (braiding_apply (isRMatrixFamily_rFamily D) W V _).trans ?_
  exact congrArg (fun t => TensorProduct.comm k W.obj.V V.obj.V (rMatrix D W V t))
    (braiding_apply (isRMatrixFamily_rFamily D) V W t)

/-- **The inverse square of the twist of a product**. -/
theorem twistSqInv_tensor (V W : FreeLusztigRep G k q) :
    (show Module.End k (V.obj.V ⊗[k] W.obj.V) from twistSqInv D (V ⊗ W)) *
        (rMatrixOp D V W * rMatrix D V W * (rMatrixOp D V W * rMatrix D V W)) =
      TensorProduct.map (twistSqInv D V) (twistSqInv D W) := by
  let θ : ∀ X : FreeLusztigRep G k q, X ≅ X := fun X => (braidTwist D).app X
  let u : Module.End k (V.obj.V ⊗[k] W.obj.V) := (θ (V ⊗ W)).inv.hom.1
  let m : Module.End k (V.obj.V ⊗[k] W.obj.V) :=
    TensorProduct.map (θ V).hom.hom.1 (θ W).hom.hom.1
  let n : Module.End k (V.obj.V ⊗[k] W.obj.V) :=
    TensorProduct.map (θ V).inv.hom.1 (θ W).inv.hom.1
  let c := rMatrixOp D V W * rMatrix D V W
  have hc : ∀ (f : V ⟶ V) (g : W ⟶ W),
      Commute (TensorProduct.map f.hom.1 g.hom.1 : Module.End k (V.obj.V ⊗[k] W.obj.V)) c :=
    fun f g => Commute.mul_right (S := Module.End k (V.obj.V ⊗[k] W.obj.V))
      (rMatrixOp_natural f g) (rMatrix_natural f g)
  have hmn : m * n = 1 := by
    refine (TensorProduct.map_comp _ _ _ _).symm.trans ?_
    have hX : ∀ X, (θ X).hom.hom.1 ∘ₗ (θ X).inv.hom.1 = LinearMap.id := fun X =>
      congrArg (fun f : X ⟶ X => f.hom.1) (θ X).inv_hom_id
    rw [hX, hX, TensorProduct.map_id]
    rfl
  have h : u * c = n := by
    have h0 : (θ (V ⊗ W)).hom.hom.1 = m * c := braidTwist_tensor D V W
    have h1 : u * (m * c) = 1 := by
      rw [← h0]
      exact congrArg (fun f : V ⊗ W ⟶ V ⊗ W => f.hom.1) (θ (V ⊗ W)).hom_inv_id
    rw [(hc (θ V).hom (θ W).hom).eq, ← mul_assoc] at h1
    exact left_inv_eq_right_inv h1 hmn
  have hT : ∀ X, twistSqInv D X = (θ X).inv.hom.1 ∘ₗ (θ X).inv.hom.1 := twistSqInv_eq D
  change (show Module.End k (V.obj.V ⊗[k] W.obj.V) from twistSqInv D (V ⊗ W)) * (c * c) = _
  rw [hT (V ⊗ W), hT V, hT W, TensorProduct.map_comp]
  change u * u * (c * c) = n * n
  rw [mul_assoc, ← mul_assoc u c c, h, (hc (θ V).inv (θ W).inv).eq, ← mul_assoc, h]

end FurtherTheory.CharacterVariety

end
