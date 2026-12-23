import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.SmashData
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Structure.Components
import Canon.Lemmas.Hopf.SubalgebraHopf

/-!
# A split cocommutative Hopf algebra as a smash product

A finite-dimensional cocommutative Hopf algebra whose dual algebra has all residue fields equal
to the base field is the smash product of its component at the identity, a Hopf algebra with
local dual, and the group of its group-like elements.
-/

noncomputable section

universe u

open Coalgebra TensorProduct

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The comultiplication of a Hopf subalgebra lands in the tensor square. -/
theorem comul_mem_range_tensorVal {K : Subalgebra k H} (hK : HopfAlgebra.IsHopfSubalgebra K)
    (x : K) : comul (R := k) (x : H) ∈ (K.tensorVal (K := k)).range := by
  obtain ⟨y, hy⟩ := hK.comul_mem x x.2
  refine ⟨y, ?_⟩
  rw [← hy]
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The restricted Hopf algebra structure of a Hopf subalgebra. -/
abbrev restrictedHopfAlgebra {K : Subalgebra k H} (hK : HopfAlgebra.IsHopfSubalgebra K) :
    HopfAlgebra k K :=
  K.hopfAlgebraOfFractionRing (comul_mem_range_tensorVal hK) (fun _ => ⟨_, rfl⟩)
    fun x => hK.antipode_mem x x.2

/-- The inclusion of a Hopf subalgebra. -/
def inclusion {K : Subalgebra k H} (hK : HopfAlgebra.IsHopfSubalgebra K) :
    letI := restrictedHopfAlgebra hK
    K →ₐc[k] H :=
  letI := restrictedHopfAlgebra hK
  BialgHom.ofAlgHom K.val
    (AlgHom.ext fun x => (K.algebraMap_counitOfFractionRing
      (K := k) (fun _ => ⟨_, rfl⟩) x).symm)
    (AlgHom.ext fun x => by
      show Algebra.TensorProduct.map K.val K.val
          (K.comulOfFractionRing (comul_mem_range_tensorVal hK) x) = comul (R := k) (x : H)
      rw [← K.tensorVal_comulOfFractionRing (comul_mem_range_tensorVal hK) x]
      generalize K.comulOfFractionRing (comul_mem_range_tensorVal hK) x = y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp [ha, hb])

/-- The bialgebra endomorphism `a ↦ g a g⁻¹` of a group-like element, on a Hopf subalgebra it
preserves. -/
def conjHom {K : Subalgebra k H} (hK : HopfAlgebra.IsHopfSubalgebra K) (g : GroupLike k H)
    (hmem : ∀ a ∈ K, (g : H) * a * ((g⁻¹ : GroupLike k H) : H) ∈ K) :
    letI := restrictedHopfAlgebra hK
    K →ₐc[k] K :=
  letI := restrictedHopfAlgebra hK
  let f := inclusion hK
  have hf : ∀ x, f x = (x : H) := fun _ => rfl
  let α : K →ₐ[k] K := AlgHom.ofLinearMap
    { toFun := fun a => ⟨_, hmem a a.2⟩
      map_add' := fun a b => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c a => Subtype.ext (by simp) }
    (Subtype.ext (by simp))
    fun a b => Subtype.ext (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_mul, GroupLike.val_inv, mul_assoc]
      rw [← mul_assoc (HopfAlgebra.antipode k (g : H)) (g : H), g.2.antipode_mul_cancel, one_mul])
  BialgHom.ofAlgHom α
    (AlgHom.ext fun a => by
      change counit (R := k) (α a) = counit (R := k) a
      rw [← CoalgHomClass.counit_comp_apply f (α a), ← CoalgHomClass.counit_comp_apply f a, hf, hf]
      change counit (R := k) ((g : H) * a * ((g⁻¹ : GroupLike k H) : H)) = _
      rw [Bialgebra.counit_mul, Bialgebra.counit_mul, g.2.counit_eq_one,
        (g⁻¹).2.counit_eq_one, one_mul, mul_one])
    (AlgHom.ext fun a => by
      apply TensorProduct.map_injective_of_flat_flat (f : K →ₗ[k] H) (f : K →ₗ[k] H)
        (fun x y h => Subtype.ext (by simpa [hf] using h))
        (fun x y h => Subtype.ext (by simpa [hf] using h))
      have hΔ : TensorProduct.map (f : K →ₗ[k] H) (f : K →ₗ[k] H) (comul (R := k) (α a)) =
          comul (R := k) ((g : H) * a * ((g⁻¹ : GroupLike k H) : H)) :=
        (CoalgHomClass.map_comp_comul_apply f (α a)).trans (by rw [hf]; rfl)
      refine Eq.trans ?_ hΔ.symm
      rw [Bialgebra.comul_mul, Bialgebra.comul_mul, g.2.comul_eq_tmul_self,
        (g⁻¹).2.comul_eq_tmul_self, ← hf a, ← CoalgHomClass.map_comp_comul_apply f a]
      change TensorProduct.map (f : K →ₗ[k] H) (f : K →ₗ[k] H)
        (Algebra.TensorProduct.map α α (comul (R := k) a)) = _
      generalize comul (R := k) a = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add s u hs hu => simp only [map_add, mul_add, add_mul, hs, hu]
      | tmul p q =>
        simp only [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.coe_coe, hf]
        rfl)

/-- The value of the conjugation. -/
theorem coe_conjHom {K : Subalgebra k H} (hK : HopfAlgebra.IsHopfSubalgebra K) (g : GroupLike k H)
    (hmem : ∀ a ∈ K, (g : H) * a * ((g⁻¹ : GroupLike k H) : H) ∈ K) (a : K) :
    (letI := restrictedHopfAlgebra hK; (conjHom hK g hmem a : H)) =
      (g : H) * a * ((g⁻¹ : GroupLike k H) : H) := rfl

variable [FiniteDimensional k H] [Coalgebra.IsCocomm k H] [Fintype (GroupLike k H)]

/-- **The structure theorem**: a split finite-dimensional cocommutative Hopf algebra is the smash
product of a Hopf algebra with local dual and the group of its group-like elements. -/
theorem exists_smashData
    (hsplit : ∀ m : Ideal (Hopf.Dual k H),
      m.IsMaximal → Function.Surjective (algebraMap k (Hopf.Dual k H ⧸ m))) :
    ∃ (K : Type u) (_ : Ring K) (_ : HopfAlgebra k K) (_ : FiniteDimensional k K)
      (_ : Coalgebra.IsCocomm k K), (∀ f : Hopf.Dual k K, f 1 = 0 → IsNilpotent f) ∧
        Nonempty (SmashData k K H (GroupLike k H)) := by
  classical
  obtain ⟨e, he⟩ := exists_isComponentFamily hsplit
  let _ := restrictedHopfAlgebra he.isHopfSubalgebra
  let f := inclusion he.isHopfSubalgebra
  have hf : ∀ x, f x = (x : H) := fun _ => rfl
  have hinj : Function.Injective f := fun x y h => Subtype.ext (by simpa [hf] using h)
  have : Coalgebra.IsCocomm k he.identityComponent := ⟨LinearMap.ext fun x => by
    apply TensorProduct.map_injective_of_flat_flat (f : he.identityComponent →ₗ[k] H)
      (f : he.identityComponent →ₗ[k] H) hinj hinj
    have h := CoalgHomClass.map_comp_comul_apply f x
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_comm]
    exact (congrArg _ h).trans ((Coalgebra.comm_comul k _).trans h.symm)⟩
  refine ⟨he.identityComponent, inferInstance, inferInstance,
    inferInstanceAs (FiniteDimensional k (Subalgebra.toSubmodule he.identityComponent)),
    inferInstance, fun φ hφ => ?_, ⟨?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := Subalgebra.toSubmodule he.identityComponent)
      (Hopf.Dual.linearEquiv k he.identityComponent φ)
    let r : Hopf.Dual k H →ₐ[k] Hopf.Dual k he.identityComponent := AlgHom.ofLinearMap
      { toFun := fun F => (Hopf.Dual.linearEquiv k he.identityComponent).symm
          ((Hopf.Dual.linearEquiv k H F) ∘ₗ (f : he.identityComponent →ₗ[k] H))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Hopf.Dual.ext fun x => CoalgHomClass.counit_comp_apply f x)
      fun F F' => Hopf.Dual.ext fun x => by
        change (F * F') (f x) = _
        rw [Hopf.Dual.mul_apply_eq_dualDistrib, Hopf.Dual.mul_apply_eq_dualDistrib,
          ← CoalgHomClass.map_comp_comul_apply f x]
        generalize comul (R := k) x = u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add s u hs hu => simp only [map_add, hs, hu]
        | tmul p q => rfl
    set F : Hopf.Dual k H := (Hopf.Dual.linearEquiv k H).symm ψ
    have hF : ∀ x : he.identityComponent, F (x : H) = φ x := fun x => LinearMap.congr_fun hψ x
    have hnil : IsNilpotent (e 1 * F) := isNilpotent_of_forall_algHom hsplit fun χ => by
      obtain ⟨g, rfl⟩ := evalPoint_bijective.2 χ
      rw [map_mul]
      rcases eq_or_ne g 1 with rfl | hne
      · have h1 := hF 1
        simp only [OneMemClass.coe_one] at h1
        simp [h1, hφ]
      · simp [he.apply_of_ne 1 g hne]
    have he1 : r (e 1) = 1 := Hopf.Dual.ext fun x => by
      change e 1 (f x) = counit (R := k) x
      rw [← CoalgHomClass.counit_comp_apply f x, hf]
      conv_rhs => rw [← (x.2 : component (e 1) (x : H) = x)]
      rw [component_eq_sum _ _ _ _ (ℛ k (x : H)).eq, map_sum]
      conv_lhs => rw [← mul_one (e 1), Hopf.Dual.mul_apply _ _ _ _ _ (ℛ k (x : H)).eq.symm]
      simp
    have h : r (e 1 * F) = φ := by
      rw [map_mul, he1, one_mul]
      exact Hopf.Dual.ext fun x => (congrArg F (hf x)).trans (hF x)
    exact h ▸ hnil.map r
  · exact
      { incl := f
        point :=
          { toFun := fun g => (g : H)
            map_one' := GroupLike.val_one
            map_mul' := GroupLike.val_mul }
        isGroupLikeElem_point := fun g => g.2
        act := fun g => conjHom he.isHopfSubalgebra g fun a ha => he.conj_mem g ha
        point_mul_incl := fun g a => by
          rw [hf, hf, coe_conjHom]
          change (g : H) * a = (g : H) * a * HopfAlgebra.antipode k (g : H) * (g : H)
          rw [mul_assoc, mul_assoc, g.2.antipode_mul_cancel, mul_one]
        bijective := by
          constructor
          · intro u v huv
            funext γ
            refine hinj ?_
            have key : ∀ w : GroupLike k H → he.identityComponent,
                component (e γ) (∑ g, f (w g) * (g : H)) = f (w γ) * (γ : H) := fun w => by
              rw [map_sum, Finset.sum_eq_single γ]
              · rw [he.component_mul_point, mul_inv_cancel, hf]
                exact congrArg (· * (γ : H)) (w γ).2
              · intro g _ hne
                rw [he.component_mul_point, hf, ← ((w g).2 : component (e 1) (w g : H) = _),
                  he.component_component, if_neg, zero_mul]
                exact fun h => hne (mul_inv_eq_one.1 h.symm).symm
              · simp
            have h := congrArg (component (e γ)) huv
            simp only [MonoidHom.coe_mk, OneHom.coe_mk] at h
            rw [key, key] at h
            exact γ.2.isUnit.mul_left_injective h
          · intro a
            refine ⟨fun g => ⟨component (e g) a * ((g⁻¹ : GroupLike k H) : H), ?_⟩, ?_⟩
            · change component (e 1) _ = _
              rw [he.component_mul_point, he.component_component, if_pos (by group)]
            · conv_rhs => rw [← he.sum_component a]
              refine Finset.sum_congr rfl fun g _ => ?_
              simp only [MonoidHom.coe_mk, OneHom.coe_mk, hf]
              rw [mul_assoc, ← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one, mul_one] }

end GarsideBaxter.FiniteGeneration
