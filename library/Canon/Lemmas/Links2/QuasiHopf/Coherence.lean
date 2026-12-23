/-
Coherence of the tensor product of representations of a quasi-bialgebra.
-/
import Canon.Hopf.Representation
import Canon.Published2.QuasiHopf.Tensor

/-!
# Coherence of the tensor product of representations of a quasi-bialgebra

The associativity constraint of a quasi-bialgebra is a natural homomorphism of representations, and
it satisfies the pentagon and the triangle identity. Each of these facts is one of the laws of a
quasi-bialgebra, read in a tensor product of representations.
-/

open TensorProduct

namespace Published2.QuasiHopf

variable {k H V W X Y : Type*} [CommRing k] [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- A tensor product of two homomorphisms of representations of a quasi-bialgebra is a homomorphism
of the tensor products. -/
theorem map_isRepHom {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] (Q : Hopf.QuasiBialgebra k H) {ρ : H →ₐ[k] Module.End k V}
    {ρ' : H →ₐ[k] Module.End k V'} {σ : H →ₐ[k] Module.End k W} {σ' : H →ₐ[k] Module.End k W'}
    {f : V →ₗ[k] V'} {g : W →ₗ[k] W'} (hf : Hopf.IsRepHom ρ ρ' f) (hg : Hopf.IsRepHom σ σ' g) :
    Hopf.IsRepHom (tensorRep Q ρ σ) (tensorRep Q ρ' σ') (TensorProduct.map f g) :=
  fun a => map_comp_outerRep hf hg (Q.comul a)

/-- The associativity constraint is a homomorphism of representations. -/
theorem assoc_isRepHom (Q : Hopf.QuasiBialgebra k H) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) :
    Hopf.IsRepHom (tensorRep Q (tensorRep Q ρ σ) τ) (tensorRep Q ρ (tensorRep Q σ τ))
      (assoc Q ρ σ τ).toLinearMap := by
  intro a
  have h : tensorRep Q (tensorRep Q ρ σ) τ a = outerRep (outerRep ρ σ) τ
      (Algebra.TensorProduct.map Q.comul (AlgHom.id k H) (Q.comul a)) :=
    outerRep_comp (outerRep ρ σ) τ Q.comul (AlgHom.id k H) (Q.comul a)
  show (TensorProduct.assoc k V W X).toLinearMap ∘ₗ
      (outerRep (outerRep ρ σ) τ Q.associator.val * tensorRep Q (tensorRep Q ρ σ) τ a) =
    (tensorRep Q ρ (tensorRep Q σ τ) a ∘ₗ (TensorProduct.assoc k V W X).toLinearMap) ∘ₗ
      outerRep (outerRep ρ σ) τ Q.associator.val
  rw [h, ← map_mul, ← Q.comul_associator, map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    assoc_comp_comulLast]
  rfl

/-- The associativity constraint is natural in the three representations. -/
theorem assoc_naturality {V' W' X' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] [AddCommGroup X'] [Module k X'] (Q : Hopf.QuasiBialgebra k H)
    {ρ : H →ₐ[k] Module.End k V} {ρ' : H →ₐ[k] Module.End k V'} {σ : H →ₐ[k] Module.End k W}
    {σ' : H →ₐ[k] Module.End k W'} {τ : H →ₐ[k] Module.End k X} {τ' : H →ₐ[k] Module.End k X'}
    {f : V →ₗ[k] V'} {g : W →ₗ[k] W'} {h : X →ₗ[k] X'} (hf : Hopf.IsRepHom ρ ρ' f)
    (hg : Hopf.IsRepHom σ σ' g) (hh : Hopf.IsRepHom τ τ' h) :
    (assoc Q ρ' σ' τ').toLinearMap ∘ₗ TensorProduct.map (TensorProduct.map f g) h =
      TensorProduct.map f (TensorProduct.map g h) ∘ₗ (assoc Q ρ σ τ).toLinearMap := by
  show (TensorProduct.assoc k V' W' X').toLinearMap ∘ₗ
      (outerRep (outerRep ρ' σ') τ' Q.associator.val ∘ₗ
        TensorProduct.map (TensorProduct.map f g) h) =
    (TensorProduct.map f (TensorProduct.map g h) ∘ₗ (TensorProduct.assoc k V W X).toLinearMap) ∘ₗ
      outerRep (outerRep ρ σ) τ Q.associator.val
  rw [← map_comp_outerRep (map_comp_outerRep hf hg) hh, ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ _) (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- The action of `1 ⊗ x` on a fourfold tensor product is the action of `x` on the last three
factors. -/
theorem outerRep_one_tmul (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) (υ : H →ₐ[k] Module.End k Y) (x : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map LinearMap.id (outerRep (outerRep σ τ) υ x) ∘ₗ
        (TensorProduct.assoc k V (W ⊗[k] X) Y).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id =
      ((TensorProduct.assoc k V (W ⊗[k] X) Y).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id) ∘ₗ
        outerRep (outerRep (outerRep ρ σ) τ) υ (Algebra.TensorProduct.map
          (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k H))
          (AlgHom.id k H) x) := by
  induction x with
  | zero => simp only [map_zero, TensorProduct.map_zero_right, LinearMap.zero_comp,
      LinearMap.comp_zero]
  | tmul y c =>
    induction y with
    | zero => simp only [zero_tmul, map_zero, TensorProduct.map_zero_right, LinearMap.zero_comp,
        LinearMap.comp_zero]
    | tmul a b =>
      refine TensorProduct.ext_fourfold fun v w x y => ?_
      show v ⊗ₜ ((σ a w ⊗ₜ τ b x) ⊗ₜ υ c y) = ρ 1 v ⊗ₜ ((σ a w ⊗ₜ τ b x) ⊗ₜ υ c y)
      rw [map_one, Module.End.one_apply]
    | add y y' hy hy' => simp only [add_tmul, map_add, TensorProduct.map_add_right,
        LinearMap.add_comp, LinearMap.comp_add, hy, hy']
  | add x y hx hy => simp only [map_add, TensorProduct.map_add_right, LinearMap.add_comp,
      LinearMap.comp_add, hx, hy]

/-- The pentagon identity for the associativity constraint. -/
theorem pentagon (Q : Hopf.QuasiBialgebra k H) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) (υ : H →ₐ[k] Module.End k Y) :
    TensorProduct.map LinearMap.id (assoc Q σ τ υ).toLinearMap ∘ₗ
        (assoc Q ρ (tensorRep Q σ τ) υ).toLinearMap ∘ₗ
          TensorProduct.map (assoc Q ρ σ τ).toLinearMap LinearMap.id =
      (assoc Q ρ σ (tensorRep Q τ υ)).toLinearMap ∘ₗ
        (assoc Q (tensorRep Q ρ σ) τ υ).toLinearMap := by
  set Φ := Q.associator.val
  set T := outerRep (outerRep (outerRep ρ σ) τ) υ
  set R := (TensorProduct.assoc k V (W ⊗[k] X) Y).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id
  have h₁ : TensorProduct.map (assoc Q ρ σ τ).toLinearMap (LinearMap.id : Y →ₗ[k] Y) =
      TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id ∘ₗ
        T (Φ ⊗ₜ 1) := by
    rw [outerRep_tmul', map_one, ← TensorProduct.map_comp]
    rfl
  have h₂ : (assoc Q ρ (tensorRep Q σ τ) υ).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id =
      R ∘ₗ T (Algebra.TensorProduct.map (Hopf.comulLast H Q.comul) (AlgHom.id k H) Φ) := by
    refine (congrArg ((TensorProduct.assoc k V (W ⊗[k] X) Y).toLinearMap ∘ₗ ·)
      (map_comp_outerRep (ρ := (outerRep (outerRep ρ σ) τ).comp (Hopf.comulLast H Q.comul))
        (ρ' := outerRep ρ (tensorRep Q σ τ)) (σ := υ) (σ' := υ)
        (assoc_comp_comulLast Q.comul ρ σ τ) (fun _ => rfl) Φ).symm).trans ?_
    rw [← outerRep_comp (outerRep (outerRep ρ σ) τ) υ]
    rfl
  have h₃ : (assoc Q (tensorRep Q ρ σ) τ υ).toLinearMap =
      (TensorProduct.assoc k (V ⊗[k] W) X Y).toLinearMap ∘ₗ T (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map Q.comul (AlgHom.id k H)) (AlgHom.id k H) Φ) := by
    have h : outerRep (tensorRep Q ρ σ) τ = (outerRep (outerRep ρ σ) τ).comp
        (Algebra.TensorProduct.map Q.comul (AlgHom.id k H)) :=
      AlgHom.ext (outerRep_comp (outerRep ρ σ) τ Q.comul (AlgHom.id k H))
    rw [← outerRep_comp (outerRep (outerRep ρ σ) τ) υ, ← h]
    rfl
  have h₄ : (assoc Q ρ σ (tensorRep Q τ υ)).toLinearMap ∘ₗ
      (TensorProduct.assoc k (V ⊗[k] W) X Y).toLinearMap =
      (TensorProduct.assoc k V W (X ⊗[k] Y)).toLinearMap ∘ₗ
        (TensorProduct.assoc k (V ⊗[k] W) X Y).toLinearMap ∘ₗ
          T (Hopf.comulLast (H ⊗[k] H) Q.comul Φ) := by
    rw [assoc_comp_comulLast]
    rfl
  have h₅ : TensorProduct.map LinearMap.id (assoc Q σ τ υ).toLinearMap =
      TensorProduct.map LinearMap.id (TensorProduct.assoc k W X Y).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.id : V →ₗ[k] V) (outerRep (outerRep σ τ) υ Φ) := by
    rw [← TensorProduct.map_comp]
    rfl
  have h₆ : TensorProduct.map LinearMap.id (TensorProduct.assoc k W X Y).toLinearMap ∘ₗ R =
      (TensorProduct.assoc k V W (X ⊗[k] Y)).toLinearMap ∘ₗ
        (TensorProduct.assoc k (V ⊗[k] W) X Y).toLinearMap :=
    TensorProduct.ext_fourfold fun _ _ _ _ => rfl
  have h₇ : T (Hopf.comulLast (H ⊗[k] H) Q.comul Φ) ∘ₗ T (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map Q.comul (AlgHom.id k H)) (AlgHom.id k H) Φ) =
      T (Algebra.TensorProduct.map (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
        (AlgHom.id k H)) (AlgHom.id k H) Φ) ∘ₗ T (Algebra.TensorProduct.map
          (Hopf.comulLast H Q.comul) (AlgHom.id k H) Φ) ∘ₗ T (Φ ⊗ₜ 1) := by
    simp only [← Module.End.mul_eq_comp, ← map_mul, ← mul_assoc]
    exact congrArg T Q.pentagon
  have h₈ : TensorProduct.map LinearMap.id (outerRep (outerRep σ τ) υ Φ) ∘ₗ R =
      R ∘ₗ T (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        Algebra.TensorProduct.includeRight (AlgHom.id k H)) (AlgHom.id k H) Φ) :=
    outerRep_one_tmul ρ σ τ υ Φ
  rw [h₁, h₃, h₅, ← LinearMap.comp_assoc (T (Φ ⊗ₜ 1)), h₂, ← LinearMap.comp_assoc _ _ (assoc Q ρ σ
    (tensorRep Q τ υ)).toLinearMap, h₄]
  simp only [LinearMap.comp_assoc]
  rw [h₇, ← LinearMap.comp_assoc _ R, h₈, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ R, h₆,
    LinearMap.comp_assoc]

/-- The isomorphism from `k ⊗ V` to `V` takes the action of `x`, where the first factor of `H ⊗ H`
acts through `ε`, to the action of `(ε ⊗ id)(x)`. -/
theorem lid_comp_outerRep (ε : H →ₐ[k] k) (ρ : H →ₐ[k] Module.End k V) (x : H ⊗[k] H) :
    (TensorProduct.lid k V).toLinearMap ∘ₗ outerRep ((Algebra.lmul k k).comp ε) ρ x =
      ρ (Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map ε (AlgHom.id k H) x)) ∘ₗ
        (TensorProduct.lid k V).toLinearMap := by
  induction x with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul a b =>
    refine TensorProduct.ext' fun c v => ?_
    show (ε a * c) • ρ b v = ρ (ε a • b) (c • v)
    rw [map_smul, map_smul, LinearMap.smul_apply, mul_smul, smul_comm]
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The isomorphism from `V ⊗ k` to `V` takes the action of `x`, where the second factor of `H ⊗ H`
acts through `ε`, to the action of `(id ⊗ ε)(x)`. -/
theorem rid_comp_outerRep (ε : H →ₐ[k] k) (ρ : H →ₐ[k] Module.End k V) (x : H ⊗[k] H) :
    (TensorProduct.rid k V).toLinearMap ∘ₗ outerRep ρ ((Algebra.lmul k k).comp ε) x =
      ρ (Algebra.TensorProduct.rid k k H (Algebra.TensorProduct.map (AlgHom.id k H) ε x)) ∘ₗ
        (TensorProduct.rid k V).toLinearMap := by
  induction x with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul a b =>
    refine TensorProduct.ext' fun v c => ?_
    show (ε b * c) • ρ a v = ρ (ε b • a) (c • v)
    rw [map_smul, map_smul, LinearMap.smul_apply, mul_smul, smul_comm]
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The triangle identity for the associativity constraint. -/
theorem triangle (Q : Hopf.QuasiBialgebra k H) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) :
    TensorProduct.map LinearMap.id (TensorProduct.lid k W).toLinearMap ∘ₗ
        (assoc Q ρ ((Algebra.lmul k k).comp Q.counit) σ).toLinearMap =
      TensorProduct.map (TensorProduct.rid k V).toLinearMap LinearMap.id := by
  have h : TensorProduct.map LinearMap.id (TensorProduct.lid k W).toLinearMap ∘ₗ
        (TensorProduct.assoc k V k W).toLinearMap =
      TensorProduct.map (TensorProduct.rid k V).toLinearMap LinearMap.id :=
    TensorProduct.ext_threefold fun v c w => (TensorProduct.smul_tmul c v w).symm
  refine (congrArg (· ∘ₗ outerRep (outerRep ρ ((Algebra.lmul k k).comp Q.counit)) σ
    Q.associator.val) h).trans ?_
  refine (map_comp_outerRep (ρ := outerRep ρ ((Algebra.lmul k k).comp Q.counit))
    (ρ' := ρ.comp ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit))) (σ := σ) (σ' := σ)
    (rid_comp_outerRep Q.counit ρ) (fun _ => rfl) Q.associator.val).trans ?_
  refine (congrArg (· ∘ₗ _) ((outerRep_comp ρ σ _ (AlgHom.id k H) _).trans
    (congrArg (outerRep ρ σ) Q.counit_associator))).trans ?_
  rw [map_one]
  rfl

end Published2.QuasiHopf
