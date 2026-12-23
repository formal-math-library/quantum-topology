import Canon.Lemmas.AGS.QuantumTrace

/-!
# Monodromies by their entries

Let `H` be a Hopf algebra.  A monodromy with entries in a representation `L` of `H` is, for every
representation `τ` of `H`, a matrix with entries in `L` on which `H` acts as on the monodromies of a
graph algebra.

## Main results

* `AGS.existsUnique_monodromy_iff`: the monodromies are these families of matrices.
* `AGS.quantumCharacter_eq_sum_matrix`: the quantum characters are the traces of these matrices,
  with the factors of the source.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct Hopf

noncomputable section

namespace AGS

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

section Entries

/-- A map on the matrix units, after endomorphisms of both factors. -/
theorem map_coord_comp_tmul {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {i : Type*} [Fintype i] [DecidableEq i] (b : Module.Basis i k V)
    (f : Module.Dual k V ⊗[k] V →ₗ[k] W) (S T : Module.End k V) (p q : i) :
    f ((b.coord p ∘ₗ S) ⊗ₜ T (b q)) = ∑ s, ∑ s',
      (LinearMap.toMatrix b b S p s * LinearMap.toMatrix b b T s' q) • f (b.coord s ⊗ₜ b s') := by
  have h : b.coord p ∘ₗ S = ∑ s, LinearMap.toMatrix b b S p s • b.coord s :=
    b.ext fun s => by simp [LinearMap.sum_apply, LinearMap.toMatrix_apply, Finsupp.single_apply]
  have h' : T (b q) = ∑ s, LinearMap.toMatrix b b T s q • b s := by
    conv_lhs => rw [← b.sum_repr (T (b q))]
    simp [LinearMap.toMatrix_apply]
  rw [h, h', TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun s' _ => by rw [TensorProduct.smul_tmul_smul, map_smul]

variable {L : FDRep k H} {i : FDRep k H → Type*} [∀ V, Fintype (i V)] [∀ V, DecidableEq (i V)]
  (b : ∀ V : FDRep k H, Module.Basis (i V) k V.V)

/-- **Monodromies by their entries.**  Matrices `X V` with entries in a representation `L` of `H`
are the entries of a monodromy, and then of exactly one, if and only if
`ξ(X) = ∑ τ(S(ξ₁)) X τ(ξ₂)` for all `ξ` in `H`, where `τ` is the action on `V`. -/
theorem existsUnique_monodromy_iff (X : ∀ V, Matrix (i V) (i V) L.V) :
    (∃! M : Monodromy L, ∀ V p q,
      (M V).1 (((b V).coord p : Module.Dual k V.V) ⊗ₜ[k] b V q) = X V p q) ↔
      ∀ V ξ (T : Finset (H × H)), (Coalgebra.comul : H →ₗ[k] H ⊗[k] H) ξ = ∑ t ∈ T, t.1 ⊗ₜ t.2 →
        ∀ p q, L.ρ ξ (X V p q) = ∑ t ∈ T, ∑ s, ∑ s',
          (LinearMap.toMatrix (b V) (b V) (V.ρ (HopfAlgebra.antipode k t.1)) p s *
            LinearMap.toMatrix (b V) (b V) (V.ρ t.2) s' q) • X V s s' := by
  let B V := (b V).dualBasis.tensorProduct (b V)
  have hB V p q : B V (p, q) = (b V).coord p ⊗ₜ b V q := by
    simp [B, Module.Basis.tensorProduct_apply]
  have key V (f : Module.Dual k V.V ⊗[k] V.V →ₗ[k] L.V) {ξ} {T : Finset (H × H)}
      (hT : Coalgebra.comul (R := k) ξ = ∑ t ∈ T, t.1 ⊗ₜ t.2) p q :
      f (tensorRep (dualRep V.ρ) V.ρ ξ ((b V).coord p ⊗ₜ b V q)) = ∑ t ∈ T, ∑ s, ∑ s',
        (LinearMap.toMatrix (b V) (b V) (V.ρ (HopfAlgebra.antipode k t.1)) p s *
          LinearMap.toMatrix (b V) (b V) (V.ρ t.2) s' q) • f ((b V).coord s ⊗ₜ b V s') := by
    show f (Module.endTensorEndAlgHom (Algebra.TensorProduct.map (dualRep V.ρ) V.ρ
      (Coalgebra.comul (R := k) ξ)) _) = _
    rw [hT, map_sum, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun t _ => map_coord_comp_tmul (b V) f _ _ p q
  constructor
  · rintro ⟨M, hM, -⟩ V ξ T hT p q
    simp only [← hM]
    exact (LinearMap.congr_fun ((M V).2 ξ) _).symm.trans (key V _ hT p q)
  · intro h
    let f V := (B V).constr k fun x => X V x.1 x.2
    have hf V p q : f V ((b V).coord p ⊗ₜ b V q) = X V p q := by
      rw [← hB]
      exact (B V).constr_basis k _ (p, q)
    refine ⟨fun V => ⟨f V, fun ξ => (B V).ext fun x => ?_⟩, hf, fun M hM => funext fun V =>
      FDRep.hom_ext ((B V).ext fun x => ?_)⟩
    · obtain ⟨T, hT⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) ξ)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Prod.mk.eta (p := x), hB, hf, h V ξ T hT]
      refine (key V (f V) hT _ _).trans ?_
      simp only [hf]
    · rw [← Prod.mk.eta (p := x), hB]
      exact (hM V _ _).trans (hf V _ _).symm

end Entries

theorem Monodromy.scale_one {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (c : 𝟭 C ≅ 𝟭 C) {A : C} (M : Monodromy A) (V : C) :
    Monodromy.scale c 1 M V = (Vᘁ : C) ◁ c.hom.app V ≫ M V :=
  have h : (show Aut V from c.app V) ^ (1 : ℤ) = c.app V := zpow_one _
  congrArg (fun f : Aut V => (Vᘁ : C) ◁ f.hom ≫ M V) h

/-- **The quantum characters of Alekseev and Schomerus.**  Let `R` be the R-matrix and `v` the
ribbon element of a ribbon Hopf algebra, whose representations are braided by `R`, and let `κ` be a
square root of `v`, with the value `c` at the representation `τ`.  The quantum character at `τ` of
the matrix `X` is `c tr(X τ(g))`, where `g = u⁻¹ v`. -/
theorem quantumCharacter_eq_sum_matrix {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement k R v)
    [BraidedCategory (FDRep k H)] (hβ : ∀ V W : FDRep k H, (β_ V W).hom.1 =
      (TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W R)
    {κ : 𝟭 (FDRep k H) ≅ 𝟭 (FDRep k H)}
    (hκ : ∀ V : FDRep k H, (κ.hom.app V).1 ∘ₗ (κ.hom.app V).1 = V.ρ v)
    {L : FDRep k H} (X : Monodromy L) {V : FDRep k H} {c : k}
    (hc : (κ.hom.app V).1 = c • LinearMap.id) {i : Type*} [Fintype i] [DecidableEq i]
    (b : Module.Basis i k V.V) :
    (quantumCharacter κ X V).1 (1 : k) = c • ∑ p, ∑ q,
      LinearMap.toMatrix b b (V.ρ (Ring.inverse (drinfeldElement k R) * v)) q p •
        (X V).1 ((b.coord p : Module.Dual k V.V) ⊗ₜ[k] b q) := by
  have hθ (W : FDRep k H) : ((κ ≪≫ κ).symm.hom.app W).1 = W.ρ (Ring.inverse v) := by
    have h : W.ρ v ∘ₗ ((κ ≪≫ κ).symm.hom.app W).1 = LinearMap.id := by
      rw [← hκ]
      exact congrArg Subtype.val ((κ ≪≫ κ).inv_hom_id_app W)
    have h' : W.ρ (Ring.inverse v) ∘ₗ W.ρ v = LinearMap.id := by
      rw [← Module.End.mul_eq_comp, ← map_mul, Ring.inverse_mul_cancel _ hv.isUnit_ribbon, map_one]
      rfl
    rw [← LinearMap.id_comp ((κ ≪≫ κ).symm.hom.app W).1, ← h', LinearMap.comp_assoc, h,
      LinearMap.comp_id]
  have h : (Vᘁ : FDRep k H) ◁ κ.hom.app V = c • 𝟙 ((Vᘁ : FDRep k H) ⊗ V) := FDRep.hom_ext <| by
    show (κ.hom.app V).1.lTensor (Module.Dual k V.V) = _
    rw [hc, LinearMap.lTensor_smul, LinearMap.lTensor_id]
    rfl
  have hs : Monodromy.scale κ 1 X V = c • (show (Vᘁ : FDRep k H) ⊗ V ⟶ L from X V) := by
    rw [Monodromy.scale_one, h]
    exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (c • ·) (Category.id_comp _))
  have key : quantumCharacter κ X V = c • quantumTrace (κ ≪≫ κ).symm X V :=
    (congrArg (_ ≫ ·) hs).trans (Linear.comp_smul _ _ _ _ _ _)
  rw [key, ← quantumTrace_eq_sum_matrix hv hβ hθ X V b]
  rfl

end AGS
