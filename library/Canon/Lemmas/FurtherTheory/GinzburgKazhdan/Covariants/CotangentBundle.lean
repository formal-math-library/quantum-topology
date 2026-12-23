/-
A Hamiltonian algebra of balanced functions with two factors is a cotangent bundle.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Cotangent

/-!
# The balanced functions with two factors as a cotangent bundle

A Hamiltonian structure on the balanced functions on `G² × S`, with the two groups acting by left
translations and the comoment maps `ξ ↦ s (Ad (g a)⁻¹ ξ)`, is that of `T*G` when the second factor
acts through the involution `θ`, provided that the functions of `g 0 * θ (g 1)⁻¹` commute.

## Main results

* `FurtherTheory.GinzburgKazhdan.isCotangent_of_algEquiv`: the statement above.
-/

noncomputable section

open HopfAlgebra WithConv ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- The comoment function of the left copy, as a function on `G × 𝔤*`. -/
theorem exists_restrictFibre_eq (ξ : G.LieAlg) : ∃ t : G.CotangentFunctions, ∀ g : G.Point,
    restrictFibre g t = SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ) := by
  obtain ⟨Φ, hΦ, -⟩ := PointDerivation.exists_adjointCoaction (k := ℂ) (H := G.functions)
  refine ⟨TensorProduct.map (antipode ℂ) (SymmetricAlgebra.ι ℂ G.LieAlg)
    (TensorProduct.comm ℂ _ _ (Φ ξ)), fun g ↦ ?_⟩
  rw [← hΦ]
  induction Φ ξ using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul η f => simp [restrictFibre, pointInv]

variable [Algebra.Smooth ℂ G.functions]

/-- When the points act on functions of the group by right translations, so do all forms. -/
theorem formAction_of_act_eq_rightShift {A : Type} [CommRing A] [Algebra ℂ A]
    {P : PoissonAlgebra ℂ A} (a : HamiltonianAction P G) (j : G.functions →ₐ[ℂ] A)
    (hj : ∀ g f, a.act g (j f) = j (rightShift g f)) (φ : G.functions →ₗ[ℂ] ℂ) (f : G.functions) :
    a.coaction.formAction φ (j f) =
      j (TensorProduct.rid ℂ G.functions (φ.lTensor G.functions (Coalgebra.comul f))) := by
  have hcoact : a.coaction.coact (j f) =
      Algebra.TensorProduct.map j (AlgHom.id ℂ G.functions) (Coalgebra.comul f) :=
    evalPoint_ext fun g ↦ by
      rw [HamiltonianAction.evalPoint_coact, evalPoint_map, hj]
      exact congrArg j (evalPoint_apply g (Coalgebra.comul f)).symm
  rw [RightComodule.formAction_apply, hcoact]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul u v => simp

/-- The conditions on the brackets with linear functions on the fibre follow from the comoment map
of the right copy. -/
theorem isCotangentTrivialization_of_comoment
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier}
    (hbase : ∀ f f', T.poisson.bracket (e (baseFunction f)) (e (baseFunction f')) = 0)
    (hlb : ∀ (g : G.Point) f, (T.action (.inl ())).act g (e (baseFunction f)) =
      e (baseFunction (leftShift (pointInv g) f)))
    (hlf : ∀ (g : G.Point) η, (T.action (.inl ())).act g (e (fibreFunction η)) =
      e (fibreFunction η))
    (hrb : ∀ (g : G.Point) f, (T.action (.inr ())).act g (e (baseFunction f)) =
      e (baseFunction (rightShift g f)))
    (hrf : ∀ (g : G.Point) η, (T.action (.inr ())).act g (e (fibreFunction η)) =
      e (fibreFunction (PointDerivation.adjoint g η)))
    (hl : ∀ (g : G.Point) (ξ : G.LieAlg),
      restrictFibre g (e.symm ((T.action (.inl ())).comoment ξ)) =
        SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ))
    (hr : ∀ η : G.LieAlg, (T.action (.inr ())).comoment η = -e (fibreFunction η)) :
    T.IsCotangentTrivialization e where
  bracket_base := hbase
  bracket_fibre_base η f := by
    let a : HamiltonianAction T.poisson G := T.action (.inr ())
    have h := (a.bracket_comoment η (e (baseFunction f))).trans (formAction_of_act_eq_rightShift a
      (e.toAlgHom.comp Algebra.TensorProduct.includeLeft) hrb _ f)
    rw [show a.comoment η = -e (fibreFunction η) from hr η, map_neg, LinearMap.neg_apply,
      neg_eq_iff_eq_neg] at h
    exact h
  bracket_fibre η η' := by
    let a : HamiltonianAction T.poisson G := T.action (.inr ())
    have h := a.comoment_lie η η'
    rw [show a.comoment η = -e (fibreFunction η) from hr η,
      show a.comoment η' = -e (fibreFunction η') from hr η',
      show a.comoment ⁅η, η'⁆ = -e (fibreFunction ⁅η, η'⁆) from hr _, map_neg, map_neg,
      LinearMap.neg_apply, neg_neg] at h
    exact h.symm
  act_left_base := hlb
  act_left_fibre := hlf
  act_right_base := hrb
  act_right_fibre := hrf
  comoment_left := hl
  comoment_right := hr

variable {S : Set (Module.Dual ℂ G.LieAlg)} {θ : GroupInvolution G} {κ : Type} [Finite κ]
  {x : (κ → ℂ) → G.LieAlg} [ConnectedSpace (PrimeSpectrum G.functions)]
  [LieAlgebra.IsSemisimple ℂ G.LieAlg]

/-- The isomorphism from the functions on `T*G` to the balanced functions with two factors. -/
def cotangentEquiv (hx : IsInvariantSection x)
    (hS : S = Set.range fun c ↦ killingForm ℂ G.LieAlg (x c))
    (hθ : ∀ (s : S) y, (∀ z, s.1 ⁅y, z⁆ = 0) → θ.lie y = -y) :
    G.CotangentFunctions ≃ₐ[ℂ] balancedFunctions S (Fin 2) :=
  AlgEquiv.ofBijective ((cotangentHom S θ).codRestrict _ (cotangentHom_mem_balancedFunctions hθ))
    ⟨fun _ _ h ↦ cotangentHom_injective hx hS (congrArg Subtype.val h), fun F ↦ by
      obtain ⟨t, ht⟩ := (mem_balancedFunctions_iff hx hS hθ).1 F.2
      exact ⟨t, Subtype.ext ht⟩⟩

/-- Its values. -/
theorem coe_cotangentEquiv (hx : IsInvariantSection x)
    (hS : S = Set.range fun c ↦ killingForm ℂ G.LieAlg (x c))
    (hθ : ∀ (s : S) y, (∀ z, s.1 ⁅y, z⁆ = 0) → θ.lie y = -y) (t : G.CotangentFunctions) :
    (cotangentEquiv hx hS hθ t : (Fin 2 → PointGroup G) → S → ℂ) = cotangentHom S θ t :=
  rfl

/-- **The balanced functions with two factors are a cotangent bundle.** -/
theorem isCotangent_of_algEquiv (hx : IsInvariantSection x)
    (hS : S = Set.range fun c ↦ killingForm ℂ G.LieAlg (x c))
    (hθ : ∀ (s : S) y, (∀ z, s.1 ⁅y, z⁆ = 0) → θ.lie y = -y)
    (hθS : ∀ (s : S) y, s.1 (θ.lie y) = -s.1 y) {X : HamiltonianAlgebra fun _ : Fin 2 ↦ G}
    (ε : X.carrier ≃ₐ[ℂ] balancedFunctions S (Fin 2))
    (hact : ∀ a g F g' s, (ε ((X.action a).act g F)).1 g' s =
      (ε F).1 (Pi.mulSingle a (toConv g)⁻¹ * g') s)
    (hμ : ∀ a ξ, (ε ((X.action a).comoment ξ)).1 = legMoment S a ξ)
    (hbase : ∀ f f', X.poisson.bracket (ε.symm (cotangentEquiv hx hS hθ (baseFunction f)))
      (ε.symm (cotangentEquiv hx hS hθ (baseFunction f'))) = 0)
    {u : Unit ⊕ Unit ≃ Fin 2} (hu : u (.inl ()) = 0) :
    (twist θ (X.reindex u) Sum.isRight).split.IsCotangent := by
  have hu' : u (.inr ()) = 1 := by
    have h : u (.inr ()) ≠ 0 := fun h ↦ by cases u.injective (h.trans hu.symm)
    omega
  let E : G.CotangentFunctions ≃ₐ[ℂ] X.carrier := (cotangentEquiv hx hS hθ).trans ε.symm
  have hE : ∀ t, (ε (E t)).1 = cotangentHom S θ t := fun t ↦
    congrArg Subtype.val (ε.apply_symm_apply _)
  have hext : ∀ F F' : X.carrier, (∀ g s, (ε F).1 g s = (ε F').1 g s) → F = F' := fun F F' h ↦
    ε.injective (Subtype.ext (funext₂ h))
  have hμE : ∀ a ξ t, cotangentHom S θ t = legMoment S a ξ → (X.action a).comoment ξ = E t :=
    fun a ξ t h ↦ hext _ _ fun g s ↦ by rw [hμ, hE, h]
  have h1 : ∀ (g : G.Point) f, (X.action 0).act g (E (baseFunction f)) =
      E (baseFunction (leftShift (pointInv g) f)) := fun g f ↦ hext _ _ fun g' s ↦ by
    rw [hact, hE, hE, cotangentHom_base, cotangentHom_base, apply_leftShift]
    simp [mul_assoc, toConv_pointInv]
  have h2 : ∀ (g : G.Point) η, (X.action 0).act g (E (fibreFunction η)) = E (fibreFunction η) :=
    fun g η ↦ hext _ _ fun g' s ↦ by
      rw [hact, hE, cotangentHom_fibre, cotangentHom_fibre]
      simp
  have h3 : ∀ (g : G.Point) f, (X.action 1).act (θ.point g) (E (baseFunction f)) =
      E (baseFunction (rightShift g f)) := fun g f ↦ hext _ _ fun g' s ↦ by
    rw [hact, hE, hE, cotangentHom_base, cotangentHom_base, apply_rightShift,
      show toConv (θ.point g) = pointHom θ (toConv g) from rfl]
    simp [mul_assoc]
  have h4 : ∀ (g : G.Point) η, (X.action 1).act (θ.point g) (E (fibreFunction η)) =
      E (fibreFunction (PointDerivation.adjoint g η)) := fun g η ↦ hext _ _ fun g' s ↦ by
    rw [hact, hE, hE, cotangentHom_fibre, cotangentHom_fibre,
      show toConv (θ.point g) = pointHom θ (toConv g) from rfl]
    simp only [Pi.mul_apply, Pi.mulSingle_eq_same, map_mul, map_inv, pointHom_pointHom,
      mul_inv_rev, inv_inv]
    rfl
  have h5 : ∀ (g : G.Point) ξ, restrictFibre g (E.symm ((X.action 0).comoment ξ)) =
      SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ) := fun g ξ ↦ by
    obtain ⟨t, ht⟩ := exists_restrictFibre_eq ξ
    rw [hμE 0 ξ t, E.symm_apply_apply, ht]
    refine funext₂ fun g s ↦ ?_
    change SymmetricAlgebra.lift _ (restrictFibre _ t) = _
    rw [ht, SymmetricAlgebra.lift_ι_apply]
    change s.1 (lieAdjointRepresentation ℂ G.functions (pointHom θ (g 1))⁻¹
      (lieAdjointRepresentation ℂ G.functions (g 0 * (pointHom θ (g 1))⁻¹)⁻¹ ξ)) = _
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv, inv_mul_cancel_left]
    rfl
  have h6 : ∀ η, (X.action 1).comoment (θ.lie η) = -E (fibreFunction η) := fun η ↦ by
    rw [hμE 1 (θ.lie η) (-fibreFunction η), map_neg]
    refine funext₂ fun g s ↦ ?_
    rw [map_neg, Pi.neg_apply, Pi.neg_apply, cotangentHom_fibre, ← hθS, ← map_inv]
    refine congrArg s.1 ((θ.lie_adjoint _ η).trans ?_)
    exact congrArg (fun g ↦ PointDerivation.adjoint g (θ.lie η)) (θ.point_point _)
  rw [← hu] at h1 h2 h5
  rw [← hu'] at h3 h4 h6
  have hr : ∀ (g : G.Point) F, (twistAction θ (X.action (u (.inr ())))).act g F =
      (X.action (u (.inr ()))).act (θ.point g) F := fun g ↦ DFunLike.congr_fun (twistAction_act ..)
  exact ⟨E, isCotangentTrivialization_of_comoment hbase h1 h2 (fun g f ↦ (hr g _).trans (h3 g f))
    (fun g η ↦ (hr g _).trans (h4 g η)) h5 h6⟩

end FurtherTheory.GinzburgKazhdan

end
