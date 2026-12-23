import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.ClosedRealisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.Signature
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.MeyerCocycle.Proofs.IntersectionForm

/-!
# Meyer's cocycle on the stabiliser of the surface word

The classes of the loops of a marking identify `ℤ^(2g)` with the first homology of the closed
surface, equivariantly.  The intersection form pulls back to a form invariant under the stabiliser
of the surface word, and such a form is a multiple of `ω`; so Meyer's signature of the closed
surface pulls back to that of the matrices, up to sign.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.eq_smul_J_of_invariant`: invariant
  skew forms.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.exists_closedSignature`: the
  surjection to the closed mapping class group and the signature. -/

open CategoryTheory AlgebraicTopology Matrix Function

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

/-- The matrix of an automorphism read from the abelianised substitution. -/
theorem classMatrix_eq_of_linMap {β : Aut g} {a : Fin g ⊕ Fin g} {v : Fin g ⊕ Fin g →₀ ℤ}
    (h : FreeGroup.linMap β.toMonoidHom (Finsupp.single a 1) = v) (p : Fin g ⊕ Fin g) :
    classMatrix β p a = v p := by
  rw [Surface.Johnson.linMap_single] at h
  rw [← h, classMatrix]
  induction β (FreeGroup.of a) using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  | inv_of x _ => simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  | mul x y hx hy => simp [hx, hy]

/-- A skew form invariant under the action is a multiple of the standard one. -/
theorem eq_smul_J_of_invariant (hg : 1 ≤ g)
    {K : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hskew : Kᵀ = -K)
    (hinv : ∀ α : wordStabilizer g,
      (classMatrix (α : Aut g))ᵀ * K * classMatrix (α : Aut g) = K) :
    ∃ c : ℤ, K = c • Matrix.J (Fin g) ℤ := by
  -- a transvection along `u` at `a` gives the vanishing of the row of `u` off `a`
  have hrow : ∀ (β : Aut g), β ∈ wordStabilizer g → ∀ a u : Fin g ⊕ Fin g, a ≠ u →
      FreeGroup.linMap β.toMonoidHom (Finsupp.single a 1) =
        Finsupp.single a 1 + Finsupp.single u 1 →
      (∀ x, x ≠ a → FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1) = Finsupp.single x 1) →
      ∀ y, y ≠ a → K u y = 0 := by
    intro β hβ a u hau ha hrest y hy
    have h := congrFun (congrFun (hinv ⟨β, hβ⟩) a) y
    simp [Matrix.mul_apply, classMatrix_eq_of_linMap ha, classMatrix_eq_of_linMap (hrest y hy),
      Finsupp.single_apply, add_mul, Finset.sum_add_distrib] at h
    exact h
  have hA : ∀ i y, y ≠ .inr i → K (.inl i) y = 0 := fun i => by
    obtain ⟨β, hβ, -, ha, hrest⟩ := Surface.Johnson.exists_twist_right i
    exact hrow β hβ _ _ (by simp) ha hrest
  have hB : ∀ i y, y ≠ .inl i → K (.inr i) y = 0 := fun i => by
    obtain ⟨β, hβ, -, ha, hrest⟩ := Surface.Johnson.exists_twist_left i
    exact hrow β hβ _ _ (by simp) ha hrest
  have hswap : ∀ i, K (.inr i) (.inl i) = -K (.inl i) (.inr i) := fun i => by
    simpa using congrFun (congrFun hskew (.inl i)) (.inr i)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
  have hdiag : ∀ i : Fin (n + 1), K (.inl i) (.inr i) = K (.inl 0) (.inr 0) := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih =>
      obtain ⟨β, hβ, -, hlin⟩ := Surface.Johnson.exists_swap k
      have h := congrFun (congrFun (hinv ⟨β, hβ⟩) (.inl k.castSucc)) (.inr k.castSucc)
      simp [Matrix.mul_apply, classMatrix_eq_of_linMap (hlin _), Finsupp.single_apply] at h
      rw [h, ih]
  refine ⟨-K (.inl 0) (.inr 0), ?_⟩
  ext p q
  rcases p with i | i <;> rcases q with j | j
  · simp [Matrix.J, hA i (.inl j) (by simp)]
  · rcases eq_or_ne i j with rfl | h
    · simp [Matrix.J, hdiag]
    · simp [Matrix.J, hA i (.inr j) (by simpa using h.symm), h]
  · rcases eq_or_ne i j with rfl | h
    · simp [Matrix.J, hswap, hdiag]
    · simp [Matrix.J, hB i (.inl j) (by simpa using h.symm), h]
  · simp [Matrix.J, hB i (.inr j) (by simp)]

/-- Meyer's signature in forms that correspond up to a sign. -/
theorem meyerFormSig_transport {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {Ω₀ : LinearMap.BilinForm ℝ V} {Ω₁ : LinearMap.BilinForm ℝ W} (S : V ≃ₗ[ℝ] W)
    {c : ℤ} (hc : c = 1 ∨ c = -1) (hΩ : ∀ x y, Ω₁ (S x) (S y) = c * Ω₀ x y) {A B : V ≃ₗ[ℝ] V}
    {A' B' : W ≃ₗ[ℝ] W} (hA : ∀ x, A' (S x) = S (A x)) (hB : ∀ x, B' (S x) = S (B x)) :
    LinearMap.BilinForm.meyerFormSig Ω₁ A' B' = c * LinearMap.BilinForm.meyerFormSig Ω₀ A B := by
  have hA' : ∀ x, A'.symm (S x) = S (A.symm x) := fun x => by
    rw [LinearEquiv.symm_apply_eq, hA, LinearEquiv.apply_symm_apply]
  have hmap : (LinearMap.BilinForm.meyerSpace A B).map (S.prodCongr S).toLinearMap =
      LinearMap.BilinForm.meyerSpace A' B' := by
    ext ⟨u, v⟩
    obtain ⟨x, rfl⟩ := S.surjective u
    obtain ⟨y, rfl⟩ := S.surjective v
    rw [show (S x, S y) = (S.prodCongr S) (x, y) from rfl, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply, LinearMap.BilinForm.mem_meyerSpace,
      LinearMap.BilinForm.mem_meyerSpace]
    simp only [LinearEquiv.prodCongr_apply, hA', hB, ← map_add, ← map_sub, S.injective.eq_iff]
  let e := ((S.prodCongr S).submoduleMap (LinearMap.BilinForm.meyerSpace A B)).trans
    (LinearEquiv.ofEq _ _ hmap)
  have he : ∀ p, (LinearMap.BilinForm.meyerForm Ω₁ A' B').toQuadraticMap (e p) =
      (c : ℝ) * (LinearMap.BilinForm.meyerForm Ω₀ A B).toQuadraticMap p := fun p => by
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.meyerForm_apply]
    show Ω₁ (S _ + S _) (S _ - B' (S _)) = _
    rw [hB, ← map_add, ← map_sub, hΩ]
  rcases hc with rfl | rfl
  · have h : QuadraticMap.Equivalent (LinearMap.BilinForm.meyerForm Ω₀ A B).toQuadraticMap
        (LinearMap.BilinForm.meyerForm Ω₁ A' B').toQuadraticMap :=
      ⟨⟨e, fun p => by simpa using he p⟩⟩
    rw [LinearMap.BilinForm.meyerFormSig, LinearMap.BilinForm.meyerFormSig, h.sigPos_eq,
      h.sigNeg_eq, one_mul]
  · have h : QuadraticMap.Equivalent (-(LinearMap.BilinForm.meyerForm Ω₀ A B).toQuadraticMap)
        (LinearMap.BilinForm.meyerForm Ω₁ A' B').toQuadraticMap :=
      ⟨⟨e, fun p => by simpa using he p⟩⟩
    rw [LinearMap.BilinForm.meyerFormSig, LinearMap.BilinForm.meyerFormSig, ← h.sigPos_eq,
      ← h.sigNeg_eq, sigPos_neg, sigNeg_neg]
    ring

/-- **The closed surface read on the stabiliser of the surface word.** -/
theorem exists_closedSignature {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g) :
    ∃ Ψ : wordStabilizer g →* Surface.HomeoMod Sg.orientation (∅ : Set S), Surjective Ψ ∧
      (∀ α, Ψ α = 1 → ∃ w, ∀ z, (w * z * w⁻¹)⁻¹ * (α : Aut g)⁻¹ z ∈
        Subgroup.normalClosure {Surface.surfaceRelator g}) ∧
      ∀ b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)),
        Surface.IsSymplecticBasis Sg.orientation b → ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ α β,
          Surface.HomeoMod.homologySignature Sg.orientation b (Ψ α, Ψ β) = c * sigma α β := by
  classical
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have := Sg.isOfType.pathConnectedSpace
  obtain ⟨x, η, Ψ, hη, -, hΨ, hind, hker⟩ := exists_closedRealisation Sg hg
  refine ⟨Ψ, hΨ, hker, fun b hb => ?_⟩
  let cls : Additive (FundamentalGroup S x) →+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :=
    Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x
  let L : FreeGroup (Fin g ⊕ Fin g) → Fin g ⊕ Fin g → ℤ := fun z =>
    b.equivFun (cls (Additive.ofMul (η z)))
  have hL : ∀ y z, L (y * z) = L y + L z := fun y z => by
    simp only [L]
    rw [map_mul, ofMul_mul, map_add, map_add]
  let P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun p a => L (FreeGroup.of a) p
  have hP : ∀ z, L z = P *ᵥ cl z := fun z => by
    rw [eq_sum_of_additive L hL z]
    ext p
    simp [P, Matrix.mulVec, dotProduct, mul_comm]
  have hPsurj : Surjective P.mulVec := fun v => by
    obtain ⟨q, hq⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x
      (b.equivFun.symm v)
    obtain ⟨z, hz⟩ := hη q.toMul
    refine ⟨cl z, ?_⟩
    rw [← hP]
    show b.equivFun (cls (Additive.ofMul (η z))) = v
    rw [hz, show cls (Additive.ofMul q.toMul) = _ from hq, LinearEquiv.apply_symm_apply]
  obtain ⟨P', hP'⟩ : ∃ P', P * P' = 1 := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hPsurj
  let N : Surface.HomeoMod Sg.orientation (∅ : Set S) →
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun φ =>
    LinearMap.toMatrix b b (Surface.HomeoMod.homologyAction Sg.orientation φ)
  have hN : ∀ α : wordStabilizer g, N (Ψ α) * P = P * classMatrix (α : Aut g) := fun α => by
    obtain ⟨f, hf, p, hp⟩ := hind α
    refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← cl_of, ← hP, ← cl_apply, ← hP, hf]
    show LinearMap.toMatrix b b _ *ᵥ b.repr _ = b.repr _
    rw [LinearMap.toMatrix_mulVec_repr]
    congr 2
    rw [hp]
    refine Eq.trans ?_ (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ p
      (Additive.ofMul (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x
        (η (FreeGroup.of a))))).symm
    exact Hurewicz.loopClass_map _ _ _ _
  let K := Pᵀ * Matrix.J (Fin g) ℤ * P
  obtain ⟨c, hc⟩ := eq_smul_J_of_invariant (by omega) (K := K)
    (by simp [K, Matrix.transpose_mul, Matrix.J_transpose, Matrix.mul_assoc]) fun α => by
      have hS := SymplecticGroup.mem_iff'.1
        (Sg.toMatrix_homologyAction_mem_symplecticGroup hb (Ψ α))
      calc (classMatrix (α : Aut g))ᵀ * K * classMatrix (α : Aut g)
          = (P * classMatrix (α : Aut g))ᵀ * Matrix.J (Fin g) ℤ *
              (P * classMatrix (α : Aut g)) := by
            simp only [K, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Pᵀ * ((N (Ψ α))ᵀ * Matrix.J (Fin g) ℤ * N (Ψ α)) * P := by
            simp only [← hN, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = K := by rw [hS]
  have hP'' : P' * P = 1 := mul_eq_one_comm.1 hP'
  have hcu : IsUnit c := by
    have h : c • (P'ᵀ * Matrix.J (Fin g) ℤ * P') = Matrix.J (Fin g) ℤ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hc]
      simp only [K, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hP']
      rw [Matrix.mul_assoc _ P P', hP', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have h' := congrFun (congrFun h (.inl ⟨0, by omega⟩)) (.inr ⟨0, by omega⟩)
    exact isUnit_of_mul_isUnit_left (y := (P'ᵀ * Matrix.J (Fin g) ℤ * P') (.inl ⟨0, by omega⟩)
      (.inr ⟨0, by omega⟩)) (by rw [← smul_eq_mul, ← Matrix.smul_apply, h]; simp [Matrix.J])
  refine ⟨c, Int.isUnit_iff.1 hcu, fun α β => ?_⟩
  have hu : IsUnit (P.map (Int.castRingHom ℝ)) :=
    (IsUnit.of_mul_eq_one _ hP').map (Int.castRingHom ℝ).mapMatrix
  obtain ⟨u, hu⟩ := hu
  rw [Surface.meyerSignature_eq_meyerFormSig (Sg.toMatrix_homologyAction_mem_symplecticGroup hb)]
  refine meyerFormSig_transport (Matrix.linearEquivHom _ u) (Int.isUnit_iff.1 hcu) (fun v w => ?_)
    (fun v => ?_) fun v => ?_
  · have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
    simp only [Matrix.linearEquivHom_apply, hu, Matrix.meyerSymplecticForm,
      Matrix.toBilin'_apply', dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_mulVec]
    rw [← hJ, ← Matrix.transpose_map, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.mul_assoc,
      show Pᵀ * Matrix.J (Fin g) ℤ * P = c • Matrix.J (Fin g) ℤ from hc,
      Matrix.map_smul' _ c _ (map_mul (Int.castRingHom ℝ)), ← smul_neg, Matrix.vecMul_smul,
      smul_dotProduct]
    simp
  all_goals
    show ((N _).map (Int.castRingHom ℝ)) *ᵥ ((u : Matrix _ _ ℝ) *ᵥ v) =
      (u : Matrix _ _ ℝ) *ᵥ ((classMatrix _).map (Int.castRingHom ℝ) *ᵥ v)
    rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hN]
    rfl

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
