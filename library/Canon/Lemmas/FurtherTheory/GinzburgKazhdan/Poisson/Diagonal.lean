/-
The functions on the power of a bundle over a slice that descend to balanced functions.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SymplecticQuotient
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Poisson.Power
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Poisson

/-!
# Balanced functions as a coisotropic reduction

For a Kostant slice `S` the set `G^α × S` of the points of `(G × S)^α` with equal components in `S`
is coisotropic.  A function on it is balanced exactly when it extends to a function on `(G × S)^α`
whose Hamiltonian field is tangent to `G^α × S`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.diagonalRestrict`: the restriction of functions to `G^α × S`.
* `FurtherTheory.GinzburgKazhdan.diagonalLift a`: the extension that reads the component in `S` off
  the factor `a`.

## Main results

* `FurtherTheory.GinzburgKazhdan.diagonalRestrict_mem_balancedFunctions`,
  `FurtherTheory.GinzburgKazhdan.diagonalLift_mem_tangent`: the two halves of the criterion.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {α : Type}

/-- The point of `(G × S)^α` with equal components in `S`. -/
def diagonalPoint (g : α → PointGroup G) (s : S) (a : α) : PointGroup G × S :=
  (g a, s)

/-- A function on `G × S`, read off one factor. -/
theorem bundleMap_mem_regularFunctions (a : α) (x : G.CotangentFunctions) :
    (fun g s ↦ (bundleMap S x).1 (g a, s) : (α → PointGroup G) → S → ℂ) ∈
      regularFunctions S α := by
  have hx : x ∈ Algebra.adjoin ℂ
      (Set.range (baseFunction (G := G)) ∪ Set.range (fibreFunction (G := G))) := by
    rw [adjoin_cotangentFunctions]
    exact Algebra.mem_top
  simp only [bundleMap_apply]
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ | ⟨η, rfl⟩ := hx
    · simpa only [cotangentEval_baseFunction] using leg_mem_regularFunctions a f
    · simpa only [cotangentEval_fibreFunction] using linear_mem_regularFunctions η
  | algebraMap c =>
    simp only [AlgHom.commutes]
    exact algebraMap_mem _ c
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    simp only [map_mul]
    exact mul_mem hx hy

variable (S α) in
/-- The restriction of functions on `(G × S)^α` to `G^α × S`. -/
def diagonalRestrict : powerFunctions α (bundleFunctions S) →ₐ[ℂ] regularFunctions S α :=
  ((AlgHom.pi fun g ↦ AlgHom.pi fun s ↦ Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (diagonalPoint g s)).comp
    (powerFunctions α (bundleFunctions S)).val).codRestrict _ fun F ↦ by
      let r : ((α → PointGroup G × S) → ℂ) →ₐ[ℂ] ((α → PointGroup G) → S → ℂ) :=
        AlgHom.pi fun g ↦ AlgHom.pi fun s ↦ Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (diagonalPoint g s)
      have h : powerFunctions α (bundleFunctions S) ≤ (regularFunctions S α).comap r := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨⟨a, F⟩, rfl⟩
        obtain ⟨x, rfl⟩ := bundleMap_surjective F
        exact bundleMap_mem_regularFunctions a x
      exact h F.2

/-- The values of a restriction. -/
theorem diagonalRestrict_apply (F : powerFunctions α (bundleFunctions S)) (g : α → PointGroup G)
    (s : S) : (diagonalRestrict S α F).1 g s = F.1 (diagonalPoint g s) :=
  rfl

variable (S) in
/-- The extension of functions on `G^α × S` to `(G × S)^α` that reads the component in `S` off the
factor `a`. -/
def diagonalLift (a : α) : regularFunctions S α →ₐ[ℂ] powerFunctions α (bundleFunctions S) :=
  ((AlgHom.pi fun y : α → PointGroup G × S ↦ (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (y a).2).comp
      (Pi.evalAlgHom ℂ (fun _ ↦ S → ℂ) fun b ↦ (y b).1)).comp
    (regularFunctions S α).val).codRestrict _ fun F ↦ by
      let r : ((α → PointGroup G) → S → ℂ) →ₐ[ℂ] ((α → PointGroup G × S) → ℂ) :=
        AlgHom.pi fun y ↦ (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (y a).2).comp
          (Pi.evalAlgHom ℂ (fun _ ↦ S → ℂ) fun b ↦ (y b).1)
      have h : regularFunctions S α ≤ (powerFunctions α (bundleFunctions S)).comap r := by
        refine Algebra.adjoin_le ?_
        rintro _ (⟨⟨b, f⟩, rfl⟩ | ⟨ξ, rfl⟩)
        · have h := (factorFunction b (bundleMap S (baseFunction f))).2
          rwa [show (factorFunction b (bundleMap S (baseFunction f))).1 =
            fun y ↦ (y b).1.ofConv f from
            funext fun y ↦ cotangentEval_baseFunction _ _ _] at h
        · have h := (factorFunction a (bundleMap S (fibreFunction ξ))).2
          rwa [show (factorFunction a (bundleMap S (fibreFunction ξ))).1 = fun y ↦ (y a).2.1 ξ from
            funext fun y ↦ cotangentEval_fibreFunction _ _ _] at h
      exact h F.2

variable (S) in
/-- An element of the Lie algebra as a function of the factor `a`. -/
abbrev factorLinear (a : α) (ξ : G.LieAlg) : powerFunctions α (bundleFunctions S) :=
  factorFunction a (bundleMap S (fibreFunction ξ))

/-- On `G^α × S` the factors see the same element of the Lie algebra. -/
theorem diagonalRestrict_factorLinear (a b : α) (ξ : G.LieAlg) :
    diagonalRestrict S α (factorLinear S a ξ) = diagonalRestrict S α (factorLinear S b ξ) :=
  Subtype.ext (funext fun _ ↦ funext fun _ ↦ (cotangentEval_fibreFunction _ _ _).trans
    (cotangentEval_fibreFunction _ _ _).symm)

/-- A change of one factor of a point of `G^α × S`. -/
theorem update_diagonalPoint [DecidableEq α] (g : α → PointGroup G) (s : S) (a : α)
    (k : PointGroup G) : Function.update (diagonalPoint g s) a (k, s) =
      diagonalPoint (Function.update g a k) s := by
  ext1 b
  rcases eq_or_ne b a with rfl | h
  · simp [diagonalPoint]
  · simp [diagonalPoint, h]

/-- A right translation of one factor changes this factor. -/
theorem mul_mulSingle_eq_update [DecidableEq α] (g : α → PointGroup G) (a : α)
    (k : PointGroup G) : g * Pi.mulSingle a k = Function.update g a (g a * k) := by
  ext1 b
  rcases eq_or_ne b a with rfl | h
  · simp
  · simp [h]

variable [Fintype α] [DecidableEq α] [IsSemisimple ℂ G.LieAlg] [Algebra.Smooth ℂ G.functions]
  {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)

/-- The Poisson bracket of the functions on `(G × S)^α`. -/
abbrev bundlePowerPoisson (α : Type) [Fintype α] [DecidableEq α] :
    PoissonAlgebra ℂ (powerFunctions α (bundleFunctions (kostantSlice hehf))) :=
  powerPoisson _ (bundlePoisson hehf)

/-- At a point of `G^α × S` the Hamiltonian field of an element of the Lie algebra, as a function of
the factor `a`, is a right translation of this factor. -/
theorem bracket_factorLinear {ξ x u : G.LieAlg} {s : kostantSlice hehf} (hξ : ξ = x + ⁅f, u⁆)
    (hx : ∀ y, s.1 ⁅x, y⁆ = 0) (a : α)
    (F : powerFunctions α (bundleFunctions (kostantSlice hehf))) (g : α → PointGroup G) :
    ((bundlePowerPoisson hehf α).bracket (factorLinear _ a ξ) F).1 (diagonalPoint g s) =
      -legDerivative x a (diagonalRestrict _ α F).1 g s := by
  rw [powerPoisson_factorFunction]
  refine (bundlePoisson_linear hehf hξ hx _ (g a)).trans
    (congrArg _ (congrArg _ (funext fun k ↦ ?_)))
  rw [restrictFactor_apply, update_diagonalPoint, diagonalRestrict_apply, mul_mulSingle_eq_update]

/-- The functions on `(G × S)^α` whose Hamiltonian fields are tangent to `G^α × S`. -/
abbrev tangentFunctions (α : Type) [Fintype α] [DecidableEq α] :
    Subalgebra ℂ (powerFunctions α (bundleFunctions (kostantSlice hehf))) :=
  HamiltonianAction.tangentSubalgebra (bundlePowerPoisson hehf α)
    (RingHom.ker (diagonalRestrict (kostantSlice hehf) α))

/-- A function with tangent Hamiltonian field restricts to a balanced function. -/
theorem diagonalRestrict_mem_balancedFunctions
    {F : powerFunctions α (bundleFunctions (kostantSlice hehf))}
    (hF : F ∈ tangentFunctions hehf α) :
    (diagonalRestrict _ α F).1 ∈ balancedFunctions (kostantSlice hehf) α := by
  refine ⟨(diagonalRestrict _ α F).2, fun s x hx g a b ↦ ?_⟩
  have h := RingHom.mem_ker.1 (hF (factorLinear _ a x - factorLinear _ b x) (RingHom.mem_ker.2 (by
    rw [map_sub, diagonalRestrict_factorLinear a b, sub_self])))
  have h' := congrFun (congrFun (congrArg Subtype.val h) g) s
  have hxx : x = x + ⁅f, 0⁆ := by rw [lie_zero, add_zero]
  rw [map_sub, map_sub] at h'
  have h₁ := bracket_factorLinear hehf hxx hx a F g
  have h₂ := bracket_factorLinear hehf hxx hx b F g
  rw [PoissonAlgebra.bracket_swap] at h₁ h₂
  exact (neg_injective h₁).symm.trans ((sub_eq_zero.1 h').trans (neg_injective h₂))

/-- A balanced function extends to a function with tangent Hamiltonian field. -/
theorem diagonalLift_mem_tangent (a : α) {F : regularFunctions (kostantSlice hehf) α}
    (hF : F.1 ∈ balancedFunctions (kostantSlice hehf) α) :
    diagonalLift _ a F ∈ tangentFunctions hehf α := by
  intro i hi
  refine RingHom.mem_ker.2 (Subtype.ext (funext fun g ↦ funext fun s ↦ ?_))
  let P := bundlePowerPoisson hehf α
  let r := (diagonalLift _ a).comp (diagonalRestrict (kostantSlice hehf) α)
  let D : powerFunctions α (bundleFunctions (kostantSlice hehf)) → ℂ := fun φ ↦
    (P.bracket (diagonalLift _ a F) φ).1 (diagonalPoint g s)
  have hmul : ∀ φ ψ, D (φ * ψ) = D φ * ψ.1 (diagonalPoint g s) + φ.1 (diagonalPoint g s) * D ψ :=
    fun φ ψ ↦ congrFun (congrArg Subtype.val (P.leibniz _ φ ψ)) _
  have hadd : ∀ φ ψ, D (φ + ψ) = D φ + D ψ :=
    fun φ ψ ↦ congrFun (congrArg Subtype.val (map_add (P.bracket _) φ ψ)) _
  let W : Subalgebra ℂ (powerFunctions α (bundleFunctions (kostantSlice hehf))) :=
    { carrier := {φ | D (r φ) = D φ}
      mul_mem' := fun {φ ψ} (hφ : D (r φ) = D φ) (hψ : D (r ψ) = D ψ) ↦ by
        change D (r (φ * ψ)) = D (φ * ψ)
        rw [map_mul, hmul, hmul, hφ, hψ]
        rfl
      add_mem' := fun {φ ψ} (hφ : D (r φ) = D φ) (hψ : D (r ψ) = D ψ) ↦ by
        change D (r (φ + ψ)) = D (φ + ψ)
        rw [map_add, hadd, hadd, hφ, hψ]
      algebraMap_mem' := fun c ↦ congrArg D (r.commutes c) }
  have hlin : ∀ ξ b, D (factorLinear _ a ξ) = D (factorLinear _ b ξ) := fun ξ b ↦ by
    obtain ⟨x, u, hξ, hx⟩ := exists_centraliser_add hehf s ξ
    have h₁ := bracket_factorLinear hehf hξ hx a (diagonalLift _ a F) g
    have h₂ := bracket_factorLinear hehf hξ hx b (diagonalLift _ a F) g
    rw [PoissonAlgebra.bracket_swap] at h₁ h₂
    exact (neg_injective h₁).trans ((hF.2 s x hx g a b).trans (neg_injective h₂).symm)
  have hW : ∀ b x, factorFunction b (bundleMap _ x) ∈ W := fun b x ↦ by
    have h : ⊤ ≤ W.comap ((factorFunction b).comp (bundleMap (kostantSlice hehf))) := by
      rw [← adjoin_cotangentFunctions, Algebra.adjoin_le_iff]
      rintro _ (⟨f, rfl⟩ | ⟨ξ, rfl⟩)
      · refine congrArg D (Subtype.ext (funext fun y ↦ ?_))
        exact (cotangentEval_baseFunction _ _ _).trans (cotangentEval_baseFunction _ _ _).symm
      · refine Eq.trans (congrArg D (Subtype.ext (funext fun y ↦ ?_))) (hlin ξ b)
        exact (cotangentEval_fibreFunction _ _ _).trans (cotangentEval_fibreFunction _ _ _).symm
    exact h (Algebra.mem_top (x := x))
  have hi' : i ∈ W := by
    have h : ⊤ ≤ W := by
      rw [← adjoin_factorFunction, Algebra.adjoin_le_iff]
      rintro _ ⟨⟨b, F⟩, rfl⟩
      obtain ⟨x, rfl⟩ := bundleMap_surjective F
      exact hW b x
    exact h Algebra.mem_top
  refine (show D (r i) = D i from hi').symm.trans ?_
  have h0 : r i = 0 := (congrArg (diagonalLift _ a) (RingHom.mem_ker.1 hi)).trans (map_zero _)
  rw [h0]
  exact congrFun (congrArg Subtype.val (map_zero (P.bracket _))) _

end FurtherTheory.GinzburgKazhdan
