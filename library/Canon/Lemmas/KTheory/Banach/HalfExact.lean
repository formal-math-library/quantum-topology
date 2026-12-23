/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Average

/-!
# Half exactness of equivariant `K_0`

For a short exact sequence of Banach algebras with continuous actions of a compact group, a
class whose image in the quotient vanishes comes from the ideal.  An invertible intertwiner `w`
over the quotient, added to its inverse, is a product of four elementary matrices, which lift by
averaging.

## Main results

* `KTheory.AlgAction.k0Map_comp_eq_zero`: the composite of the two homomorphisms is zero.
* `KTheory.AlgAction.exists_k0Map_eq_of_k0Map_eq_zero`: half exactness.
-/

open Matrix

namespace KTheory

variable {G : Type*} [Group G]

section Elementary

variable {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι ℂ}

/-- An upper elementary block matrix. -/
def upperBlock (u : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 1 u 0 1

/-- A lower elementary block matrix. -/
def lowerBlock (u : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 1 0 u 1

/-- The lift of `diag (u, v)`: the product of four elementary matrices, for `v` the inverse of
`u`. -/
def diagLift (u v : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  upperBlock u * lowerBlock (-v) * upperBlock u * fromBlocks 0 (-1) 1 0

/-- The inverse of the lift. -/
def diagLiftInv (u v : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 0 1 (-1) 0 * upperBlock (-u) * lowerBlock v * upperBlock (-u)

omit [Fintype ι] [DecidableEq ι] in
/-- The negative of an intertwiner is an intertwiner. -/
theorem Intertwines.neg [Fintype ι] {π : G → Matrix ι ι ℂ} {u : Matrix ι ι R}
    (hu : Intertwines σ π π u) : Intertwines σ π π (-u) := fun g => by
  have h : (-u).map (σ g) = -u.map (σ g) := by
    ext i j
    simp
  rw [h, Matrix.mul_neg, Matrix.neg_mul, hu g]

/-- The lift is an intertwiner, for intertwiners `u` and `v`. -/
theorem intertwines_diagLift {u v : Matrix ι ι R} (hu : Intertwines σ ρ ρ u)
    (hv : Intertwines σ ρ ρ v) :
    Intertwines σ (blockRep ρ ρ) (blockRep ρ ρ) (diagLift u v) :=
  (((intertwines_one.fromBlocks hu intertwines_zero intertwines_one).mul
    (intertwines_one.fromBlocks intertwines_zero hv.neg intertwines_one)).mul
    (intertwines_one.fromBlocks hu intertwines_zero intertwines_one)).mul
    (intertwines_zero.fromBlocks intertwines_one.neg intertwines_one intertwines_zero)

/-- The inverse of the lift is an intertwiner, for intertwiners `u` and `v`. -/
theorem intertwines_diagLiftInv {u v : Matrix ι ι R} (hu : Intertwines σ ρ ρ u)
    (hv : Intertwines σ ρ ρ v) :
    Intertwines σ (blockRep ρ ρ) (blockRep ρ ρ) (diagLiftInv u v) :=
  (((intertwines_zero.fromBlocks intertwines_one intertwines_one.neg intertwines_zero).mul
    (intertwines_one.fromBlocks hu.neg intertwines_zero intertwines_one)).mul
    (intertwines_one.fromBlocks intertwines_zero hv intertwines_one)).mul
    (intertwines_one.fromBlocks hu.neg intertwines_zero intertwines_one)

omit [Algebra ℂ R] in
/-- The lift is invertible on the right. -/
theorem diagLift_mul_diagLiftInv (u v : Matrix ι ι R) : diagLift u v * diagLiftInv u v = 1 := by
  have h₁ : ∀ x : Matrix ι ι R, upperBlock x * upperBlock (-x) = 1 := fun x => by
    simp [upperBlock, fromBlocks_multiply]
  have h₂ : ∀ x : Matrix ι ι R, lowerBlock (-x) * lowerBlock x = 1 := fun x => by
    simp [lowerBlock, fromBlocks_multiply]
  have h₃ : fromBlocks (0 : Matrix ι ι R) (-1) 1 (0 : Matrix ι ι R) *
      fromBlocks (0 : Matrix ι ι R) 1 (-1) (0 : Matrix ι ι R) = 1 := by
    simp [fromBlocks_multiply]
  simp only [diagLift, diagLiftInv, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fromBlocks (0 : Matrix ι ι R) (-1) 1 (0 : Matrix ι ι R)), h₃, Matrix.one_mul,
    ← Matrix.mul_assoc (upperBlock u) (upperBlock (-u)), h₁, Matrix.one_mul,
    ← Matrix.mul_assoc (lowerBlock (-v)), h₂, Matrix.one_mul, h₁]

omit [Algebra ℂ R] in
/-- The lift is invertible on the left. -/
theorem diagLiftInv_mul_diagLift (u v : Matrix ι ι R) : diagLiftInv u v * diagLift u v = 1 := by
  have h₁ : ∀ x : Matrix ι ι R, upperBlock (-x) * upperBlock x = 1 := fun x => by
    simp [upperBlock, fromBlocks_multiply]
  have h₂ : ∀ x : Matrix ι ι R, lowerBlock x * lowerBlock (-x) = 1 := fun x => by
    simp [lowerBlock, fromBlocks_multiply]
  have h₃ : fromBlocks (0 : Matrix ι ι R) 1 (-1) (0 : Matrix ι ι R) *
      fromBlocks (0 : Matrix ι ι R) (-1) 1 (0 : Matrix ι ι R) = 1 := by
    simp [fromBlocks_multiply]
  simp only [diagLift, diagLiftInv, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (upperBlock (-u)) (upperBlock u), h₁, Matrix.one_mul,
    ← Matrix.mul_assoc (lowerBlock v), h₂, Matrix.one_mul,
    ← Matrix.mul_assoc (upperBlock (-u)), h₁, Matrix.one_mul, h₃]

omit [Algebra ℂ R] in
/-- For mutually inverse matrices the lift is their block sum. -/
theorem diagLift_eq {u v : Matrix ι ι R} (h₁ : v * u = 1) (h₂ : u * v = 1) :
    diagLift u v = fromBlocks u 0 0 v := by
  simp [diagLift, upperBlock, lowerBlock, fromBlocks_multiply, h₁, h₂]

omit [Algebra ℂ R] in
/-- For mutually inverse matrices the inverse of the lift is the block sum the other way. -/
theorem diagLiftInv_eq {u v : Matrix ι ι R} (h₁ : v * u = 1) (h₂ : u * v = 1) :
    diagLiftInv u v = fromBlocks v 0 0 u := by
  simp [diagLiftInv, upperBlock, lowerBlock, fromBlocks_multiply, h₁, h₂]

variable {S : Type*} [Ring S] [Algebra ℂ S]

omit [Fintype ι] in
/-- A map of algebras maps the lift to the lift. -/
theorem map_diagLift [Fintype ι] (f : R →ₐ[ℂ] S) (u v : Matrix ι ι R) :
    (diagLift u v).map f = diagLift (u.map f) (v.map f) := by
  have hn : ∀ x : Matrix ι ι R, (-x).map f = -x.map f := fun x => by
    ext i j
    simp
  simp [diagLift, upperBlock, lowerBlock, Matrix.map_mul, fromBlocks_map, hn, Matrix.map_one]

omit [Fintype ι] in
/-- A map of algebras maps the inverse of the lift to the inverse of the lift. -/
theorem map_diagLiftInv [Fintype ι] (f : R →ₐ[ℂ] S) (u v : Matrix ι ι R) :
    (diagLiftInv u v).map f = diagLiftInv (u.map f) (v.map f) := by
  have hn : ∀ x : Matrix ι ι R, (-x).map f = -x.map f := fun x => by
    ext i j
    simp
  simp [diagLiftInv, upperBlock, lowerBlock, Matrix.map_mul, fromBlocks_map, hn, Matrix.map_one]

end Elementary

namespace AlgAction

variable [TopologicalSpace G] {I A B : Type*}
  [NonUnitalNormedRing I] [NormedSpace ℂ I] [IsScalarTower ℂ I I] [SMulCommClass ℂ I I]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {η : AlgAction G I} {α : AlgAction G A} {β : AlgAction G B}
  {j : I →ₙₐ[ℂ] A} {p : A →ₙₐ[ℂ] B}

/-- The composite of an equivariant pair of maps with composite zero induces zero. -/
theorem k0Map_comp_eq_zero (hj : η.IsEquivariant α j) (hp : α.IsEquivariant β p)
    (h : ∀ x, p (j x) = 0) (y : η.k0) : k0Map p hp (k0Map j hj y) = 0 := by
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass y
  rw [k0Map_relClass, k0Map_relClass]
  refine relClass_eq_zero_of_scalarPart_eq _ _ _ (Matrix.ext fun i k => ?_)
  ext <;> simp [scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl, h]

/-- **Half exactness**: for a short exact sequence of Banach algebras with actions of a compact
group, a class that vanishes over the quotient comes from the ideal. -/
theorem exists_k0Map_eq_of_k0Map_eq_zero [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace A]
    [CompleteSpace B] (hj : η.IsEquivariant α j) (hp : α.IsEquivariant β p)
    (hjinj : Function.Injective j) (hpc : Continuous p) (hpsurj : Function.Surjective p)
    (hexact : ∀ a, p a = 0 → ∃ x, j x = a) {x : α.k0} (hx : k0Map p hp x = 0) :
    ∃ y : η.k0, k0Map j hj y = x := by
  borelize G
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass x
  rw [k0Map_relClass, relClass_eq_zero_iff] at hx
  obtain ⟨m, θ, hθ, w, w', hw, hw', h₁, h₂, -, hconj⟩ := hx
  let Q := blockRep (blockRep ρ θ) (blockRep ρ θ)
  have hQ : Continuous Q :=
    continuous_blockRep (continuous_blockRep hρ hθ) (continuous_blockRep hρ hθ)
  obtain ⟨U, hU, hUmap⟩ := exists_intertwiner_map_eq hp hpc hQ hQ hw fun i k => hpsurj _
  obtain ⟨V, hV, hVmap⟩ := exists_intertwiner_map_eq hp hpc hQ hQ hw' fun i k => hpsurj _
  let E := fromBlocks (fromBlocks e 0 0 (1 : Matrix (Fin m) (Fin m) (Unitization ℂ A))) 0 0
    (0 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) (Unitization ℂ A))
  have hE : IsIdempotentElem E :=
    isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks he IsIdempotentElem.one)
      IsIdempotentElem.zero
  have hEq : Intertwines α.unitAction Q Q E :=
    (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one).fromBlocks
      intertwines_zero intertwines_zero intertwines_zero
  let E₂ := fromBlocks E 0 0 (0 : Matrix ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m))
    ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m)) (Unitization ℂ A))
  have hE₂ : IsIdempotentElem E₂ := isIdempotentElem_fromBlocks hE IsIdempotentElem.zero
  have hE₂q : Intertwines α.unitAction (blockRep Q Q) (blockRep Q Q) E₂ :=
    hEq.fromBlocks intertwines_zero intertwines_zero intertwines_zero
  let W := diagLift U V
  let W' := diagLiftInv U V
  let F := W * E₂ * W'
  have hW : W' * W = 1 := diagLiftInv_mul_diagLift U V
  have hW₂ : W * W' = 1 := diagLift_mul_diagLiftInv U V
  have hF : IsIdempotentElem F := by
    show W * E₂ * W' * (W * E₂ * W') = W * E₂ * W'
    rw [← mul_assoc, ← mul_assoc, mul_assoc (W * E₂) W' W, hW, mul_one, mul_assoc W E₂ E₂, hE₂.eq]
  have hFq : Intertwines α.unitAction (blockRep Q Q) (blockRep Q Q) F :=
    ((intertwines_diagLift hU hV).mul hE₂q).mul (intertwines_diagLiftInv hU hV)
  have hEp : E.map (unitMap p) =
      fromBlocks (fromBlocks (e.map (unitMap p)) 0 0 1) 0 0 0 := by
    simp [E, fromBlocks_map, Matrix.map_one]
  rw [← hEp] at hconj
  have hFp : F.map (unitMap p) = fromBlocks (scalarPart (E.map (unitMap p))) 0 0 0 := by
    simp only [F, W, W', Matrix.map_mul, map_diagLift, map_diagLiftInv, hUmap, hVmap,
      diagLift_eq h₁ h₂, diagLiftInv_eq h₁ h₂, E₂, fromBlocks_map,
      Matrix.map_zero _ (map_zero _), fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      add_zero]
    rw [hconj, Matrix.mul_assoc, h₂, Matrix.mul_one]
  have hscal : ∀ i k, p (F i k).snd = 0 := fun i k => by
    have := congrArg (fun z : Unitization ℂ _ => z.snd) (congrFun (congrFun hFp i) k)
    rw [Matrix.map_apply, snd_unitMap] at this
    rw [this]
    rcases i with i | i <;> rcases k with k | k <;>
      simp [scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  choose c hc using fun i k => hexact _ (hscal i k)
  let Fi : Matrix _ _ (Unitization ℂ I) :=
    Matrix.of fun i k => Unitization.inl (F i k).fst + (c i k : Unitization ℂ I)
  have hFi : Fi.map (unitMap j) = F := by
    ext i k <;> simp [Fi, hc]
  have hinj : Function.Injective (unitMap j) := fun u v h => Unitization.ext
    (by simpa using congrArg (fun z : Unitization ℂ _ => z.fst) h) (hjinj (by simpa using congrArg (fun z : Unitization ℂ _ => z.snd) h))
  have hFiI : IsIdempotentElem Fi := Matrix.map_injective hinj (by
    simp only [Matrix.map_mul, hFi, hF.eq])
  have hFiq : Intertwines η.unitAction (blockRep Q Q) (blockRep Q Q) Fi := fun g => by
    refine Matrix.map_injective hinj ?_
    have hσ : (Fi.map (η.unitAction g)).map (unitMap j) = F.map (α.unitAction g) := by
      rw [← hFi]
      ext i k : 1
      simpa using hj.unitMap g (Fi i k)
    have hc : ∀ M : Matrix (((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m)) ⊕
        ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m))) (((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m)) ⊕
        ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m))) ℂ, (M.map (algebraMap ℂ (Unitization ℂ I))).map (unitMap j) =
        M.map (algebraMap ℂ (Unitization ℂ A)) := fun M => Matrix.ext fun i k => by simp
    simp only [Matrix.map_mul, hFi, hσ, hc]
    exact hFq g
  refine ⟨relClass (continuous_blockRep hQ hQ) hFiI hFiq, ?_⟩
  rw [k0Map_relClass]
  have hconj₂ : W * E₂ = F * W := by
    show W * E₂ = W * E₂ * W' * W
    rw [mul_assoc _ W' W, hW, mul_one]
  calc relClass (continuous_blockRep hQ hQ) _ _
      = relClass (α := α) (continuous_blockRep hQ hQ) hF hFq :=
        relClass_congr _ _ _ _ _ _ (by rw [hFi]; exact IdemEquiv.refl hF hFq)
    _ = relClass (continuous_blockRep hQ hQ) hE₂ hE₂q :=
        (relClass_congr _ _ hE₂ hF hE₂q hFq (IdemEquiv.of_conj (intertwines_diagLift hU hV)
          (intertwines_diagLiftInv hU hV) hW hW₂ hE₂ hE₂q hconj₂)).symm
    _ = relClass hQ hE hEq := by
        refine relClass_congr _ _ _ _ _ _ ?_
        exact idemEquiv_fromBlocks_zero hE hEq
    _ = relClass hρ he heq := relClass_pad hρ hθ he heq

end AlgAction

end KTheory
