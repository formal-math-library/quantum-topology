/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.KTheory.FHT.PointWeights
import Canon.Lemmas.KTheory.FHT.RepresentationClass

/-!
# The class of a representation at the origin

Over a point the class of a representation is carried to the representation ring of the extension
of a frame.  An element of the extension that acts by a multiple of the splitting representation
has as character that multiple of the trace of the representation.  So the weights of the class,
for the splitting restricted to a torus, are the weights of the representation.

## Main results

* `KTheory.character_collapseHom_of_factor`: the character of a flattened idempotent.
* `KTheory.CompactOperatorBundle.character_k0Equiv_of_realisation`: the character of a class of a
  representation.
* `KTheory.CompactOperatorBundle.IsSplitRepresentationClass.hasPointWeights`: its weights.
* `LieStrata.IsCompactFrame.eq_of_forall_map_eq`: the class fixed by the normalisers is one, so
  the splitting representation gives the origin of the field over the Cartan algebra.
-/

open InnerProductSpace LieStrata Matrix
open scoped Kronecker

noncomputable section

namespace KTheory

section Collapse

variable {E H : Type*} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
  {δ : Type} [Fintype δ] [DecidableEq δ] {q : E →* H} {χ : E → ℂ} {W : E →* Matrix δ δ ℂ}
  {σ : H →* (Matrix δ δ ℂ →ₐ[ℂ] Matrix δ δ ℂ)}
  (hσ : ∀ e X, σ (q e) X = W e * X * W e⁻¹) (hsurj : Function.Surjective q)
  (hX : IsTwistedExtension χ W q)

/-- When the flattened idempotent is a product of two factors that intertwine a matrix with the
tensor product, the character is the trace of that matrix. -/
theorem character_collapseHom_of_factor (P : EquivariantIdempotent σ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : Matrix (Fin P.rank × δ) κ ℂ} {S : Matrix κ (Fin P.rank × δ) ℂ}
    (hTS : Matrix.comp _ _ _ _ ℂ P.matrix = T * S) (hST : S * T = 1) {e : E}
    {M : Matrix κ κ ℂ} (hM : (P.rep (q e) ⊗ₖ W e) * T = T * M) :
    equivariantK0.character e (collapseHom hσ hsurj hX (equivariantK0.of P)) = M.trace := by
  rw [collapseHom_of]
  show equivariantK0.character e (equivariantK0.of _) = _
  rw [equivariantK0.character_of]
  let ψ := (Fintype.equivFin (Fin P.rank × δ)).symm
  show Matrix.trace ((P.rep (q e) ⊗ₖ W e).submatrix ψ ψ *
    (Matrix.comp _ _ _ _ ℂ P.matrix).submatrix ψ ψ) = _
  rw [submatrix_mul_equiv, hTS, ← Matrix.mul_assoc, hM]
  refine (Fintype.sum_equiv ψ _ (fun x => (T * M * S) x x) fun _ => rfl).trans ?_
  show (T * M * S).trace = M.trace
  rw [Matrix.trace_mul_comm (T * M), ← Matrix.mul_assoc, hST, Matrix.one_mul]

end Collapse

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A B : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [NonUnitalNormedRing B]
  [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] {α : AlgAction G A}
  {β : AlgAction G B} {f : A →ₙₐ[ℂ] B}

/-- An injective map of unitizations. -/
theorem injective_unitMap (hinj : Function.Injective f) : Function.Injective (unitMap f) :=
  fun a b h => Unitization.ext (by simpa using congrArg (fun u => u.fst) h)
    (hinj (by simpa using congrArg (fun u => u.snd) h))

/-- An idempotent without scalar part lifts along an injective equivariant map with its
entries. -/
def liftIdempotent (hf : α.IsEquivariant β f) (hinj : Function.Injective f)
    (e : EquivariantIdempotent β.unitAction) (he : ∀ i j, (e.matrix i j).fst = 0)
    (M : Fin e.rank → Fin e.rank → A) (hM : ∀ i j, f (M i j) = (e.matrix i j).snd) :
    EquivariantIdempotent α.unitAction :=
  have h : (Matrix.of fun i j => (M i j : Unitization ℂ A)).map (unitMap f) = e.matrix :=
    Matrix.ext fun i j => Unitization.ext (by simp [he]) (by simp [hM])
  { rank := e.rank
    rep := e.rep
    continuous_rep := e.continuous_rep
    matrix := Matrix.of fun i j => (M i j : Unitization ℂ A)
    isIdempotentElem := Matrix.map_injective (injective_unitMap hinj) (by
      dsimp only
      rw [Matrix.map_mul, h]
      exact e.isIdempotentElem)
    equivariant := fun g => Matrix.map_injective (injective_unitMap hinj) (by
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul, h, Matrix.map_map, Matrix.map_map,
        show unitMap f ∘ algebraMap ℂ _ = algebraMap ℂ _ from funext (unitMap f).commutes,
        show unitMap f ∘ α.unitAction g = β.unitAction g ∘ unitMap f from funext (hf.unitMap g),
        ← Matrix.map_map, h]
      exact e.equivariant g) }

/-- The class of the lift has rank zero and goes to the class of the idempotent. -/
theorem exists_k0Map_liftIdempotent (hf : α.IsEquivariant β f) (hinj : Function.Injective f)
    (e : EquivariantIdempotent β.unitAction) (he : ∀ i j, (e.matrix i j).fst = 0)
    (M : Fin e.rank → Fin e.rank → A) (hM : ∀ i j, f (M i j) = (e.matrix i j).snd)
    (hc : equivariantK0.of e ∈ β.k0) :
    ∃ hP : equivariantK0.of (liftIdempotent hf hinj e he M hM) ∈ α.k0,
      k0Map f hf ⟨_, hP⟩ = ⟨equivariantK0.of e, hc⟩ := by
  refine ⟨?_, Subtype.ext ?_⟩
  · show α.augmentation (equivariantK0.of _) = 0
    rw [augmentation, equivariantK0.map_of]
    refine equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun i j => ?_)
    exact Unitization.fst_inr ℂ (M i j)
  · refine (unitK0Map_of f hf _).trans ?_
    have h : (Matrix.of fun i j => (M i j : Unitization ℂ A)).map (unitMap f) = e.matrix :=
      Matrix.ext fun i j => Unitization.ext (by simp [he]) (by simp [hM])
    obtain ⟨N, ρ, hρ, E, hE, hEe⟩ := e
    refine congrArg equivariantK0.of ?_
    simp only [liftIdempotent, EquivariantIdempotent.map]
    congr 1

end AlgAction

namespace IsCompactOperatorModel

variable {H E : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] [Nontrivial 𝓗]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A] {α : AlgAction H A} {q : E →* H} {χ : E → ℂ}
  {W : E →* (𝓗 →L[ℂ] 𝓗)} {ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)}
  (hS : IsCompactOperatorModel α q χ W ev)

/-- The character of an idempotent with entries in a corner, from two factors of its flattened
matrix. -/
theorem character_k0Equiv_of_mem_corner (U : NonzeroInvariant W)
    (e : EquivariantIdempotent α.unitAction) (he : ∀ i j, (e.matrix i j).fst = 0)
    (hmem : ∀ i j, (e.matrix i j).snd ∈ corner ev U.1)
    (hc : equivariantK0.of e ∈ α.k0) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (Fin e.rank × Fin U.1.dim) κ ℂ} {S : Matrix κ (Fin e.rank × Fin U.1.dim) ℂ}
    (hTS : (Matrix.of fun x y => inner ℂ (U.1.vec x.2)
      (ev (e.matrix x.1 y.1).snd (U.1.vec y.2))) = T * S)
    (hST : S * T = 1) (f : E) {M : Matrix κ κ ℂ}
    (hM : (e.rep (q f) ⊗ₖ U.1.matrixRep f) * T = T * M) :
    equivariantK0.character f (hS.k0Equiv ⟨equivariantK0.of e, hc⟩ :
        equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) = M.trace := by
  obtain ⟨hP, hmap⟩ := AlgAction.exists_k0Map_liftIdempotent
    (hS.isLimitCone.equivariant_cone U)
    Subtype.val_injective e he (fun i j => ⟨_, hmem i j⟩) (fun _ _ => rfl) hc
  rw [← hmap, hS.k0Equiv_k0Map U]
  refine (congrArg (fun v => equivariantK0.character f (collapseHom (hS.matrixAction_proj U.1)
    hS.surjective_proj (hS.isTwistedExtension_matrixRep U.1) v)) (equivariantK0.map_of
      (Unitization.lift (compressHom ev U.1))
      ((hS.cornerAction U.1).lift_unitAction _ (hS.compressHom_equivariant U.1))
      (AlgAction.liftIdempotent (hS.isLimitCone.equivariant_cone U)
        Subtype.val_injective e he (fun i j => ⟨_, hmem i j⟩) fun _ _ => rfl))).trans ?_
  refine character_collapseHom_of_factor (hS.matrixAction_proj U.1) hS.surjective_proj
    (hS.isTwistedExtension_matrixRep U.1) _ (T := T) (S := S) ?_ hST hM
  refine Eq.trans ?_ hTS
  refine Matrix.ext fun ⟨i, c⟩ ⟨j, d⟩ => ?_
  have hl : ∀ a : corner ev U.1,
      Unitization.lift (compressHom ev U.1) (a : Unitization ℂ (corner ev U.1)) =
        compressHom ev U.1 a := fun a => by simp
  exact (congrFun (congrFun (hl ⟨_, hmem i j⟩) c) d).trans rfl

end IsCompactOperatorModel

namespace CompactOperatorBundle

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Y H Q}
  {p : Q} {π : G →* unitary (H →L[ℂ] H)} {k N : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}

/-- An element of the extension acts by a multiple of a representation that moves the frame. -/
theorem exists_frameRep_eq_smul (hπ : ∀ g, g • p = σ.act p (π g)) (e : σ.FrameExtension p) :
    ∃ z : ℂ, σ.frameRep p e = z • (π (σ.frameHom p e) : H →L[ℂ] H) :=
  (σ.act_eq_act_iff p _ _).1 ((σ.frameHom_smul p e).symm.trans (hπ _))

variable [Subsingleton Y] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The projection onto an invariant subspace commutes with the action on `H^N`. -/
theorem starProjection_tensorAction (hπ : ∀ g, g • p = σ.act p (π g))
    (U : FiniteInvariant (σ.frameRep p)) (ρ : G →* Matrix (Fin N) (Fin N) ℂ) (g : G)
    (x : Fin N → H) : (fun j => U.1.starProjection (tensorAction ρ π g x j)) =
      tensorAction ρ π g fun j => U.1.starProjection (x j) := funext fun j => by
  obtain ⟨f, hf⟩ := σ.exists_frameHom_eq p (g := g) (Subsingleton.elim _ _)
  obtain ⟨c, hc⟩ := exists_frameRep_eq_smul hπ f
  have hc0 : c ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
    simpa [hc, h0, hv] using σ.norm_frameRep_apply p f v
  have hp : ∀ y, U.1.starProjection ((π g : H →L[ℂ] H) y) =
      (π g : H →L[ℂ] H) (U.1.starProjection y) := fun y => by
    have h := congrArg (fun A : H →L[ℂ] H => A y)
      (FiniteInvariant.starProjection_mul (σ.norm_frameRep_apply p) U f)
    simp only [mul_apply_eq_comp, hc, hf, FunLike.coe_smul, Pi.smul_apply, map_smul] at h
    exact smul_right_injective H hc0 h
  simp only [tensorAction_apply, map_sum, map_smul, hp]

omit [T2Space G] in
/-- The components of an invariant image lie in a nonzero invariant subspace. -/
theorem exists_invariant_components (hπ : ∀ g, g • p = σ.act p (π g))
    {ρ : G →* Matrix (Fin N) (Fin N) ℂ} {T : (Fin k → ℂ) →ₗ[ℂ] (Fin N → H)}
    (hV : ∀ g w, T (V g *ᵥ w) = tensorAction ρ π g (T w)) :
    ∃ U : NonzeroInvariant (σ.frameRep p), ∀ w j, T w j ∈ U.1.1 := by
  let C : Submodule ℂ H :=
    Submodule.span ℂ (Set.range fun i : Fin k × Fin N => T (Pi.single i.1 1) i.2)
  have hmem : ∀ w j, T w j ∈ C := fun w j => by
    rw [pi_eq_sum_univ' w, map_sum, Finset.sum_apply]
    refine C.sum_mem fun s _ => ?_
    rw [map_smul]
    exact C.smul_mem _ (Submodule.subset_span ⟨(s, j), rfl⟩)
  have hinv : ∀ g, ∀ x ∈ C, (π g : H →L[ℂ] H) x ∈ C := fun g x hx => by
    refine (Submodule.span_le.2 ?_ : C ≤ C.comap ((π g : H →L[ℂ] H) : H →ₗ[ℂ] H)) hx
    rintro _ ⟨⟨s, j⟩, rfl⟩
    show (π g : H →L[ℂ] H) (T (Pi.single s 1) j) ∈ C
    have key : (π g : H →L[ℂ] H) (T (Pi.single s 1) j) =
        ∑ i, ρ g⁻¹ j i • T (V g *ᵥ Pi.single s 1) i := by
      simp only [hV, tensorAction_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    rw [key]
    exact C.sum_mem fun i _ => C.smul_mem _ (hmem _ i)
  obtain ⟨V₁⟩ := (σ.isCompactOperatorModel p).nonempty_nonzeroInvariant
  obtain ⟨U, hU, hU'⟩ := FiniteInvariant.directed
    (⟨C, FiniteDimensional.span_of_finite ℂ (Set.finite_range _), fun f x hx => by
      obtain ⟨c, hc⟩ := exists_frameRep_eq_smul hπ f
      rw [hc, FunLike.coe_smul, Pi.smul_apply]
      exact C.smul_mem _ (hinv _ x hx)⟩ : FiniteInvariant (σ.frameRep p))
    V₁.1
  exact ⟨⟨U, ne_bot_of_le_ne_bot V₁.2 hU'⟩, fun w j => hU (hmem w j)⟩

omit [T2Space G] in
/-- An idempotent that realises a representation is equivalent to one in a corner with the same
image. -/
theorem exists_equivalent_mem_corner (hπ : ∀ g, g • p = σ.act p (π g))
    {e : EquivariantIdempotent σ.action} (he : ∀ i j, (e.matrix i j).fst = 0)
    {T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)} (hT : Function.Injective T)
    (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hV : ∀ g w, T (V g *ᵥ w) = tensorAction e.rep π g (T w)) :
    ∃ (U : NonzeroInvariant (σ.frameRep p)) (e' : EquivariantIdempotent σ.action)
      (T' : (Fin k → ℂ) →ₗ[ℂ] (Fin e'.rank → H)),
      equivariantK0.of e = equivariantK0.of e' ∧ (∀ i j, (e'.matrix i j).fst = 0) ∧
      (∀ i j, Sections.mk (e'.matrix i j).snd.1 (e'.matrix i j).snd.2 ∈
        corner (σ.frameEval p) U.1) ∧
      Function.Injective T' ∧ Set.range T' = Set.range (matrixOperator p e'.matrix) ∧
      (∀ g w, T' (V g *ᵥ w) = tensorAction e'.rep π g (T' w)) ∧ ∀ w j, T' w j ∈ U.1.1 := by
  obtain ⟨U, hmem⟩ := exists_invariant_components hπ hV
  let pr : H →L[ℂ] H := U.1.1.starProjection
  have hfix : ∀ w, (fun j => pr (T w j)) = T w := fun w =>
    funext fun j => Submodule.starProjection_eq_self_iff.2 (hmem w j)
  have hfixE : ∀ x, (fun j => pr (matrixOperator p e.matrix x j)) = matrixOperator p e.matrix x :=
    fun x => by
      obtain ⟨w, hw⟩ : matrixOperator p e.matrix x ∈ Set.range T := hr ▸ ⟨_, rfl⟩
      rw [← hw, hfix]
  have hEe : ∀ x, matrixOperator p e.matrix (matrixOperator p e.matrix x) =
      matrixOperator p e.matrix x := fun x => by
    rw [← matrixOperator_mul, e.isIdempotentElem.eq]
  have hex : ∀ i j, ∃ s : σ.Sections, σ.frameEval p s = σ.operatorAt p (e.matrix i j) * pr :=
    fun i j => σ.exists_frameEval_eq p (by
      have h : σ.operatorAt p (e.matrix i j) = (e.matrix i j).snd.1 p := by
        simp [operatorAt_apply, he]
      rw [h]
      exact ((e.matrix i j).snd.2.2.1 p).comp_clm pr)
  choose s hs using hex
  let E' : Matrix (Fin e.rank) (Fin e.rank) (Unitization ℂ σ.sectionAlgebra) :=
    Matrix.of fun i j => ((⟨⇑(s i j), (s i j).isSection⟩ : σ.sectionAlgebra) :
      Unitization ℂ σ.sectionAlgebra)
  have hE'0 : ∀ i j, (E' i j).fst = 0 := fun _ _ => Unitization.fst_inr ℂ _
  have hE' : ∀ x, matrixOperator p E' x = matrixOperator p e.matrix fun j => pr (x j) :=
    fun x => funext fun i => by
      simp only [matrixOperator_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [E', Matrix.of_apply, operatorAt_inr]
      exact congrArg (fun A : H →L[ℂ] H => A (x j)) (hs i j)
  let e' : EquivariantIdempotent σ.action :=
    { rank := e.rank
      rep := e.rep
      continuous_rep := e.continuous_rep
      matrix := E'
      isIdempotentElem := eq_of_matrixOperator_eq (σ := σ) p (fun i j => by
          rw [← Unitization.fstHom_apply (R := ℂ), Matrix.mul_apply, map_sum,
            Finset.sum_eq_zero fun b _ => by simp [hE'0], hE'0])
        fun x => by rw [matrixOperator_mul, hE', hE', hfixE, hEe]
      equivariant := (intertwines_iff hπ e.rep e.rep hE'0).2 fun g x => by
        rw [hE', hE', starProjection_tensorAction hπ,
          (intertwines_iff hπ e.rep e.rep he).1 e.equivariant] }
  have hr' : Set.range T = Set.range (matrixOperator p E') := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      obtain ⟨x, hx⟩ : T w ∈ Set.range (matrixOperator p e.matrix) := hr ▸ ⟨w, rfl⟩
      exact ⟨T w, by rw [hE', hfix, ← hx, hEe]⟩
    · rintro _ ⟨x, rfl⟩
      rw [hE', hr]
      exact ⟨_, rfl⟩
  refine ⟨U, e', T, equivariantK0.of_eq_of_equivalent
    (equivalent_of_realisation hπ he hE'0 hT hT hr hr' hV hV), hE'0, fun i j => ?_, hT, hr', hV,
    hmem⟩
  have hval : σ.frameEval p (Sections.mk (E' i j).snd.1 (E' i j).snd.2) =
      σ.operatorAt p (e.matrix i j) * pr := by
    rw [← hs]
    rfl
  refine mem_corner.2 ⟨?_, ?_⟩ <;> rw [hval] <;>
    refine ContinuousLinearMap.ext fun x => ?_ <;> simp only [mul_apply_eq_comp]
  · obtain ⟨w, hw⟩ : matrixOperator p e.matrix (Pi.single j (pr x)) ∈ Set.range T := hr ▸ ⟨_, rfl⟩
    have h := congrFun hw i
    rw [matrixOperator_apply, Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp),
      Pi.single_eq_same] at h
    rw [← h]
    exact Submodule.starProjection_eq_self_iff.2 (hmem w i)
  · exact congrArg _ (Submodule.starProjection_eq_self_iff.2 (U.1.1.starProjection_apply_mem x))

omit [T2Space G] [Subsingleton Y] [IsTopologicalGroup G] [CompactSpace G] in
/-- The factors of the flattened idempotent of a realisation. -/
theorem exists_factors {U : FiniteInvariant (σ.frameRep p)}
    {E : Fin N → Fin N → H →L[ℂ] H} {T : (Fin k → ℂ) →ₗ[ℂ] (Fin N → H)}
    (hT : Function.Injective T) (hmem : ∀ w j, T w j ∈ U.1)
    (hr : Set.range T = Set.range fun (x : Fin N → H) i => ∑ j, E i j (x j))
    (hidem : ∀ w i, ∑ j, E i j (T w j) = T w i) :
    ∃ S : Matrix (Fin k) (Fin N × Fin U.dim) ℂ,
      (Matrix.of fun (x y : Fin N × Fin U.dim) => inner ℂ (U.vec x.2) (E x.1 y.1 (U.vec y.2))) =
        (Matrix.of fun (x : Fin N × Fin U.dim) t => inner ℂ (U.vec x.2) (T (Pi.single t 1) x.1)) *
          S ∧
      S * (Matrix.of fun (x : Fin N × Fin U.dim) t =>
        inner ℂ (U.vec x.2) (T (Pi.single t 1) x.1)) = 1 := by
  let A : (Fin N → H) →L[ℂ] (Fin N → H) :=
    ContinuousLinearMap.pi fun i => ∑ j, (E i j).comp (ContinuousLinearMap.proj j)
  have hA : ∀ x i, A x i = ∑ j, E i j (x j) := fun x i => by simp [A]
  obtain ⟨S, hS⟩ := exists_coordinates A T hT (hr.trans (congrArg Set.range
    (funext fun x => funext fun i => (hA x i).symm)))
  have hST : ∀ w, S (T w) = w := fun w => hT (funext fun i => by rw [hS, hA, hidem])
  refine ⟨Matrix.of fun t x => S (Pi.single x.1 (U.vec x.2)) t,
    Matrix.ext fun ⟨i, c⟩ ⟨j, d⟩ => ?_, Matrix.ext fun t t' => ?_⟩
  · have hij : E i j (U.vec d) = ∑ t, S (Pi.single j (U.vec d)) t • T (Pi.single t 1) i := by
      have h1 : E i j (U.vec d) = A (Pi.single j (U.vec d)) i := by
        rw [hA, Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]
      rw [h1, ← hS]
      conv_lhs => rw [pi_eq_sum_univ' (S (Pi.single j (U.vec d))), map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun t _ => by rw [map_smul, Pi.smul_apply]
    simp only [Matrix.of_apply, Matrix.mul_apply, hij, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  · have h : T (Pi.single t' 1) = ∑ j : Fin N, ∑ d : Fin U.dim,
        inner ℂ (U.vec d) (T (Pi.single t' 1) j) • Pi.single j (U.vec d) := by
      conv_lhs => rw [← Finset.univ_sum_single (T (Pi.single t' 1))]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← U.sum_inner_smul (hmem (Pi.single t' 1) j)]
      exact (map_sum (LinearMap.single ℂ (fun _ : Fin N => H) j) _ _).trans
        (Finset.sum_congr rfl fun d _ =>
          map_smul (LinearMap.single ℂ (fun _ : Fin N => H) j) _ _)
    have h' := congrFun (hST (Pi.single t' 1)) t
    rw [h] at h'
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
    rw [Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Eq.trans ?_ (h'.trans (Pi.single_apply _ _ _))
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => mul_comm _ _

omit [T2Space G] [Subsingleton Y] [IsTopologicalGroup G] [CompactSpace G] in
/-- The first factor intertwines the representation with the tensor product. -/
theorem kronecker_mul_factor {U : FiniteInvariant (σ.frameRep p)}
    {ρ : G →* Matrix (Fin N) (Fin N) ℂ} {T : (Fin k → ℂ) →ₗ[ℂ] (Fin N → H)}
    (hmem : ∀ w j, T w j ∈ U.1) (hV : ∀ g w, T (V g *ᵥ w) = tensorAction ρ π g (T w))
    (f : σ.FrameExtension p) {z : ℂ}
    (hf : σ.frameRep p f = z • (π (σ.frameHom p f) : H →L[ℂ] H)) :
    (ρ (σ.frameHom p f) ⊗ₖ U.matrixRep f) *
        (Matrix.of fun (x : Fin N × Fin U.dim) t => inner ℂ (U.vec x.2) (T (Pi.single t 1) x.1)) =
      (Matrix.of fun (x : Fin N × Fin U.dim) t => inner ℂ (U.vec x.2) (T (Pi.single t 1) x.1)) *
        (z • V (σ.frameHom p f)) := by
  refine Matrix.ext fun ⟨i, c⟩ t => ?_
  set g := σ.frameHom p f with hg
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, FiniteInvariant.matrixRep_apply, FiniteInvariant.coeff_apply,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∀ j, ∑ d, ρ g i j * inner ℂ (U.vec c) (σ.frameRep p f (U.vec d)) *
      inner ℂ (U.vec d) (T (Pi.single t 1) j) = z * (ρ g i j *
        inner ℂ (U.vec c) ((π g : H →L[ℂ] H) (T (Pi.single t 1) j))) := fun j => by
    conv_rhs => rw [← U.sum_inner_smul (hmem (Pi.single t 1) j), map_sum, inner_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hf, FunLike.coe_smul, Pi.smul_apply, inner_smul_right, map_smul, inner_smul_right]
    ring
  have h2 : ∑ j, ρ g i j * inner ℂ (U.vec c) ((π g : H →L[ℂ] H) (T (Pi.single t 1) j)) =
      inner ℂ (U.vec c) (∑ j, ρ g i j • (π g : H →L[ℂ] H) (T (Pi.single t 1) j)) := by
    simp only [inner_sum, inner_smul_right]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, h2]
  rw [← tensorAction_apply, ← hV, Matrix.mulVec_single_one, pi_eq_sum_univ' ((V g).col t),
    map_sum, Finset.sum_apply, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [map_smul, Pi.smul_apply, inner_smul_right, Matrix.col_apply]
  ring

/-- **The character of a class of a representation over a point.** -/
theorem character_k0Equiv_of_realisation (hπ : ∀ g, g • p = σ.act p (π g))
    {e : EquivariantIdempotent σ.action}
    (he : ∀ i j, (e.matrix i j).fst = 0) {T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)}
    (hT : Function.Injective T) (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hV : ∀ g w, T (V g *ᵥ w) = tensorAction e.rep π g (T w))
    (hc : equivariantK0.of e ∈ σ.sectionsAction.k0) (f : σ.FrameExtension p) {z : ℂ}
    (hf : σ.frameRep p f = z • (π (σ.frameHom p f) : H →L[ℂ] H)) :
    equivariantK0.character f ((σ.isCompactOperatorModel p).k0Equiv ⟨equivariantK0.of e, hc⟩ :
        equivariantK0 (1 : σ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) =
      z * (V (σ.frameHom p f)).trace := by
  obtain ⟨U, e', T', hee, he', hmem, hT', hr', hV', hTU⟩ :=
    exists_equivalent_mem_corner hπ he hT hr hV
  have hc' : equivariantK0.of e' ∈ σ.sectionsAction.k0 := hee ▸ hc
  have hclass : (⟨equivariantK0.of e, hc⟩ : σ.sectionsAction.k0) = ⟨equivariantK0.of e', hc'⟩ :=
    Subtype.ext hee
  rw [hclass]
  obtain ⟨S, hS₁, hS₂⟩ := exists_factors (U := U.1)
    (E := fun i j => σ.operatorAt p (e'.matrix i j)) hT' hTU
    (hr'.trans (congrArg Set.range (funext fun x => funext fun i => matrixOperator_apply p _ x i)))
    (fun w i => by
      rw [← matrixOperator_apply]
      obtain ⟨x, hx⟩ : T' w ∈ Set.range (matrixOperator p e'.matrix) := hr' ▸ ⟨w, rfl⟩
      rw [← hx, ← matrixOperator_mul, e'.isIdempotentElem.eq])
  refine ((σ.isCompactOperatorModel p).character_k0Equiv_of_mem_corner U e' he' hmem hc'
    (Eq.trans ?_ hS₁) hS₂ f
    (kronecker_mul_factor hTU hV' f hf)).trans (by rw [Matrix.trace_smul, smul_eq_mul])
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.of_apply, operatorAt_apply, he', map_zero, zero_add]
  rfl

end CompactOperatorBundle

namespace CompactOperatorBundle

variable {G Z H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TopologicalSpace Z] [Unique Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Z H Q} {p : Q}
  {π : G →* unitary (H →L[ℂ] H)} {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
  {c : equivariantK0 σ.action}

omit [T2Space G] in
/-- A class of a representation has rank zero. -/
theorem IsSplitRepresentationClass.mem_k0 (h : σ.IsSplitRepresentationClass V c) :
    c ∈ σ.sectionsAction.k0 := by
  obtain ⟨p, π, e, T, -, -, he, rfl, -⟩ := h
  show σ.augmentation (equivariantK0.of e) = 0
  rw [augmentation, equivariantK0.map_of]
  exact equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun i j => he i j)

/-- **The character of the class of a representation** at an element that acts by a multiple of
the splitting representation. -/
theorem IsSplitRepresentationClass.character_k0Equiv (h : σ.IsSplitRepresentationClass V c)
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    (f : σ.FrameExtension p) {z : ℂ}
    (hf : σ.frameRep p f = z • (π (σ.frameHom p f) : H →L[ℂ] H)) :
    equivariantK0.character f ((σ.isCompactOperatorModel p).k0Equiv ⟨c, h.mem_k0⟩ :
        equivariantK0 (1 : σ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) =
      z * (V (σ.frameHom p f)).trace := by
  obtain ⟨e, T, he, rfl, hT, hr, hV⟩ := h.exists_realisation hchar hπc hπ
  exact character_k0Equiv_of_realisation hπ he hT hr hV _ f hf

variable {ι G' X P : Type*} [Fintype ι] [Group G'] [TopologicalSpace G'] [TopologicalSpace X]
  [MulAction G' X] [ContinuousSMul G' X] [TopologicalSpace P] [MulAction G' P]
  {τ : CompactOperatorBundle G' X H P} {a : (ι → ℝ) → G'} {inc : G →* G'} {F : Q → P} {c₀ : X}
  {a' : (ι → ℝ) → G}

/-- **The class of a representation has the weights of the representation** for the splitting
that its torus gets from the splitting representation. -/
theorem IsSplitRepresentationClass.hasPointWeights (h : σ.IsSplitRepresentationClass V c)
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    (hF : IsPointMap σ τ inc F c₀) (ha' : ∀ y, inc (a' y) = a y) {S : τ.TorusSplitting a}
    (hSf : S.frame = F p) (hSr : ∀ y, S.rep y = π (a' y)) {g : (ι → ℤ) →₀ ℤ}
    (hg : ∀ y, (V (a' y)).trace = g.sum fun μ n => (n : ℂ) * weightExp μ y) :
    HasPointWeights a S.toClass inc F p ((σ.isCompactOperatorModel p).k0Equiv ⟨c, h.mem_k0⟩ :
      equivariantK0 (1 : σ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) g := fun S' hS' hf e y he hr => by
  have hy : σ.frameHom p e = a' y := hF.injective_inc (he.trans (ha' y).symm)
  rw [h.character_k0Equiv hchar hπc hπ e (z := 1) (by
    rw [hr, one_smul, hy, rep_eq_of_toClass_eq hS'.symm (hf.trans hSf.symm), hSr]),
    one_mul, hy, hg]

/-- The suspended class has the same weights. -/
theorem IsSplitRepresentationClass.hasPointWeights_pointEquiv (h : σ.IsSplitRepresentationClass V c)
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    (hF : IsPointMap σ τ inc F c₀) (ha' : ∀ y, inc (a' y) = a y) {S : τ.TorusSplitting a}
    (hSf : S.frame = F p) (hSr : ∀ y, S.rep y = π (a' y)) {g : (ι → ℤ) →₀ ℤ}
    (hg : ∀ y, (V (a' y)).trace = g.sum fun μ n => (n : ℂ) * weightExp μ y) (m : ℕ) :
    HasPointWeights a S.toClass inc F p (σ.pointEquiv p rfl
      (σ.sectionsAction.k0EquivEuclideanEven m ⟨c, h.mem_k0⟩) :
      equivariantK0 (1 : σ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) g := by
  rw [σ.pointEquiv_k0EquivEuclideanEven]
  exact h.hasPointWeights hchar hπc hπ hF ha' hSf hSr hg

end CompactOperatorBundle

namespace CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}

/-- A splitting that a representation of the group gives is fixed by translation. -/
theorem TorusSplitting.map_toClass_eq_of_rep {p : P} {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ g, g • p = τ.act p (π g)) {S : τ.TorusSplitting a} (hSf : S.frame = p)
    (hSr : ∀ y, S.rep y = π (a y)) (g : G) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (hg : ∀ y, a (A y) = g * a y * g⁻¹)
    (hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)) :
    S.toClass.map g A hg hA = S.toClass := by
  rw [SplittingClass.map_toClass, TorusSplitting.toClass_eq_iff]
  refine ⟨(π g)⁻¹, TorusSplitting.ext' ?_ (funext fun y => ?_)⟩
  · rw [TorusSplitting.move_frame, TorusSplitting.map_frame, hSf, hπ, τ.act_mul, mul_inv_cancel,
      τ.act_one]
  · rw [TorusSplitting.move_rep, TorusSplitting.map_rep, hSr, hSr, inv_inv, ← map_inv, ← map_mul,
      ← map_mul]
    congr 1
    have h := hg (A.symm y)
    rw [A.apply_symm_apply] at h
    exact h

/-- Two classes at one point fixed by elements that give the simple reflections are equal. -/
theorem SplittingClass.eq_of_map_eq [DecidableEq ι] {C D : τ.SplittingClass a}
    (hp : D.point = C.point) {g : ι → G} {A : ι → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    {hg : ∀ i y, a (A i y) = g i * a y * (g i)⁻¹}
    {hA : ∀ i, ∀ m : ι → ℤ, ∃ m' : ι → ℤ, (A i).symm (fun j => (m j : ℝ)) = fun j => (m' j : ℝ)}
    {α : ι → ι → ℤ} (hα : ∀ i, α i i = 2)
    (hAr : ∀ i y, A i y = y - weightForm (α i) y • Pi.single i 1)
    (hC : ∀ i, C.map (g i) (A i) (hg i) (hA i) = C)
    (hD : ∀ i, D.map (g i) (A i) (hg i) (hA i) = D) : D = C := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_shift_eq hp
  subst hμ
  suffices μ = 0 by rw [this, shift_zero]
  funext i
  have h := hD i
  rw [map_shift _ (weightForm_reflection (hα i) (hAr i)), hC] at h
  have h' := congrFun (C.shift_injective h) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hα] at h'
  show μ i = 0
  omega

end CompactOperatorBundle

end KTheory

namespace LieStrata.IsCompactFrame

open KTheory CompactOperatorBundle NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ) {K P : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **A class fixed by all elements that normalise the torus is unique** at its point. -/
theorem eq_of_forall_map_eq {C D : τ.SplittingClass hF.torusElement} (hp : D.point = C.point)
    (hC : ∀ (g : G) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
      (hg : ∀ y, hF.torusElement (A y) = g * hF.torusElement y * g⁻¹)
      (hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
      (∀ x, toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (A x)) →
        C.map g A hg hA = C)
    (hD : ∀ (g : G) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
      (hg : ∀ y, hF.torusElement (A y) = g * hF.torusElement y * g⁻¹)
      (hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
      (∀ x, toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (A x)) →
        D.map g A hg hA = D) : D = C := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let S := hF.alcoveSystem
  let R : ι → ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) := fun i =>
    Module.reflection (S.apply_coroot _ (S.simple_mem i))
  have hR : ∀ i y, R i y = y - rootForm b (Pi.single i 1) y • Pi.single i 1 := fun i y => by
    rw [Module.reflection_apply, S.coroot_simple i]
    rfl
  let α : ι → ι → ℤ := fun i j => ∑ k, (Pi.single i (1 : ℤ) : ι → ℤ) k * b.A k j
  have hrot : ∀ i, ∃ g : G, toMatrix G g =
      exp (Real.pi • φ ((Complex.I / 2) • (b.e i + -θ (b.e i)))) := fun i =>
    exists_toMatrix_eq (hF.exp_rotation_mem (b.e i))
  choose ρ hρ using hrot
  have hρA : ∀ i x, toMatrix G (ρ i) * torusDir b φ x * (toMatrix G (ρ i)).adjugate =
      torusDir b φ (R i x) := fun i x => by
    rw [hR, hρ, ← hF.rotation_torusDir (b.e_mem_weightSpace i) (hF.isSl2Triple_simple i) x,
      neg_smul]
    congr 1
    exact left_inv_eq_right_inv (hF.adjugate_mul (hF.exp_rotation_mem _)) (exp_mul_exp_neg _)
  exact SplittingClass.eq_of_map_eq hp (g := ρ) (A := R) (α := α)
    (hg := fun i => hF.torusElement_apply_eq (hρA i))
    (hA := fun i => hF.exists_symm_intCast (S.reflection_mem _ (S.simple_mem i)))
    (fun i => by simp [α, Pi.single_apply, b.A_diag_eq_two_of_field]) hR
    (fun i => hC _ _ _ _ (hρA i)) (fun i => hD _ _ _ _ (hρA i))

end LieStrata.IsCompactFrame
