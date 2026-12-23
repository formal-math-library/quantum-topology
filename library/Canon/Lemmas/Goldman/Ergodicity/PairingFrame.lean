/-
The pairing of cocycles as the Jacobian of the frame of orbit, slice and relator.
-/
import Canon.Lemmas.Goldman.Ergodicity.PairingDensity
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus
import Canon.Lemmas.WittenVolume.HandleCup
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The pairing and the Jacobian of a frame

At a representation of a surface group let the frame consist of the infinitesimal conjugations
along a subspace `C`, of `d` cocycles, and of a section over `C` of the differential of the
relator, all read at the generators.  In orthonormal coordinates for an invariant inner product
the cup product matrix exchanges the complex of the representation, restricted to `C`, with its
transpose.  So the determinant of the pairing of the cocycles is a constant times the square of
the determinant of the frame, and the density of the pairing is a constant times its Jacobian.

## Main results

* `Goldman.pairingFrame`: the frame.
* `Goldman.exists_orthonormalBasis_form`: orthonormal bases of a positive definite form.
* `Goldman.exists_abs_det_cupSum_eq_mul_sq_det`: the determinant of the pairing.
* `Goldman.exists_pairingDensity_le_mul_abs_det`: the density of the pairing.
-/

open Module Matrix SymplecticVolume WittenVolume LieGroup.ChartCalculus
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Goldman

/-- A positive definite symmetric form has an orthonormal basis. -/
theorem exists_orthonormalBasis_form {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (hsym : ∀ a b, B a b = B b a)
    (hpos : ∀ a, a ≠ 0 → 0 < B a a) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  have hs : LinearMap.IsSymm (B : LinearMap.BilinForm ℝ V) := ⟨fun a b => hsym a b⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  have h0 : ∀ i, 0 < Real.sqrt (B (v i) (v i)) := fun i => Real.sqrt_pos.2 (hpos _ (v.ne_zero i))
  refine ⟨v.unitsSMul fun i => Units.mk0 (Real.sqrt (B (v i) (v i)))⁻¹ (inv_ne_zero (h0 i).ne'),
    fun i j => ?_⟩
  simp only [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    have h1 := Real.mul_self_sqrt (hpos _ (v.ne_zero i)).le
    have h2 := (h0 i).ne'
    field_simp
    linarith
  · rw [show B (v i) (v j) = 0 from hv h]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {π : Type*} [Group π] {g d : ℕ} (e : π ≃* SurfaceGroup g) {C : Submodule ℝ E}

/-- **The frame at a representation**: an infinitesimal conjugation along `C`, a combination of
cocycles and a section over `C`, read at the generators. -/
def pairingFrame (φ : π →* G) (u : Fin d → π → E) (s : C →ₗ[ℝ] Fin g ⊕ Fin g → E) :
    (C × (Fin d → ℝ) × C) →ₗ[ℝ] (Fin g ⊕ Fin g → E) :=
  LinearMap.pi fun i =>
    (C.subtype - (chartAd 𝓘(ℝ, E) (genValues e φ i)).toLinearMap ∘ₗ C.subtype) ∘ₗ
        LinearMap.fst ℝ _ _ +
      (∑ k, (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ).smulRight
          (u k (e.symm (PresentedGroup.of i)))) ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ +
      LinearMap.proj i ∘ₗ s ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _

/-- The components of the frame. -/
@[simp] theorem pairingFrame_apply (φ : π →* G) (u : Fin d → π → E)
    (s : C →ₗ[ℝ] Fin g ⊕ Fin g → E) (x : C) (y : Fin d → ℝ) (w : C) (i : Fin g ⊕ Fin g) :
    pairingFrame e φ u s (x, y, w) i = ((x : E) - chartAd 𝓘(ℝ, E) (genValues e φ i) x) +
      ∑ k, y k • u k (e.symm (PresentedGroup.of i)) + s w i := by
  simp [pairingFrame]

variable [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a : E, a ≠ 0 → 0 < B a a)
  (c : π × π →₀ ℤ) {r : ℝ}
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

include hB hsym hpos hval in
/-- **The determinant of the pairing is the square of the Jacobian of the frame.** -/
theorem exists_abs_det_cupSum_eq_mul_sq_det
    (L : (C × (Fin d → ℝ) × C) ≃ₗ[ℝ] (Fin g ⊕ Fin g → E)) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (φ : π →* G) (u : Fin d → π → E),
      (∀ k a b, u k (a * b) = u k a + chartAd 𝓘(ℝ, E) (φ a) (u k b)) →
      ∀ s : C →ₗ[ℝ] Fin g ⊕ Fin g → E,
        (∀ w, relatorDifferential ((chartAdRep 𝓘(ℝ, E)).comp (FreeGroup.lift (genValues e φ)))
          (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))
          (fun i => s w (Sum.inl i), fun i => s w (Sum.inr i)) = w) →
        |(Matrix.of fun k l => cupSum B φ c (u k) (u l)).det| =
          κ * LinearMap.det (pairingFrame e φ u s ∘ₗ L.symm.toLinearMap) ^ 2 := by
  classical
  obtain ⟨bE, hbE⟩ := exists_orthonormalBasis_form B.toBilinForm hsym hpos
  obtain ⟨bC, hbC⟩ := exists_orthonormalBasis_form (B.toBilinForm.compl₁₂ C.subtype C.subtype)
    (fun a b => hsym _ _) fun a ha => hpos _ fun h => ha (Subtype.ext h)
  have hdual : ∀ i y, B (bE i) y = bE.repr y i := fun i y => by
    have h : B.toBilinForm (bE i) = bE.coord i := bE.ext fun j => by
      rw [hbE, Basis.coord_apply, bE.repr_self, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    exact LinearMap.congr_fun h y
  have hdot : ∀ x y : E, B x y = ⇑(bE.repr x) ⬝ᵥ ⇑(bE.repr y) := fun x y => by
    conv_lhs => rw [← bE.sum_repr x]
    rw [map_sum, _root_.sum_apply]
    simp [dotProduct, hdual]
  -- the indices of the generators
  let σ : Fin g × Fin 2 → Fin g ⊕ Fin g := fun p => ![Sum.inl p.1, Sum.inr p.1] p.2
  let τ : (Σ _ : Fin g ⊕ Fin g, Fin (finrank ℝ E)) ≃ (Fin g × Fin 2) × Fin (finrank ℝ E) :=
    { toFun := fun q => (Sum.elim (fun i => (i, 0)) (fun i => (i, 1)) q.1, q.2)
      invFun := fun q => ⟨σ q.1, q.2⟩
      left_inv := by rintro ⟨i | i, j⟩ <;> rfl
      right_inv := by rintro ⟨⟨i, x⟩, j⟩; fin_cases x <;> rfl }
  let bI : Basis ((Fin g × Fin 2) × Fin (finrank ℝ E)) ℝ (Fin g ⊕ Fin g → E) :=
    (Pi.basis fun _ => bE).reindex τ
  have hbI : ∀ (f : Fin g ⊕ Fin g → E) p j, bI.repr f (p, j) = bE.repr (f (σ p)) j :=
      fun f p j => by
    simp only [bI, Basis.repr_reindex_apply]
    exact Pi.basis_repr (fun _ => bE) f ⟨σ p, j⟩
  let bD : Basis ((Fin (finrank ℝ C) ⊕ Fin d) ⊕ Fin (finrank ℝ C)) ℝ (C × (Fin d → ℝ) × C) :=
    (bC.prod ((Pi.basisFun ℝ (Fin d)).prod bC)).reindex (Equiv.sumAssoc _ _ _).symm
  let ε := (bD.map L).indexEquiv bI
  refine ⟨|r| ^ d * (LinearMap.toMatrix (bD.reindex ε) bI L.toLinearMap).det ^ 2,
    mul_nonneg (pow_nonneg (abs_nonneg r) d) (sq_nonneg _), fun φ u hu s hs => ?_⟩
  -- the matrices of the adjoint action
  set R : G → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun k => LinearMap.toMatrix bE bE (chartAd 𝓘(ℝ, E) k).toLinearMap
  have hR : ∀ k x, ⇑(bE.repr (chartAd 𝓘(ℝ, E) k x)) = R k *ᵥ ⇑(bE.repr x) := fun k x =>
    (LinearMap.toMatrix_mulVec_repr bE bE _ x).symm
  have hRmul : ∀ k l, R (k * l) = R k * R l := fun k l => by
    simp only [R, chartAd_mul]
    exact LinearMap.toMatrix_comp bE bE bE _ _
  have hRO : ∀ k, R k * (R k)ᵀ = 1 := fun k => by
    refine mul_eq_one_comm.1 (Matrix.ext fun i j => ?_)
    rw [Matrix.mul_apply, Matrix.one_apply, ← hbE i j]
    show _ = B (bE i) (bE j)
    rw [← hB k, hdot]
    simp [R, dotProduct, LinearMap.toMatrix_apply]
  have hRφ : ∀ x y : SurfaceGroup g, R (φ (e.symm (x * y))) = R (φ (e.symm x)) * R (φ (e.symm y)) :=
    fun x y => by rw [map_mul, map_mul, hRmul]
  set a : Fin g × Fin 2 → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun p => R (φ (e.symm (![surfaceA g p.1, surfaceB g p.1] p.2))) with ha_def
  have ha : ∀ p, a p * (a p)ᵀ = 1 := fun p => hRO _
  have hgen : ∀ p, e.symm (![surfaceA g p.1, surfaceB g p.1] p.2) =
      e.symm (PresentedGroup.of (σ p)) := by
    rintro ⟨i, x⟩
    fin_cases x <;> rfl
  have hprefix : ∀ k ≤ g, R (φ (e.symm (commutatorPrefix (surfaceA g) (surfaceB g) k))) =
      prefixProd a k := by
    intro k hk
    induction k with
    | zero =>
      rw [commutatorPrefix_zero, prefixProd_zero]
      exact matrix_one_of_mul (fun x => R (φ (e.symm x))) hRφ fun _ => hRO _
    | succ k ih =>
      rw [commutatorPrefix_succ _ _ ⟨k, hk⟩, hRφ, ih (Nat.le_of_succ_le hk),
        prefixProd_succ (a := a) ⟨k, hk⟩, commutatorElement_def, hRφ, hRφ, hRφ,
        matrix_inv_of_mul (fun x => R (φ (e.symm x))) hRφ fun _ => hRO _,
        matrix_inv_of_mul (fun x => R (φ (e.symm x))) hRφ fun _ => hRO _]
      rfl
  have hrel : prefixProd a g = 1 := by
    rw [← hprefix g le_rfl, commutatorPrefix_surface]
    exact matrix_one_of_mul (fun x => R (φ (e.symm x))) hRφ fun _ => hRO _
  -- the differential of the relator in coordinates
  set ρ := (chartAdRep 𝓘(ℝ, E)).comp (FreeGroup.lift (genValues e φ)) with hρ
  have hlift : ∀ i (w : FreeGroup (Fin g ⊕ Fin g)) (x : E),
      ⇑(bE.repr (ρ (commutatorPrefix (fun j => FreeGroup.of (Sum.inl j))
        (fun j => FreeGroup.of (Sum.inr j)) i * w) x)) =
      (R (φ (e.symm (commutatorPrefix (surfaceA g) (surfaceB g) i))) *
        R (φ (e.symm (PresentedGroup.mk _ w)))) *ᵥ ⇑(bE.repr x) := by
    intro i w x
    show ⇑(bE.repr (chartAd 𝓘(ℝ, E) (FreeGroup.lift (genValues e φ) _) x)) = _
    rw [← apply_symm_mk, hR, map_mul, ← hRφ]
    congr 5
    rw [map_commutatorPrefix]
    rfl
  have hD : ∀ ξ : Fin g ⊕ Fin g → E,
      ⇑(bE.repr (relatorDifferential ρ (fun j => FreeGroup.of (Sum.inl j))
          (fun j => FreeGroup.of (Sum.inr j)) (fun i => ξ (Sum.inl i), fun i => ξ (Sum.inr i)))) =
        coboundary₁ a *ᵥ ⇑(bI.repr ξ) := by
    intro ξ
    have hrhs : coboundary₁ a *ᵥ ⇑(bI.repr ξ) = ∑ p : Fin g × Fin 2,
        (prefixProd a p.1 * handleDeriv a p.1 p.2) *ᵥ ⇑(bE.repr (ξ (σ p))) := by
      funext l
      simp [Matrix.mulVec, dotProduct, coboundary₁, Fintype.sum_prod_type, Finset.sum_apply, hbI]
    rw [hrhs, Fintype.sum_prod_type, relatorDifferential]
    simp only [LinearMap.sum_apply, map_sum, Finsupp.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := fun x => hlift i 1 x
    simp only [mul_one, map_one] at h1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.proj_apply, map_add, map_sub, Finsupp.coe_add,
      Finsupp.coe_sub, commutatorElement_def, h1, hlift, Fin.sum_univ_two]
    simp only [hprefix i i.2.le, map_mul, map_inv, hRmul,
      matrix_one_of_mul R hRmul hRO, matrix_inv_of_mul R hRmul hRO, handleDeriv, handleConj,
      handleComm, Matrix.mul_sub, Matrix.mul_one, sub_mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, ha_def, σ, Matrix.mul_assoc]
    rfl
  set h : Matrix ((Fin g × Fin 2) × Fin (finrank ℝ E)) (Fin d) ℝ :=
    Matrix.of fun q k => bI.repr (fun i => u k (e.symm (PresentedGroup.of i))) q with hh
  set J : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ C)) ℝ :=
    Matrix.of fun j l => bE.repr (bC l : E) j with hJ
  set S : Matrix ((Fin g × Fin 2) × Fin (finrank ℝ E)) (Fin (finrank ℝ C)) ℝ :=
    Matrix.of fun q l => bI.repr (s (bC l)) q with hS
  have hJJ : Jᵀ * J = 1 := Matrix.ext fun l l' => by
    rw [Matrix.one_apply, ← hbC l l']
    exact (hdot (bC l : E) (bC l' : E)).symm
  have hc₁h : coboundary₁ a * h = 0 := Matrix.ext fun l k => by
    have hw : ∀ w, φ (e.symm (PresentedGroup.mk _ w)) = FreeGroup.lift (genValues e φ) w :=
      fun w => apply_symm_mk e φ w
    have h1 := relatorDifferential_apply_cocycle (ρ := ρ)
      (a := fun j => FreeGroup.of (Sum.inl j)) (b := fun j => FreeGroup.of (Sum.inr j))
      (u := fun w => u k (e.symm (PresentedGroup.mk {SurfaceGroup.relator g} w))) fun x y => by
        rw [map_mul, map_mul, hu, hw]
        rfl
    rw [← freeRelator, freeRelator_eq_relator, PresentedGroup.one_of_mem (Set.mem_singleton _),
      map_one, adCocycle_one (hu k)] at h1
    have h2 := congrFun (hD fun i => u k (e.symm (PresentedGroup.of i))) l
    have h0 : relatorDifferential ρ (fun j => FreeGroup.of (Sum.inl j))
        (fun j => FreeGroup.of (Sum.inr j))
        (fun i => u k (e.symm (PresentedGroup.of (Sum.inl i))),
          fun i => u k (e.symm (PresentedGroup.of (Sum.inr i)))) = 0 := h1.symm
    rw [h0, map_zero] at h2
    exact h2.symm
  have hc₁S : coboundary₁ a * S = J := Matrix.ext fun j l => by
    have h2 := congrFun (hD (s (bC l))) j
    rw [hs] at h2
    exact h2.symm
  have hframe := Matrix.sq_det_frame_eq_abs_det_cocyclePairing (coboundary₀ a * J)
    (Jᵀ * coboundary₁ a) (cupMatrix a) h S ε
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (coboundary₁ a),
      coboundary₁_mul_coboundary₀ ha hrel, Matrix.zero_mul, Matrix.mul_zero])
    (by rw [transpose_mul, Matrix.mul_assoc, transpose_coboundary₀_mul_cupMatrix ha])
    (by rw [← Matrix.mul_assoc, cupMatrix_mul_coboundary₀ ha hrel, transpose_mul,
      transpose_transpose, Matrix.neg_mul])
    (abs_det_cupMatrix ha) (by rw [Matrix.mul_assoc, hc₁h, Matrix.mul_zero])
    (by rw [Matrix.mul_assoc, hc₁S, hJJ])
  -- the pairing
  have hpair : (Matrix.of fun k l => cupSum B φ c (u k) (u l)) = r • (hᵀ * cupMatrix a * h) := by
    refine Matrix.ext fun k l => ?_
    refine (hval (fun x y => B (u k x) (chartAd 𝓘(ℝ, E) (φ x) (u l y)))
      (cup_cocycle hB (hu k) (hu l)) (by simp [adCocycle_one (hu k)])).trans ?_
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply']
    congr 1
    have hkey := handleSum_dot_eq_cupMatrix (surfaceA g) (surfaceB g)
      (fun x => R (φ (e.symm x))) hRφ (fun _ => hRO _)
      (fun x => ⇑(bE.repr (u k (e.symm x)))) (fun x => ⇑(bE.repr (u l (e.symm x))))
      (fun x y => by simp only [map_mul, hu, map_add, Finsupp.coe_add, hR])
      (fun x y => by simp only [map_mul, hu, map_add, Finsupp.coe_add, hR])
      (fun q => h q k) (fun q => h q l)
      (fun i => by funext j; simp [hh, hbI, σ, surfaceA])
      (fun i => by funext j; simp [hh, hbI, σ, surfaceB])
      (fun i => by funext j; simp [hh, hbI, σ, surfaceA])
      (fun i => by funext j; simp [hh, hbI, σ, surfaceB])
    simp only [hdot, hR]
    exact hkey.trans rfl
  -- the frame
  have hmat : LinearMap.toMatrix bD bI (pairingFrame e φ u s) =
      fromCols (fromCols (coboundary₀ a * J) h) S := by
    ext ⟨p, j⟩ col
    rw [LinearMap.toMatrix_apply, hbI]
    have hbD : ∀ col, bD col = Sum.elim (Sum.elim (fun l => (bC l, 0, 0))
        fun k => (0, Pi.single k 1, 0)) (fun l => (0, 0, bC l)) col := by
      rintro ((l | k) | l) <;> simp [bD, Prod.ext_iff]
    rw [hbD]
    rcases col with (l | k) | l
    · simp [hR, Matrix.mul_apply, coboundary₀, Matrix.sub_apply, sub_mul,
        Finset.sum_sub_distrib, Matrix.one_apply, hJ, ha_def, Matrix.mulVec, dotProduct, hgen,
        genValues]
    · simp [hh, hbI, Pi.single_apply, ite_smul]
    · simp [hS, hbI]
  have hdet : ((fromCols (fromCols (coboundary₀ a * J) h) S).submatrix id ε.symm).det =
      LinearMap.det (pairingFrame e φ u s ∘ₗ L.symm.toLinearMap) *
        (LinearMap.toMatrix (bD.reindex ε) bI L.toLinearMap).det := by
    rw [← LinearMap.det_toMatrix bI, ← Matrix.det_mul, ← LinearMap.toMatrix_comp, ← hmat,
      LinearMap.comp_assoc, show L.symm.toLinearMap ∘ₗ L.toLinearMap = LinearMap.id from
        LinearMap.ext L.symm_apply_apply, LinearMap.comp_id]
    congr 1
    ext q col
    simp [LinearMap.toMatrix_apply]
  rw [hpair, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, ← hframe, hdet]
  ring

end Goldman

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {g d : ℕ} (e : π ≃* SurfaceGroup g) {C : Submodule ℝ E}
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  (Bc : E →L[ℝ] E →L[ℝ] ℝ) (hBc : ∀ X Y, Bc X Y = B X Y)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  (c : π × π →₀ ℤ) {r : ℝ}
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

include hBc hB hsym hpos hval in
/-- **The density of the pairing is at most a constant times the Jacobian of the frame** of
orbit, parameters and relator. -/
theorem exists_pairingDensity_le_mul_abs_det
    (Lp : (Fin g ⊕ Fin g → E) ≃L[ℝ] C × EuclideanSpace ℝ (Fin d) × C) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (σ : EuclideanSpace ℝ (Fin d) → (π →* G)) (q : EuclideanSpace ℝ (Fin d)),
      (∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ (fun z => σ z γ) q) →
      ∀ s : C →L[ℝ] Fin g ⊕ Fin g → E,
        (∀ w, relatorDifferential ((chartAdRep 𝓘(ℝ, E)).comp
            (translatedFamily 𝓘(ℝ, E) (genValues e (σ q)) (basePoint 𝓘(ℝ, E) g G)))
          (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))
          (fun i => s w (Sum.inl i), fun i => s w (Sum.inr i)) = w) →
        ∀ F : C × EuclideanSpace ℝ (Fin d) × C →L[ℝ] Fin g ⊕ Fin g → E,
          (∀ cc v w i, F (cc, v, w) i = (cc : E) - chartAd 𝓘(ℝ, E) (genValues e (σ q) i) cc +
            rightLogDeriv 𝓘(ℝ, E) (fun z => σ z (e.symm (PresentedGroup.of i))) q v + s w i) →
          pairingDensity 𝓘(ℝ, E) B c σ q ≤ κ * |(F ∘L Lp.toContinuousLinearMap).det| := by
  obtain ⟨κ, hκ, h⟩ := exists_abs_det_cupSum_eq_mul_sq_det e Bc hB hsym hpos c hval
    (((LinearEquiv.refl ℝ C).prodCongr (((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm).prodCongr
      (LinearEquiv.refl ℝ C))).trans Lp.symm.toLinearEquiv)
  refine ⟨Real.sqrt κ, Real.sqrt_nonneg κ, fun σ q hσ s hs F hF => le_of_eq ?_⟩
  set u : Fin d → π → E := fun k γ =>
    rightLogDeriv 𝓘(ℝ, E) (fun z => σ z γ) q (EuclideanSpace.single k 1) with hu
  have htr : translatedFamily 𝓘(ℝ, E) (genValues e (σ q)) (basePoint 𝓘(ℝ, E) g G) =
      FreeGroup.lift (genValues e (σ q)) := MonoidHom.ext fun w => by simp [translatedFamily]
  rw [htr] at hs
  have h1 := h (σ q) u (fun k a b => (DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) hσ a b)
    (EuclideanSpace.single k 1)).trans rfl) s.toLinearMap hs
  rw [pairingDensity_eq_sqrt_cupSum B Bc hBc c hσ, h1, Real.sqrt_mul hκ, Real.sqrt_sq_eq_abs]
  refine congrArg (fun f => Real.sqrt κ * |LinearMap.det f|)
    (LinearMap.ext fun z => funext fun i => ?_)
  obtain ⟨⟨cc, v, w⟩, rfl⟩ := Lp.symm.surjective z
  have hsum : ∀ L : EuclideanSpace ℝ (Fin d) →L[ℝ] E,
      L v = ∑ k, v k • L (EuclideanSpace.single k 1) := fun L => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
    simp [map_sum]
  simp [hF, hu, ← hsum]

end Goldman
