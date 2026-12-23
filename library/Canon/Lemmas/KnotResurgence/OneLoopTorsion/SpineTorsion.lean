/-
The torsion of the spine of a decorated triangulation.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.DiscDet
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SpineDet
import Canon.Lemmas.Torsion.ThreeFrames

/-!
# The torsion of the spine

For a decorated ideal triangulation with torus cusps and a loop on each cusp with non-zero
translation, suppose that the scaled gluing matrix is invertible.  Then the twisted complex of
the spine has homology with bases the loops and the cusps, tensored with the nilpotent vectors,
and the square of its torsion is that of the scaled determinant divided by twice the product of
the squared areas of the edges.

## Main results

* `TuraevViro.GluedTetrahedra.Decoration.exists_preimageFlux`: preimages of the standard vectors.
* `TuraevViro.GluedTetrahedra.Decoration.exists_torsion_sq_spine`: the torsion.
-/

noncomputable section

open Finset CategoryTheory Matrix Hyperbolic Hyperbolic.Spinor

namespace TuraevViro.GluedTetrahedra.Decoration

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (D : T.Decoration)

/-- The frames at the sides are bases. -/
theorem sideDet_ne_zero (t : T.Tet) (b : Fin 4) : D.sideDet t b ≠ 0 := fun h => by
  have h1 := D.sideDet_sq t b
  rw [h, zero_pow two_ne_zero, eq_comm, prod_eq_zero_iff] at h1
  obtain ⟨s, -, hs⟩ := h1
  obtain ⟨a, c, hac, rfl⟩ := TetEdge.exists_join s
  rw [show T.edge t (TetEdge.join a c) = T.joinEdge t a c from rfl,
    D.edgeAreaSq_joinEdge t hac] at hs
  exact D.w_ne t hac (pow_eq_zero_iff two_ne_zero |>.1 hs)

open Classical in
/-- The standard vectors of the tetrahedra are images of weights on the triangles. -/
theorem exists_tetWeights (p : T.Tet × Fin 3) :
    ∃ y : T.Tet × Fin 4 → ℂ, ∀ t i, D.tetVec y t i = if (t, i) = p then 1 else 0 := by
  let P : Matrix (Fin 3) (Fin 3) ℂ :=
    (Matrix.of fun j => sqVec (D.v p.1 ((0 : Fin 4).succAbove j)))ᵀ
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 (by
    rw [det_transpose]
    exact D.sideDet_ne_zero p.1 0)
  let x : Fin 3 → ℂ := P⁻¹ *ᵥ Pi.single p.2 1
  have hx : P *ᵥ x = Pi.single p.2 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv P hu, one_mulVec]
  refine ⟨fun z => if z.1 = p.1 then (Fin.cons 0 x : Fin 4 → ℂ) z.2 else 0, fun t i => ?_⟩
  simp only [tetVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases ht : t = p.1
  · subst ht
    have h := congrFun hx i
    simp only [Matrix.mulVec, dotProduct, P, transpose_apply, Matrix.of_apply] at h
    simp [Fin.sum_univ_succ, Pi.single_apply, Prod.ext_iff, mul_comm] at h ⊢
    exact h
  · simp [ht, Prod.ext_iff]

open Classical in
/-- **Preimages of the standard vectors among the fluxes**, when the translations are non-zero. -/
theorem exists_preimageFlux {n : ℕ} (hT : T.IsTorusCusped) (F : T.CuspFrame)
    (L : Fin n → T.CuspLoop) (c : Fin n ≃ T.Cusp)
    (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (htr : ∀ k, T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) ≠ 0)
    (p : T.Tet × Fin 3) :
    ∃ φ : T.Tet → Fin 4 → Fin 4 → ℂ, (∀ t a, φ t a a = 0) ∧
      (∀ t a b, a ≠ b →
        φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ t a b) ∧
      ∀ t i, D.tetVec (fun x => ∑ b, φ x.1 x.2 b) t i = if (t, i) = p then 1 else 0 := by
  obtain ⟨y, hy⟩ := D.exists_tetWeights p
  -- correct the sums on the cusps by rows times the relations
  let s : T.Cusp → ℂ := fun h => ∑ z : T.Tet × Fin 4 with T.cuspAt z.1 z.2 = h, y z
  let τ : Fin n → ℂ := fun k => -2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k)))
  let row : Fin n → T.Tet × Fin 4 → ℂ := fun k z =>
    D.relCoeff z.1 z.2 * D.scaledRow (fun t j => ((L k).cornerCount t j : ℂ)) z.1
  let x : T.Tet × Fin 4 → ℂ := fun z => y z - ∑ k, s (c k) / τ k * row k z
  have hsum : ∀ h, ∑ z : T.Tet × Fin 4 with T.cuspAt z.1 z.2 = h, x z = 0 := by
    intro h
    have hrow : ∀ k, ∑ z : T.Tet × Fin 4 with T.cuspAt z.1 z.2 = h, row k z =
        if c k = h then τ k else 0 := fun k => by
      have := D.sum_loopRow (L k) h
      rw [hc k] at this
      rw [sum_filter, Fintype.sum_prod_type]
      exact this
    simp only [x, sum_sub_distrib]
    rw [sum_comm (t := (univ : Finset (Fin n)))]
    simp only [← mul_sum, hrow, mul_ite, mul_zero]
    rw [sum_eq_single (c.symm h)]
    · rw [Equiv.apply_symm_apply, if_pos rfl, div_mul_cancel₀ _
        (mul_ne_zero (by norm_num) (htr _)), sub_self]
    · exact fun k _ hk => if_neg fun e => hk (by rw [← e, Equiv.symm_apply_apply])
    · simp
  refine ⟨∑ z : F.FreeTriangle, x z.1 • T.complexFlux (F.flux (.inr (.inr z))), fun t a => ?_,
    fun t a b hab => ?_, fun t i => ?_⟩
  · simp [Finset.sum_apply, complexFlux, (F.isFlux_flux hT _).1]
  · simp [Finset.sum_apply, complexFlux, (F.isFlux_flux hT _).2 t a b hab]
  · have hsums : (fun w : T.Tet × Fin 4 => ∑ b,
        (∑ z : F.FreeTriangle, x z.1 • T.complexFlux (F.flux (.inr (.inr z)))) w.1 w.2 b) = x := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_comm]
      have hl : ∀ z : F.FreeTriangle, ∑ b, T.complexFlux (F.flux (.inr (.inr z))) w.1 w.2 b =
          (if w = z.1 then 1 else 0) -
            if w = F.root (T.cuspAt z.1.1 z.1.2) then 1 else 0 := fun z => by
        show ∑ b, ((F.lift z.1 w.1 w.2 b : ℤ) : ℂ) = _
        rw [← Int.cast_sum, F.sum_lift]
        push_cast
        rfl
      simp only [← mul_sum, hl]
      rw [← sum_subtype ({z | z ≠ F.root (T.cuspAt z.1 z.2)} : Finset (T.Tet × Fin 4)) (by simp)
        (fun z => x z * ((if w = z then 1 else 0) -
          if w = F.root (T.cuspAt z.1 z.2) then 1 else 0)), sum_filter,
        sum_congr rfl fun z _ => show (if z ≠ F.root (T.cuspAt z.1 z.2)
          then x z * ((if w = z then 1 else 0) - if w = F.root (T.cuspAt z.1 z.2) then 1 else 0)
          else 0) = (if w = z then x z else 0) -
            (if w = F.root (T.cuspAt z.1 z.2) then x z else 0) by
          by_cases hz : z = F.root (T.cuspAt z.1 z.2)
          · rw [if_neg (not_not.2 hz), ← hz]; simp
          · rw [if_pos hz, mul_sub, mul_ite, mul_ite, mul_one, mul_zero],
        sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _), sub_eq_self, ← sum_filter]
      by_cases hw : w = F.root (T.cuspAt w.1 w.2)
      · rw [sum_congr (s₂ := ({z | T.cuspAt z.1 z.2 = T.cuspAt w.1 w.2} : Finset (T.Tet × Fin 4)))
          (Finset.ext fun z => by
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨fun e => ?_, fun e => by rwa [e]⟩
            rw [e, F.cuspAt_root]) (fun _ _ => rfl), hsum]
      · refine sum_eq_zero fun z hz => absurd (mem_filter.1 hz).2 fun e => hw ?_
        rw [e, F.cuspAt_root]
    rw [hsums]
    have hker : ∀ k, D.tetVec (row k) = 0 := fun k => funext fun t' => by
      simp only [tetVec, LinearMap.coe_mk, AddHom.coe_mk, row, Pi.zero_apply]
      rw [show (∑ a, (D.relCoeff t' a *
          D.scaledRow (fun t j => ((L k).cornerCount t j : ℂ)) t') • sqVec (D.v t' a)) =
        D.scaledRow (fun t j => ((L k).cornerCount t j : ℂ)) t' •
          ∑ a, D.relCoeff t' a • sqVec (D.v t' a) by simp [smul_sum, smul_smul, mul_comm],
        D.sum_relCoeff_smul, smul_zero]
    have e : x = y - ∑ k, (s (c k) / τ k) • row k := by
      funext z; simp [x, Finset.sum_apply]
    rw [e, map_sub, map_sum]
    simp [hker, hy]

/-- The whole cusp has no boundary flux. -/
theorem boundaryFlux_cusp [DecidableEq T.Cusp] (h : T.Cusp) :
    T.boundaryFlux (fun v => if CuspVertex.cusp T v = h then 1 else 0) = 0 := by
  funext t a b
  refine sum_eq_zero fun π hπ => ?_
  simp only [mem_filter, mem_univ, true_and] at hπ
  obtain ⟨-, rfl, -⟩ := hπ
  rw [cornerWeight, cornerWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
    dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))]
  exact sub_self _

/-- A family with non-zero squared determinant is a basis. -/
theorem exists_basis_of_sqDet_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (c : Module.Basis α ℂ V) (v : β → V)
    (hcard : Fintype.card α = Fintype.card β) (h : (c.toMatrix v).sqDet ≠ 0) :
    ∃ u : Module.Basis β ℂ V, ⇑u = v := by
  obtain ⟨σ⟩ := Fintype.card_eq.1 hcard
  have h1 : IsUnit (c.det (v ∘ σ)) := by
    rw [isUnit_iff_ne_zero, Module.Basis.det_apply]
    intro h0
    refine h ?_
    rw [← sqDet_submatrix (c.toMatrix v) (Equiv.refl α) σ, sqDet_eq_sq]
    rw [show (c.toMatrix v).submatrix (Equiv.refl α) σ = c.toMatrix (v ∘ σ) from
      Matrix.ext fun i j => rfl, h0, zero_pow two_ne_zero]
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det c).2 h1
  refine ⟨(Module.Basis.mk hli hsp.ge).reindex σ, funext fun j => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply, Function.comp_apply,
    Equiv.apply_symm_apply]

open Classical in
/-- **The torsion of the spine.**  A complex of length two with bases in which its differentials
are those of the spine has homology bases given by the loops and the cusps; the square of the
torsion is that of the scaled determinant by twice the squared areas of the edges. -/
theorem exists_torsion_sq_spine {n : ℕ} (hT : T.IsTorusCusped) (e : T.Tet ≃ T.Edge)
    (r : Fin n ↪ T.Tet) (L : Fin n → T.CuspLoop) (c : Fin n ≃ T.Cusp)
    (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (hinc : (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet = 4)
    (htr : ∀ k, T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) ≠ 0)
    (hdet : (D.scaledMatrix e r L).det ≠ 0)
    (C : ChainComplex (ModuleCat ℂ) ℕ) {N : ℕ → ℕ}
    (cb : ∀ i, Module.Basis (Fin (N i)) ℂ (C.X i)) (hlen : ∀ i, 2 < i → N i = 0)
    (a₀ : T.Tet × Fin 3 ≃ Fin (N 0)) (a₁ : T.Face × Fin 3 ≃ Fin (N 1))
    (a₂ : T.Edge × Fin 3 ≃ Fin (N 2))
    (hd₁ : ∀ X : T.Face → Fin 3 → ℂ,
      (C.d 1 0).hom ((cb 1).equivFun.symm fun i => X (a₁.symm i).1 (a₁.symm i).2) =
        (cb 0).equivFun.symm fun i =>
          T.spineBoundaryOne D.adTrans X (a₀.symm i).1 (a₀.symm i).2)
    (hd₂ : ∀ x : T.CuspVertex ⊕ T.Edge → ℂ,
      (C.d 2 1).hom ((cb 2).equivFun.symm fun i => D.discChain x (a₂.symm i)) =
        (cb 1).equivFun.symm fun i => D.faceVec
          (D.edgeFlux (x ∘ Sum.inr) - T.boundaryFlux (x ∘ Sum.inl)) (a₁.symm i).1 (a₁.symm i).2) :
    ∃ (h : ∀ i, Module.Basis (Fin (if i = 1 ∨ i = 2 then n else 0)) ℂ (C.homology i))
      (y₁ : Fin n → C.cycles 1) (y₂ : Fin n → C.cycles 2),
      (∀ k, (C.iCycles 1).hom (y₁ k) = ((cb 1).equivFun.symm fun i =>
            D.faceVec (T.complexFlux (loopFlux (L k))) (a₁.symm i).1 (a₁.symm i).2) ∧
          (C.homologyπ 1).hom (y₁ k) = h 1 (Fin.cast (by simp) k)) ∧
        (∀ k, (C.iCycles 2).hom (y₂ k) = ((cb 2).equivFun.symm fun i => D.discChain
            (Sum.elim (fun v => if CuspVertex.cusp T v = c k then 1 else 0) 0) (a₂.symm i)) ∧
          (C.homologyπ 2).hom (y₂ k) = h 2 (Fin.cast (by simp) k)) ∧
        Torsion.torsion C cb h ^ 2 =
          ((D.scaledMatrix e r L).det / (2 * ∏ x, D.edgeAreaSq x)) ^ 2 := by
  obtain ⟨F⟩ := hT.nonempty_cuspFrame
  choose φ hself hglue hφ using D.exists_preimageFlux hT F L c hc htr
  have hspine := D.sqDet_spine hT F e r L c hc hinc φ hself hglue hφ
  let β₂ := F.FreeVertex ⊕ T.Edge
  let v₂ : (T.CuspVertex ⊕ T.Edge → ℂ) → C.X 2 := fun x =>
    (cb 2).equivFun.symm fun i => D.discChain x (a₂.symm i)
  let v₁ : (T.Tet → Fin 4 → Fin 4 → ℂ) → C.X 1 := fun ψ =>
    (cb 1).equivFun.symm fun i => D.faceVec ψ (a₁.symm i).1 (a₁.symm i).2
  let z₂ : Fin n → C.X 2 := fun k => v₂ (F.discWeights (.inl (c k)))
  let b₂ : β₂ → C.X 2 := fun x => v₂ (F.discWeights (.inr x))
  let z₁ : Fin n → C.X 1 := fun k => v₁ (T.complexFlux (loopFlux (L k)))
  let b₁ : T.Tet × Fin 3 → C.X 1 := fun p => v₁ (φ p)
  have hb₂ : ∀ x, (C.d 2 1).hom (b₂ x) =
      v₁ (D.spineFlux F L φ (Sum.elim Sum.inl (fun y => .inr (.inl y)) x)) := by
    intro x
    refine (hd₂ _).trans (congrArg v₁ ?_)
    have h0 : D.edgeFlux 0 = 0 := by funext t a b; simp [edgeFlux]
    have h0' : T.boundaryFlux 0 = 0 := by funext t a b; simp [boundaryFlux, cornerWeight]
    rcases x with v | y <;> simp only [CuspFrame.discWeights, spineFlux, Sum.elim_inl,
      Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, h0, h0', zero_sub, sub_zero]
  have hz₂ : ∀ k, (C.d 2 1).hom (z₂ k) = 0 := by
    intro k
    refine (hd₂ _).trans ?_
    have h0 : D.edgeFlux 0 = 0 := by funext t a b; simp [edgeFlux]
    simp only [CuspFrame.discWeights, Sum.elim_comp_inl, Sum.elim_comp_inr, h0, boundaryFlux_cusp,
      sub_zero]
    rw [show (fun i => D.faceVec 0 (a₁.symm i).1 (a₁.symm i).2) = 0 by
      funext i; simp [faceVec], map_zero]
  have hd₁' : ∀ ψ : T.Tet → Fin 4 → Fin 4 → ℂ, (∀ t a, ψ t a a = 0) →
      (∀ t a b, a ≠ b →
        ψ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -ψ t a b) →
      (C.d 1 0).hom (v₁ ψ) = (cb 0).equivFun.symm fun i =>
        -D.tetVec (fun x => ∑ b, ψ x.1 x.2 b) (a₀.symm i).1 (a₀.symm i).2 := by
    intro ψ h1 h2
    refine (hd₁ (D.faceVec ψ)).trans ?_
    rw [D.spineBoundaryOne_faceVec h1 h2]
    rfl
  have hz₁ : ∀ k, (C.d 1 0).hom (z₁ k) = 0 := by
    intro k
    have hψ := (isCuspCycle_of_mem (loopFlux_mem_cuspCycles (L k))).map
    refine (hd₁' _ hψ.apply_self hψ.glue).trans ?_
    simp only [hψ.sum_eq_zero]
    rw [show (fun i => -D.tetVec (fun _ => (0 : ℂ)) (a₀.symm i).1 (a₀.symm i).2) = 0 by
      funext i; simp [tetVec], map_zero]
  have hN₂ : Fintype.card (Fin (N 2)) = Fintype.card (Fin n ⊕ β₂) := by
    rw [← Fintype.card_congr a₂, Fintype.card_sum, Fintype.card_sum, Fintype.card_congr c,
      Fintype.card_prod, Fintype.card_fin, ← add_assoc, add_comm (Fintype.card T.Cusp),
      F.card_freeVertex, card_cuspVertex hT.1]
    ring
  have hN₁ : Fintype.card (Fin (N 1)) = Fintype.card (β₂ ⊕ (Fin n ⊕ T.Tet × Fin 3)) := by
    rw [← Fintype.card_congr a₁]
    have h4 : 4 * Fintype.card T.Tet = 2 * Fintype.card T.Face := by
      have := Fintype.card_congr T.side
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
      omega
    have hp := F.card_freeVertex
    rw [card_cuspVertex hT.1, hT.card_edge_eq_card_tet] at hp
    simp only [β₂, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      hT.card_edge_eq_card_tet] at *
    have := Fintype.card_congr c
    rw [Fintype.card_fin] at this
    omega
  have m₂ : ((cb 2).toMatrix (Sum.elim z₂ b₂)).sqDet = (∏ x, D.edgeAreaSq x) ^ 2 := by
    rw [← D.sqDet_disc hT.1 F, ← sqDet_submatrix (Matrix.of fun p x => D.discChain
      (F.discWeights x) p) a₂.symm (c.sumCongr (Equiv.refl β₂))]
    congr 1
    ext i (k | x) <;> rw [Module.Basis.toMatrix_apply, ← Module.Basis.equivFun_apply] <;>
      simp only [z₂, b₂, v₂, Sum.elim_inl, Sum.elim_inr, LinearEquiv.apply_symm_apply] <;> rfl
  have m₁ : ((cb 1).toMatrix (Sum.elim (fun x => (C.d 2 1).hom (b₂ x))
      (Sum.elim z₁ b₁))).sqDet * 4 = (D.scaledMatrix e r L).det ^ 2 := by
    rw [← hspine, ← sqDet_submatrix (Matrix.of fun (p : T.Face × Fin 3) j =>
      D.faceVec (D.spineFlux F L φ j) p.1 p.2) a₁.symm (Equiv.sumAssoc _ _ _)]
    congr 2
    ext i ((v | y) | k | p) <;> rw [Module.Basis.toMatrix_apply, ← Module.Basis.equivFun_apply] <;>
      simp only [hb₂, z₁, b₁, v₁, Sum.elim_inl, Sum.elim_inr, LinearEquiv.apply_symm_apply] <;>
      rfl
  have m₀ : ((cb 0).toMatrix fun p => (C.d 1 0).hom (b₁ p)).sqDet = 1 := by
    rw [← sqDet_submatrix _ a₀ (Equiv.refl _), sqDet_eq_sq]
    rw [show ((cb 0).toMatrix fun p => (C.d 1 0).hom (b₁ p)).submatrix a₀ (Equiv.refl _) = -1 by
      ext q p
      rw [submatrix_apply, Module.Basis.toMatrix_apply, ← Module.Basis.equivFun_apply]
      simp only [Equiv.refl_apply, b₁, hd₁' _ (hself p) (hglue p), LinearEquiv.apply_symm_apply]
      simp [hφ, Matrix.one_apply],
      det_neg, det_one, mul_one, ← pow_mul, Even.neg_one_pow (even_two.mul_left _)]
  have hE : (∏ x, D.edgeAreaSq x) ≠ 0 := prod_ne_zero_iff.2 fun x _ => by
    obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge x
    rw [D.edgeAreaSq_joinEdge t hab]
    exact pow_ne_zero _ (D.w_ne t hab)
  obtain ⟨u₂, hu₂⟩ := exists_basis_of_sqDet_ne_zero (cb 2) _ hN₂
    (by rw [m₂]; exact pow_ne_zero _ hE)
  obtain ⟨u₁, hu₁⟩ := exists_basis_of_sqDet_ne_zero (cb 1) _ hN₁
    (fun h0 => pow_ne_zero 2 hdet (by rw [← m₁, h0, zero_mul]))
  obtain ⟨u₀, hu₀⟩ := exists_basis_of_sqDet_ne_zero (cb 0) _
    (Fintype.card_congr a₀).symm (by rw [m₀]; exact one_ne_zero)
  obtain ⟨h, y₁, y₂, h1, h2, htor⟩ := Torsion.exists_torsion_sq C cb hlen z₂ b₂ z₁ b₁ hz₂ hz₁
    u₂ hu₂ u₁ hu₁ u₀ hu₀
  refine ⟨h, y₁, y₂, h1, h2, ?_⟩
  rw [htor, hu₂, hu₁, hu₀, m₂, m₀, one_mul, div_pow, mul_pow, ← m₁]
  field_simp
  ring

end TuraevViro.GluedTetrahedra.Decoration

end
