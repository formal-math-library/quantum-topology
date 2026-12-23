/-
Cycles of framed simplices have the values of cycles of decorated simplices.
-/
import Canon.Lemmas.FurtherNotions.FilledCusps.Framed

/-!
# Removing the multipliers

The stabiliser of a vertex with multipliers is trivial or infinite cyclic. So the simplices with
multipliers contribute nothing to the third homology of the coinvariants, and a cycle of framed
tetrahedra has the values of a cycle of decorated tetrahedra in which the group moves the vectors
themselves.

## Main results

* `FurtherNotions.FilledCusps.exists_decorated_cycle`.
-/

noncomputable section

open Finsupp Hyperbolic Hyperbolic.CompleteStructure DecoratedSimplex CuspChains
open scoped MatrixGroups

namespace FurtherNotions.FilledCusps

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- Faces of translates are translates of faces. -/
theorem smul_framed_face (hΓ : S.IsOriented) (g : S.Γ) (σ : FramedSimplex S.Γ (k + 1))
    (i : Fin (k + 1)) :
    letI := framedAction hΓ
    (g • σ).face i = g • σ.face i := by
  let _ := framedAction hΓ
  exact FramedSimplex.ext' (Simplex.scale_face _ _ i) rfl rfl

/-- The boundary of a translate. -/
theorem framedBoundary_smul (hΓ : S.IsOriented) (g : S.Γ) (σ : FramedSimplex S.Γ (k + 1)) :
    letI := framedAction hΓ
    framedBoundary k (g • σ) = (framedBoundary k σ).mapDomain (g • ·) := by
  let _ := framedAction hΓ
  simp only [framedBoundary, smul_framed_face, mapDomain_finsetSum, mapDomain_smul,
    mapDomain_single]

/-- Translates of special simplices are special, and no others. -/
theorem isSpecial_smul_iff (hΓ : S.IsOriented) (g : S.Γ) (σ : FramedSimplex S.Γ k) :
    letI := framedAction hΓ
    (g • σ).IsSpecial ↔ σ.IsSpecial := by
  let _ := framedAction hΓ
  have h : ∀ (g : S.Γ) (σ : FramedSimplex S.Γ k), (g • σ).IsSpecial → σ.IsSpecial :=
    fun g σ ⟨i, hi⟩ => ⟨i, fun h0 => hi (funext fun x => by
      show σ.label i (x * g) - σ.label i g = 0
      rw [h0, Pi.zero_apply, Pi.zero_apply, sub_zero])⟩
  exact ⟨h g σ, fun hσ => h g⁻¹ _ (by rwa [inv_smul_smul])⟩

/-- The action on special simplices. -/
@[reducible]
def specialAction (hΓ : S.IsOriented) (k : ℕ) : MulAction S.Γ (Special S.Γ k) :=
  letI := framedAction hΓ k
  { smul := fun g σ => ⟨g • σ.1, (isSpecial_smul_iff hΓ g σ.1).2 σ.2⟩
    one_smul := fun σ => Subtype.ext (one_smul S.Γ σ.1)
    mul_smul := fun g h σ => Subtype.ext (mul_smul g h σ.1) }

/-- The special part commutes with the action. -/
theorem specialPart_mapDomain_smul (hΓ : S.IsOriented) (g : S.Γ) (c : FramedSimplex S.Γ k →₀ ℤ) :
    letI := framedAction hΓ k
    letI := specialAction hΓ k
    specialPart k (c.mapDomain (g • ·)) = (specialPart k c).mapDomain (g • ·) := by
  let _ := framedAction hΓ k
  let _ := specialAction hΓ k
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [mapDomain_add, map_add, ha, hb]
  | single σ m =>
    rw [mapDomain_single]
    by_cases h : σ.IsSpecial
    · rw [specialPart_single_of_isSpecial h, specialPart_single_of_isSpecial
        ((isSpecial_smul_iff hΓ g σ).2 h), mapDomain_single]
      rfl
    · rw [specialPart_single_of_not_isSpecial h, specialPart_single_of_not_isSpecial
        (mt (isSpecial_smul_iff hΓ g σ).1 h), mapDomain_zero]

/-- The stabiliser of a vertex with multipliers is trivial or infinite cyclic. -/
theorem exists_generator_stabilizer (hΓ : S.IsOriented) (s : Special S.Γ 1) :
    letI := specialAction hΓ 1
    ∃ γ : S.Γ, γ • s = s ∧ (γ = 1 ∨ ¬ IsOfFinOrder γ) ∧
      ∀ g : S.Γ, g • s = s → g ∈ Subgroup.zpowers γ := by
  let _ := specialAction hΓ 1
  let _ := infinityAction hΓ
  obtain ⟨σ, i, hi⟩ := s
  have hx : ¬ IsParabolicFixedPoint S.Γ (σ.vertex i).point := mt (σ.label_eq_zero i) hi
  have := isCyclic_stabilizer hΓ hx
  have := Subgroup.isCyclic_of_le (H := MulAction.stabilizer S.Γ (⟨σ, i, hi⟩ : Special S.Γ 1))
    (H' := MulAction.stabilizer S.Γ (σ.vertex i).point) fun g hg => by
      have h := congrArg (fun τ : Special S.Γ 1 => (τ.1.vertex i).point) hg
      exact (moebiusAtInfinity_point _ _).trans ((point_scale _ _).symm.trans h)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator
    (α := MulAction.stabilizer S.Γ (⟨σ, i, hi⟩ : Special S.Γ 1))
  refine ⟨γ.1, γ.2, or_iff_not_imp_right.2 fun hfin => Subtype.ext
    (eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ S.free γ.1.2
      (Submonoid.isOfFinOrder_coe.2 (not_not.1 hfin))), fun δ hδ => ?_⟩
  obtain ⟨n, hn⟩ := hγ ⟨δ, hδ⟩
  exact ⟨n, congrArg Subtype.val hn⟩

/-- Cycles of special tetrahedra are boundaries in the coinvariants. -/
theorem exists_specialBoundary_coinvariants (hΓ : S.IsOriented) {c : Special S.Γ 4 →₀ ℤ} :
    letI := specialAction hΓ
    mapDomain (Quotient.mk'' : Special S.Γ 3 → MulAction.orbitRel.Quotient S.Γ (Special S.Γ 3))
      (linearCombination ℤ (specialBoundary 3) c) = 0 →
    ∃ r, mapDomain (Quotient.mk'' : Special S.Γ 4 → MulAction.orbitRel.Quotient S.Γ (Special S.Γ 4))
      (c - linearCombination ℤ (specialBoundary 4) r) = 0 := by
  let _ : ∀ k, MulAction S.Γ (FramedSimplex S.Γ k) := framedAction hΓ
  let _ : ∀ k, MulAction S.Γ (Special S.Γ k) := specialAction hΓ
  intro hc
  refine EquivariantChain.exists_boundary_of_cyclic (S := fun n => Special S.Γ (n + 1))
    (d := fun n => specialBoundary (n + 1)) (fun n g s => ?_) (fun n s => ?_) (fun n g s hg => ?_)
    (fun n z hz => exists_specialBoundary_eq z hz) (fun s => ?_) (exists_generator_stabilizer hΓ) hc
  · exact (congrArg _ (framedBoundary_smul hΓ g s.1)).trans (specialPart_mapDomain_smul hΓ g _)
  · rw [specialBoundary, specialBoundary_specialPart, framedBoundary_framedBoundary, map_zero]
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (s.1.mark_ne_none 0 1 (by simp))
    have h : g • s.1.mark 0 1 = s.1.mark 0 1 :=
      congrArg (fun τ : Special S.Γ (n + 2) => τ.1.mark 0 1) hg
    rw [hy] at h
    exact Subtype.ext (S.free g.1 g.2 y (Option.some_injective _ h))
  · have : IsEmpty (Special S.Γ 0) := ⟨fun σ => σ.2.choose.elim0⟩
    exact exists_specialBoundary_eq _ (Subsingleton.elim _ _)

/-- The boundary of a chain squares to zero. -/
theorem framedBoundary_linearCombination {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (c : FramedSimplex Γ (k + 2) →₀ ℤ) : linearCombination ℤ (framedBoundary k)
      (linearCombination ℤ (framedBoundary (k + 1)) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single σ m =>
    rw [linearCombination_single, map_smul, framedBoundary_framedBoundary, smul_zero]

/-- An invariant linear map is zero on a chain that is zero in the coinvariants. -/
theorem map_eq_zero_of_coinvariants {G Y A : Type*} [Group G] [MulAction G Y] [AddCommGroup A]
    (L : (Y →₀ ℤ) →ₗ[ℤ] A) (hL : ∀ (g : G) y, L (single (g • y) 1) = L (single y 1)) {z : Y →₀ ℤ}
    (hz : mapDomain (Quotient.mk'' : Y → MulAction.orbitRel.Quotient G Y) z = 0) : L z = 0 := by
  have h : linearCombination ℤ (fun y => L (single y 1)) = L := lhom_ext fun y m => by
    rw [linearCombination_single, ← map_smul, smul_single_one]
  rw [← h]
  exact EquivariantChain.linearCombination_eq_zero_of_mapDomain_eq_zero _ hL hz

/-- Translates have the same class in the coinvariants. -/
theorem mapDomain_mk_smul {G Y : Type*} [Group G] [MulAction G Y] (g : G) (z : Y →₀ ℤ) :
    mapDomain (Quotient.mk'' : Y → MulAction.orbitRel.Quotient G Y) (z.mapDomain (g • ·)) =
      mapDomain Quotient.mk'' z := by
  rw [← mapDomain_comp]
  exact congrArg (mapDomain · z) (funext fun y =>
    Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

open scoped Classical in
/-- The decorated simplices of the part of a chain without multipliers. -/
def plainPart (k : ℕ) : (FramedSimplex Γ k →₀ ℤ) →ₗ[ℤ] DecoratedSimplex.Chain k :=
  linearCombination ℤ fun σ => if σ.IsSpecial then 0 else single σ.toSimplex 1

/-- The plain part of a special simplex. -/
theorem plainPart_single_of_isSpecial {σ : FramedSimplex Γ k} (h : σ.IsSpecial) (m : ℤ) :
    plainPart k (single σ m) = 0 := by
  rw [plainPart, linearCombination_single, if_pos h, smul_zero]

/-- The plain part of another simplex. -/
theorem plainPart_single_of_not_isSpecial {σ : FramedSimplex Γ k} (h : ¬ σ.IsSpecial) (m : ℤ) :
    plainPart k (single σ m) = single σ.toSimplex m := by
  rw [plainPart, linearCombination_single, if_neg h, smul_single_one]

/-- A map of decorated chains on the plain part and on the special part. -/
theorem map_toSimplex_eq {A : Type*} [AddCommGroup A] (L : DecoratedSimplex.Chain k →+ A)
    (c : FramedSimplex Γ k →₀ ℤ) :
    L (c.mapDomain FramedSimplex.toSimplex) = L (plainPart k c) + linearCombination ℤ
      (fun σ : Special Γ k => L (single σ.1.toSimplex 1)) (specialPart k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [mapDomain_add, map_add, ha, hb]
    abel
  | single σ m =>
    rw [mapDomain_single]
    by_cases h : σ.IsSpecial
    · rw [plainPart_single_of_isSpecial h, specialPart_single_of_isSpecial h, map_zero, zero_add,
        linearCombination_single, ← map_zsmul, smul_single_one]
    · rw [plainPart_single_of_not_isSpecial h, specialPart_single_of_not_isSpecial h, map_zero,
        add_zero]

/-- The boundary of the plain part. -/
theorem plainPart_framedBoundary (c : FramedSimplex Γ (k + 1) →₀ ℤ) :
    plainPart k (linearCombination ℤ (framedBoundary k) c) = boundary k (plainPart (k + 1) c) +
      linearCombination ℤ (fun σ : Special Γ (k + 1) => plainPart k (framedBoundary k σ.1))
        (specialPart (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | single σ m =>
    rw [linearCombination_single, map_smul]
    by_cases h : σ.IsSpecial
    · rw [plainPart_single_of_isSpecial h, specialPart_single_of_isSpecial h, map_zero, zero_add,
        linearCombination_single]
    · rw [plainPart_single_of_not_isSpecial h, specialPart_single_of_not_isSpecial h, map_zero,
        add_zero, boundary_single, framedBoundary, map_sum]
      refine congrArg (m • ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_smul, plainPart_single_of_not_isSpecial (mt FramedSimplex.IsSpecial.of_face h)]
      rfl

/-- The classes of plain parts in the coinvariants are invariant. -/
theorem mapDomain_plainPart_smul (hΓ : S.IsOriented) (g : S.Γ) (c : FramedSimplex S.Γ k →₀ ℤ) :
    letI := framedAction hΓ k
    letI := (lift hΓ).compAction (X := Simplex k) Simplex.neg_one_smul_simplex
    mapDomain (Quotient.mk'' : Simplex k → MulAction.orbitRel.Quotient S.Γ (Simplex k))
        (plainPart k (c.mapDomain (g • ·))) =
      mapDomain Quotient.mk'' (plainPart k c) := by
  let _ := framedAction hΓ k
  let _ := (lift hΓ).compAction (X := Simplex k) Simplex.neg_one_smul_simplex
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [mapDomain_add, map_add, ha, hb]
  | single σ m =>
    rw [mapDomain_single]
    by_cases h : σ.IsSpecial
    · rw [plainPart_single_of_isSpecial h, plainPart_single_of_isSpecial
        ((isSpecial_smul_iff hΓ g σ).2 h)]
    · have h' : (g • σ).toSimplex = g • σ.toSimplex := by
        show (g • σ.toSimplex).scale (fun i => σ.label i g) = _
        have e : (fun i => σ.label i g) = 0 := funext fun i => by
          rw [not_not.1 (not_exists.1 h i)]
          rfl
        rw [e, Simplex.scale_zero]
      rw [plainPart_single_of_not_isSpecial h, plainPart_single_of_not_isSpecial
        (mt (isSpecial_smul_iff hΓ g σ).1 h), mapDomain_single, mapDomain_single, h']
      exact congrArg (single · m) (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))

/-- **Multipliers can be removed.** A chain of framed tetrahedra with boundary zero in the
coinvariants has the values of a chain of decorated tetrahedra with boundary zero in the
coinvariants. -/
theorem exists_decorated_cycle (hΓ : S.IsOriented) {c : FramedSimplex S.Γ 4 →₀ ℤ} :
    letI := framedAction hΓ 3
    letI := (lift hΓ).compAction (X := Simplex 3) Simplex.neg_one_smul_simplex
    mapDomain (Quotient.mk'' : FramedSimplex S.Γ 3 →
        MulAction.orbitRel.Quotient S.Γ (FramedSimplex S.Γ 3))
      (linearCombination ℤ (framedBoundary 3) c) = 0 →
    ∃ c' : DecoratedSimplex.Chain 4,
      mapDomain (Quotient.mk'' : Simplex 3 → MulAction.orbitRel.Quotient S.Γ (Simplex 3))
        (boundary 3 c') = 0 ∧
      ∀ {A : Type} [AddCommGroup A] (Φ : ℂ → ℤ → ℤ → A),
        (∀ x p q, IsFiveTerm x p q → ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Φ (x i) (p i) (q i) = 0) →
        evalChain Φ (c.mapDomain FramedSimplex.toSimplex) = evalChain Φ c' := by
  let _ : ∀ k, MulAction S.Γ (FramedSimplex S.Γ k) := framedAction hΓ
  let _ : ∀ k, MulAction S.Γ (Special S.Γ k) := specialAction hΓ
  let _ := (lift hΓ).compAction (X := Simplex 3) Simplex.neg_one_smul_simplex
  intro hc
  obtain ⟨r, hr⟩ := exists_specialBoundary_coinvariants hΓ (c := specialPart 4 c) (by
    rw [specialBoundary_specialPart]
    refine map_eq_zero_of_coinvariants (lmapDomain ℤ ℤ Quotient.mk'' ∘ₗ specialPart 3)
      (fun g σ => ?_) hc
    have h := mapDomain_mk_smul g (specialPart 3 (single σ 1))
    rwa [← specialPart_mapDomain_smul hΓ, mapDomain_single] at h)
  set r' := r.mapDomain Subtype.val
  set c'' := c - linearCombination ℤ (framedBoundary 4) r' with hc''
  have hs : specialPart 4 c'' = specialPart 4 c - linearCombination ℤ (specialBoundary 4) r := by
    rw [hc'', map_sub, ← specialBoundary_specialPart, specialPart_mapDomain_val]
  have hD : linearCombination ℤ (framedBoundary 3) c'' =
      linearCombination ℤ (framedBoundary 3) c := by
    rw [hc'', map_sub, sub_eq_self]
    exact framedBoundary_linearCombination r'
  rw [← hs] at hr
  refine ⟨plainPart 4 c'', ?_, fun Φ hΦ => ?_⟩
  · have h := congrArg (lmapDomain ℤ ℤ (Quotient.mk'' : Simplex 3 →
      MulAction.orbitRel.Quotient S.Γ (Simplex 3))) (plainPart_framedBoundary c'')
    rw [map_add, hD] at h
    have h₁ := map_eq_zero_of_coinvariants (lmapDomain ℤ ℤ (Quotient.mk'' : Simplex 3 →
      MulAction.orbitRel.Quotient S.Γ (Simplex 3)) ∘ₗ plainPart 3) (fun g σ => by
        have h := mapDomain_plainPart_smul hΓ g (single σ 1)
        rwa [mapDomain_single] at h) hc
    have h₂ := map_eq_zero_of_coinvariants (lmapDomain ℤ ℤ (Quotient.mk'' : Simplex 3 →
      MulAction.orbitRel.Quotient S.Γ (Simplex 3)) ∘ₗ linearCombination ℤ
        fun σ : Special S.Γ 4 => plainPart 3 (framedBoundary 3 σ.1)) (fun g σ => by
        have h := mapDomain_plainPart_smul hΓ g (framedBoundary 3 σ.1)
        rw [← framedBoundary_smul] at h
        simp only [LinearMap.comp_apply, linearCombination_single, one_smul]
        exact h) hr
    simp only [LinearMap.comp_apply] at h₁ h₂
    rw [h₁, h₂, add_zero] at h
    exact h.symm
  · have h : c.mapDomain FramedSimplex.toSimplex = c''.mapDomain FramedSimplex.toSimplex +
        boundary 4 (r'.mapDomain FramedSimplex.toSimplex) := by
      rw [boundary_mapDomain_toSimplex, ← mapDomain_add, hc'', sub_add_cancel]
    have h' := map_eq_zero_of_coinvariants (linearCombination ℤ fun σ : Special S.Γ 4 =>
      evalChain Φ (single σ.1.toSimplex 1)) (fun g σ => by
        have e : (g • σ).1.toSimplex =
            ((lift hΓ).toFun g • σ.1.toSimplex).scale fun i => σ.1.label i g := rfl
        simp only [linearCombination_single, evalChain_single, e, Simplex.shape_scale,
          Simplex.flatP_scale, Simplex.flatQ_scale, Simplex.shape_smul, Simplex.flatP_smul,
          Simplex.flatQ_smul]) hr
    rw [h, map_add, evalChain_boundary Φ hΦ, add_zero, map_toSimplex_eq, h', add_zero]

end FurtherNotions.FilledCusps

end
