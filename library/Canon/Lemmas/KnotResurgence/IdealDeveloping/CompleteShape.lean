/-
The gluing and completeness equations of developed shapes.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Develop
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Developed shapes are complete

Around an edge the translates of the developed tetrahedra share its two endpoints, and the third
vertex of each is the fourth of the one before, so the parameters multiply to `1`.  Along a normal
loop of a cusp the directions of the sides crossed multiply to the linear part of the affine map
of the loop at the cusp.  That map fixes a null vector, so it is a rotation and a translation; a
free action allows no rotation.

## Main results

* `TuraevViro.IdealDeveloping.IsDevelopment.isCompleteShape`: developed shapes solve the gluing
  and completeness equations.
-/

noncomputable section

open Set Topology Finset
open Hyperbolic Hyperbolic.UpperHalfSpace
open UpperHalfSpace (edgeParameters)
open scoped MatrixGroups OnePoint

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

/-- The orderings of the vertices with their signs and edge indices. -/
theorem ordering_mem : ∀ π : Equiv.Perm (Fin 4),
    (π 0, π 1, π 2, π 3, (Equiv.Perm.sign π : ℤ), (leadingEdge π).parameterIndex) ∈
      ([
    (0, 1, 2, 3, 1, 0), (0, 1, 3, 2, -1, 0), (0, 2, 1, 3, -1, 1), (0, 2, 3, 1, 1, 1),
    (0, 3, 1, 2, 1, 2), (0, 3, 2, 1, -1, 2), (1, 0, 2, 3, -1, 0), (1, 0, 3, 2, 1, 0),
    (1, 2, 0, 3, 1, 2), (1, 2, 3, 0, -1, 2), (1, 3, 0, 2, -1, 1), (1, 3, 2, 0, 1, 1),
    (2, 0, 1, 3, 1, 1), (2, 0, 3, 1, -1, 1), (2, 1, 0, 3, -1, 2), (2, 1, 3, 0, 1, 2),
    (2, 3, 0, 1, 1, 0), (2, 3, 1, 0, -1, 0), (3, 0, 1, 2, -1, 2), (3, 0, 2, 1, 1, 2),
    (3, 1, 0, 2, 1, 1), (3, 1, 2, 0, -1, 1), (3, 2, 0, 1, -1, 0), (3, 2, 1, 0, 1, 0)] :
      List (Fin 4 × Fin 4 × Fin 4 × Fin 4 × ℤ × Fin 3)) := by
  decide +kernel

/-- **The cross-ratios of a shape** in the orderings of its vertices. -/
theorem shapeParameter_idealVertices {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) (π : Equiv.Perm (Fin 4)) :
    shapeParameter (idealVertices w ∘ π) =
      edgeParameters w (leadingEdge π).parameterIndex ^ (Equiv.Perm.sign π : ℤ) := by
  have h1' : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h := ordering_mem π
  generalize hu : (π 0, π 1, π 2, π 3, (Equiv.Perm.sign π : ℤ),
    (leadingEdge π).parameterIndex) = u at h
  simp only [shapeParameter, Function.comp_apply]
  fin_cases h <;> simp only [Prod.mk.injEq] at hu <;> obtain ⟨e0, e1, e2, e3, es, ei⟩ := hu <;>
    simp [e0, e1, e2, e3, es, ei, idealVertices, edgeParameters] <;> field_simp

/-- The reordering that carries a side through a vertex to the next one. -/
theorem transition_cases : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ 2 = 3 →
    (τ 1 = 1 ∧ τ 3 = 2 ∧ Equiv.Perm.sign τ = -1) ∨
      (τ 1 = 2 ∧ τ 3 = 1 ∧ Equiv.Perm.sign τ = 1) := by
  decide +kernel

/-- Möbius transformations are injective at infinity. -/
theorem moebiusAtInfinity_injective (g : SL(2, ℂ)) : Function.Injective (moebiusAtInfinity g) :=
  fun _ _ h => by simpa only [moebiusAtInfinity_inv_apply] using congrArg (moebiusAtInfinity g⁻¹) h

/-- A matrix that fixes the null vector of `∞` and acts freely or trivially has no rotation. -/
theorem eq_one_of_fix_infty {C : SL(2, ℂ)}
    (hfix : moebiusLinear C (nullVector ∞) = nullVector ∞)
    (hfree : ∀ p : Hyperbolic.UpperHalfSpace, moebius C p = p → moebius C = 1) :
    C 1 0 = 0 ∧ C 0 0 = C 1 1 := by
  have h := congrArg Turnover.herm hfix
  rw [herm_moebiusLinear, herm_nullVector, idealPointMatrix_infty] at h
  have h11 := congrFun (congrFun h 1) 1
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h11 h00
  have hc : C 1 0 = 0 := h11
  have ha : Complex.normSq (C 0 0) = 1 := by
    rw [Complex.mul_conj] at h00
    exact_mod_cast h00
  have had : C 0 0 * C 1 1 = 1 := by
    have := C.det_coe
    rwa [Matrix.det_fin_two, hc, mul_zero, sub_zero] at this
  have hd : Complex.normSq (C 1 1) = 1 := by
    have := congrArg Complex.normSq had
    rwa [map_mul, ha, one_mul, map_one] at this
  refine ⟨hc, ?_⟩
  by_contra hne
  have hsub : C 1 1 - C 0 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set p : Hyperbolic.UpperHalfSpace := Hyperbolic.UpperHalfSpace.mk (C 0 1 / (C 1 1 - C 0 0)) 1
      one_pos
  have hp : moebius C p = p := by
    show C • p = p
    refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
    · rw [smul_z_eq, hc]
      simp only [zero_mul, zero_add, map_zero, mul_zero, add_zero, hd, Complex.ofReal_one, div_one]
      have hdd : (starRingEnd ℂ) (C 1 1) = C 0 0 := by
        have e : C 1 1 * (starRingEnd ℂ) (C 1 1) = 1 := by rw [Complex.mul_conj, hd]; simp
        calc (starRingEnd ℂ) (C 1 1) = C 0 0 * C 1 1 * (starRingEnd ℂ) (C 1 1) := by
              rw [had, one_mul]
          _ = C 0 0 := by rw [mul_assoc, e, mul_one]
      rw [hdd]
      show (C 0 0 * (C 0 1 / (C 1 1 - C 0 0)) + C 0 1) * C 0 0 = C 0 1 / (C 1 1 - C 0 0)
      field_simp
      linear_combination C 0 1 * had
    · rw [smul_t_eq, hc]
      simp [hd]
  rcases (moebius_eq_one_iff C).1 (hfree p hp) with e | e <;>
    exact hne (by rw [e]; simp)

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {hI : ∀ t a, T.ideal t a} {F : FittedDecoration T z} {S : CompleteStructure (InteriorSpace T)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- The product over the tetrahedron edges of an edge. -/
theorem prod_edgeCount (e : T.Edge) (f : T.Tet → Fin 3 → ℂ)
    [Fintype {p : T.Tet × TetEdge // T.edge p.1 p.2 = e}] :
    ∏ t, ∏ j, f t j ^ T.edgeCount e t j =
      ∏ p : {p : T.Tet × TetEdge // T.edge p.1 p.2 = e}, f p.1.1 p.1.2.parameterIndex := by
  classical
  rw [Finset.prod_subtype (s := univ.filter fun p : T.Tet × TetEdge => T.edge p.1 p.2 = e)
    (h := by simp) (fun p => f p.1 p.2.parameterIndex) |>.symm,
    Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← Finset.prod_filter, ← Finset.prod_fiberwise' _ TetEdge.parameterIndex (f t)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_const, edgeCount, Finset.filter_filter]

/-- The holonomy of a loop is the product over its steps. -/
theorem holonomy_eq_prod (L : T.CuspLoop) {w : T.Tet → ℂ} (h0 : ∀ t, w t ≠ 0)
    (h1 : ∀ t, w t ≠ 1) :
    L.holonomy w = ∏ i, edgeParameters (w (L.step i).1) (leadingEdge (L.step i).2).parameterIndex ^
      (-(Equiv.Perm.sign (L.step i).2 : ℤ)) := by
  classical
  rw [CuspLoop.holonomy]
  calc ∏ t, ∏ j, edgeParameters (w t) j ^ L.cornerCount t j
      = ∏ t, ∏ j, ∏ i, if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
          then edgeParameters (w t) j ^ (-(Equiv.Perm.sign (L.step i).2 : ℤ)) else 1 := by
        refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ => ?_
        have hne : edgeParameters (w t) j ≠ 0 := by
          fin_cases j <;> simp [edgeParameters, h0 t, sub_ne_zero, h1 t, (h1 t).symm]
        simp only [CuspLoop.cornerCount]
        induction (Finset.univ : Finset (Fin (L.n + 1))) using Finset.induction with
        | empty => simp
        | insert i u hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hne, ih]
          split_ifs <;> simp
    _ = ∏ i, ∏ t, ∏ j, if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
          then edgeParameters (w t) j ^ (-(Equiv.Perm.sign (L.step i).2 : ℤ)) else 1 := by
        rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin (L.n + 1))))]
        exact Finset.prod_congr rfl fun t _ => Finset.prod_comm
    _ = _ := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [ite_and, Finset.prod_ite_eq]

namespace IsDevelopment

/-- The parameters around every edge multiply to one. -/
theorem prod_edge_eq_one (hD : IsDevelopment hI F S G) (hT : T.IsOrientedIdeal) (e : T.Edge) :
    ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1 := by
  classical
  rw [prod_edgeCount e fun t => edgeParameters (z t)]
  obtain ⟨⟨t₀, s₀⟩, he⟩ := Quot.exists_rep e
  obtain ⟨π₀, hπ₀, hs₀⟩ : ∃ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 ∧ leadingEdge π = s₀ := by
    exact (by decide +kernel : ∀ s : TetEdge, ∃ π : Equiv.Perm (Fin 4),
      Equiv.Perm.sign π = 1 ∧ leadingEdge π = s) s₀
  set A := linearOf (G t₀) (F.vec t₀ (π₀ 0))
  set B := linearOf (G t₀) (F.vec t₀ (π₀ 1))
  -- a translate of a tetrahedron whose edge has the endpoints of the chosen one
  let Q : T.Tet → Equiv.Perm (Fin 4) → (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) →
      Prop := fun t π k =>
    k ∈ S.Γ ∧ Equiv.Perm.sign π = 1 ∧
      linearOf (k * G t) (F.vec t (π 0)) = A ∧ linearOf (k * G t) (F.vec t (π 1)) = B
  have hnext : ∀ t π k, Q t π k → ∀ b, b ≠ π 0 → b ≠ π 1 → ∃ k',
      Q (T.neighbourSide t b).1 (T.gluingPerm t b * π * Equiv.swap 2 3) k' ∧
      ∀ c ≠ b, linearOf (k' * G (T.neighbourSide t b).1)
          (F.vec (T.neighbourSide t b).1 (T.gluingPerm t b c)) =
        linearOf (k * G t) (F.vec t c) := by
    rintro t π k ⟨hk, hπ, hA, hB⟩ b hb0 hb1
    obtain ⟨γ, hγ, -, hmap⟩ := hD.isPlacement.exists_step hT.2 t b
    have h : ∀ c ≠ b, linearOf (k * γ⁻¹ * G (T.neighbourSide t b).1)
          (F.vec (T.neighbourSide t b).1 (T.gluingPerm t b c)) =
        linearOf (k * G t) (F.vec t c) := fun c hc => by
      rw [linearOf_mul, LinearMap.comp_apply, ← hmap c hc, ← LinearMap.comp_apply, ← linearOf_mul,
        ← mul_assoc, inv_mul_cancel_right]
    refine ⟨k * γ⁻¹, ⟨S.Γ.mul_mem hk (S.Γ.inv_mem hγ), ?_, ?_, ?_⟩, h⟩
    · simp [hπ, hT.sign_gluingPerm t b]
    · simpa [Equiv.swap_apply_of_ne_of_ne] using (h _ hb0.symm).trans hA
    · simpa [Equiv.swap_apply_of_ne_of_ne] using (h _ hb1.symm).trans hB
  have hex : ∀ p : T.Tet × TetEdge, T.edge p.1 p.2 = e →
      ∃ π k, Q p.1 π k ∧ leadingEdge π = p.2 := by
    intro p hp
    have hpq : Relation.EqvGen T.EdgeStep (t₀, s₀) p := Quot.eq.1 (he.trans hp.symm)
    have hstep : ∀ p q, T.EdgeStep p q → ((∃ π k, Q p.1 π k ∧ leadingEdge π = p.2) ↔
        ∃ π k, Q q.1 π k ∧ leadingEdge π = q.2) := by
      rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, ht, hs, ht', hs'⟩
      simp only at ht hs ht' hs'
      subst ht ht'
      have hedge : ∀ (g π : Equiv.Perm (Fin 4)) (u : TetEdge),
          u.1 = (leadingEdge π).1.image g → leadingEdge (g * π * Equiv.swap 2 3) = u :=
        fun g π u hu => Subtype.ext <| by
          rw [hu]
          simp [leadingEdge, Finset.image_insert, Equiv.swap_apply_of_ne_of_ne]
      constructor
      · rintro ⟨π, k, hQ, rfl⟩
        simp only [leadingEdge, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        obtain ⟨k', hQ', -⟩ := hnext _ _ _ hQ _ hs.1 hs.2
        rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at hQ'
        exact ⟨_, k', hQ', hedge _ _ _ hs'⟩
      · rintro ⟨π, k, hQ, rfl⟩
        have hne : ∀ c, c ∈ (leadingEdge π).1 → (T.side (f, true)).2 ≠ c := by
          intro c hc h
          rw [hs', Finset.mem_image] at hc
          obtain ⟨d, hd, rfl⟩ := hc
          exact hs ((T.perm f).injective ((T.perm_apex f).trans h) ▸ hd)
        obtain ⟨k', hQ', -⟩ := hnext _ _ _ hQ _ (hne _ (by simp [leadingEdge]))
          (hne _ (by simp [leadingEdge]))
        rw [T.neighbourSide_side_true, T.gluingPerm_side_true] at hQ'
        refine ⟨_, k', hQ', hedge _ _ _ ?_⟩
        rw [hs', Finset.image_image]
        simp
    suffices H : ∀ a b, Relation.EqvGen T.EdgeStep a b → ((∃ π k, Q a.1 π k ∧ leadingEdge π = a.2) ↔
        ∃ π k, Q b.1 π k ∧ leadingEdge π = b.2) from
      (H _ _ hpq).1 ⟨π₀, 1, ⟨S.Γ.one_mem, hπ₀, by rw [one_mul], by rw [one_mul]⟩, hs₀⟩
    intro a b hab
    induction hab with
    | rel a b h => exact hstep a b h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have huniq : ∀ t π π' k k', Q t π k → Q t π' k' → leadingEdge π = leadingEdge π' →
      k = k' ∧ π = π' := by
    rintro t π π' k k' ⟨hk, hπ, hA, hB⟩ ⟨hk', hπ', hA', hB'⟩ hs
    have hord : ∀ σ σ' : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 → Equiv.Perm.sign σ' = 1 →
        leadingEdge σ = leadingEdge σ' →
        (σ 0 = σ' 0 ∧ σ 1 = σ' 1 ∧ σ = σ') ∨ (σ 0 = σ' 1 ∧ σ 1 = σ' 0) := by
      decide +kernel
    have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
    have hmid : (k * G t) (straighten (F.isDecoration t) (edgeMid hne)) =
        (k' * G t) (straighten (F.isDecoration t) (edgeMid hne)) := by
      refine sheetVector_injective ?_
      rw [← linearOf_sheetVector, ← linearOf_sheetVector, sheetVector_straighten, map_smul,
        map_smul, combination_edgeMid, map_smul, map_smul, map_add, map_add, hA, hB]
      congr 2
      rcases hord π π' hπ hπ' hs with ⟨e0, e1, -⟩ | ⟨e0, e1⟩
      · rw [e0, e1, hA', hB']
      · rw [e0, e1, hA', hB', add_comm]
    have hkk : k = k' := by
      have h : (k'⁻¹ * k) (G t (straighten (F.isDecoration t) (edgeMid hne))) =
          G t (straighten (F.isDecoration t) (edgeMid hne)) := by
        simp only [IsometryEquiv.mul_apply] at hmid ⊢
        rw [hmid, IsometryEquiv.inv_apply_self]
      exact (inv_mul_eq_one.1 (S.free _ (S.Γ.mul_mem (S.Γ.inv_mem hk') hk) _ h)).symm
    subst hkk
    refine ⟨rfl, ?_⟩
    rcases hord π π' hπ hπ' hs with ⟨-, -, h⟩ | ⟨e0, -⟩
    · exact h
    · have := (F.linearIndependent_vec t).injective
        (linearOf_injective _ (hA'.trans hA.symm))
      exact absurd (this.trans e0) (π'.injective.ne (by decide))
  choose π k hQ hlead using fun p : {p : T.Tet × TetEdge // T.edge p.1 p.2 = e} => hex p.1 p.2
  have hb : ∀ p, π p 2 ≠ π p 0 ∧ π p 2 ≠ π p 1 := fun p =>
    ⟨(π p).injective.ne (by decide), (π p).injective.ne (by decide)⟩
  -- the next tetrahedron around the edge
  let σ : {p : T.Tet × TetEdge // T.edge p.1 p.2 = e} →
      {p : T.Tet × TetEdge // T.edge p.1 p.2 = e} := fun p =>
    ⟨((T.neighbourSide p.1.1 (π p 2)).1,
      leadingEdge (T.gluingPerm p.1.1 (π p 2) * π p * Equiv.swap 2 3)), by
        refine Eq.trans ?_ p.2
        obtain ⟨⟨t, s⟩, hp⟩ := p
        have hl := hlead ⟨(t, s), hp⟩
        have hb' := hb ⟨(t, s), hp⟩
        simp only at hl ⊢
        generalize π ⟨(t, s), hp⟩ = ρ at hl hb' ⊢
        subst hl
        obtain ⟨f, c, hf⟩ := T.exists_side_eq (t, ρ 2)
        cases c
        · obtain ⟨rfl, hr⟩ : (T.side (f, false)).1 = t ∧ (T.side (f, false)).2 = ρ 2 := by
            simp [hf]
          rw [← hr, T.neighbourSide_side_false, T.gluingPerm_side_false]
          refine (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩).symm
          · simp [leadingEdge, hr, hb'.1, hb'.2]
          · simp [leadingEdge, Finset.image_insert, Equiv.swap_apply_of_ne_of_ne]
        · obtain ⟨rfl, hr⟩ : (T.side (f, true)).1 = t ∧ (T.side (f, true)).2 = ρ 2 := by
            simp [hf]
          rw [← hr, T.neighbourSide_side_true, T.gluingPerm_side_true]
          refine Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩
          · simp [leadingEdge, Equiv.swap_apply_of_ne_of_ne, Equiv.eq_symm_apply, T.perm_apex, hr,
              hb'.1, hb'.2]
          · simp [leadingEdge, Finset.image_insert, Equiv.swap_apply_of_ne_of_ne]⟩
  have hσ : ∀ p, π (σ p) = T.gluingPerm p.1.1 (π p 2) * π p * Equiv.swap 2 3 ∧
      ∀ c ≠ π p 2, linearOf (k (σ p) * G (σ p).1.1)
          (F.vec (σ p).1.1 (T.gluingPerm p.1.1 (π p 2) c)) =
        linearOf (k p * G p.1.1) (F.vec p.1.1 c) := by
    intro p
    obtain ⟨k', hQ', h⟩ := hnext _ _ _ (hQ p) _ (hb p).1 (hb p).2
    obtain ⟨hk, hπ⟩ := huniq _ _ _ _ _ (hQ (σ p)) hQ' (hlead (σ p))
    exact ⟨hπ, hk ▸ h⟩
  have hinj : Function.Injective σ := by
    intro p q hpq
    have h1 := (hσ p).1
    have h2 := (hσ q).1
    have happ : ∀ r, π (σ r) 3 = (T.neighbourSide r.1.1 (π r 2)).2 := fun r => by
      rw [(hσ r).1]
      simp [T.gluingPerm_apply_self]
    have hside : T.neighbourSide p.1.1 (π p 2) = T.neighbourSide q.1.1 (π q 2) :=
      Prod.ext (congrArg (fun r => r.1.1) hpq) ((happ p).symm.trans (by rw [hpq, happ q]))
    have hback := T.neighbourSide_neighbourSide p.1.1 (π p 2)
    rw [hside, T.neighbourSide_neighbourSide] at hback
    obtain ⟨ht, h2'⟩ := Prod.mk.inj hback
    rw [← hpq, h1, ← ht, ← h2'] at h2
    have hπ : π p = π q := mul_left_cancel (mul_right_cancel h2)
    exact Subtype.ext (Prod.ext ht.symm (by rw [← hlead p, hπ, hlead q]))
  -- coordinates in which the edge runs from `∞` to `0`
  choose g hg using hD.mem
  have hk : ∀ p, ∃ h : SL(2, ℂ), moebius h = k p := fun p => hD.group_le (hQ p).1
  choose h hh using hk
  let pt : {p : T.Tet × TetEdge // T.edge p.1 p.2 = e} → Fin 4 → OnePoint ℂ := fun p c =>
    moebiusAtInfinity (h p * g p.1.1) (idealVertices (z p.1.1) c)
  have hpt : ∀ p q c d, linearOf (k p * G p.1.1) (F.vec p.1.1 c) =
      linearOf (k q * G q.1.1) (F.vec q.1.1 d) → pt p c = pt q d := fun p q c d e => by
    rw [← hh p, ← hh q, ← hg, ← hg, ← map_mul, ← map_mul, linearOf_moebius, linearOf_moebius] at e
    exact F.point_eq_of_vec_eq e
  rcases isEmpty_or_nonempty {p : T.Tet × TetEdge // T.edge p.1 p.2 = e} with hE | ⟨⟨p₀⟩⟩
  · simp
  have hinjpt : ∀ p, Function.Injective (pt p) := fun p c d hcd => by
    exact idealVertices_injective (F.ne_zero _) (F.ne_one p.1.1)
      (moebiusAtInfinity_injective _ hcd)
  obtain ⟨N, hN, hN'⟩ := exists_moebiusAtInfinity_eq ((hinjpt p₀).ne ((π p₀).injective.ne
    (show (0 : Fin 4) ≠ 1 by decide)))
  have hcoord : ∀ p, ∃ c₂ c₃ : ℂ, c₂ ≠ 0 ∧ moebiusAtInfinity N⁻¹ (pt p (π p 2)) = c₂ ∧
      moebiusAtInfinity N⁻¹ (pt p (π p 3)) = c₃ ∧
      edgeParameters (z p.1.1) p.1.2.parameterIndex = c₃ / c₂ := by
    intro p
    have h0 : moebiusAtInfinity N⁻¹ (pt p (π p 0)) = ∞ := by
      rw [hpt p p₀ _ (π p₀ 0) ((hQ p).2.2.1.trans (hQ p₀).2.2.1.symm), ← hN,
        moebiusAtInfinity_inv_apply]
    have h1 : moebiusAtInfinity N⁻¹ (pt p (π p 1)) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [hpt p p₀ _ (π p₀ 1) ((hQ p).2.2.2.trans (hQ p₀).2.2.2.symm), ← hN',
        moebiusAtInfinity_inv_apply]
    have hinj' : Function.Injective fun c => moebiusAtInfinity N⁻¹ (pt p c) := fun c d hcd =>
      hinjpt p (moebiusAtInfinity_injective _ hcd)
    obtain ⟨c₂, hc₂⟩ := OnePoint.ne_infty_iff_exists.1 fun e => hinj'.ne
      ((π p).injective.ne (show (2 : Fin 4) ≠ 0 by decide)) (e.trans h0.symm)
    obtain ⟨c₃, hc₃⟩ := OnePoint.ne_infty_iff_exists.1 fun e => hinj'.ne
      ((π p).injective.ne (show (3 : Fin 4) ≠ 0 by decide)) (e.trans h0.symm)
    refine ⟨c₂, c₃, fun e => hinj'.ne ((π p).injective.ne (show (2 : Fin 4) ≠ 1 by decide))
      ((hc₂.symm.trans (by rw [e])).trans h1.symm), hc₂.symm, hc₃.symm, ?_⟩
    have key : shapeParameter (idealVertices (z p.1.1) ∘ π p) =
        shapeParameter ![∞, ((0 : ℂ) : OnePoint ℂ), (c₂ : OnePoint ℂ), (c₃ : OnePoint ℂ)] := by
      rw [← shapeParameter_smul (N⁻¹ * (h p * g p.1.1)) (idealVertices (z p.1.1) ∘ π p)]
      refine congrArg _ (funext fun i => ?_)
      show moebiusAtInfinity (N⁻¹ * (h p * g p.1.1)) (idealVertices (z p.1.1) (π p i)) = _
      rw [moebiusAtInfinity_mul]
      fin_cases i
      exacts [h0, h1, hc₂.symm, hc₃.symm]
    rw [shapeParameter_idealVertices (F.ne_zero _) (F.ne_one _), shapeParameter_infty,
      (hQ p).2.1, hlead p] at key
    simpa using key
  choose c₂ c₃ hne hc₂ hc₃ hfac using hcoord
  simp only [hfac, Finset.prod_div_distrib]
  rw [div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun p _ => hne p),
    ← Fintype.prod_bijective σ (Finite.injective_iff_bijective.1 hinj) c₃ c₂ fun p => ?_]
  have hcd : π (σ p) 2 = T.gluingPerm p.1.1 (π p 2) (π p 3) := by
    rw [(hσ p).1]
    simp
  have heq := hpt _ _ _ _ ((hσ p).2 (π p 3) ((π p).injective.ne (by decide)))
  rw [← hcd] at heq
  exact OnePoint.coe_injective ((hc₃ p).symm.trans ((by rw [heq]) : _ = _) |>.trans (hc₂ (σ p)))

/-- **The holonomy of every normal loop is one.** -/
theorem holonomy_eq_one (hD : IsDevelopment hI F S G) (hT : T.IsOrientedIdeal) (L : T.CuspLoop) :
    L.holonomy z = 1 := by
  classical
  set N := L.n + 1
  let st : ℕ → T.Tet × Equiv.Perm (Fin 4) := fun i => L.step (Fin.ofNat (L.n + 1) i)
  have hst : ∀ i, L.step (Fin.ofNat (L.n + 1) i + 1) = st (i + 1) := fun i =>
    congrArg L.step (Fin.ext (by simp [Fin.val_add, Fin.ofNat]))
  choose γ hγ _ hγmap using fun i : ℕ => hD.isPlacement.exists_step hT.2 (st i).1 ((st i).2 3)
  have hnb : ∀ i, (st (i + 1)).1 = (T.neighbourSide (st i).1 ((st i).2 3)).1 ∧
      (st (i + 1)).2 2 = T.gluingPerm (st i).1 ((st i).2 3) ((st i).2 3) ∧
      (st (i + 1)).2 0 = T.gluingPerm (st i).1 ((st i).2 3) ((st i).2 0) := fun i => by
    have h1 := L.tet_step_succ (Fin.ofNat (L.n + 1) i)
    have h2 := L.vertex_step_succ (Fin.ofNat (L.n + 1) i)
    rw [hst] at h1 h2
    exact ⟨congrArg Prod.fst h1, (congrArg Prod.snd h1).trans (T.gluingPerm_apply_self _ _).symm,
      h2⟩
  -- the translates along the loop
  let W : ℕ → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace := fun i => Nat.rec 1 (fun j w
      => w * (γ j)⁻¹) i
  have hW : ∀ i, W i ∈ S.Γ := fun i => by
    induction i with
    | zero => exact S.Γ.one_mem
    | succ i ih => exact S.Γ.mul_mem ih (S.Γ.inv_mem (hγ i))
  let V : ℕ → Fin 4 → Fin 4 → ℝ := fun i c =>
    linearOf (W i * G (st i).1) (F.vec (st i).1 c)
  have hV : ∀ i c, c ≠ (st i).2 3 →
      V (i + 1) (T.gluingPerm (st i).1 ((st i).2 3) c) = V i c := fun i c hc => by
    simp only [V]
    rw [(hnb i).1, show W (i + 1) = W i * (γ i)⁻¹ from rfl, linearOf_mul, LinearMap.comp_apply,
      ← hγmap i c hc, ← LinearMap.comp_apply, ← linearOf_mul, ← mul_assoc, inv_mul_cancel_right]
  have hA : ∀ i, V i ((st i).2 0) = V 0 ((st 0).2 0) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [(hnb i).2.2, hV i _ ((st i).2.injective.ne (by decide)), ih]
  have hN0 : st N = st 0 := congrArg L.step (Fin.ext (by simp [Fin.ofNat, N]))
  -- coordinates at the cusp
  choose g hg using hD.mem
  choose w hw using fun i => hD.group_le (hW i)
  let pt : ℕ → Fin 4 → OnePoint ℂ := fun i c =>
    moebiusAtInfinity (w i * g (st i).1) (idealVertices (z (st i).1) c)
  have hVeq : ∀ i c, V i c = moebiusLinear (w i * g (st i).1) (F.vec (st i).1 c) := fun i c => by
    rw [← linearOf_moebius, map_mul, hw, hg]
  have hpt : ∀ i j c d, V i c = V j d → pt i c = pt j d := fun i j c d e =>
    F.point_eq_of_vec_eq (((hVeq i c).symm.trans e).trans (hVeq j d))
  have hinjpt : ∀ i, Function.Injective (pt i) := fun i c d hcd => by
    exact idealVertices_injective (F.ne_zero _) (F.ne_one (st i).1)
      (moebiusAtInfinity_injective _ hcd)
  obtain ⟨Q, hQ⟩ : ∃ Q : SL(2, ℂ), moebiusAtInfinity Q ∞ = pt 0 ((st 0).2 0) := by
    obtain ⟨Q, hQ, -⟩ := exists_moebiusAtInfinity_eq
      ((hinjpt 0).ne ((st 0).2.injective.ne (show (0 : Fin 4) ≠ 1 by decide)))
    exact ⟨Q, hQ⟩
  let x : ℕ → Fin 4 → OnePoint ℂ := fun i j => moebiusAtInfinity Q⁻¹ (pt i ((st i).2 j))
  have hx0 : ∀ i, x i 0 = ∞ := fun i => by
    simp only [x]
    rw [hpt i 0 _ _ (hA i), ← hQ, moebiusAtInfinity_inv_apply]
  have hxinj : ∀ i, Function.Injective (x i) := fun i a b hab =>
    (st i).2.injective (hinjpt i (moebiusAtInfinity_injective _ hab))
  have hcx : ∀ i j, j ≠ 0 → ∃ c : ℂ, x i j = c := fun i j hj => by
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 fun e => (hxinj i).ne hj (e.trans (hx0 i).symm)
    exact ⟨c, hc.symm⟩
  choose c hc using fun i (j : {j : Fin 4 // j ≠ 0}) => hcx i j.1 j.2
  let c₁ : ℕ → ℂ := fun i => c i ⟨1, by decide⟩
  let c₂ : ℕ → ℂ := fun i => c i ⟨2, by decide⟩
  let c₃ : ℕ → ℂ := fun i => c i ⟨3, by decide⟩
  let s : ℕ → ℂ := fun i => ((Equiv.Perm.sign (st i).2 : ℤ) : ℂ)
  let d : ℕ → ℂ := fun i => s i * (c₃ i - c₁ i)
  have hs0 : ∀ i, s i ≠ 0 := fun i => by simp [s]
  have hd : ∀ i, d i ≠ 0 := fun i => mul_ne_zero (hs0 i) (sub_ne_zero.2 fun e =>
    (hxinj i).ne (show (3 : Fin 4) ≠ 1 by decide) ((hc i ⟨3, by decide⟩).trans
      ((congrArg _ e).trans (hc i ⟨1, by decide⟩).symm)))
  have hfac : ∀ i, edgeParameters (z (st i).1) (leadingEdge (st i).2).parameterIndex ^
      (-(Equiv.Perm.sign (st i).2 : ℤ)) = s i * (c₂ i - c₁ i) / d i := fun i => by
    have key : shapeParameter (idealVertices (z (st i).1) ∘ (st i).2) =
        shapeParameter ![∞, (c₁ i : OnePoint ℂ), (c₂ i : OnePoint ℂ), (c₃ i : OnePoint ℂ)] := by
      rw [← shapeParameter_smul (Q⁻¹ * (w i * g (st i).1))
        (idealVertices (z (st i).1) ∘ (st i).2)]
      refine congrArg _ (funext fun j => ?_)
      show moebiusAtInfinity (Q⁻¹ * (w i * g (st i).1))
        (idealVertices (z (st i).1) ((st i).2 j)) = _
      rw [moebiusAtInfinity_mul]
      fin_cases j
      exacts [hx0 i, hc i ⟨1, by decide⟩, hc i ⟨2, by decide⟩, hc i ⟨3, by decide⟩]
    rw [shapeParameter_idealVertices (F.ne_zero _) (F.ne_one _), shapeParameter_infty] at key
    rw [zpow_neg, key, inv_div, mul_div_mul_left _ _ (hs0 i)]
  have hnext : ∀ i, d (i + 1) = s i * (c₂ i - c₁ i) := fun i => by
    set g' := T.gluingPerm (st i).1 ((st i).2 3)
    set τ := (g' * (st i).2)⁻¹ * (st (i + 1)).2
    have hπ : (st (i + 1)).2 = g' * (st i).2 * τ := (mul_inv_cancel_left _ _).symm
    have hτ : ∀ j k, (st (i + 1)).2 j = g' ((st i).2 k) → τ j = k := fun j k h => by
      refine (g' * (st i).2).injective ?_
      rw [← Equiv.Perm.mul_apply, ← hπ, h]
      rfl
    have hxx : ∀ j k, k ≠ 3 → τ j = k → x (i + 1) j = x i k := fun j k hk h => by
      simp only [x]
      rw [hπ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h,
        hpt _ _ _ _ (hV i _ ((st i).2.injective.ne hk))]
    have hsgn : s (i + 1) = -(s i * ((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
      simp only [s]
      rw [hπ, map_mul, map_mul, hT.sign_gluingPerm]
      push_cast
      ring
    have hco : ∀ (j k : {j : Fin 4 // j ≠ 0}), k.1 ≠ 3 → τ j.1 = k.1 → c (i + 1) j = c i k :=
      fun j k hk h => OnePoint.coe_injective
        (((hc _ j).symm.trans (hxx _ _ hk h)).trans (hc i k))
    simp only [d, c₁, c₂, c₃, hsgn]
    rcases transition_cases τ (hτ 0 0 (hnb i).2.2) (hτ 2 3 (hnb i).2.1) with
      ⟨h1, h3, hs⟩ | ⟨h1, h3, hs⟩
    · rw [hco ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) h1,
        hco ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide) h3, hs]
      push_cast
      ring
    · rw [hco ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) h1,
        hco ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) h3, hs]
      push_cast
      ring
  have hhol : L.holonomy z = ∏ i ∈ Finset.range N, d (i + 1) / d i := by
    rw [holonomy_eq_prod L F.ne_zero F.ne_one, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hnext, ← hfac]
    simp [st]
  have htel : ∀ n, ∏ i ∈ Finset.range n, d (i + 1) / d i = d n / d 0 := fun n => by
    induction n with
    | zero => simp [hd]
    | succ n ih => rw [Finset.prod_range_succ, ih]; field_simp [hd n, hd 0]
  rw [hhol, htel]
  -- the affine map of the loop has no rotation
  rw [div_eq_one_iff_eq (hd 0)]
  have hpt_ : ∀ j, x N j = moebiusAtInfinity (Q⁻¹ * w N * (w 0)⁻¹ * Q) (x 0 j) := fun j => by
    simp only [x, pt, hN0, ← moebiusAtInfinity_mul]
    congr 1
    simp [mul_assoc]
  set C := Q⁻¹ * w N * (w 0)⁻¹ * Q with hC
  have hmC : moebius C = (moebius Q)⁻¹ * W N * moebius Q := by
    rw [hC, map_mul, map_mul, map_mul, map_inv, map_inv, hw, hw, show W 0 = 1 from rfl, inv_one,
      mul_one]
  obtain ⟨κ, hκ, hκQ⟩ := exists_smul_nullVector Q ∞
  obtain ⟨κ', hκ', hκg⟩ :=
    exists_smul_nullVector (w 0 * g (st 0).1) (idealVertices (z (st 0).1) ((st 0).2 0))
  have hV0 : V 0 ((st 0).2 0) =
      (F.scale (st 0).1 ((st 0).2 0) * κ' * κ⁻¹) • moebiusLinear Q (nullVector ∞) := by
    rw [hVeq, FittedDecoration.vec, map_smul, hκg, hκQ, hQ, smul_smul, smul_smul,
      inv_mul_cancel_right₀ hκ.ne']
  have hfix : linearOf (W N) (V 0 ((st 0).2 0)) = V 0 ((st 0).2 0) := by
    conv_rhs => rw [← hA N]
    simp only [V, hN0, ← LinearMap.comp_apply, ← linearOf_mul, show W 0 = 1 from rfl, one_mul]
  have hC0 : moebiusLinear C (nullVector ∞) = nullVector ∞ := by
    rw [hV0, map_smul] at hfix
    have hpos : F.scale (st 0).1 ((st 0).2 0) * κ' * κ⁻¹ ≠ 0 :=
      (mul_pos (mul_pos (F.scale_pos _ _) hκ') (inv_pos.2 hκ)).ne'
    have hfix' := smul_right_injective _ hpos hfix
    rw [← linearOf_moebius C, hmC, linearOf_mul, linearOf_mul, linearOf_moebius,
      LinearMap.comp_apply, LinearMap.comp_apply, hfix', ← linearOf_moebius Q,
      ← LinearMap.comp_apply, ← linearOf_mul, inv_mul_cancel, linearOf_one, LinearMap.id_apply]
  have hfree : ∀ p, moebius C p = p → moebius C = 1 := fun p hp => by
    rw [hmC] at hp ⊢
    have h : W N (moebius Q p) = moebius Q p := by
      have := congrArg (moebius Q) hp
      simpa [IsometryEquiv.mul_apply] using this
    rw [S.free _ (hW N) _ h, mul_one, inv_mul_cancel]
  obtain ⟨h10, h00⟩ := eq_one_of_fix_infty hC0 hfree
  have hd11 : C 1 1 ≠ 0 := fun h => by
    have := C.det_coe
    rw [Matrix.det_fin_two, h10, h, mul_zero, mul_zero, sub_zero] at this
    exact zero_ne_one this
  have hshift : ∀ j : {j : Fin 4 // j ≠ 0}, c N j = c 0 j + C 0 1 / C 1 1 := fun j => by
    refine OnePoint.coe_injective ?_
    rw [← hc N j, hpt_, hc 0 j]
    simp [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_some_eq_ite, h10,
      hd11, h00, add_div]
  simp only [d, s, c₁, c₃, hN0, hshift]
  ring

/-- **Developed shapes are complete.** -/
theorem isCompleteShape (hD : IsDevelopment hI F S G) (hT : T.IsOrientedIdeal) :
    T.IsCompleteShape z :=
  ⟨hT, fun t => ⟨F.ne_zero t, F.ne_one t⟩, hD.prod_edge_eq_one hT, hD.holonomy_eq_one hT⟩

end IsDevelopment

end TuraevViro.IdealDeveloping
