/-
Numbers of solutions for parameters which depend on others by an isomorphism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FurtherParameter

/-!
# Changes of the parameters

Let the parameters of a problem be given by others, by an isomorphism and a translation.  Then the
solutions correspond to each other, and their signs change by a sign which belongs to the
isomorphism alone.

## Main results

* `FurtherProofs.InstantonKnot.exists_signOf_comp`: the signs of linearised problems.
* `FurtherProofs.InstantonKnot.Problem.number_comp`: the numbers of solutions.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private theorem exists_sign_comp {p p' q : ℕ} (h : p' = p) (α : (Fin p' → ℝ) ≃L[ℝ] (Fin p → ℝ)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
      (o : Orientation D) {z : Z} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}, corner S = D z →
        S.IsInvertible → o.sign z (S ∘L (ContinuousLinearMap.id ℝ E).prodMap
          (α : (Fin p' → ℝ) →L[ℝ] Fin p → ℝ)) = s * o.sign z S := by
  subst h
  have h1 : LinearMap.det α.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' α.toLinearEquiv).ne_zero
  refine ⟨SignType.sign (LinearMap.det α.toLinearMap), ?_, fun {Z} _ {D} o {z S} hS hSi => ?_⟩
  · rcases h1.lt_or_gt with h1 | h1
    · exact .inr (by rw [sign_neg h1]; rfl)
    · exact .inl (by rw [sign_pos h1]; rfl)
  · have h2 := o.sign_onSecond hS hSi α (.refl ℝ _)
    have h3 : LinearMap.det (ContinuousLinearEquiv.refl ℝ (Fin q → ℝ)).toLinearMap = 1 :=
      LinearMap.det_id
    rw [h3, sign_one, SignType.coe_one, mul_one] at h2
    exact h2

variable (E F) {Λ Λ' : Type*} (Φ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- **The sign of a problem whose parameters are given by others** is the sign of the problem, up to
a sign which belongs to the change of the parameters. -/
theorem exists_signOf_comp (e : Λ' ≃L[ℝ] Λ) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z}
      {L : Λ × E →L[ℝ] F × Φ}, .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E = D z → L.IsInvertible →
        o.signOf z (L ∘L (e : Λ' →L[ℝ] Λ).prodMap (.id ℝ E)) = s * o.signOf z L := by
  obtain ⟨s, hs, h⟩ := exists_sign_comp (E := E) (F := F) (q := finrank ℝ Φ) e.finrank_eq
    ((finBasis ℝ Λ').equivFunL.symm.trans (e.trans (finBasis ℝ Λ).equivFunL))
  refine ⟨s, hs, fun {Z} _ {D} o {z L} hz hL => ?_⟩
  rw [Orientation.signOf, Orientation.signOf,
    ← h o ((corner_bordered L).trans hz) (isInvertible_bordered hL)]
  congr 1
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : (finBasis ℝ Λ).equivFunL.symm ((finBasis ℝ Λ).equivFunL
      (e ((finBasis ℝ Λ').equivFunL.symm x.2))) = e ((finBasis ℝ Λ').equivFunL.symm x.2) :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  exact congrArg (fun l => ((L (l, x.1)).1, (finBasis ℝ Φ).equivFunL (L (l, x.1)).2)) h1.symm

end Operators

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Λ' Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {P : Problem 𝒯 Λ Φ} {e : Λ' ≃L[ℝ] Λ} {v : Λ} {z : Λ' × (M → V)}

/-- The linearised problem for other parameters. -/
theorem isLinearization_comp_iff {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    (P.comp (e · + v)).IsLinearization z
        (L ∘L (e : Λ' →L[ℝ] Λ).prodMap (.id ℝ 𝒯.bundle.jets)) ↔
      P.IsLinearization (e z.1 + v, z.2) L := by
  refine ⟨fun h => ?_, fun h => h.comp (π := (e : Λ' →L[ℝ] Λ)) fun m => ?_⟩
  · have h1 : (P.comp (e · + v)).IsLinearization (e.symm (e z.1 + v - v), z.2)
        (L ∘L (e : Λ' →L[ℝ] Λ).prodMap (.id ℝ 𝒯.bundle.jets)) := by
      rwa [add_sub_cancel_right, e.symm_apply_apply]
    have h2 := h1.comp (f := fun l => e.symm (l - v)) (π := (e.symm : Λ →L[ℝ] Λ'))
      (l' := e z.1 + v) fun m => by simp [add_sub_right_comm, map_add]
    have h3 : (P.comp (e · + v)).comp (fun l => e.symm (l - v)) = P := by
      simp [comp, Function.comp_def]
    rw [h3] at h2
    convert h2 using 1
    ext x <;> simp
  · simp [add_right_comm]

/-- The linearised problems correspond to each other. -/
theorem exists_isLinearization_comp_iff
    {p : (Λ' × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → Prop} :
    (∃ L, (P.comp (e · + v)).IsLinearization z L ∧ p L) ↔
      ∃ L, P.IsLinearization (e z.1 + v, z.2) L ∧
        p (L ∘L (e : Λ' →L[ℝ] Λ).prodMap (.id ℝ 𝒯.bundle.jets)) := by
  refine ⟨fun ⟨L, hL, hp⟩ => ?_, fun ⟨L, hL, hp⟩ => ⟨_, isLinearization_comp_iff.2 hL, hp⟩⟩
  obtain ⟨L, rfl⟩ : ∃ L' : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ,
      L' ∘L (e : Λ' →L[ℝ] Λ).prodMap (.id ℝ 𝒯.bundle.jets) = L :=
    ⟨L ∘L (e.symm : Λ →L[ℝ] Λ').prodMap (.id ℝ 𝒯.bundle.jets),
      ContinuousLinearMap.ext fun x => congrArg (fun l => L (l, x.2)) (e.symm_apply_apply x.1)⟩
  exact ⟨L, isLinearization_comp_iff.1 hL, hp⟩

/-- Regular solutions correspond to each other. -/
theorem isRegular_comp_iff : (P.comp (e · + v)).IsRegular z ↔ P.IsRegular (e z.1 + v, z.2) :=
  exists_isLinearization_comp_iff.trans <| exists_congr fun _ => and_congr_right' <|
    ContinuousLinearMap.isInvertible_comp_equiv (e := e.prodCongr (.refl ℝ 𝒯.bundle.jets))

/-- **The number of solutions for other parameters.**  The sign `s` belongs to the change of the
parameters. -/
theorem number_comp {K : Set (Λ × (M → V))}
    {sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ}
    {sgn' : Λ' × (M → V) → (Λ' × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ} {s : ℤ}
    (h : ∀ z ∈ P.solutions K, ∀ z' ∈ P.solutions K, z.1 = z'.1 → 𝒯.IsGaugeEquivalent z.2 z'.2 →
      P.IsRegular z → P.IsRegular z' ∧ sgn z (P.linearization z) = sgn z' (P.linearization z'))
    (hs : ∀ z : Λ' × (M → V), (e z.1 + v, z.2) ∈ P.solutions K → ∀ L,
      P.IsLinearization (e z.1 + v, z.2) L → L.IsInvertible →
        sgn' z (L ∘L (e : Λ' →L[ℝ] Λ).prodMap (.id ℝ 𝒯.bundle.jets)) =
          s * sgn (e z.1 + v, z.2) L) :
    (P.comp (e · + v)).number {z | (e z.1 + v, z.2) ∈ K} sgn' = s * P.number K sgn := by
  classical
  let f : Λ' × (M → V) ≃ Λ × (M → V) :=
    (e.toEquiv.trans (Equiv.addRight v)).prodCongr (Equiv.refl _)
  let g : (P.comp (e · + v)).solutions {z | (e z.1 + v, z.2) ∈ K} ≃ P.solutions K :=
    f.subtypeEquiv fun z => and_congr_left' ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
  let q : Quotient ((P.comp (e · + v)).setoid {z | (e z.1 + v, z.2) ∈ K}) ≃
      Quotient (P.setoid K) :=
    Quotient.congr g fun z z' => and_congr_left'
      (e.toEquiv.trans (Equiv.addRight v)).injective.eq_iff.symm
  rw [number, number, count, count, ← smul_eq_mul, smul_finsum]
  refine finsum_eq_of_bijective q q.bijective fun c => ?_
  have h0 : q c = ⟦g c.out⟧ := (congrArg q c.out_eq).symm
  obtain ⟨h1, h2⟩ := h0 ▸ Quotient.mk_out (s := P.setoid K) (g c.out)
  have h3 : (P.comp (e · + v)).IsRegular c.out.1 ↔ P.IsRegular (g c.out).1 := isRegular_comp_iff
  by_cases h4 : (P.comp (e · + v)).IsRegular c.out.1
  · obtain ⟨h5, h6⟩ := h _ (g c.out).2 _ (q c).out.2 h1.symm (𝒯.equivalence.symm h2) (h3.1 h4)
    obtain ⟨L, hL, hi⟩ := h3.1 h4
    have h7 := (isLinearization_comp_iff (v := v) (z := c.out.1).2 hL).linearization_eq
    rw [if_pos h4, if_pos h5, ← h6, hL.linearization_eq, h7]
    exact hs _ (g c.out).2 L hL hi
  · rw [if_neg h4, if_neg fun h' => h4 (h3.2 (h _ (q c).out.2 _ (g c.out).2 h1 h2 h').1), smul_zero]

end Problem

end FurtherProofs.InstantonKnot
