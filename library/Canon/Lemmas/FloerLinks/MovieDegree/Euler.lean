/-
The Euler characteristics of stacked link cobordisms and of traced ones.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Knot.CobordismStack
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Knot.Cobordism.AmbientTrack
import Canon.Lemmas.Knot.Cobordism.SurfaceAtlas
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.SingularHomology.EulerHandles

/-!
# The Euler characteristic of stacked link cobordisms

Stacked link cobordisms meet along circles, which have collars on both sides; so their Euler
characteristics add up.  A cobordism that is traced by a smooth family of links is a product of
circles with the interval and has Euler characteristic zero.

## Main results

* `Knot.LinkCobordism.eulerCharacteristic_congr`: isotopic cobordisms have one characteristic.
* `Knot.LinkCobordism.eulerCharacteristic_surface_stack`: the characteristic is additive.
* `Knot.LinkCobordism.eulerCharacteristic_of_traced`: a traced cobordism has characteristic zero.
-/

open Set Function Topology AlgebraicTopology Manifold
open scoped Manifold ContDiff Real

noncomputable section

namespace Knot.LinkCobordism

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- Isotopic cobordisms have surfaces of one Euler characteristic. -/
theorem eulerCharacteristic_congr {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') :
    eulerCharacteristic S.surface = eulerCharacteristic S'.surface := by
  obtain ⟨e⟩ := h.nonempty_surface_homeomorph
  exact eulerCharacteristic_eq_of_homeomorph e

/-- The surface of a cobordism is compact. -/
theorem compactSpace_surface (S : LinkCobordism L₀ L₁) : CompactSpace S.surface :=
  isCompact_iff_compactSpace.1 S.isCompact'

/-- The homology of the surface of a cobordism is of finite type. -/
theorem exists_isHomologyFinite_surface (S : LinkCobordism L₀ L₁) :
    ∃ N, IsHomologyFinite S.surface N := by
  have := compactSpace_surface S
  obtain ⟨cs, -⟩ := S.exists_chartedSpace
  let := cs
  exact exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S.surface

/-- A band over a link of height `ε` at one side of a level, as an open collar. -/
theorem exists_openCollar {F : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {C : Set (EuclideanSpace ℝ (Fin 3))} {e σ ε : ℝ} (hσ : σ * σ = 1) (hε : 0 < ε)
    (hend : ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, |z.2 - e| < ε →
      (z ∈ F ↔ z.1 ∈ C ∧ 0 ≤ σ * (z.2 - e))) :
    ∃ c : EuclideanHalfSpace 1 × C → F, IsOpenEmbedding c ∧
      ∀ y : C, (c (halfLineMk 0, y)).1 = (y.1, e) := by
  have hσ' : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  let h : EuclideanHalfSpace 1 → ℝ := fun a => ε * halfLineCoord a / (1 + halfLineCoord a)
  have h0 : ∀ a, 0 ≤ h a := fun a =>
    div_nonneg (mul_nonneg hε.le (halfLineCoord_nonneg a))
      (by linarith [halfLineCoord_nonneg a])
  have h1 : ∀ a, h a < ε := fun a => by
    have := halfLineCoord_nonneg a
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hh : Continuous h := Continuous.div (continuous_const.mul continuous_halfLineCoord)
    (continuous_const.add continuous_halfLineCoord)
    fun a => by linarith [halfLineCoord_nonneg a]
  have hband : ∀ a, |e + σ * h a - e| < ε := fun a => by
    rw [add_sub_cancel_left, abs_mul, hσ', one_mul, abs_of_nonneg (h0 a)]
    exact h1 a
  have hback : ∀ a, σ * (e + σ * h a - e) = h a := fun a => by
    rw [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
  have hmem : ∀ p : EuclideanHalfSpace 1 × C, (p.2.1, e + σ * h p.1) ∈ F := fun p =>
    (hend _ (hband p.1)).2 ⟨p.2.2, by rw [hback]; exact h0 p.1⟩
  let O : Set F := {z | |z.1.2 - e| < ε}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hlt : ∀ z : O, σ * (z.1.1.2 - e) < ε := fun z => by
    calc σ * (z.1.1.2 - e) ≤ |σ * (z.1.1.2 - e)| := le_abs_self _
      _ < ε := by rw [abs_mul, hσ', one_mul]; exact z.2
  let s : O → ℝ := fun z => σ * (z.1.1.2 - e) / (ε - σ * (z.1.1.2 - e))
  have hs : ∀ z : O, 0 ≤ s z := fun z =>
    div_nonneg ((hend _ z.2).1 z.1.2).2 (by linarith [hlt z])
  let H : EuclideanHalfSpace 1 × C ≃ₜ O :=
    { toFun := fun p => ⟨⟨(p.2.1, e + σ * h p.1), hmem p⟩, hband p.1⟩
      invFun := fun z => (halfLineMk (s z), ⟨z.1.1.1, ((hend _ z.2).1 z.1.2).1⟩)
      left_inv := fun p => by
        refine Prod.ext (halfLine_ext ?_) (Subtype.ext rfl)
        have := halfLineCoord_nonneg p.1
        have hne : (1 + halfLineCoord p.1) ≠ 0 := by linarith
        have hsv : σ * (e + σ * h p.1 - e) / (ε - σ * (e + σ * h p.1 - e)) =
            halfLineCoord p.1 := by
          rw [hback]
          simp only [h]
          field_simp
          ring
        show halfLineCoord (halfLineMk (σ * (e + σ * h p.1 - e) /
          (ε - σ * (e + σ * h p.1 - e)))) = _
        rw [hsv, halfLineMk_coord]
      right_inv := fun z => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        show e + σ * h (halfLineMk (s z)) = z.1.1.2
        have hz : h (halfLineMk (s z)) = σ * (z.1.1.2 - e) := by
          simp only [h, halfLineCoord_mk_of_nonneg (hs z), s]
          have : ε - σ * (z.1.1.2 - e) ≠ 0 := by linarith [hlt z]
          have hε0 := hε.ne'
          field_simp
          ring_nf
          field_simp
        rw [hz, ← mul_assoc, hσ]
        ring
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (continuous_halfLineMk.comp ?_)
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
        exact Continuous.div (by fun_prop) (by fun_prop) fun z => by linarith [hlt z] }
  refine ⟨Subtype.val ∘ H, hO.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding, fun y => ?_⟩
  show (y.1, e + σ * h (halfLineMk 0)) = (y.1, e)
  simp [h]

/-- The points of a link have the homology of circles: their Euler characteristic is zero. -/
theorem exists_isHomologyFinite_carrier {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    CompactSpace L.carrier ∧
      ∃ N, IsHomologyFinite L.carrier N ∧ eulerCharacteristic L.carrier = 0 := by
  obtain ⟨e₀⟩ := L.nonempty_homeomorph_carrier
  let e : Circle × Fin n ≃ₜ L.carrier := (Homeomorph.prodComm _ _).trans e₀
  have hfin : IsHomologyFinite (Fin n) (1 + n) :=
    (((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).fin_prod n).1).of_homeomorph
      (Homeomorph.prodPUnit _)
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hfin
  exact ⟨e.compactSpace, _, h1.of_homeomorph e,
    (eulerCharacteristic_eq_of_homeomorph e).symm.trans h2⟩

/-- **The Euler characteristics of stacked cobordisms add up.** -/
theorem eulerCharacteristic_surface_stack (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    eulerCharacteristic (S.stack S').surface =
      eulerCharacteristic S.surface + eulerCharacteristic S'.surface := by
  obtain ⟨ε, hε, -, -, hS⟩ := S.exists_end_bands
  obtain ⟨ε', hε', -, hS', -⟩ := S'.exists_end_bands
  obtain ⟨hF, N₃, f₃, hF0⟩ := exists_isHomologyFinite_carrier L₁
  obtain ⟨N₁, f₁⟩ := S.exists_isHomologyFinite_surface
  obtain ⟨N₂, f₂⟩ := S'.exists_isHomologyFinite_surface
  have := compactSpace_surface S
  have := compactSpace_surface S'
  obtain ⟨c₁, hc₁, hc₁0⟩ := exists_openCollar (σ := -1) (by norm_num) hε hS
  obtain ⟨c₂, hc₂, hc₂0⟩ := exists_openCollar (σ := 1) (by norm_num) hε' hS'
  have hm₁ : ∀ z : S.surface, (z.1.1, z.1.2 / 2) ∈ (S.stack S').surface := fun z => by
    refine ⟨Or.inl ⟨by linarith [z.2.2.2], ?_⟩, by linarith [z.2.2.1], by linarith [z.2.2.2]⟩
    simpa [mul_div_cancel₀] using z.2.1
  have hm₂ : ∀ z : S'.surface, (z.1.1, (z.1.2 + 1) / 2) ∈ (S.stack S').surface := fun z => by
    refine ⟨Or.inr ⟨by linarith [z.2.2.1], ?_⟩, by linarith [z.2.2.1], by linarith [z.2.2.2]⟩
    simpa [mul_div_cancel₀] using z.2.1
  have key := eulerCharacteristic_add_of_collars hc₁ hc₂
    (j₁ := fun z => (⟨_, hm₁ z⟩ : (S.stack S').surface))
    (j₂ := fun z => (⟨_, hm₂ z⟩ : (S.stack S').surface))
    (by fun_prop) (by fun_prop)
    (fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at h'
      exact Subtype.ext (Prod.ext h'.1 (by linarith [h'.2])))
    (fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at h'
      exact Subtype.ext (Prod.ext h'.1 (by linarith [h'.2])))
    (eq_univ_of_forall fun z => by
      rcases z.2.1 with ⟨hz, hm⟩ | ⟨hz, hm⟩
      · refine Or.inl ⟨⟨(z.1.1, 2 * z.1.2), hm, ?_, ?_⟩, Subtype.ext (Prod.ext rfl ?_)⟩
        · exact mul_nonneg zero_le_two z.2.2.1
        · show 2 * z.1.2 ≤ 1
          linarith
        · show 2 * z.1.2 / 2 = z.1.2
          ring
      · refine Or.inr ⟨⟨(z.1.1, 2 * z.1.2 - 1), hm, ?_, ?_⟩, Subtype.ext (Prod.ext rfl ?_)⟩
        · show 0 ≤ 2 * z.1.2 - 1
          linarith
        · show 2 * z.1.2 - 1 ≤ 1
          linarith [z.2.2.2]
        · show (2 * z.1.2 - 1 + 1) / 2 = z.1.2
          ring)
    (fun a b => by
      constructor
      · intro h
        have h' := congrArg Subtype.val h
        simp only [Prod.mk.injEq] at h'
        have ha : a.1.2 = 1 := by linarith [a.2.2.2, b.2.2.1, h'.2]
        have hb : b.1.2 = 0 := by linarith [a.2.2.2, b.2.2.1, h'.2]
        have hal := ((hS a.1 (by rw [ha, sub_self, abs_zero]; exact hε)).1 a.2).1
        refine ⟨⟨a.1.1, hal⟩, Subtype.ext ?_, Subtype.ext ?_⟩
        · rw [hc₁0]
          exact Prod.ext rfl ha
        · rw [hc₂0]
          exact Prod.ext h'.1.symm hb
      · rintro ⟨y, rfl, rfl⟩
        refine Subtype.ext ?_
        simp [hc₁0, hc₂0])
    f₁ f₂ f₃
  rwa [hF0, add_zero] at key

/-- **A cobordism traced by a smooth family of links has Euler characteristic zero.** -/
theorem eulerCharacteristic_of_traced {n : ℕ} (S : LinkCobordism L₀ L₁)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier) :
    eulerCharacteristic S.surface = 0 := by
  have : Fact ((0 : ℝ) < 2 * π) := ⟨by positivity⟩
  let P : AddCircle (2 * π) × (Fin n × unitInterval) → EuclideanSpace ℝ (Fin 3) × ℝ := fun z =>
    (((Φ z.2.2).periodic z.2.1).lift z.1, z.2.2)
  have hP : ∀ z, P z ∈ S.surface := by
    rintro ⟨a, i, t⟩
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨(hS _ t.2 _).2 (Link.mem_carrier.2
      ⟨i, θ, (((Φ t).periodic i).lift_coe θ).symm⟩), t.2⟩
  have hc : Continuous P := by
    refine Continuous.prodMk ?_ (by fun_prop)
    refine (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
      IsOpenQuotientMap.id).continuous_comp_iff.1 ?_
    show Continuous fun z : ℝ × (Fin n × unitInterval) => Φ z.2.2 z.2.1 z.1
    refine (Homeomorph.prodComm _ _).comp_continuous_iff'.1 ?_
    refine (Homeomorph.prodAssoc _ _ _).symm.comp_continuous_iff'.1 ?_
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (hΦ i).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hbij : Bijective (fun z => (⟨P z, hP z⟩ : S.surface)) := by
    refine ⟨fun ⟨a, i, t⟩ ⟨b, j, u⟩ h => ?_, fun ⟨⟨x, t⟩, hx, ht⟩ => ?_⟩
    · obtain rfl : t = u := Subtype.ext (congrArg (fun q => q.1.2) h)
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨θ', rfl⟩ := QuotientAddGroup.mk_surjective b
      obtain ⟨rfl, l, hl⟩ := (Φ t).injective (congrArg (fun q => q.1.1) h :)
      refine Prod.ext (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-l, ?_⟩)) rfl
      rw [zsmul_eq_mul]
      push_cast
      linarith
    · obtain ⟨i, θ, hθ⟩ := Link.mem_carrier.1 ((hS t ht x).1 hx)
      exact ⟨((θ : AddCircle (2 * π)), i, ⟨t, ht⟩), Subtype.ext (Prod.ext hθ rfl)⟩
  have := compactSpace_surface S
  let e : AddCircle (2 * π) × (Fin n × unitInterval) ≃ₜ S.surface :=
    (hc.subtype_mk hP).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have hI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨-, h⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := unitInterval) |>.fin_prod n).1
  rw [← h]
  exact eulerCharacteristic_eq_of_homeomorph
    (e.symm.trans ((AddCircle.homeomorphCircle (by positivity)).prodCongr (Homeomorph.refl _)))

end Knot.LinkCobordism

end
