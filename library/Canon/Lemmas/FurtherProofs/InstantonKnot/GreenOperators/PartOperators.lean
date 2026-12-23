/-
Operators on a part of the values beside static operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartTurns

/-!
# Operators on a part of the values

Let a static operator act on a part of the values of operators over a line.  We replace it there by
an operator which has the same limit in one direction.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenPart.isInvertible_insertPart`: invertible operators.
* `FurtherProofs.InstantonKnot.IsGreenPart.corner_insertPart_mem`: the limits.
-/

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction
open FloerAnalysis (fibreMul coeFn_fibreMul)
open FurtherProofs.PropertyP (comp_mem_approximable mem_approximable_comp)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂] {R : PathOperator H} {R₂ : PathOperator H₂} {ι : H₂ →L[ℝ] H}
  {π : H →L[ℝ] H₂} {u v b b' : H₂ →L[ℝ] H₂} {σ : ℝ} {p q : ℕ}
  {P : SquarePaths H₂ × (Fin p → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q → ℝ)}

/-- Invertible operators on a part of the values, beside an invertible operator. -/
private theorem isInvertible_insertPart [CompleteSpace H] [CompleteSpace H₂]
    (hp : π ∘L ι = .id ℝ H₂) {T : PathOperator H} {T₂ : PathOperator H₂}
    (hι : ∀ f, T (ι.compLpL 2 volume f) = ι.compLpL 2 volume (T₂ f))
    (hπ : ∀ f, π.compLpL 2 volume (T f) = T₂ (π.compLpL 2 volume f)) (hT : T.IsInvertible)
    (hP : P.IsInvertible) : (insertPart ι π T T₂ P).IsInvertible := by
  have hπι (f : SquarePaths H₂) : π.compLpL 2 volume (ι.compLpL 2 volume f) = f := by
    rw [compLpL_compLpL, hp]
    exact Lp.ext ((ContinuousLinearMap.id ℝ H₂).coeFn_compLpL f)
  have hT₂ : Function.Injective T₂ := (injective_iff_map_eq_zero T₂).2 fun f hf => by
    have h1 := hι f
    rw [hf, map_zero] at h1
    rw [← hπι f, (map_eq_zero_iff T hT.injective).1 h1, map_zero]
  have h1 (f : SquarePaths H) (r : Fin p → ℝ) : insertPart ι π T T₂ P (f, r) =
      (T f + ι.compLpL 2 volume ((P (π.compLpL 2 volume f, r)).1 - T₂ (π.compLpL 2 volume f)),
        (P (π.compLpL 2 volume f, r)).2) := by
    refine Prod.ext rfl ?_
    change 0 + ((P (π.compLpL 2 volume f, r)).2 - 0) = (P (π.compLpL 2 volume f, r)).2
    rw [sub_zero, zero_add]
  have h2 : Function.Injective (insertPart ι π T T₂ P) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨f, r⟩ h => ?_
    rw [h1] at h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
    have h4 := congrArg (π.compLpL 2 volume) h2
    rw [Prod.fst_zero, map_zero, map_add, hπι, hπ, add_sub_cancel] at h4
    have h5 := (map_eq_zero_iff P hP.injective).1 (Prod.ext h4 h3)
    rw [h5, (Prod.mk_eq_zero.1 h5).1, map_zero, map_zero, Prod.fst_zero, sub_zero, map_zero,
      add_zero] at h2
    exact Prod.ext ((map_eq_zero_iff T hT.injective).1 h2) (Prod.mk_eq_zero.1 h5).2
  have h3 : Function.Surjective (insertPart ι π T T₂ P) := fun ⟨g, s⟩ => by
    obtain ⟨⟨k, r⟩, hk⟩ := hP.surjective (π.compLpL 2 volume g, s)
    obtain ⟨f, hf⟩ := hT.surjective (g - ι.compLpL 2 volume (π.compLpL 2 volume g - T₂ k))
    have h3 : π.compLpL 2 volume f = k :=
      hT₂ (by rw [← hπ, hf, map_sub, hπι, sub_sub_cancel])
    exact ⟨(f, r), by rw [h1, h3, hk, hf, sub_add_cancel]⟩
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h2) (LinearMap.range_eq_top.2 h3),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

namespace IsGreenPart

variable (h : IsGreenPart R R₂ ι π) {β β' : H →L[ℝ] H}

include h

/-- An invertible operator on a part of the values, beside a static operator. -/
theorem isInvertible_insertPart [CompleteSpace H] [CompleteSpace H₂] (hι : β ∘L ι = ι ∘L b)
    (hπ : π ∘L β = b ∘L π) (hβ : (greenOperator R (.const ℝ β)).IsInvertible)
    (hP : P.IsInvertible) : (insertPart ι π (greenOperator R (.const ℝ β))
      (greenOperator R₂ (.const ℝ b)) P).IsInvertible := by
  refine InstantonKnot.isInvertible_insertPart h.comp_eq (fun f => ?_) (fun f => ?_) hβ hP
  · change ι.compLpL 2 volume f + fibreMul volume 2 (.const ℝ β) (R (ι.compLpL 2 volume f)) =
      ι.compLpL 2 volume (f + fibreMul volume 2 (.const ℝ b) (R₂ f))
    rw [h.comp_inclusion, fibreMul_const, fibreMul_const, compLpL_compLpL, hι, ← compLpL_compLpL,
      map_add]
  · change π.compLpL 2 volume (f + fibreMul volume 2 (.const ℝ β) (R f)) =
      π.compLpL 2 volume f + fibreMul volume 2 (.const ℝ b) (R₂ (π.compLpL 2 volume f))
    rw [← h.comp_projection, fibreMul_const, fibreMul_const, map_add, compLpL_compLpL, hπ,
      ← compLpL_compLpL]

/-- **The limits of an operator on a part of the values.** -/
theorem corner_insertPart_mem (hu : IsTurn R₂ (.const ℝ u) (.const ℝ v))
    (hβ : partMap ι π u ∘L β = ι ∘L v ∘L π + β' ∘L partMap ι π u) (hι : β ∘L ι = ι ∘L b)
    (hπ : π ∘L β = b ∘L π) (hb' : u ∘L b = v + b' ∘L u) (hP : corner P ∈ greenHull σ R₂ b b') :
    corner (insertPart ι π (greenOperator R (.const ℝ β)) (greenOperator R₂ (.const ℝ b)) P) ∈
      greenHull σ R β β' := by
  have h1 : β' = β + ι ∘L (b' - b) ∘L π := by
    obtain ⟨γ', -, h1, -⟩ := (h.isTurn_partMap hu).exists_inverse
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ : ∃ y, partMap ι π u y = x := ⟨γ' 0 x, DFunLike.congr_fun (h1 0) x⟩
    have h2 := DFunLike.congr_fun hβ x
    have h3 := DFunLike.congr_fun hι
    have h4 := DFunLike.congr_fun hπ
    have h5 := DFunLike.congr_fun hb'
    have h6 := DFunLike.congr_fun h.comp_eq
    simp only [partMap, ContinuousLinearMap.comp_apply, add_apply, sub_apply, id_apply, map_add,
      map_sub] at h2 h3 h4 h5 h6 ⊢
    simp only [h3, h4, h5, h6, map_add] at h2 ⊢
    linear_combination (norm := module) -h2
  obtain ⟨_, ⟨B, hB₀, hB₁, rfl⟩, hK⟩ := hP
  let L : (H₂ →L[ℝ] H₂) →L[ℝ] H →L[ℝ] H := compL ℝ H H₂ H ι ∘L (compL ℝ H H₂ H₂).flip π
  let B' : ℝ →ᵇ H →L[ℝ] H := L.compLeftContinuousBounded ℝ (B - .const ℝ b) + .const ℝ β
  have h2 : Continuous fun X => L (X - b) + β := by fun_prop
  refine ⟨_, ⟨B', ?_, ?_, rfl⟩, ?_⟩
  · have h3 := (h2.tendsto b).comp hB₀
    rwa [sub_self, map_zero, zero_add] at h3
  · have h3 := (h2.tendsto b').comp hB₁
    rwa [show L (b' - b) = ι ∘L (b' - b) ∘L π from rfl, add_comm, ← h1] at h3
  have h3 (g : SquarePaths H) : fibreMul volume 2 B' g =
      ι.compLpL 2 volume (fibreMul volume 2 B (π.compLpL 2 volume g) -
        b.compLpL 2 volume (π.compLpL 2 volume g)) + β.compLpL 2 volume g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_fibreMul B' g, Lp.coeFn_add (ι.compLpL 2 volume
        (fibreMul volume 2 B (π.compLpL 2 volume g) - b.compLpL 2 volume (π.compLpL 2 volume g)))
          (β.compLpL 2 volume g), ι.coeFn_compLpL (p := 2) (fibreMul volume 2 B
            (π.compLpL 2 volume g) - b.compLpL 2 volume (π.compLpL 2 volume g)),
      Lp.coeFn_sub (fibreMul volume 2 B (π.compLpL 2 volume g))
        (b.compLpL 2 volume (π.compLpL 2 volume g)), coeFn_fibreMul B (π.compLpL 2 volume g),
      b.coeFn_compLpL (p := 2) (π.compLpL 2 volume g), π.coeFn_compLpL (p := 2) g,
      β.coeFn_compLpL (p := 2) g] with t h3 h4 h5 h6 h7 h8 h9 h10
    rw [h3, h4, Pi.add_apply, h5, h6, Pi.sub_apply, h7, h8, h9, h10]
    rfl
  have h4 : corner (insertPart ι π (greenOperator R (.const ℝ β)) (greenOperator R₂ (.const ℝ b)) P)
      - greenOperator R B' = ι.compLpL 2 volume ∘L (corner P - greenOperator R₂ B) ∘L
        π.compLpL 2 volume := by
    refine ContinuousLinearMap.ext fun f => ?_
    change f + fibreMul volume 2 (.const ℝ β) (R f) + ι.compLpL 2 volume
      (corner P (π.compLpL 2 volume f) - (π.compLpL 2 volume f +
        fibreMul volume 2 (.const ℝ b) (R₂ (π.compLpL 2 volume f)))) -
          (f + fibreMul volume 2 B' (R f)) = ι.compLpL 2 volume (corner P (π.compLpL 2 volume f) -
            (π.compLpL 2 volume f + fibreMul volume 2 B (R₂ (π.compLpL 2 volume f))))
    rw [h3, fibreMul_const, fibreMul_const, ← h.comp_projection]
    simp only [map_sub, map_add]
    abel
  rw [h4]
  exact comp_mem_approximable _ (mem_approximable_comp hK _)

end IsGreenPart

end FurtherProofs.InstantonKnot
