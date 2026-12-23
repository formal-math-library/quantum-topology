/-
The levels of closed parts of tangle cobordisms.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Reparam
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Box

/-!
# Levels of closed parts

Where a surface shows a tangle, its closed part shows the closed tangle.  Two tangles with the same
curves are closed to links that run alike.

## Main results

* `FurtherTheorems.TangleCobordism.IsClosedPart.mem_iff_closeLink`
* `FurtherTheorems.TangleCobordism.exists_runsLike_closeLink`
-/

open Set
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

open FurtherTheorems.TangleMovie (longCarrier)
open TangleB (toDiagramSpace)

variable {k l k' l' k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {T' : TangleB k' l'}
  {a b : Fin k ≃ Fin k₀} {a' b' : Fin k' ≃ Fin k₀}

/-- In the closed box the prolonged tangle is the tangle. -/
theorem HasRays.mem_carrier_iff (h : HasRays T) (x : ℝ × ℝ × ℝ) : x ∈ T.carrier ↔
    x ∈ longCarrier T ∧ x ∈ closure (TangleB.openBox T.width T.height) := by
  constructor
  · rintro (hx | hx)
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      refine ⟨mem_iUnion.2 ⟨Sum.inl i, s, rfl⟩, ?_⟩
      rw [← closure_Ioo zero_ne_one] at hs
      have h1 : T.arc i '' Ioo 0 1 ⊆ TangleB.openBox T.width T.height :=
        image_subset_iff.2 fun s hs => T.arc_mem_openBox i s hs
      exact closure_mono h1
        (image_closure_subset_closure_image (T.arc_contDiff i).continuous (mem_image_of_mem _ hs))
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
      exact ⟨mem_iUnion.2 ⟨Sum.inr j, s, rfl⟩, subset_closure (T.circle_mem_openBox j s)⟩
  · rintro ⟨hx, hb⟩
    obtain ⟨i | j, s, rfl⟩ := mem_iUnion.1 hx
    · by_cases hs : s ∈ Icc (0 : ℝ) 1
      · exact Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩)
      · have hz : (T.curve (Sum.inl i) s).2.2 ∈ Icc 0 T.height := by
          have h1 : closure (TangleB.openBox T.width T.height) ⊆
              (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Icc 0 T.height :=
            closure_minimal (fun p hp => ⟨hp.2.2.2.2.1.le, hp.2.2.2.2.2.le⟩)
              (isClosed_Icc.preimage (by fun_prop))
          exact h1 hb
        obtain ⟨t, ht, d, hd, -, e⟩ := h.exists_rayPoint i hs
        have e' : T.curve (Sum.inl i) s = rayPoint (T.arc i t) d := e
        rw [e'] at hz
        rcases rayPoint_height T.height_pos (height_of_mem T i ht) d with h1 | h1 <;>
          rw [h1] at hz
        · linarith [hz.1]
        · linarith [hz.2]
    · exact Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)

/-- Links made of the same pieces run alike. -/
theorem exists_runsLike_glueLink {J J' : Type*} [Finite J] [Finite J'] {σ : Equiv.Perm J}
    {σ' : Equiv.Perm J'} {c : J → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c' : J' → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsWeave σ c) (h' : IsWeave σ' c') (E : J ≃ J')
    (hE : ∀ y, c y = c' (E y)) : ∃ e φ, RunsLike (glueLink h') (glueLink h) e φ := by
  refine exists_runsLike ?_ fun i => ?_
  · rw [carrier_glueLink, carrier_glueLink]
    exact (iUnion_congr_of_surjective E E.surjective fun y => by rw [hE]).symm
  · have hI : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
    have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.2 (by norm_num)
    obtain ⟨y, hy⟩ := E.surjective (rep σ' i)
    obtain rfl : cyc σ' (E y) = i := by rw [hy, cyc_rep]
    have hl : 0 < (len σ (cyc σ y) / (2 * Real.pi) : ℝ) :=
      div_pos (Nat.cast_pos.2 (len_pos σ _)) (by positivity)
    have hl' : 0 < (len σ' (cyc σ' (E y)) / (2 * Real.pi) : ℝ) :=
      div_pos (Nat.cast_pos.2 (len_pos σ' _)) (by positivity)
    refine ⟨par σ' (E y) (1 / 2), cyc σ y, par σ y (1 / 2), ?_, _, div_pos hl' hl, ?_⟩
    · rw [glueLink_par, glueLink_par, concat_of_mem_Ico _ _ _ hI, concat_of_mem_Ico _ _ _ hI, hE]
    · rw [deriv_glueLink_par, deriv_glueLink_par, smul_smul, div_mul_cancel₀ _ hl.ne',
        h.deriv_concat, h'.deriv_concat, hf, zpow_zero, zpow_zero, Equiv.Perm.one_apply,
        Equiv.Perm.one_apply, hE]

section SameCurves

variable {e : Fin k ⊕ Fin l ≃ Fin k' ⊕ Fin l'} (he : ∀ i, T.curve i = T'.curve (e i))
include he

/-- A closed component is not an arc. -/
theorem exists_inr_of_curve_eq (j : Fin l) : ∃ j', e (Sum.inr j) = Sum.inr j' := by
  rcases h : e (Sum.inr j) with i | j'
  · have h1 := he (Sum.inr j)
    rw [h] at h1
    have h2 : T'.arc i 0 = T'.arc i 1 := by
      have h3 := T.circle_periodic j 0
      rw [zero_add] at h3
      exact (congrFun h1 0).symm.trans (h3.symm.trans (congrFun h1 1))
    exact absurd (T'.arc_injective i i 0 (by simp) 1 (by simp) h2).2 zero_ne_one
  · exact ⟨j', rfl⟩

/-- An arc is not a closed component. -/
theorem exists_inl_of_curve_eq (i : Fin k) : ∃ i', e (Sum.inl i) = Sum.inl i' := by
  rcases h : e (Sum.inl i) with i' | j
  · exact ⟨i', rfl⟩
  · obtain ⟨j', h1⟩ := exists_inr_of_curve_eq (T := T') (T' := T) (e := e.symm)
      (fun i => by rw [he, Equiv.apply_symm_apply]) j
    rw [← h, Equiv.symm_apply_apply] at h1
    cases h1

/-- Two tangles with the same curves are closed by the same pieces. -/
theorem closePiece_eq (y : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) :
    closePiece T₀ T y = closePiece T₀ T' (e.sumCongr (Equiv.refl _) y) := by
  funext u
  refine congrArg toDiagramSpace ?_
  rcases y with (i | j) | y
  · obtain ⟨i', h⟩ := exists_inl_of_curve_eq he i
    show T.curve (Sum.inl i) (3 * u - 1) = boxPiece T₀ T' (Sum.inl (e (Sum.inl i))) u
    rw [he, h]
    rfl
  · obtain ⟨j', h⟩ := exists_inr_of_curve_eq he j
    show T.curve (Sum.inr j) u = boxPiece T₀ T' (Sum.inl (e (Sum.inr j))) u
    rw [he, h]
    rfl
  · rcases y with i | j <;> rfl

/-- Two tangles with the same curves are closed to links that run alike. -/
theorem exists_runsLike_closeLink (h₀ : HasRays T₀) (h : HasRays T) (h' : HasRays T')
    (hab : EndsAgree T₀ T a b) (hab' : EndsAgree T₀ T' a' b') :
    ∃ e φ, RunsLike (closeLink h₀ h' hab') (closeLink h₀ h hab) e φ :=
  exists_runsLike_glueLink _ _ (e.sumCongr (Equiv.refl _)) (closePiece_eq he)

end SameCurves

/-- Where a surface shows a tangle, its closed part shows the closed tangle. -/
theorem IsClosedPart.mem_iff_closeLink {m m' : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
    {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {r t : ℝ} {E : Knot.LinkCobordism L L'}
    (hE : IsClosedPart T₀ A r t E) (h₀ : HasRays T₀) (h : HasRays T) (hab : EndsAgree T₀ T a b)
    (hw : T.width = T₀.width) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hA : ∀ x, (x, r + (t - r) * u) ∈ A ↔ x ∈ longCarrier T) (x : EuclideanSpace ℝ (Fin 3)) :
    (x, u) ∈ E.carrier ↔ x ∈ (closeLink h₀ h hab).carrier := by
  obtain ⟨x, rfl⟩ := exists_toDiagramSpace_eq x
  rw [hE u hu, carrier_closeLink, TangleB.toDiagramSpace_injective.mem_set_image, mem_union,
    h.mem_carrier_iff, hA, hw, hab.height]

end FurtherTheorems.TangleCobordism
