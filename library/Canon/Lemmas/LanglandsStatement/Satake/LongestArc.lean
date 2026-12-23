/-
An arc of the longest Weyl element.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields

/-!
# An arc of the longest Weyl element

Some arc conjugates every translation `t^y` to `t^(w y)` for the longest element `w` of the Weyl
group, which negates the value at `2ρ` and carries the regular dominant cocharacters to regular
antidominant ones.

## Main results

* `HopfAlgebra.BorelTorus.exists_longestArc`.
-/

noncomputable section

open RootPairing AlgebraicGeometry
open Multiplicative (ofAdd)

universe u v

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)
  [Finite ι] [P.IsReduced]

/-- An element of the Weyl group reversing the cone of coroots carries regular dominant coweights
to regular antidominant ones. -/
theorem root'_apply_neg_of_reversing {w : N ≃ₗ[ℤ] N} (hw : w ∈ b.coweightWeyl)
    (hcone : ∀ v, w v ∈ b.corootCone ↔ -v ∈ b.corootCone) {y : N}
    (hy : ∀ i, b.IsPos i → 0 < P.root' i y) {j : ι} (hj : b.IsPos j) : P.root' j (w y) < 0 := by
  let := P.indexNeg
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hw
  obtain ⟨i, rfl⟩ := σ.surjective j
  have hi : ¬b.IsPos i := fun hi => by
    have h := b.coroot_mem_corootCone_of_isPos hj
    rw [(hσ i).1, hcone] at h
    exact P.flip.ne_zero i
      (b.eq_zero_of_mem_corootCone (b.coroot_mem_corootCone_of_isPos hi) h)
  rw [(hσ i).2]
  have h := hy (-i) ((IsPos.neg_iff_not b i).2 hi)
  rw [show P.root' (-i) y = -P.root' i y by
    simp [RootPairing.root', RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]] at h
  omega

end RootPairing.Base

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type v}
  {P : BorelTorus k H X} {D : CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base}

/-- An element of the Weyl group has an arc conjugating the translations by it. -/
theorem exists_arc_conj_loopPoint (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (htor : D.torus = P.torus) {f : (X →+ ℤ) ≃ₗ[ℤ] (X →+ ℤ)} (hf : f ∈ b.coweightWeyl) :
    ∃ a : ArcGroup k H k, ∀ l, P.loopPoint (f l) =
      ArcGroup.toLoopGroup k H k a * P.loopPoint l * (ArcGroup.toLoopGroup k H k a)⁻¹ := by
  have key : ∃ a ∈ (ArcGroup.toLoopGroup k H k).range, ∀ l,
      D.tpow (ofAdd (f l)) = a * D.tpow (ofAdd l) * a⁻¹ := by
    induction hf using Subgroup.closure_induction with
    | mem f h =>
      obtain ⟨i, -, rfl⟩ := h
      exact ⟨_, D.w_mem_range i, fun l => by rw [D.w_tpow, mul_inv_cancel_right]⟩
    | one => exact ⟨1, one_mem _, fun l => by simp⟩
    | mul f g _ _ hf hg =>
      obtain ⟨a, ha, e⟩ := hf
      obtain ⟨c, hc, e'⟩ := hg
      exact ⟨a * c, mul_mem ha hc, fun l => by
        rw [show (f * g) l = f (g l) from rfl, e, e']; group⟩
    | inv f _ hf =>
      obtain ⟨a, ha, e⟩ := hf
      refine ⟨a⁻¹, inv_mem ha, fun l => ?_⟩
      have h := e (f⁻¹ l)
      rw [show f (f⁻¹ l) = l from f.apply_symm_apply l] at h
      rw [h]; group
  obtain ⟨_, ⟨a, rfl⟩, e⟩ := key
  refine ⟨a, fun l => ?_⟩
  rw [loopPoint_eq_tpow hev htor, loopPoint_eq_tpow hev htor, e]

variable (P) [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- **An arc of the longest Weyl element.** -/
theorem exists_longestArc (hH : IsReductive k H) :
    ∃ (a : ArcGroup k H k) (w : (X →+ ℤ) ≃+ (X →+ ℤ)),
      (∀ l, P.loopPoint (w l) =
        ArcGroup.toLoopGroup k H k a * P.loopPoint l * (ArcGroup.toLoopGroup k H k a)⁻¹) ∧
      (∀ l, w l P.twoRho = -l P.twoRho) ∧
      ∀ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) → ∀ α ∈ P.positiveRoots, w γ α < 0 := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, -, _, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hH
  obtain ⟨w, hw, hcone, hsum⟩ := b.exists_longest
  obtain ⟨a, ha⟩ := exists_arc_conj_loopPoint hev htor hw
  have hroot : ∀ i (y : X →+ ℤ), D.P.root' i y = y (D.P.root i) := fun i y => hev _ _
  refine ⟨a, w.toAddEquiv, ha, fun l => ?_, fun γ hγ α hα => ?_⟩
  · change w l P.twoRho = _
    have h : ∀ y : X →+ ℤ, y P.twoRho = ∑ᶠ i ∈ {i | b.IsPos i}, D.P.root' i y := fun y => by
      rw [twoRho_eq hpos, y.map_finsum_mem _ (Set.toFinite _)]
      exact finsum_mem_congr rfl fun i _ => (hev _ y).symm
    rw [h, h, hsum]
  · rw [hpos] at hα hγ
    obtain ⟨j, hj, rfl⟩ := hα
    change w γ (D.P.root j) < 0
    rw [← hroot]
    exact b.root'_apply_neg_of_reversing hw hcone
      (fun i hi => (hroot i γ).symm ▸ hγ _ ⟨i, hi, rfl⟩) hj

end HopfAlgebra.BorelTorus

end
