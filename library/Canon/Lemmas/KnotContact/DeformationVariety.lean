import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Knot.PeripheralCommute
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.KnotContact.MarkovInvariance
import Canon.Lemmas.KnotContact.RepAugmentation

/-!
# The deformation variety and the augmentable points

For a knot that closes a braid, every point `(l, m)` of its deformation variety with `m² ≠ 1` gives
the augmentable point `(l, m²)` of the braid at `U = V = 1`, and the points with `m² = 1` have
`l² = 1`. A closed braid of the empty word is replaced by one of its stabilisation.
-/

noncomputable section

open scoped Manifold MatrixGroups
open Matrix (SpecialLinearGroup)

namespace KnotContact

open Braid

/-- A braid with a closure to a knot has a non-empty word, after a stabilisation if need be,
whose closed braid is isotopic to the knot and whose augmentable points at `U = V = 1` are
augmentable for the braid. -/
theorem exists_isClosedBraid_ne_nil {n : ℕ} {β : BraidGroup n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsClosure β K) :
    ∃ (n' : ℕ) (w : List (Fin (n' - 1) × Bool))
      (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      w ≠ [] ∧ IsClosedBraid w L ∧ L.IsotopicB K ∧ ∀ lam μ : ℂˣ,
        IsAugmentablePoint lam μ 1 1 (BraidGroup.mk n' (FreeGroup.mk w)) →
          IsAugmentablePoint lam μ 1 1 β := by
  obtain ⟨w, L, hw, hL, hiso⟩ := h
  subst hw
  rcases eq_or_ne w [] with rfl | hne
  · have hn : n = 1 := by
      have hcl := ClosedBraid.isClosure_of_isClosedBraid hL
      obtain ⟨f, -⟩ := hL
      refine le_antisymm ?_ ((Nat.succ_le_iff).2 (f 0).pos)
      by_contra hlt
      have := hcl.sameCycle_strandPerm (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
      simp [Fin.ext_iff] at this
    subst hn
    let i : Fin (1 + 1 - 1) := ⟨0, by omega⟩
    obtain ⟨L', hL', hiso'⟩ := hL.exists_isotopic_stabilised i rfl true
    refine ⟨1 + 1, _, L', by simp, hL', hiso'.symm.trans hiso, fun lam μ ha => ?_⟩
    have hcyc : ∀ a b, (BraidGroup.toPerm (0 + 2)
        (BraidGroup.inclSucc (0 + 1) (BraidGroup.mk 1 (FreeGroup.mk [])) *
          BraidGroup.σ (n := 0 + 2) (Fin.last 0))).SameCycle a b := by
      intro a b
      have h := (ClosedBraid.isClosure_of_isClosedBraid hL').sameCycle_strandPerm a b
      rw [strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv,
        BraidGroup.mk_map_liftLetter_append, if_pos rfl] at h
      exact h
    refine (isAugmentablePoint_stab_pos_iff (m := 0) lam μ 1 1 hcyc).1 ?_
    rw [BraidGroup.mk_map_liftLetter_append, if_pos rfl] at ha
    exact ha
  · exact ⟨n, w, L, hne, hL, hiso, fun _ _ ha => ha⟩

open Knot in
/-- A point of the deformation variety of a closed braid knot with `m² = 1` has `l² = 1`. -/
theorem sq_eq_one_of_mem_deformationVariety {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : w ≠ []) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : IsClosedBraid w L)
    {p : Fin 2 → ℂ} (hp : p ∈ Knot.deformationVariety L.toSphere) (hm : p 1 ^ 2 = 1) :
    p 0 ^ 2 = 1 := by
  obtain ⟨k₀, x, μ, ℓ, Θ, i, i', -, hcyc, hpp, hΘ0, hΘP, hexp⟩ := exists_peripheral_reverse hw hL
  rw [Knot.deformationVariety_eq hpp] at hp
  obtain ⟨ρ, hl10, hm10, hl00, hm00⟩ := hp
  have hdetl : p 0 * ρ ℓ 1 1 = 1 := by
    have h := (ρ ℓ).2
    rw [Matrix.det_fin_two, hl10, mul_zero, sub_zero, hl00] at h
    exact h
  have hdetm : p 1 * ρ μ 1 1 = 1 := by
    have h := (ρ μ).2
    rw [Matrix.det_fin_two, hm10, mul_zero, sub_zero, hm00] at h
    exact h
  have hm11 : ρ μ 1 1 = p 1 := by linear_combination p 1 * hdetm - ρ μ 1 1 * hm
  by_cases hb : ρ μ 0 1 = 0
  · -- a central meridian: the longitude is sent to the identity
    have hcyc' : ∀ a b, (strandPerm w.reverse).SameCycle a b := fun a b => by
      rw [strandPerm_reverse, Equiv.Perm.sameCycle_inv]
      exact hcyc a b
    set z := ρ μ
    have hz : ∀ g, Commute z g := fun g => by
      have e : (z : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.scalar (Fin 2) (p 1) := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [hm00, hm10, hm11, hb]
      refine Subtype.ext ?_
      show (z : Matrix (Fin 2) (Fin 2) ℂ) * g = g * z
      rw [e]
      exact (Matrix.scalar_commute (p 1) (fun r => mul_comm _ _) _).eq
    let r := (ρ.comp Θ).comp (PresentedGroup.mk (Set.range (artinRelator w.reverse)))
    have hall : ∀ k, r (FreeGroup.of k) = z := fun k => by
      obtain ⟨j, rfl⟩ := (hcyc' k₀ k).exists_nat_pow_eq
      induction j with
      | zero => exact congrArg ρ hΘ0
      | succ j ih =>
        have h := congrArg (ρ.comp Θ) (mk_artinWordEquiv w.reverse (FreeGroup.of ((strandPerm w.reverse ^ j) k₀)))
        change r _ = r _ at h
        rw [ih, artinWordEquiv_of_eq_strandConjugator, map_mul, map_mul, map_inv,
          mul_inv_eq_iff_eq_mul, (hz _).eq, mul_right_inj] at h
        rwa [pow_succ', Equiv.Perm.mul_apply]
    have hr : ∀ g, r g = z ^ (FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ)) g).toAdd :=
      fun g => DFunLike.congr_fun (f := r)
        (g := (zpowersHom _ z).comp (FreeGroup.lift fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ)))
        (FreeGroup.ext_hom _ _ fun k => by simp [hall]) g
    have h := hr ((List.range n).map fun k => strandConjugator w.reverse ((strandPerm w.reverse)^[k] k₀)).prod
    rw [hexp] at h
    change ρ (Θ (PresentedGroup.mk _ _)) = _ at h
    rw [hΘP, map_mul, map_mul, map_zpow, map_zpow, zpow_add, mul_right_inj,
      mul_eq_right] at h
    rw [← hl00, h]
    simp
  · -- a parabolic meridian: the longitude commutes with it
    have h : ((ρ μ : Matrix (Fin 2) (Fin 2) ℂ) * ρ ℓ) 0 1 =
        ((ρ ℓ : Matrix (Fin 2) (Fin 2) ℂ) * ρ μ) 0 1 :=
      congrArg (fun g : SL(2, ℂ) => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
        ((commute_of_isPeripheralPair hpp).map ρ).eq
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    rw [hm00, hl00, hm11] at h
    have h' : ρ ℓ 1 1 = p 0 := mul_left_cancel₀ hb (by linear_combination h)
    rw [h'] at hdetl
    linear_combination hdetl

/-- **The deformation variety maps to the augmentable points.** For a braid with the closure `K`, a
point `(l, m)` of the deformation variety of `K` either has `m² = l² = 1` or gives the augmentable
point `(l, m²)` at `U = V = 1`. -/
theorem deformationVariety_subset {n : ℕ} {β : BraidGroup n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsClosure β K) {p : Fin 2 → ℂ}
    (hp : p ∈ Knot.deformationVariety K.toSphere) :
    (p 1 ^ 2 = 1 ∧ p 0 ^ 2 = 1) ∨ p 1 ^ 2 ≠ 1 ∧ ∃ lam μ : ℂˣ,
      (lam : ℂ) = p 0 ∧ (μ : ℂ) = p 1 ^ 2 ∧ IsAugmentablePoint lam μ 1 1 β := by
  obtain ⟨n', w, L, hw, hL, hiso, haug⟩ := exists_isClosedBraid_ne_nil h
  rw [← hiso.toSphere.deformationVariety_eq] at hp
  by_cases hm : p 1 ^ 2 = 1
  · exact Or.inl ⟨hm, sq_eq_one_of_mem_deformationVariety hw hL hp hm⟩
  · obtain ⟨x, μ', ℓ', -, ρ, hl10, hm10, hl00, hm00⟩ := id hp
    have hne : ∀ g : SL(2, ℂ), g 1 0 = 0 → g 0 0 ≠ 0 := fun g h10 h00 => by
      have h := g.2
      rw [Matrix.det_fin_two, h10, h00] at h
      simp at h
    have h0 : p 0 ≠ 0 := hl00 ▸ hne _ hl10
    have h1 : p 1 ≠ 0 := hm00 ▸ hne _ hm10
    refine Or.inr ⟨hm, Units.mk0 _ h0, Units.mk0 _ h1 ^ 2, rfl, by simp, haug _ _
      (isAugmentablePoint_of_mem_deformationVariety hw hL ?_ (by simpa using hm))⟩
    rwa [show (![((Units.mk0 _ h0 : ℂˣ) : ℂ), ((Units.mk0 _ h1 : ℂˣ) : ℂ)]) = p from by
      funext a
      fin_cases a <;> rfl]

end KnotContact
