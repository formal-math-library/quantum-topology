/-
A homotopy between homogeneous maps can be taken homogeneous.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.LocalMap

/-!
# Homogeneous homotopies

The part of one degree of a homotopy between two homogeneous maps of complexes with homogeneous
differentials and variables is again a homotopy, commuting with `U`.  So homotopies given with no
degree, as those of naturality are, give homotopy involutions and local maps.

## Main results

* `HeegaardFloer.Involutive.LocalMap.exists_homogeneous_homotopy`: the homogeneous homotopy.
* `HeegaardFloer.Involutive.LocalMap.isHomotopyInvolution_of_homotopy`: a homogeneous chain map
  whose square is homotopic to the identity by any `F[U]`-linear homotopy is a homotopy involution.
-/

open KnotFloer (IsHomogeneous)

namespace HeegaardFloer.Involutive.LocalMap

open Cone

variable {P Q P' Q' : Type*}

open Classical in
/-- The part of degree `d` of a map between modules on graded bases. -/
noncomputable def degreePart (gr : P → ℤ) (gr' : Q → ℤ) (d : ℤ)
    (K : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    (K (Finsupp.single p 1)).filter fun q => gr' q = gr p + d

variable {gr : P → ℤ} {gr' : Q → ℤ} {grP : P' → ℤ} {grQ : Q' → ℤ} {d a : ℤ}

open Classical in
/-- The part of degree `d` on a basis element. -/
theorem degreePart_single (K : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) (p : P) :
    degreePart gr gr' d K (Finsupp.single p 1) =
      (K (Finsupp.single p 1)).filter fun q => gr' q = gr p + d := by
  simp [degreePart, Finsupp.linearCombination_single]

/-- The part of degree `d` has degree `d`. -/
theorem isHomogeneous_degreePart (K : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) :
    IsHomogeneous gr gr' d (degreePart gr gr' d K) := by
  classical
  intro p q hq
  rw [degreePart_single, Finsupp.support_filter, Finset.mem_filter] at hq
  exact hq.2

open Classical in
/-- On combinations of one degree the part of degree `d` is the map followed by a filter. -/
theorem degreePart_of_supported (K : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) {k : ℤ}
    {v : P →₀ ZMod 2} (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}) :
    degreePart gr gr' d K v = (K v).filter fun q => gr' q = k + d := by
  rw [← Finsupp.sum_single v, map_finsuppSum, map_finsuppSum]
  simp only [Finsupp.sum, Finsupp.filter_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [show Finsupp.single b (v b) = v b • Finsupp.single b (1 : ZMod 2) by simp, map_smul,
    map_smul, degreePart_single, Finsupp.filter_smul, show gr b = k from hv hb]

/-- The part of degree `d + a` of `K A`, for `A` of degree `a`, is the part of degree `d` of `K`
after `A`. -/
theorem degreePart_comp_right {A : (P' →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2)}
    (hA : IsHomogeneous grP gr a A) (K : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) :
    degreePart grP gr' (a + d) (K ∘ₗ A) = degreePart gr gr' d K ∘ₗ A := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [degreePart_single, degreePart_of_supported K
    (map_mem_supported hA (Finsupp.single_mem_supported _ _ (show p ∈ {b | grP b = grP p} from rfl)))]
  simp only [LinearMap.comp_apply, add_assoc]

open Classical in
/-- A homogeneous map carries the part of one degree to the part of the shifted degree. -/
theorem filter_map_eq {A : (Q →₀ ZMod 2) →ₗ[ZMod 2] (Q' →₀ ZMod 2)}
    (hA : IsHomogeneous gr' grQ a A) (k : ℤ) (v : Q →₀ ZMod 2) :
    A (v.filter fun q => gr' q = k) = (A v).filter fun q => grQ q = k + a := by
  induction v using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add x y hx hy => simp only [Finsupp.filter_add, map_add, hx, hy]
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp, Finsupp.filter_smul,
      map_smul, map_smul, Finsupp.filter_smul]
    congr 1
    by_cases hb : gr' b = k
    · rw [Finsupp.filter_single_of_pos (fun q => gr' q = k) hb,
        (Finsupp.filter_eq_self_iff _ _).2]
      intro q hq
      rw [hA b q (Finsupp.mem_support_iff.2 hq), hb]
    · rw [Finsupp.filter_single_of_neg (fun q => gr' q = k) hb, map_zero, eq_comm,
        Finsupp.filter_eq_zero_iff]
      intro q hq
      by_contra hne
      have := hA b q (Finsupp.mem_support_iff.2 hne)
      omega

/-- The part of degree `d + a` of `A K`, for `A` of degree `a`, is `A` after the part of degree
`d` of `K`. -/
theorem degreePart_comp_left {A : (Q →₀ ZMod 2) →ₗ[ZMod 2] (Q' →₀ ZMod 2)}
    (hA : IsHomogeneous gr' grQ a A) (K : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) :
    degreePart gr grQ (d + a) (A ∘ₗ K) = A ∘ₗ degreePart gr gr' d K := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [degreePart_single, degreePart_single]
  simp only [LinearMap.comp_apply, ← add_assoc]
  exact (filter_map_eq hA (gr p + d) (K (Finsupp.single p 1))).symm

/-- The part of degree `d` of a sum. -/
theorem degreePart_add (K L : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) :
    degreePart gr gr' d (K + L) = degreePart gr gr' d K + degreePart gr gr' d L := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply, degreePart_single,
    Finsupp.filter_add]

/-- A map of degree `d` is its part of degree `d`. -/
theorem degreePart_eq_self {K : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)}
    (hK : IsHomogeneous gr gr' d K) : degreePart gr gr' d K = K := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, degreePart_single]
  exact (Finsupp.filter_eq_self_iff _ _).2 fun q hq => hK p q (Finsupp.mem_support_iff.2 hq)

/-- **A homotopy between homogeneous maps can be taken homogeneous**: if `F` has degree `s`, the
differentials have degree `-1`, the variables degree `-2`, and `F = δ' K + K δ` with `K` commuting
with the variables, then the part of degree `s + 1` of `K` has the same two properties. -/
theorem exists_homogeneous_homotopy {U δ : Module.End (ZMod 2) (P →₀ ZMod 2)}
    {U' δ' : Module.End (ZMod 2) (Q →₀ ZMod 2)} (hU : IsHomogeneous gr gr (-2) U)
    (hU' : IsHomogeneous gr' gr' (-2) U') (hδ : IsHomogeneous gr gr (-1) δ)
    (hδ' : IsHomogeneous gr' gr' (-1) δ') {s : ℤ}
    {F K : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)} (hF : IsHomogeneous gr gr' s F)
    (hKU : K ∘ₗ U = U' ∘ₗ K) (hK : F = δ' ∘ₗ K + K ∘ₗ δ) :
    ∃ K₀ : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2), IsHomogeneous gr gr' (s + 1) K₀ ∧
      K₀ ∘ₗ U = U' ∘ₗ K₀ ∧ F = δ' ∘ₗ K₀ + K₀ ∘ₗ δ := by
  refine ⟨degreePart gr gr' (s + 1) K, isHomogeneous_degreePart K, ?_, ?_⟩
  · rw [← degreePart_comp_right hU, ← degreePart_comp_left hU', hKU, add_comm]
  · rw [← degreePart_comp_right hδ, ← degreePart_comp_left hδ', show -1 + (s + 1) = s by ring,
      show s + 1 + -1 = s by ring, ← degreePart_add, ← hK, degreePart_eq_self hF]

/-- A homogeneous chain map over `F[U]` whose square is homotopic to the identity, by any
`F[U]`-linear homotopy, is a homotopy involution. -/
theorem isHomotopyInvolution_of_homotopy {U δ ι H : Module.End (ZMod 2) (P →₀ ZMod 2)}
    (hU : IsHomogeneous gr gr (-2) U) (hδ : IsHomogeneous gr gr (-1) δ) (hιU : ι * U = U * ι)
    (hιδ : ι * δ = δ * ι) (hι : IsHomogeneous gr gr 0 ι) (hHU : H * U = U * H)
    (hH : ι * ι + 1 = δ * H + H * δ) : IsHomotopyInvolution U δ gr ι := by
  classical
  have hF : IsHomogeneous gr gr 0 (ι * ι + 1 : Module.End (ZMod 2) (P →₀ ZMod 2)) := by
    intro p q hq
    rw [LinearMap.add_apply, Module.End.one_apply] at hq
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
    · have := map_mem_supported hι (map_mem_supported hι
        (Finsupp.single_mem_supported (ZMod 2) (1 : ZMod 2)
          (show p ∈ {b | gr b = gr p} from rfl))) h
      rw [Set.mem_ofPred_eq] at this
      omega
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h), add_zero]
  obtain ⟨H₀, h₀, h₁, h₂⟩ := exists_homogeneous_homotopy hU hU hδ hδ hF hHU hH
  exact ⟨⟨hιU, hιδ, hι⟩, H₀, h₁, by simpa using h₀, h₂⟩

end HeegaardFloer.Involutive.LocalMap
