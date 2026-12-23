/-
Rank one passes to the parts of a disjoint union.
-/
import Canon.Lemmas.FloerLinks.Detection.Reduction.Nullhomotopy
import Canon.Lemmas.FloerLinks.Detection.Reduction.PartChains
import Canon.Lemmas.FloerLinks.Detection.Reduction.RankOne

/-!
# The product of the points of a part

In characteristic two a polynomial in points of a part that acts by zero on the homology of the
part acts by zero on that of the disjoint union: its chain map is homotopic to zero, and the
homotopy in the factor of the part commutes with the other differentials.  With the Künneth
formula this gives rank one for every part of a disjoint union of rank one.

## Main results

* `FloerLinks.Detection.Reduction.basepointHom_partEdge_eq_zero`: the vanishing.
* `FloerLinks.Detection.Reduction.HasRankOne.of_decomposition`: rank one of the parts.
-/

namespace FloerLinks.Detection.Reduction

open Diagram Diagram.PD KhovanovB MvPolynomial

variable {n : ℕ} {D : PD} {Dc : Fin n → PD} (E : D.Decomposition Dc) {K : Type} [Field K]
  [CharP K 2] {ι : Type*} {i : Fin n}

/-- A polynomial in points of a part acts through one chain map of the part, on the part and on
the union alike. -/
theorem exists_chainMap_of_polynomial (q : ι → (Dc i).Edge) (F : MvPolynomial ι K) :
    ∃ g : Module.End K (EnhancedState (Dc i) → K), Commute (differential K (Dc i)) g ∧
      (∀ (z : LinearMap.ker (differential K (Dc i))) (hz : g z.1 ∈ LinearMap.ker _),
        basepointHom K (Dc i) q F (TotalHomology.mk K (Dc i) z) =
          TotalHomology.mk K (Dc i) ⟨g z.1, hz⟩) ∧
      ∀ (z : LinearMap.ker (differential K D)) (hz : onPart E i g z.1 ∈ LinearMap.ker _),
        basepointHom K D (fun k => partEdge E i (q k)) F (TotalHomology.mk K D z) =
          TotalHomology.mk K D ⟨onPart E i g z.1, hz⟩ := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hd : ∀ g : Module.End K (EnhancedState (Dc i) → K), Commute (differential K (Dc i)) g →
      Commute (differential K D) (onPart E i g) := by
    intro g hg
    rw [differential_eq_sum_onPart E h2]
    refine Commute.sum_left _ _ _ fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      rw [Commute, SemiconjBy, ← onPart_mul, ← onPart_mul, hg.eq]
    · exact onPart_comm E hj _ _
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c • 1, (Commute.one_right _).smul_right c, fun z hz => ?_, fun z hz => ?_⟩
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact (map_smul (TotalHomology.mk K (Dc i)) c z).symm
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      refine (map_smul (TotalHomology.mk K D) c z).symm.trans
        (congrArg _ (Subtype.ext (funext fun x => ?_)))
      show c • z.1 x = c • z.1 (setPart E x i (E.parts x i))
      rw [setPart, Function.update_eq_self]
      exact congrArg (fun y => c • z.1 y) (E.enhancedEquiv.symm_apply_apply x).symm
  | add F G hF hG =>
    obtain ⟨g, hg, hgi, hgD⟩ := hF
    obtain ⟨g', hg', hgi', hgD'⟩ := hG
    refine ⟨g + g', hg.add_right hg', fun z hz => ?_, fun z hz => ?_⟩
    · have m : g z.1 ∈ LinearMap.ker (differential K (Dc i)) :=
        (LinearMap.congr_fun hg.eq z.1).trans (by simp [LinearMap.mem_ker.1 z.2])
      have m' : g' z.1 ∈ LinearMap.ker (differential K (Dc i)) :=
        (LinearMap.congr_fun hg'.eq z.1).trans (by simp [LinearMap.mem_ker.1 z.2])
      rw [map_add, LinearMap.add_apply, hgi z m, hgi' z m', ← map_add]
      rfl
    · have m : onPart E i g z.1 ∈ LinearMap.ker (differential K D) :=
        (LinearMap.congr_fun (hd g hg).eq z.1).trans (by simp [LinearMap.mem_ker.1 z.2])
      have m' : onPart E i g' z.1 ∈ LinearMap.ker (differential K D) :=
        (LinearMap.congr_fun (hd g' hg').eq z.1).trans (by simp [LinearMap.mem_ker.1 z.2])
      rw [map_add, LinearMap.add_apply, hgD z m, hgD' z m', ← map_add]
      rfl
  | mul_X F k hF =>
    obtain ⟨g, hg, hgi, hgD⟩ := hF
    have hx : Commute (differential K (Dc i)) (basepointMap K (Dc i) (q k)) :=
      LinearMap.ext fun f => differential_basepointMap K (Dc i) (q k) f
    refine ⟨g * basepointMap K (Dc i) (q k), hg.mul_right hx, fun z hz => ?_, fun z hz => ?_⟩
    · rw [map_mul, basepointHom_X, Module.End.mul_apply, basepointAction_mk]
      exact hgi ⟨_, basepointMap_mem_ker K (Dc i) (q k) z.2⟩ hz
    · rw [map_mul, basepointHom_X, Module.End.mul_apply, basepointAction_mk]
      have e : onPart E i (g * basepointMap K (Dc i) (q k)) z.1 =
          onPart E i g (basepointMap K D (partEdge E i (q k)) z.1) := by
        rw [onPart_mul, basepointMap_partEdge]
        rfl
      refine (hgD ⟨_, basepointMap_mem_ker K D _ z.2⟩ (e ▸ hz)).trans ?_
      exact congrArg _ (Subtype.ext e.symm)

/-- **What acts by zero on a part acts by zero on the union.** -/
theorem basepointHom_partEdge_eq_zero (q : ι → (Dc i).Edge)
    {F : MvPolynomial ι K} (h : basepointHom K (Dc i) q F = 0) :
    basepointHom K D (fun k => partEdge E i (q k)) F = 0 := by
  classical
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨g, hg, hgi, hgD⟩ := exists_chainMap_of_polynomial E q F
  have hdd : differential K (Dc i) ∘ₗ differential K (Dc i) = 0 :=
    differential_comp_differential K (Dc i).isPlanar
  obtain ⟨t, ht⟩ := exists_homotopy_of_ker_le_range (differential K (Dc i)) g hdd hg.eq
    fun z hz => by
      have hm : g z ∈ LinearMap.ker (differential K (Dc i)) :=
        (LinearMap.congr_fun hg.eq z).trans (by simp [hz])
      have h0 := hgi ⟨z, hz⟩ hm
      rw [h, LinearMap.zero_apply] at h0
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0.symm
      exact ⟨y, hy⟩
  have hgt : g = differential K (Dc i) * t + t * differential K (Dc i) := LinearMap.ext ht
  have key : ∀ f, onPart E i g f =
      differential K D (onPart E i t f) + onPart E i t (differential K D f) := by
    intro f
    have hcast : ∀ v : EnhancedState D → K, v + v = 0 := fun v => funext fun x => by
      show v x + v x = 0
      linear_combination (v x) * h2
    rw [hgt, differential_eq_sum_onPart E h2, onPart_add, onPart_mul, onPart_mul]
    simp only [LinearMap.sum_apply, map_sum, LinearMap.add_apply, Module.End.mul_apply]
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · intro j _ hj
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, (onPart_comm E hj _ _).eq]
      exact hcast _
    · exact fun hni => absurd (Finset.mem_univ i) hni
  refine LinearMap.ext fun c => ?_
  obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective K D c
  have hz := LinearMap.mem_ker.1 z.2
  have e : onPart E i g z.1 = differential K D (onPart E i t z.1) := by
    rw [key, hz, map_zero, add_zero]
  have hddD : ∀ f, differential K D (differential K D f) = 0 :=
    LinearMap.congr_fun (differential_comp_differential K D.isPlanar)
  rw [hgD z (by rw [LinearMap.mem_ker, e, hddD]), LinearMap.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨onPart E i t z.1, e.symm⟩

/-- **Rank one passes to the parts**: in a disjoint union of rank one, marked in all its parts,
every part has rank one. -/
theorem HasRankOne.of_decomposition {κ : Fin n → Type*} [∀ j, Fintype (κ j)]
    (q : ∀ j, κ j → (Dc j).Edge)
    (h : HasRankOne K D fun z : Σ j, κ j => partEdge E z.1 (q z.1 z.2)) (j : Fin n) :
    HasRankOne K (Dc j) (q j) := by
  classical
  have htop : ∀ j, basepointHom K (Dc j) (q j) (∏ k, X k) ≠ 0 := by
    intro j h0
    apply h.2
    rw [Fintype.prod_sigma, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul]
    have := basepointHom_partEdge_eq_zero E (q j) h0
    have hj : basepointHom K D (fun z : Σ j, κ j => partEdge E z.1 (q z.1 z.2))
        (∏ k, X (⟨j, k⟩ : Σ j, κ j)) = 0 := by
      refine Eq.trans ?_ this
      rw [show (∏ k, X (⟨j, k⟩ : Σ j, κ j) : MvPolynomial (Σ j, κ j) K) =
        rename (Sigma.mk j) (∏ k, X k) by simp [map_prod]]
      exact (basepointHom_comp _ (Sigma.mk j) _).symm
    rw [hj, zero_mul]
  have hd : ∀ l, 2 ^ Fintype.card (κ l) ≤ Module.finrank K (TotalHomology K (Dc l)) := by
    intro l
    have : FiniteDimensional K (TotalHomology K (Dc l)) :=
      Module.Finite.of_surjective (TotalHomology.mk K (Dc l))
        (TotalHomology.mk_surjective K (Dc l))
    exact two_pow_card_le_finrank _ (basepointHom_X_mul_self _) (htop l)
  have hprod : ∏ l, Module.finrank K (TotalHomology K (Dc l)) = ∏ l, 2 ^ Fintype.card (κ l) :=
    ((E.finrank_homology_differential K fun l => (Dc l).isPlanar).symm.trans h.1).trans
      (by rw [Fintype.card_sigma, Finset.prod_pow_eq_pow_sum])
  refine ⟨((hd j).eq_of_not_lt fun hlt => hprod.not_gt ?_).symm, htop j⟩
  exact Finset.prod_lt_prod (fun l _ => by positivity) (fun l _ => hd l)
    ⟨j, Finset.mem_univ _, hlt⟩

end FloerLinks.Detection.Reduction
