/-
Exactness of official complexes and of the complexes over the orbifold.
-/
import Canon.Lemmas.Algebra.FreeTwoGroupExact
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ClassNumbers

/-!
# Exactness of official complexes

The official complex of a marked bundle is the quotient of a complex over the orbifold by a free
group of exponent two.  If all official cycles are boundaries, then so are those over the orbifold.

## Main result

* `FurtherProofs.Orbifold.Official.IsQuotient.isExact`
-/

open Set Finsupp

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- **Exactness over the orbifold** follows from that of the official complex. -/
theorem IsQuotient.isExact {N : ModTwoSlice} {C : Type*} {d : (C →₀ ZMod 2) →ₗ[ZMod 2] C →₀ ZMod 2}
    {p : N.Generator → C} {Γ : Subgroup (Equiv.Perm N.Generator)}
    (h : IsQuotient d N.differential p Γ)
    (hN : N.datum.cylinder.IsRegularUpTo N.datum.perturbation 2) (hd : d.ker ≤ d.range) :
    N.IsExact := by
  classical
  -- the part of the official complex on the classes of the bundle
  let e : (range p →₀ ZMod 2) →ₗ[ZMod 2] range p →₀ ZMod 2 :=
    lsubtypeDomain (· ∈ range p) ∘ₗ d ∘ₗ lmapDomain (ZMod 2) (ZMod 2) Subtype.val
  have h1 (s : N.Generator) :
      N.boundary (single s 1) = equivFunOnFinite.symm (N.differential s) := by
    rw [ModTwoSlice.boundary, linearCombination_single, one_smul]
  have h2 (v : N.Generator →₀ ZMod 2) : d (v.mapDomain p) = (N.boundary v).mapDomain p := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, mapDomain_add, hv, hw]
    | single s c =>
      rw [← smul_single_one s c, mapDomain_smul, mapDomain_single, map_smul, map_smul,
        mapDomain_smul, h.differential_eq, h1]
  have h3 (v : N.Generator →₀ ZMod 2) : (v.mapDomain (rangeFactorization p)).mapDomain Subtype.val =
      v.mapDomain p := by rw [← mapDomain_comp]; rfl
  have h4 (v : range p →₀ ZMod 2) : (v.mapDomain Subtype.val).subtypeDomain (· ∈ range p) = v := by
    ext s
    exact mapDomain_apply Subtype.val_injective v s
  have h5 (v : N.Generator →₀ ZMod 2) :
      e (v.mapDomain (rangeFactorization p)) = (N.boundary v).mapDomain (rangeFactorization p) := by
    show (d ((v.mapDomain (rangeFactorization p)).mapDomain Subtype.val)).subtypeDomain
      (· ∈ range p) = _
    rw [h3, h2, ← h3, h4]
  have h6 (v : N.Generator →₀ ZMod 2) (t : N.Generator) :
      N.boundary v t = ∑ s, v s * N.differential s t := by
    rw [ModTwoSlice.boundary, linearCombination_apply, sum_fintype _ _ (by simp), finsetSum_apply]
    rfl
  have h7 (u : C →₀ ZMod 2) (s : N.Generator) :
      d ((u.subtypeDomain (· ∈ range p)).mapDomain Subtype.val) (p s) = d u (p s) := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw =>
      simp only [map_add, mapDomain_add, subtypeDomain_add, hu, hw, Finsupp.add_apply]
    | single c b =>
      by_cases hc : c ∈ range p
      · rw [show (single c b).subtypeDomain (· ∈ range p) = single ⟨c, hc⟩ b by
          ext t
          simp [single_apply, Subtype.ext_iff], mapDomain_single]
      · rw [show (single c b).subtypeDomain (· ∈ range p) = 0 by
          ext t
          exact single_eq_of_ne fun h => hc (h ▸ t.2), mapDomain_zero, map_zero,
          ← smul_single_one c b, map_smul, Finsupp.smul_apply,
          h.differential_apply hc, smul_zero, Finsupp.zero_apply]
  refine FreeTwoGroup.ker_le_range_of_isPGroup_two (Γ := Γ) (p := rangeFactorization p) (e := e)
    (fun γ => ⟨1, ?_⟩) (fun γ s hs => Subtype.ext (h.eq_one γ.2 hs)) rangeFactorization_surjective
    (fun s t => ?_) (fun γ v => ?_) (fun s => ⟨(N.differential * N.differential) s s, ?_⟩) h5
    fun v hv => ?_
  · rw [pow_one, pow_two]
    exact Subtype.ext (h.mul_self γ.2)
  · rw [Subtype.ext_iff]
    exact h.apply_eq_iff.trans ⟨fun ⟨γ, hγ, hs⟩ => ⟨⟨γ, hγ⟩, hs⟩, fun ⟨γ, hs⟩ => ⟨γ, γ.2, hs⟩⟩
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, mapDomain_add, hv, hw]
    | single s c =>
      rw [← smul_single_one s c, mapDomain_smul, mapDomain_single, map_smul, map_smul,
        mapDomain_smul, h1, h1]
      congr 1
      ext t
      obtain ⟨t, rfl⟩ := γ.1.surjective t
      exact (h.apply_apply γ.2).trans (mapDomain_apply (f := γ.1) γ.1.injective
        (equivFunOnFinite.symm (N.differential s)) t).symm
  · ext t
    have h8 : N.boundary (N.boundary (single s 1)) t = (N.differential * N.differential) s t := by
      rw [h6, Matrix.mul_apply, h1]
      rfl
    rw [h8, single_apply]
    split_ifs with hst
    · rw [hst]
    · exact N.differential_mul_self_apply hN hst
  · obtain ⟨w, rfl⟩ := mapDomain_surjective rangeFactorization_surjective v
    obtain ⟨u, hu⟩ := hd (x := w.mapDomain p) (by
      rw [LinearMap.mem_ker, h2, ← h3, ← h5, LinearMap.mem_ker.1 hv, mapDomain_zero])
    refine ⟨u.subtypeDomain (· ∈ range p), ?_⟩
    ext ⟨_, s, rfl⟩
    refine (h7 u s).trans ?_
    rw [hu, ← h3]
    exact mapDomain_apply Subtype.val_injective _ (⟨p s, mem_range_self s⟩ : range p)

end FurtherProofs.Orbifold.Official
