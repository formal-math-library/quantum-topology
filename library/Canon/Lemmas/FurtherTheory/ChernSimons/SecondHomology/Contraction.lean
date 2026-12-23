/-
The complement of the far walls of a simply connected compact form is contractible.
-/
import Canon.Lemmas.Lie.CompactStrata.Faces

/-!
# Contraction of the complement of the far walls

An element of a simply connected compact form is conjugate to the torus point of one point `x` of
the alcove.  Where no root has the value one on `x`, the centraliser of the torus point of `x` fixes
`x`, so scaling `x` to zero contracts this open set to the identity inside the group.

## Main results

* `FurtherTheory.SecondHomology.isOpen_nearSet`
* `FurtherTheory.SecondHomology.exists_contraction`
-/

open Module Set NormedSpace LieAlgebra LieStrata Topology
open scoped Matrix.Norms.L2Operator unitInterval

noncomputable section

namespace FurtherTheory.SecondHomology

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)}
  {τ : L →ₛₗ[starRingEnd ℂ] L} [IsKilling ℂ L] [FiniteDimensional ℂ L]
  (hF : IsCompactFrame G φ b τ)

/-- The elements of the group whose point of the alcove lies on no wall of a root of value one. -/
def nearSet : Set G :=
  {g | ∀ α ∈ rootForms b, α (hF.alcovePoint g) ≠ 1}

/-- The elements whose point of the alcove lies on no far wall form an open set. -/
theorem isOpen_nearSet : IsOpen (nearSet hF) := by
  have h : nearSet hF = ⋂ α ∈ rootForms b, {g | α (hF.alcovePoint g) ≠ 1} := by
    ext g
    simp [nearSet]
  rw [h]
  exact isOpen_biInter_finset fun α _ => isOpen_ne_fun
    (α.continuous_of_finiteDimensional.comp hF.continuous_alcovePoint) continuous_const

/-- The alcove contains the multiples of its points by numbers in the unit interval. -/
theorem smul_mem_alcove {x : ι → ℝ} (hx : x ∈ hF.alcoveSystem.alcove) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ hF.alcoveSystem.alcove := by
  have h0 : (0 : ι → ℝ) ∈ hF.alcoveSystem.alcove := ⟨fun i => by simp, fun β _ => by simp⟩
  simpa using hF.alcoveSystem.convex_alcove h0 hx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- Conjugates with the same value stay equal when the point of the alcove is scaled, where no root
has the value one. -/
theorem orbitMap_smul_eq {k k' : G} {x x' : ι → ℝ} (hx : x ∈ hF.alcoveSystem.alcove)
    (hx' : x' ∈ hF.alcoveSystem.alcove) (h : hF.orbitMap (k, x) = hF.orbitMap (k', x'))
    (hn : hF.orbitMap (k, x) ∈ nearSet hF) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hF.orbitMap (k, t • x) = hF.orbitMap (k', t • x') := by
  obtain ⟨rfl, hc⟩ := (hF.orbitMap_eq_iff hx hx').1 h
  refine (hF.orbitMap_eq_iff (smul_mem_alcove hF hx ht) (smul_mem_alcove hF hx ht)).2
    ⟨rfl, hF.centralizerComponent_mono (fun α hα hk => ⟨0, ?_⟩) hc⟩
  have hn' : ∀ α ∈ rootForms b, α x ≠ 1 := fun α hα => by
    simpa only [hF.alcovePoint_orbitMap hx] using hn α hα
  obtain ⟨k, hk⟩ := hk
  obtain ⟨h1, h2⟩ := hF.mem_Icc_of_mem_alcove hα hx
  have h3 := hn' α hα
  have h4 := hn' _ (hF.neg_mem_rootForms hα)
  rw [LinearMap.neg_apply] at h4
  rw [hk] at h1 h2 h3 h4
  have hk0 : k = 0 := by
    have h1' : -1 ≤ k := by exact_mod_cast h1
    have h2' : k ≤ 1 := by exact_mod_cast h2
    have h3' : k ≠ 1 := fun h => h3 (by rw [h, Int.cast_one])
    have h4' : k ≠ -1 := fun h => h4 (by rw [h]; norm_num)
    omega
  rw [map_smul, hk, hk0]
  simp

/-- **The contraction.**  The elements whose point of the alcove lies on no far wall are contracted
to the identity inside the group. -/
theorem exists_contraction : ∃ K : C(I × nearSet hF, G),
    (∀ g, K (0, g) = 1) ∧ ∀ g, K (1, g) = g := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 hF.isCompactForm.isCompact
  have : CompactSpace hF.alcoveSystem.alcove :=
    isCompact_iff_compactSpace.1 hF.alcoveSystem.isCompact_alcove
  choose k hk hkg using hF.exists_conj_alcovePoint
  have hkg' : ∀ g, hF.orbitMap (⟨k g, hk g⟩, hF.alcovePoint g) = g := fun g => Subtype.ext (hkg g)
  let Q : I × (G × hF.alcoveSystem.alcove) → I × G :=
    fun p => (p.1, hF.orbitMap (p.2.1, (p.2.2 : ι → ℝ)))
  have hQc : Continuous Q := continuous_fst.prodMk (hF.continuous_orbitMap.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  have hQ : IsQuotientMap Q := hQc.isClosedMap.isQuotientMap hQc fun p =>
    ⟨(p.1, ⟨k p.2, hk p.2⟩, ⟨hF.alcovePoint p.2, hF.alcovePoint_mem p.2⟩), Prod.ext rfl (hkg' p.2)⟩
  let F : I × G → G := fun p => hF.orbitMap (⟨k p.2, hk p.2⟩, (p.1 : ℝ) • hF.alcovePoint p.2)
  have hF' : ContinuousOn F {p | p.2 ∈ nearSet hF} := by
    refine (hQ.continuousOn_isOpen_iff ((isOpen_nearSet hF).preimage continuous_snd)).2 ?_
    have hc : Continuous fun p : I × (G × hF.alcoveSystem.alcove) =>
        hF.orbitMap (p.2.1, (p.1 : ℝ) • (p.2.2 : ι → ℝ)) := hF.continuous_orbitMap.comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
    refine hc.continuousOn.congr fun p hp => ?_
    exact orbitMap_smul_eq hF (hF.alcovePoint_mem _) p.2.2.2 (hkg' _) ((hkg' _).symm ▸ hp) p.1.2
  refine ⟨⟨fun p => F (p.1, p.2), hF'.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun p => p.2.2⟩,
    fun g => ?_, fun g => ?_⟩
  · refine Subtype.ext ?_
    show k g * torusPoint b φ ((0 : ℝ) • hF.alcovePoint g) * (k g).adjugate = 1
    rw [zero_smul, IsCompactFrame.torusPoint_zero, mul_one, hF.mul_adjugate (hk g)]
  · show hF.orbitMap (⟨k g, hk g⟩, (1 : ℝ) • hF.alcovePoint g) = g
    rw [one_smul, hkg']

end FurtherTheory.SecondHomology
