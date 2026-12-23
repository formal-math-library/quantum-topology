/-
A holomorphic strip meets the diagonal and finitely many divisors at finitely many times.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.HolomorphicIn
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts

/-!
# The times at which a holomorphic strip meets a mark

On the symmetric product of a Riemann surface a solution on the strip for multiplication by `i`,
with edges on two tori and ends at two common points, is the strip form of a Whitney disc.  If no
tuple of the tori has a repeated point and the points `P` lie off the sets, the solution has
repeated points or a point in `P` at finitely many times only, all inside the strip.

## Main result

* `FloerTheory.BorderedUniqueness.finite_setOf_meets_marks`: finitely many times.
-/

open Set Metric HeegaardFloer FloerAnalysis
open SymmetricProductSpace (points)
open scoped Manifold ContDiff

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S}

/-- **Finitely many times.**  A holomorphic strip with ends at common points of the tori has
repeated points, or a point among finitely many given ones off the sets, at finitely many times. -/
theorem finite_setOf_meets_marks {P : Set S} (hP : P.Finite)
    (hPab : ∀ p ∈ P, (∀ k, p ∉ a k) ∧ ∀ k, p ∉ b k)
    (hnodup : ∀ x ∈ torus a ∪ torus b, (points (x : SymmetricProductSpace S d)).Nodup)
    {W : Type*} [PseudoMetricSpace W] {e : SymmetricProductSpace S d → W}
    (he : Topology.IsInducing e)
    {J : ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x : SymmetricProductSpace S d,
      ∀ v : Fin d → ℂ, J z x v = Complex.I • v)
    {g : ℝ × ℝ → SymmetricProductSpace S d}
    (hg : IsStripSolution (torus b) (torus a) J univ g) {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus b ∩ torus a) (hy : y ∈ torus b ∩ torus a)
    (hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (g z)) (e x) < ε)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (g z)) (e y) < ε) :
    {z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      ¬ (points (g z)).Nodup ∨ ∃ p ∈ P, p ∈ points (g z)}.Finite := by
  obtain ⟨u, hu, hug⟩ := exists_whitneyDisk_of_strip he ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
    (hg.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩)
    (fun t => hg.edge_zero t (mem_univ _)) (fun t => hg.edge_one t (mem_univ _)) hbot htop
  have hhol : Bubble.IsHolomorphicIn univ u := .of_strip
    (fun z hz q (v : Fin d → ℂ) =>
      (hJ z hz q _).trans (by rw [hJ z hz q v, smul_smul, Complex.I_mul_I, neg_one_smul]; rfl))
    (fun z hz q _ v => hJ z hz q v) hg hug
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → (points (diskExtension u z)).Nodup := fun z hz => by
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [diskExtension, dif_pos hzb]
    exact hnodup _ ((le_total 0 z.re).imp (hu.2.2.1 ⟨z, hzb⟩ hz) (hu.2.2.2 ⟨z, hzb⟩ hz))
  -- the repeated points
  have hdiag : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | ¬ (points (g z)).Nodup}.Finite := by
    have hfin := finite_diagonalPreimage_of_nodup_sphere isOpen_univ (subset_univ _) hbd
      hhol.contMDiffOn hhol.equation
    set L := Complex.equivRealProdCLM.symm
    have hre : ∀ z : ℝ × ℝ, z.1 ∈ Ioo (0 : ℝ) 1 → (L z).re ∈ Ioo (0 : ℝ) 1 := fun z hz => by
      rwa [StripDisc.re_equivRealProdCLM_symm]
    refine Finite.of_finite_image (f := fun z => stripMap (L z)) (hfin.subset ?_)
      fun z hz z' hz' h => L.injective ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨StripDisc.stripMap_mem_ball (hre z hz.1.1), ?_⟩
      have h := hug z ⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩
      rw [StripDisc.stripForm_eq] at h
      exact h.symm ▸ hz.2
    · rw [← stripInv_stripMap (Ioo_subset_Icc_self (hre z hz.1.1)),
        ← stripInv_stripMap (Ioo_subset_Icc_self (hre z' hz'.1.1))]
      exact congrArg stripInv h
  -- the marks
  have hmark : ∀ p ∈ P, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (g z)}.Finite :=
    fun p hp => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (hPab p hp).1 (hPab p hp).2
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y)
    refine (Bubble.finite_and_ncard_preimage_le isOpen_univ (hPab p hp).1 (hPab p hp).2
      (fun _ _ => mem_univ _) hn hu rfl hhol).1.subset fun z hz => ⟨hz.1, ?_⟩
    rw [hug z ⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩]
    exact hz.2
  refine (hdiag.union (hP.biUnion hmark)).subset fun z ⟨hz, hzP⟩ => ?_
  have hzI : z.1 ∈ Ioo (0 : ℝ) 1 := by
    by_contra hedge
    have hgT : g z ∈ torus a ∪ torus b := by
      rcases hz.1.1.eq_or_lt with h | h
      · exact Or.inr ((Prod.ext h rfl : ((0 : ℝ), z.2) = z) ▸ hg.edge_zero z.2 (mem_univ _))
      · have h1 : z.1 = 1 := le_antisymm hz.1.2 (not_lt.1 fun h' => hedge ⟨h, h'⟩)
        exact Or.inl ((Prod.ext h1.symm rfl : ((1 : ℝ), z.2) = z) ▸ hg.edge_one z.2 (mem_univ _))
    rcases hzP with h | ⟨p, hp, hpz⟩
    · exact h (hnodup _ hgT)
    · obtain ⟨t, ht, hte⟩ | ⟨t, ht, hte⟩ := hgT <;>
        obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hte ▸ hpz)
      exacts [(hPab _ hp).1 k (ht k), (hPab _ hp).2 k (ht k)]
  rcases hzP with h | ⟨p, hp, hpz⟩
  · exact Or.inl ⟨⟨hzI, mem_univ _⟩, h⟩
  · exact Or.inr (mem_biUnion hp ⟨⟨hzI, mem_univ _⟩, hpz⟩)

end FloerTheory.BorderedUniqueness
