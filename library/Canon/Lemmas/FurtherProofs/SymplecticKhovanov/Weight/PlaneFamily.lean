/-
Families of structures on a product with planes, from a given one to the complex structure.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearValues
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearedFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.TamedProduct

/-!
# From a sheared structure to the complex structure

A tamed structure on the product with planes that covers multiplication by `i` on the planes is
joined to the complex structure by such structures: first the shears are taken away, then the
structure of the manifold becomes the complex one.  A loop of structures that starts and ends at the
given one and is the complex structure in between is what the discs with poles need.

## Main definitions

* `SymplecticKhovanov.CoversPlanes S A`: the coordinates of the planes are holomorphic where they
  lie in `S`.

## Main results

* `SeidelSmith.IsTamedFamily.comp`, `SeidelSmith.IsTamedFamily.glue`: families over another
  parameter.
* `SymplecticKhovanov.exists_planeFamily`: the loop.
-/

open Set EmbeddedKahler HeegaardFloer HeegaardFloer.PathCoefficients SeidelSmith
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {ι : M → E} {K K' : Set M} {J J' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- A family over a smooth function of the parameter. -/
theorem IsTamedFamily.comp (hJ : IsTamedFamily ι K J) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsTamedFamily ι K fun r => J (c r) :=
  ⟨fun x₀ => (hJ.contDiffOn x₀).comp (f := fun q : ℝ × (ℝ × (Fin d → ℂ)) => (c q.1, q.2))
    ((hc.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hq => ⟨mem_univ _, hq.2⟩,
    fun r => hJ.isTamedStructure (c r)⟩

/-- Two families that agree between two parameters are glued there. -/
theorem IsTamedFamily.glue (hJ : IsTamedFamily ι K J) (hJ' : IsTamedFamily ι K J') {a b c : ℝ}
    (hc : c ∈ Ioo a b) (h : ∀ r ∈ Ioo a b, J r = J' r) :
    IsTamedFamily ι K fun r => if r ≤ c then J r else J' r := by
  have h1 : ∀ r < b, (if r ≤ c then J r else J' r) = J r := fun r hr => by
    by_cases hrc : r ≤ c
    · exact if_pos hrc
    · exact (if_neg hrc).trans (h r ⟨hc.1.trans (not_le.1 hrc), hr⟩).symm
  have h2 : ∀ r > a, (if r ≤ c then J r else J' r) = J' r := fun r hr => by
    by_cases hrc : r ≤ c
    · exact (if_pos hrc).trans (h r ⟨hr, hrc.trans_lt hc.2⟩)
    · exact if_neg hrc
  refine ⟨fun x₀ q hq => ?_, fun r => ?_⟩
  · rcases lt_or_ge q.1 b with hqb | hqb
    · refine (hJ.contDiffOn x₀ q hq).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_Iio.preimage continuous_fst).mem_nhds hqb)] with q' hq'
        rw [h1 _ hq']
      · rw [h1 _ hqb]
    · have hqa : a < q.1 := (hc.1.trans hc.2).trans_le hqb
      refine (hJ'.contDiffOn x₀ q hq).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_Ioi.preimage continuous_fst).mem_nhds hqa)] with q' hq'
        rw [h2 _ hq']
      · rw [h2 _ hqa]
  · split_ifs
    exacts [hJ.isTamedStructure r, hJ'.isTamedStructure r]

/-- Structures that are the complex one off a set are so off a larger set. -/
theorem IsTamedStructure.mono {A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hA : IsTamedStructure ι K A)
    (h : K ⊆ K') : IsTamedStructure ι K' A :=
  ⟨hA.1, hA.2, fun s hs p hp => hA.3 s hs p fun hp' => hp (h hp')⟩

/-- The complex structure is tamed. -/
theorem isTamedStructure_complexStructurePath (hι : IsKahlerEmbedding (d := d) ι) :
    IsTamedStructure ι K (complexStructurePath (d := d) M) where
  isAlmostComplexPath := isAlmostComplexPath_complexStructurePath hι
  pos s _ p v hv := by
    obtain ⟨B, -, h1, h2, h3⟩ := exists_metric (d := d) hι p
    exact (h2 v hv).trans_eq ((h1 v v).symm.trans (h3 v _))
  eq_complexStructure _ _ _ _ := rfl

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- Where the coordinate of a plane lies in `S`, it is holomorphic for the structures `A`. -/
def CoversPlanes (S : Set ℂ) (A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))) :
    Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ (p : M × (Fin N → ℂ)) (k : Fin N), p.2 k ∈ S → ∀ v : Fin (d + N) → ℂ,
    ((joinEquiv d N).symm (A t p v)).2 k = Complex.I * ((joinEquiv d N).symm v).2 k

/-- Sheared structures cover multiplication by `i` on the planes. -/
theorem _root_.SeidelSmith.IsSheared.coversPlanes [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    {J : (Fin N → ℂ) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × (Fin N → ℂ))}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} (hA : IsSheared J O A)
    (S : Set ℂ) : CoversPlanes S A := by
  intro t ht p k _ v
  obtain ⟨b, hb⟩ := hA.exists_shear t ht p
  obtain ⟨v, rfl⟩ := (joinEquiv d N).surjective v
  have h1 : A t p (joinEquiv d N v) =
      joinEquiv d N (FloerAnalysis.GLUB.flatPath (J p.2) t p.1 v.1 + b v.2, Complex.I • v.2) :=
    (congrArg (fun L : (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ) => L (joinEquiv d N v)) hb).trans
      (shearedMap_joinEquiv _ b v.1 v.2)
  rw [(joinEquiv d N).symm_apply_apply, (joinEquiv d N).symm_apply_eq.2 h1]
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : M → E} {s : ℝ} {C K : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- The product of a family with the planes. -/
theorem _root_.SeidelSmith.IsTamedFamily.withPlanes (hs : 0 < s) (hι : IsKahlerEmbedding (d := d) ι)
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsTamedFamily ι C J) :
    IsTamedFamily (planesEmbedding s N ι) (C ×ˢ univ) fun r => withPlanes N (J r) := by
  refine ⟨fun x₀ => ?_, fun r => isTamedStructure_withPlanes hs hι (hJ.isTamedStructure r)⟩
  have h := (hJ.contDiffOn x₀.1).comp (f := fun q : ℝ × (ℝ × (Fin (d + N) → ℂ)) =>
      (q.1, (q.2.1, (joinSplitting d N).fst q.2.2))) (by fun_prop)
    fun q (hq : q ∈ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin (d + N) → ℂ) x₀).target)) =>
      ⟨mem_univ _, hq.2.1, trivial, (mem_extChartAt_target_join hq.2.2).1⟩
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin N → ℂ) (complexStructurePath (d := N) (Fin N → ℂ)) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have h' := (FloerAnalysis.contDiffOn_pathInChart hI x₀.2).comp
    (f := fun q : ℝ × (ℝ × (Fin (d + N) → ℂ)) => (q.2.1, (joinSplitting d N).snd q.2.2))
    (by fun_prop)
    fun q (hq : q ∈ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin (d + N) → ℂ) x₀).target)) =>
      ⟨hq.2.1, (mem_extChartAt_target_join hq.2.2).2⟩
  refine ((joinBlock d N).contDiff.comp_contDiffOn (h.prodMk h')).congr fun q hq => ?_
  rw [← FloerAnalysis.pathInChart_eq_coefficients]
  refine (pathInChart_prodPath (J q.1) _ q.2.1 (mem_extChartAt_target_join hq.2.2).1
    (mem_extChartAt_target_join hq.2.2).2).trans ?_
  rw [FloerAnalysis.pathInChart_eq_coefficients]
  rfl

/-- **The loop from a sheared structure to the complex one** and back: the member at `r` is the
given structure for `r` near the ends of the unit interval and the complex structure for `r` in the
middle. -/
theorem exists_planeFamily (hs : 0 < s) (hι : IsKahlerEmbedding (d := d) ι)
    (hJ : IsTamedStructure ι C J) (hCK : C ⊆ K) {O : Set (M × (Fin N → ℂ))}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} (hA : IsSheared (fun _ => J) O A)
    (hAK : IsTamedStructure (planesEmbedding s N ι) (K ×ˢ univ) A) :
    ∃ 𝒥 : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ)),
      IsTamedFamily (planesEmbedding s N ι) (K ×ˢ univ) 𝒥 ∧ (∀ r, CoversPlanes univ (𝒥 r)) ∧
      (∀ r ∉ Ioo (1 / 8 : ℝ) (7 / 8), 𝒥 r = A) ∧
      ∀ r ∈ Icc (1 / 4 : ℝ) (3 / 4), 𝒥 r = complexStructurePath (d := d + N) _ := by
  set β := Real.smoothTransition
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff
  have hβ0 : ∀ x ≤ 0, β x = 0 := fun x => Real.smoothTransition.zero_of_nonpos
  have hβ1 : ∀ x, 1 ≤ x → β x = 1 := fun x => Real.smoothTransition.one_of_one_le
  have hβa (a b : ℝ) : ContDiff ℝ ∞ fun r : ℝ => β (a * r + b) :=
    hβ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hJK := isTamedStructure_withPlanes (N := N) hs hι (hJ.mono hCK)
  have hsh (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (hJ : IsTamedStructure ι K J) :
      IsSheared (fun _ => J) O (withPlanes N J) :=
    have h (t : ℝ) (p : M × (Fin N → ℂ)) : withPlanes N J t p = shearedMap (J t p.1) 0 :=
      (shearedPath_eq (J := fun _ : Fin N → ℂ => J) t p).symm
    ⟨(isTamedStructure_withPlanes hs hι hJ).1, fun t _ p => ⟨0, h t p⟩, fun t _ p _ => h t p⟩
  obtain ⟨𝒜, h𝒜, h𝒜0, h𝒜1, h𝒜s⟩ := exists_isTamedFamily_of_isSheared hAK hJK hA
    (hsh J (hJ.mono hCK))
  obtain ⟨ℬ, hℬ, hℬ0, hℬ1⟩ := exists_isTamedFamily hι (hJ.mono hCK)
    (isTamedStructure_complexStructurePath (K := K) hι)
  have h1 := (h𝒜.comp (hβa 3 0)).glue ((hℬ.comp (hβa 3 (-2))).withPlanes (N := N) hs hι)
    (a := 1 / 3) (b := 2 / 3) (c := 1 / 2) (by norm_num) fun r hr => by
      rw [hβ1 _ (by linarith [hr.1]), hβ0 _ (by linarith [hr.2]), h𝒜1, hℬ0]
  refine ⟨_, h1.comp ((hβa 8 (-1)).mul (hβa (-8) 7)), fun r => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · split_ifs
    exacts [(h𝒜s _).coversPlanes univ, (hsh _ (hℬ.isTamedStructure _)).coversPlanes univ]
  · have h2 : β (8 * r + -1) * β (-8 * r + 7) = 0 := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
      rcases hr with hr | hr
      · rw [hβ0 (8 * r + -1) (by linarith), zero_mul]
      · rw [hβ0 (-8 * r + 7) (by linarith), mul_zero]
    rw [h2, if_pos (by norm_num), hβ0 _ (by norm_num), h𝒜0]
  · rw [hβ1 (8 * r + -1) (by linarith [hr.1]), hβ1 (-8 * r + 7) (by linarith [hr.2]),
      if_neg (by norm_num), hβ1 _ (by norm_num), hℬ1, complexStructurePath_prod]

end SymplecticKhovanov
