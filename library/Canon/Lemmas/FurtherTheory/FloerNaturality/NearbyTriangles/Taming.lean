/-
One constant of taming for the families over the triangle near a given one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Setting
import Canon.Lemmas.FloerAnalysis.CONT.UniformTaming
import Canon.Lemmas.FloerAnalysis.TRI.TriangleTaming

/-!
# Taming near a family over the triangle

Let families over the triangle for nearby complex structures converge, with their paths at the
vertices, to a family for the base structure.  Off the given open set they eventually tame the area
form with one constant.

## Main definitions

* `IsTriangleFamilyLimit`: the limit of families for the parameters `τ i`.

## Main results

* `exists_eventually_forall_sum_sq_le`: one constant near a parameter, on a compact set of others.
* `IsTriangleFamilyLimit.exists_eventually_sum_sq_le`: one constant for the families.
-/

open scoped Manifold ContDiff Topology
open Complex Metric Set Function Filter FloerAnalysis HeegaardFloer SymmetricProductSpace

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {V : Set (SymmetricProductSpace S d)}

/-- **One constant near a parameter.**  Let structures depend continuously on two parameters and
tame the form of `g` off the open set `V` for one value of the first and all values of the second
in a compact set.  For nearby values of the first they do so with one constant. -/
theorem exists_eventually_forall_sum_sq_le [CompactSpace S] (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) {X L : Type*}
    [TopologicalSpace X] [TopologicalSpace L] {Q : Set X}
    {J : X → L → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : Continuous fun a : (Q × L) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J a.1.1 a.1.2 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    {A : Set L} (hA : IsCompact A) {q : X} (hq : q ∈ Q)
    (htame : ∀ c ∈ A, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
      mkDeriv p w = J q c (SymmetricProductSpace.mk p) (mkDeriv p v) →
      0 < ∑ k, g.inner (p k) (I * v k) (w k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q' in 𝓝[Q] q, ∀ c ∈ A, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
      ∀ v w : Fin d → ℂ, mkDeriv p w = J q' c (SymmetricProductSpace.mk p) (mkDeriv p v) →
        ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
          C * ∑ k, g.inner (p k) (I * v k) (w k) := by
  have hK : IsCompact (A ×ˢ ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ) :=
    hA.prod (hV.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact
  have hloc : ∀ c ∈ A ×ˢ ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ z : Q × (L × (Fin d → S)) in 𝓝 (⟨q, hq⟩, c), ∀ v w : Fin d → ℂ,
        mkDeriv z.2.2 w = J z.1 z.2.1 (SymmetricProductSpace.mk z.2.2) (mkDeriv z.2.2 v) →
        ∑ k, (g.inner (z.2.2 k) (v k) (v k) + g.inner (z.2.2 k) (w k) (w k)) ≤
          C * ∑ k, g.inner (z.2.2 k) (I * v k) (w k) := fun c hc => by
    obtain ⟨C, hC, hev⟩ := exists_eventually_sum_sq_le_taming g
      (J := fun l : Q × L => J l.1 l.2) hJ (l₀ := (⟨q, hq⟩, c.1))
      (not_not.1 fun hn => hc.2 (hdiag ⟨c.2, hn, rfl⟩))
      fun v w hv hw => htame c.1 hc.1 c.2 hc.2 v w hv hw
    have hcont : Continuous fun z : Q × (L × (Fin d → S)) => ((z.1, z.2.1), z.2.2) := by fun_prop
    exact ⟨C, hC, (hcont.continuousAt (x := (⟨q, hq⟩, c))).eventually hev⟩
  choose! C hC0 hC using hloc
  choose! O hO B hB hOB using fun c hc => mem_nhds_prod_iff.1 (hC c hc)
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover B fun c hc => hB c hc
  have hpos : 0 ≤ ∑ c ∈ t, |C c| := Finset.sum_nonneg fun c _ => abs_nonneg _
  refine ⟨∑ c ∈ t, |C c| + 1, by linarith, ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe hq]
  refine eventually_map.2 ?_
  filter_upwards [(biInter_finset_mem t).2 fun c hc => hO c (htK c hc)]
    with q' hq' l hl p hp v w hvw
  obtain ⟨c, hct, hcB⟩ := mem_iUnion₂.1 (ht (mk_mem_prod hl hp))
  have hle := hOB c (htK c hct) (mk_mem_prod (mem_iInter₂.1 hq' c hct) hcB) v w hvw
  have hlhs : 0 ≤ ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) :=
    Finset.sum_nonneg fun k _ =>
      add_nonneg (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)
  refine hle.trans (mul_le_mul_of_nonneg_right ?_
    (nonneg_of_mul_nonneg_right (hlhs.trans hle) (hC0 c (htK c hct))))
  exact ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hct)).trans
    (le_add_of_nonneg_right zero_le_one)

variable {P : Type*} [TopologicalSpace P] {T : P → Type*} [∀ a, TopologicalSpace (T a)]
  [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)]

/-- Along the filter `𝔩` the families `K i` over the triangle, nearly symmetric through `Φ (τ i)`
with the paths `J i` at the vertices, have, with these paths, the *limit* `K₀`, which is nearly
symmetric through `Φ a₀`. -/
structure IsTriangleFamilyLimit
    (Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (T a) d)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x) (R : ℝ)
    {ι : Type*} (𝔩 : Filter ι) (τ : ι → P)
    (J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (a₀ : P)
    (J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop where
  /-- The paths of the limit are nearly symmetric. -/
  base_path : ∀ k, IsNearlySymmetricThrough (Φ a₀) V g (J₀ k)
  /-- So is the limit. -/
  base_family : IsTriangleFamilyThrough (Φ a₀) V g (J₀ 0) (J₀ 1) (J₀ 2) R K₀
  /-- The paths are nearly symmetric. -/
  path : ∀ᶠ i in 𝔩, ∀ k, IsNearlySymmetricThrough (Φ (τ i)) V g (J i k)
  /-- So are the families. -/
  family : ∀ᶠ i in 𝔩, IsTriangleFamilyThrough (Φ (τ i)) V g (J i 0) (J i 1) (J i 2) R (K i)
  /-- The parameters converge. -/
  tendsto_param : Tendsto τ 𝔩 (𝓝 a₀)
  /-- The paths converge. -/
  tendsto_path : ∀ k, Tendsto (fun i => J i k) 𝔩 (𝓝 (J₀ k))
  /-- The families converge. -/
  tendsto_family : Tendsto K 𝔩 (𝓝 K₀)

/-- **One constant near a family over the triangle.** -/
theorem IsTriangleFamilyLimit.exists_eventually_sum_sq_le [CompactSpace S] (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (T a) d} {R : ℝ} {ι : Type*} {𝔩 : Filter ι} {τ : ι → P}
    {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {a₀ : P}
    {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : IsTriangleFamilyLimit Φ V g R 𝔩 τ J K a₀ J₀ K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in 𝔩, ∀ z ∈ puncturedTriangle, ∀ p : Fin d → S,
      SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ,
        mkDeriv p w = K i z (SymmetricProductSpace.mk p) (mkDeriv p v) →
        ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
          C * ∑ k, g.inner (p k) (I * v k) (w k) := by
  -- near the paths
  have hpath : ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in 𝔩, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S,
      SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ,
        mkDeriv p w = J i k s (SymmetricProductSpace.mk p) (mkDeriv p v) →
        ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
          C * ∑ k, g.inner (p k) (I * v k) (w k) := fun k => by
    obtain ⟨C, hC, hev⟩ := exists_eventually_forall_sum_sq_le (g := g) hV hdiag
      (Q := {A : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) A}) (J := fun A (s : Icc (0 : ℝ) 1) => A s)
      (PathSpace.continuous_action fun A hA => PathCoefficients.contDiffOn_coefficients hA.2)
      isCompact_univ (h.base_path k).isAlmostComplexPath fun s _ => (h.base_path k).tames s s.2
    refine ⟨C, hC, ?_⟩
    filter_upwards [(h.tendsto_path k).eventually (eventually_nhdsWithin_iff.1 hev), h.path]
      with i hi hJ s hs using hi (hJ k).isAlmostComplexPath ⟨s, hs⟩ (mem_univ _)
  -- on a compact part of the triangle
  obtain ⟨n, hn⟩ := exists_subset_triangleCore (isCompact_sdiff_ends R) (sdiff_ends_subset R)
  obtain ⟨C, hC, hev⟩ := exists_eventually_forall_sum_sq_le (g := g) hV hdiag
    (Q := {A : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
      ∀ x, ContDiffOn ℝ ∞ (FamilySpace.familyCoefficients A x)
        (FamilySpace.familyDomain (Fin d → ℂ) x)}) (J := fun A (z : puncturedTriangle) => A z)
    (FamilySpace.continuous_action fun A hA => hA)
    (Topology.IsEmbedding.subtypeVal.isCompact_preimage' (FamilySpace.isCompact_triangleCore n)
      (by rw [Subtype.range_coe]; exact FamilySpace.triangleCore_subset n))
    (contDiffOn_coefficients_family h.base_family.contMDiffOn)
    fun z _ => (h.base_family.isNearlySymmetricThrough z z.2).tames 0 (left_mem_Icc.2 zero_le_one)
  choose C' hC' hev' using hpath
  refine ⟨C + ∑ k, C' k, add_pos_of_pos_of_nonneg hC (Finset.sum_nonneg fun k _ => (hC' k).le), ?_⟩
  filter_upwards [h.tendsto_family.eventually (eventually_nhdsWithin_iff.1 hev),
    eventually_all.2 hev', h.family] with i hcore hends hfam z hz p hp v w hvw
  have hlhs : 0 ≤ ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) :=
    Finset.sum_nonneg fun k _ =>
      add_nonneg (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)
  have hle : ∀ {C₁ : ℝ}, 0 < C₁ → C₁ ≤ C + ∑ k, C' k →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C₁ * ∑ k, g.inner (p k) (I * v k) (w k) →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        (C + ∑ k, C' k) * ∑ k, g.inner (p k) (I * v k) (w k) := fun h₁ h₂ h₃ =>
    h₃.trans (mul_le_mul_of_nonneg_right h₂ (nonneg_of_mul_nonneg_right (hlhs.trans h₃) h₁))
  have hsum : ∀ k, C' k ≤ C + ∑ k, C' k := fun k => (Finset.single_le_sum
    (fun j _ => (hC' j).le) (Finset.mem_univ k)).trans (le_add_of_nonneg_left hC.le)
  have hzn := mem_closedBall_zero_iff.1 hz.1
  have hzv := hz.2
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzv
  by_cases e1 : z ∈ incomingEnd R
  · rw [hfam.incoming z hz e1] at hvw
    exact hle (hC' 0) (hsum 0) (hends 0 _
      (stripCoordinate_mem_Icc_of_norm_le hzn hzv.1 hzv.2.2) p hp v w hvw)
  by_cases e2 : I * z ∈ incomingEnd R
  · rw [hfam.corner z hz e2] at hvw
    refine hle (hC' 1) (hsum 1) (hends 1 _ (stripCoordinate_mem_Icc_of_norm_le (by simpa using hzn)
      (fun e => hzv.2.1 (mul_left_cancel₀ I_ne_zero (by simpa using e))) fun e => ?_) p hp v w hvw)
    rw [e] at e2
    simp [incomingEnd] at e2
    exact absurd e2 (not_lt.2 (by positivity))
  by_cases e3 : z ∈ outgoingEnd R
  · rw [hfam.outgoing z hz e3] at hvw
    exact hle (hC' 2) (hsum 2) (hends 2 _
      (stripCoordinate_mem_Icc_of_norm_le hzn hzv.1 hzv.2.2) p hp v w hvw)
  exact hle hC (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (hC' k).le))
    (hcore (contDiffOn_coefficients_family hfam.contMDiffOn) ⟨z, hz⟩
      (hn ⟨hz.1, by rintro ((h | h) | h) <;> [exact e1 h; exact e2 h; exact e3 h]⟩) p hp v w hvw)

end FurtherTheory.FloerNaturality
