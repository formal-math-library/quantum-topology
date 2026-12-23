/-
Smooth families of almost complex structures over the triangle that follow moving paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Blend
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Existence
import Canon.Lemmas.FloerAnalysis.TRI.PerturbedFamily

/-!
# Families that follow moving paths

Let the paths at the three vertices of a family over the triangle be the values at one parameter of
smooth families of nearly symmetric paths.  For nearby parameters there are families over the
triangle with these paths that depend smoothly on the parameter.

## Main results

* `FurtherNotions.UnbrokenTriangles.exists_followingFamily`: the families.
-/

open Complex Metric Set Function Filter FloerAnalysis HeegaardFloer SymmetricProductSpace
open HeegaardFloer.PathCoefficients FurtherTheory.FloerNaturality
open FloerAnalysis.FamilySpace (familyCoefficients familyDomain)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x} {R : ℝ}
  {L : ℝ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {t₀ : ℝ}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **Families that follow moving paths.** -/
theorem exists_followingFamily (hR : 1 ≤ R)
    (hL : ∀ s m, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (L s m))
    (hLs : ∀ m x₀, ContDiffOn ℝ ∞
      (fun a : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (L a.1 m) x₀ a.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hK₀ : IsTriangleFamily a b c B V g (L t₀ 0) (L t₀ 1) (L t₀ 2) R K₀) :
    ∃ (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (O : Set ℝ),
      IsOpen O ∧ t₀ ∈ O ∧ H t₀ = K₀ ∧
      (∀ s ∈ O, IsTriangleFamily a b c B V g (L s 0) (L s 1) (L s 2) R (H s)) ∧
      ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
        (fun q : ℝ × (ℂ × (Fin d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
        (O ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  classical
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : CompleteSpace (Fin d → ℂ) := FiniteDimensional.complete ℝ _
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hz₀ : (0 : ℂ) ∈ puncturedTriangle := by simp [puncturedTriangle, Complex.ext_iff]
  obtain ⟨hVo, hdiag, -, -, -⟩ := (hK₀.2.1 0 hz₀).1.1.2.2
  obtain ⟨w, σ, hw, -, -, hσ, hσ01, hend⟩ := exists_vertex_weights
  have hLlim : ∀ m, Tendsto (fun s => L s m) (𝓝 t₀) (𝓝 (L t₀ m)) := fun m =>
    (continuousOn_smoothFamily isOpen_univ (hLs m)).continuousAt univ_mem
  have hLc : ∀ s m x₀, ContDiffOn ℝ ∞ (coefficients (L s m) x₀)
      (PathSpace.chartDomain (Fin d → ℂ) x₀) := fun s m x₀ =>
    contDiffOn_coefficients (hL s m).1.2 x₀
  have hK₀s := contDiffOn_coefficients_family hK₀.1
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (x : SymmetricProductSpace S d)
      (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), K₀ z x (K₀ z x v) = -v := fun z hz =>
    (hK₀.2.1 z hz).1.2.1.1 0 h0I
  -- the ends of the triangle
  have hends : ∀ z ∈ puncturedTriangle, z ∉ closedBall (0 : ℂ) 1 \
      (incomingEnd R ∪ (I * ·) ⁻¹' incomingEnd R ∪ outgoingEnd R) →
      ∃ k, w k z = 1 ∧ (∀ j, j ≠ k → w j z = 0) ∧ K₀ z = L t₀ k (σ k z) := by
    intro z hz hze
    rcases not_not.1 fun h => hze ⟨hz.1, h⟩ with (h | h) | h
    · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).1 h
      exact ⟨0, h1, h0, e ▸ hK₀.2.2.1 z hz h⟩
    · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).2.1 h
      exact ⟨1, h1, h0, e ▸ hK₀.2.2.2.1 z hz h⟩
    · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).2.2 h
      exact ⟨2, h1, h0, e ▸ hK₀.2.2.2.2 z hz h⟩
  have haddend : ∀ s {z k}, w k z = 1 → (∀ j, j ≠ k → w j z = 0) → K₀ z = L t₀ k (σ k z) → ∀ x,
      endAt (fun _ => addPaths w σ K₀ (L t₀) (L s) z) 0 x = endAt (L s k) (σ k z) x :=
    fun s z k h1 h0 e x => addPaths_of_weight h1 h0 (congrFun e x)
  -- invertibility
  obtain ⟨n, hn⟩ := exists_subset_triangleCore (isCompact_sdiff_ends R) (sdiff_ends_subset R)
  have hunit : ∀ᶠ s in 𝓝 t₀, ∀ z ∈ puncturedTriangle, ∀ x : SymmetricProductSpace S d,
      IsUnit (endAt (fun _ => addPaths w σ K₀ (L t₀) (L s) z) 0 x +
        endAt (fun _ => K₀ z) 0 x) := by
    have hcore := eventually_isUnit_add (l := 𝓝 t₀) (FamilySpace.isCompact_triangleCore n)
      (FamilySpace.triangleCore_subset n) (F := fun s z => addPaths w σ K₀ (L t₀) (L s) z)
      (F₀ := fun z => K₀ z)
      (fun x₀ q hq => (isSmoothLimit_addPaths hw hσ hσ01 hK₀s hLc (hLc t₀) hLlim x₀).tendsto hq)
      (fun x₀ => (hK₀s x₀).continuousOn) hsq
    have hpath : ∀ k, ∀ᶠ s in 𝓝 t₀, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
        IsUnit (endAt (L s k) r x + endAt (L t₀ k) r x) := fun k =>
      eventually_isUnit_add (l := 𝓝 t₀) isCompact_Icc Subset.rfl (F := fun s r => L s k r)
        (F₀ := fun r => L t₀ k r)
        (fun x₀ q hq => (isSmoothLimit_path (fun s => hLc s k) (hLc t₀ k) (hLlim k) x₀).tendsto hq)
        (fun x₀ => (hLc t₀ k x₀).continuousOn) (hL t₀ k).1.1
    filter_upwards [hcore, eventually_all.2 hpath] with s hs hps z hz x
    by_cases hze : z ∈ closedBall (0 : ℂ) 1 \
      (incomingEnd R ∪ (I * ·) ⁻¹' incomingEnd R ∪ outgoingEnd R)
    · exact hs z (hn hze) x
    · obtain ⟨k, h1, h0, e⟩ := hends z hz hze
      rw [haddend s h1 h0 e x, show endAt (fun _ => K₀ z) 0 x = endAt (L t₀ k) (σ k z) x from
        congrFun e x]
      exact hps k _ (hσ01 k hz) x
  obtain ⟨O, hO, hOo, hOt⟩ := _root_.eventually_nhds_iff.1 hunit
  -- the families
  let H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun s z =>
    if z ∈ puncturedTriangle then followPaths w σ K₀ (L t₀) (L s) z else K₀ z
  have hH : ∀ s, ∀ z ∈ puncturedTriangle, H s z = followPaths w σ K₀ (L t₀) (L s) z :=
    fun s z hz => if_pos hz
  have hval : ∀ s ∈ O, ∀ z ∈ puncturedTriangle, ∀ x {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      B * B = -1 → endAt (fun _ => addPaths w σ K₀ (L t₀) (L s) z) 0 x = B →
        endAt (fun _ => H s z) 0 x = B := fun s hs z hz x B hB h => by
    rw [hH s z hz]
    exact followPaths_eq hB (hsq z hz x) (hO s hs z hz x) h
  have hHt : H t₀ = K₀ := by
    funext z
    by_cases hz : z ∈ puncturedTriangle
    · funext x
      refine hval t₀ hOt z hz x (B := endAt (fun _ => K₀ z) 0 x)
        (ContinuousLinearMap.ext (hsq z hz x)) ?_
      show endAt (fun _ => K₀ z) 0 x + ∑ m, w m z • (endAt (L t₀ m) (σ m z) x -
        endAt (L t₀ m) (σ m z) x) = _
      simp only [sub_self, smul_zero, Finset.sum_const_zero, add_zero]
    · exact if_neg hz
  have hHs : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun q : ℝ × (ℂ × (Fin d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
      (O ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun x₀ => by
    have hpt : ∀ m, ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × (Fin d → ℂ)) => σ m q.2.1)
        (O ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun m =>
      (hσ m).comp contDiff_snd.fst.contDiffOn fun q hq => hq.2.1
    have hsum : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × (Fin d → ℂ)) => ∑ m, w m q.2.1 •
          (coefficients (L q.1 m) x₀ (σ m q.2.1, q.2.2) -
            coefficients (L t₀ m) x₀ (σ m q.2.1, q.2.2)))
        (O ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) :=
      ContDiffOn.sum fun m _ => ((hw m).comp contDiff_snd.fst.contDiffOn fun q hq => hq.2.1).smul
        (((hLs m x₀).comp (contDiff_fst.contDiffOn.prodMk
          ((hpt m).prodMk contDiff_snd.snd.contDiffOn)) fun q hq =>
            ⟨mem_univ _, hσ01 m hq.2.1, hq.2.2⟩).sub
          ((hLc t₀ m x₀).comp ((hpt m).prodMk contDiff_snd.snd.contDiffOn) fun q hq =>
            ⟨hσ01 m hq.2.1, hq.2.2⟩))
    refine (contDiffOn_deformStructure.comp (hsum.prodMk
      ((hK₀s x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2)) fun q hq => ?_).congr
        fun q hq => ?_
    · obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := SymmetricProductSpace S d) x₀ hq.2.2
      have h := coefficients_addPaths (w := w) (σ := σ) (K₀ := K₀) (A₀ := L t₀) (A := L q.1) x₀
        hq.2.2
      have hadd : familyCoefficients (addPaths w σ K₀ (L t₀) (L q.1)) x₀ q.2 = _ :=
        hu (fun _ => addPaths w σ K₀ (L t₀) (L q.1) q.2.1) 0
      have hK : familyCoefficients K₀ x₀ q.2 = _ := hu (fun _ => K₀ q.2.1) 0
      have key : IsUnit (familyCoefficients (addPaths w σ K₀ (L t₀) (L q.1)) x₀ q.2 +
          familyCoefficients K₀ x₀ q.2) := by
        rw [hadd, hK, ← add_mul, ← mul_add, Units.isUnit_mul_units, Units.isUnit_units_mul]
        exact hO q.1 hq.1 q.2.1 hq.2.1 _
      rw [h] at key
      refine (congrArg IsUnit ?_).mp key
      exact (add_comm _ _).trans ((add_assoc _ _ _).symm.trans (add_comm _ _))
    · refine (congrArg (fun A => coefficients (fun _ => A) x₀ (0, q.2.2))
        (hH q.1 q.2.1 hq.2.1)).trans ((coefficients_followPaths x₀ hq.2.2).trans ?_)
      rw [coefficients_addPaths x₀ hq.2.2]
      simp only [deformStructure, add_sub_cancel_left, sub_zero, comp_apply]
  have hHlim : Tendsto H (𝓝 t₀) (𝓝 K₀) := hHt ▸
    (continuousOn_familyTopology hOo hHs).continuousAt (hOo.mem_nhds hOt)
  obtain ⟨C, hC, hev⟩ := exists_eventually_forall_sum_sq_le (g := g) hVo hdiag
    (Q := {A : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
      ∀ x, ContDiffOn ℝ ∞ (familyCoefficients A x) (familyDomain (Fin d → ℂ) x)})
    (J := fun A (z : puncturedTriangle) => A z) (FamilySpace.continuous_action fun A hA => hA)
    (Topology.IsEmbedding.subtypeVal.isCompact_preimage' (FamilySpace.isCompact_triangleCore n)
      (by rw [Subtype.range_coe]; exact FamilySpace.triangleCore_subset n)) hK₀s
    fun z _ => (hK₀.2.1 z z.2).1.2.2.2 0 h0I
  obtain ⟨O', hO', hO'o, hO't⟩ :=
    _root_.eventually_nhds_iff.1 (hHlim.eventually (eventually_nhdsWithin_iff.1 hev))
  refine ⟨H, O ∩ O', hOo.inter hO'o, ⟨hOt, hO't⟩, hHt, fun s hs => ?_, fun x₀ =>
    (hHs x₀).mono (prod_mono inter_subset_left Subset.rfl)⟩
  have hHc : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients (H s) x₀) (familyDomain (Fin d → ℂ) x₀) :=
    fun x₀ => ContDiffOn.comp (g := fun q : ℝ × (ℂ × (Fin d → ℂ)) =>
        coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2)) (f := fun q : ℂ × (Fin d → ℂ) => (s, q))
      (hHs x₀) (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨hs.1, hq⟩
  have hHm := Scaling.contMDiffOn_of_coefficients_param (J := H s) hHc
  have hHend : ∀ {z}, z ∈ puncturedTriangle → ∀ {k}, w k z = 1 → (∀ j, j ≠ k → w j z = 0) →
      K₀ z = L t₀ k (σ k z) → H s z = L s k (σ k z) := fun {z} hz {k} h1 h0 e => funext fun x =>
    hval s hs.1 z hz x (ContinuousLinearMap.ext ((hL s k).1.1 _ (hσ01 k hz) x))
      (haddend s h1 h0 e x)
  have hpath : ∀ z ∈ puncturedTriangle, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      fun _ => H s z := fun z hz => by
    refine ⟨⟨fun r _ x v => ?_, hHm.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
      fun q _ => ⟨hz, mem_univ _⟩⟩, fun r _ x hx v => ?_, fun r _ p hp v b hv hvb => ?_⟩
    · rw [hH s z hz]
      exact followPaths_sq (hsq z hz x) (hO s hs.1 z hz x) v
    · have hx' : ∀ m, endAt (L s m) (σ m z) x = endAt (L t₀ m) (σ m z) x := fun m =>
        ContinuousLinearMap.ext fun v => ((hL s m).2.1 _ (hσ01 m hz) x hx v).trans
          ((hL t₀ m).2.1 _ (hσ01 m hz) x hx v).symm
      have e := hval s hs.1 z hz x (B := endAt (fun _ => K₀ z) 0 x)
        (ContinuousLinearMap.ext (hsq z hz x)) (by
          show endAt (fun _ => K₀ z) 0 x + ∑ m, w m z • (endAt (L s m) (σ m z) x -
            endAt (L t₀ m) (σ m z) x) = _
          simp only [hx', sub_self, smul_zero, Finset.sum_const_zero, add_zero])
      exact (DFunLike.congr_fun e v).trans ((hK₀.2.1 z hz).1.2.2.1 0 h0I x hx v)
    · by_cases hze : z ∈ closedBall (0 : ℂ) 1 \
        (incomingEnd R ∪ (I * ·) ⁻¹' incomingEnd R ∪ outgoingEnd R)
      · refine pos_of_mul_pos_right (lt_of_lt_of_le ?_
          (hO' s hs.2 hHc ⟨z, hz⟩ (hn hze) p hp v b hvb)) hC.le
        rw [Finset.sum_add_distrib]
        exact add_pos_of_pos_of_nonneg (sum_inner_self_pos g p hv)
          (Finset.sum_nonneg fun k _ => inner_surface_self_nonneg g _ _)
      · obtain ⟨k, h1, h0, e⟩ := hends z hz hze
        exact (hL s k).2.2 _ (hσ01 k hz) p hp v b hv (by rw [← hHend hz h1 h0 e]; exact hvb)
  refine ⟨hHm, fun z hz => ⟨⟨(hK₀.2.1 z hz).1.1, hpath z hz⟩, (hK₀.2.1 z hz).2.1, hpath z hz⟩,
    fun z hz h => ?_, fun z hz h => ?_, fun z hz h => ?_⟩
  · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).1 h
    exact (hHend hz h1 h0 (e ▸ hK₀.2.2.1 z hz h)).trans (congrArg _ e)
  · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).2.1 h
    exact (hHend hz h1 h0 (e ▸ hK₀.2.2.2.1 z hz h)).trans (congrArg _ e)
  · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).2.2 h
    exact (hHend hz h1 h0 (e ▸ hK₀.2.2.2.2 z hz h)).trans (congrArg _ e)

end FurtherNotions.UnbrokenTriangles
