/-
Maps from closed manifolds made transverse to two links at once.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Kirby.BandSumDirection
import Canon.Lemmas.Manifold.SmoothHomotopic
import Canon.Lemmas.Walker.Perturbation.GeneralPosition

/-!
# General position with respect to two links

The interior of a manifold `M` is mapped to two others by submersions, for instance by inclusions,
with a link in each.  Every map from a closed manifold to the interior of `M` is homotopic to a
smooth one that is transverse to both links.

## Main results

* `RefinedNotions.exists_homotopic_transverse`: the smooth map.
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions

section Parametric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A] [CompactSpace A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- **Parametric transversality**: if the parameter moves every point of a closed manifold in every
direction, then for almost all small parameters the map is transverse to a given one over a given
compact set. -/
theorem exists_null_forall_surjective_sumDeriv [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] {w : P × A → N} (hw : ContMDiff (𝓘(ℝ, P).prod IA) I ∞ w) {g : B → N}
    (hg : ContMDiff IB I ∞ g) (hs : ∀ a, Surjective (mfderiv 𝓘(ℝ, P) I (fun z => w (z, a)) 0))
    {T : Set B} (hT : IsCompact T) :
    ∃ Z : Set P, μ Z = 0 ∧ ∀ᶠ z in 𝓝 0, z ∉ Z → ∀ a, ∀ b ∈ T, w (z, a) = g b →
      Surjective (Manifold.sumDeriv IA IB I (fun a => w (z, a)) g a b) := by
  obtain ⟨Z, hZ, h⟩ := (isCompact_univ.prod hT).induction_on (p := fun s : Set (A × B) =>
    ∃ Z : Set P, μ Z = 0 ∧ ∀ᶠ z in 𝓝 0, z ∉ Z → ∀ q ∈ s, w (z, q.1) = g q.2 →
      Surjective (Manifold.sumDeriv IA IB I (fun a => w (z, a)) g q.1 q.2))
    ⟨∅, measure_empty, .of_forall fun _ _ _ hq => hq.elim⟩
    (fun s t hst ⟨Z, hZ, h⟩ => ⟨Z, hZ, h.mono fun z hz hzZ q hq => hz hzZ q (hst hq)⟩)
    (fun s t ⟨Z, hZ, h⟩ ⟨Z', hZ', h'⟩ => ⟨Z ∪ Z', measure_union_null hZ hZ',
      (h.and h').mono fun z hz hzZ q hq => hq.elim (hz.1 (fun h => hzZ (Or.inl h)) q)
        (hz.2 (fun h => hzZ (Or.inr h)) q)⟩) fun ⟨a, b⟩ _ => by
      by_cases hab : w (0, a) = g b
      · obtain ⟨O, hO, hOμ⟩ := ComparisonTheorems.Walker.exists_nhds_null_not_transverse (IA := IA)
          (IB := IB) μ hw hg hab (hs a)
        obtain ⟨D, hD, V, hV, hDV⟩ := mem_nhds_prod_iff.1 hO
        refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, _, hOμ, ?_⟩
        filter_upwards [hD] with z hz hzZ q hq he
        exact by_contra fun hn => hzZ ⟨q.1, q.2, hDV ⟨hz, hq⟩, he, hn⟩
      · have h1 : {x : P × (A × B) | w (x.1, x.2.1) ≠ g x.2.2} ∈ 𝓝 (0, (a, b)) :=
          (isOpen_ne_fun (hw.continuous.comp (by fun_prop)) (hg.continuous.comp
            (by fun_prop))).mem_nhds hab
        obtain ⟨D, hD, V, hV, hDV⟩ := mem_nhds_prod_iff.1 h1
        refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ∅, measure_empty, ?_⟩
        filter_upwards [hD] with z hz _ q hq he
        exact (hDV (a := (z, q)) ⟨hz, hq⟩ he).elim
  exact ⟨Z, hZ, h.mono fun z hz hzZ a b hb he => hz hzZ (a, b) ⟨mem_univ _, hb⟩ he⟩

/-- For almost all small parameters the map is transverse to the components of a link. -/
theorem exists_null_forall_transverse_link [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] {w : P × A → N} (hw : ContMDiff (𝓘(ℝ, P).prod IA) I ∞ w)
    (hs : ∀ a, Surjective (mfderiv 𝓘(ℝ, P) I (fun z => w (z, a)) 0)) {n : ℕ}
    (L : Knot.Link I N n) :
    ∃ Z : Set P, μ Z = 0 ∧ ∀ᶠ z in 𝓝 0, z ∉ Z →
      ∀ k, Manifold.Transverse IA 𝓘(ℝ, ℝ) I (fun a => w (z, a)) (L k) := by
  choose Z hZ h using fun k => exists_null_forall_surjective_sumDeriv (IA := IA) (IB := 𝓘(ℝ, ℝ)) μ
    hw (L.contMDiff k) hs (isCompact_Icc (a := 0) (b := 0 + 2 * Real.pi))
  refine ⟨⋃ k, Z k, measure_iUnion_null hZ, (eventually_all.2 h).mono fun z hz hzZ k a t he y => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, t + m * (2 * Real.pi) ∈ Icc 0 (0 + 2 * Real.pi) := by
    refine ⟨-toIcoDiv Real.two_pi_pos 0 t, ?_⟩
    have h1 := Ico_subset_Icc_self (toIcoMod_mem_Ico Real.two_pi_pos 0 t)
    rwa [toIcoMod, sub_eq_add_neg, ← neg_zsmul, zsmul_eq_mul] at h1
  obtain ⟨⟨u, v⟩, huv⟩ := hz k (fun h => hzZ (mem_iUnion.2 ⟨k, h⟩)) a _ hm
    (he.trans ((L.periodic k).int_mul m t).symm) y
  refine ⟨(u, v), Eq.trans ?_ huv⟩
  have h1 := Kirby.mfderiv_periodic (L.periodic k)
    (fun t => (L.contMDiff k).mdifferentiable (by simp) t) m t
  have h2 : (mfderiv 𝓘(ℝ, ℝ) I (L k) (t + m * (2 * Real.pi)) : ℝ →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, ℝ) I (L k) t : ℝ →L[ℝ] E) := ContinuousLinearMap.ext_ring h1
  exact congrArg (fun φ : ℝ →L[ℝ] E => (show E from mfderiv IA I (fun a => w (z, a)) a u) + φ v)
    h2.symm

end Parametric

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A] [CompactSpace A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold J ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {j : M → N} {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N'] {j' : M → N'} {n' : ℕ}

/-- Almost all small members of a family that moves the points of a closed manifold in every
direction make its map transverse to a link in the target of a submersion. -/
theorem exists_null_forall_transverse_motion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] {Θ : P → M ≃ₘ⟮J, J⟯ M} (hΘ : ComparisonTheorems.Walker.IsMotion Θ)
    {g : A → M} (hg : ContMDiff IA J ∞ g) (hgi : ∀ x, g x ∈ J.interior M)
    (hm : ∀ x, ComparisonTheorems.Walker.MovesAt Θ (g x)) (hj : ContMDiffOn J I ∞ j (J.interior M))
    (hjs : ∀ x ∈ J.interior M, Surjective (mfderiv J I j x)) (L : Knot.Link I N n) :
    ∃ Z : Set P, μ Z = 0 ∧ ∀ᶠ z in 𝓝 0, z ∉ Z →
      ∀ k, Manifold.Transverse IA 𝓘(ℝ, ℝ) I (fun x => j (Θ z (g x))) (L k) := by
  have := L.isManifold
  have := L.t2Space
  refine exists_null_forall_transverse_link μ (w := fun q : P × A => j (Θ q.1 (g q.2)))
    (hj.comp_contMDiff (hΘ.contMDiff.comp (contMDiff_fst.prodMk (hg.comp contMDiff_snd)))
      fun q => (((Θ q.1).isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (hgi q.2))
    (fun x => ?_) L
  have h1 : MDifferentiableAt J I j (Θ 0 (g x)) := by
    rw [hΘ.zero]
    exact (hj.contMDiffAt ((J.isOpen_interior (n := ∞) (by simp)).mem_nhds
      (hgi x))).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp (0 : P) h1 ((hΘ.contMDiff_orbit (g x)).mdifferentiableAt (by simp))
  have h3 : Surjective (mfderiv J I j (Θ 0 (g x))) := by
    rw [hΘ.zero]
    exact hjs _ (hgi x)
  have h4 : Surjective (mfderiv 𝓘(ℝ, P) I (j ∘ fun z => Θ z (g x)) 0) := by
    rw [h2]
    exact h3.comp (hm x).self_of_nhds
  exact h4

/-- **General position**: a map from a closed manifold to the interior of `M` is homotopic, within
the interior, to a smooth map which two submersions make transverse to two links. -/
theorem exists_homotopic_transverse [FiniteDimensional ℝ EM] [T2Space M] [T2Space A]
    (hj : ContMDiffOn J I ∞ j (J.interior M))
    (hjs : ∀ x ∈ J.interior M, Surjective (mfderiv J I j x))
    (hj' : ContMDiffOn J I' ∞ j' (J.interior M))
    (hjs' : ∀ x ∈ J.interior M, Surjective (mfderiv J I' j' x))
    (L : Knot.Link I N n) (L' : Knot.Link I' N' n') (f : C(A, J.interior M)) :
    ∃ g : C(A, J.interior M), f.Homotopic g ∧ ContMDiff IA J ∞ (fun x => (g x : M)) ∧
      (∀ k, Manifold.Transverse IA 𝓘(ℝ, ℝ) I (fun x => j (g x)) (L k)) ∧
        ∀ k, Manifold.Transverse IA 𝓘(ℝ, ℝ) I' (fun x => j' (g x)) (L' k) := by
  obtain ⟨g, hfg, hg⟩ := exists_homotopic_contMDiff (IA := IA) f
  obtain ⟨P, _, _, _, Θ, hΘ, hm⟩ := ComparisonTheorems.Walker.exists_isMotion (I := J)
    (isCompact_range hg.continuous) (range_subset_iff.2 fun x => (g x).2)
  let _ : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  obtain ⟨Z, hZ, h⟩ := exists_null_forall_transverse_motion (Measure.addHaar (G := P)) hΘ hg
    (fun x => (g x).2) (fun x => hm _ (mem_range_self x)) hj hjs L
  obtain ⟨Z', hZ', h'⟩ := exists_null_forall_transverse_motion (Measure.addHaar (G := P)) hΘ hg
    (fun x => (g x).2) (fun x => hm _ (mem_range_self x)) hj' hjs' L'
  obtain ⟨z, ⟨h1, h2⟩, hz⟩ : ∃ z ∈ {z | (z ∉ Z → ∀ k, Manifold.Transverse IA 𝓘(ℝ, ℝ) I
      (fun x => j (Θ z (g x))) (L k)) ∧ (z ∉ Z' → ∀ k, Manifold.Transverse IA 𝓘(ℝ, ℝ) I'
        (fun x => j' (Θ z (g x))) (L' k))}, z ∉ Z ∪ Z' := by
    by_contra hall
    push Not at hall
    exact (Measure.measure_pos_of_mem_nhds Measure.addHaar (h.and h')).ne'
      (measure_mono_null hall (measure_union_null hZ hZ'))
  have hint : ∀ z x, Θ z (g x) ∈ J.interior M := fun z x =>
    (((Θ z).isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (g x).2
  have hc : Continuous fun q : unitInterval × A => Θ ((q.1 : ℝ) • z) (g q.2) :=
    hΘ.contMDiff.continuous.comp (((continuous_subtype_val.comp continuous_fst).smul
      continuous_const).prodMk (hg.continuous.comp continuous_snd))
  let G : C(unitInterval × A, J.interior M) := ⟨fun q => ⟨_, hint _ _⟩, hc.subtype_mk _⟩
  refine ⟨⟨fun x => G (1, x), G.continuous.comp (by fun_prop)⟩, hfg.trans ⟨⟨G, fun x =>
    Subtype.ext ?_, fun x => rfl⟩⟩, ?_, ?_, ?_⟩
  · show Θ ((0 : ℝ) • z) (g x) = g x
    rw [zero_smul, hΘ.zero]
  all_goals simp only [G, ContinuousMap.coe_mk, Icc.coe_one, one_smul]
  exacts [(Θ z).contMDiff.comp hg, h1 fun h => hz (Or.inl h), h2 fun h => hz (Or.inr h)]

end RefinedNotions
