/-
Finitely many terms which make a path of equations regular.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.FiniteOrthogonal
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.OrbitSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.FiniteFunctionals

/-!
# Regular families from finitely many terms

Let a set of perturbations detect the cokernel of the linearised equation at all solutions of a
family of equations.  If the solutions are compact modulo gauge transformations, then finitely many
of the perturbations suffice, and the family becomes regular if generic small multiples of them are
added.

## Main results

* `FurtherProofs.PropertyP.exists_finset_terms_of_seq`: finitely many terms for a compact set of
  solutions.
* `FurtherProofs.PropertyP.exists_finset_terms`: finitely many terms for all solutions.
* `FurtherProofs.PropertyP.exists_regular_terms`: the theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [SigmaCompactSpace M] {A₀ : Fin 4 → M → ℍ[ℝ]}
  [BoundarylessManifold I M] [T2Space M] [Fintype G] {κ : Type*} [Fintype κ]
  {Q : κ → Perturbation (I := I) e q}
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {P : T → Perturbation (I := I) e q} {c : κ → T → ℝ} (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  {C : ℝ≥0} [ht : Fact (IsTwist e q)] (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {n : ℤ} {ρ : T → ℝ}
  (hρ : ContDiff ℝ 1 ρ) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ}
  (hτ : IsExhaustion e τ) {S : Set (FiniteTerm I e q)}
  (hF : ∀ F : Finset (FiniteTerm I e q), ↑F ⊆ S →
    IsFredholmFamily (hP.termFamily (fun m : F => m.1.2) hρ) hN hA₀ ht.out hC hd n)

omit [FiniteDimensional ℝ T] in
include hF in
/-- Finitely many terms make one solution regular. -/
private theorem exists_finset_surjective (z : SolutionSpace he P A₀) (hspan : ∀ v,
    (∀ x, ⟪v, z.linearisation hP hN hA₀ ht.out hC hd x⟫ = 0) →
    (∀ R ∈ S, ρ z.time * ⟪v, perturbationForm z.isSolution.isConnection R.2⟫ = 0) → v = 0) :
    ∃ F : Finset (FiniteTerm I e q), ↑F ⊆ S ∧
      Surjective ((z.withTerms (fun m : F => m.1.1) ρ).linearisation
        (hP.termFamily (fun m => m.1.2) hρ) hN hA₀ ht.out hC hd) := by
  classical
  set L := z.linearisation hP hN hA₀ ht.out hC hd
  have hlin := fun F : Finset (FiniteTerm I e q) =>
    z.linearisation_withTerms hN hA₀ ht.out hC hd hP (fun m : F => m.1.2) hρ
  have h1 : (L ∘L .inr ℝ T _).IsFredholm := by
    refine (congrArg ContinuousLinearMap.IsFredholm (ContinuousLinearMap.ext fun J => ?_)).mp
      ((hF ∅ (by simp)).isFredholm (z.withTerms _ ρ))
    exact (hlin ∅ 0 0 J).trans (by simp [L])
  have h2 := finiteDimensional_orthogonal_range h1
  have h3 : L.rangeᗮ ≤ (L ∘L .inr ℝ T _).rangeᗮ :=
    Submodule.orthogonal_le (LinearMap.range_comp_le_range _ _)
  have h4 : FiniteDimensional ℝ L.rangeᗮ := Submodule.finiteDimensional_of_le h3
  obtain ⟨F, hFS, hF'⟩ := exists_finset_forall_inner_eq_zero (S := S)
    (f := fun R : FiniteTerm I e q => ρ z.time • perturbationForm z.isSolution.isConnection R.2)
    L.rangeᗮ fun v hv h => hspan v (fun x => (Submodule.mem_orthogonal' _ v).1 hv _ ⟨x, rfl⟩)
      fun R hR => (inner_smul_right _ _ _).symm.trans (h R hR)
  refine ⟨F, hFS, surjective_of_forall_inner_eq_zero ((hF F hFS).isFredholm _)
    (fun J => ⟨(0, J), rfl⟩) fun w hw => hF' w ?_ fun m hm => ?_⟩
  · refine (Submodule.mem_orthogonal' _ w).2 ?_
    rintro _ ⟨⟨s, J⟩, rfl⟩
    have h5 := hw ((0, s), J)
    rw [hlin, Finset.sum_eq_zero fun j _ => by rw [Pi.zero_apply, mul_zero, zero_smul],
      add_zero] at h5
    exact h5
  · have h5 := hw ((Pi.single ⟨m, hm⟩ 1, 0), 0)
    have h6 : L (0, 0) = 0 := map_zero L
    have h7 : ∀ j : F, j ≠ ⟨m, hm⟩ → Pi.single (M := fun _ => ℝ) ⟨m, hm⟩ 1 j = 0 := fun j hj =>
      Pi.single_eq_of_ne hj 1
    rw [hlin, Finset.sum_eq_single ⟨m, hm⟩ (fun j _ hj => by rw [h7 j hj, mul_zero, zero_smul])
      (fun h => (h (Finset.mem_univ _)).elim), h6, zero_add, Pi.single_eq_same, mul_one] at h5
    exact h5

omit [FiniteDimensional ℝ T] in
/-- **More terms** preserve regular solutions. -/
theorem surjective_withTerms_mono {F F' : Finset (FiniteTerm I e q)} (h : F ⊆ F')
    (z : SolutionSpace he P A₀)
    (hs : Surjective ((z.withTerms (fun m : F => m.1.1) ρ).linearisation
      (hP.termFamily (fun m => m.1.2) hρ) hN hA₀ ht.out hC hd)) :
    Surjective ((z.withTerms (fun m : F' => m.1.1) ρ).linearisation
      (hP.termFamily (fun m => m.1.2) hρ) hN hA₀ ht.out hC hd) := by
  classical
  intro v
  obtain ⟨⟨⟨w, s⟩, J⟩, rfl⟩ := hs v
  refine ⟨((fun m => if hm : m.1 ∈ F then w ⟨m, hm⟩ else 0, s), J), ?_⟩
  rw [z.linearisation_withTerms hN hA₀ ht.out hC hd hP (fun m => m.1.2) hρ,
    z.linearisation_withTerms hN hA₀ ht.out hC hd hP (fun m => m.1.2) hρ]
  refine congrArg _ (Fintype.sum_of_injective (fun m : F => (⟨m.1, h m.2⟩ : F'))
    (fun m m' hm => Subtype.ext (congrArg (fun m : F' => m.1) hm)) _ _ (fun m hm => ?_)
      fun m => ?_).symm
  · have h1 : m.1 ∉ F := fun h1 => hm ⟨⟨m.1, h1⟩, rfl⟩
    rw [dif_neg h1, mul_zero, zero_smul]
  · rw [dif_pos m.2]

include hF hχ hτ in
/-- **Finitely many terms for a set of solutions** which is compact modulo gauge transformations. -/
theorem exists_finset_terms_of_seq {Z : Set (SolutionSpace he P A₀)} (hspan : ∀ z ∈ Z, ∀ v,
      (∀ x, ⟪v, z.linearisation hP hN hA₀ ht.out hC hd x⟫ = 0) →
      (∀ R ∈ S, ρ z.time * ⟪v, perturbationForm z.isSolution.isConnection R.2⟫ = 0) → v = 0)
    (hcompact : ∀ y : ℕ → SolutionSpace he P A₀, (∀ n, y n ∈ Z) →
      ∃ z ∈ Z, ∃ (φ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀), StrictMono φ ∧
        Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z)) :
    ∃ F : Finset (FiniteTerm I e q), ↑F ⊆ S ∧ ∀ z ∈ Z,
      Surjective ((z.withTerms (fun m : F => m.1.1) ρ).linearisation
        (hP.termFamily (fun m => m.1.2) hρ) hN hA₀ ht.out hC hd) := by
  classical
  set ι := fun F : Finset (FiniteTerm I e q) =>
    SolutionSpace.withTerms (he := he) (A₀ := A₀) (P := P) (fun m : F => m.1.1) ρ
  have hι : ∀ F, Isometry (ι F) := fun F => SolutionSpace.isometry_withTerms _ _
  set Reg : Finset (FiniteTerm I e q) → Set (SolutionSpace he P A₀) := fun F =>
    {z | Surjective ((ι F z).linearisation (hP.termFamily (fun m => m.1.2) hρ) hN hA₀ ht.out hC hd)}
  have hinv : ∀ F (g : nearGauge e q A₀) z, z ∈ Reg F → g • z ∈ Reg F := fun F g z hz =>
    SolutionSpace.surjective_linearisation_smul (hP.termFamily (fun m : F => m.1.2) hρ) hN hA₀ hC hd
      (.id ℝ _) (y := ι F z) g hz
  have hopen : ∀ F, ↑F ⊆ S → ∀ z ∈ Reg F, Reg F ∈ 𝓝 z := fun F hFS z hz => by
    obtain ⟨C₀, hC₀⟩ := (hF F hFS).exists_hasGap (ι F z)
    obtain ⟨r, hr, hreg⟩ := (hF F hFS).exists_isSmoothJet (ι F z)
    exact (hι F).continuous.continuousAt.eventually
      (SolutionSpace.eventually_surjective_linearisation (hP.termFamily (fun m : F => m.1.2) hρ) hN
        hA₀ hC hd (.id ℝ _) hχ hτ hC₀ hr hreg ((hF F hFS).isFredholm _) hz)
  set mk : SolutionSpace he P A₀ →
    Invariance.OrbitSpace (nearGauge e q A₀) (SolutionSpace he P A₀) := Invariance.OrbitSpace.mk
  have hcpt : IsCompact (mk '' Z) := by
    refine Invariance.OrbitSpace.isCompact_of_seq fun y hy => ?_
    choose y' hy' h1 using hy
    choose g' hg' using fun n => Invariance.OrbitSpace.mk_eq_iff.1 (h1 n)
    obtain ⟨z, hz, φ, g, hφ, hlim⟩ := hcompact y' hy'
    refine ⟨z, φ, fun n => g n * (g' (φ n))⁻¹, mem_image_of_mem _ hz, hφ, hlim.congr fun n => ?_⟩
    rw [← hg', mul_smul, inv_smul_smul]
  have hU : ∀ F : {F : Finset (FiniteTerm I e q) // ↑F ⊆ S}, IsOpen (mk '' Reg F.1) := fun F => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← Invariance.OrbitSpace.map_mk_nhds]
    exact image_mem_map (hopen F.1 F.2 z hz)
  have hsub : mk '' Z ⊆ ⋃ F : {F : Finset (FiniteTerm I e q) // ↑F ⊆ S}, mk '' Reg F.1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨F, hFS, hF'⟩ := exists_finset_surjective hP hN hA₀ hC hd hρ hF z (hspan z hz)
    exact mem_iUnion.2 ⟨⟨F, hFS⟩, mem_image_of_mem mk hF'⟩
  have hdir : Directed (· ⊆ ·) fun F : {F : Finset (FiniteTerm I e q) // ↑F ⊆ S} => mk '' Reg F.1 :=
    fun F F' => ⟨⟨F.1 ∪ F'.1, by simp [F.2, F'.2]⟩,
      image_mono fun z hz =>
        surjective_withTerms_mono hP hN hA₀ hC hd hρ Finset.subset_union_left z hz,
      image_mono fun z hz =>
        surjective_withTerms_mono hP hN hA₀ hC hd hρ Finset.subset_union_right z hz⟩
  have : Nonempty {F : Finset (FiniteTerm I e q) // ↑F ⊆ S} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨F, hF'⟩ := hcpt.elim_directed_cover _ hU hsub hdir
  refine ⟨F.1, F.2, fun z hz => ?_⟩
  obtain ⟨z', hz', h1⟩ := hF' (mem_image_of_mem mk hz)
  obtain ⟨g, rfl⟩ := Invariance.OrbitSpace.mk_eq_iff.1 h1
  exact hinv F.1 g z' hz'

variable  {K : Set T} (hK : IsClosed K)
  (hspan : ∀ z : SolutionSpace he P A₀, z.time ∈ K → ∀ v,
    (∀ x, ⟪v, z.linearisation hP hN hA₀ ht.out hC hd x⟫ = 0) →
    (∀ R ∈ S, ρ z.time * ⟪v, perturbationForm z.isSolution.isConnection R.2⟫ = 0) → v = 0)
  (hcompact : ∀ F : Finset (FiniteTerm I e q), ↑F ⊆ S →
    ∀ y : ℕ → SolutionSpace he (termFamily P (fun m : F => m.1.1) ρ) A₀,
      Tendsto (fun n => (y n).time.1) atTop (𝓝 0) → (∀ n, (y n).time.2 ∈ K) →
        ∃ (z : SolutionSpace he (termFamily P (fun m : F => m.1.1) ρ) A₀) (φ : ℕ → ℕ)
          (g : ℕ → nearGauge e q A₀), StrictMono φ ∧
            Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))

include hF hχ hτ hK hspan hcompact in
/-- **Finitely many terms** make all solutions regular. -/
theorem exists_finset_terms : ∃ F : Finset (FiniteTerm I e q), ↑F ⊆ S ∧
    ∀ z : SolutionSpace he P A₀, z.time ∈ K →
      Surjective ((z.withTerms (fun m : F => m.1.1) ρ).linearisation
        (hP.termFamily (fun m => m.1.2) hρ) hN hA₀ ht.out hC hd) := by
  refine exists_finset_terms_of_seq hP hN hA₀ hC hd hρ hχ hτ hF (Z := {z | z.time ∈ K}) hspan
    fun y hy => ?_
  obtain ⟨z', φ, g, hφ, hz'⟩ := hcompact ∅ (by simp) (fun n => (y n).withTerms _ ρ)
    tendsto_const_nhds hy
  obtain ⟨z, rfl⟩ := z'.exists_withTerms_eq (Subsingleton.elim _ _)
  have hlim : Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z) :=
    (SolutionSpace.isometry_withTerms _ ρ).isUniformInducing.isInducing.tendsto_nhds_iff.2 hz'
  exact ⟨z, hK.mem_of_tendsto ((SolutionSpace.continuous_time.tendsto z).comp hlim)
    (Eventually.of_forall fun n => hy (φ n)), φ, g, hφ, hlim⟩

include hF hχ hτ hK hspan hcompact in
/-- **Regular families from finitely many terms.**  There are finitely many perturbations in the set
`S` and arbitrarily small multiples `w m` of them, such that all solutions of the family
`P t + ρ t • ∑ m, w m • R m` with parameters in `K` are regular. -/
theorem exists_regular_terms (hc : ∀ m, ContDiff ℝ 2 (c m)) (hρ' : ContDiff ℝ 2 ρ)
    (hn : n + finrank ℝ T < 2) : ∃ F : Finset (FiniteTerm I e q), ↑F ⊆ S ∧
      ∀ ε > 0, ∃ w : F → ℝ, ‖w‖ < ε ∧
        ∀ z : SolutionSpace he (termFamily P (fun m : F => m.1.1) ρ ∘ fun t => (w, t)) A₀,
          z.time ∈ K → Surjective (z.linearisation ((hP.termFamily (fun m => m.1.2) hρ).comp
            (contDiff_const.prodMk contDiff_id)) hN hA₀ ht.out hC hd) := by
  obtain ⟨F, hFS, h⟩ := exists_finset_terms hP hN hA₀ hC hd hρ hχ hτ hF hK hspan hcompact
  have hc' : ∀ m, ContDiff ℝ 2
      (Sum.elim (fun m (x : (F → ℝ) × T) => c m x.2) (fun m x => ρ x.2 * x.1 m) m)
    | .inl m => (hc m).comp contDiff_snd
    | .inr m => (hρ'.comp contDiff_snd).mul ((contDiff_apply ℝ ℝ m).comp contDiff_fst)
  have h0 : ∀ z : SolutionSpace he (termFamily P (fun m : F => m.1.1) ρ) A₀, z.time.1 = 0 →
      z.time.2 ∈ K → Surjective
        (z.linearisation (hP.termFamily (fun m => m.1.2) hρ) hN hA₀ ht.out hC hd) := by
    rintro ⟨⟨_, t⟩, A, hA, hn⟩ rfl hz
    exact h ⟨t, A, hA.congr (by simp [termFamily, Perturbation.addTerms_toFun]), hn⟩ hz
  refine ⟨F, hFS, fun ε hε => ?_⟩
  obtain ⟨w, hw, hreg⟩ := (hF F hFS).exists_small_surjective_linearisation hn hc' hχ hτ hK h0
    (hcompact F hFS) hε
  refine ⟨w, hw, fun z hz => ?_⟩
  have hf : ContDiff ℝ 1 fun t : T => (w, t) := contDiff_const.prodMk contDiff_id
  rw [SolutionSpace.linearisation_comp hN hA₀ ht.out hC hd (hP.termFamily (fun m => m.1.2) hρ) hf z]
  have h1 : fderiv ℝ (fun t : T => (w, t)) z.time = .inr ℝ (F → ℝ) T :=
    (hasFDerivAt_prodMk_right w z.time).fderiv
  rw [h1]
  exact hreg (z.reindex _) rfl hz

end FurtherProofs.PropertyP
