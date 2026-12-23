/-
Integrals over the solutions along a path of metrics on a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveAtlas
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProductEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularPositive

/-!
# Integrals along a path

Along a path of metrics and perturbations on a closed four-manifold let all solutions of the
equation of anti-self-duality be irreducible and regular, where the time is a further parameter, and
let the space of solutions be compact.  Then the integral of a closed basic form over the solutions
is the same at both ends.

## Main results

* `FurtherProofs.InstantonKnot.Family.surjective_and_finrank_ker_still`: where the path stands
  still.
* `FurtherProofs.InstantonKnot.Family.integral_eq_of_path`
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module Function Topology Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

/-- The kernel of an operator which does not see one of the parameters. -/
private theorem finrank_ker_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : Unit × X →L[ℝ] Y} {L' : ℝ × X →L[ℝ] Y} {k : ℕ}
    (h : ∀ s x, L' (s, x) = L ((), x)) (hk : finrank ℝ L'.ker = k + 1) : finrank ℝ L.ker = k := by
  let e : L'.ker ≃ₗ[ℝ] ℝ × L.ker :=
    { toFun := fun x => (x.1.1, ⟨((), x.1.2), (h _ _).symm.trans x.2⟩)
      invFun := fun y => ⟨(y.1, y.2.1.2), (h _ _).trans y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : Module.Finite ℝ L'.ker := Module.finite_of_finrank_pos (hk ▸ k.succ_pos)
  have h2 : Module.Finite ℝ (ℝ × L.ker) := Module.Finite.equiv e
  have h3 : Module.Finite ℝ L.ker := Module.Finite.of_surjective (LinearMap.snd ℝ ℝ L.ker)
    LinearMap.snd_surjective
  have h4 := e.finrank_eq
  rw [hk, finrank_prod, finrank_self] at h4
  lia

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Limits of solutions for parameters which depend on others. -/
theorem IsProperAt.comp {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {f : Λ' → Λ}
    {l : Λ'} (h : P.IsProperAt (f l)) (hf : ContDiff ℝ ∞ f) : (P.comp hf).IsProperAt l :=
  fun z hz hl => by
    obtain ⟨φ, hφ, B, hB, hlim⟩ := h (fun n => (f (z n).1, (z n).2))
      (fun n => ⟨(hz n).1, (hz n).2, (hz n).3⟩) ((hf.continuous.tendsto l).comp hl)
    exact ⟨φ, hφ, B, ⟨hB.1, hB.2, hB.3⟩, hlim⟩

variable (P) in
omit [I.Boundaryless] [CompactSpace M] in
/-- The parameter of an orbit of solutions. -/
private theorem exists_continuous_parameter [BoundarylessManifold I M]
    {K : Set (Λ × (M → FormSpace))} [(P.problem fun _ _ => ()).IsInvariant K] :
    ∃ p : OrbitSpace F.boundedGaugeGroup ((P.problem fun _ _ => ()).SolutionSpace K) → Λ,
      Continuous p ∧ ∀ z, p (OrbitSpace.mk z) = z.parameter := by
  have h1 (q : OrbitSpace F.boundedGaugeGroup ((P.problem fun _ _ => ()).SolutionSpace K)) :
      ∃ l, ∀ z, OrbitSpace.mk z = q → z.parameter = l := by
    obtain ⟨w, rfl⟩ := q.exists_mk_eq
    refine ⟨w.parameter, fun z hz => ?_⟩
    obtain ⟨g, rfl⟩ := OrbitSpace.mk_eq_iff.1 hz
    exact (Problem.SolutionSpace.parameter_smul g z).symm
  choose p hp using h1
  have h2 (z) : p (OrbitSpace.mk z) = z.parameter := (hp _ z rfl).symm
  refine ⟨p, continuous_iff_continuousAt.2 fun q => ?_, h2⟩
  obtain ⟨z, rfl⟩ := q.exists_mk_eq
  rw [ContinuousAt, ← OrbitSpace.map_mk_nhds, tendsto_map'_iff, h2]
  exact (Problem.SolutionSpace.continuous_parameter.tendsto z).congr fun w => (h2 w).symm

variable {c : ℝ → Λ} {hc : ContDiff ℝ ∞ c} {l₀ : Λ} {J : Set ℝ} {k : ℕ} {t : ℝ}

/-- Where the path stands still, regular solutions along the path are regular. -/
theorem surjective_and_finrank_ker_still (hJ : IsOpen J) (hcJ : ∀ t ∈ J, c t = l₀) (ht : t ∈ J)
    (h : ∀ A, ((P.comp hc).problem fun _ _ => ()).IsSolution (t, A) →
      ∀ L, ((P.comp hc).problem fun _ _ => ()).IsLinearization (t, A) L →
        Surjective L ∧ finrank ℝ L.ker = k + 1) {A : M → FormSpace}
    (hA : ((P.still l₀).problem fun _ _ => ()).IsSolution ((), A))
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((P.still l₀).problem fun _ _ => ()).IsLinearization ((), A) L) :
    Surjective L ∧ finrank ℝ L.ker = k := by
  obtain ⟨D, hD⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨L', hL'⟩ := (P.comp hc).exists_isLinearization (z := (t, A))
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) hA.isField hD
  obtain ⟨h1, h2⟩ := h A ((isSolution_comp_iff hJ hcJ ht).2 hA) L' hL'
  have h3 (s : ℝ) (x : F.imaginaryForms.jets) : L' (s, x) = L ((), x) := by
    have h4 := linearization_comp_eq (P := P) (hc := hc) hJ hcJ ht hA.isField
    rw [hL'.linearization_eq, hL.linearization_eq] at h4
    exact DFunLike.congr_fun h4 (s, x)
  refine ⟨fun y => ?_, finrank_ker_eq h3 h2⟩
  obtain ⟨⟨s, x⟩, rfl⟩ := h1 y
  exact ⟨((), x), (h3 s x).symm⟩

variable [FiniteDimensional ℝ Λ] {S : Set (M → FormSpace)} {o : P.Signs S}

/-- **Finitely many positive families** where the path stands still, and their products with the
time. -/
private theorem exists_fin_products (hS : ∀ A, F.theory.IsField A → A ∈ S)
    (hP : P.fixedTerm.IsSmoothTerm) (hP' : ∀ m, (P.localTerm m).IsSmoothTerm) (hJ : IsOpen J)
    (hcJ : ∀ t ∈ J, c t = l₀) (ht : t ∈ J) (hk : k ≠ 0)
    {e : Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))}
    (h : ∀ A, ((P.comp hc).problem fun _ _ => ()).IsSolution (t, A) → (∃ C, F.HasGap A C) ∧
      ∀ L, ((P.comp hc).problem fun _ _ => ()).IsLinearization (t, A) L →
        Surjective L ∧ finrank ℝ L.ker = k + 1) (hp : P.IsProperAt l₀) :
    ∃ (n : ℕ) (V : Fin n → Set (EuclideanSpace ℝ (Fin k))) (γ : Fin n → EuclideanSpace ℝ (Fin k) →
        ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ)
      (γ' : Fin n → ℝ × EuclideanSpace ℝ (Fin k) →
        ((P.comp hc).problem fun _ _ => ()).SolutionSpace univ),
      (∀ i, (o.comp (contDiff_const (c := l₀))).IsPositiveFamily e (V i) (γ i)) ∧
        (∀ z, ∃ i, ∃ s ∈ V i,
          (OrbitSpace.mk (γ i s) : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk z) ∧
          ∀ i, ∀ q ∈ J ×ˢ V i, (γ' i q).parameter = q.1 ∧ (γ' i q).field = (γ i q.2).field := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hsol {A : M → FormSpace} (hA : ((P.still l₀).problem fun _ _ => ()).IsSolution ((), A)) :=
    (isSolution_comp_iff (P := P) (hc := hc) hJ hcJ ht).2 hA
  have hz (z : ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ) :
      ∃ (V : Set (EuclideanSpace ℝ (Fin (k + 1)))) (γ : EuclideanSpace ℝ (Fin (k + 1)) →
        ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ),
        (o.comp (contDiff_const (c := l₀))).IsPositiveFamily e V γ ∧ ∃ s ∈ V, γ s = z := by
    obtain ⟨D, hD⟩ := F.imaginaryForms.exists_isEmbedded
    obtain ⟨L, hL⟩ := (P.still l₀).exists_isLinearization (z := (z.parameter, z.field))
      (F.theory.isCondition_of_subsingleton fun _ _ => ()) z.isSolution.isField hD
    obtain ⟨C, hC⟩ := (h z.field (hsol z.isSolution)).1
    obtain ⟨h1, h2⟩ := surjective_and_finrank_ker_still hJ hcJ ht (fun A hA => (h A hA).2)
      z.isSolution hL
    exact exists_isPositiveFamily (P := P.still l₀) (o.comp (contDiff_const (c := l₀))) hS z hC hL
      h1 e h2 hP hP'
  have hcomp : IsCompact (univ : Set (OrbitSpace F.boundedGaugeGroup
      (((P.still l₀).problem fun _ _ => ()).SolutionSpace univ))) := by
    have h1 := isCompact_image_mk (P := P.still l₀) (K := univ) (C := univ) isCompact_univ
      (fun _ _ => IsProperAt.comp hp contDiff_const) fun _ _ _ => mem_univ _
    convert h1 using 1
    exact (eq_univ_of_forall fun q =>
      let ⟨z, hz⟩ := q.exists_mk_eq
      ⟨z, mem_univ _, hz⟩).symm
  obtain ⟨n, V, γ, hγ, hcov⟩ := exists_fin_isPositiveFamily hcomp fun z _ => hz z
  have hγ' (i : Fin n) (q : ℝ × EuclideanSpace ℝ (Fin (k + 1))) :
      ∃ z : ((P.comp hc).problem fun _ _ => ()).SolutionSpace univ,
        q.1 ∈ J → z.parameter = q.1 ∧ z.field = (γ i q.2).field := by
    by_cases hq : q.1 ∈ J
    · exact ⟨⟨(q.1, (γ i q.2).field), (isSolution_comp_iff hJ hcJ hq).2 (γ i q.2).isSolution,
        mem_univ _⟩, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(t, (γ i q.2).field), hsol (γ i q.2).isSolution, mem_univ _⟩, fun h => absurd h hq⟩
  choose γ' hγ' using hγ'
  exact ⟨n, V, γ, γ', hγ, fun z => hcov _ (mem_univ _), fun i q hq => hγ' i q hq.1⟩

/-- **The integral of a closed basic form along a path** of metrics and perturbations is the same at
both ends, if all solutions along the path are irreducible and regular, where the time is a further
parameter, and if sequences of solutions have limits. -/
theorem integral_eq_of_path (ho : o.IsInvariant) (hS : ∀ A, F.theory.IsField A → A ∈ S)
    (hP : P.fixedTerm.IsSmoothTerm) (hP' : ∀ m, (P.localTerm m).IsSmoothTerm) {l₁ : Λ}
    (h0 : ∀ t < 1 / 4, c t = l₀) (h1 : ∀ t > 3 / 4, c t = l₁) (hk : k ≠ 0)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ A, ((P.comp hc).problem fun _ _ => ()).IsSolution (t, A) →
      (∃ C, F.HasGap A C) ∧ ∀ L, ((P.comp hc).problem fun _ _ => ()).IsLinearization (t, A) L →
        Surjective L ∧ finrank ℝ L.ker = k + 1)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, P.IsProperAt (c t)) {Ω : SectionForm M FormSpace k}
    {𝒟 : Set (M → FormSpace)} (h𝒟 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ A,
      ((P.comp hc).problem fun _ _ => ()).IsSolution (t, A) → A ∈ 𝒟) (hΩ : F.IsBasic 𝒟 Ω)
    (hΩ' : F.forms.IsExtDeriv 𝒟 Ω 0) :
    ((P.still l₀).problem fun _ _ => ()).integral univ (o.comp (contDiff_const (c := l₀))).sgn
      (Ω.onPairs Unit) = ((P.still l₁).problem fun _ _ => ()).integral univ
        (o.comp (contDiff_const (c := l₁))).sgn (Ω.onPairs Unit) := by
  set e := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  obtain ⟨e', he'⟩ := exists_isPositiveFamily_prod (o := o) hS e
  have h2 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h3 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h4 : (0 : ℝ) ∈ Iio (1 / 4 : ℝ) := by norm_num
  have h5 : (1 : ℝ) ∈ Ioi (3 / 4 : ℝ) := by norm_num
  -- the solutions at all times
  have hall (z : ((P.comp hc).problem fun _ _ => ()).SolutionSpace univ) :
      ∃ t ∈ Icc (0 : ℝ) 1, ((P.comp hc).problem fun _ _ => ()).IsSolution (t, z.field) := by
    by_cases h6 : z.parameter < 0
    · exact ⟨0, h2, (isSolution_comp_iff isOpen_Iio h0 h4).2 ((isSolution_comp_iff isOpen_Iio h0
        (h6.trans h4)).1 z.isSolution)⟩
    by_cases h7 : 1 < z.parameter
    · exact ⟨1, h3, (isSolution_comp_iff isOpen_Ioi h1 h5).2 ((isSolution_comp_iff isOpen_Ioi h1
        (h5.trans h7)).1 z.isSolution)⟩
    exact ⟨_, ⟨not_lt.1 h6, not_lt.1 h7⟩, z.isSolution⟩
  have h𝒟' (z : ((P.comp hc).problem fun _ _ => ()).SolutionSpace univ) : z.field ∈ 𝒟 :=
    let ⟨t, ht, hz⟩ := hall z
    h𝒟 t ht _ hz
  obtain ⟨n, V, γ, γ', hγ, hcov, hγ'⟩ := exists_fin_products hS hP hP' isOpen_Iio h0 h4 hk (e := e)
    (hreg 0 h2) (h0 0 h4 ▸ hp 0 h2)
  obtain ⟨m, W, δ, δ', hδ, hcov', hδ'⟩ := exists_fin_products hS hP hP' isOpen_Ioi h1 h5 hk
    (e := e) (hreg 1 h3) (h1 1 h5 ▸ hp 1 h3)
  -- the atlas
  obtain ⟨p, hpc, hpz⟩ := (P.comp hc).exists_continuous_parameter (K := univ)
  have hC := isCompact_image_mk (P := P.comp hc) (K := univ) isCompact_Icc
    (fun t ht => (hp t ht).comp hc) fun _ _ _ => mem_univ _
  have hCp : (OrbitSpace.mk : _ → OrbitSpace F.boundedGaugeGroup _) ''
      {z : ((P.comp hc).problem fun _ _ => ()).SolutionSpace univ | z.parameter ∈ Icc (0 : ℝ) 1} =
        p ⁻¹' Icc 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun q hq => ?_
    · rwa [mem_preimage, mem_preimage, hpz]
    · obtain ⟨z, rfl⟩ := q.exists_mk_eq
      exact ⟨z, by rwa [mem_preimage, hpz] at hq, rfl⟩
  rw [hCp] at hC
  obtain ⟨r, X, ζ, hζ, hcov''⟩ := exists_fin_isPositiveFamily (P := P.comp hc) (o := o.comp hc)
    (e := e') hC fun z hz => by
      obtain ⟨D, hD⟩ := F.imaginaryForms.exists_isEmbedded
      obtain ⟨L, hL⟩ := (P.comp hc).exists_isLinearization (z := (z.parameter, z.field))
        (F.theory.isCondition_of_subsingleton fun _ _ => ()) z.isSolution.isField hD
      rw [mem_preimage, hpz] at hz
      obtain ⟨⟨C, hC⟩, h6⟩ := hreg _ hz _ z.isSolution
      exact exists_isPositiveFamily (P := P.comp hc) (o.comp hc) hS z hC hL (h6 L hL).1 e'
        (h6 L hL).2 hP hP'
  let V' : Fin n ⊕ Fin m ⊕ Fin r → Set (ℝ × EuclideanSpace ℝ (Fin k)) :=
    Sum.elim (fun i => Iio (1 / 4) ×ˢ V i) (Sum.elim (fun i => Ioi (3 / 4) ×ˢ W i) X)
  let η : Fin n ⊕ Fin m ⊕ Fin r → ℝ × EuclideanSpace ℝ (Fin k) →
    ((P.comp hc).problem fun _ _ => ()).SolutionSpace univ := Sum.elim γ' (Sum.elim δ' ζ)
  have hη : ∀ i, (o.comp hc).IsPositiveFamily e' (V' i) (η i) :=
    Sum.rec (fun i => he' hc isOpen_Iio h0 (hγ i) (hγ' i))
      (Sum.rec (fun i => he' hc isOpen_Ioi h1 (hδ i) (hδ' i)) hζ)
  have hA := isOrientedAtlas (P := P.comp hc) (K := univ) (ho.comp hc)
    (fun z => hS _ z.isSolution.isField) (fun z =>
      let ⟨t, ht, hz⟩ := hall z
      (hreg t ht _ hz).1) hη hΩ hΩ' h𝒟'
  have hend (l₁ : Λ) (J : Set ℝ) (hJ : IsOpen J) (hcJ : ∀ t ∈ J, c t = l₁) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) (htJ : t ∈ J)
      (z : ((P.still l₁).problem fun _ _ => ()).SolutionSpace univ) :
      (∃ C, F.HasGap z.field C) ∧ z.field ∈ 𝒟 := by
    have h6 := (isSolution_comp_iff (hc := hc) hJ hcJ htJ).2 z.isSolution
    exact ⟨(hreg t ht _ h6).1, h𝒟 t ht _ h6⟩
  have hf := isProductEnd ho hS hc (J := Ioo 0 (1 / 4)) isOpen_Ioo (nonempty_Ioo.2 (by norm_num))
    (fun t ht => h0 t ht.2)
    (fun z => (hend l₀ _ isOpen_Iio h0 0 h2 h4 z).1) hγ hcov (V := V') (γ' := η) (i := Sum.inl)
    (fun a t ht u hu => ⟨⟨ht.2, hu⟩, hγ' a (t, u) ⟨ht.2, hu⟩⟩) hpz
    (fun z => (hend l₀ _ isOpen_Iio h0 0 h2 h4 z).2) hΩ
  have hf' := isProductEnd ho hS hc (J := Ioo (3 / 4) 1) isOpen_Ioo (nonempty_Ioo.2 (by norm_num))
    (fun t ht => h1 t ht.1)
    (fun z => (hend l₁ _ isOpen_Ioi h1 1 h3 h5 z).1) hδ hcov' (V := V') (γ' := η)
    (i := fun a => Sum.inr (Sum.inl a))
    (fun a t ht u hu => ⟨⟨ht.1, hu⟩, hδ' a (t, u) ⟨ht.1, hu⟩⟩) hpz
    (fun z => (hend l₁ _ isOpen_Ioi h1 1 h3 h5 z).2) hΩ
  refine hA.integral_eq e hpc.measurable (fun i => ?_) (fun i s hs => ?_) hC
    (isClosed_Icc.preimage hpc) (fun q hq => ?_) (fun i s hs h6 h7 => ?_) hf hf'
  · exact ((hη i).contDiffOn_parameter.of_le (by exact_mod_cast le_top)).congr fun s _ => hpz _
  · exact hΩ'.extDeriv_eq (hη i).isOpen (hη i).isSmoothFamily (fun _ _ => h𝒟' _) s hs
  · obtain ⟨i, s, hs, h6⟩ := hcov'' q hq
    exact ⟨.inr (.inr i), s, hs, h6⟩
  · exact absurd (Ioo_subset_Icc_self h6) h7

end FurtherProofs.InstantonKnot.Family
