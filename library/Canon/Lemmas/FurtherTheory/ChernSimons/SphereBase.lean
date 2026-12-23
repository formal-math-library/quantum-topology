/-
Universal data of the trivial group over the four-sphere.
-/
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.ChernSimons.TrivialGroupData
import Canon.Lemmas.Manifold.DenseComplImage

/-!
# The four-sphere as the base of universal data

Smooth maps from a manifold of dimension at most three to the four-sphere are homotopic, so the
identity of the sphere is universal for the trivial group in the dimensions that universal data of
a level ask for. Over the sphere itself it classifies no more: the identity is not homotopic to a
constant map.

## Main results

* `FurtherTheory.SphereBase.data`: the universal data.
* `FurtherTheory.SphereBase.not_exists_homotopy`: no homotopy from the identity to a constant map.
-/

open Bundle ChernSimons ChernSimons.TrivialGroup Metric Module MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SphereBase

attribute [local instance] charts lieGroup

/-- The four-sphere. -/
abbrev FourSphere : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

section Homotopy

variable {EX HX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
  [SecondCountableTopology X] [ChartedSpace HX X] [IsManifold IX ∞ X]

/-- Two smooth maps from a manifold of dimension at most three miss one point of the sphere. -/
theorem exists_forall_ne (hX : finrank ℝ EX ≤ 3) {f g : X → FourSphere}
    (hf : ContMDiff IX (𝓡 4) ∞ f) (hg : ContMDiff IX (𝓡 4) ∞ g) :
    ∃ p, (∀ x, f x ≠ p) ∧ ∀ x, g x ≠ p := by
  have h : ContMDiff IX (𝓡 4) ∞ (Sum.elim f g) := hf.sumElim hg
  let v : FourSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) v
  have hs : IsOpen (Sum.elim f g ⁻¹' c.source) := c.open_source.preimage h.continuous
  obtain ⟨y, hy⟩ := (Manifold.dense_compl_image_of_contMDiffOn (I := IX)
    (F := EuclideanSpace ℝ (Fin 4)) hs
    (((contMDiffOn_chart (n := 1)).comp (h.of_le (by simp)).contMDiffOn fun x hx => hx))
    (by simpa using hX.trans_lt (by norm_num))).nonempty
  have hyt : y ∈ c.target := by simp [c, chartAt, ChartedSpace.chartAt]
  have key : ∀ x, Sum.elim f g x ≠ c.symm y := fun x e => hy ⟨x, by
    rw [Set.mem_preimage, e]
    exact c.map_target hyt, by
    show c (Sum.elim f g x) = y
    rw [e, c.right_inv hyt]⟩
  exact ⟨c.symm y, fun x => key (.inl x), fun x => key (.inr x)⟩

/-- So they are smoothly homotopic. -/
theorem exists_homotopy {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} Unit X}
    [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] (hQ : Q.IsSmooth IX (𝓡 0) IQ)
    (hX : finrank ℝ EX ≤ 3) {F₀ F₁ : Q.E → FourSphere} (h₀ : ContMDiff IQ (𝓡 4) ∞ F₀)
    (h₁ : ContMDiff IQ (𝓡 4) ∞ F₁) :
    ∃ K : ℝ × Q.E → FourSphere, ContMDiff (𝓘(ℝ, ℝ).prod IQ) (𝓡 4) ∞ K ∧
      (∀ q, K (0, q) = F₀ q) ∧ ∀ q, K (1, q) = F₁ q := by
  choose s hs using Q.surjective_proj
  have hsq : ∀ q, s (Q.proj q) = q := fun q => by
    obtain ⟨g, hg⟩ := Q.exists_smul_eq (hs (Q.proj q))
    rwa [Subsingleton.elim g 1, op_one, one_smul] at hg
  have hbase : ∀ {F : Q.E → FourSphere}, ContMDiff IQ (𝓡 4) ∞ F →
      ContMDiff IX (𝓡 4) ∞ (F ∘ s) := fun hF =>
    hQ.contMDiff_of_comp_proj (by simpa [Function.comp_def, hsq] using hF)
  obtain ⟨p, hp₀, hp₁⟩ := exists_forall_ne hX (hbase h₀) (hbase h₁)
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) (-p)
  have hc : ∀ {x : FourSphere}, x ≠ p → x ∈ c.source := fun hx => by
    simpa [c, chartAt, ChartedSpace.chartAt] using hx
  have hct : ∀ y, y ∈ c.target := fun y => by simp [c, chartAt, ChartedSpace.chartAt]
  have hm₀ : ∀ q, F₀ q ∈ c.source := fun q => hc (by simpa [hsq] using hp₀ (Q.proj q))
  have hm₁ : ∀ q, F₁ q ∈ c.source := fun q => hc (by simpa [hsq] using hp₁ (Q.proj q))
  have hchart : ∀ {F : Q.E → FourSphere}, ContMDiff IQ (𝓡 4) ∞ F → (∀ q, F q ∈ c.source) →
      ContMDiff IQ 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (c ∘ F) := fun hF hm =>
    (contMDiffOn_chart (n := ∞)).comp_contMDiff hF hm
  refine ⟨fun z => c.symm ((1 - z.1) • c (F₀ z.2) + z.1 • c (F₁ z.2)), ?_, fun q => ?_,
    fun q => ?_⟩
  · refine (contMDiffOn_chart_symm (n := ∞)).comp_contMDiff (M := ℝ × Q.E) ?_ fun z => hct _
    exact ((contMDiff_const.sub contMDiff_fst).smul ((hchart h₀ hm₀).comp contMDiff_snd)).add
      (contMDiff_fst.smul ((hchart h₁ hm₁).comp contMDiff_snd))
  · simp [c.left_inv (hm₀ q)]
  · simp [c.left_inv (hm₁ q)]

end Homotopy

/-- The identity of the four-sphere as universal data of the trivial group. -/
@[reducible] def data [MulAction Unit Unit] :
    UniversalData (𝓡 0) Unit (id : Unit → Unit) 0 where
  EB := EuclideanSpace ℝ (Fin 4)
  HB := EuclideanSpace ℝ (Fin 4)
  IB := 𝓡 4
  B := FourSphere
  bundle := bundle FourSphere
  EP := EuclideanSpace ℝ (Fin 4)
  HP := EuclideanSpace ℝ (Fin 4)
  IP := 𝓡 4
  isSmooth := isSmooth FourSphere (𝓡 4)
  connection := 0
  isConnection := isConnection FourSphere (𝓡 4)
  exists_connectionMap := by
    intros
    exact ⟨fun _ => (⟨EuclideanSpace.single 0 1, by simp⟩ : FourSphere), contMDiff_const,
      fun _ _ => rfl, fun _ => ContinuousLinearMap.ext fun _ =>
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  exists_homotopy := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hX _ _ _ _ _ _ Q _ _ hQ _ _ F₀ h₀ F₁ h₁
    obtain ⟨K, hK, e₀, e₁⟩ := exists_homotopy hQ hX h₀.1 h₁.1
    refine ⟨K, ⟨hK, fun g t q => ?_, fun z => ContinuousLinearMap.ext fun v =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩, e₀, e₁⟩
    rw [Subsingleton.elim g 1, op_one, one_smul, one_smul]
  form := 0
  isFormOfLevel := (TrivialGroup.data 0).isFormOfLevel
  chernWeilForm := 0
  isSmoothForm := Manifold.isSmoothForm_zero
  pullback_chernWeilForm :=
    (Manifold.pullback_zero _).trans (chernWeilForm_zero (𝓡 4) 0).symm
  cocycle := 0
  cocycle_class := by
    refine ⟨ContinuousMap.const FourSphere (), ⟨isUniversalPrincipalBundle, fun _ =>
      ⟨trivialization FourSphere, trivial, fun _ _ _ =>
        ⟨trivial, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩,
      ContinuousMap.const FourSphere (), fun _ _ => rfl, fun _ => rfl⟩, 0, rfl, ?_⟩
    convert Submodule.zero_mem _
    ext
    simp
  cochain := 0
  cochain_boundary C := by
    simp [Manifold.chainIntegral_zero]

/-- There is no homotopy from the identity of the sphere to a constant map. -/
theorem not_exists_homotopy (p : FourSphere) :
    ¬ ∃ K : ℝ × FourSphere → FourSphere, Continuous K ∧ (∀ q, K (0, q) = q) ∧
      ∀ q, K (1, q) = p := by
  rintro ⟨K, hK, h₀, h₁⟩
  exact Brouwer.not_nullhomotopic_id_sphere ⟨p, ⟨⟨⟨fun z => K (z.1, z.2), by fun_prop⟩,
    fun q => by simp [h₀], fun q => by simp [h₁]⟩⟩⟩

end FurtherTheory.SphereBase
