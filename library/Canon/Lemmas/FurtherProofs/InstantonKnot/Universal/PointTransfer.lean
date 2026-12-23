/-
Points are moved from one end of a four-manifold to others.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceTransfer

/-!
# The four-form of a point on the ends of a four-manifold

A point of a closed three-manifold gives a closed four-form on the irreducible connections modulo
gauge, and all points of a component give the same form up to an exact one.  The same is true for
the points of a four-manifold.  So for two ends in one component of a four-manifold the forms of
points on their slices differ by an exact form.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.comapSlice`: connections at a point
  of a slice are connections at this point in the manifold.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isExtDeriv_pointClassForm`: a point is
  moved from one end to another.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [BoundarylessManifold I' N] [CompactSpace N] {n : ℕ}
  {T : MetricFrame I M (n + 1)} {S : MetricFrame I' N n} {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M} {t : ℝ}
  {𝒟 : Set (N → PiLp 2 fun _ : Fin n => ℍ[ℝ])}

/-- **The slices of a smooth family of one-forms** are a smooth family. -/
theorem isSmoothFamily_sliceForm (h : G.cylinder.IsIdentification F.toMetricBundle j)
    (ht : ∀ y, (t, y) ∈ j.source) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} {B : P → M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
    (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) :
    G.forms.IsSmoothFamily U (fun p => sliceForm j t (B p)) ∧
      ∀ p ∈ U, variation (fun p => sliceForm j t (B p)) p = sliceForm j t ∘ₗ variation B p := by
  obtain ⟨V, V', hV, -, htV, hNV, hj⟩ := generalized_tube_lemma (isCompact_singleton (x := t))
    (isCompact_univ (X := N)) j.open_source fun z hz => by
      rw [← Prod.mk.eta (p := z), show z.1 = t from hz.1]
      exact ht _
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV t (htV rfl)
  refine ⟨((h.isSliced Metric.isOpen_ball (convex_ball t r) ((prod_mono hrV hNV).trans hj)
    univ).isSmoothFamily hU hB).comp_param (φ := fun q => (t, q)) (by fun_prop)
      fun q hq => ⟨Metric.mem_ball_self hr, hq⟩, fun p hp => ?_⟩
  refine LinearMap.ext fun v => funext fun y => ?_
  exact congrArg (· v) ((tailForm n ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp p
    (((hB.contDiffOn (j (t, y))).contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt).fderiv

/-- **Connections at a point of a slice** are connections at this point in the manifold. -/
def PointConnection.comapSlice {y : N} {x : M} (θ : G.PointConnection 𝒟 y)
    (h : G.cylinder.IsIdentification F.toMetricBundle j) (ht : ∀ y, (t, y) ∈ j.source)
    (hx : j (t, y) = x) : F.PointConnection {A | sliceForm j t A ∈ 𝒟} x :=
  have key {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
      {B : P → M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hU : IsOpen U)
      (hB : F.forms.IsSmoothFamily U B) : ∀ p ∈ U,
        parameterForm (fun A => θ.form (sliceForm j t A) ∘ₗ sliceForm j t) B p =
          parameterForm θ.form (fun p => sliceForm j t (B p)) p := fun p hp => by
    rw [parameterForm, parameterForm, (isSmoothFamily_sliceForm h ht hU hB).2 p hp]
    rfl
  have hE {A A' : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
      (hA : EqOn A A' (range fun y => j (t, y))) : sliceForm j t A = sliceForm j t A' :=
    funext fun y => congrArg (tailForm n ℍ[ℝ]) (hA (mem_range_self y))
  { form A := θ.form (sliceForm j t A) ∘ₗ sliceForm j t
    curvature A := (θ.curvature (sliceForm j t A)).compLinearMap (sliceForm j t)
    support := range fun y => j (t, y)
    contDiffOn hU hB h𝒟 :=
      (θ.contDiffOn hU (isSmoothFamily_sliceForm h ht hU hB).1 h𝒟).congr (key hU hB)
    curvature_eq {P _ _ _ U B} hU hB h𝒟 p hp v := by
      obtain ⟨h1, h2⟩ := isSmoothFamily_sliceForm h ht hU hB
      have h3 := θ.curvature_eq hU h1 h𝒟 p hp v
      rw [h2 p hp] at h3
      refine h3.trans (localCurvature_congr ?_ (mem_univ p) _ _).symm
      rw [nhdsWithin_univ]
      exact Filter.eventually_of_mem (hU.mem_nhds hp) (key hU hB)
    form_gaugeTransform hA hA' hu hb := by
      have h1 := θ.form_gaugeTransform hA (isConnection_slice h ht hA')
        (mem_gaugeGroup_slice h ht hu) (isConnection_slice h ht hb)
      rw [← sliceForm_gaugeTransform h ht hu.1] at h1
      exact hx ▸ h1
    curvature_gaugeTransform hA hA' hu hb := by
      have h1 := θ.curvature_gaugeTransform hA (isConnection_slice h ht hA')
        (mem_gaugeGroup_slice h ht hu) fun i => isConnection_slice h ht (hb i)
      rw [← sliceForm_gaugeTransform h ht hu.1] at h1
      exact hx ▸ h1
    form_covForm hA hA' hξ hξ' := by
      have h1 := θ.form_covForm hA (isConnection_slice h ht hA') (isSmooth_slice h ht hξ)
        fun _ => hξ' _
      rw [← sliceForm_covForm h ht hξ] at h1
      exact hx ▸ h1
    curvature_eq_zero {A ξ b i} hA hA' hξ hξ' hb :=
      θ.curvature_eq_zero (i := i) hA (isConnection_slice h ht hA') (isSmooth_slice h ht hξ)
        (fun _ => hξ' _) ((congrArg _ hb).trans (sliceForm_covForm h ht hξ A))
    form_congr {A A' b b'} hA hb := by
      show θ.form (sliceForm j t A) (sliceForm j t b) =
        θ.form (sliceForm j t A') (sliceForm j t b')
      rw [hE hA, hE hb]
    curvature_congr {A A' b b'} hA hb := by
      show θ.curvature (sliceForm j t A) (fun i => sliceForm j t (b i)) =
        θ.curvature (sliceForm j t A') fun i => sliceForm j t (b' i)
      rw [hE hA, funext fun i => hE (hb i)] }

theorem PointConnection.fourForm_comapSlice {y : N} {x : M} (θ : G.PointConnection 𝒟 y)
    (h : G.cylinder.IsIdentification F.toMetricBundle j) (ht : ∀ y, (t, y) ∈ j.source)
    (hx : j (t, y) = x) :
    (θ.comapSlice h ht hx).fourForm = θ.fourForm.comap (sliceForm j t) := by
  refine funext fun A => AlternatingMap.ext fun b => ?_
  have h1 (a b : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) :
      (θ.comapSlice h ht hx).curvature A ![a, b] =
        θ.curvature (sliceForm j t A) ![sliceForm j t a, sliceForm j t b] :=
    congrArg (θ.curvature _) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  refine Eq.trans ?_ (θ.fourForm_apply (sliceForm j t A) fun i => sliceForm j t (b i)).symm
  simp only [fourForm_apply, h1]

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- The form on the slice of an end is the four-form of a point near this end, up to an exact
form. -/
private theorem Ends.exists_pointConnection [∀ k, ConnectedSpace (N k).Slice] (W : F.Ends N ε)
    {s : ℝ} (hs : 0 < s) {k : κ} {x : M} (hx : x ∈ (W.endAt k).map.target) :
    ∃ x' ∈ connectedComponent x, ∃ (θ : F.PointConnection (W.irreducibleOn {s}) x')
      (β : SectionForm M FormSpace 3) (K : Set M), IsCompact K ∧ θ.support ⊆ K ∧ β.SeesOnly K ∧
        F.IsBasic (W.irreducibleOn {s}) β ∧ F.forms.IsExtDeriv (W.irreducibleOn {s}) β
          (((N k).frame.volume.real univ)⁻¹ •
            (N k).bundle.pointClassForm.comap (sliceForm (W.endAt k).map (ε k * s)) -
              θ.fourForm) := by
  set e := W.endAt k
  set V := (N k).frame.volume.real univ
  have h := e.isIdentification
  have ht (y : (N k).Slice) : (ε k * s, y) ∈ e.map.source := by
    rw [e.mem_source_map, ← mul_assoc, W.sign_mul_self, one_mul]
    exact hs
  have hV : V ≠ 0 := (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne'
    (measure_ne_top _ _)).ne'
  have h𝒟 : W.irreducibleOn {s} ⊆
      {A | sliceForm e.map (ε k * s) A ∈ (N k).bundle.irreducibles} := fun A hA => hA k s rfl
  set y := (e.map.symm x).2
  obtain ⟨β, hβ, hβ'⟩ := exists_isExtDeriv_pointClassForm_sub (F := (N k).bundle) y
  refine ⟨e.map (ε k * s, y), ?_,
    (((N k).bundle.horizontalConnection y).comapSlice h ht rfl).mono h𝒟,
    V⁻¹ • β.comap (sliceForm e.map (ε k * s)), range fun y => e.map (ε k * s, y), ?_, Subset.rfl,
    ?_, ?_, ?_⟩
  · have hx' := e.map.map_target hx
    have h1 : IsPreconnected ((fun t => e.map (t, y)) '' {t | 0 < ε k * t}) :=
      ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ (ε k))).isPreconnected.image _
        (e.map.continuousOn.comp (by fun_prop) fun t ht => (e.mem_source_map (t, y)).2 ht)
    exact h1.subset_connectedComponent ⟨_, (e.mem_source_map _).1 hx', e.map.right_inv hx⟩
      ⟨_, (e.mem_source_map (ε k * s, y)).1 (ht y), rfl⟩
  · exact isCompact_range (e.map.continuousOn.comp_continuous (by fun_prop) ht)
  · exact (SectionForm.SeesOnly.comap_slice β _).const_smul _
  · exact ((hβ'.comap_slice h ht).mono h𝒟).const_smul _
  · have h1 := (hβ.comap (𝒟 := W.irreducibleOn {s}) fun hU hB hB' =>
      ⟨(isSmoothFamily_sliceForm h ht hU hB).1, fun p hp => h𝒟 (hB' hp),
        (isSmoothFamily_sliceForm h ht hU hB).2⟩).const_smul V⁻¹
    refine (congrArg (F.forms.IsExtDeriv _ _) ?_).mp h1
    refine (smul_sub V⁻¹ ((N k).bundle.pointClassForm.comap (sliceForm e.map (ε k * s)))
      (V • ((N k).bundle.horizontalConnection y).fourForm.comap
        (sliceForm e.map (ε k * s)))).trans ?_
    rw [inv_smul_smul₀ hV, ← PointConnection.fourForm_comapSlice _ h ht rfl]
    rfl

/-- **A point may be moved from one end of a component to another.** -/
theorem Ends.exists_isExtDeriv_pointClassForm [I.Boundaryless] [T2Space M]
    [∀ k, ConnectedSpace (N k).Slice] (W : F.Ends N ε)
    {s : ℝ} (hs : 0 < s) {k l : κ} {x y : M} (hx : x ∈ (W.endAt k).map.target)
    (hy : y ∈ (W.endAt l).map.target) (hxy : y ∈ connectedComponent x) :
    ∃ (β : SectionForm M FormSpace 3) (K : Set M), IsCompact K ∧ β.SeesOnly K ∧
      F.IsBasic (W.irreducibleOn {s}) β ∧ F.forms.IsExtDeriv (W.irreducibleOn {s}) β
        (((N k).frame.volume.real univ)⁻¹ •
          (N k).bundle.pointClassForm.comap (sliceForm (W.endAt k).map (ε k * s)) -
        ((N l).frame.volume.real univ)⁻¹ •
          (N l).bundle.pointClassForm.comap (sliceForm (W.endAt l).map (ε l * s))) := by
  obtain ⟨x', hx', θ, β, K, hK, hθ, hβ, hβ1, hβ2⟩ := W.exists_pointConnection hs hx
  obtain ⟨y', hy', θ', β', K', hK', hθ', hβ', hβ1', hβ2'⟩ := W.exists_pointConnection hs hy
  rw [← connectedComponent_eq hxy, connectedComponent_eq hx'] at hy'
  obtain ⟨θ₁, h1, K₁, hK₁, hθ₁⟩ := θ.exists_fourForm_eq hy' ⟨K, hK, hθ⟩
  refine ⟨β + PointConnection.transgression θ' θ₁ + (-1 : ℝ) • β', K ∪ K' ∪ K₁,
    (hK.union hK').union hK₁, ?_, ?_, ?_⟩
  · refine ((hβ.mono ?_).add ((PointConnection.seesOnly_transgression θ' θ₁).mono ?_)).add
      ((hβ'.mono ?_).const_smul _)
    · exact subset_union_left.trans subset_union_left
    · exact union_subset_union (hθ'.trans subset_union_right) hθ₁
    · exact subset_union_right.trans subset_union_left
  · exact (hβ1.add (PointConnection.isBasic_transgression θ' θ₁)).add (hβ1'.const_smul _)
  · have h2 := (hβ2.add (PointConnection.isExtDeriv_transgression θ' θ₁)).add (hβ2'.const_smul (-1))
    rw [h1] at h2
    convert h2 using 1
    module

end FurtherProofs.InstantonKnot.QuaternionBundle
