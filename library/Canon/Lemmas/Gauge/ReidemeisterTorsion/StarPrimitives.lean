/-
The de Rham comparison for the trivial connection on a triangulation with primitives on stars.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CechFamilies
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# The comparison of forms and cochains is an isomorphism on cohomology

Let `T` be a triangulation of a manifold such that every closed form of positive degree on the
open star of a face, with values in the Lie algebra, has a primitive there.  For the trivial
connection and a system of frames on `T` the correspondence
`Gauge.IsReidemeisterTorsion.IsDeRhamCocycle` then gives every closed form a cocycle, sends
exact forms to coboundaries, and conversely: only exact forms go to coboundaries, and every
cocycle is reached.  The proof is the chase through the double complex of forms on the open
stars, whose rows are exact by partitions of unity.

## Main definitions

* `Gauge.IsReidemeisterTorsion.HasStarPrimitives I G T`: primitives exist on the open stars.
* `Gauge.IsReidemeisterTorsion.frameForm e c`: the functions with the coordinates `c` in the
  frames `e`.
* `Gauge.IsReidemeisterTorsion.frameCoboundary g c`: the coboundary of a cochain.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set

set_option maxSynthPendingDepth 3

namespace IsReidemeisterTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

variable (I G) in
/-- Every closed form of positive degree with values in the Lie algebra on the open star of a
face of the triangulation is the exterior derivative of such a form on that open star. -/
def HasStarPrimitives (T : TriangulationB M) : Prop :=
  ∀ (p : ℕ), ∀ s ∈ faces T, ∀ η : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸,
    IsLieForm G (openStarB T s) η → (∀ x ∈ openStarB T s, Manifold.extDeriv I η x = 0) →
      ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
        IsLieForm G (openStarB T s) θ ∧ ∀ x ∈ openStarB T s, Manifold.extDeriv I θ x = η x

/-- The function on the open star of a set of vertices with the coordinates `c` in the frames,
as a form of degree zero. -/
noncomputable def frameForm (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸)
    (c : Finset (Fin T.numVertices) → Fin r → ℝ) (s : Finset (Fin T.numVertices)) :
    (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0)
    (∑ j, c s j • e s j x)

/-- The coboundary of a cochain given on all sets of vertices, in the frames. -/
noncomputable def frameCoboundary {N : ℕ}
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (c : Finset (Fin N) → Fin r → ℝ) (t : Finset (Fin N)) (i : Fin r) : ℝ :=
  ∑ v ∈ t, (-1) ^ (t.filter (· < v)).card * ∑ j, g (t.erase v) t i j * c (t.erase v) j

/-- A coefficient combination of frames at a point of the open star determines the
coefficients. -/
theorem IsFrameSystem.eq_zero_of_sum_eq_zero {A : Connection I M G}
    (hFS : IsFrameSystem A B T e g)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) {x : M} (hx : x ∈ openStarB T s)
    {a : Fin r → ℝ} (h : ∑ j, a j • e s j x = 0) : a = 0 := by
  funext i
  have h1 := bilin_sum_smul ((hFS.1 s hs).2.2 x hx) a i
  rw [h, map_zero] at h1
  exact h1.symm

/-- For the trivial connection the functions with constant coordinates in the frames are smooth
forms with values in the Lie algebra, and closed. -/
theorem IsFrameSystem.isLieForm_frameForm (hFS : IsFrameSystem (Connection.trivial I M G) B T e g)
    (c : Finset (Fin T.numVertices) → Fin r → ℝ) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ faces T) :
    IsLieForm (I := I) G (openStarB T s) (frameForm e c s) ∧
      ∀ x ∈ openStarB T s, Manifold.extDeriv I (frameForm e c s) x = 0 := by
  have hmem : (∑ j, c s j • e s j) ∈
      parallelSections (Connection.trivial I M G) (openStarB T s) := by
    rw [← (hFS.1 s hs).2.1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hval : ∀ y, (∑ j, c s j • e s j) y = ∑ j, c s j • e s j y := fun y => by
    simp [Finset.sum_apply]
  have hconst : ∀ x ∈ openStarB T s, ∀ᶠ y in 𝓝 x, frameForm (I := I) e c s y =
      (fun y : M => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0)
        (∑ j, c s j • e s j x)) y := by
    intro x hx
    filter_upwards [eventually_eq_of_mem_parallelSections_trivial (isOpen_openStar T s) hmem hx]
      with y hy
    rw [hval, hval] at hy
    simp only [frameForm, hy]
  refine ⟨fun x hx => ⟨?_, fun v => ?_⟩, fun x hx => ?_⟩
  · have h1 := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := I) x
      (mem_extChartAt_target x) (by rw [extChartAt_to_inv]; exact hconst x hx)
    refine ((Manifold.isSmoothForm_constOfIsEmpty_const (I := I) (M := M)
      (∑ j, c s j • e s j x)).contDiffWithinAt x).congr_of_eventuallyEq h1
        (h1.self_of_nhdsWithin (Set.mem_range_self _))
  · show (∑ j, c s j • e s j x) ∈ Submodule.span ℝ (lieAlgebra G)
    rw [← hval x]
    exact ((hmem x).2 hx).1
  · rw [Manifold.extDeriv_congr_of_eventuallyEq (hconst x hx),
      Manifold.extDeriv_constOfIsEmpty_const]
    rfl

/-- A closed function with values in the Lie algebra on the open star of a face has constant
coordinates in the frames. -/
theorem IsFrameSystem.exists_eq_frameForm (hFS : IsFrameSystem (Connection.trivial I M G) B T e g)
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸} {n : ℕ}
    (hη : IsStarFamily G T (n + 1) η)
    (hd : ∀ s, s.card = n + 1 → ∀ x ∈ openStarB T s, Manifold.extDeriv I (η s) x = 0) :
    ∃ c : Finset (Fin T.numVertices) → Fin r → ℝ, ∀ s ∈ faces T, s.card = n + 1 →
      ∀ x ∈ openStarB T s, η s x 0 = ∑ j, c s j • e s j x := by
  classical
  have key : ∀ s : Finset (Fin T.numVertices), ∃ a : Fin r → ℝ, s ∈ faces T → s.card = n + 1 →
      ∀ x ∈ openStarB T s, η s x 0 = ∑ j, a j • e s j x := by
    intro s
    by_cases h : s ∈ faces T ∧ s.card = n + 1
    · obtain ⟨hs, hc⟩ := h
      set f : M → 𝔸 := fun x => η s x 0 with hf
      have hmem : (openStarB T s).indicator f ∈ parallelSections (Connection.trivial I M G)
          (openStarB T s) := by
        intro x
        refine ⟨fun hx => Set.indicator_of_notMem hx f, fun hx => ?_⟩
        have hev : (openStarB T s).indicator f =ᶠ[𝓝 x] f := by
          filter_upwards [(isOpen_openStar T s).mem_nhds hx] with y hy using
            Set.indicator_of_mem hy f
        obtain ⟨h1, h2⟩ := hη s hc x hx
        have hform : η s = fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
            (TangentSpace I y) (Fin 0) (f y) := by
          funext y
          ext v
          rw [Subsingleton.elim v 0]
          rfl
        have hchart : DifferentiableWithinAt ℝ (fun z => f ((extChartAt I x).symm z))
            (range I) (extChartAt I x x) := by
          rw [hform, Manifold.formInChart_constOfIsEmpty] at h1
          have h3 := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E 𝔸
            (Fin 0)).symm.toContinuousLinearEquiv.differentiable.differentiableAt
              ).comp_differentiableWithinAt _ (h1.differentiableWithinAt (by simp))
          exact h3.congr (fun z _ => by simp) (by simp)
        have hmd : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x := by
          refine (mdifferentiableAt_iff _ _).2 ⟨?_, by
            simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using hchart⟩
          have hc1 : Filter.Tendsto (extChartAt I x) (𝓝 x)
              (𝓝[range I] (extChartAt I x x)) :=
            tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt x).tendsto,
              Filter.Eventually.of_forall fun y => Set.mem_range_self _⟩
          have hc2 := hchart.continuousWithinAt.tendsto.comp hc1
          rw [extChartAt_to_inv] at hc2
          refine hc2.congr' ?_
          filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
          simp only [Function.comp_apply, (extChartAt I x).left_inv hy]
        rw [Set.indicator_of_mem hx f]
        refine ⟨h2 0, hmd.congr_of_eventuallyEq hev, fun v => ?_⟩
        have hzero : NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) = 0 := by
          have h3 := hd s hc x hx
          rw [hform] at h3
          have h4 := Manifold.extDeriv_constOfIsEmpty_apply (I := I) f x hmd v
          rw [h3] at h4
          exact h4.symm
        have hAx : (Connection.trivial I M G) x = 0 := rfl
        have h5 := congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v)
          (hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, 𝔸)))
        rw [hAx]
        simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
        exact h5.trans hzero
      rw [← (hFS.1 s hs).2.1] at hmem
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
      refine ⟨a, fun _ _ x hx => ?_⟩
      have h5 := congrFun ha x
      rw [Finset.sum_apply, Set.indicator_of_mem hx f] at h5
      exact h5.symm.trans (by simp)
    · exact ⟨0, fun hs hc => absurd ⟨hs, hc⟩ h⟩
  choose c hc using key
  exact ⟨c, hc⟩

/-- The alternating sum of the functions with the coordinates `c` is the function with the
coordinates of the coboundary of `c`, on the open star of a face. -/
theorem IsFrameSystem.cechSum_frameForm {A : Connection I M G} (hFS : IsFrameSystem A B T e g)
    (c : Finset (Fin T.numVertices) → Fin r → ℝ) {t : Finset (Fin T.numVertices)}
    (ht : t ∈ faces T) (h2 : 2 ≤ t.card) {x : M} (hx : x ∈ openStarB T t) :
    cechSum (frameForm (I := I) e c) t x = frameForm (I := I) e (frameCoboundary g c) t x := by
  ext w
  rw [Subsingleton.elim w 0]
  simp only [cechSum, Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, frameForm, ContinuousAlternatingMap.constOfIsEmpty_apply,
    frameCoboundary, Finset.sum_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hne : (t.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
  have hsub := Finset.erase_subset v t
  have hface : t.erase v ∈ faces T :=
    mem_faces_of_mem_openStarB hne (openStar_anti T hsub hx)
  simp only [hFS.2 _ hface t ht hsub x hx, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (g (t.erase v) t i j)]

/-- The correspondence depends on the forms only on the open stars, and on the cochain only at
the faces of its degree. -/
theorem IsDeRhamCocycle.congr {A : Connection I M G} {p q : ℕ}
    {η η' : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c c' : Finset (Fin T.numVertices) → Fin r → ℝ} (h : IsDeRhamCocycle A T e p q η c)
    (hη : ∀ s, s.card = q + 1 → ∀ x ∈ openStarB T s, η s x = η' s x)
    (hc : ∀ s ∈ faces T, s.card = p + q + 1 → c s = c' s) :
    IsDeRhamCocycle A T e p q η' c' := by
  induction p generalizing q c c' with
  | zero =>
    intro s hs hq x hx
    rw [← hη s hq x hx, ← hc s hs (by omega)]
    exact h s hs hq x hx
  | succ p ih =>
    obtain ⟨θ, hθ, hrel⟩ := h
    refine ⟨θ, fun s hs hq x hx => ?_, ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hθ s hs hq x hx
      exact ⟨a1, a2, a3.trans (hη s hq x hx)⟩
    · exact ih hrel (fun s _ x _ => rfl) fun s hs hq => hc s hs (by omega)

/-- For the trivial connection the primitives in the correspondence are a family of forms on the
open stars. -/
theorem exists_star_primitive {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ}
      (h : IsDeRhamCocycle (Connection.trivial I M G) T e (p + 1) q η c) :
    ∃ θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      IsStarFamily G T (q + 1) θ ∧
      (∀ s, s.card = q + 1 → ∀ x ∈ openStarB T s, Manifold.extDeriv I (θ s) x = η s x) ∧
      IsDeRhamCocycle (Connection.trivial I M G) T e p (q + 1) (cechSum θ) c := by
  obtain ⟨θ, hθ, hrel⟩ := h
  have hface : ∀ s : Finset (Fin T.numVertices), s.card = q + 1 → ∀ x ∈ openStarB T s,
      s ∈ faces T := fun s hs x hx =>
    mem_faces_of_mem_openStarB (Finset.card_pos.1 (by omega)) hx
  refine ⟨θ, fun s hs x hx => ?_, fun s hs x hx => ?_, hrel⟩
  · exact ⟨(hθ s (hface s hs x hx) hs x hx).1, (hθ s (hface s hs x hx) hs x hx).2.1⟩
  · have h1 := (hθ s (hface s hs x hx) hs x hx).2.2
    rwa [Connection.covariantExtDeriv_trivial] at h1

/-- Primitives on the open stars put a form into the correspondence. -/
theorem isDeRhamCocycle_of_star_primitive {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} (hθ : IsStarFamily G T (q + 1) θ)
    (hd : ∀ s, s.card = q + 1 → ∀ x ∈ openStarB T s, Manifold.extDeriv I (θ s) x = η s x)
    (h : IsDeRhamCocycle (Connection.trivial I M G) T e p (q + 1) (cechSum θ) c) :
    IsDeRhamCocycle (Connection.trivial I M G) T e (p + 1) q η c :=
  ⟨θ, fun s _ hs x hx => ⟨(hθ s hs x hx).1, (hθ s hs x hx).2, by
    rw [Connection.covariantExtDeriv_trivial]; exact hd s hs x hx⟩, h⟩

/-- The alternating sums of primitives of a family with vanishing alternating sums are closed. -/
theorem IsStarFamily.extDeriv_cechSum_eq_zero {p n : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (hθ : IsStarFamily G T n θ)
    (hd : ∀ s, s.card = n → ∀ x ∈ openStarB T s, Manifold.extDeriv I (θ s) x = η s x)
    (hη : ∀ s, s.card = n + 1 → ∀ x ∈ openStarB T s,
      IsReidemeisterTorsion.cechSum η s x = 0)
    {s : Finset (Fin T.numVertices)} (hs : s.card = n + 1) {x : M} (hx : x ∈ openStarB T s) :
    Manifold.extDeriv I (IsReidemeisterTorsion.cechSum θ s) x = 0 := by
  rw [hθ.extDeriv_cechSum hs hx, ← hη s hs x hx, cechSum_apply]
  exact cechSum_congr fun v hv => hd _ (by rw [Finset.card_erase_of_mem hv, hs]; rfl) x
    (openStar_anti T (Finset.erase_subset v s) hx)

omit [IsManifold I ∞ M] in
/-- The alternating sums of the alternating sums of a family vanish. -/
theorem cechSum_cechSum_apply {p : ℕ}
    (θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸)
    (s : Finset (Fin T.numVertices)) (x : M) : cechSum (cechSum θ) s x = 0 := by
  rw [cechSum_cechSum]
  rfl

/-- Primitives of a family of closed forms on the open stars. -/
theorem HasStarPrimitives.exists_family (hT : HasStarPrimitives I G T) {p n : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    (hη : IsStarFamily G T (n + 1) η)
    (hd : ∀ s, s.card = n + 1 → ∀ x ∈ openStarB T s, Manifold.extDeriv I (η s) x = 0) :
    ∃ θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      IsStarFamily G T (n + 1) θ ∧
      ∀ s, s.card = n + 1 → ∀ x ∈ openStarB T s, Manifold.extDeriv I (θ s) x = η s x := by
  have key : ∀ s : Finset (Fin T.numVertices), ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      s.card = n + 1 → IsLieForm G (openStarB T s) θ ∧
        ∀ x ∈ openStarB T s, Manifold.extDeriv I θ x = η s x := by
    intro s
    by_cases h : s.card = n + 1 ∧ s ∈ faces T
    · obtain ⟨θ, h1, h2⟩ := hT p s h.2 (η s) (hη s h.1) (hd s h.1)
      exact ⟨θ, fun _ => ⟨h1, h2⟩⟩
    · refine ⟨0, fun hc => ?_⟩
      have hempty : ∀ x, x ∉ openStarB T s := fun x hx =>
        h ⟨hc, mem_faces_of_mem_openStarB (Finset.card_pos.1 (by omega)) hx⟩
      exact ⟨fun x hx => absurd hx (hempty x), fun x hx => absurd hx (hempty x)⟩
  choose θ hθ using key
  exact ⟨θ, fun s hs => (hθ s hs).1, fun s hs => (hθ s hs).2⟩

/-- **Existence.**  A family of closed forms with vanishing alternating sums corresponds to a
cochain. -/
theorem exists_isDeRhamCocycle (hFS : IsFrameSystem (Connection.trivial I M G) B T e g)
    (hT : HasStarPrimitives I G T) {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (hη : IsStarFamily G T (q + 1) η)
    (hd : ∀ s, s.card = q + 1 → ∀ x ∈ openStarB T s, Manifold.extDeriv I (η s) x = 0)
    (h0 : ∀ s, s.card = q + 2 → ∀ x ∈ openStarB T s, cechSum η s x = 0) :
    ∃ c, IsDeRhamCocycle (Connection.trivial I M G) T e p q η c := by
  induction p generalizing q with
  | zero => exact hFS.exists_eq_frameForm hη hd
  | succ p ih =>
    obtain ⟨θ, hθ, hθd⟩ := hT.exists_family hη hd
    obtain ⟨c, hc⟩ := ih hθ.cechSum (fun s hs x hx => hθ.extDeriv_cechSum_eq_zero hθd h0 hs hx)
      fun s _ x _ => cechSum_cechSum_apply θ s x
    exact ⟨c, isDeRhamCocycle_of_star_primitive hθ hθd hc⟩

/-- **Cocycles.**  The cochain of a family with vanishing alternating sums is a cocycle. -/
theorem frameCoboundary_eq_zero (hFS : IsFrameSystem (Connection.trivial I M G) B T e g) {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ}
    (h0 : ∀ s, s.card = q + 2 → ∀ x ∈ openStarB T s, cechSum η s x = 0)
    (hc : IsDeRhamCocycle (Connection.trivial I M G) T e p q η c) :
    ∀ t ∈ faces T, t.card = p + q + 2 → frameCoboundary g c t = 0 := by
  induction p generalizing q with
  | zero =>
    intro t ht htc
    obtain ⟨x, hx⟩ := openStar_nonempty T ht
    refine hFS.eq_zero_of_sum_eq_zero ht hx ?_
    have h1 := hFS.cechSum_frameForm c ht (by omega) hx
    have h2 : cechSum (frameForm (I := I) e c) t x = cechSum η t x := by
      rw [cechSum_apply, cechSum_apply]
      refine cechSum_congr fun v hv => ?_
      have hcard : (t.erase v).card = q + 1 := by
        rw [Finset.card_erase_of_mem hv]; omega
      have hxv := openStar_anti T (Finset.erase_subset v t) hx
      ext w
      rw [Subsingleton.elim w 0]
      exact (hc _ (mem_faces_of_mem_openStarB (Finset.card_pos.1 (by omega)) hxv) hcard x hxv).symm
    rw [h2, h0 t (by omega) x hx] at h1
    have h3 := congrArg (fun F : TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 => F 0) h1.symm
    exact h3
  | succ p ih =>
    obtain ⟨θ, hθ, hθd, hrel⟩ := exists_star_primitive hc
    intro t ht htc
    exact ih (fun s _ x _ => cechSum_cechSum_apply θ s x) hrel t ht (by omega)

/-- **Exact families give coboundaries.**  If the forms are the alternating sums of closed forms
on the stars of the sets with one vertex less, the cochain is a coboundary. -/
theorem exists_eq_frameCoboundary (hFS : IsFrameSystem (Connection.trivial I M G) B T e g)
    (hT : HasStarPrimitives I G T) {p m : ℕ}
    {η β : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} (hβ : IsStarFamily G T (m + 1) β)
    (hd : ∀ s, s.card = m + 1 → ∀ x ∈ openStarB T s, Manifold.extDeriv I (β s) x = 0)
    (heq : ∀ s, s.card = m + 2 → ∀ x ∈ openStarB T s, η s x = cechSum β s x)
    (hc : IsDeRhamCocycle (Connection.trivial I M G) T e p (m + 1) η c) :
    ∃ b, ∀ t ∈ faces T, t.card = p + m + 2 → c t = frameCoboundary g b t := by
  induction p generalizing m with
  | zero =>
    obtain ⟨b, hb⟩ := hFS.exists_eq_frameForm hβ hd
    refine ⟨b, fun t ht htc => ?_⟩
    obtain ⟨x, hx⟩ := openStar_nonempty T ht
    have htc' : t.card = m + 2 := by omega
    refine sub_eq_zero.1 (hFS.eq_zero_of_sum_eq_zero ht hx ?_)
    have h1 : cechSum (frameForm (I := I) e b) t x = cechSum β t x := by
      rw [cechSum_apply, cechSum_apply]
      refine cechSum_congr fun v hv => ?_
      have hcard : (t.erase v).card = m + 1 := by
        rw [Finset.card_erase_of_mem hv]; omega
      have hxv := openStar_anti T (Finset.erase_subset v t) hx
      ext w
      rw [Subsingleton.elim w 0]
      exact (hb _ (mem_faces_of_mem_openStarB (Finset.card_pos.1 (by omega)) hxv) hcard x hxv).symm
    rw [hFS.cechSum_frameForm b ht (by omega) hx, ← heq t htc' x hx] at h1
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← hc t ht htc' x hx]
    exact (congrArg (fun F : TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 => F 0) h1).symm
  | succ p ih =>
    obtain ⟨γ, hγ, hγd⟩ := hT.exists_family hβ hd
    obtain ⟨θ, hθ, hθd, hrel⟩ := exists_star_primitive hc
    set β' : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸 :=
      fun s => θ s - cechSum γ s with hβ'
    have hβ'fam : IsStarFamily G T (m + 2) β' := fun s hs => (hθ s hs).sub (hγ.cechSum s hs)
    obtain ⟨b, hb⟩ := ih (m := m + 1) hβ'fam (fun s hs x hx => by
      rw [hβ', IsLieForm.extDeriv_sub (hθ s hs) (hγ.cechSum s hs) hx, hθd s hs x hx,
        hγ.extDeriv_cechSum hs hx, heq s hs x hx, cechSum_apply, sub_eq_zero]
      exact (cechSum_congr fun v hv => hγd _ (by rw [Finset.card_erase_of_mem hv, hs]; rfl) x
        (openStar_anti T (Finset.erase_subset v s) hx)).symm)
      (fun s _ x _ => by rw [hβ', cechSum_sub, cechSum_cechSum, sub_zero]) hrel
    exact ⟨b, fun t ht htc => hb t ht (by omega)⟩

/-- **Coboundaries come from exact families.**  A family whose alternating sums vanish and whose
cochain is a coboundary is the alternating sum of closed forms. -/
theorem exists_cechSum_eq_of_frameCoboundary [FiniteDimensional ℝ E] [T2Space M]
    [FiniteDimensional ℝ 𝔸] (hFS : IsFrameSystem (Connection.trivial I M G) B T e g) {p m : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c b : Finset (Fin T.numVertices) → Fin r → ℝ}
    (h0 : ∀ s, s.card = m + 3 → ∀ x ∈ openStarB T s, cechSum η s x = 0)
    (hc : IsDeRhamCocycle (Connection.trivial I M G) T e p (m + 1) η c)
    (hb : ∀ t ∈ faces T, t.card = p + m + 2 → c t = frameCoboundary g b t) :
    ∃ β : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      IsStarFamily G T (m + 1) β ∧
      (∀ s, s.card = m + 1 → ∀ x ∈ openStarB T s, Manifold.extDeriv I (β s) x = 0) ∧
      ∀ s, s.card = m + 2 → ∀ x ∈ openStarB T s, cechSum β s x = η s x := by
  induction p generalizing m with
  | zero =>
    have hface : ∀ s : Finset (Fin T.numVertices), s.card = m + 1 → ∀ x ∈ openStarB T s,
        s ∈ faces T := fun s hs x hx =>
      mem_faces_of_mem_openStarB (Finset.card_pos.1 (by omega)) hx
    refine ⟨frameForm e b, fun s hs x hx => (hFS.isLieForm_frameForm b (hface s hs x hx)).1 x hx,
      fun s hs x hx => (hFS.isLieForm_frameForm b (hface s hs x hx)).2 x hx, fun s hs x hx => ?_⟩
    have hsf := mem_faces_of_mem_openStarB (Finset.card_pos.1 (by omega : 0 < s.card)) hx
    rw [hFS.cechSum_frameForm b hsf (by omega) hx]
    ext w
    rw [Subsingleton.elim w 0, hc s hsf (by omega) x hx, hb s hsf (by omega)]
    rfl
  | succ p ih =>
    obtain ⟨θ, hθ, hθd, hrel⟩ := exists_star_primitive hc
    obtain ⟨β', hβ', hβ'd, hβ'eq⟩ := ih (m := m + 1)
      (fun s _ x _ => cechSum_cechSum_apply θ s x) hrel fun t ht htc => hb t ht (by omega)
    set ζ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸 :=
      fun s => θ s - β' s with hζ
    have hζfam : IsStarFamily G T (m + 2) ζ := fun s hs => (hθ s hs).sub (hβ' s hs)
    obtain ⟨γ, hγ, hγeq⟩ := hζfam.exists_cechSum_eq fun s hs x hx => by
      rw [hζ, cechSum_sub, Pi.sub_apply, hβ'eq s hs x hx, sub_self]
    refine ⟨fun s => Manifold.extDeriv I (γ s), hγ.extDeriv,
      fun s hs x hx => Manifold.extDeriv_extDeriv_apply (isOpen_openStar T s)
        (fun y hy => (hγ s hs y hy).1) hx, fun s hs x hx => ?_⟩
    rw [cechSum_apply, ← hγ.extDeriv_cechSum hs hx,
      Manifold.extDeriv_congr_of_eqOn (isOpen_openStar T s) (hγeq s hs) hx, hζ,
      IsLieForm.extDeriv_sub (hθ s hs) (hβ' s hs) hx, hθd s hs x hx, hβ'd s hs x hx, sub_zero]

/-- **Every cocycle is reached.** -/
theorem exists_family_of_cocycle [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ 𝔸]
    (hFS : IsFrameSystem (Connection.trivial I M G) B T e g) {p q : ℕ}
      {c : Finset (Fin T.numVertices) → Fin r → ℝ}
    (hc : ∀ t ∈ faces T, t.card = p + q + 2 → frameCoboundary g c t = 0) :
    ∃ η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      IsStarFamily G T (q + 1) η ∧
      (∀ s, s.card = q + 1 → ∀ x ∈ openStarB T s, Manifold.extDeriv I (η s) x = 0) ∧
      (∀ s, s.card = q + 2 → ∀ x ∈ openStarB T s, cechSum η s x = 0) ∧
      IsDeRhamCocycle (Connection.trivial I M G) T e p q η c := by
  induction p generalizing q with
  | zero =>
    have hface : ∀ s : Finset (Fin T.numVertices), s.card = q + 1 → ∀ x ∈ openStarB T s,
        s ∈ faces T := fun s hs x hx =>
      mem_faces_of_mem_openStarB (Finset.card_pos.1 (by omega)) hx
    refine ⟨frameForm e c, fun s hs x hx => (hFS.isLieForm_frameForm c (hface s hs x hx)).1 x hx,
      fun s hs x hx => (hFS.isLieForm_frameForm c (hface s hs x hx)).2 x hx, fun s hs x hx => ?_,
      fun s _ _ x _ => rfl⟩
    have hsf := mem_faces_of_mem_openStarB (Finset.card_pos.1 (by omega : 0 < s.card)) hx
    rw [hFS.cechSum_frameForm c hsf (by omega) hx]
    ext w
    simp [frameForm, hc s hsf (by omega)]
  | succ p ih =>
    obtain ⟨η', hη', hη'd, hη'0, hrel⟩ := ih (q := q + 1) fun t ht htc => hc t ht (by omega)
    obtain ⟨θ, hθ, hθeq⟩ := hη'.exists_cechSum_eq hη'0
    refine ⟨fun s => Manifold.extDeriv I (θ s), hθ.extDeriv,
      fun s hs x hx => Manifold.extDeriv_extDeriv_apply (isOpen_openStar T s)
        (fun y hy => (hθ s hs y hy).1) hx, fun s hs x hx => ?_, ?_⟩
    · rw [cechSum_apply, ← hθ.extDeriv_cechSum hs hx,
        Manifold.extDeriv_congr_of_eqOn (isOpen_openStar T s) (hθeq s hs) hx, hη'd s hs x hx]
    · exact isDeRhamCocycle_of_star_primitive hθ (fun _ _ _ _ => rfl)
        (hrel.congr (fun s hs x hx => (hθeq s hs x hx).symm) fun _ _ _ => rfl)

end IsReidemeisterTorsion

end Gauge
