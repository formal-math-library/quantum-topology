/-
The de Rham comparison for a flat connection on a triangulation with nested neighbourhoods.
-/
import Canon.Lemmas.Gauge.TorsionExistence.StarFrames

/-!
# The de Rham comparison for a flat connection

Let a connection with local parallel frames have a system of frames on a triangulation.  The
chase through the forms on the open stars compares its covariant derivative complex with the
cochain complex of the triangulation.  Exactness of the rows needs partitions of unity only.
Primitives are needed to send a closed form to a cochain, and there they may lose room: it is
enough to have a decreasing sequence of neighbourhoods of the open stars in which a closed form
has a primitive on the next neighbourhood, for as many steps as the degree of the form.

## Main definitions and results

* `Gauge.IsReidemeisterTorsion.HasNestedPrimitives A T W K`: such a sequence of neighbourhoods,
  with primitives for `K` steps.
* `Gauge.IsReidemeisterTorsion.exists_isDeRhamCocycle_of_nested`: closed forms give cochains.
* `Gauge.IsReidemeisterTorsion.exists_covariantExtDeriv_eq_of_frameCoboundary`: a closed form
  whose cochain is a coboundary is exact.
* `Gauge.IsReidemeisterTorsion.exists_eq_frameCoboundary_of_cocycle_one`: when the first
  cohomology of forms vanishes every cocycle of degree one is a coboundary.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {U : Set M} {p n : ℕ}

/-- The covariant derivative at a point of an open set depends only on the form on the set. -/
theorem covariantExtDeriv_congr_of_eqOn (hU : IsOpen U)
    {η η' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} (h : ∀ y ∈ U, η y = η' y) {x : M}
    (hx : x ∈ U) : A.covariantExtDeriv η x = A.covariantExtDeriv η' x := by
  show Manifold.extDeriv I η x + _ = Manifold.extDeriv I η' x + _
  rw [Manifold.extDeriv_congr_of_eqOn hU h hx]
  congr 1
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.wedgeOne_apply, Manifold.wedgeOne_apply, h x hx]

/-- The covariant derivative at a point of a difference. -/
theorem covariantExtDeriv_sub_apply {θ θ' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : IsLieForm G U θ) (h' : IsLieForm G U θ') {x : M} (hx : x ∈ U) :
    A.covariantExtDeriv (θ - θ') x = A.covariantExtDeriv θ x - A.covariantExtDeriv θ' x := by
  rw [sub_eq_add_neg θ, ← neg_one_smul ℝ θ',
    A.covariantExtDeriv_add_apply ((h x hx).1.differentiableWithinAt (by simp))
      (((h'.smul (-1)) x hx).1.differentiableWithinAt (by simp)), A.covariantExtDeriv_smul_apply,
    neg_one_smul, sub_eq_add_neg]

/-- The covariant derivative at a point of a finite linear combination. -/
theorem covariantExtDeriv_sum_smul_apply {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    {f : ι → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} (h : ∀ i ∈ t, IsLieForm G U (f i))
    {x : M} (hx : x ∈ U) :
    A.covariantExtDeriv (∑ i ∈ t, c i • f i) x = ∑ i ∈ t, c i • A.covariantExtDeriv (f i) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using A.covariantExtDeriv_smul_apply 0
      (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) x
  | insert i t hi ih =>
    have h1 := (h i (Finset.mem_insert_self i t)).smul (c i)
    have h2 : IsLieForm G U (∑ j ∈ t, c j • f j) :=
      isLieForm_sum t fun j hj => (h j (Finset.mem_insert_of_mem hj)).smul _
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      A.covariantExtDeriv_add_apply ((h1 x hx).1.differentiableWithinAt (by simp))
        ((h2 x hx).1.differentiableWithinAt (by simp)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj), A.covariantExtDeriv_smul_apply]

namespace IsReidemeisterTorsion

variable {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

variable (A T) in
/-- The sets `W j s` are a decreasing sequence of open neighbourhoods of the open stars, monotone
in the set of vertices, such that for `j < K` a form of positive degree on `W j s` that the
covariant derivative annihilates is a covariant derivative on `W (j + 1) s`. -/
structure HasNestedPrimitives (W : ℕ → Finset (Fin T.numVertices) → Set M) (K : ℕ) : Prop where
  /-- The sets are open. -/
  isOpen : ∀ j s, IsOpen (W j s)
  /-- They contain the open stars. -/
  openStar_subset : ∀ j s, openStarB T s ⊆ W j s
  /-- More vertices give a smaller set. -/
  anti : ∀ j s t, s ⊆ t → W j t ⊆ W j s
  /-- The sequence decreases. -/
  succ_subset : ∀ j s, W (j + 1) s ⊆ W j s
  /-- Primitives exist with loss of one step. -/
  exists_primitive : ∀ (p j : ℕ), j < K → ∀ s ∈ faces T,
    ∀ η : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸, IsLieForm G (W j s) η →
      (∀ x ∈ W j s, A.covariantExtDeriv η x = 0) →
        ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
          IsLieForm G (W (j + 1) s) θ ∧ ∀ x ∈ W (j + 1) s, A.covariantExtDeriv θ x = η x

/-- The covariant derivative commutes with the alternating sum. -/
theorem covariantExtDeriv_cechSum
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {s : Finset (Fin T.numVertices)} (h : ∀ v ∈ s, IsLieForm G U (θ (s.erase v))) {x : M}
    (hx : x ∈ U) :
    A.covariantExtDeriv (cechSum θ s) x =
      cechSum (fun t => A.covariantExtDeriv (θ t) x) s :=
  covariantExtDeriv_sum_smul_apply _ _ h hx

/-- On the open star of a set of `n + 1` vertices the covariant derivative commutes with the
alternating sum of a family. -/
theorem IsStarFamily.covariantExtDeriv_cechSum
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : IsStarFamily G T n θ) {s : Finset (Fin T.numVertices)} (hs : s.card = n + 1) {x : M}
    (hx : x ∈ openStarB T s) :
    A.covariantExtDeriv (IsReidemeisterTorsion.cechSum θ s) x =
      IsReidemeisterTorsion.cechSum (fun t => A.covariantExtDeriv (θ t) x) s :=
  IsReidemeisterTorsion.covariantExtDeriv_cechSum (fun v hv => (h _
    (by rw [Finset.card_erase_of_mem hv, hs]; rfl)).mono
    (openStar_anti T (Finset.erase_subset v s))) hx

/-- A set of `n + 1` vertices whose open star has a point is a face. -/
theorem mem_faces_of_card {s : Finset (Fin T.numVertices)} (hs : s.card = n + 1) {x : M}
    (hx : x ∈ openStarB T s) : s ∈ faces T :=
  mem_faces_of_mem_openStarB (Finset.card_pos.1 (by omega)) hx

/-- The primitives in the correspondence are a family of forms on the open stars. -/
theorem exists_star_primitive_covariant {q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} (h : IsDeRhamCocycle A T e (p + 1) q η c) :
    ∃ θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      IsStarFamily G T (q + 1) θ ∧
      (∀ s, s.card = q + 1 → ∀ x ∈ openStarB T s, A.covariantExtDeriv (θ s) x = η s x) ∧
      IsDeRhamCocycle A T e p (q + 1) (cechSum θ) c := by
  obtain ⟨θ, hθ, hrel⟩ := h
  exact ⟨θ, fun s hs x hx => ⟨(hθ s (mem_faces_of_card hs hx) hs x hx).1,
      (hθ s (mem_faces_of_card hs hx) hs x hx).2.1⟩,
    fun s hs x hx => (hθ s (mem_faces_of_card hs hx) hs x hx).2.2, hrel⟩

variable [FiniteDimensional ℝ 𝔸] [I.Boundaryless] (hA : HasLocalFrames A B r)
  (hFS : IsFrameSystem A B T e g)
include hA hFS

/-- Constant coordinates in the frames give smooth forms of degree zero, annihilated by the
covariant derivative. -/
theorem IsFrameSystem.isLieForm_frameForm_covariant (c : Finset (Fin T.numVertices) → Fin r → ℝ)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) :
    IsLieForm (I := I) G (openStarB T s) (frameForm e c s) ∧
      ∀ x ∈ openStarB T s, A.covariantExtDeriv (frameForm e c s) x = 0 := by
  have hmem : (∑ j, c s j • e s j) ∈ parallelSections A (openStarB T s) := by
    rw [← (hFS.1 s hs).2.1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hval : frameForm (I := I) e c s = fun y : M => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace I y) (Fin 0) ((∑ j, c s j • e s j) y) := by
    funext y
    simp [frameForm, Finset.sum_apply]
  rw [hval]
  exact ⟨hA.isLieForm_zeroForm (isOpen_openStar T s) hmem,
    fun x hx => covariantExtDeriv_zeroForm_eq_zero hmem hx⟩

omit [FiniteDimensional ℝ 𝔸] hA in
/-- A family of forms of degree zero on the open stars annihilated by the covariant derivative
has constant coordinates in the frames. -/
theorem IsFrameSystem.exists_eq_frameForm_covariant
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸}
    (hη : ∀ s ∈ faces T, s.card = n + 1 → IsLieForm G (openStarB T s) (η s))
    (hd : ∀ s ∈ faces T, s.card = n + 1 → ∀ x ∈ openStarB T s,
      A.covariantExtDeriv (η s) x = 0) :
    ∃ c : Finset (Fin T.numVertices) → Fin r → ℝ, ∀ s ∈ faces T, s.card = n + 1 →
      ∀ x ∈ openStarB T s, η s x 0 = ∑ j, c s j • e s j x := by
  classical
  have key : ∀ s : Finset (Fin T.numVertices), ∃ a : Fin r → ℝ, s ∈ faces T → s.card = n + 1 →
      ∀ x ∈ openStarB T s, η s x 0 = ∑ j, a j • e s j x := by
    intro s
    by_cases h : s ∈ faces T ∧ s.card = n + 1
    swap
    · exact ⟨0, fun hs hc => absurd ⟨hs, hc⟩ h⟩
    obtain ⟨hs, hc⟩ := h
    set f : M → 𝔸 := fun x => η s x 0 with hf
    have hform : η s = fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I y) (Fin 0) (f y) := by
      funext y
      ext v
      rw [Subsingleton.elim v 0]
      rfl
    have hsm : ∀ x ∈ openStarB T s, MDifferentiableAt I 𝓘(ℝ, 𝔸) f x := by
      intro x hx
      have h1 := (hη s hs hc x hx).1
      rw [hform, Manifold.formInChart_constOfIsEmpty] at h1
      have h2 : ContDiffWithinAt ℝ ∞ (fun z => f ((extChartAt I x).symm z)) (range I)
          (extChartAt I x x) :=
        ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E 𝔸 (Fin 0)).symm.contDiff
          |>.comp_contDiffWithinAt h1).congr (fun z _ => by simp) (by simp)
      have hc1 : ContinuousAt f x := by
        have h3 := h2.continuousWithinAt
        rw [I.range_eq_univ, continuousWithinAt_univ] at h3
        have h4 := h3.tendsto.comp (continuousAt_extChartAt (I := I) x).tendsto
        rw [extChartAt_to_inv] at h4
        refine h4.congr' ?_
        filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
        simp only [Function.comp_apply, (extChartAt I x).left_inv hy]
      exact (mdifferentiableAt_iff _ _).2 ⟨hc1, by
        simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
          using h2.differentiableWithinAt (by simp)⟩
    have hmem : (openStarB T s).indicator f ∈ parallelSections A (openStarB T s) := by
      intro x
      refine ⟨fun hx => Set.indicator_of_notMem hx f, fun hx => ?_⟩
      have hev : (openStarB T s).indicator f =ᶠ[𝓝 x] f := by
        filter_upwards [(isOpen_openStar T s).mem_nhds hx] with y hy using
          Set.indicator_of_mem hy f
      rw [Set.indicator_of_mem hx f]
      refine ⟨(hη s hs hc x hx).2 0, (hsm x hx).congr_of_eventuallyEq hev, fun v => ?_⟩
      have h5 := congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v)
        (hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, 𝔸)))
      refine h5.trans ?_
      have h6 := hd s hs hc x hx
      rw [hform] at h6
      have h7 := A.covariantExtDeriv_constOfIsEmpty_apply f x (hsm x hx) v
      rw [h6] at h7
      have h8 : NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) =
          -(A x ![v] * f x - f x * A x ![v]) := by
        rw [eq_neg_iff_add_eq_zero]
        exact h7.symm
      exact h8.trans (by abel)
    obtain ⟨a, ha⟩ := hFS.exists_coordinates hs hmem
    refine ⟨a, fun _ _ x hx => ?_⟩
    have h5 := congrFun ha x
    rw [Set.indicator_of_mem hx f] at h5
    exact h5.trans (by simp [Finset.sum_apply])
  choose c hc using key
  exact ⟨c, hc⟩

omit [FiniteDimensional ℝ 𝔸] hA in
/-- **Closed forms give cochains.**  A family of closed forms on the neighbourhoods of one step
with vanishing alternating sums corresponds to a cochain. -/
theorem exists_isDeRhamCocycle_of_nested {W : ℕ → Finset (Fin T.numVertices) → Set M} {K : ℕ}
    (hW : HasNestedPrimitives A T W K) {q : ℕ} (j : ℕ) (hj : j + p ≤ K)
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (hη : ∀ s ∈ faces T, s.card = q + 1 → IsLieForm G (W j s) (η s))
    (hd : ∀ s ∈ faces T, s.card = q + 1 → ∀ x ∈ W j s, A.covariantExtDeriv (η s) x = 0)
    (h0 : ∀ s ∈ faces T, s.card = q + 2 → ∀ x ∈ W j s, cechSum η s x = 0) :
    ∃ c, IsDeRhamCocycle A T e p q η c := by
  classical
  induction p generalizing q j with
  | zero =>
    exact hFS.exists_eq_frameForm_covariant
      (fun s hs hc => (hη s hs hc).mono (hW.openStar_subset j s))
      fun s hs hc x hx => hd s hs hc x (hW.openStar_subset j s hx)
  | succ p ih =>
    have key : ∀ s : Finset (Fin T.numVertices),
        ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸, s ∈ faces T → s.card = q + 1 →
          IsLieForm G (W (j + 1) s) θ ∧
            ∀ x ∈ W (j + 1) s, A.covariantExtDeriv θ x = η s x := by
      intro s
      by_cases h : s ∈ faces T ∧ s.card = q + 1
      · obtain ⟨θ, h1, h2⟩ :=
          hW.exists_primitive p j (by omega) s h.1 (η s) (hη s h.1 h.2) (hd s h.1 h.2)
        exact ⟨θ, fun _ _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose θ hθ using key
    have hface : ∀ t ∈ faces T, t.card = q + 2 → ∀ v ∈ t,
        t.erase v ∈ faces T ∧ (t.erase v).card = q + 1 := by
      intro t ht htc v hv
      have hc : (t.erase v).card = q + 1 := by
        rw [Finset.card_erase_of_mem hv, htc]; rfl
      exact ⟨mem_faces.2 (T.down_closed t (mem_faces.1 ht) _ (Finset.erase_subset v t)
        (Finset.card_pos.1 (by omega))), hc⟩
    have hfam : ∀ t ∈ faces T, t.card = q + 2 → ∀ v ∈ t,
        IsLieForm G (W (j + 1) t) (θ (t.erase v)) := fun t ht htc v hv =>
      (hθ _ (hface t ht htc v hv).1 (hface t ht htc v hv).2).1.mono
        (hW.anti _ _ _ (Finset.erase_subset v t))
    obtain ⟨c, hc⟩ := ih (q := q + 1) (j + 1) (by omega) (η := cechSum θ)
      (fun t ht htc => isLieForm_sum _ fun v hv => (hfam t ht htc v hv).smul _)
      (fun t ht htc x hx => by
        rw [covariantExtDeriv_cechSum (hfam t ht htc) hx, ← h0 t ht htc x (hW.succ_subset j t hx),
          cechSum_apply]
        exact cechSum_congr fun v hv => (hθ _ (hface t ht htc v hv).1 (hface t ht htc v hv).2).2 x
          (hW.anti _ _ _ (Finset.erase_subset v t) hx))
      fun t _ _ x _ => cechSum_cechSum_apply θ t x
    exact ⟨c, θ, fun s hs hsc x hx => by
      obtain ⟨h1, h2⟩ := hθ s hs hsc
      exact ⟨(h1 x (hW.openStar_subset _ s hx)).1, (h1 x (hW.openStar_subset _ s hx)).2,
        h2 x (hW.openStar_subset _ s hx)⟩, hc⟩

omit hA [FiniteDimensional ℝ 𝔸] [I.Boundaryless] in
/-- The cochain of a family with vanishing alternating sums is a cocycle. -/
theorem frameCoboundary_eq_zero_of_cocycle {q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ}
    (h0 : ∀ s, s.card = q + 2 → ∀ x ∈ openStarB T s, cechSum η s x = 0)
    (hc : IsDeRhamCocycle A T e p q η c) :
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
      exact (hc _ (mem_faces_of_card hcard hxv) hcard x hxv).symm
    rw [h2, h0 t (by omega) x hx] at h1
    exact congrArg (fun F : TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 => F 0) h1.symm
  | succ p ih =>
    obtain ⟨θ, -, -, hrel⟩ := exists_star_primitive_covariant hc
    intro t ht htc
    exact ih (fun s _ x _ => cechSum_cechSum_apply θ s x) hrel t ht (by omega)

/-- A family whose alternating sums vanish and whose cochain is a coboundary is the alternating
sum of closed forms. -/
theorem exists_closed_cechSum_eq [FiniteDimensional ℝ E] [T2Space M] {m : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c b : Finset (Fin T.numVertices) → Fin r → ℝ}
    (h0 : ∀ s, s.card = m + 3 → ∀ x ∈ openStarB T s, cechSum η s x = 0)
    (hc : IsDeRhamCocycle A T e p (m + 1) η c)
    (hb : ∀ t ∈ faces T, t.card = p + m + 2 → c t = frameCoboundary g b t) :
    ∃ β : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      IsStarFamily G T (m + 1) β ∧
      (∀ s, s.card = m + 1 → ∀ x ∈ openStarB T s, A.covariantExtDeriv (β s) x = 0) ∧
      ∀ s, s.card = m + 2 → ∀ x ∈ openStarB T s, cechSum β s x = η s x := by
  induction p generalizing m with
  | zero =>
    refine ⟨frameForm e b, fun s hs x hx => (IsFrameSystem.isLieForm_frameForm_covariant hA hFS b
        (mem_faces_of_card hs hx)).1 x hx,
      fun s hs x hx => (IsFrameSystem.isLieForm_frameForm_covariant hA hFS b
        (mem_faces_of_card hs hx)).2 x hx,
      fun s hs x hx => ?_⟩
    have hsf := mem_faces_of_card (n := m + 1) hs hx
    rw [hFS.cechSum_frameForm b hsf (by omega) hx]
    ext w
    rw [Subsingleton.elim w 0, hc s hsf (by omega) x hx, hb s hsf (by omega)]
    rfl
  | succ p ih =>
    obtain ⟨θ, hθ, hθd, hrel⟩ := exists_star_primitive_covariant hc
    obtain ⟨β', hβ', hβ'd, hβ'eq⟩ := ih (m := m + 1)
      (fun s _ x _ => cechSum_cechSum_apply θ s x) hrel fun t ht htc => hb t ht (by omega)
    set ζ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸 :=
      fun s => θ s - β' s with hζ
    have hζfam : IsStarFamily G T (m + 2) ζ := fun s hs => (hθ s hs).sub (hβ' s hs)
    obtain ⟨γ, hγ, hγeq⟩ := hζfam.exists_cechSum_eq fun s hs x hx => by
      rw [hζ, cechSum_sub, Pi.sub_apply, hβ'eq s hs x hx, sub_self]
    refine ⟨fun s => A.covariantExtDeriv (γ s),
      fun s hs => hA.isLieForm_covariantExtDeriv (isOpen_openStar T s) (hγ s hs),
      fun s hs x hx => hA.covariantExtDeriv_covariantExtDeriv (isOpen_openStar T s) (hγ s hs) hx,
      fun s hs x hx => ?_⟩
    rw [cechSum_apply, ← hγ.covariantExtDeriv_cechSum hs hx,
      covariantExtDeriv_congr_of_eqOn (isOpen_openStar T s) (hγeq s hs) hx, hζ,
      covariantExtDeriv_sub_apply (hθ s hs) (hβ' s hs) hx, hθd s hs x hx, hβ'd s hs x hx,
      sub_zero]

/-- **A closed form whose cochain is a coboundary is exact.** -/
theorem exists_covariantExtDeriv_eq_of_frameCoboundary [FiniteDimensional ℝ E] [T2Space M]
    {η : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    {c b : Finset (Fin T.numVertices) → Fin r → ℝ}
    (hc : IsDeRhamCocycle A T e (p + 1) 0 (fun _ => η) c)
    (hb : ∀ t ∈ faces T, t.card = p + 2 → c t = frameCoboundary g b t) :
    ∃ ξ ∈ lieAlgebraForms I M G p, A.covariantExtDeriv ξ = η := by
  obtain ⟨θ, hθ, hθd, hrel⟩ := exists_star_primitive_covariant hc
  obtain ⟨β, hβ, hβd, hβeq⟩ := exists_closed_cechSum_eq hA hFS (m := 0)
    (fun s _ x _ => cechSum_cechSum_apply θ s x) hrel fun t ht htc => hb t ht (by omega)
  set ζ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸 :=
    fun s => θ s - β s with hζ
  have hζfam : IsStarFamily G T 1 ζ := fun s hs => (hθ s hs).sub (hβ s hs)
  obtain ⟨κ, hκ, hκeq⟩ := hζfam.exists_cechSum_eq fun s hs x hx => by
    rw [hζ, cechSum_sub, Pi.sub_apply, hβeq s hs x hx, sub_self]
  have hglob : IsLieForm G univ (κ ∅) := fun x _ =>
    hκ ∅ Finset.card_empty x (by rw [openStarB_empty]; exact mem_univ x)
  refine ⟨κ ∅, hglob.mem, funext fun x => ?_⟩
  obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
  have hsum : ∀ y ∈ openStarB T {v}, κ ∅ y = ζ {v} y := by
    intro y hy
    rw [← hκeq {v} (Finset.card_singleton v) y hy]
    simp [cechSum, Finset.filter_singleton]
  rw [covariantExtDeriv_congr_of_eqOn (isOpen_openStar T _) hsum hv, hζ,
    covariantExtDeriv_sub_apply (hθ _ (Finset.card_singleton v)) (hβ _ (Finset.card_singleton v))
      hv, hθd _ (Finset.card_singleton v) x hv, hβd _ (Finset.card_singleton v) x hv, sub_zero]

/-- **Cocycles of degree one.**  If the closed one-forms are exact, every cocycle of degree one
is a coboundary. -/
theorem exists_eq_frameCoboundary_of_cocycle_one [FiniteDimensional ℝ E] [T2Space M]
    (hexact : ∀ η ∈ lieAlgebraForms I M G 1, A.covariantExtDeriv η = 0 →
      ∃ f ∈ lieAlgebraForms I M G 0, A.covariantExtDeriv f = η)
    {c : Finset (Fin T.numVertices) → Fin r → ℝ}
    (hc : ∀ t ∈ faces T, t.card = 3 → frameCoboundary g c t = 0) :
    ∃ b, ∀ t ∈ faces T, t.card = 2 → c t = frameCoboundary g b t := by
  have hfr : IsStarFamily G T 2 (frameForm (I := I) e c) := fun s hs x hx =>
    (IsFrameSystem.isLieForm_frameForm_covariant hA hFS c (mem_faces_of_card hs hx)).1 x hx
  obtain ⟨θ, hθ, hθeq⟩ := hfr.exists_cechSum_eq fun s hs x hx => by
    have hsf := mem_faces_of_card (n := 2) hs hx
    rw [hFS.cechSum_frameForm c hsf (by omega) hx]
    ext w
    simp [frameForm, hc s hsf hs]
  have hη : IsStarFamily G T 1 fun s => A.covariantExtDeriv (θ s) := fun s hs =>
    hA.isLieForm_covariantExtDeriv (isOpen_openStar T s) (hθ s hs)
  obtain ⟨κ, hκ, hκeq⟩ := hη.exists_cechSum_eq fun s hs x hx => by
    rw [cechSum_apply, ← hθ.covariantExtDeriv_cechSum hs hx,
      covariantExtDeriv_congr_of_eqOn (isOpen_openStar T s) (hθeq s hs) hx]
    exact (IsFrameSystem.isLieForm_frameForm_covariant hA hFS c (mem_faces_of_card hs hx)).2 x hx
  have hglob : IsLieForm G univ (κ ∅) := fun x _ =>
    hκ ∅ Finset.card_empty x (by rw [openStarB_empty]; exact mem_univ x)
  have hsum : ∀ v, ∀ y ∈ openStarB T {v}, κ ∅ y = A.covariantExtDeriv (θ {v}) y := by
    intro v y hy
    rw [← hκeq {v} (Finset.card_singleton v) y hy]
    simp [cechSum, Finset.filter_singleton]
  have hclosed : A.covariantExtDeriv (κ ∅) = 0 := by
    funext x
    obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
    rw [covariantExtDeriv_congr_of_eqOn (isOpen_openStar T _) (hsum v) hv]
    exact hA.covariantExtDeriv_covariantExtDeriv (isOpen_openStar T _)
      (hθ _ (Finset.card_singleton v)) hv
  obtain ⟨f, hf, hdf⟩ := hexact (κ ∅) hglob.mem hclosed
  set β : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 :=
    fun s => θ s - f with hβ
  obtain ⟨b, hb⟩ := hFS.exists_eq_frameForm_covariant (n := 0) (η := β)
    (fun s _ hs => (hθ s hs).sub (isLieForm_of_mem hf _)) fun s _ hs x hx => by
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
      rw [hβ, covariantExtDeriv_sub_apply (hθ _ hs) (isLieForm_of_mem hf _) hx, hdf,
        ← hsum v x hx, sub_self]
  refine ⟨b, fun t ht htc => ?_⟩
  obtain ⟨x, hx⟩ := openStar_nonempty T ht
  refine sub_eq_zero.1 (hFS.eq_zero_of_sum_eq_zero ht hx ?_)
  have h1 : cechSum (frameForm (I := I) e b) t x = cechSum β t x := by
    rw [cechSum_apply, cechSum_apply]
    refine cechSum_congr fun v hv => ?_
    have hcard : (t.erase v).card = 0 + 1 := by
      rw [Finset.card_erase_of_mem hv]; omega
    have hxv := openStar_anti T (Finset.erase_subset v t) hx
    ext w
    rw [Subsingleton.elim w 0]
    exact (hb _ (mem_faces_of_card hcard hxv) hcard x hxv).symm
  rw [hFS.cechSum_frameForm b ht (by omega) hx, hβ, cechSum_sub, Pi.sub_apply,
    cechSum_const_eq_zero f htc, Pi.zero_apply, sub_zero, hθeq t htc x hx] at h1
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
  exact (congrArg (fun F : TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 => F 0) h1).symm

end IsReidemeisterTorsion

end

end Gauge
