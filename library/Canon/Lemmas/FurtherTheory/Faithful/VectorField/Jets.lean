/-
The leading terms of a holomorphic vector field at its zeros.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coordinates
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.LeadingTerm

/-!
# Leading terms of holomorphic vector fields

A holomorphic vector field `X` that vanishes to order `l` at a point `m` has a leading term there: a
multilinear map of `l` tangent vectors at `m` to the tangent vectors at `m`, which is zero when `X`
vanishes to order `l + 1`.

## Main definitions

* `FurtherTheory.Faithful.HasZeroOfOrder`: zeros of vector fields;
* `FurtherTheory.Faithful.leadingTerm`: the leading term.

## Main results

* `FurtherTheory.Faithful.HasZeroOfOrder.vectorIn_leadingTerm`: the leading term in coordinates;
* `FurtherTheory.Faithful.HasZeroOfOrder.succ`: the next order;
* `FurtherTheory.Faithful.leadingTerm_eq_zero_of_family`: the leading term along families of zeros;
* `FurtherTheory.Faithful.eq_zero_of_hasZeroOfOrder`: the identity theorem.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent vector `v` at `m` in the coordinates `z`. -/
def vectorIn {N : ℕ} (z : M → Fin N → ℂ) (m : M) (v : E) : Fin N → ℂ :=
  fun a => dComplex I (fun y => z y a) m v

/-- The vector field `X` in the coordinates `z`, as a function of these. -/
def fieldIn {N : ℕ} (z : OpenPartialHomeomorph M (Fin N → ℂ)) (X : M → E) (c : Fin N → ℂ) :
    Fin N → ℂ :=
  vectorIn I z (z.symm c) (X (z.symm c))

/-- The vector field `X` vanishes to the order `l` at `m`: in holomorphic coordinates its
derivatives of order less than `l` are zero there. -/
def HasZeroOfOrder (J : M → E → E) (X : M → E) (l : ℕ) (m : M) : Prop :=
  ∃ (N : ℕ) (z : OpenPartialHomeomorph M (Fin N → ℂ)), IsHolomorphicChart I J z ∧ m ∈ z.source ∧
    ∀ j < l, iteratedFDeriv ℂ j (fieldIn I z X) (z m) = 0

/-- The leading term of a vector field `X` at a zero `m` of order `l`: in holomorphic coordinates it
is the derivative of order `l`. -/
def leadingTerm (J : M → E → E) (X : M → E) (l : ℕ) (m : M) (v : Fin l → E) : E :=
  Classical.epsilon fun w => ∃ (N : ℕ) (z : OpenPartialHomeomorph M (Fin N → ℂ)),
    IsHolomorphicChart I J z ∧ m ∈ z.source ∧ vectorIn I z m w =
      iteratedFDeriv ℂ l (fieldIn I z X) (z m) fun i => vectorIn I z m (v i)

variable {I} {J : M → E → E} {m : M} {N N' : ℕ} {z : OpenPartialHomeomorph M (Fin N → ℂ)}
  {z' : OpenPartialHomeomorph M (Fin N' → ℂ)}

namespace IsHolomorphicChart

/-- The coordinates of a tangent vector determine it. -/
theorem vectorIn_injective (hz : IsHolomorphicChart I J z) (hm : m ∈ z.source) :
    Injective (vectorIn I z m) := by
  have hz1 : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) z m :=
    (contMDiffAt_pi_space.2 fun a => (hz.holomorphic m hm a).1).mdifferentiableAt (by simp)
  have h1 : ∀ v, vectorIn I z m v = (id (mfderiv I 𝓘(ℝ, Fin N → ℂ) z m v) : Fin N → ℂ) := fun v =>
    funext fun a => congrArg (fun L : E →L[ℝ] ℂ => L v)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) a).hasMFDerivAt).comp m
        hz1.hasMFDerivAt).mfderiv
  have h2 := (((hz.contMDiffAt_symm hm).mdifferentiableAt (by simp)).hasMFDerivAt.comp m
    hz1.hasMFDerivAt).mfderiv
  have h3 : z.symm ∘ z =ᶠ[𝓝 m] id := by
    filter_upwards [z.open_source.mem_nhds hm] with x hx using z.left_inv hx
  rw [h3.mfderiv_eq, mfderiv_id] at h2
  intro v w hvw
  rw [h1, h1] at hvw
  have h4 := fun v : E => congrArg (fun L : E →L[ℝ] E => L v) h2
  exact (h4 v).trans ((congrArg (fun c : Fin N → ℂ =>
    (id (mfderiv 𝓘(ℝ, Fin N → ℂ) I z.symm (z m) c) : E)) hvw).trans (h4 w).symm)

variable (hz : IsHolomorphicChart I J z) (hz' : IsHolomorphicChart I J z')

include hz hz'

/-- The change of holomorphic coordinates is analytic. -/
theorem analyticAt_change (hm : m ∈ z.source) (hm' : m ∈ z'.source) :
    AnalyticAt ℂ (fun c => z' (z.symm c)) (z m) :=
  AnalyticAt.pi fun a => hz.analyticAt hm (hz'.eventually hm' a)

/-- A tangent vector in other coordinates. -/
theorem fderiv_change (hm : m ∈ z.source) (hm' : m ∈ z'.source) (v : E) :
    fderiv ℂ (fun c => z' (z.symm c)) (z m) (vectorIn I z m v) = vectorIn I z' m v := by
  ext a
  have hd := (hz.analyticAt_change hz' hm hm').differentiableAt
  rw [fderiv_pi (φ := fun a c => z' (z.symm c) a) fun a => differentiableAt_pi.1 hd a]
  exact ((hz.dComplex_eq hm (hz'.holomorphic m hm' a).1 v).trans
    (congrArg (fun L : (Fin N → ℂ) →L[ℝ] ℂ => L (vectorIn I z m v))
      ((differentiableAt_pi.1 hd a).fderiv_restrictScalars ℝ))).symm

end IsHolomorphicChart

/-- A holomorphic vector field is analytic in holomorphic coordinates. -/
theorem IsHolomorphicField.analyticAt {X : M → E} (hX : IsHolomorphicField I J X)
    (hz : IsHolomorphicChart I J z) (hm : m ∈ z.source) : AnalyticAt ℂ (fieldIn I z X) (z m) :=
  AnalyticAt.pi fun a => hz.analyticAt hm (hX _ _ (hz.eventually hm a))

section Change

variable {X : M → E} (hX : IsHolomorphicField I J X) (hz : IsHolomorphicChart I J z)
  (hz' : IsHolomorphicChart I J z') (hm : m ∈ z.source) (hm' : m ∈ z'.source) {l : ℕ}
  (h0 : ∀ j < l, iteratedFDeriv ℂ j (fieldIn I z X) (z m) = 0)

include hX hz hz' hm hm' h0

/-- The leading term of a holomorphic vector field in other coordinates. -/
theorem iteratedFDeriv_fieldIn_change :
    (∀ j < l, iteratedFDeriv ℂ j (fieldIn I z' X) (z' m) = 0) ∧ ∀ v : Fin l → E,
      iteratedFDeriv ℂ l (fieldIn I z' X) (z' m) (fun i => vectorIn I z' m (v i)) =
        fderiv ℂ (fun c => z' (z.symm c)) (z m)
          (iteratedFDeriv ℂ l (fieldIn I z X) (z m) fun i => vectorIn I z m (v i)) := by
  have hb : z (z'.symm (z' m)) = z m := by rw [z'.left_inv hm']
  have hσ := hz'.analyticAt_change hz hm' hm
  have hτ := hz.analyticAt_change hz' hm hm'
  have hd : fieldIn I z' X =ᶠ[𝓝 (z' m)] fun c' =>
      ContinuousLinearMap.apply ℂ (Fin N' → ℂ) (fieldIn I z X (z (z'.symm c')))
        (fderiv ℂ (fun c => z' (z.symm c)) (z (z'.symm c'))) := by
    have hs : Tendsto z'.symm (𝓝 (z' m)) (𝓝 m) := z'.tendsto_symm hm'
    filter_upwards [z'.open_target.mem_nhds (z'.map_source hm'),
      hs.eventually (z.open_source.mem_nhds hm)] with c' hc' hx
    have h := hz.fderiv_change hz' hx (z'.map_target hc') (X (z'.symm c'))
    rw [ContinuousLinearMap.apply_apply, fieldIn, fieldIn, z.left_inv hx, h]
  have h1 := iteratedFDeriv_comp (G := fieldIn I z X) (τ := fun c' => z (z'.symm c'))
    (c := z' m) (by rw [hb]; exact (hX.analyticAt hz hm).contDiffAt) hσ.contDiffAt
    (l := l) (by rwa [hb])
  have h2 := iteratedFDeriv_bilinear (ContinuousLinearMap.apply ℂ (Fin N' → ℂ))
    (G := fun c' => fieldIn I z X (z (z'.symm c')))
    (H := fun c' => fderiv ℂ (fun c => z' (z.symm c)) (z (z'.symm c'))) (c := z' m)
    (ContDiffAt.comp (g := fieldIn I z X) _ (by rw [hb]; exact (hX.analyticAt hz hm).contDiffAt)
      hσ.contDiffAt)
    (ContDiffAt.comp (g := fderiv ℂ fun c => z' (z.symm c)) _
      (by rw [hb]; exact hτ.fderiv.contDiffAt) hσ.contDiffAt) h1.1
  refine ⟨fun j hj => ?_, fun v => ?_⟩
  · rw [(hd.iteratedFDeriv ℂ j).self_of_nhds, h2.1 j hj]
  · rw [(hd.iteratedFDeriv ℂ l).self_of_nhds, h2.2, h1.2, ContinuousLinearMap.apply_apply, hb]
    simp only [hz'.fderiv_change hz hm' hm]

end Change

theorem vectorIn_add (z : M → Fin N → ℂ) (m : M) (v w : E) :
    vectorIn I z m (v + w) = vectorIn I z m v + vectorIn I z m w :=
  funext fun _ => map_add _ v w

theorem vectorIn_smul (z : M → Fin N → ℂ) (m : M) (c : ℝ) (v : E) :
    vectorIn I z m (c • v) = c • vectorIn I z m v :=
  funext fun _ => map_smul _ c v

theorem IsHolomorphicChart.vectorIn_apply (hz : IsHolomorphicChart I J z) (hm : m ∈ z.source)
    (v : E) : vectorIn I z m (J m v) = Complex.I • vectorIn I z m v :=
  funext fun a => (hz.holomorphic m hm a).2 v

/-- Every vector field vanishes to the order zero. -/
theorem hasZeroOfOrder_zero [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hJ : HasHolomorphicFunctionsAt I J m) (X : M → E) : HasZeroOfOrder I J X 0 m :=
  have ⟨z, hm, hz⟩ := exists_isHolomorphicChart hJ (finrank_eq_two_mul hJ)
  ⟨_, z, hz, hm, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

namespace HasZeroOfOrder

variable {X : M → E} {l : ℕ} (h : HasZeroOfOrder I J X l m) (hX : IsHolomorphicField I J X)
  (hz : IsHolomorphicChart I J z) (hm : m ∈ z.source)

include h hX hz hm

/-- The derivatives of smaller order vanish in all holomorphic coordinates. -/
theorem iteratedFDeriv_eq_zero {j : ℕ} (hj : j < l) :
    iteratedFDeriv ℂ j (fieldIn I z X) (z m) = 0 := by
  obtain ⟨N₀, z₀, hz₀, hm₀, h₀⟩ := h
  exact (iteratedFDeriv_fieldIn_change hX hz₀ hz hm₀ hm h₀).1 j hj

/-- **The leading term in coordinates** is the derivative of order `l`. -/
theorem vectorIn_leadingTerm (v : Fin l → E) : vectorIn I z m (leadingTerm I J X l m v) =
    iteratedFDeriv ℂ l (fieldIn I z X) (z m) fun i => vectorIn I z m (v i) := by
  obtain ⟨w, hw⟩ := hz.exists_dComplex_eq hm
    (iteratedFDeriv ℂ l (fieldIn I z X) (z m) fun i => vectorIn I z m (v i))
  obtain ⟨N₁, z₁, hz₁, hm₁, h₁⟩ := Classical.epsilon_spec (p := fun w : E =>
    ∃ (N : ℕ) (z : OpenPartialHomeomorph M (Fin N → ℂ)), IsHolomorphicChart I J z ∧ m ∈ z.source ∧
      vectorIn I z m w = iteratedFDeriv ℂ l (fieldIn I z X) (z m) fun i => vectorIn I z m (v i))
    ⟨w, N, z, hz, hm, funext hw⟩
  rw [(iteratedFDeriv_fieldIn_change hX hz₁ hz hm₁ hm
    fun j hj => h.iteratedFDeriv_eq_zero hX hz₁ hm₁ hj).2, ← h₁]
  exact (hz₁.fderiv_change hz hm₁ hm _).symm

omit hz hm

/-- When the leading term is zero on all tuples of vectors from a family, the field vanishes to the
next order, provided that only the zero differential of a holomorphic function kills the family. -/
theorem succ {ι : Type*} {σ : ι → E}
    (hσ : ∀ f : M → ℂ, (∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) →
      (∀ i, dComplex I f m (σ i) = 0) → dComplex I f m = 0)
    (h0 : ∀ x : Fin l → ι, leadingTerm I J X l m (fun i => σ (x i)) = 0) :
    HasZeroOfOrder I J X (l + 1) m := by
  obtain ⟨N, z, hz, hm, -⟩ := id h
  refine ⟨N, z, hz, hm, fun j hj => ?_⟩
  obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
  · exact h.iteratedFDeriv_eq_zero hX hz hm hj
  have hspan : Submodule.span ℂ (range fun i => vectorIn I z m (σ i)) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hφd : DifferentiableAt ℝ φ (z m) :=
      φ.toContinuousLinearMap.differentiableAt.restrictScalars ℝ
    have h1 : ∀ v, dComplex I (fun x => φ (z x)) m v = φ (vectorIn I z m v) := fun v => by
      rw [dComplex_comp (fun a => (hz.holomorphic m hm a).1) hφd]
      exact congrArg (fun L : (Fin N → ℂ) →L[ℝ] ℂ => L (vectorIn I z m v))
        (φ.toContinuousLinearMap.restrictScalars ℝ).fderiv
    have h2 := hσ (fun x => φ (z x))
      (hz.eventually_comp hm (F := φ) (φ.toContinuousLinearMap.analyticAt _)) fun i =>
        (h1 _).trans (hφ0 (Submodule.subset_span ⟨i, rfl⟩))
    refine hφ (LinearMap.ext fun w => ?_)
    obtain ⟨v, hv⟩ := hz.exists_dComplex_eq hm w
    rw [← show vectorIn I z m v = w from funext hv, ← h1, h2]
    rfl
  have h1 : (iteratedFDeriv ℂ j (fieldIn I z X) (z m)).toMultilinearMap = 0 :=
    MultilinearMap.ext_of_span_eq_top (g := fun _ i => vectorIn I z m (σ i)) (fun _ => hspan)
      fun x => by
        have h2 := h.vectorIn_leadingTerm hX hz hm fun i => σ (x i)
        rw [h0] at h2
        exact h2.symm.trans (funext fun a => map_zero _)
  exact ContinuousMultilinearMap.toMultilinearMap_injective h1

/-- The tuples of members of a continuous family on which the leading term is zero are a closed
set. -/
theorem isClosed_leadingTerm_eq_zero {ι : Type*} [TopologicalSpace ι] {σ : ι → E}
    (hσ : Continuous σ) :
    IsClosed {x : Fin l → ι | leadingTerm I J X l m (fun i => σ (x i)) = 0} := by
  obtain ⟨N, z, hz, hm, -⟩ := id h
  have h1 : {x : Fin l → ι | leadingTerm I J X l m (fun i => σ (x i)) = 0} =
      {x | iteratedFDeriv ℂ l (fieldIn I z X) (z m) (fun i => vectorIn I z m (σ (x i))) = 0} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, ← h.vectorIn_leadingTerm hX hz hm]
    exact ⟨fun h => by rw [h]; exact funext fun a => map_zero _, fun h =>
      hz.vectorIn_injective hm (h.trans (funext fun a => (map_zero _).symm))⟩
  rw [h1]
  exact isClosed_eq ((ContinuousMultilinearMap.cont _).comp (continuous_pi fun i =>
    continuous_pi fun a => (dComplex I (fun y => z y a) m).continuous.comp
      (hσ.comp (continuous_apply i)))) continuous_const

end HasZeroOfOrder

section Zeros

variable {X : M → E} (hX : IsHolomorphicField I J X)

include hX

/-- The leading term of order zero is the value of the vector field. -/
theorem leadingTerm_zero (h : HasZeroOfOrder I J X 0 m) (v : Fin 0 → E) :
    leadingTerm I J X 0 m v = X m := by
  obtain ⟨N, z, hz, hm, -⟩ := id h
  refine hz.vectorIn_injective hm ?_
  rw [h.vectorIn_leadingTerm hX hz hm, iteratedFDeriv_zero_apply, fieldIn, z.left_inv hm]

/-- **Families of zeros.** The leading term is zero on the tuples whose first member is tangent to a
family of zeros of the same order. -/
theorem leadingTerm_eq_zero_of_family {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → M} {a : V} {l : ℕ} (hF : MDifferentiableAt 𝓘(ℝ, V) I F a)
    (h : ∀ᶠ b in 𝓝 a, HasZeroOfOrder I J X (l + 1) (F b)) {v : Fin (l + 1) → E} {w : V}
    (hv : v 0 = mfderiv 𝓘(ℝ, V) I F a w) : leadingTerm I J X (l + 1) (F a) v = 0 := by
  obtain ⟨N, z, hz, hm, -⟩ := h.self_of_nhds
  refine hz.vectorIn_injective hm ?_
  have hG : HasFDerivAt (iteratedFDeriv ℂ l (fieldIn I z X))
      (fderiv ℂ (iteratedFDeriv ℂ l (fieldIn I z X)) (z (F a))) (z (F a)) :=
    (((hX.analyticAt hz hm).contDiffAt (n := ω)).iteratedFDeriv_right (m := 1)
      (by simp)).differentiableAt (by simp) |>.hasFDerivAt
  have hzF : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) z (F a) :=
    (contMDiffAt_pi_space.2 fun a' => (hz.holomorphic _ hm a').1).mdifferentiableAt (by simp)
  have hzd : ∀ v, vectorIn I z (F a) v =
      (id (mfderiv I 𝓘(ℝ, Fin N → ℂ) z (F a) v) : Fin N → ℂ) := fun v =>
    funext fun a' => congrArg (fun L : E →L[ℝ] ℂ => L v)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) a').hasMFDerivAt).comp _
        hzF.hasMFDerivAt).mfderiv
  have h1 := (hG.restrictScalars ℝ).comp a
    (hasMFDerivAt_iff_hasFDerivAt.1 (hzF.hasMFDerivAt.comp a hF.hasMFDerivAt))
  have h2 : (iteratedFDeriv ℂ l (fieldIn I z X)) ∘ (z ∘ F) =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [h, hF.continuousAt.eventually (z.open_source.mem_nhds hm)] with b hb hbs
    exact hb.iteratedFDeriv_eq_zero hX hz hbs l.lt_succ_self
  have h3 := h1.unique ((hasFDerivAt_const 0 a).congr_of_eventuallyEq h2)
  rw [h.self_of_nhds.vectorIn_leadingTerm hX hz hm, iteratedFDeriv_succ_apply_left, hzd, hv]
  have h4 := congrArg (fun L : V →L[ℝ] _ => L w) h3
  refine (congrArg (fun T : ContinuousMultilinearMap ℂ (fun _ : Fin l => Fin N → ℂ) (Fin N → ℂ) =>
    T (Fin.tail fun i => vectorIn I z (F a) (v i))) h4).trans (funext fun a' => (map_zero _).symm)

/-- **The identity theorem.** A holomorphic vector field on a connected manifold that vanishes to
every order at one point is zero. -/
theorem eq_zero_of_hasZeroOfOrder [PreconnectedSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] (hJ : ∀ m, HasHolomorphicFunctionsAt I J m)
    (h : ∀ l, HasZeroOfOrder I J X l m) (m' : M) : X m' = 0 := by
  have hzero : ∀ {N : ℕ} {z : OpenPartialHomeomorph M (Fin N → ℂ)}, IsHolomorphicChart I J z →
      ∀ x ∈ z.source, fieldIn I z X (z x) = 0 → X x = 0 := fun {N z} hz x hx h0 => by
    rw [fieldIn, z.left_inv hx] at h0
    exact hz.vectorIn_injective hx (h0.trans (funext fun a => (map_zero _).symm))
  have hclopen : IsClopen {x | ∀ᶠ y in 𝓝 x, X y = 0} := by
    refine ⟨isClosed_of_closure_subset fun x hx => ?_, isOpen_setOfPred_eventually_nhds⟩
    obtain ⟨z, hxz, hz⟩ := exists_isHolomorphicChart (hJ x) (finrank_eq_two_mul (hJ x))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 z.open_target _ (z.map_source hxz)
    have hopen : ∀ᶠ y in 𝓝 x, y ∈ z.source ∧ z y ∈ Metric.ball (z x) r :=
      (z.open_source.eventually_mem hxz).and
        ((z.continuousAt hxz).eventually (Metric.ball_mem_nhds _ hr))
    obtain ⟨y, ⟨hys, hyb⟩, hy⟩ := mem_closure_iff_nhds.1 hx _ hopen
    have han : AnalyticOnNhd ℂ (fieldIn I z X) (Metric.ball (z x) r) := fun c hc => by
      have h1 := hX.analyticAt hz (z.map_target (hball hc))
      rwa [z.right_inv (hball hc)] at h1
    have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hyb (by
        have hs : Tendsto z.symm (𝓝 (z y)) (𝓝 y) := z.tendsto_symm hys
        filter_upwards [hs.eventually hy] with c hc
        rw [fieldIn, hc]
        exact funext fun a => map_zero _)
    filter_upwards [hopen] with x' hx' using hzero hz x' hx'.1 (h0 hx'.2)
  have hm : ∀ᶠ y in 𝓝 m, X y = 0 := by
    obtain ⟨z, hm, hz⟩ := exists_isHolomorphicChart (hJ m) (finrank_eq_two_mul (hJ m))
    obtain ⟨p, r, hp⟩ := hX.analyticAt hz hm
    have h0 : ∀ᶠ c in 𝓝 (z m), fieldIn I z X c = 0 := by
      filter_upwards [Metric.eball_mem_nhds _ hp.r_pos] with c hc
      have h2 := hp.hasSum_sub hc
      rw [show (fun l => p l fun _ => c - z m) = 0 from funext fun l => ?_] at h2
      · exact h2.unique hasSum_zero
      have h1 := hp.factorial_smul (c - z m) l
      rw [(h (l + 1)).iteratedFDeriv_eq_zero hX hz hm l.lt_succ_self] at h1
      exact (smul_eq_zero.1 h1).resolve_left l.factorial_ne_zero
    filter_upwards [z.open_source.mem_nhds hm, (z.continuousAt hm).eventually h0] with x hx hx0
      using hzero hz x hx hx0
  exact (hclopen.eq_univ ⟨m, hm⟩ ▸ mem_univ m' : m' ∈ {x | ∀ᶠ y in 𝓝 x, X y = 0}).self_of_nhds

end Zeros

end FurtherTheory.Faithful
