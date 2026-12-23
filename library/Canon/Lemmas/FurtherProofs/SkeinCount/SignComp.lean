/-
The sign of a holomorphic curve does not depend on its parametrisation.
-/
import Canon.Lemmas.BareCurves.Linear.Sign
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderFraming
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicDerivative
import Canon.Lemmas.FurtherProofs.SkeinCount.NormalSpaces
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism

/-!
# Signs of reparametrised curves

A biholomorphism of the domains carries the normal fields along a curve, and the right-hand sides of
the normal equation, to those of the curve with the other parametrisation.

## Main results

* `SkeinCount.linearisedEquation_comp`: the linearised equation of a reparametrised curve.
* `BareCurves.HasSignFor.comp`, `SkeinCount.HasSign.comp`: a curve keeps its sign under a
  biholomorphism of its domain.
-/

open scoped Manifold ContDiff Topology
open BorderedRiemannSurface (IsBiholomorphism IsHolomorphic)
open Set SingularInstanton Manifold

noncomputable section

namespace SkeinCount

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- The differential of a map of surfaces at `p`. -/
def surfaceDeriv (e : S → T) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡∂ 2) (𝓡∂ 2) e p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The chain rule for a reparametrised map, which need not be differentiable. -/
theorem mfderiv_comp_diffeomorph (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (f : T → X) (p : S) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f ∘ e) p : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) =
      ContinuousLinearMap.comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f (e p) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E)
        (surfaceDeriv e p) := by
  by_cases h : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) f (e p)
  · exact mfderiv_comp p h (e.mdifferentiable (by simp) p)
  · have h' : ¬MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) (f ∘ e) p := fun hc => h <| by
      rw [← e.symm_apply_apply p] at hc
      have h1 := hc.comp (e p) (e.symm.mdifferentiable (by simp) (e p))
      rwa [show (f ∘ e) ∘ e.symm = f from funext fun q => congrArg f (e.apply_symm_apply q)] at h1
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    exact (ContinuousLinearMap.zero_comp _).symm

/-- The derivative of a biholomorphism is complex linear. -/
theorem surfaceDeriv_turn {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} (he : IsBiholomorphism e) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) : surfaceDeriv e p (turn v) = turn (surfaceDeriv e p v) := by
  have ht : ∀ w : EuclideanSpace ℝ (Fin 2), turn w = !₂[w 1, -w 0] := fun w => by
    ext k
    fin_cases k <;> simp [turn]
  obtain ⟨b, hb, h⟩ := he.1.exists_mfderiv_turned (e.contMDiff p) v
  rw [ht, ht]
  exact h.trans (by rw [← hb]; rfl)

/-- The derivatives of a diffeomorphism and of its inverse are inverse to each other. -/
theorem surfaceDeriv_symm_comp (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (p : S) :
    (surfaceDeriv e.symm (e p)).comp (surfaceDeriv e p) = ContinuousLinearMap.id ℝ _ := by
  have h := mfderiv_comp p (e.symm.mdifferentiable (by simp) (e p)) (e.mdifferentiable (by simp) p)
  rw [show e.symm ∘ e = id from funext e.symm_apply_apply, mfderiv_id] at h
  exact h.symm

/-- The derivative of the inverse of a diffeomorphism undoes that of the diffeomorphism. -/
theorem surfaceDeriv_symm_apply (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    surfaceDeriv e.symm (e p) (surfaceDeriv e p v) = v :=
  DFunLike.congr_fun (surfaceDeriv_symm_comp e p) v

/-- The derivative of a diffeomorphism undoes that of its inverse. -/
theorem surfaceDeriv_apply_symm (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (q : T) (v : EuclideanSpace ℝ (Fin 2)) :
    surfaceDeriv e (e.symm q) (surfaceDeriv e.symm q v) = v :=
  surfaceDeriv_symm_apply e.symm q v

variable [BorderedRiemannSurface S] [BorderedRiemannSurface T]

/-- At the boundary a biholomorphism moves forwards along the boundary. -/
theorem exists_surfaceDeriv_single_one {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} (he : IsBiholomorphism e) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) :
    ∃ c > 0, surfaceDeriv e p (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 c := by
  set D := surfaceDeriv e p
  have hin : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ v 0 → 0 ≤ D v 0 := fun v hv => by
    let : ChartedSpace (EuclideanHalfSpace (1 + 1)) T :=
      inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) T)
    refine Manifold.mfderiv_apply_zero_nonneg (m := 1) (W := T) (e.mdifferentiable (by simp) p)
      ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp) ?_
    have hr := extChartAt_target_subset_range p (mem_extChartAt_target (I := 𝓡∂ 2) p)
    rw [range_modelWithCornersEuclideanHalfSpace] at hr ⊢
    exact add_nonneg hr hv
  have h0 : D (EuclideanSpace.single 1 1) 0 = 0 := by
    refine le_antisymm ?_ (hin _ (by simp))
    have h := hin (-EuclideanSpace.single 1 1) (by simp)
    rw [map_neg] at h
    simpa using h
  have ht : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
    simp [turn]
  have h1 : 0 ≤ D (EuclideanSpace.single 1 1) 1 := by
    have h := hin (EuclideanSpace.single 0 1) (by simp)
    rw [← ht, surfaceDeriv_turn he] at h
    simpa [turn] using h
  have h2 : D (EuclideanSpace.single 1 1) =
      EuclideanSpace.single 1 (D (EuclideanSpace.single 1 1) 1) := by
    ext k
    fin_cases k
    · simpa using h0
    · simp
  refine ⟨_, h1.lt_of_ne fun h3 => ?_, h2⟩
  rw [← h3] at h2
  have h4 := DFunLike.congr_fun (surfaceDeriv_symm_comp e p) (EuclideanSpace.single 1 1)
  rw [ContinuousLinearMap.comp_apply, h2,
    show EuclideanSpace.single (1 : Fin 2) (0 : ℝ) = 0 by simp, map_zero] at h4
  simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h4

section Fields

variable {u : T → X} {I : T → E →L[ℝ] E} {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- The differential of a reparametrised curve. -/
theorem curveDeriv_comp (u : T → X) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (p : S) :
    curveDeriv (E := E) (u ∘ e) p = (curveDeriv (E := E) u (e p)).comp (surfaceDeriv e p) :=
  mfderiv_comp_diffeomorph e u p

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- The range of the differential does not depend on the parametrisation. -/
theorem range_curveDeriv_comp (p : S) :
    range (curveDeriv (E := E) (u ∘ e) p) = range (curveDeriv (E := E) u (e p)) := by
  rw [curveDeriv_comp]
  refine Subset.antisymm (by rintro _ ⟨v, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨surfaceDeriv e.symm (e p) v, ?_⟩
  have h := DFunLike.congr_fun (surfaceDeriv_symm_comp e.symm (e p)) v
  rw [ContinuousLinearMap.comp_apply, e.symm_apply_apply] at h
  exact congrArg (curveDeriv (E := E) u (e p)) h

variable [IsManifold 𝓘(ℝ, E) ∞ X] {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- **The linearised equation of a reparametrised curve.** -/
theorem linearisedEquation_comp (he : IsBiholomorphism e) (w : T → E) (p : S) :
    linearisedEquation J (u ∘ e) (fun q => w (e q)) p =
      (linearisedEquation J u w (e p)).comp (surfaceDeriv e p) := by
  have h : alongDeriv (u ∘ e) (fun q => w (e q)) p =
      (alongDeriv u w (e p)).comp (surfaceDeriv e p) := mfderiv_comp_diffeomorph e
      (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u (e p)) (u q) (w q)) p
  ext v
  simp only [linearisedEquation, h, curveDeriv_comp, add_apply, ContinuousLinearMap.comp_apply,
    surfaceDeriv_turn he, Function.comp_apply]

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- The normal operator of a reparametrised curve. -/
theorem normalOperator_comp (he : IsBiholomorphism e) (r : ℝ) (w : T → E) (p : S) :
    normalOperator J (u ∘ e) (fun q => I (e q)) r (fun q => w (e q)) p =
      (normalOperator J u I r w (e p)).comp (surfaceDeriv e p) := by
  ext v
  simp only [normalOperator, linearisedEquation_comp he, neg_apply, add_apply,
    linearisedEquation_comp he fun q => I q (w q), smul_apply, ContinuousLinearMap.comp_apply]

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- Smooth fields along a reparametrised curve. -/
theorem isSmoothAlong_comp_iff {w : T → E} :
    IsSmoothAlong (u ∘ e) (fun q => w (e q)) ↔ IsSmoothAlong u w :=
  e.contMDiff_comp_diffeomorph_iff (f := fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) le_rfl

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- The rotation of the normal planes in another parametrisation. -/
theorem IsNormalRotation.comp (h : IsNormalRotation J u I) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) :
    IsNormalRotation J (u ∘ e) fun q => I (e q) := by
  refine ⟨fun w hw => ?_, fun p a => ?_⟩
  · have h1 : w = fun p => (w ∘ e.symm) (e p) :=
      funext fun p => (congrArg w (e.symm_apply_apply p)).symm
    rw [h1, isSmoothAlong_comp_iff] at hw
    simpa using (isSmoothAlong_comp_iff (e := e)).2 (h.1 _ hw)
  · rw [range_curveDeriv_comp]
    exact h.2 (e p) a

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The normal fields with boundary condition in another parametrisation. -/
theorem mem_normalSections_comp_iff {w : T → E} :
    (fun q => w (e q)) ∈ normalSections (u ∘ e) i (fun q => I (e q)) ↔
      w ∈ normalSections u i I := by
  have hs : Function.Surjective e := e.surjective
  refine and_congr isSmoothAlong_comp_iff
    (and_congr (hs.forall (p := fun q => I q (I q (w q)) = -w q)).symm ?_)
  rw [hs.forall]
  exact forall_congr' fun p =>
    imp_congr_left (BorderedRiemannSurface.apply_mem_boundary_iff e p).symm

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- A form carried to another parametrisation and back. -/
theorem comp_surfaceDeriv_symm (f : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :
    (fun q => ((f (e (e.symm q))).comp (surfaceDeriv e (e.symm q))).comp (surfaceDeriv e.symm q)) =
      f := by
  funext q
  have h : (surfaceDeriv e (e.symm q)).comp (surfaceDeriv e.symm q) = ContinuousLinearMap.id ℝ _ :=
    surfaceDeriv_symm_comp e.symm q
  rw [e.apply_symm_apply, ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_id]

/-- The right-hand sides of the normal equation in another parametrisation. -/
theorem mem_normalForms_comp (he : IsBiholomorphism e) {f : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hf : f ∈ normalForms J u I) :
    (fun q => (f (e q)).comp (surfaceDeriv e q)) ∈ normalForms J (u ∘ e) (fun q => I (e q)) := by
  refine ⟨hf.1.comp (e.contMDiff.contMDiff_tangentMap le_rfl),
    fun p v => ⟨(hf.2.1 (e p) _).1, ?_⟩, ?_⟩
  · have h := (hf.2.1 (e p) (surfaceDeriv e p v)).2
    rwa [← surfaceDeriv_turn he] at h
  · have h : Filter.Tendsto e (𝓝ˢ ((𝓡∂ 2).boundary S)) (𝓝ˢ ((𝓡∂ 2).boundary T)) :=
      e.continuous.tendsto_nhdsSet fun p => (BorderedRiemannSurface.apply_mem_boundary_iff e p).2
    filter_upwards [h.eventually hf.2.2] with p hp
    rw [hp, ContinuousLinearMap.zero_comp]

/-- The right-hand sides of the normal equation correspond. -/
theorem mem_normalForms_comp_iff (he : IsBiholomorphism e)
    {f : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} :
    (fun q => (f (e q)).comp (surfaceDeriv e q)) ∈ normalForms J (u ∘ e) (fun q => I (e q)) ↔
      f ∈ normalForms J u I := by
  refine ⟨fun h => ?_, mem_normalForms_comp he⟩
  have h1 := mem_normalForms_comp he.symm h
  rwa [comp_surfaceDeriv_symm, show (u ∘ e) ∘ e.symm = u from
    funext fun q => congrArg u (e.apply_symm_apply q), show (fun q => I (e (e.symm q))) = I from
    funext fun q => congrArg I (e.apply_symm_apply q)] at h1

/-- The boundary of a surface in another parametrisation. -/
def boundaryMap (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) : C((𝓡∂ 2).boundary S, (𝓡∂ 2).boundary T) :=
  ⟨fun p => ⟨e p, (BorderedRiemannSurface.apply_mem_boundary_iff e p).2 p.2⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The frames along the boundary in another parametrisation. -/
theorem exists_frameVector_comp {f : C((𝓡∂ 2).boundary T, OrientedFrameBundle o)}
    (h : ∀ p, i (f p).1.1 = u p ∧ ∃ r > 0,
      frameVector i (f p) 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r))
    (he : IsBiholomorphism e) (p : (𝓡∂ 2).boundary S) :
    i (f.comp (boundaryMap e) p).1.1 = (u ∘ e) p ∧ ∃ r > 0,
      frameVector i (f.comp (boundaryMap e) p) 0 =
        curveDeriv (E := E) (u ∘ e) p (EuclideanSpace.single 1 r) := by
  refine ⟨(h (boundaryMap e p)).1, ?_⟩
  obtain ⟨r, hr, h1⟩ := (h (boundaryMap e p)).2
  obtain ⟨c, hc, h2⟩ := exists_surfaceDeriv_single_one he p.2
  have h3 : surfaceDeriv e p (EuclideanSpace.single 1 (r / c)) = EuclideanSpace.single 1 r := by
    rw [show EuclideanSpace.single (1 : Fin 2) (r / c) = (r / c) • EuclideanSpace.single 1 1 by
      ext k; fin_cases k <;> simp, map_smul, h2]
    ext k
    fin_cases k <;> simp [hc.ne']
  refine ⟨r / c, div_pos hr hc, h1.trans ?_⟩
  rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, h3]
  rfl

/-- The adapted rotations in another parametrisation. -/
theorem IsAdapted.comp {f : C((𝓡∂ 2).boundary T, OrientedFrameBundle o)} (h : IsAdapted J u i I f)
    (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) :
    IsAdapted J (u ∘ e) i (fun q => I (e q)) (f.comp (boundaryMap e)) := by
  obtain ⟨h1, h2, ξ, hs, h3, h4⟩ := h
  refine ⟨fun p hp => h1 (e p) (disjoint_left.2 fun q hq hb => ?_), fun p => h2 (boundaryMap e p),
    fun p => ξ (e p), isSmoothAlong_comp_iff.2 hs, fun p => h3 (e p), fun p => h4 (boundaryMap e p)⟩
  have h5 := e.symm.continuous.image_connectedComponent_subset (e p) (mem_image_of_mem _ hq)
  rw [e.symm_apply_apply] at h5
  exact disjoint_left.1 hp h5 ((BorderedRiemannSurface.apply_mem_boundary_iff e.symm q).2 hb)

open FarTopology.InstantonClosed (BorderEquiv)

/-- The normal fields and the right-hand sides in another parametrisation. -/
def compEquiv (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (u : T → X)
    (I : T → E →L[ℝ] E) (i : M → X) (he : IsBiholomorphism e) :
    BorderEquiv (normalSections u i I) (normalForms J u I) (pointForms T E)
      (normalSections (u ∘ e) i fun q => I (e q)) (normalForms J (u ∘ e) fun q => I (e q))
      (pointForms S E) where
  unknown := LinearEquiv.funCongrLeft ℝ E e.toEquiv
  rhs :=
    { toFun := fun f q => (f (e q)).comp (surfaceDeriv e q)
      invFun := fun f q => (f (e.symm q)).comp (surfaceDeriv e.symm q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := comp_surfaceDeriv_symm
      right_inv := fun f => comp_surfaceDeriv_symm (e := e.symm) f }
  mem_unknown := fun w => mem_normalSections_comp_iff
  mem_rhs := fun f => mem_normalForms_comp_iff he
  mem_form := fun q => by
    constructor
    · rintro ⟨p, a, h⟩
      exact ⟨e p, a, funext fun w =>
        (congrArg q ((LinearEquiv.funCongrLeft ℝ E e.toEquiv).symm_apply_apply w)).symm.trans
          (congrFun h _)⟩
    · rintro ⟨p, a, rfl⟩
      exact ⟨e.symm p, a, rfl⟩

/-- **The sign of a curve does not depend on its parametrisation**, for any test of frames. -/
theorem _root_.BareCurves.HasSignFor.comp {closes : C(Circle, OrientedFrameBundle o) → Prop}
    {σ : ℤˣ} (h : BareCurves.HasSignFor J i closes u σ) (he : IsBiholomorphism e) :
    BareCurves.HasSignFor J i closes (u ∘ e) σ := by
  obtain ⟨hu, I, f, c, hI, hf, hf', hA, hc, ht⟩ := h
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u := by
    obtain ⟨ξ, hξ, -⟩ := hA.2.2
    exact fun p => (contMDiff_field_iff.1 hξ p).1
  obtain ⟨T0, hT0⟩ := exists_normalForms_eq (J := J) (I := I) hs
  have hD : ∀ r w,
      normalOperator J (u ∘ e) (fun q => I (e q)) r ((compEquiv J u I i he).unknown w) =
        (compEquiv J u I i he).rhs (normalOperator J u I r w) := fun r w =>
    funext fun p => normalOperator_comp he r w p
  refine ⟨fun p v => ?_, fun q => I (e q), f.comp (boundaryMap e), (compEquiv J u I i he).push c,
    hI.comp e, exists_frameVector_comp hf he, fun γ => hf' ((boundaryMap e).comp γ), hA.comp e,
    ?_, ?_⟩
  · rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, surfaceDeriv_turn he]
    exact hu (e p) _
  · exact (compEquiv J u I i he).isComplexFraming_push (fun w _ => hD 1 w) (fun _ => rfl)
      (fun _ => rfl) hc
  · have h1 := (compEquiv J u I i he).transportSign_push (by
      rw [← hT0]
      exact fun w hw w' hw' => sub_mem hw hw') (by rw [← hT0]; exact T0.zero_mem) hD ht
    have h2 : (compEquiv J u I i he).push ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ =
        ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :=
      Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext
        (funext fun j : Fin 0 => j.elim0) rfl))))
    rwa [h2] at h1

/-- **The sign of a curve does not depend on its parametrisation.** -/
theorem HasSign.comp [FiniteDimensional ℝ E] [ConnectedSpace M] {p₀ : OrientedFrameBundle o}
    {s : SpinStructureB o p₀} {σ : ℤˣ} (h : HasSign J u i s σ) (he : IsBiholomorphism e) :
    HasSign J (u ∘ e) i s σ := by
  obtain ⟨hJ, hi, hT, h⟩ := (BareCurves.hasSign_iff_hasSignFor J i u s σ).1 h
  exact (BareCurves.hasSign_iff_hasSignFor J i _ s σ).2
    ⟨hJ, hi, e.symm.toHomeomorph.compactSpace, h.comp he⟩

end Fields

end SkeinCount
