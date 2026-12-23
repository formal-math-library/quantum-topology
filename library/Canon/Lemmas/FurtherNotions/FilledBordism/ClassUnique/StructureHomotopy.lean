import Canon.Lemmas.Checks.FrameBundle.Isometry
import Canon.Lemmas.FusionFieldTheory.Closed.TangentContinuity
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.StructureExtension

/-!
# Joining two structures over a closed set

Let a closed set `C` of a manifold without boundary be a retract of an open neighbourhood. Two
structures over `C` for a classifying pair of the rotation group that give the same orientation are
joined by a family of injective linear maps from all tangent spaces of the manifold to the fibres of
the pair. The family is constant over the part of `C` near which the two structures agree.

## Main definition

* `FurtherNotions.IsPositiveOn`: linear maps that are a structure over a set, for a given orientation.

## Main result

* `FurtherNotions.exists_linearMaps_homotopy`: the family that joins two structures.
-/

open Module Matrix Bundle Topology FusionFieldTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {n : ℕ} [NeZero n] {H : Type} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {o : Manifold.Orientation IM M}
  {L : ∀ m : M, TangentSpace IM m →ₗ[ℝ] V}

/-- A fibrewise injective linear map from the tangent bundle to a Euclidean space has a continuous
left inverse. -/
theorem exists_leftInverse_tangent [FiniteDimensional ℝ V] (hL : ∀ m, Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2) (o : Manifold.Orientation IM M) :
    ∃ Λ : ∀ m : M, V →ₗ[ℝ] TangentSpace IM m, (∀ m v, Λ m (L m v) = v) ∧
      Continuous (fun p : M × V => (⟨p.1, Λ p.1 p.2⟩ : TangentBundle IM M)) ∧
      ∀ m v w, IsEmbeddedFrame o L m v → L m (Λ m w) = ∑ i, inner ℝ (v i) w • v i := by
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  choose s hs using hP.surjective
  have hs' : ∀ m, IsEmbeddedFrame o L m (s m).vec := fun m => by
    have h : IsEmbeddedFrame o L (s m).proj (s m).vec := (s m).2
    rwa [hs] at h
  choose hv b hbo hb using hs'
  let Λ : ∀ m : M, V →ₗ[ℝ] TangentSpace IM m := fun m =>
    ∑ i, (innerSL ℝ ((s m).vec i)).toLinearMap.smulRight (b m i)
  have hΛ : ∀ m w, L m (Λ m w) = ∑ i, inner ℝ ((s m).vec i) w • (s m).vec i := fun m w => by
    simp [Λ, hb]
  have hΛL : ∀ m v, Λ m (L m v) = v := fun m v => hL m ((hΛ m _).trans
    (eq_sum_inner_smul_of_isEmbeddedFrame ⟨hv m, b m, hbo m, hb m⟩ v).symm)
  have hΛv : ∀ m v w, IsEmbeddedFrame o L m v →
      L m (Λ m w) = ∑ i, inner ℝ (v i) w • v i := by
    intro m v w hv'
    rw [eq_sum_inner_smul_of_isEmbeddedFrame hv' (Λ m w)]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • v i) ?_
    obtain ⟨-, c, -, hc⟩ := hv'
    rw [hΛ, ← hc i]
    conv_rhs => rw [eq_sum_inner_smul_of_isEmbeddedFrame ⟨hv m, b m, hbo m, hb m⟩ (c i)]
    simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, real_inner_comm]
  refine ⟨Λ, hΛL, ?_, hΛv⟩
  refine continuous_mk_of_comp_injective hL hLc continuous_fst ?_
  refine (hP.isOpenQuotientMap.prodMap
    (IsOpenQuotientMap.id (X := V))).isQuotientMap.continuous_iff.2 ?_
  have h : Continuous fun z : EmbeddedFrames o L × V =>
      ∑ i, inner ℝ (z.1.vec i) z.2 • z.1.vec i := continuous_finsetSum _ fun i _ => by
    have h1 : Continuous fun z : EmbeddedFrames o L × V => z.1.vec i :=
      (continuous_apply i).comp (EmbeddedFrames.continuous_vec.comp continuous_fst)
    exact (h1.inner continuous_snd).smul h1
  exact h.congr fun z => (hΛv _ _ _ z.1.2).symm

variable {X Q : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

/-- Over the set `C` the linear maps `A` from the tangent spaces to the fibres depend continuously
on the vector, and they carry some positive basis to a frame of the pair. -/
structure IsPositiveOn (φ : Q → (orthonormalFrameBundle n E).TotalSpace)
    (o : Manifold.Orientation IM M) (C : Set M) (g : M → X)
    (A : ∀ x, TangentSpace IM x →ₗ[ℝ] E (g x)) : Prop where
  continuousOn : ContinuousOn (fun v : TangentBundle IM M =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g v.1) (A v.1 v.2)) (TotalSpace.proj ⁻¹' C)
  exists_basis : ∀ x ∈ C, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
    (TangentSpace IM x)) (q : Q), b.orientation = o.toFun x ∧ ∀ i,
      (⟨g x, A x (b i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨OrthonormalFrameB.proj (φ q),
          OrthonormalFrameB.basis (φ q) (Fin.cast finrank_euclideanSpace_fin i)⟩

/-- Every positive basis goes to a positive family. -/
theorem IsPositiveOn.isPositiveFamily {C : Set M} {g : M → X}
    {A : ∀ x, TangentSpace IM x →ₗ[ℝ] E (g x)} (h : IsPositiveOn φ o C g A) {x : M} (hx : x ∈ C)
    {b : Basis (Fin n) ℝ (TangentSpace IM x)}
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    IsPositiveFamily φ fun i => A x (b i) := by
  obtain ⟨b', q, hb', hq⟩ := h.exists_basis x hx
  obtain ⟨B, hB⟩ := Checks.FrameBundle.exists_eq_mk (φ q)
    (congrArg TotalSpace.proj (hq (Fin.cast finrank_euclideanSpace_fin.symm 0))).symm
  let c := b'.reindex (finCongr finrank_euclideanSpace_fin)
  have hc : ∀ i, A x (c i) = B i := fun i => by
    have h1 := hq (Fin.cast finrank_euclideanSpace_fin.symm i)
    rw [hB] at h1
    exact (congrArg (A x) (b'.reindex_apply _ i)).trans (TotalSpace.mk_inj.1 h1)
  refine ⟨q, B, (c.toMatrix b)ᵀ, hB, ?_, fun i => ?_⟩
  · rw [det_transpose, ← Basis.det_apply]
    refine EmbeddedFrames.det_pos_of_orientation_eq (o := o) ?_ hb
    rw [← hb']
    exact congrArg Basis.orientation (by ext i; simp [c])
  · change A x (b i) = _
    conv_lhs => rw [← c.sum_repr (b i), map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, hc]
      rfl

/-- Near a closed set, maps to the fibres over it may be carried to a neighbourhood by a retraction:
they stay positive. -/
theorem eventually_isPositiveFamily (hL : ∀ m, Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2)
    {Λ : ∀ m : M, V →ₗ[ℝ] TangentSpace IM m}
    (hΛ : ∀ m v w, IsEmbeddedFrame o L m v → L m (Λ m w) = ∑ i, inner ℝ (v i) w • v i)
    {C : Set M} {R : M → M} {x₀ : M} (hR : ContinuousAt R x₀) (hx₀ : R x₀ = x₀) {g : M → X}
    {A : ∀ x, TangentSpace IM x →ₗ[ℝ] E (g x)} (h : IsPositiveOn φ o C g A) :
    ∀ᶠ x in 𝓝 x₀, R x ∈ C → ∀ z, IsEmbeddedFrame o L x z →
      IsPositiveFamily φ fun i => A (R x) (Λ (R x) (z i)) := by
  obtain ⟨U, s, hU, hxU, hs, hsU⟩ := EmbeddedFrames.exists_continuousOn_frame (o := o) hL hLc x₀
  let T : M → Matrix (Fin n) (Fin n) ℝ := fun x =>
    Matrix.of fun i k => inner ℝ (s (R x) k) (s x i)
  have hsx : ContinuousAt s x₀ := hs.continuousAt (hU.mem_nhds hxU)
  have hsR : ContinuousAt (fun x => s (R x)) x₀ :=
    ContinuousAt.comp (g := s) (by rwa [hx₀]) hR
  have hT : ContinuousAt (fun x => (T x).det) x₀ := by
    refine (Continuous.matrix_det continuous_id).continuousAt.comp
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => ?_)
    exact (((continuous_apply k).continuousAt.comp hsR)).inner
      ((continuous_apply i).continuousAt.comp hsx)
  have hT₀ : 0 < (T x₀).det := by
    have h1 : T x₀ = 1 := by
      ext i k
      simp only [T, of_apply, hx₀, Matrix.one_apply]
      rw [orthonormal_iff_ite.1 (hsU x₀ hxU).1 k i]
      simp [eq_comm]
    rw [h1, det_one]
    exact one_pos
  filter_upwards [hT.eventually (lt_mem_nhds hT₀), hU.mem_nhds hxU,
    hR.preimage_mem_nhds (hU.mem_nhds (by rwa [hx₀]))] with x hTx hx hRx hRC z hz
  obtain ⟨ρ, -, hρ⟩ := EmbeddedFrames.exists_rotation hz (hsU x hx)
  obtain ⟨-, b, hb, hbs⟩ := hsU (R x) hRx
  have h1 : ∀ i, Λ (R x) (s x i) = ∑ k, T x i k • b k := fun i => hL (R x) (by
    rw [hΛ _ _ _ (hsU (R x) hRx), map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hbs]; rfl)
  have h2 := ((h.isPositiveFamily hRC hb).sum_smul hTx).sum_smul (R := ρ.1.1)
    (by rw [show ρ.1.1.det = 1 from MonoidHom.mem_ker.1 ρ.2]; exact one_pos)
  refine (congrArg (IsPositiveFamily φ) (funext fun j => ?_)).mpr h2
  rw [hρ j, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, map_smul, h1, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => map_smul _ _ _)

variable [TopologicalSpace Q] [MulAction (rotationGroup n) Q] {pr : Q → X}

/-- Two structures over a closed neighbourhood retract `C` that agree near the part of `C` in a
closed set `S` are joined by a family of injective linear maps from the tangent spaces of the whole
manifold to the fibres, which is constant over this part. -/
theorem exists_linearMaps_homotopy [BoundarylessManifold IM M] [T2Space M]
    [SecondCountableTopology M] [FiniteDimensional ℝ V]
    (hφ : IsClassifyingReduction (rotationGroup.inclusion n :
      rotationGroup n →* orthogonalGroup (Fin n) ℝ) pr φ)
    (hL : ∀ x, Injective (L x)) (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2)
    {C S U : Set M} (hC : IsClosed C) (hS : IsClosed S) (hU : IsOpen U) (hCU : C ⊆ U)
    {R : M → M} (hR : ContinuousOn R U) (hRC : MapsTo R U C) (hRid : ∀ x ∈ C, R x = x)
    {g₀ g₁ : M → X} {A₀ : ∀ x, TangentSpace IM x →ₗ[ℝ] E (g₀ x)}
    {A₁ : ∀ x, TangentSpace IM x →ₗ[ℝ] E (g₁ x)} (h₀ : IsPositiveOn φ o C g₀ A₀)
    (h₁ : IsPositiveOn φ o C g₁ A₁)
    (h : ∀ᶠ x in 𝓝ˢ (C ∩ S), x ∈ C → ∀ v,
      (⟨g₀ x, A₀ x v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨g₁ x, A₁ x v⟩) :
    ∃ (g : ℝ × M → X) (A : ∀ z : ℝ × M, TangentSpace IM z.2 →ₗ[ℝ] E (g z)),
      Continuous (fun w : ℝ × TangentBundle IM M =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g (w.1, w.2.1)) (A (w.1, w.2.1) w.2.2)) ∧
      (∀ z, Injective (A z)) ∧
      (∀ t ≤ 0, ∀ x ∈ C, ∀ v, (⟨g (t, x), A (t, x) v⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨g₀ x, A₀ x v⟩) ∧
      (∀ t ≥ 1, ∀ x ∈ C, ∀ v, (⟨g (t, x), A (t, x) v⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨g₁ x, A₁ x v⟩) ∧
      ∀ t, ∀ x ∈ C ∩ S, ∀ v, (⟨g (t, x), A (t, x) v⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨g₀ x, A₀ x v⟩ := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  obtain ⟨Λ, hΛL, hΛc, hΛ⟩ := exists_leftInverse_tangent hL hLc o
  -- the two structures, as one family of two members
  let G : Bool → M → X := fun j => match j with
    | false => g₀
    | true => g₁
  let A' : ∀ (j : Bool) x, TangentSpace IM x →ₗ[ℝ] E (G j x) := fun j => match j with
    | false => A₀
    | true => A₁
  have hA' : ∀ j, IsPositiveOn φ o C (G j) (A' j) := fun j => match j with
    | false => h₀
    | true => h₁
  have hRx : ∀ x ∈ C, ContinuousAt R x := fun x hx => hR.continuousAt (hU.mem_nhds (hCU hx))
  -- neighbourhoods of `C`, where the structures stay positive, and of its part in `S`
  obtain ⟨O, hO, hCO, hOp⟩ := eventually_nhdsSet_iff_exists.1
    (eventually_nhdsSet_iff_forall.2 fun x hx => Filter.Eventually.and (hU.mem_nhds (hCU hx))
      (Filter.eventually_all.2 fun j : Bool =>
        eventually_isPositiveFamily hL hLc hΛ (hRx x hx) (hRid x hx) (hA' j)))
  obtain ⟨O', hO', hSO', hO'h⟩ := eventually_nhdsSet_iff_exists.1
    (eventually_nhdsSet_iff_forall.2 fun x (hx : x ∈ C ∩ S) =>
      (hRx x hx.1).eventually (by
        rw [hRid x hx.1]
        exact eventually_nhdsSet_iff_forall.1 h x hx))
  let K : Set (ℝ × M) := {y | y.2 ∈ C ∧ (y.1 ≤ 0 ∨ 1 ≤ y.1 ∨ y.2 ∈ S)}
  let W : Set (ℝ × M) := {y | y.2 ∈ O ∧ (y.1 < 1 / 2 ∨ 1 / 2 < y.1 ∨ y.2 ∈ O')}
  have hK : IsClosed K := (hC.preimage continuous_snd).inter
    ((isClosed_le continuous_fst continuous_const).union
      ((isClosed_le continuous_const continuous_fst).union (hS.preimage continuous_snd)))
  have hW : IsOpen W := (hO.preimage continuous_snd).inter
    ((isOpen_lt continuous_fst continuous_const).union
      ((isOpen_lt continuous_const continuous_fst).union (hO'.preimage continuous_snd)))
  have hKW : K ⊆ W := fun y hy => ⟨hCO hy.1, hy.2.imp (fun h => by linarith)
    (Or.imp (fun h => by linarith) fun h => hSO' ⟨hy.1, h⟩)⟩
  let c : ℝ × M → Bool := fun y => decide (1 / 2 ≤ y.1)
  let F : Bool → (ℝ × M) × V → TotalSpace (EuclideanSpace ℝ (Fin n)) E := fun j w =>
    ⟨G j (R w.1.2), A' j (R w.1.2) (Λ (R w.1.2) w.2)⟩
  have hF : ∀ j, ContinuousOn (F j) (Prod.fst ⁻¹' W) := fun j =>
    (hA' j).continuousOn.comp (hΛc.comp_continuousOn ((hR.comp
      (continuous_snd.comp continuous_fst).continuousOn fun w hw => (hOp _ hw.1).1).prodMk
        continuousOn_snd)) fun w hw => hRC (hOp _ hw.1).1
  have hFc : ContinuousOn (fun w => F (c w.1) w) (Prod.fst ⁻¹' W) := by
    intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    have hFw : ∀ j, ContinuousAt (F j) w := fun j =>
      (hF j).continuousAt ((hW.preimage continuous_fst).mem_nhds hw)
    have ht : ContinuousAt (fun w : (ℝ × M) × V => w.1.1) w := by fun_prop
    rcases hw.2 with h1 | h1 | h1
    · refine (hFw false).congr ?_
      filter_upwards [ht.eventually (gt_mem_nhds h1)] with w' hw'
      exact congrArg (F · w') (decide_eq_false (not_le.2 hw')).symm
    · refine (hFw true).congr ?_
      filter_upwards [ht.eventually (lt_mem_nhds h1)] with w' hw'
      exact congrArg (F · w') (decide_eq_true hw'.le).symm
    · refine (hFw false).congr ?_
      filter_upwards [(hO'.preimage (continuous_snd.comp continuous_fst)).mem_nhds h1,
        (hO.preimage (continuous_snd.comp continuous_fst)).mem_nhds hw.1] with w' hw' hwO
      cases c w'.1
      · rfl
      · exact hO'h _ hw' (hRC (hOp _ hwO).1) _
  have hchart : ∀ y : ℝ × M, ∃ e : OpenPartialHomeomorph (ℝ × M) (Fin (n + 1) → ℝ),
      y ∈ e.source := by
    intro y
    obtain ⟨e, he, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := IM) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
      (BoundarylessManifold.isInteriorPoint (x := y.2)) Filter.univ_mem
    exact ⟨((OpenPartialHomeomorph.refl ℝ).prod e).transHomeomorph
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp [add_comm])).toHomeomorph,
        mem_univ _, he⟩
  obtain ⟨g, B, hBc, hBi, hBK⟩ := exists_linearMaps_eqOn (B := ℝ × M) hφ hL hLc hchart
    ⟨Prod.snd, continuous_snd⟩ hK hW hKW (g := fun y => G (c y) (R y.2))
    (A := fun y => (A' (c y) (R y.2)).comp (Λ (R y.2))) hFc fun y hy z hz => by
      have h2 : IsEmbeddedFrame o L z.proj z.vec := z.2
      rw [hz] at h2
      exact (hOp y.2 hy.1).2 (c y) (hRC (hOp y.2 hy.1).1) z.vec h2
  have key : ∀ y ∈ K, ∀ v, (⟨g y, B y (L y.2 v)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨G (c y) y.2, A' (c y) y.2 v⟩ := by
    intro y hy v
    have h1 : ∀ x, x = y.2 → (⟨G (c y) x, A' (c y) x (Λ x (L y.2 v))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨G (c y) y.2, A' (c y) y.2 v⟩ := by
      rintro _ rfl
      rw [hΛL]
    exact (hBK y hy v).trans (h1 _ (hRid _ hy.1))
  refine ⟨g, fun y => (B y).comp (L y.2), ?_, fun y => ?_, fun t ht x hx v => ?_,
    fun t ht x hx v => ?_, fun t x hx v => ?_⟩
  · exact hBc.comp ((continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp
      continuous_snd)).prodMk (hLc.comp continuous_snd))
  · exact (injective_iff_map_eq_zero _).2 fun v hv => hBi y v hv
  · exact (key (t, x) ⟨hx, Or.inl ht⟩ v).trans (congrArg (fun j => (⟨G j x, A' j x v⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)) (decide_eq_false (by linarith)))
  · exact (key (t, x) ⟨hx, Or.inr (Or.inl ht)⟩ v).trans (congrArg (fun j => (⟨G j x, A' j x v⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)) (decide_eq_true (by linarith)))
  · refine (key (t, x) ⟨hx.1, Or.inr (Or.inr hx.2)⟩ v).trans ?_
    cases c (t, x)
    · rfl
    · exact (h.self_of_nhdsSet x hx hx.1 v).symm

end FurtherNotions
