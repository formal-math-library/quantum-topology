import Canon.Lemmas.FusionFieldTheory.Closed.Manifold
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.FurtherNotions.FilledBordism.EquivariantExtension

/-!
# Every embedded oriented bordism has a structure

For every classifying pair of the inclusion of `SO(n)` in `O(n)`, an oriented `n`-manifold without
boundary, embedded as the manifold of a bordism, carries a structure for this pair that sends
positive bases to frames of the pair.  The manifold need not be compact: a bordism is open at the
outer ends of its box.  For closed manifolds this is `FusionFieldTheory.exists_strSimplex_range`.

## Main results

* `FurtherNotions.exists_classifyingMap_of_equivariant`: an equivariant map on the oriented
  orthonormal frames of an immersed manifold is a map to the base with linear maps to the fibres.
* `FurtherNotions.exists_strSimplex_of_isEmbedding`: the statement.
-/

open Bundle Module Set Topology Filter CategoryTheory Opposite Simplicial HigherBord
  FusionFieldTheory
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherNotions

variable {n : ℕ} [NeZero n] {H : Type} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {o : Manifold.Orientation IM M} {L : ∀ m : M, TangentSpace IM m →ₗ[ℝ] V}

/-- An equivariant map `f` from the oriented orthonormal frames of an immersed manifold to the
total space of a classifying pair is a continuous map to the base of the pair with linear maps to
the fibres: a vector with the coordinates `⟪v i, u⟫` in a frame `v` goes to the vector with these
coordinates in the frame that `f` assigns to `v`. -/
theorem exists_classifyingMap_of_equivariant
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (hL : ∀ m, Function.Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2)
    (f : C(EmbeddedFrames o L, Q))
    (hf : ∀ (g : Matrix.rotationGroup n) z, f (g • z) = g • f z) :
    ∃ (g : M → X) (A : ∀ m, V →ₗ[ℝ] E (g m)), Continuous g ∧
      Continuous (fun z : M × V => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g z.1) (A z.1 z.2)) ∧
      ∀ (z : EmbeddedFrames o L) (v : V),
        (⟨g (EmbeddedFrames.proj z), A (EmbeddedFrames.proj z) v⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨OrthonormalFrameB.proj (φ (f z)),
          ∑ i, inner ℝ (EmbeddedFrames.vec z i) v • OrthonormalFrameB.basis (φ (f z)) i⟩ := by
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let F : EmbeddedFrames o L → OrthonormalFrameB n E := fun z => φ (f z)
  have hFc : Continuous F := hφ.2.2.1.comp f.continuous
  have hFg : ∀ (g : Matrix.rotationGroup n) z, F (g • z) = g.1 • F z := fun g z => by
    change φ (f (g • z)) = _
    rw [hf, hφ.2.2.2.2]
    rfl
  let T : EmbeddedFrames o L → V → TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
    fun z v => ⟨(F z).proj, ∑ i, inner ℝ (EmbeddedFrames.vec z i) v • (F z).basis i⟩
  have hTinv : ∀ (g : Matrix.rotationGroup n) z v, T (g • z) v = T z v := by
    intro g z v
    simp only [T, EmbeddedFrames.vec_smul]
    rw [hFg]
    exact mk_sum_inner_smul_basis_smul g.1 (F z) (EmbeddedFrames.vec z) v
  choose z₀ hz₀ using fun m => hP.surjective m
  have hT₀ : ∀ z v, T (z₀ (EmbeddedFrames.proj z)) v = T z v := fun z v => by
    obtain ⟨g, hg⟩ := hP.exists_smul_eq (hz₀ (EmbeddedFrames.proj z))
    exact (hTinv g (z₀ (EmbeddedFrames.proj z)) v).symm.trans (by rw [hg])
  have hA : ∀ m v, T (z₀ m) v = ⟨(F (z₀ m)).proj, (∑ i, ((innerSL ℝ
      (EmbeddedFrames.vec (z₀ m) i)).toLinearMap).smulRight ((F (z₀ m)).basis i)) v⟩ :=
    fun m v => congrArg (TotalSpace.mk _) (by simp)
  refine ⟨fun m => (F (z₀ m)).proj, fun m => ∑ i, ((innerSL ℝ
    (EmbeddedFrames.vec (z₀ m) i)).toLinearMap).smulRight ((F (z₀ m)).basis i), ?_, ?_,
    fun z v => (hA _ v).symm.trans (hT₀ z v)⟩
  · rw [hP.isOpenQuotientMap.isQuotientMap.continuous_iff]
    exact (OrthonormalFrameB.continuous_proj.comp hFc).congr fun z =>
      (congrArg TotalSpace.proj (hT₀ z 0)).symm
  · refine continuous_iff_continuousAt.2 fun w₀ => ?_
    obtain ⟨c, hc, -⟩ := hP w₀.1
    let O : Set (M × V) := Prod.fst ⁻¹' c.baseSet
    have hO : IsOpen O := c.open_baseSet.preimage continuous_fst
    let s : O → EmbeddedFrames o L := fun w => c.toOpenPartialHomeomorph.symm (w.1.1, 1)
    have hs : ∀ w : O, EmbeddedFrames.proj (s w) = w.1.1 := fun w => c.proj_symm_apply' w.2
    have hsc : Continuous s := c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
      fun w => c.mem_target.2 w.2
    have hloc : Continuous fun w : O => T (s w) w.1.2 :=
      continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ
        (f := fun w : O => (F (s w)).proj)
        (OrthonormalFrameB.continuous_proj.comp (hFc.comp hsc))
        (fun i _ => (((continuous_apply i).comp (EmbeddedFrames.continuous_vec.comp hsc))).inner
          (continuous_snd.comp continuous_subtype_val))
        (fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp (hFc.comp hsc))
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨w₀, hc⟩ : O))).1
      (hloc.continuousAt.congr (Eventually.of_forall fun w => ?_))
    have h : T (s w) w.1.2 = T (z₀ w.1.1) w.1.2 := by
      rw [← hs w]
      exact (hT₀ _ _).symm
    exact h.trans (hA _ _)

omit [NeZero n] [IsManifold IM ∞ M] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- Continuous linear maps to the fibres, injective on the tangent spaces, are a structure on a
bordism on the image of an embedded manifold, compact or not: its graph sends the image of a
tangent vector to its value. -/
theorem exists_strSimplex_of_isEmbedding_of_linearMaps {K : Fin n → ℕ} {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hemb : IsEmbedding j)
    (hd : ∀ m, Function.Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m))
    (τ : PBordSimplex r n n K 0)
    (hτM : τ.M = range fun m => ((j m).1, (j m).2, ExtSimplex.vertex 0))
    {g : M → X} (A : ∀ m, ((Fin r → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] E (g m)) (hg : Continuous g)
    (hA : Continuous fun z : M × ((Fin r → ℝ) × (Fin n → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g z.1) (A z.1 z.2))
    (hker : ∀ m v, A m (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v) = 0 → v = 0) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n K 0, σ.toPBordSimplex = τ ∧
      ∀ m v, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
          extendZeroProd r n (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v)),
        (⟨g m, A m (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf := by
  classical
  have hmem : ∀ m, ((j m).1, (j m).2, ExtSimplex.vertex 0) ∈ τ.M := fun m =>
    hτM ▸ mem_range_self m
  let D : ∀ m, TangentSpace IM m →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun m =>
    (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m).toLinearMap
  -- the points of the bordism
  have hinc : IsEmbedding fun u : (Fin r → ℝ) × (Fin n → ℝ) =>
      ((u.1, u.2, ExtSimplex.vertex 0) : Total r n 0) :=
    IsEmbedding.of_leftInverse (f := fun u : Total r n 0 => (u.1, u.2.1)) (fun _ => rfl)
      (by fun_prop) (by fun_prop)
  let Φ : M ≃ₜ τ.M := (hinc.comp hemb).toHomeomorph.trans (Homeomorph.setCongr hτM.symm)
  have hΦ : ∀ y : τ.M, (((j (Φ.symm y)).1, (j (Φ.symm y)).2, ExtSimplex.vertex 0) : Total r n 0) =
      y := fun y => congrArg Subtype.val (Φ.apply_symm_apply y)
  have hDv : ∀ m v, D m v ∈ verticalSpace τ.M ((j m).1, (j m).2, ExtSimplex.vertex 0) :=
    fun m v => τ.mfderiv_mem_verticalSpace hmem (hj.mdifferentiableAt (by simp)) v
  have hrange : ∀ y : τ.M, LinearMap.range (D (Φ.symm y)) = verticalSpace τ.M y := by
    intro y
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact hΦ y ▸ hDv _ v
    · rw [LinearMap.finrank_range_of_inj (f := D (Φ.symm y)) (hd _),
        τ.finrank_verticalSpace y.2]
      exact finrank_euclideanSpace_fin
  let triv₀ : ∀ y : τ.M, verticalSpace τ.M y →ₗ[ℝ] E (g (Φ.symm y)) := fun y =>
    (A (Φ.symm y)).comp (Submodule.subtype _)
  have hinj₀ : ∀ y, Function.Injective (triv₀ y) := fun y => by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨v, hv⟩ := (hrange y).ge w.2
    have hv0 : v = 0 := hker _ v ((congrArg (A (Φ.symm y)) hv).trans hw)
    exact Subtype.ext (hv.symm.trans (hv0 ▸ map_zero _))
  let triv : ∀ y : τ.M, verticalSpace τ.M y ≃ₗ[ℝ] E (g (Φ.symm y)) := fun y =>
    have e := ((trivializationAt (EuclideanSpace ℝ (Fin n)) E (g (Φ.symm y))).linearEquivAt ℝ
      (g (Φ.symm y)) (mem_baseSet_trivializationAt _ _ _))
    have : FiniteDimensional ℝ (E (g (Φ.symm y))) := e.symm.finiteDimensional
    LinearEquiv.ofInjectiveOfFinrankEq (triv₀ y) (hinj₀ y) ((τ.finrank_verticalSpace y.2).trans
      (e.finrank_eq.trans finrank_euclideanSpace_fin).symm)
  have hcont : Continuous fun q : verticalBundle τ.M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g (Φ.symm ⟨q.1.1, q.2.1⟩))
        (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :=
    hA.comp ((Φ.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  refine ⟨StrSimplex.ofContinuous τ (fun y => g (Φ.symm y)) (hg.comp Φ.symm.continuous) triv hcont,
    rfl, fun m v => ⟨⟨((Φ m).1, D m v), (Φ m).2, hDv m v⟩, Prod.ext rfl ?_⟩⟩
  change (⟨g (Φ.symm (Φ m)), A (Φ.symm (Φ m)) _⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = _
  rw [Φ.symm_apply_apply]
  rfl

/-- The statement below for a manifold over a model with vector space `ℝ^n`. -/
private theorem exists_strSimplex_of_isEmbedding_euclidean [BoundarylessManifold IM M]
    {K : Fin n → ℕ}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (o : Manifold.Orientation IM M) {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hemb : IsEmbedding j)
    (hd : ∀ m, Function.Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m))
    (τ : PBordSimplex r n n K 0)
    (hτM : τ.M = range fun m => ((j m).1, (j m).2, ExtSimplex.vertex 0)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n K 0, σ.toPBordSimplex = τ ∧
      ∀ m, ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace IM m),
        b.orientation = o.toFun m →
        Orthonormal ℝ (fun i => euclid r n
          (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i))) →
        ∃ q : Q, ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
            (extendZero r (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).1,
              (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).2)),
            (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf := by
  have : ContinuousSMul (Matrix.rotationGroup n) Q := hφ.1.continuousSMul
  have := hφ.2.1.1
  have : T2Space M := hemb.t2Space
  have : SecondCountableTopology M := hemb.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace M := hemb.metrizableSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  let L : ∀ m : M, TangentSpace IM m →ₗ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin n) := fun m =>
    (euclid r n).toLinearEquiv.toLinearMap.comp
      (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m).toLinearMap
  have hL : ∀ m, Function.Injective (L m) := fun m => (euclid r n).injective.comp (hd m)
  have hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2 :=
    (euclid r n).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))).continuous).comp (hj.continuous_tangentMap (by simp)))
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  have hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin n → ℝ), x ∈ c.source := by
    intro x
    obtain ⟨c, hxc, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := IM) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
      (BoundarylessManifold.isInteriorPoint (x := x)) Filter.univ_mem
    exact ⟨c.transHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph, hxc⟩
  obtain ⟨f, hf⟩ := exists_continuousMap_smul_of_secondCountable hP hchart hφ.2.1.2
  obtain ⟨g, A, hg, hA, hfr⟩ := exists_classifyingMap_of_equivariant hφ hL hLc f hf
  -- a positive basis with an orthonormal image goes to a frame of the pair
  have key : ∀ m (b : Basis (Fin n) ℝ (TangentSpace IM m)),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m →
      Orthonormal ℝ (fun i => L m (b i)) →
        ∃ q : Q, ∀ i, (⟨g m, A m (L m (b i))⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨(φ q).proj, (φ q).basis i⟩ := by
    intro m b hb horth
    let z : EmbeddedFrames o L :=
      EmbeddedFrames.mk m (fun i => L m (b i)) ⟨horth, b, hb, fun _ => rfl⟩
    refine ⟨f z, fun i => (hfr z (L m (b i))).trans (congrArg (TotalSpace.mk _) ?_)⟩
    change ∑ k, inner ℝ (L m (b k)) (L m (b i)) • (φ (f z)).basis k = _
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, horth.1 i, one_pow, one_smul]
    · intro k _ hk
      rw [horth.2 hk, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨σ, hσ, hgr⟩ := exists_strSimplex_of_isEmbedding_of_linearMaps hj hemb hd τ hτM
    (fun m => (A m).comp (euclid r n).toLinearEquiv.toLinearMap) hg
    (hA.comp (continuous_fst.prodMk ((euclid r n).continuous.comp continuous_snd)))
    fun m v hv => by
      obtain ⟨z, rfl⟩ := hP.surjective m
      obtain ⟨horth, b, hb, hbv⟩ := z.2
      obtain ⟨q, hq⟩ := key _ b hb (by rw [funext hbv]; exact horth)
      exact eq_zero_of_map_eq_zero b ((A _).comp (L _)) (φ q).basis.toBasis
        (fun i => (hq i).trans (by simp)) hv
  refine ⟨σ, hσ, fun m b hb horth => ?_⟩
  obtain ⟨q, hq⟩ := key m (b.reindex (finCongr finrank_euclideanSpace_fin))
    ((congrArg Basis.orientation (by ext i; simp)).trans hb)
    ((congrArg (Orthonormal ℝ) (funext fun i => congrArg (L m) (b.reindex_apply _ i))).mpr
      (horth.comp _ (finCongr finrank_euclideanSpace_fin).symm.injective))
  refine ⟨q, fun i => ?_⟩
  have h := hgr m (b i)
  have h2 := hq (Fin.cast finrank_euclideanSpace_fin i)
  rw [Basis.reindex_apply] at h2
  exact h2 ▸ h

omit [NeZero n] in
/-- A basis of a tangent space of the target that is positive comes from a positive basis, under a
map that preserves orientation. -/
theorem orientation_map_symm_of_preservesAt {F G N : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N] (hF : finrank ℝ F = n)
    {o' : Manifold.Orientation J N} {f : M → N} {x : M} (h : o.PreservesAt o' f x)
    (A : TangentSpace IM x ≃ₗ[ℝ] TangentSpace J (f x)) (hA : ∀ v, A v = mfderiv IM J f x v)
    {b : Basis (Fin n) ℝ (TangentSpace J (f x))}
    (hb : (b.reindex (finCongr hF.symm)).orientation = o'.toFun (f x)) :
    ((b.map A.symm).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun x := by
  obtain ⟨B, hB, hBo⟩ := h
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  have h1 := (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin hF A.finrank_eq
    (b.map A.symm) b A).2 (by
      simp only [Basis.map_apply, LinearEquiv.apply_symm_apply]
      exact b.det_self.symm ▸ one_pos)
  exact (Orientation.map _ A).injective
    ((Orientation.reindex ℝ (TangentSpace J (f x)) (finCongr A.finrank_eq)).injective
      (h1.trans (hb.trans hBo.symm)))

omit [ChartedSpace H M] [IsManifold IM ∞ M] in
/-- **Every embedded oriented bordism has a structure.** A bordism whose manifold is the image of
an embedded oriented manifold of dimension `n` without boundary has, for every classifying pair, a
structure that sends every positive basis with an orthonormal image to a frame of the pair. -/
theorem exists_strSimplex_of_isEmbedding {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [ChartedSpace G M]
    [IsManifold J ∞ M] [BoundarylessManifold J M] (hF : finrank ℝ F = n) {K : Fin n → ℕ}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (o : Manifold.Orientation J M) {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff J 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hemb : IsEmbedding j)
    (hd : ∀ m, Function.Injective (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m))
    (τ : PBordSimplex r n n K 0)
    (hτM : τ.M = range fun m => ((j m).1, (j m).2, ExtSimplex.vertex 0)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n K 0, σ.toPBordSimplex = τ ∧
      ∀ m, ∀ b : Basis (Fin n) ℝ (TangentSpace J m),
        (b.reindex (finCongr hF.symm)).orientation = o.toFun m →
        Orthonormal ℝ (fun i => euclid r n
          (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i))) →
        ∃ q : Q, ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
            (extendZero r (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).1,
              (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).2)),
            (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈
              σ.graphInf := by
  let e : F ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (hF.trans finrank_euclideanSpace_fin.symm)
  let J' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) G := J.transContinuousLinearEquiv e
  let D : M ≃ₘ^∞⟮J, J'⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv J M e
  have : BoundarylessManifold J' M := ⟨fun x => by
    have h : extChartAt J x x ∈ interior (range J) := BoundarylessManifold.isInteriorPoint (x := x)
    change e (extChartAt J x x) ∈ interior (range (e ∘ J))
    rw [range_comp]
    exact (e.toHomeomorph.image_interior (range J)).subset (mem_image_of_mem e h)⟩
  have hD : ∀ x, Function.Bijective (mfderiv J' J D.symm x) := fun x =>
    (D.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let o' : Manifold.Orientation J' M := o.comap D.symm (D.symm.contMDiff.of_le (by simp)) hD
  have hchain : ∀ x v, mfderiv J' 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x v =
      mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (mfderiv J' J D.symm x v) := fun x v => by
    have h := mfderiv_comp (I := J') (I' := J) (I'' := 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))) x
      (g := j) (f := D.symm) (hj.mdifferentiableAt (by simp))
      (D.symm.contMDiff.mdifferentiableAt (by simp))
    exact congrArg (fun A => A v) h
  obtain ⟨σ, hσ, h⟩ := exists_strSimplex_of_isEmbedding_euclidean (IM := J') hφ o'
    ((ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left e).2 hj) hemb
    (fun x v w hvw => (hD x).injective (hd x ((hchain x v).symm.trans (hvw.trans (hchain x w)))))
    τ hτM
  refine ⟨σ, hσ, fun m b hb horth => ?_⟩
  let A : TangentSpace J' m ≃ₗ[ℝ] TangentSpace J m :=
    LinearEquiv.ofBijective (mfderiv J' J D.symm m).toLinearMap (hD m)
  have hA : ∀ i, mfderiv J' 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (A.symm (b i)) =
      mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i) := fun i =>
    (hchain m _).trans (congrArg _ (A.apply_symm_apply (b i)))
  have hb' : ∀ i, ((b.map A.symm).reindex (finCongr finrank_euclideanSpace_fin.symm)) i =
      A.symm (b (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i)) := fun i => by
    rw [Basis.reindex_apply, Basis.map_apply]
    rfl
  obtain ⟨q, hq⟩ := h m ((b.map A.symm).reindex (finCongr finrank_euclideanSpace_fin.symm))
    (orientation_map_symm_of_preservesAt hF (Manifold.Orientation.preserves_comap o _ _ hD m) A
      (fun _ => rfl) hb) (by
    simp only [hb', hA]
    exact horth.comp _ (Fin.cast_injective (finrank_euclideanSpace_fin (𝕜 := ℝ))))
  refine ⟨q, fun i => ?_⟩
  have h1 := hq (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm i)
  rw [hb', hA] at h1
  exact h1

end FurtherNotions
