/-
Small parts of four-orbifolds in cylinders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Descent
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Insert
import Canon.Lemmas.FurtherProofs.Orbifold.LocalQuotient
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Axis

/-!
# Parts of cylinders

Let the moves near a point of a four-orbifold change signs of coordinates, and let its stratum be
more than a single point.  Then a neighbourhood of the point, with its metric and a bundle of
quaternion algebras, is a part of a cylinder which is changed on a compact set.  The slice of the
cylinder is a quotient of the three-sphere.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_twin`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter Metric Module

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The determinant of the values of linear forms at the images of vectors. -/
private theorem det_apply_linear {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin n) ℝ V) (c : V →ₗ[ℝ] V) (w : Fin n → V) (β : Fin n → V →ₗ[ℝ] ℝ) :
    (Matrix.of fun i j => β j (c (w i))).det = c.det * (Matrix.of fun i j => β j (w i)).det := by
  have key (c : V →ₗ[ℝ] V) : Matrix.of (fun i j => β j (c (w i))) =
      (LinearMap.toMatrix b b c * b.toMatrix w).transpose * .of fun k j => β j (b k) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← b.sum_repr (c (w i)), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [← LinearMap.toMatrix_mulVec_repr b b c (w i), Matrix.mulVec, dotProduct,
      Basis.toMatrix_apply, mul_comm]
  have h1 := congrArg Matrix.det (key .id)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, LinearMap.det_toMatrix,
    LinearMap.det_id, one_mul] at h1
  rw [key, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, LinearMap.det_toMatrix, mul_assoc,
    ← h1]
  rfl

/-- The orientation of a composite changes with the determinant of a linear map in the middle. -/
private theorem det_derivMatrix_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {n : ℕ}
    (T : InstantonKnot.MetricFrame I M n) (T' : InstantonKnot.MetricFrame J N n)
    {f : M → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → N} {y : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f y)
    (hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J g 0) (hy : f y = 0)
    (c : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (T.derivMatrix T' (fun u => g (c (f u))) y).det =
      c.det * (T.derivMatrix T' (fun u => g (f u)) y).det := by
  set f₁ : E →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f y
  set g₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] E' := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J g 0
  let β (j : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    (T'.coeff j (g 0) : E' →ₗ[ℝ] ℝ) ∘ₗ g₁.toLinearMap
  have key (c : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      T.derivMatrix T' (fun u => g (c (f u))) y = .of fun i j => β j (c (f₁ (T.frame i y))) := by
    ext i j
    have h0 : c (f y) = 0 := by rw [hy, map_zero]
    have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J g (c (f y)) g₁ := by
      rw [h0]
      exact hg.hasMFDerivAt
    have h2 : (mfderiv I J (fun u => g (c (f u))) y : E →L[ℝ] E') = g₁.comp (c.comp f₁) :=
      (h1.comp y (c.hasFDerivAt.hasMFDerivAt.comp y hf.hasMFDerivAt)).mfderiv
    exact (congrArg (fun L : E →L[ℝ] E' => (T'.coeff j (g (c (f y))) : E' →ₗ[ℝ] ℝ)
      (L (T.frame i y))) h2).trans (congrArg (fun z => (T'.coeff j (g z) : E' →ₗ[ℝ] ℝ)
        (g₁ (c (f₁ (T.frame i y))))) h0)
  exact (congrArg Matrix.det (key c)).trans ((det_apply_linear
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis c _ β).trans
      (congrArg (c.det * Matrix.det ·) (key (.id ℝ _)).symm))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {T : MetricFrame I M 4}

/-- **Small parts of four-orbifolds are parts of cylinders** which are changed on a compact set,
with their metrics and bundles. -/
theorem QuaternionBundle.exists_twin (F : QuaternionBundle T) (hM : IsSharp I M) {x : M}
    (hx : ¬IsClopenOnStrata I {x}) (hx' : HasSignChart 4 I x) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : OrbifoldSpace (𝓡 3) Y) (_ : IsNearlyDouble (𝓡 3) Y) (T₀ : MetricFrame (𝓡 3) Y 3)
      (F₀ : QuaternionBundle T₀) (S : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4)
      (G : QuaternionBundle S) (K : Set (ℝ × Y)) (hK : IsClosed K)
      (j : OpenPartialHomeomorph M (ℝ × Y)), IsCompact K ∧
        F₀.cylinder.toMetricBundle.IsIdentification G.toMetricBundle (.ofSet Kᶜ hK.isOpen_compl) ∧
        x ∈ j.source ∧ F.toMetricBundle.IsIdentification G.toMetricBundle j := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, G, U, P, h⟩ := F.exists_isLocalQuotient x
  have := h.finite
  obtain ⟨v, hv0, hv⟩ := h.exists_fixed hx
  -- a direction which all rotations keep
  obtain ⟨e, he⟩ : ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ g : G, g.1 e = e :=
    ⟨⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]⟩, fun g => by rw [map_smul, hv]⟩
  obtain ⟨Y, _, _, _, _, _, T₀, F₀, ψ, R, hψ, hRm, hR, hRU⟩ :=
    exists_axisQuotient (h.involutive hx') he h.mul_apply h.apply_mul
  obtain ⟨θ, hθs, hθ0, hθ, hθ', hθg⟩ := exists_axisChart (n := 3) e
  let χ (c : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
      OpenPartialHomeomorph (Cover I M) (ℝ × Cover (𝓡 3) Y) :=
    ((φ.trans c.toHomeomorph.toOpenPartialHomeomorph).trans θ).trans
      ((Homeomorph.refl ℝ).prodCongr ψ.toHomeomorph).toOpenPartialHomeomorph
  have hχs (c) : (χ c).source = φ.source := by
    ext
    simp [χ, hθs]
  have hχ (c) : ContMDiffOn I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (χ c) (χ c).source :=
    ((contMDiff_id.prodMap ψ.contMDiff).comp (hθ.comp c.contDiff.contMDiff)).comp_contMDiffOn
      (h.contMDiffOn.mono (hχs c).le)
  have hχ' (c) : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ (χ c).symm (χ c).target :=
    (((h.contMDiffOn_symm.comp' (s := univ) c.symm.contDiff.contMDiff.contMDiffOn).comp' hθ').comp'
      (s := univ) (contMDiff_id.prodMap ψ.symm.contMDiff).contMDiffOn).mono
        fun z hz => ⟨trivial, hz.2.1, trivial, hz.2.2.2⟩
  have hxχ (c) : lift x ∈ (χ c).source := (hχs c).ge h.lift_mem
  -- the orientation is kept after a reflection
  obtain ⟨c, hc, hd⟩ : ∃ c : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ (g : G) v, c (g.1 v) = g.1 (c v)) ∧
        0 < (T.cover.derivMatrix T₀.cylinder.cover (χ c) (lift x)).det := by
    have h1 : (T.cover.derivMatrix T₀.cylinder.cover (χ (.refl ℝ _)) (lift x)).det ≠ 0 :=
      InstantonKnot.MetricFrame.det_derivMatrix_ne_zero (g := (χ (.refl ℝ _)).symm)
        (((hχ _).contMDiffAt ((χ _).open_source.mem_nhds (hxχ _))).mdifferentiableAt (by simp))
        (((hχ' _).contMDiffAt ((χ _).open_target.mem_nhds
          ((χ _).map_source (hxχ _)))).mdifferentiableAt (by simp))
        (mem_of_superset ((χ _).open_source.mem_nhds (hxχ _)) fun u hu => (χ _).left_inv hu)
    obtain h1 | h1 := h1.lt_or_gt
    · refine ⟨(ℝ ∙ (e : EuclideanSpace ℝ (Fin 4))).reflection, fun g v => ?_, ?_⟩
      · have h2 := g.1.inner_map_map (e : EuclideanSpace ℝ (Fin 4)) v
        rw [he] at h2
        rw [Submodule.reflection_singleton_apply, Submodule.reflection_singleton_apply, h2, map_sub,
          map_nsmul, map_smul, he]
      · refine (mul_pos_of_neg_of_neg ?_ h1).trans_eq (det_derivMatrix_linear T.cover
          T₀.cylinder.cover (f := φ) (g := fun v => Prod.map id ψ (θ v)) ?_ ?_ h.apply_lift
            ((ℝ ∙ (e : EuclideanSpace ℝ (Fin 4))).reflection.toContinuousLinearEquiv :
              EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))).symm
        · refine ((Submodule.det_reflection _).trans ?_).trans_lt neg_one_lt_zero
          rw [Submodule.finrank_orthogonal_span_singleton (n := 3) (ne_zero_of_mem_unit_sphere e)]
          norm_num
        · exact (h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds h.lift_mem)).mdifferentiableAt
            (by simp)
        · exact ((contMDiff_id.prodMap ψ.contMDiff).comp hθ).mdifferentiable (by simp) 0
    · exact ⟨.refl ℝ _, fun _ _ => rfl, h1⟩
  -- the fibres of the projection and the fibres of the bundle
  have hθi {v w} : θ v = θ w ↔ v = w := θ.injOn.eq_iff (hθs.ge trivial) (hθs.ge trivial)
  have hθG (g : G) (v) : θ (g.1 v) = ((θ v).1, sphereEquiv g.1 (θ v).2) := hθg g.1 (he g) v
  have hχp {u v : Cover I M} (hu : u ∈ φ.source) (hv : v ∈ φ.source) :
      ((χ c u).1, proj (χ c u).2) = ((χ c v).1, proj (χ c v).2) ↔ proj u = proj v := by
    rw [h.proj_eq_iff hu hv, Prod.ext_iff]
    refine (and_congr_right' (hψ _ _)).trans ⟨fun ⟨h1, g, h2⟩ => ⟨g, c.injective ?_⟩, ?_⟩
    · rw [hc, ← hθi, hθG]
      exact Prod.ext h1 h2
    · rintro ⟨g, hg⟩
      have h1 := hθG g (c (φ u))
      rw [← hc, hg] at h1
      exact ⟨(congrArg Prod.fst h1).symm, g, (congrArg Prod.snd h1).symm⟩
  have hlift : χ c (lift x) = ((χ c (lift x)).1, lift (proj (χ c (lift x)).2)) := by
    refine Prod.ext rfl ?_
    have h1 : (χ c (lift x)).2 = ψ e := by
      show ψ (θ (c (φ (lift x)))).2 = _
      rw [h.apply_lift, map_zero, hθ0]
    obtain ⟨w, hw⟩ : ∃ w, ψ w = lift (proj (ψ e)) := ψ.surjective _
    obtain ⟨g, rfl⟩ := (hψ e w).1 (by rw [hw, proj_lift])
    rw [h1, ← hw]
    exact congrArg ψ (Subtype.ext (he g).symm)
  have hcov : F.cover.IsCovered F₀.cylinder.cover (χ c)
      fun u => (P u).trans (R (χ c u).2).symm := by
    refine InstantonKnot.MetricBundle.isCovered_of_forall fun s u hu hs => ?_
    have hk := T.cover.mem_source_index u
    have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (fun z =>
        (((P z).symm.trans (F.cover.turn (T.cover.index u) z)).toContinuousLinearEquiv :
          ℍ[ℝ] →L[ℝ] ℍ[ℝ])) u := InstantonKnot.contMDiffAt_clm_of_apply fun q =>
      (InstantonKnot.MetricBundle.isSmoothAt_iff hk).1 (h.isSmoothAt q (hχs c ▸ hu))
    have hl := T₀.cover.mem_source_index (χ c u).2
    have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (fun z =>
        (((F₀.cover.turn (T₀.cover.index (χ c u).2) z).symm.trans (R z)).toContinuousLinearEquiv :
          ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (χ c u).2 := InstantonKnot.contMDiffAt_clm_of_apply fun q =>
      (hR _ fun z => (F₀.cover.turn (T₀.cover.index (χ c u).2) z).symm q).1
        ((InstantonKnot.MetricBundle.isSmoothAt_iff hl).2
          ((contMDiffAt_const (c := q)).congr_of_eventuallyEq
            (.of_forall fun _ => LinearIsometryEquiv.apply_symm_apply _ q)))
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => R z.2 (s z)) (χ c u) := by
      have h3 := (InstantonKnot.MetricBundle.isSmoothAt_iff (F := F₀.cylinder.cover)
        (k := T₀.cover.index (χ c u).2) hl).1 hs
      exact ((h2.comp (χ c u) contMDiffAt_snd).clm_apply h3).congr_of_eventuallyEq
        (.of_forall fun z => congrArg (R z.2) (LinearIsometryEquiv.symm_apply_apply _ _).symm)
    exact (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 (h1.clm_apply
      (h3.comp u ((hχ c).contMDiffAt ((χ c).open_source.mem_nhds hu))))
  have hRm' (z) (p q : ℍ[ℝ]) : (R z).symm (p * q) = (R z).symm p * (R z).symm q :=
    (R z).injective (by simp [hRm])
  have hreg (u) (hu : u ∈ (χ c).source) (v) (hv : v ∈ (χ c).source) (hur : u ∈ regular)
      (huv : proj u = proj v) :
      (P u).trans (R (χ c u).2).symm = (P v).trans (R (χ c v).2).symm := by
    rw [hχs] at hu hv
    obtain ⟨g, hg⟩ := (h.proj_eq_iff hu hv).1 huv
    have h1 : (χ c v).2 = ψ (sphereEquiv g.1 (θ (c (φ u))).2) := by
      show ψ (θ (c (φ v))).2 = _
      rw [← hg, hc, hθG]
    refine LinearIsometryEquiv.ext fun q => ?_
    show (R (χ c u).2).symm (P u q) = (R (χ c v).2).symm (P v q)
    rw [LinearIsometryEquiv.eq_symm_apply, h.apply_eq q hu hv hur hg, h1, hRU]
    · exact congrArg (U g) ((R (χ c u).2).apply_symm_apply _)
    · refine fun k hk => h.eq_one hu hur (c.injective ?_)
      rw [hc, ← hθi, hθG, hk]
  obtain ⟨j, V, hxj, hj, hV, hVm⟩ := F.exists_isCovered_of_cover F₀.cylinder hM
    (IsNearlyDouble.isSharp (I := 𝓡 3) (X := Y)).prod (hχ c) (hχ' c)
    (fun u hu v hv => hχp (hχs c ▸ hu) (hχs c ▸ hv)) (hxχ c) hlift hd hcov
    (fun u p q => by simp [h.map_mul, hRm']) hreg
  obtain ⟨S, F₁, K, hK, i, hi⟩ := F₀.cylinder.exists_isIdentification_compl F hj hV hVm hxj
  exact ⟨Y, _, ‹_›, ‹_›, _, ‹_›, T₀, F₀, S, F₁, K, hK, i, hi⟩

end FurtherProofs.Orbifold
