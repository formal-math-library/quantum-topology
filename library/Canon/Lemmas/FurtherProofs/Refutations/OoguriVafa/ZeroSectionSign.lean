/-
The sign of the zero section of the resolved conifold as a holomorphic curve.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.DbarLine
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.LinearisedEquation
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.NormalRotation
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedSign

/-!
# The sign of the zero section

The normal bundle of the zero section of the resolved conifold is the sum of two copies of the
tautological line bundle, and the normal operator is the Cauchy-Riemann operator on it.  So it is
complex linear and bijective, and the sign is `1`.

## Main results

* `FurtherProofs.OoguriVafa.mvfderiv_normalOperator`: the normal operator in coordinates.
* `FurtherProofs.OoguriVafa.existsUnique_normalOperator_eq`: the normal operator is bijective.
* `FurtherProofs.OoguriVafa.hasSign_zeroSection`: the sign.
-/

open Set Function Manifold SkeinCount ConifoldTransition
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The derivative of the composition with a linear map. -/
theorem mvfderiv_clm_apply {F H N V V' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {K : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (L : V →L[ℝ] V') {m : N → V} (hm : ContMDiff K 𝓘(ℝ, V) ∞ m) (p : N) (v : TangentSpace K p) :
    mvfderiv K (fun q => L (m q)) p v = L (mvfderiv K m p v) :=
  congrArg (fun T : F →L[ℝ] V' => T v) (L.hasFDerivAt.hasMFDerivAt.comp p
    ((hm p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

/-- A column of a matrix. -/
def column (j : Fin 2) : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.proj i)

/-- The entries of a column. -/
theorem column_apply (j : Fin 2) (W : Fin 2 → Fin 2 → ℂ) (i : Fin 2) : column j W i = W i j := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}
  {I : S → E →L[ℝ] E} {w : S → E} (hJ' : IsAlmostComplexStructure J)
  (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
  (hJ : ∀ x v, mvfderiv 𝓘(ℝ, E) e x (J x v) = complexStructure (e x) (mvfderiv 𝓘(ℝ, E) e x v))
  (hu : ∀ p v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
  (hI : ∀ p v, mvfderiv 𝓘(ℝ, E) e (u p) (I p v) =
    (0, Complex.I • (mvfderiv 𝓘(ℝ, E) e (u p) v).2))

include hJ' he hJ hu hI in
/-- The normal operator along the zero section, in coordinates. -/
theorem mvfderiv_normalOperator (hw : IsSmoothAlong u w) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv 𝓘(ℝ, E) e (u p) (normalOperator J u I 0 w p v) =
      (0, mvfderiv (𝓡∂ 2) (fun q => (mvfderiv 𝓘(ℝ, E) e (u q) (w q)).2) p v +
        Complex.I • mvfderiv (𝓡∂ 2) (fun q => (mvfderiv 𝓘(ℝ, E) e (u q) (w q)).2) p (turn v)) := by
  let π : Coord →L[ℝ] (Fin 2 → Fin 2 → ℂ) := ContinuousLinearMap.snd ℝ _ _
  have hsnd : ∀ x v, mvfderiv 𝓘(ℝ, E) (fun x => (e x).2) x v = (mvfderiv 𝓘(ℝ, E) e x v).2 :=
    mvfderiv_clm_apply π he.contMDiff
  have h1 := mvfderiv_linearisedEquation (f := fun x => (e x).2)
    (T := Complex.I • ContinuousLinearMap.id ℝ _) hJ'
    (π.contMDiff.comp he.contMDiff).contMDiffAt (.of_forall fun x v => by rw [hsnd, hsnd, hJ]; rfl)
    (hu p) hw v
  have h2 : (fun q => mvfderiv 𝓘(ℝ, E) (fun x => (e x).2) (u q) (w q)) =
    fun q => (mvfderiv 𝓘(ℝ, E) e (u q) (w q)).2 := funext fun q => hsnd _ _
  rw [h2] at h1
  have h3 : normalOperator J u I 0 w p v = -I p (I p (linearisedEquation J u w p v)) := by
    simp [normalOperator]
  refine (congrArg (mvfderiv 𝓘(ℝ, E) e (u p)) h3).trans ((map_neg _ _).trans
    ((congrArg Neg.neg ((hI p _).trans (congrArg (fun y : Coord => ((0, Complex.I • y.2) : Coord))
      (hI p _)))).trans (Prod.ext neg_zero (.trans ?_ ((hsnd _ _).symm.trans h1)))))
  simp [smul_smul]

include hJ' he hJ hu hI in
/-- The normal operator is complex linear along the zero section. -/
theorem normalOperator_comp_rotation
    (hIs : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p)) (hw : IsSmoothAlong u w) :
    normalOperator J u I 0 (fun p => I p (w p)) =
      fun p => (I p).comp (normalOperator J u I 0 w p) := by
  refine funext fun p => ContinuousLinearMap.ext fun v =>
    he.isImmersion.injective_mfderiv (by simp) (u p) ?_
  let T : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) := Complex.I • ContinuousLinearMap.id ℝ _
  have hm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      fun q => (mvfderiv 𝓘(ℝ, E) e (u q) (w q)).2 :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)).contMDiff.comp
      (contMDiff_mvfderiv_field he.contMDiff hw)
  have h1 := mvfderiv_normalOperator hJ' he hJ hu hI (hIs w hw) p v
  have h2 := mvfderiv_normalOperator hJ' he hJ hu hI hw p v
  have h3 : (fun q => (mvfderiv 𝓘(ℝ, E) e (u q) (I q (w q))).2) =
      fun q => T (mvfderiv 𝓘(ℝ, E) e (u q) (w q)).2 := funext fun q => congrArg Prod.snd (hI q _)
  rw [h3] at h1
  refine h1.trans (.trans ?_ (hI p _).symm)
  refine Prod.ext rfl (.trans ?_ (congrArg (fun y : Coord => Complex.I • y.2) h2).symm)
  exact (congrArg₂ (fun a b => a + Complex.I • b) (mvfderiv_clm_apply T hm p v)
    (mvfderiv_clm_apply T hm p (turn v))).trans (smul_add Complex.I _ _).symm

variable [FiniteDimensional ℝ E] (hr : range e = resolvedConifold)
  (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hi : Injective u) (hz : ∀ p, e (u p) ∈ zeroSection)
  [BorderedRiemannSurface S] [CompactSpace S] [Nonempty S] (hS : (𝓡∂ 2).boundary S = ∅)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

include hJ' he hJ hu hI hr hs hi hz hS in
/-- The normal operator is bijective along the zero section. -/
theorem existsUnique_normalOperator_eq {g : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hg : g ∈ normalForms J u I) :
    ∃! w, w ∈ normalSections u i I ∧ normalOperator J u I 0 w = g := by
  -- the differential of the embedding along the curve
  have hei := he.isImmersion.injective_mfderiv (by simp)
  obtain ⟨D, hD⟩ : ∃ D : S → E →L[ℝ] Coord, ∀ p v, D p v = mvfderiv 𝓘(ℝ, E) e (u p) v :=
    ⟨fun p => mvfderiv 𝓘(ℝ, E) e (u p), fun _ _ => rfl⟩
  have hDi : ∀ p, Injective (D p) := fun p v w h =>
    hei (u p) ((hD p v).symm.trans (h.trans (hD p w)))
  have hm : ∀ p, ∀ y : Coord, (∃ v, D p v = y) ↔
      (e (u p)).1 ⬝ᵥ y.1 = 0 ∧ lineProjection (e (u p)).1 * Matrix.of y.2 = Matrix.of y.2 :=
    fun p y => by
      simp only [hD]
      exact exists_mvfderiv_eq_iff he hr (hz p)
  have hDJ : ∀ p v, D p (structureAt J (u p) v) = complexStructure (e (u p)) (D p v) :=
    fun p v => by
      rw [hD, hD]
      exact hJ (u p) v
  have hII : ∀ p v, I p (I p v) = -v ↔ (D p v).1 = 0 := fun p v => by
    have hDI : ∀ v, D p (I p v) = (0, Complex.I • (D p v).2) := fun v => by
      rw [hD, hD]
      exact hI p v
    rw [← (hDi p).eq_iff, hDI, hDI, map_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
    exact ⟨fun h => neg_eq_zero.1 (congrArg Prod.fst h).symm, fun h => Prod.ext
      (neg_eq_zero.2 h).symm rfl⟩
  have hDN : ∀ w, IsSmoothAlong u w → ∀ p v, D p (normalOperator J u I 0 w p v) =
      (0, mvfderiv (𝓡∂ 2) (fun q => (D q (w q)).2) p v +
        Complex.I • mvfderiv (𝓡∂ 2) (fun q => (D q (w q)).2) p (turn v)) := fun w hw p v => by
    simp only [hD]
    exact mvfderiv_normalOperator hJ' he hJ hu hI hw p v
  have hsnd : ∀ w, IsSmoothAlong u w →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞ fun q => (D q (w q)).2 := fun w hw =>
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)).contMDiff.comp
      (contMDiff_mvfderiv_field he.contMDiff hw)).congr fun q => congrArg Prod.snd (hD _ _)
  -- the equation for a field is that for its columns
  have heq : ∀ w, IsSmoothAlong u w → ∀ p v, D p (normalOperator J u I 0 w p v) = D p (g p v) ↔
      ∀ j, mvfderiv (𝓡∂ 2) (fun q => column j (D q (w q)).2) p v +
        Complex.I • mvfderiv (𝓡∂ 2) (fun q => column j (D q (w q)).2) p (turn v) =
          column j (D p (g p v)).2 := fun w hw p v => by
    have h1 : ∀ j, mvfderiv (𝓡∂ 2) (fun q => column j (D q (w q)).2) p v +
        Complex.I • mvfderiv (𝓡∂ 2) (fun q => column j (D q (w q)).2) p (turn v) =
          column j (D p (normalOperator J u I 0 w p v)).2 := fun j => by
      rw [hDN w hw]
      exact congrArg₂ (fun a b => a + Complex.I • b) (mvfderiv_clm_apply (column j) (hsnd w hw) p v)
        (mvfderiv_clm_apply (column j) (hsnd w hw) p (turn v))
    simp only [h1]
    refine ⟨fun h j => by rw [h], fun h => Prod.ext ?_ (funext fun i => funext fun j =>
      congrFun (h j) i)⟩
    rw [(hII p _).1 (hg.2.1 p v).1, hDN w hw]
  have hcol : ∀ j, ∃! m : S → Fin 2 → ℂ, (ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ m ∧
      ∀ p, lineProjection (e (u p)).1 *ᵥ m p = m p) ∧ ∀ p v, mvfderiv (𝓡∂ 2) m p v +
        Complex.I • mvfderiv (𝓡∂ 2) m p (turn v) = column j (D p (g p v)).2 := fun j => by
    have hej := he.isEmbedding.injective
    refine existsUnique_dbar_line (n := fun p => (e (u p)).1)
      (contDiff_fst.contMDiff.comp (he.contMDiff.comp hs))
      (fun p q h => hi (hej (Prod.ext h ((hz p).2.trans (hz q).2.symm))))
      (range_fst_eq he.contMDiff hJ hs hu hz hS hej hi)
      (injective_mvfderiv_fst he.contMDiff hJ hs hu hz hS hej hi)
      (mvfderiv_fst_turn he.contMDiff hJ hs hu hz) (g := fun p => (column j).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp ((D p).comp (g p)))) ?_ (fun p v => ?_) fun p v => ?_
    · exact (((column j).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
        (Fin 2 → Fin 2 → ℂ))).contMDiff.comp (contMDiff_mvfderiv_field he.contMDiff hg.1)).congr
          fun v => congrArg (fun y : Coord => column j y.2) (hD _ _)
    · show column j (D p (g p (turn v))).2 = -(Complex.I • column j (D p (g p v)).2)
      rw [(hg.2.1 p v).2, map_neg, hDJ]
      ext i
      simp [complexStructure, column_apply]
    · exact congrArg (column j) ((hm p (D p (g p v))).1 ⟨_, rfl⟩).2
  -- the field with the columns that solve their equations
  choose m hmj hmu using hcol
  have hex : ∀ p, ∃ v, D p v = (0, fun i j => m j p i) := fun p =>
    (hm p _).2 ⟨dotProduct_zero _, Matrix.ext fun i j => congrFun ((hmj j).1.2 p) i⟩
  choose w hw using hex
  have hws : IsSmoothAlong u w := contMDiff_field_of_mvfderiv he.contMDiff hei hs
    ((contMDiff_const.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      contMDiff_pi_space.1 (hmj j).1.1 i)).congr fun p => (hD _ _).symm.trans (hw p))
  refine ⟨w, ⟨⟨hws, fun p => ?_, fun p hp => absurd hp (by rw [hS]; exact notMem_empty p)⟩, ?_⟩,
    fun w' hw' => funext fun p => hDi p ?_⟩
  · rw [hII, hw]
  · refine funext fun p => ContinuousLinearMap.ext fun v => hDi p ((heq w hws p v).2 fun j => ?_)
    simp only [hw]
    exact (hmj j).2 p v
  · have h : ∀ j, (fun q => column j (D q (w' q)).2) = m j := fun j =>
      hmu j _ ⟨⟨(column j).contMDiff.comp (hsnd w' hw'.1.1), fun p =>
        congrArg (column j) ((hm p (D p (w' p))).1 ⟨_, rfl⟩).2⟩,
          fun p v => (heq w' hw'.1.1 p v).1 (by rw [hw'.2]) j⟩
    rw [hw]
    exact Prod.ext ((hII p _).1 (hw'.1.2.1 p)) (funext fun i => funext fun j =>
      congrFun (congrFun (h j) p) i)

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}

include hJ' he hJ hu hr hs hi hz hS in
/-- **The sign of the zero section** is `1`. -/
theorem hasSign_zeroSection [ConnectedSpace M] {p₀ : OrientedFrameBundle o}
    {η : SymplecticForm 𝓘(ℝ, E) X} (ht : η.IsTamed J) (hL : η.IsLagrangianEmbedding (𝓡 3) i)
    (s : SpinStructureB o p₀) : HasSign J u i s 1 := by
  have : IsEmpty ((𝓡∂ 2).boundary S) := isEmpty_coe_sort.2 hS
  obtain ⟨I, hI, hIr, hIa⟩ := exists_isNormalRotation (i := i) (o := o) he hr hJ hs hz
    (injective_curveDeriv he.contMDiff hJ hs hu hz hS he.isEmbedding.injective hi)
  exact hasSign_of_boundary_eq_empty hJ' ht hL s hS hu hIr (hIa ⟨isEmptyElim, by fun_prop⟩ hS)
    (fun w hw => normalOperator_comp_rotation hJ' he hJ hu hI hIr.1 hw.1)
    fun g hg => existsUnique_normalOperator_eq hJ' he hJ hu hI hr hs hi hz hS hg

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
