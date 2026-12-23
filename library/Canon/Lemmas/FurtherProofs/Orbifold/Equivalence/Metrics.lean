/-
Riemannian metrics on orbifolds, carried back along equivalences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family

/-!
# Metrics carried back along equivalences over orbifolds

An equivalence of bundles over orbifolds carries each Riemannian metric on the second orbifold back
to the first one.  In the frames of the first orbifold it is given by positive symmetric matrices.
Smooth families of metrics are carried to smooth families, and where the equivalence is an isometry
nothing changes.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.comap`: the metric.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.isIsometry_comap`: the equivalence is an
  isometry.
* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.comap`: smooth families of metrics.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.comap_toFun`: the metric off a compact
  set.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.comap_toFun_eq_one`: the metric where
  the equivalence is an isometry.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ}
  {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

namespace MetricFrame

omit [I.Boundaryless] in
/-- The orientation does not depend on the metric. -/
theorem IsPositive.stretch (h : T'.IsPositive T j) (G' : T'.Stretch) :
    (T'.stretch G').IsPositive T j := isPositive_of_det_pos fun x hx => by
  obtain ⟨e, he, h1⟩ := h x hx
  refine ⟨e, he, ?_⟩
  have h2 : (T'.stretch G').cover.derivMatrix T.cover e (lift x) =
      G'.toFun x * T'.cover.derivMatrix T.cover e (lift x) := by
    refine T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i => ?_
    refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum (T'.stretch G').cover T.cover e _
      i).symm.trans ?_
    rw [InstantonKnot.sum_mul_smul]
    show mfderiv I' I e (lift x) (∑ l, G'.toFun (proj (lift x)) i l • T'.cover.frame l (lift x)) = _
    rw [map_sum, proj_lift]
    exact Finset.sum_congr rfl fun l _ => (map_smul (mfderiv I' I e (lift x)) _ _).trans
      (congrArg (_ • ·) (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _ l))
  rw [h2, Matrix.det_mul]
  exact mul_pos (G'.det_pos x) (h.det_pos he he.lift_mem_source)

omit [I.Boundaryless] [I'.Boundaryless] in
theorem IsIsometry.symm (h : T'.IsIsometry T j) : T.IsIsometry T' j.symm := fun y hy => by
  obtain ⟨e, he, h1⟩ := h (j.symm y) (j.map_target hy)
  have h2 := he.symm
  rw [j.right_inv hy] at h2
  exact ⟨_, h2, h1.symm⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch}
  {G' : P → T'.Stretch} {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

/-- Positive metrics for which a lift is an isometry depend smoothly on the parameter. -/
private theorem contMDiffAt_turned (hG : IsSmoothFamily G)
    (h : ∀ p, (T'.stretch (G' p)).IsIsometry (T.stretch (G p)) j)
    (hpos : ∀ p x, ((G' p).toFun x).PosDef) (he : OrbifoldSpace.IsLift j x e) {p : P}
    {m : T'.cover.Index} (hm : lift x ∈ T'.cover.source m) (a b : Fin n) :
    ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, ℝ) ∞
      (fun z : P × Cover I' X' => (G' z.1).cover.turned m z.2 a b) (p, lift x) := by
  set k := T.cover.index (e (lift x))
  set O := e.source ∩ e ⁻¹' T.cover.source k ∩ T'.cover.source m
  have hO : IsOpen O := (e.isOpen_inter_preimage (T.cover.isOpen_source k)).inter
    (T'.cover.isOpen_source m)
  have hx : lift x ∈ O := ⟨⟨he.lift_mem_source, T.cover.mem_source_index _⟩, hm⟩
  let W (z : P × Cover I' X') : Matrix (Fin n) (Fin n) ℝ :=
    (G z.1).cover.turned k (e z.2) * T.cover.pushMatrix T'.cover e.symm m k z.2
  have hW (a b : Fin n) : ContMDiffOn (𝓘(ℝ, P).prod I') 𝓘(ℝ, ℝ) ∞ (fun z => W z a b)
      (univ ×ˢ O) := by
    simp only [W, Matrix.mul_apply]
    refine contMDiffOn_finsetSum fun c _ => ((hG k a c).comp (contMDiffOn_fst.prodMk
      (he.contMDiffOn.comp contMDiffOn_snd fun z hz => hz.2.1.1)) fun z hz =>
        ⟨mem_univ _, hz.2.1.2⟩).mul ?_
    exact (InstantonKnot.MetricFrame.contMDiffOn_pushMatrix (T := T'.cover) (T' := T.cover)
      (j := e.symm) he.contMDiffOn_symm he.contMDiffOn m k c b).comp contMDiffOn_snd
        fun z hz => hz.2
  have h1 (z : P × Cover I' X') (hz : z.2 ∈ O) : (W z)ᵀ * W z = T'.cover.turn m z.2 *
      (((G' z.1).toFun (proj z.2))ᵀ * (G' z.1).toFun (proj z.2)) * (T'.cover.turn m z.2)ᵀ := by
    have h2 := InstantonKnot.MetricFrame.pushMatrix_eq (T := T'.cover) (T' := T.cover)
      (j := e.symm) k hz.2 fun i => by
        have h3 := InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover T'.cover e.symm (e z.2) i
        have h4 := InstantonKnot.push_apply (I := I') (I' := I) (j := e.symm) (T.cover.frame i)
          (e.map_source hz.1.1)
        rw [e.left_inv hz.1.1] at h3 h4
        exact h4.trans h3
    have h3 := InstantonKnot.MetricFrame.mfderiv_stretch_eq_iff.1
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum (T.stretch (G z.1)).cover
        (T'.stretch (G' z.1)).cover e.symm (e z.2))
    have h4 := (IsIsometry.symm (h z.1)).derivMatrix_mem he.symm (e.map_source hz.1.1)
    set R := (T.stretch (G z.1)).cover.derivMatrix (T'.stretch (G' z.1)).cover e.symm (e z.2)
    rw [e.left_inv hz.1.1] at h3
    have h5 : W z = T.cover.turn k (e z.2) * (R * (G' z.1).toFun (proj z.2)) *
        (T'.cover.turn m z.2)ᵀ := by
      refine Eq.trans ?_ (congrArg (T.cover.turn k (e z.2) * · * (T'.cover.turn m z.2)ᵀ) h3)
      refine (congrArg ((G z.1).cover.turned k (e z.2) * ·) h2).trans ?_
      simp only [OpenPartialHomeomorph.symm_symm]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, InstantonKnot.MetricFrame.Stretch.turned_mul_turn]
      simp only [Matrix.mul_assoc]
    rw [h5]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T.cover.turn k (e z.2))ᵀ, T.cover.transpose_mul_turn, one_mul,
      ← Matrix.mul_assoc Rᵀ, InstantonKnot.transpose_mul_of_mem h4, one_mul]
  have h2 (z : P × Cover I' X') : (((G' z.1).toFun (proj z.2))ᵀ *
      (G' z.1).toFun (proj z.2)).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_self ((G' z.1).toFun (proj z.2))
      (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        ((G' z.1).det_pos _).ne'.isUnit))
  have h3 := InstantonKnot.contMDiffOn_sqrt (s := univ ×ˢ O) (P := fun z => (W z)ᵀ * W z)
    (fun a b => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact contMDiffOn_finsetSum fun c _ => (hW c a).mul (hW c b))
    (fun z hz => by
      rw [h1 z hz.2]
      simpa using (h2 z).mul_mul_conjTranspose_same (B := T'.cover.turn m z.2)
        (Matrix.vecMul_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one_right _
          (T'.cover.transpose_mul_turn m z.2)))) a b
  refine (h3.contMDiffAt (prod_mem_nhds univ_mem (hO.mem_nhds hx))).congr_of_eventuallyEq ?_
  filter_upwards [(hO.eventually_mem hx).prod_inr_nhds p] with z hz
  have h4 : ((G' z.1).toFun (proj z.2))ᵀ = (G' z.1).toFun (proj z.2) := by
    simpa using (hpos z.1 (proj z.2)).isHermitian.eq
  rw [h1 z hz, InstantonKnot.sqrt_conj (T'.cover.turn_mem m z.2) (h2 z), h4,
    CFC.sqrt_unique rfl (hpos z.1 (proj z.2)).posSemidef.nonneg]
  rfl

/-- **Positive metrics for which a homeomorphism is an isometry** depend smoothly on the
parameter. -/
theorem IsSmoothFamily.of_isIsometry (hG : IsSmoothFamily G)
    (h : ∀ p, (T'.stretch (G' p)).IsIsometry (T.stretch (G p)) j) (hj : j.source = univ)
    (hpos : ∀ p x, ((G' p).toFun x).PosDef) : IsSmoothFamily G' := by
  rintro m a b ⟨p, y⟩ ⟨-, hm⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hy := OrbifoldSpace.lift_mem_source y
  have hy' : y ∈ (move (base y)).target := by
    have h1 := (move (base y)).map_source hy
    rwa [move_base] at h1
  have hy'' : (move (base y)).symm y = lift (proj y) := by
    have h1 := (move (base y)).left_inv hy
    rwa [move_base] at h1
  obtain ⟨e, he, -⟩ := h p (proj y) (hj ▸ mem_univ _)
  have hk := T'.cover.mem_source_index (lift (I := I') (proj y))
  set k := T'.cover.index (lift (I := I') (proj y))
  -- the gauge which corresponds to the one at the chosen point
  have h1 (c d : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, ℝ) ∞
      (fun z : P × Cover I' X' => (G' z.1).cover.turned (T'.carry (base y) k) z.2 c d) (p, y) := by
    have h2 := (contMDiffOn_move_symm (base y)).contMDiffAt
      ((move (base y)).open_target.mem_nhds hy')
    have h3 := (contMDiffAt_turned hG h hpos he (p := p) hk c d).comp_of_eq (x := (p, y))
      (f := fun z : P × Cover I' X' => (z.1, (move (base y)).symm z.2))
      (contMDiffAt_fst.prodMk (h2.comp _ contMDiffAt_snd)) (congrArg (Prod.mk p) hy'')
    refine h3.congr_of_eventuallyEq ?_
    have h4 : y ∈ (move (base y)).target ∩ (move (base y)).symm ⁻¹' T'.cover.source k :=
      ⟨hy', hy''.symm.subst (motive := (· ∈ _)) hk⟩
    filter_upwards [(((move (base y)).isOpen_inter_preimage_symm
      (T'.cover.isOpen_source k)).eventually_mem h4).prod_inr_nhds p] with z hz
    have h4 := (G' z.1).turn_carry ((move (base y)).map_target hz.1) hz.2
    rw [(move (base y)).right_inv hz.1] at h4
    exact congrFun (congrFun h4 c) d
  have h2 (z : P × Cover I' X') : (G' z.1).cover.turned m z.2 =
      T'.cover.change m (T'.carry (base y) k) z.2 *
        (G' z.1).cover.turned (T'.carry (base y) k) z.2 *
          (T'.cover.change m (T'.carry (base y) k) z.2)ᵀ := by
    simp only [InstantonKnot.MetricFrame.change, InstantonKnot.MetricFrame.Stretch.turned,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (T'.cover.turn (T'.carry (base y) k) z.2)ᵀ,
      T'.cover.transpose_mul_turn, one_mul]
  have h3 (c d : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, ℝ) ∞
      (fun z : P × Cover I' X' => T'.cover.change m (T'.carry (base y) k) z.2 c d) (p, y) := by
    have h4 := T'.mem_source_carry hy hk
    rw [move_base] at h4
    exact (T'.cover.contMDiffAt_change hm h4 c d).comp (p, y) contMDiffAt_snd
  refine ContMDiffAt.congr_of_eventuallyEq (f := fun z : P × Cover I' X' => ∑ d, (∑ c,
    T'.cover.change m (T'.carry (base y) k) z.2 a c *
      (G' z.1).cover.turned (T'.carry (base y) k) z.2 c d) *
        T'.cover.change m (T'.carry (base y) k) z.2 b d) ?_ (.of_forall fun z => ?_)
  · exact contMDiffAt_finsetSum fun d _ => (contMDiffAt_finsetSum fun c _ =>
      (h3 a c).mul (h1 c d)).mul (h3 b d)
  · exact (congrFun (congrFun (h2 z) a) b).trans (by simp only [Matrix.mul_apply,
      Matrix.transpose_apply])

end MetricFrame

namespace QuaternionBundle.IsEquivalence

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set X'} (h : F'.IsEquivalence F j U K) (G : T.Stretch)
include h

private theorem exists_comap : ∃ G' : T'.Stretch, (∀ x, (G'.toFun x).PosDef) ∧
    (T'.stretch G').IsIsometry (T.stretch G) j := by
  obtain ⟨G', h1, -, h2⟩ := MetricFrame.exists_isIsometry_stretch (h.isPositive.symm.stretch G)
    (φ := fun _ => 1) (isSmoothFunction_const 1) (fun _ => zero_le_one) (fun _ => le_rfl)
      ((subset_univ _).trans h.source_eq.ge)
  refine ⟨G', fun x => (h1 x).1, ?_⟩
  have h3 : (T.stretch G).IsIsometry (T'.stretch G') j.symm := fun y hy => by
    obtain ⟨e, he, h4⟩ := h2 isOpen_univ (fun _ _ => rfl) y ⟨hy, mem_univ y⟩
    exact ⟨e, he.of_eqOnSource ⟨(inter_univ _).symm, fun _ _ => rfl⟩, h4⟩
  exact h3.symm

/-- **The metric `G`, carried back** along an equivalence. -/
def comap : T'.Stretch := (h.exists_comap G).choose

theorem posDef_comap (x : X') : ((h.comap G).toFun x).PosDef := (h.exists_comap G).choose_spec.1 x

/-- **The equivalence is an isometry** of the metric which is carried back and the given one. -/
theorem isIsometry_comap : (T'.stretch (h.comap G)).IsIsometry (T.stretch G) j :=
  (h.exists_comap G).choose_spec.2

/-- Off `K` the metric which is carried back is the given one. -/
theorem comap_toFun [T2Space X'] {x : X'} (hx : x ∉ K) (hG : (G.toFun (j x)).PosDef) :
    (h.comap G).toFun x = G.toFun (j x) := by
  have h1 := (h.isBundleMap.stretch (h.comap G) G
    (R := fun x => (h.comap G).toFun x * h.matrix x * (G.toFun (j x))⁻¹) fun x _ =>
      (Matrix.nonsing_inv_mul_cancel_right _ _ (G.det_pos _).ne'.isUnit).symm)
        |>.mem_specialOrthogonalGroup (h.isIsometry_comap G) (h.mem_source x)
  beta_reduce at h1
  rw [h.matrix_eq_one hx, mul_one] at h1
  have hA := h.posDef_comap G x
  set A := (h.comap G).toFun x
  set B := G.toFun (j x)
  have h2 : A * A = B * B :=
    calc A * A = Aᵀ * A := by rw [show Aᵀ = A by simpa using hA.isHermitian.eq]
      _ = (A * B⁻¹ * B)ᵀ * (A * B⁻¹ * B) := by
        rw [Matrix.nonsing_inv_mul_cancel_right _ _ hG.det_pos.ne'.isUnit]
      _ = Bᵀ * ((A * B⁻¹)ᵀ * (A * B⁻¹)) * B := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = B * B := by
        rw [InstantonKnot.transpose_mul_of_mem h1, mul_one,
          show Bᵀ = B by simpa using hG.isHermitian.eq]
  exact (CFC.sqrt_unique h2 hA.posSemidef.nonneg).symm.trans
    (CFC.sqrt_unique rfl hG.posSemidef.nonneg)

/-- Where the equivalence is an isometry, the metric of the frames is carried back to that of the
frames. -/
theorem comap_toFun_eq_one [T2Space X'] {O : Set X'} (hO : IsOpen O)
    (hj : T'.IsIsometry T (j.restrOpen O hO)) {x : X'} (hx : x ∈ O) (hG : G.toFun (j x) = 1) :
    (h.comap G).toFun x = 1 := by
  have h1 := (h.isBundleMap.stretch (h.comap G) G
    (R := fun x => (h.comap G).toFun x * h.matrix x * (G.toFun (j x))⁻¹) fun x _ =>
      (Matrix.nonsing_inv_mul_cancel_right _ _ (G.det_pos _).ne'.isUnit).symm)
        |>.mem_specialOrthogonalGroup (h.isIsometry_comap G) (h.mem_source x)
  beta_reduce at h1
  rw [hG, inv_one, mul_one] at h1
  have h2 : h.matrix x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    obtain ⟨e, W, C, c, he⟩ := h.isBundleMap.exists_lift (h.mem_source x)
    have h3 := he.toIsLift.restrOpen hO hx
    have h4 := hj.derivMatrix_mem h3 h3.lift_mem_source
    exact mem_of_eq_of_mem he.derivMatrix_eq.symm h4
  have hA := h.posDef_comap G x
  set A := (h.comap G).toFun x
  have h3 {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
      B * Bᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hB).1
  have h4 : A * A = 1 :=
    calc A * A = A * Aᵀ := by rw [show Aᵀ = A by simpa using hA.isHermitian.eq]
      _ = A * h.matrix x * (A * h.matrix x)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (h.matrix x), h3 h2, one_mul]
      _ = 1 := h3 h1
  exact (CFC.sqrt_unique h4 hA.posSemidef.nonneg).symm.trans CFC.sqrt_one

end QuaternionBundle.IsEquivalence

/-- **Smooth families of metrics** are carried to smooth families. -/
theorem MetricFrame.IsSmoothFamily.comap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → T.Stretch} (hG : IsSmoothFamily G) {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set X'} (h : F'.IsEquivalence F j U K) :
    IsSmoothFamily fun p => h.comap (G p) :=
  hG.of_isIsometry (fun p => h.isIsometry_comap (G p)) h.source_eq fun p => h.posDef_comap (G p)

end FurtherProofs.Orbifold
