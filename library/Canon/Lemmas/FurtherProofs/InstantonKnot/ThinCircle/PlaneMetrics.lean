/-
Metrics on the projective plane which belong to the circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.FrozenFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LatitudeOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Sides

/-!
# The metrics of the circles of latitude on one projective plane

The circles of latitude are moved to one place.  The metrics which are flat near them become a
smooth family of metrics which does not change near this place.

## Main result

* `FurtherProofs.InstantonKnot.exists_planeMetric`
-/

open scoped Manifold ContDiff Topology Matrix MatrixOrder
open Set Manifold Kirby Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The multiples of a family of metrics. -/
private theorem exists_smul_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {G : ℝ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (h0 : ∀ s, 0 < c s) :
    ∃ G' : ℝ → T.Stretch, MetricFrame.IsSmoothFamily G' ∧ ∀ s x,
      (G' s).toFun x = c s • (G s).toFun x := by
  have h1 (s : ℝ) (k : T.Index) (x : M) (i j : Fin n) :
      (T.turn k x * (c s • (G s).toFun x) * (T.turn k x)ᵀ) i j = c s * (G s).turned k x i j := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  refine ⟨fun s => ⟨fun x => c s • (G s).toFun x, fun x => ?_, fun k i j => ?_⟩, fun k i j => ?_,
    fun s x => rfl⟩
  · rw [Matrix.det_smul]
    exact mul_pos (pow_pos (h0 s) _) ((G s).det_pos x)
  · simp only [h1]
    exact contMDiffOn_const.mul ((G s).contMDiffOn_turned k i j)
  · exact ((hc.contMDiff.comp contMDiff_fst).contMDiffOn.mul (hG k i j)).congr
      fun z _ => h1 _ _ _ _ _

variable {ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane} {w : ℝ}
  {T : MetricFrame (𝓡 4) ProjectivePlane 4}
  (hT : T.IsOriented (-Kirby.ProjectivePlane.orientation)) {g : T.Index}
include hT

/-- Diffeomorphisms of the plane keep the orientation of the frames. -/
private theorem det_derivMatrix_pos (f : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane)
    (x : ProjectivePlane) : 0 < (T.derivMatrix latitudeFrame f x).det := by
  have h := hT.isPositive isOriented_latitudeFrame
    (j := f.toHomeomorph.toOpenPartialHomeomorph) f.contMDiff.contMDiffOn
    f.symm.contMDiff.contMDiffOn fun x _ => Circuit.preserves_diffeomorph _ f x
  obtain ⟨B, hB, h1⟩ := h.exists_matrix x (mem_univ x)
  rwa [latitudeFrame.eq_of_sum_smul_frame_eq (x := f x) fun i =>
    (MetricFrame.mfderiv_frame_eq_sum T latitudeFrame f x i).symm.trans (h1 i)]

/-- With the metrics which are carried back the diffeomorphisms are isometries. -/
private theorem isIsometry_comap (G : latitudeFrame.Stretch)
    (f : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane) :
    (T.stretch (G.comap f.contMDiff (det_derivMatrix_pos hT f))).IsIsometry
      (latitudeFrame.stretch G) f.toHomeomorph.toOpenPartialHomeomorph := by
  refine ⟨f.contMDiff.contMDiffOn, f.symm.contMDiff.contMDiffOn, fun x _ =>
    ⟨_, G.comapTurn_mem f.contMDiff (det_derivMatrix_pos hT f) x, fun i => ?_⟩⟩
  set A := (G.comap f.contMDiff (det_derivMatrix_pos hT f)).toFun x
  calc mfderiv (𝓡 4) (𝓡 4) f x (∑ j, A i j • T.frame j x)
      = ∑ j, A i j • ∑ l, T.derivMatrix latitudeFrame f x j l • latitudeFrame.frame l (f x) :=
        (map_sum (mfderiv (𝓡 4) (𝓡 4) f x) _ _).trans (Finset.sum_congr rfl fun j _ =>
          (map_smul (mfderiv (𝓡 4) (𝓡 4) f x) _ _).trans
            (congrArg (A i j • ·) (MetricFrame.mfderiv_frame_eq_sum T latitudeFrame f x j)))
    _ = _ := by
      rw [← sum_mul_smul, G.comap_mul_derivMatrix, sum_mul_smul]
      rfl

/-- In the tube the frame of the coordinates is orthonormal for each of the metrics. -/
private theorem gauge_comap {t : ℝ} (ht : t ∈ Ioo 0 1) (hw : w < 1 / 32)
    {G₀ G : latitudeFrame.Stretch} (hG₀ : IsFrozen t w G₀)
    (hG : ∀ p, G.toFun p = √(latitudeScale t) • G₀.toFun p)
    {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ ≤ 2 * w) (hv0 : 0 < w)
    (hψt : ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), ‖v.2‖ ≤ 4 * w →
      ψ t (latitudeMap (1 / 2) v) = latitudeMap t v)
    {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.PosDef)
    (h : ∀ i, T.gauge g i (latitudeMap (1 / 2) v) = ∑ j, P i j •
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) (latitudeMap (1 / 2)) v (tubeVec j))
    (i : Fin 4) : (T.stretch (G.comap (ψ t).contMDiff (det_derivMatrix_pos hT (ψ t)))).gauge g i
      (latitudeMap (1 / 2) v) = mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4)
        (latitudeMap (1 / 2)) v (tubeVec i) := by
  set x := latitudeMap (1 / 2) v
  set e : Fin 4 → TangentSpace (𝓡 4) x := fun i =>
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) (latitudeMap (1 / 2)) v (tubeVec i)
  set R := T.turn g x
  set N := latitudeFrame.turn none (ψ t x)
  set D := T.derivMatrix latitudeFrame (ψ t) x
  have hv8 : ‖v.2‖ < 1 / 8 := by linarith
  have hx : ψ t x = latitudeMap t v := hψt v (by linarith)
  have hPu : IsUnit P.det := hP.det_pos.ne'.isUnit
  have h1 (i : Fin 4) : e i = ∑ j, (P⁻¹ * R) i j • T.frame j x := by
    rw [sum_mul_smul]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => congrArg (P⁻¹ i j • ·) (h j).symm)
    rw [← sum_mul_smul, Matrix.nonsing_inv_mul _ hPu]
    simp [Matrix.one_apply, e]
  have hN : Nᵀ * N = 1 := latitudeFrame.transpose_mul_turn _ _
  have hN' : N * Nᵀ = 1 := latitudeFrame.turn_mul_transpose _ _
  have h2 : P⁻¹ * R * D = N * G.toFun (ψ t x) := by
    have hc : latitudeCoord t (ψ t x) = v.2 := hx ▸ latitudeCoord_latitudeMap ht hv8 v.1
    have h5 : G₀.turned none (ψ t x) = latitudeMatrix t v.2 := by
      rw [hG₀.turned_eq ⟨hx ▸ latitudeMap_mem_source ht hv8 v.1, (congrArg norm hc).trans_le
        (by linarith)⟩, hc, frozenMatrix_eq_latitudeMatrix t hv]
    have h6 : √(latitudeScale t) • latitudeMatrix t v.2 * N = N * G.toFun (ψ t x) := by
      rw [hG, ← h5, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg _ (G₀.turned_mul_turn none (ψ t x))
    refine latitudeFrame.eq_of_sum_smul_frame_eq (x := ψ t x) fun i => ?_
    have h7 : mfderiv (𝓡 4) (𝓡 4) (ψ t) x (e i) =
        mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) (latitudeMap t) v (tubeVec i) := by
      have h8 : ψ t ∘ latitudeMap (1 / 2) =ᶠ[𝓝 v] latitudeMap t := by
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
          (show ‖v.2‖ < 4 * w by linarith)] with u hu using hψt u hu.le
      have h9 : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4)
          (latitudeMap (1 / 2)) v :=
        ((contMDiffOn_latitudeMap (by norm_num)).contMDiffAt ((isOpen_lt continuous_snd.norm
          continuous_const).mem_nhds hv8)).mdifferentiableAt (by simp)
      rw [← h8.mfderiv_eq, mfderiv_comp v ((ψ t).contMDiff.mdifferentiable (by simp) _) h9]
      rfl
    have h10 := (congrArg (mfderiv (𝓡 4) (𝓡 4) (ψ t) x) (h1 i)).symm.trans
      (h7.trans (mfderiv_latitudeMap ht hv8 v.1 i))
    rw [← h6, sum_mul_smul (P⁻¹ * R) D, sum_mul_smul _ N]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg ((P⁻¹ * R) i j • ·)
      (MetricFrame.mfderiv_frame_eq_sum T latitudeFrame (ψ t) x j).symm) (.trans ?_ (h10.trans ?_))
    · exact ((map_sum (mfderiv (𝓡 4) (𝓡 4) (ψ t) x) _ _).trans
        (Finset.sum_congr rfl fun j _ => map_smul _ _ _)).symm
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm.trans ?_
      show _ = _ • latitudeFrame.gauge none j (ψ t x)
      rw [hx]
      rfl
  have h3 : (G.comap (ψ t).contMDiff (det_derivMatrix_pos hT (ψ t))).toFun x = Rᵀ * P⁻¹ * R := by
    have h4 : G.comapMatrix T (ψ t) x = Nᵀ * (P⁻¹ * R) := by
      have h5 : G.toFun (ψ t x) = Nᵀ * (P⁻¹ * R) * D := by
        rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hN, one_mul]
      rw [MetricFrame.Stretch.comapMatrix, h5, Matrix.mul_nonsing_inv_cancel_right _ _
        (det_derivMatrix_pos hT (ψ t) x).ne'.isUnit]
    have hPT : (P⁻¹)ᵀ = P⁻¹ := by simpa using hP.inv.isHermitian.eq
    show CFC.sqrt ((G.comapMatrix T (ψ t) x)ᵀ * G.comapMatrix T (ψ t) x) = _
    refine CFC.sqrt_unique ?_ ?_
    · rw [h4]
      calc _ = Rᵀ * P⁻¹ * (R * Rᵀ) * (P⁻¹ * R) := by simp only [Matrix.mul_assoc]
        _ = Rᵀ * P⁻¹ * (N * Nᵀ) * (P⁻¹ * R) := by
          rw [hN', T.turn_mul_transpose]
        _ = _ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPT, Matrix.mul_assoc]
    · simpa using (hP.inv.posSemidef.conjTranspose_mul_mul_same R).nonneg
  refine Eq.trans ?_ (h1 i).symm
  show ∑ j, R i j • ∑ l, _ • T.frame l x = _
  rw [h3, ← sum_mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, T.turn_mul_transpose, one_mul]

/-- **The metrics of the circles of latitude on one projective plane.**  In the tube the frame of
the coordinates is orthonormal for all of them. -/
theorem exists_planeMetric (hψ : IsLatitudeMotion ψ (4 * w)) (h0 : 0 < w) (hw : w < 1 / 32)
    (hF : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ G, IsFrozen t w G)
    (hg : ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), ‖v.2‖ ≤ 2 * w → ∃ P : Matrix (Fin 4) (Fin 4) ℝ,
      P.PosDef ∧ ∀ i, T.gauge g i (latitudeMap (1 / 2) v) = ∑ j, P i j •
        mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) (latitudeMap (1 / 2)) v (tubeVec j)) :
    ∃ G : ℝ → T.Stretch, MetricFrame.IsSmoothFamily G ∧ (∀ s x, ((G s).toFun x).PosDef) ∧
      (∀ s : ℝ, ∃ G₀ G' : latitudeFrame.Stretch, IsFrozen s.sigmoid w G₀ ∧
        (∀ p, G'.toFun p = √(latitudeScale s.sigmoid) • G₀.toFun p) ∧ (T.stretch (G s)).IsIsometry
          (latitudeFrame.stretch G') (ψ s.sigmoid).toHomeomorph.toOpenPartialHomeomorph) ∧
      ∀ s i, ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), ‖v.2‖ ≤ 2 * w →
        (T.stretch (G s)).gauge g i (latitudeMap (1 / 2) v) =
          mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) (latitudeMap (1 / 2)) v (tubeVec i) := by
  have hσ (s : ℝ) : s.sigmoid ∈ Ioo 0 1 := ⟨s.sigmoid_pos, s.sigmoid_lt_one⟩
  have hs (s : ℝ) : 0 < latitudeScale s.sigmoid :=
    mul_pos (mul_pos four_pos (hσ s).1) (sub_pos.2 (hσ s).2)
  choose G₀ hG₀ using fun s : ℝ => hF s.sigmoid (hσ s)
  have hσ' : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hc : ContDiff ℝ ∞ fun s : ℝ => √(latitudeScale s.sigmoid) := by
    refine ContDiff.sqrt ?_ fun s => (hs s).ne'
    unfold latitudeScale
    fun_prop
  obtain ⟨G, hG, hG'⟩ := exists_smul_family (isSmoothFamily_of_isFrozen hψ h0 hw hG₀) hc
    fun s => Real.sqrt_pos.2 (hs s)
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
      fun q : ℝ × ProjectivePlane => ψ q.1.sigmoid q.2 :=
    contMDiffOn_univ.1 (hψ.contMDiffOn.comp (((hσ'.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn) fun q _ => ⟨hσ q.1, mem_univ _⟩)
  refine ⟨_, hG.comap hr (fun s => (ψ s.sigmoid).contMDiff) fun s => det_derivMatrix_pos hT _,
    fun s => (G s).posDef_comap _ _, fun s => ⟨G₀ s, G s, hG₀ s, hG' s, isIsometry_comap hT _ _⟩,
    fun s i v hv => ?_⟩
  obtain ⟨P, hP, h⟩ := hg v hv
  exact gauge_comap hT (hσ s) hw (hG₀ s) (hG' s) hv h0 (fun v hv => hψ.apply_latitudeMap (hσ s) hv)
      hP h i

end FurtherProofs.InstantonKnot
