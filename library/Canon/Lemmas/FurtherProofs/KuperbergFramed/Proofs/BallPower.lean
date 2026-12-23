/-
Maps of a closed three-manifold to the unit quaternions.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.HomotopyOffFinite
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.StandardFraming.Existence
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.RotorNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.SingleZero
import Canon.Lemmas.StatementNotions.KhovanovFlow.Embeddings.Collapse
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Maps of a closed three-manifold to the unit quaternions

Every continuous map of a closed connected oriented three-manifold to the unit quaternions is
homotopic to a power of one map: this is carried by a ball, in which it is the opposite of the
quaternion of the rotation of degree one. The map is homotopic to one off a finite set, which is
moved into the ball; there it is a map of the sphere to itself.

## Main results

* `FurtherProofs.KuperbergFramed.exists_diffeomorph_finite_subset`: a finite set is moved into a
  ball.
* `FurtherProofs.KuperbergFramed.cayleyHomeomorph`: three-space and infinity are the unit
  quaternions.
* `FurtherProofs.KuperbergFramed.exists_forall_homotopic_zpow_twist`: the powers.
-/

open Set Filter Module Manifold Manifold3.KKT Metric Function Topology NormedSpace
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A function without zeros is joined to a map to the unit sphere. -/
theorem exists_homotopic_normalize {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] {f : C(Y, sphere (0 : E) 1)} {k : unitInterval × Y → E}
    (hk : Continuous k) (h0 : ∀ z, k z ≠ 0) (hf : ∀ y, k (0, y) = f y) :
    ∃ g : C(Y, sphere (0 : E) 1), f.Homotopic g ∧ ∀ y, (g y : E) = normalize (k (1, y)) := by
  have hn : Continuous fun z => normalize (k z) :=
    (hk.norm.inv₀ fun z => norm_ne_zero_iff.2 (h0 z)).smul hk
  have hs : ∀ z, normalize (k z) ∈ sphere (0 : E) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (norm_normalize (h0 z))
  refine ⟨⟨fun y => ⟨_, hs (1, y)⟩, (hn.comp (Continuous.prodMk_right 1)).subtype_mk _⟩,
    ⟨⟨⟨fun z => ⟨_, hs z⟩, hn.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => rfl⟩⟩, fun y => rfl⟩
  show normalize (k (0, y)) = f y
  rw [hf, normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)]

/-- Maps to the unit sphere which are nowhere opposite are homotopic. -/
theorem homotopic_of_ne_neg {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] {f g : C(Y, sphere (0 : E) 1)} (h : ∀ y, (f y : E) ≠ -g y) :
    f.Homotopic g := by
  have h0 : ∀ z : unitInterval × Y,
      (1 - (z.1 : ℝ)) • (f z.2 : E) + (z.1 : ℝ) • (g z.2 : E) ≠ 0 := fun z hz => by
    have h1 := eq_neg_of_add_eq_zero_left hz
    have h2 := congrArg norm h1
    rw [norm_neg, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
      mul_one, Real.norm_of_nonneg z.1.2.1, Real.norm_of_nonneg (sub_nonneg.2 z.1.2.2)] at h2
    have h3 : (z.1 : ℝ) ≠ 0 := fun h3 => by
      rw [h3] at h2
      norm_num at h2
    rw [h2, ← smul_neg] at h1
    exact h z.2 (smul_right_injective E h3 h1)
  obtain ⟨g', hg', hn⟩ := exists_homotopic_normalize (f := f) (by fun_prop) h0 fun y => by simp
  rwa [show g' = g from ContinuousMap.ext fun y => Subtype.ext <| by
    simp [hn, normalize_eq_self_of_norm_eq_one]] at hg'

/-- A finite set of a connected three-manifold is carried into a ball by a diffeomorphism isotopic
to the identity. -/
theorem exists_diffeomorph_finite_subset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [ConnectedSpace M] {e : VecThree → M} (hi : Injective e) {S : Set M} (hS : S.Finite) :
    ∃ φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, IsSmoothlyIsotopicRefl φ ∧ φ ⁻¹' S ⊆ range e := by
  have := hS.to_subtype
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin S
  let y (x : S) : VecThree := Infinite.natEmbedding _ (ε x : ℕ)
  have hy : Injective y :=
    (Embedding.injective _).comp (Fin.val_injective.comp ε.injective)
  obtain ⟨φ, hφ, -, -, hφi⟩ := exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := 𝓡 3)
    (by simp) isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
    (hi.comp hy) Subtype.val_injective (fun _ => trivial) fun _ => trivial
  exact ⟨φ, hφi, fun x hx => ⟨y ⟨φ x, hx⟩, φ.injective (hφ ⟨φ x, hx⟩)⟩⟩

/-- The imaginary part of a real quaternion. -/
theorem vec_coe (a : ℝ) : vec (a : ℍ[ℝ]) = 0 := by
  ext i
  fin_cases i <;> simp [vec_apply]

/-- The Cayley map of three-space to the unit quaternions. -/
def cayley (w : VecThree) : ℍ[ℝ] := 1 + (2 : ℝ) • (imag w - 1)⁻¹

/-- The denominator of the Cayley map has no zeros. -/
theorem imag_sub_one_ne_zero (w : VecThree) : imag w - 1 ≠ 0 := fun h => by
  have := congrArg QuaternionAlgebra.re h
  simp at this

/-- The values of the Cayley map are unit quaternions. -/
theorem norm_cayley (w : VecThree) : ‖cayley w‖ = 1 := by
  have h1 : cayley w * (imag w - 1) = imag w + 1 := by
    rw [cayley, add_mul, smul_mul_assoc, inv_mul_cancel₀ (imag_sub_one_ne_zero w), one_mul,
      two_smul]
    abel
  have h2 : ‖imag w + 1‖ ^ 2 = ‖imag w - 1‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp [vec_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h3 := congrArg norm h1
  rw [norm_mul, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2] at h3
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 (imag_sub_one_ne_zero w))).1 h3

/-- The imaginary part of the Cayley map is a negative multiple of the vector. -/
theorem vec_cayley (w : VecThree) :
    vec (cayley w) = -(2 * (Quaternion.normSq (imag w - 1))⁻¹) • w := by
  rw [cayley, Quaternion.inv_def]
  ext i
  fin_cases i <;> simp [vec_apply] <;> ring

/-- Different vectors have different values. -/
theorem injective_cayley : Injective cayley := fun _ _ h =>
  imag_injective (sub_left_injective (inv_injective
    (smul_right_injective _ (two_ne_zero' ℝ) (add_right_injective 1 h))))

/-- The Cayley map is continuous. -/
theorem continuous_cayley : Continuous cayley :=
  continuous_const.add (Continuous.const_smul ((contDiff_imag.continuous.sub
    continuous_const).inv₀ imag_sub_one_ne_zero) (2 : ℝ))

/-- The Cayley map tends to one at infinity. -/
theorem tendsto_cayley : Tendsto cayley (cocompact VecThree) (𝓝 1) := by
  have h1 : Tendsto (fun w : VecThree => imag w - 1) (cocompact VecThree)
      (Bornology.cobounded _) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun w => ?_) (tendsto_norm_cocompact_atTop (E := VecThree))
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq (imag w - 1)]
    simp [vec_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h2 := ((tendsto_inv₀_cobounded.comp h1).const_smul (2 : ℝ)).const_add (1 : ℍ[ℝ])
  rwa [smul_zero, add_zero] at h2

/-- Every unit quaternion other than one is a value of the Cayley map. -/
theorem exists_cayley_eq {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (hg1 : g ≠ 1) : ∃ w, cayley w = g := by
  have h0 : g - 1 ≠ 0 := sub_ne_zero.2 hg1
  have h1 : (1 + (2 : ℝ) • (g - 1)⁻¹).re = 0 := by
    have h2 : Quaternion.normSq (g - 1) = 2 * (1 - g.re) := by
      rw [Quaternion.normSq_eq_norm_mul_self, ← pow_two, norm_sq_eq]
      have := norm_sq_eq g
      rw [hg, one_pow] at this
      rw [map_sub, ← Quaternion.coe_one, vec_coe, sub_zero, Quaternion.re_sub, Quaternion.re_coe]
      linarith
    have h3 : 1 - g.re ≠ 0 := fun h => Quaternion.normSq_eq_zero.not.2 h0 (by rw [h2, h, mul_zero])
    rw [Quaternion.inv_def, h2]
    simp
    field_simp
    ring
  refine ⟨vec (1 + (2 : ℝ) • (g - 1)⁻¹), ?_⟩
  have h2 := coe_re_add_imag_vec (1 + (2 : ℝ) • (g - 1)⁻¹)
  rw [h1, Quaternion.coe_zero, zero_add] at h2
  rw [cayley, h2, add_sub_cancel_left, smul_inv₀, inv_inv, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul, add_sub_cancel]

/-- The Cayley map has nowhere the value of the quaternion of the rotation of degree one. -/
theorem cayley_ne_twistQuaternion (w : VecThree) : cayley w ≠ twistQuaternion w := fun h => by
  obtain ⟨h1, h2⟩ := vec_twistQuaternion w
  have h3 : 0 < (Quaternion.normSq (imag w - 1))⁻¹ := inv_pos.2 (lt_of_le_of_ne
    Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_eq_zero.not.2 (imag_sub_one_ne_zero w))))
  rw [← h, vec_cayley, ← sub_eq_zero, ← sub_smul] at h1
  obtain rfl := (smul_eq_zero.1 h1).resolve_left (by linarith)
  have h4 := congrArg QuaternionAlgebra.re h
  rw [twistQuaternion_zero, cayley, Quaternion.inv_def] at h4
  simp [Quaternion.normSq_def'] at h4

/-- A map of three-space to the unit quaternions which tends to one extends to infinity. -/
def extendUnit {B : VecThree → ℍ[ℝ]} (hB : Continuous B) (hn : ∀ w, ‖B w‖ = 1)
    (h1 : Tendsto B (cocompact VecThree) (𝓝 1)) :
    C(OnePoint VecThree, sphere (0 : ℍ[ℝ]) 1) :=
  OnePoint.continuousMapMk ⟨fun w => ⟨B w, mem_sphere_zero_iff_norm.2 (hn w)⟩, hB.subtype_mk _⟩ 1
    (by
      rw [coclosedCompact_eq_cocompact]
      exact tendsto_subtype_rng.2 h1)

/-- The Cayley map does not take the value one. -/
theorem cayley_ne_one (w : VecThree) : cayley w ≠ 1 := fun h =>
  imag_sub_one_ne_zero w (inv_eq_zero.1 ((smul_eq_zero.1 (add_eq_left.1 h)).resolve_left
    two_ne_zero))

/-- Different points have different values. -/
theorem injective_extendUnit_cayley :
    Injective (extendUnit continuous_cayley norm_cayley tendsto_cayley) := fun x y h => by
  have h' := congrArg Subtype.val h
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · rfl
  · exact (cayley_ne_one _ h'.symm).elim
  · exact (cayley_ne_one _ h').elim
  · exact congrArg _ (injective_cayley h')

/-- Every unit quaternion is a value. -/
theorem surjective_extendUnit_cayley :
    Surjective (extendUnit continuous_cayley norm_cayley tendsto_cayley) := fun g => by
  by_cases hg : (g : ℍ[ℝ]) = 1
  · exact ⟨OnePoint.infty, Subtype.ext hg.symm⟩
  · obtain ⟨w, hw⟩ := exists_cayley_eq (norm_eq_of_mem_sphere g) hg
    exact ⟨w, Subtype.ext hw⟩

/-- **Three-space and infinity are the unit quaternions.** -/
def cayleyHomeomorph : OnePoint VecThree ≃ₜ sphere (0 : ℍ[ℝ]) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (extendUnit continuous_cayley norm_cayley tendsto_cayley)
      ⟨injective_extendUnit_cayley, surjective_extendUnit_cayley⟩)
    (extendUnit continuous_cayley norm_cayley tendsto_cayley).continuous

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **A map to the unit quaternions is homotopic to one which is one off a given ball.** -/
theorem exists_homotopic_one_off_ball [ConnectedSpace M] {e : VecThree → M}
    (heo : IsOpenEmbedding e) (q : C(M, sphere (0 : ℍ[ℝ]) 1)) :
    ∃ (q' : C(M, sphere (0 : ℍ[ℝ]) 1)) (R : ℝ), q.Homotopic q' ∧
      ∀ x ∉ e '' ball 0 R, q' x = 1 := by
  let P (p : ℝ × VecThree) : ℍ[ℝ] := (p.1 : ℍ[ℝ]) + imag p.2
  have hP : Continuous P := (contDiff_coe.continuous.comp continuous_fst).add
    (contDiff_imag.continuous.comp continuous_snd)
  have hP0 : ∀ p, p ≠ 0 → P p ≠ 0 := fun p hp h => hp (Prod.ext
    (by simpa [P] using congrArg QuaternionAlgebra.re h)
    (by simpa [P, vec_coe, vec_imag] using congrArg vec h))
  have hq0 : ∀ x, (q x : ℍ[ℝ]) ≠ 0 := fun x h => by
    have := norm_eq_of_mem_sphere (q x)
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hq : ∀ x, P ((q x : ℍ[ℝ]).re, vec (q x)) = q x := fun x => coe_re_add_imag_vec _
  obtain ⟨S, H, hS, hH, h01, h0⟩ := FloerAnalysis.SpinClass.exists_homotopy_one_off_finite
    (G := fun x => ((q x : ℍ[ℝ]).re, vec (q x)))
    ((Quaternion.continuous_re.comp (by fun_prop)).prodMk (by fun_prop)) fun x h => hq0 x (by
      rw [← hq x, h]
      ext <;> simp [P])
  obtain ⟨φ, hφ, hSe⟩ := exists_diffeomorph_finite_subset heo.injective hS
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hφ.exists_family
  let φ' : C(M, M) := ⟨φ, φ.continuous⟩
  have hqφ : q.Homotopic (q.comp φ') := ⟨⟨⟨fun z => q (Ψ z.1 z.2), q.continuous.comp
    (hΨ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))⟩,
    fun x => congrArg q (hΨ0 x), fun x => congrArg q (hΨ1 x)⟩⟩
  have hS' := hS.preimage φ.injective.injOn
  obtain ⟨R, hR⟩ := (hS'.preimage heo.injective.injOn).isBounded.subset_ball 0
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed hS'.isClosed
    (heo.isOpenMap _ isOpen_ball).isClosed_compl (disjoint_compl_right_iff_subset.2 fun x hx => by
      obtain ⟨w, rfl⟩ := hSe hx
      exact ⟨w, hR hx, rfl⟩)
  have hH0 : ∀ z : unitInterval × M, H ((z.1 : ℝ) * χ z.2) (φ z.2) ≠ 0 := fun z => by
    by_cases hz : φ z.2 ∈ S
    · rw [hχ0 hz, Pi.zero_apply, mul_zero, (h01 _).1]
      intro h
      exact hq0 _ (by rw [← hq, h]; ext <;> simp [P])
    · exact h0 _ ⟨mul_nonneg z.1.2.1 (hχ z.2).1, mul_le_one₀ z.1.2.2 (hχ z.2).1 (hχ z.2).2⟩ _ hz
  obtain ⟨q', hq', hn⟩ := exists_homotopic_normalize (f := q.comp φ')
    (k := fun z => P (H ((z.1 : ℝ) * χ z.2) (φ z.2))) (hP.comp (hH.comp
      (f := fun z : unitInterval × M => ((z.1 : ℝ) * χ z.2, φ z.2))
      ((by fun_prop : Continuous fun z : unitInterval × M => (z.1 : ℝ) * χ z.2).prodMk
        (φ.continuous.comp continuous_snd))))
    (fun z => hP0 _ (hH0 z)) fun y => by simp [(h01 _).1, hq, φ']
  refine ⟨q', R, hqφ.trans hq', fun x hx => Subtype.ext ?_⟩
  simp only [hn, Set.Icc.coe_one, one_mul, hχ1 hx, Pi.one_apply, (h01 _).2]
  rw [show P (1, 0) = 1 by ext <;> simp [P], normalize_eq_self_of_norm_eq_one norm_one]
  rfl

/-- **The maps of a closed connected oriented three-manifold to the unit quaternions are homotopic
to the powers** of a map which is one off a ball and in it is the opposite of the quaternion of the
rotation of degree one. -/
theorem exists_forall_homotopic_zpow_twist [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (e : VecThree → M) (c : C(M, sphere (0 : ℍ[ℝ]) 1)),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧ Injective e ∧
        (∀ w, (Orientation.euclidean 3).PreservesAt o e w) ∧
          (∀ w, (c (e w) : ℍ[ℝ]) = -twistQuaternion w) ∧ (∀ x ∉ range e, c x = 1) ∧
            ∀ q : C(M, sphere (0 : ℍ[ℝ]) 1), ∃ n : ℤ, q.Homotopic (c ^ n) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨e, he, hi, -, -, ho⟩ := exists_endChart_subset (-o) isOpen_univ (mem_univ x₀)
  rw [show - -o = o from Manifold.Orientation.ext fun x => neg_neg (o.toFun x)] at ho
  have heo : IsOpenEmbedding e := he.isLocalHomeomorph.isOpenEmbedding_of_injective hi
  obtain ⟨κ, hκ, hκ'⟩ := StatementNotions.KhovanovFlow.exists_collapse
    (OnePoint.isOpenEmbedding_coe (X := VecThree)) OnePoint.compl_infty.symm heo
  let τ : C(OnePoint VecThree, sphere (0 : ℍ[ℝ]) 1) :=
    extendUnit (B := fun w => -twistQuaternion w) contDiff_twistQuaternion.continuous.neg
      (fun w => (norm_neg _).trans (norm_twistQuaternion w)) (tendsto_const_nhds.congr'
        (mem_cocompact.2 ⟨closedBall 0 1, isCompact_closedBall 0 1, fun w hw => by
          show 1 = -twistQuaternion w
          rw [twistQuaternion_eq_neg_one, neg_neg]
          exact (not_le.1 (mt mem_closedBall_zero_iff.2 hw)).le⟩))
  refine ⟨e, τ.comp κ, he, hi, ho, fun w => ?_, fun x hx => ?_, fun q => ?_⟩
  · show (τ (κ (e w)) : ℍ[ℝ]) = _
    rw [hκ]
    rfl
  · show τ (κ x) = 1
    rw [hκ' x fun w hw => hx ⟨w, hw⟩]
    rfl
  obtain ⟨q', R, hq, h1⟩ := exists_homotopic_one_off_ball heo q
  let F : C(OnePoint VecThree, sphere (0 : ℍ[ℝ]) 1) :=
    extendUnit (B := fun w => (q' (e w) : ℍ[ℝ]))
      (continuous_subtype_val.comp (q'.continuous.comp heo.continuous))
      (fun w => norm_eq_of_mem_sphere _) (tendsto_const_nhds.congr' (mem_cocompact.2
        ⟨closedBall 0 R, isCompact_closedBall 0 R, fun w hw => by
          refine (congrArg Subtype.val (h1 (e w) fun h => hw ?_)).symm
          exact ball_subset_closedBall (hi.mem_set_image.1 h)⟩))
  have hF : q' = F.comp κ := ContinuousMap.ext fun x => by
    rw [ContinuousMap.comp_apply]
    by_cases hx : x ∈ range e
    · obtain ⟨w, rfl⟩ := hx
      rw [hκ]
      rfl
    · rw [hκ' x fun w hw => hx ⟨w, hw⟩, h1 x fun h => hx (image_subset_range _ _ h)]
      rfl
  have hτ : (cayleyHomeomorph : C(OnePoint VecThree, sphere (0 : ℍ[ℝ]) 1)).Homotopic τ := by
    refine homotopic_of_ne_neg fun y => ?_
    induction y using OnePoint.rec with
    | infty =>
      intro h
      have := congrArg QuaternionAlgebra.re (show (1 : ℍ[ℝ]) = -1 from h)
      norm_num at this
    | coe w => exact fun h => cayley_ne_twistQuaternion w (h.trans (neg_neg _))
  obtain ⟨n, hn⟩ := PropertyP.exists_homotopic_zpow (F.comp (cayleyHomeomorph.symm : C(_, _)))
  have hFn : F.Homotopic (τ ^ n) := by
    have h2 := hn.comp hτ
    rwa [ContinuousMap.comp_assoc, Homeomorph.symm_comp_toContinuousMap, ContinuousMap.comp_id,
      ContinuousMap.zpow_comp, ContinuousMap.id_comp] at h2
  refine ⟨n, hq.trans ?_⟩
  rw [hF, ← ContinuousMap.zpow_comp]
  exact hFn.comp (.refl κ)

end FurtherProofs.KuperbergFramed

end
