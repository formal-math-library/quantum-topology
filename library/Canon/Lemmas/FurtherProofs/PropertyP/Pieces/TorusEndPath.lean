/-
Torus ends with given rotations of the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TorusEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedSpace

/-!
# Torus ends with given rotations of the frame

The coordinate fields of an end which is `T³ × (0, ∞)` as a manifold have a matrix in the frame.  If
a path joins this matrix to rotations which do not depend on the time, then the frame can be changed
far out so that the end becomes a torus end with these rotations.  A complex structure which the
rotations carry to a constant one has no torsion there.

## Main results

* `FurtherProofs.PropertyP.IsTorusTube.exists_function`: functions on the end.
* `FurtherProofs.PropertyP.IsTorusTube.exists_torusEnd_of_path`: the torus end.
* `FurtherProofs.PropertyP.TorusEnd.leftCommutator_eq_zero`: the complex structure.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold
open Gauge.CurvatureEstimates (basisVec)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {e : Fin 4 → (x : M) → TangentSpace I x}

namespace IsTorusTube

variable {s : G → Fin 3 → ℝ} {Φ : ℝ × (Fin 3 → ℝ) → M}

/-- **Functions on the end.**  A function of the coordinates which respects the periods and the
group, and is constant at early times, is a smooth function on the manifold. -/
theorem exists_function (h : IsTorusTube I s Φ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : ℝ × (Fin 3 → ℝ) → V} (hF : ContDiffOn ℝ ∞ F {p | 0 < p.1})
    (hFn : ∀ t x (n : Fin 3 → ℤ), 0 < t → F (t, fun i => x i + n i) = F (t, x))
    (hFG : ∀ t x g, 0 < t → F (t, fun i => x i + s g i) = F (t, x)) {c : V}
    (hc : ∀ t x, 0 < t → t < 1 → F (t, x) = c) :
    ∃ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f ∧ (∀ (g : G) x, f (g • x) = f x) ∧
      (∀ t x, 0 < t → f (Φ (t, x)) = F (t, x)) ∧ ∀ x ∉ Φ '' {p | 1 ≤ p.1}, f x = c := by
  obtain ⟨f, hf, hf0, hfs⟩ := exists_descend isOpen_pos h.isLocalDiffeomorphAt
    (contMDiffOn_iff_contDiffOn.2 hF) (fun p hp p' hp' hpp' => by
      obtain ⟨h1, n, hn⟩ := (h.eq_iff p.1 p'.1 p.2 p'.2 hp hp').1 hpp'
      have h2 : p = (p'.1, fun i => p'.2 i + n i) := Prod.ext h1 (funext hn)
      rw [h2, hFn _ _ _ hp']) fun _ => c
  have hfc : ∀ x ∉ Φ '' {p | 1 ≤ p.1}, f x = c := fun x hx => by
    by_cases hxS : x ∈ Φ '' {p | 0 < p.1}
    · obtain ⟨p, hp, rfl⟩ := hxS
      rw [hf p hp]
      exact hc p.1 p.2 hp (not_le.1 fun h1 => hx ⟨p, h1, rfl⟩)
    · exact hf0 x hxS
  refine ⟨f, fun x => ?_, fun g x => ?_, fun t x ht => hf (t, x) ht, hfc⟩
  · by_cases hx : x ∈ Φ '' {p | 1 ≤ p.1}
    · obtain ⟨p, hp, rfl⟩ := hx
      exact hfs p (show 0 < p.1 from one_pos.trans_le hp)
    · refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
      filter_upwards [(h.isClosed_image 1 one_pos).isOpen_compl.mem_nhds hx] with y hy
      exact hfc y hy
  · have h1 {t : ℝ} (y : Fin 3 → ℝ) (ht : 0 < t) : f (g • Φ (t, y)) = f (Φ (t, y)) := by
      rw [h.smul g t y ht, hf (t, _) ht, hf (t, y) ht, hFG t y g ht]
    by_cases hx : x ∈ Φ '' {p | 0 < p.1}
    · obtain ⟨p, hp, rfl⟩ := hx
      exact h1 p.2 hp
    · rw [hf0 x hx]
      refine hf0 _ ?_
      rintro ⟨p, hp, hpx⟩
      exact hx ⟨(p.1, fun i => p.2 i + s g⁻¹ i), hp, by
        rw [← h.smul g⁻¹ p.1 p.2 hp, hpx, inv_smul_smul]⟩

/-- **A torus end with given rotations.**  If the matrix of the coordinate fields in the frame can
be joined to rotations which do not depend on the time, the frame may be changed far out so that the
end becomes a torus end with these rotations. -/
theorem exists_torusEnd_of_path (h : IsTorusTube I s Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) {γ : ℝ × ℝ × (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun p => γ p i j) {p | 0 < p.2.1})
    (hdet : ∀ p, 0 < p.2.1 → 0 < (γ p).det)
    (hγn : ∀ r t x (n : Fin 3 → ℤ), 0 < t → γ (r, t, fun i => x i + n i) = γ (r, t, x))
    (hγG : ∀ r t x g, 0 < t → γ (r, t, fun i => x i + s g i) = γ (r, t, x))
    (h0 : ∀ p : ℝ × (Fin 3 → ℝ), 0 < p.1 → ∀ i,
      mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ p (endBasis i) = ∑ j, γ (0, p) i j • e j (Φ p))
    {R : (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h1 : ∀ t x, 0 < t → γ (1, t, x) = R x) :
    ∃ e' : Fin 4 → (x : M) → TangentSpace I x, IsLocalFrameOn I E ∞ e' univ ∧ IsTwist e' q ∧
      (∀ x, x ∉ Φ '' {p | 1 ≤ p.1} → ∀ i, e' i x = e i x) ∧
      ∃ (T : TorusEnd e' G) (τ : M → ℝ), (∀ p, T.toFun p = Φ (p.1 + 2, p.2)) ∧
        (T.length = fun _ => 1) ∧ T.turn = R ∧ T.shift = s ∧ IsTorusTime τ fun _ : Fin 1 => T := by
  let lam : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  have hlam : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hlam0 {t : ℝ} (h2 : t < 1) : lam t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hlam1 {t : ℝ} (h2 : 2 ≤ t) : lam t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  -- the matrix of the new frame
  let D : ℝ × (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun p => (γ (lam p.1, p))⁻¹ * γ (0, p)
  have hD1 {p : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) : γ (lam p.1, p) * D p = γ (0, p) := by
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (hdet _ hp).ne'.isUnit, one_mul]
  have hD0 {p : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) : 0 < (D p).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (inv_pos.2 (hdet _ hp)) (hdet _ hp)
  have h2 (i j : Fin 4) := h.exists_function (F := fun p => D p i j) (c := (1 : Matrix _ _ ℝ) i j)
    (by
      simp only [D, Matrix.mul_apply]
      refine ContDiffOn.sum fun k _ => (contDiffOn_matrix_inv_apply (fun i j => (hγ i j).comp
        ((hlam.comp contDiff_fst).prodMk contDiff_id).contDiffOn fun p hp => hp) (fun p hp =>
        (hdet _ hp).ne') i k).mul ((hγ k j).comp (contDiff_prodMk_right 0).contDiffOn
          fun p hp => hp))
    (fun t x n ht => by simp only [D, hγn _ _ _ _ ht]) (fun t x g ht => by
      simp only [D, hγG _ _ _ _ ht]) fun t x ht ht1 => by
    simp only [D, hlam0 ht1, Matrix.nonsing_inv_mul _ (hdet (0, t, x) ht).ne'.isUnit]
  choose m hm hmG hmΦ hm1 using h2
  let A : M → Matrix (Fin 4) (Fin 4) ℝ := fun x => Matrix.of fun i j => m i j x
  have hA {t : ℝ} {x : Fin 3 → ℝ} (ht : 0 < t) : A (Φ (t, x)) = D (t, x) :=
    Matrix.ext fun i j => hmΦ i j t x ht
  have hA1 {x : M} (hx : x ∉ Φ '' {p | 1 ≤ p.1}) : A x = 1 := Matrix.ext fun i j => hm1 i j x hx
  have hA0 (x : M) : 0 < (A x).det := by
    by_cases hx : x ∈ Φ '' {p | 1 ≤ p.1}
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp0 : 0 < p.1 := one_pos.trans_le hp
      rw [hA hp0]
      exact hD0 hp0
    · rw [hA1 hx, Matrix.det_one]
      exact one_pos
  -- the time
  obtain ⟨τ, hτ, hτG, hτΦ, hτ1⟩ := h.exists_function (F := fun p => lam p.1 * (p.1 - 1) - 1)
    (c := -1) (((hlam.mul (contDiff_id.sub contDiff_const)).sub contDiff_const).comp
      contDiff_fst).contDiffOn (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun t _ _ ht => by
    simp only [hlam0 ht, zero_mul, zero_sub]
  refine ⟨fun i x => ∑ j, A x i j • e j x, (isLocalFrameOn_sum_smul he hm hA0).1,
    ⟨ht.contMDiff_smul, ht.eq_one_of_smul_eq, fun g i x => ?_, ht.norm_eq_one, ht.mul⟩,
    fun x hx i => ?_, ⟨fun p => Φ (p.1 + 2, p.2), fun _ => 1, R, s, fun _ => one_pos, fun i j => ?_,
      hR, ?_, fun t x i ht0 => ?_, fun t t' x y ht0 ht0' => ?_, fun g t x ht0 => ?_⟩, τ,
    fun _ => rfl, rfl, rfl, rfl, ⟨hτ, hτG, fun _ t x ht0 => ?_, fun x hx => ?_, fun _ _ _ _ _ _ _ =>
      Subsingleton.elim _ _⟩⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ht.mfderiv_smul]
    exact congrArg (· • e j (g • x)) (hmG i j g x).symm
  · simp [hA1 hx, Matrix.one_apply]
  · simp only [← h1 1 _ one_pos]
    exact (hγ i j).comp_contDiff (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      fun x => show (0 : ℝ) < 1 from one_pos
  · exact h.contMDiffOn.comp ((contDiff_fst.add contDiff_const).prodMk
      contDiff_snd).contMDiff.contMDiffOn fun p (hp : 0 < p.1) => show 0 < p.1 + 2 by linarith
  · have h3 : 0 < t + 2 := by linarith
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ))
        (fun p : ℝ × (Fin 3 → ℝ) => (p.1 + 2, p.2)) (t, x)
        (ContinuousLinearMap.id ℝ (ℝ × (Fin 3 → ℝ))) := by
      have h5 : (fun p : ℝ × (Fin 3 → ℝ) => (p.1 + 2, p.2)) = fun p => id p + (2, 0) :=
        funext fun p => Prod.ext rfl (add_zero p.2).symm
      rw [h5]
      exact ((hasFDerivAt_id (𝕜 := ℝ) ((t, x) : ℝ × (Fin 3 → ℝ))).add_const _).hasMFDerivAt
    have h5 : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ (t + 2, x) :=
      (h.contMDiffOn.contMDiffAt (isOpen_pos.mem_nhds h3)).mdifferentiableAt (by simp)
    refine (congrArg (fun L : ℝ × (Fin 3 → ℝ) →L[ℝ] E => L (endBasis i))
      (h5.hasMFDerivAt.comp (t, x) h4).mfderiv).trans ((h0 (t + 2, x) h3 i).trans ?_)
    have h6 : (Fin.cons 1 fun _ => 1 : Fin 4 → ℝ) i = 1 := Fin.cases rfl (fun _ => rfl) i
    rw [h6, one_smul, sum_smul_sum_smul, hA h3, ← h1 (t + 2) x h3, ← hD1 h3, hlam1 (by linarith)]
  · exact (h.eq_iff _ _ _ _ (by linarith) (by linarith)).trans (by rw [add_left_inj])
  · exact h.smul g _ _ (by linarith)
  · rw [hτΦ _ _ (by linarith), hlam1 (by linarith)]
    ring
  · obtain ⟨p, hp, rfl⟩ := by_contra fun h3 => absurd hx (not_lt.2 ((hτ1 x h3).trans_le (by simp)))
    have hp1 : 1 ≤ p.1 := hp
    rw [hτΦ p.1 p.2 (by linarith)] at hx ⊢
    have h3 : 2 < p.1 := by
      by_contra! h3
      nlinarith [Real.smoothTransition.le_one (p.1 - 1)]
    refine ⟨0, p.2, congrArg Φ (Prod.ext ?_ rfl)⟩
    rw [hlam1 h3.le]
    ring

end IsTorusTube

/-- **Complex structures on the end.**  If the rotations carry the quaternion `v` to a constant one,
then the deformation operator on the end is linear for left multiplication by `v`. -/
theorem TorusEnd.leftCommutator_eq_zero (T : TorusEnd e G) (he : IsLocalFrameOn I E ∞ e univ)
    {v w : ℍ[ℝ]} (h : ∀ x, quaternionTurn (T.turn x) v = w) {t : ℝ} (ht : 0 < t)
    (x : Fin 3 → ℝ) : leftCommutator he (fun _ => v) (T.toFun (t, x)) = 0 := by
  have := FiniteDimensional.complete ℝ E
  let f : Fin 4 → (y : EuclideanSpace ℝ (Fin 4)) → TangentSpace (𝓡 4) y := fun i _ => basisVec i
  have hf : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ f univ := by
    have h1 : ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis = fun i => basisVec i :=
      funext fun i => by simp
    have h2 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent
    have h3 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq.ge
    rw [h1] at h2 h3
    exact ⟨fun _ => h2, fun _ => h3, fun i =>
      contMDiffOn_vectorSpace_iff_contDiffOn.2 (contDiffOn_const (c := basisVec i))⟩
  have hf0 (i j k y) : structureFunction hf i j k y = 0 := by
    rw [structureFunction, FlatTorus.mlieBracket_eq_zero_of_const (v := basisVec i)
      (w := basisVec j) (fun _ => rfl) (fun _ => rfl), map_zero]
  -- the frame of the manifold in the coordinates
  let R : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ := fun y =>
    T.turn (torusCoord T.length y).2
  have hR (y) : R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := T.turn_mem _
  have hR1 (y) : (R y)ᵀ * R y = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (hR y)).1
  have hR' (y) : (R y)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2
      ((congrArg ((R y)ᵀ * ·) (Matrix.transpose_transpose _)).trans (hR1 y)), by
        rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 (hR y)).2]⟩
  have hRs (i j) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun y => (R y)ᵀ i j :=
    ((T.contDiff_turn j i).comp (contDiff_snd.comp (torusCoord T.length).contDiff)).contMDiff
  have hf' := (isLocalFrameOn_sum_smul hf hRs fun y => by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hR' y)).2]
    exact one_pos).1
  set f' : Fin 4 → (y : EuclideanSpace ℝ (Fin 4)) → TangentSpace (𝓡 4) y := fun i y =>
    ∑ j, (R y)ᵀ i j • f j y
  have h1 {y : EuclideanSpace ℝ (Fin 4)} (hy : 0 < y 0) (i) :
      mfderiv (𝓡 4) I T.coord y (f' i y) = e i (T.coord y) := by
    rw [map_sum]
    refine (Finset.sum_congr rfl fun j _ => ((mfderiv (𝓡 4) I T.coord y).map_smul _ _).trans
      (congrArg ((R y)ᵀ i j • ·) (T.mfderiv_coord hy j))).trans ?_
    refine (sum_smul_sum_smul _ _ _ i).trans ?_
    rw [hR1]
    simp [Matrix.one_apply]
  set p := torusPoint T.length (t, x)
  have hp : 0 < p 0 := (torusPoint_apply_zero (t, x)).symm ▸ ht
  have h2 : leftCommutator hf' (fun _ => v) p = 0 := by
    refine leftCommutator_turn_eq_zero (he := hf) (s := fun _ => w) hR' (fun _ _ => rfl)
      contMDiff_const contMDiff_const (fun y => ?_) ?_
    · have h3 := mul_leftMatrix (hR y) v
      rw [h] at h3
      have h4 : leftMatrix v = leftMatrix (quaternionTurn (R y)ᵀ w) := by
        rw [← mul_one (leftMatrix (quaternionTurn _ w)), ← hR1 y, ← mul_assoc,
          ← mul_leftMatrix (hR' y), mul_assoc, ← h3, ← mul_assoc, hR1, one_mul]
      have h5 (i) := congrFun (congrFun h4 i) 0
      exact Quaternion.ext _ _ (h5 0) (h5 1) (h5 2) (h5 3)
    · have h3 (k) : selfDualConnection hf k p = 0 := by
        ext <;> simp [selfDualConnection, frameLeviCivitaCoeff, hf0, selfDual]
      simp [leftCommutator_eq, h3, frameDeriv_fun_const, Ring.lie_def,
        isBoundedLinearMap_formLeft.map_zero]
  have h3 := structureFunction_eq_of_mfderiv he hf' (p := p)
    (T.contMDiffOn_coord.contMDiffAt ((isOpen_slab isOpen_Ioi).mem_nhds hp)) (by
      filter_upwards [(isOpen_slab isOpen_Ioi).mem_nhds hp] with y hy using h1 hy)
  have h4 (k) : selfDualConnection hf' k p = selfDualConnection he k (T.coord p) := by
    simp only [selfDualConnection, frameLeviCivitaCoeff, h3]
    rfl
  rw [← h2, leftCommutator_eq, leftCommutator_eq]
  simp only [frameDeriv_fun_const, h4]
  rw [TorusEnd.coord, torusCoord_torusPoint T.length_pos]

end FurtherProofs.PropertyP
