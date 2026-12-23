/-
Equations without solutions of low energy on bundles which are equivalent to quotients.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.RotationPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SymmetricSum
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ReindexedLowest
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LaterEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NearData
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Distortion
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.HighData

/-!
# No solutions of low energy near a vertex, on equivalent bundles

Let the double cover of a four-orbifold be a cylinder and the projective plane, joined along a
circle of latitude near a vertex of the plane.  Then there are no solutions of low energy over the
orbifold.  The same holds for each bundle which is equivalent to the given one, if its metric is
near the one which is carried back and its term is small.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_eventually_nearData_subset`
-/

open scoped Manifold Quaternion Topology Matrix
open Set Filter MeasureTheory Module
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq formMap_formMap rotationPart_eq
  transpose_mul_of_mem valueTurn_mul_transpose)
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The second factor of the polar decomposition is unique. -/
private theorem eq_of_mul_eq_mul {n : ℕ} {A B R S : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (h : R * A = S * B) : A = B := by
  have h1 {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (A : Matrix (Fin n) (Fin n) ℝ) : Rᵀ * (R * A) = A := by
    rw [← Matrix.mul_assoc, transpose_mul_of_mem hR, one_mul]
  obtain rfl : R = S := by
    rw [← rotationPart_eq hR (A := R * A) (by rwa [h1 hR]), h, rotationPart_eq hS (by rwa [h1 hS])]
  rw [← h1 hR A, h, h1 hR]

/-- The distance of a product of metrics from the given one. -/
private theorem distortion_mul_le {A B C R S : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hA : 0 < A.det) (hB : 0 < B.det)
    (h : R * C = A * (S * B)) : (∑ i, ∑ j, C⁻¹ i j ^ 2) ^ 2 * C.det ≤
      256 * ((∑ i, ∑ j, A⁻¹ i j ^ 2) ^ 2 * A.det * ((∑ i, ∑ j, B⁻¹ i j ^ 2) ^ 2 * B.det)) := by
  have h1 (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
      ∑ i, ∑ j, (X * Y) i j ^ 2 ≤ (∑ i, ∑ j, X i j ^ 2) * ∑ i, ∑ j, Y i j ^ 2 := by
    have h1 (i j : Fin 4) : (X * Y) i j ^ 2 ≤ (∑ k, X i k ^ 2) * ∑ k, Y k j ^ 2 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans_eq ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i j => Y i j ^ 2)]
  have h2 {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : Xᵀ * X = 1) : ∑ i, ∑ j, X i j ^ 2 = 4 := by
    have h2 := congrArg Matrix.trace hX
    rw [Finset.sum_comm]
    simpa [Matrix.trace, Matrix.mul_apply, sq] using h2
  have h3 := transpose_mul_of_mem hR
  have h4 := transpose_mul_of_mem hS
  have h5 := congrArg (·⁻¹ * R) h
  simp only [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv h3, Matrix.inv_eq_left_inv h4,
    Matrix.mul_assoc, h3, mul_one] at h5
  have h6 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1
    hR).2, (Matrix.mem_specialOrthogonalGroup_iff.1 hS).2, one_mul, one_mul] at h6
  have h7 := (h1 B⁻¹ (Sᵀ * (A⁻¹ * R))).trans (mul_le_mul_of_nonneg_left ((h1 Sᵀ _).trans
    (mul_le_mul_of_nonneg_left (h1 A⁻¹ R) (by positivity))) (by positivity))
  rw [← h5, h2 h3, h2 (X := Sᵀ) (mul_eq_one_comm.1 h4)] at h7
  rw [h6]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h7 2)
    (mul_pos hA hB).le).trans_eq ?_
  ring

/-- The rotations of the values keep the norms of the self-dual parts. -/
private theorem sum_norm_sq_formMap {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (v : FormSpace) :
    ∑ m : Fin 3, ‖formMap (valueTurn R) (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v m.succ‖ ^ 2 =
      ∑ m : Fin 3, ‖v m.succ‖ ^ 2 := by
  have h1 := congrArg (· ^ 2) (PropertyP.norm_formTurn_valueTurn hR v)
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3),
    PropertyP.formTurn_valueTurn_zero] at h1
  refine (Finset.sum_congr rfl fun m _ => ?_).trans (add_left_cancel h1)
  rw [formMap_apply_eq, LinearIsometryEquiv.norm_map, PropertyP.formTurn_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {T : MetricFrame I M 4}
  {T' : MetricFrame I' L 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph L M} {U : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set L} {R : ℝ}
  {s : Finset (Move I M)} {m : Move I M} {N : SliceDatum (𝓡 3)}
  [CompactSpace (Cover (𝓡 3) N.Slice)] {κ : Type} [Fintype κ] {S : κ → SliceDatum (𝓡 3)}
  {ε : κ → ℝ}

/-- **Near a vertex there are no solutions of low energy** over a quotient by an involution, also
on a bundle which is equivalent to the given one.  The equivalence may carry the ends to later
ones. -/
theorem QuaternionBundle.IsEquivalence.exists_eventually_nearData_subset
    [ConnectedSpace (Cover (𝓡 3) N.Slice)] (h : F'.IsEquivalence F j U K)
    {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {V : F'.Ends S ε} {W₂ : F.Ends S ε}
    {e : κ ≃ Fin 1 ⊕ Fin 1} (hW₂ : W₂.IsReindexed W e) {c : ℝ} (hc : 0 ≤ c)
    (hj : ∀ k t y, R < ε k * t → j ((V.endAt k).map (t, y)) = (W₂.endAt k).map (t + ε k * c, y))
    {W' : F.onCover.Ends (fun k => (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).onCover)
      (Sum.elim (fun _ => -1) fun _ => 1)} (hW' : W.IsBelow W')
    {W₁ : F.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover}
    (hW₁ : W₁.IsReindexed W' (Equiv.refl _)) (hs : OrbifoldSpace.IsInvolution s m)
    (D : InstantonKnot.LatitudeSum W₁) (hE : finrank ℝ E = 4) (hN : N.term = 0)
    (hN' : N.onCover.term.IsRegular)
    (hM : ∀ U : Set (Cover I M), IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W₁.time x)
    (hT : ∀ B, N.onCover.term.IsCritical B →
      N.onCover.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B) {i : Fin 3}
    (hi : i ≠ 2) {C C' : Set L} (hC : IsCompact C) (hCi : Disjoint (proj ⁻¹' (j '' C)) (D.line i))
    (hC' : D.HasDiscsOff (D.line i ∪ proj ⁻¹' (j '' C'))) (b : ℝ) :
    ∃ δ > 0, ∀ᶠ σ in Filter.comap Real.sigmoid (𝓝 ((i : ℕ) : ℝ)), ∀ G₀ : T.Stretch,
      (∀ x, (G₀.toFun x).PosDef) → (∀ y, G₀.toFun (proj y) = (D.metric σ).toFun y) →
        F'.nearData (h.comap G₀) C C' b δ ⊆ V.highData (Real.pi ^ 2 / 4) := by
  obtain ⟨W₃, hWj, -, hWl, -⟩ := W₂.exists_later hc
  -- the given metric of the first orbifold on the second one
  obtain ⟨b₁, hb₁⟩ := MetricFrame.Stretch.exists_distortion_le
    (fun x => (h.symm.posDef_comap 1 x).isStraight) (hC.image h.continuous)
  obtain ⟨δ, hδ, h1⟩ := hW'.exists_eventually_mem_highData hW₁ hs D hE hN hN' hM hT hi
    (hC.image h.continuous) hCi hC' (256 * (|b| * |b₁|))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1] with σ h1 G₀ hG₀ hσ
  rintro ⟨G', τ'⟩ ⟨hz, B, hBC, hB, hBb, hBτ⟩
  have hcomap (G' : T'.Stretch) : (T'.stretch G').IsIsometry (T.stretch (h.symm.comap G')) j :=
    MetricFrame.IsIsometry.symm (h.symm.isIsometry_comap G')
  have hturn {G' : T'.Stretch} {G : T.Stretch} (hG : (T'.stretch G').IsIsometry (T.stretch G) j)
      (x : L) : h.turn G' G x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    (h.isBundleMap.stretch G' G fun x _ => (h.turn_mul G' G x).symm).mem_specialOrthogonalGroup hG
      (h.mem_source x)
  -- the equation on the second orbifold
  have hG (x : M) := h.symm.posDef_comap G' x
  have hjG := hcomap G'
  set G := h.symm.comap G'
  have hR := hturn hjG
  let τ (A : M → FormSpace) (y : M) : FormSpace :=
    formMap (valueTurn (h.turn G' G (j.symm y)))ᵀ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (τ' (h.carry A) (j.symm y))
  have hτ (A : M → FormSpace) (x : L) : τ' (h.carry A) x =
      formMap (valueTurn (h.turn G' G x)) (U x).symm (τ A (j x)) := by
    simp only [τ, h.symm_apply_apply, formMap_formMap, valueTurn_mul_transpose (hR x)]
    ext i : 1
    simp
  have hjB : MeasurableSet (j '' B) := h.homeomorph.measurableEmbedding.measurableSet_image.2 hB
  have hjC {y : M} (hy : y ∉ j '' C) : j.symm y ∉ C := fun hx => hy ⟨_, hx, h.apply_symm_apply y⟩
  refine h.mem_highData (fun k t y ht => (hj k t y ht).trans (hWj k t y).symm) hjG (fun A _ => hτ A)
    (QuaternionBundle.Ends.highData_subset_of_withLimits_eq hWl <| hW₂.highData_subset <|
      h1 1 one_pos 0 ⟨le_rfl, zero_le_one⟩ G τ (j '' B) hjB ?_ (fun y hy => ?_) (fun y hy => ?_)
        (fun A hA y hy => ?_) fun A hA hsol => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_image_of_mem j (hBC hx).1, mem_image_of_mem j (hBC hx).2⟩
  · rw [← hσ, ← h.apply_symm_apply (proj y)]
    exact eq_of_mul_eq_mul (hR _) (hturn (h.isIsometry_comap G₀) _) (hG _) (hG₀ _) ((h.turn_mul _ _
      _).trans ((congrArg (· * h.matrix _) (hz _ (hjC hy)).1).trans (h.turn_mul _ _ _).symm))
  · obtain ⟨⟨x, hx, hxy⟩, hxB⟩ := hy
    have h2 := distortion_mul_le (hR x) (hturn (hcomap 1) x) (G'.det_pos x)
      ((h.symm.comap 1).det_pos (j x)) (C := G.toFun (j x)) (by
        rw [h.turn_mul, h.turn_mul]
        exact congrArg (G'.toFun x * ·) (one_mul _).symm)
    refine (show G.cover.distortion y = G.distortion (j x) from
      congrArg G.distortion hxy.symm).trans_le (h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul
        ((hBb x ⟨hx, fun hB => hxB ⟨x, hB, hxy⟩⟩).trans (le_abs_self b))
          ((hb₁ (j x) (mem_image_of_mem j hx) 1 ⟨zero_le_one, le_rfl⟩ (h.symm.comap 1) ?_).trans
            (le_abs_self b₁)) ?_ (abs_nonneg b)) (by norm_num)))
    · simp
    · exact mul_nonneg (sq_nonneg _) ((h.symm.comap 1).det_pos _).le
  · have h2 : τ' (h.carry A) (j.symm (proj y)) = 0 :=
      (hz _ (hjC hy)).2 _ (h.isConnection_carry.2 hA)
    have h3 := congrFun (D.fixedTerm_eq_zero (fun _ _ => rfl) 1
      (QuaternionBundle.isConnection_comp_proj_iff.2 hA)) y
    rw [(D.isOver 1).fixedTerm_eq] at h3
    show formMap _ _ (τ' (h.carry A) (j.symm (proj y))) =
      D.fixedTerm.toFun (A ∘ proj) y + (0 : ℝ) • _
    rw [h2, map_zero, zero_smul, add_zero, h3]
    rfl
  · have hji (B : Set L) : j ⁻¹' (j '' B) = B := h.homeomorph.injective.preimage_image B
    have h2 (x : L) (i : Fin 3) :
        (F'.stretch G').selfDualCurvature (G'.components (h.carry A)) i x +
          τ' (h.carry A) x i.succ = 0 := by
      have h2 : F'.theory.equation G' (h.carry A) x + τ' (h.carry A) x = formMap (valueTurn
          (h.turn G' G x)) (U x).symm (F.theory.equation G A (j x) + τ A (j x)) := by
        rw [h.equation_carry hR (fun x => (h.turn_mul G' G x).symm) hA.1, hτ, ← map_add]
      have h3 := (sum_norm_sq_formMap (hR x) (U x).symm _).trans (Finset.sum_eq_zero fun m _ => by
        rw [show (F.theory.equation G A (j x) + τ A (j x)) m.succ = 0 from hsol (j x) m, norm_zero,
          zero_pow two_ne_zero])
      rw [← h2, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h3
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (h3 i (Finset.mem_univ i)))
    obtain ⟨h3, h4⟩ := hBτ (h.carry A) (h.isConnection_carry.2 hA) h2
    refine ⟨h3.trans_eq ?_, Eq.trans_le ?_ h4⟩
    · rw [← h.setIntegral_chargeDensity_carry hA hjB, hji]
    · rw [← (hjG.measurePreserving h.source_eq h.target_eq).map_eq]
      refine (h.homeomorph.measurableEmbedding.setIntegral_map _ _).trans ?_
      rw [show h.homeomorph ⁻¹' (j '' C \ j '' B) = C \ B from
        congrArg₂ (· \ ·) (hji C) (hji B)]
      exact integral_congr_ae (.of_forall fun x => ((congrArg (fun v : FormSpace =>
        ∑ i : Fin 3, ‖v i.succ‖ ^ 2) (hτ A x)).trans (sum_norm_sq_formMap (hR x) _ _)).symm)

end FurtherProofs.Orbifold
