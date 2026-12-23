/-
Orientation-preserving piecewise linear homeomorphisms of three-dimensional complexes compose.
-/
import Canon.Lemmas.FurtherNotions.OrientedPL.Pieces
import Canon.Lemmas.SimplicialComplex.PLEquivComposition

/-!
# Inverses and composites of orientation-preserving piecewise linear homeomorphisms

For a composite, the orientations are compared on four points of a tetrahedron with images in one
tetrahedron of the middle complex, where the first map is affine.

## Main results

* `FurtherNotions.OrientedPL.IsOrientationPreserving.symm`: inverses.
* `FurtherNotions.OrientedPL.IsOrientationPreserving.trans`: composites.
* `FurtherNotions.OrientedPL.IsOrientationPreserving.unique`: the carried orientation is unique.
-/

open Geometry.SimplicialComplex Matrix

noncomputable section

namespace FurtherNotions.OrientedPL

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
  {M : PreAbstractSimplicialComplex U} {P : Set (Fin 4 → V)} {Q : Set (Fin 4 → W)}
  {R : Set (Fin 4 → U)} {e : PLEquiv K.realization L.realization}

/-- A tetrahedron of an oriented complex has a positive ordering. -/
theorem exists_mem_image_eq (hP : K.IsOrientation P) {s : Finset V} (hs : s ∈ K.faces)
    (h4 : s.card = 4) : ∃ v ∈ P, Finset.univ.image v = s := by
  let v : Fin 4 → V := fun i => (s.equivFinOfCardEq h4).symm i
  have hv : Function.Injective v :=
    Subtype.val_injective.comp (s.equivFinOfCardEq h4).symm.injective
  have himg : Finset.univ.image v = s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ ((s.equivFinOfCardEq h4).symm i).2,
      fun hx => ⟨s.equivFinOfCardEq h4 ⟨x, hx⟩, by simp [v]⟩⟩
  by_cases hvP : v ∈ P
  · exact ⟨v, hvP, himg⟩
  · refine ⟨v ∘ Equiv.swap 0 1, ?_, ?_⟩
    · exact (hP.2.1 v hv (himg ▸ hs) _).2 (iff_of_false hvP (by decide))
    · rw [← himg, ← Finset.image_image, Finset.image_univ_equiv]

/-- The inverse of an orientation-preserving piecewise linear homeomorphism preserves the
orientations. -/
theorem IsOrientationPreserving.symm (hQ : L.IsOrientation Q)
    (he : IsOrientationPreserving e P Q) : IsOrientationPreserving e.symm Q P := by
  intro w hw v hv q hq hp haff
  have key : e.symm.toEquiv = e.toEquiv.symm := rfl
  simp only [key] at hp haff ⊢
  have hback : ∀ i, e.toEquiv (e.toEquiv.symm (q i)) = q i := fun i => e.toEquiv.apply_symm_apply _
  have hq' : ∀ i, ∀ y ∉ Finset.univ.image w, (q i : W →₀ ℝ) y = 0 := fun i y hy =>
    hq i y fun h => hy (by simpa using h)
  have h := he v hv w hw (fun i => e.toEquiv.symm (q i)) hp (fun i y hy => by
    rw [hback]; exact hq i y hy) fun c hc x hx => by
      simp only [hback]
      have hy := haff c hc ⟨_, sum_smul_mem_space (hQ.1 w hw).2 hq' hc⟩ rfl
      have hxy : x = e.toEquiv.symm ⟨_, sum_smul_mem_space (hQ.1 w hw).2 hq' hc⟩ :=
        Subtype.ext (hx.trans hy.symm)
      rw [hxy, e.toEquiv.apply_symm_apply]
  simp only [hback] at h
  rwa [mul_comm] at h

/-- A composite of orientation-preserving piecewise linear homeomorphisms preserves the
orientations. -/
theorem IsOrientationPreserving.trans (hP : K.IsOrientation P) (hQ : L.IsOrientation Q)
    {e' : PLEquiv L.realization M.realization} (he : IsOrientationPreserving e P Q)
    (he' : IsOrientationPreserving e' Q R) : IsOrientationPreserving (e.trans e') P R := by
  intro v hv u hu p hp hpu haff
  by_cases hdet : (Matrix.of fun i j => (p i : V →₀ ℝ) (v j)).det = 0
  · simp [hdet]
  have hp1 : ∀ i, ∀ x ∉ Finset.univ.image v, (p i : V →₀ ℝ) x = 0 := fun i x hx =>
    hp i x fun h => hx (by simpa using h)
  obtain ⟨A, t, p', hA, hA1, htL, hp', ht, haff', hli⟩ :=
    exists_affine_piece e (hP.1 v hv).2 hp1 (linearIndependent_of_det_ne_zero hdet)
  obtain ⟨w, hw, rfl⟩ := exists_mem_image_eq hQ htL
    (le_antisymm (hQ.2.2.2.2 t htL) (four_le_card ht hli))
  have ht' : ∀ k, ∀ y ∉ Set.range w, (e.toEquiv (p' k) : W →₀ ℝ) y = 0 := fun k y hy =>
    ht k y fun h => hy (by simpa using h)
  have hval : ∀ k, (e'.toEquiv (e.toEquiv (p' k)) : U →₀ ℝ) =
      ∑ i, A k i • ((e.trans e').toEquiv (p i) : U →₀ ℝ) :=
    fun k => haff _ (hA1 k) _ (hp' k)
  have hp0 : ∀ k, ∀ x ∉ Finset.univ.image v, (p' k : V →₀ ℝ) x = 0 := fun k x hx => by
    simp [hp', hp1 _ x hx]
  have h1 := he v hv w hw p' (fun k x hx => hp0 k x fun h => hx (by simpa using h)) ht' haff'
  have h2 := he' w hw u hu (fun k => e.toEquiv (p' k)) ht' (fun k y hy => by
    rw [hval]; simp [hpu _ y hy]) fun c hc y hy => by
      have hzy : e.toEquiv ⟨_, sum_smul_mem_space (hP.1 v hv).2 hp0 hc⟩ = y :=
        Subtype.ext ((haff' c hc _ rfl).trans hy.symm)
      have hcA : c ᵥ* A ∈ _root_.stdSimplex ℝ (Fin 4) := by
        refine ⟨fun i => ?_, ?_⟩ <;> simp only [Matrix.vecMul, dotProduct]
        · exact Finset.sum_nonneg fun k _ => mul_nonneg (hc.1 k) ((hA1 k).1 i)
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, (hA1 _).2, mul_one, hc.2]
      have h := haff (c ᵥ* A) hcA ⟨_, sum_smul_mem_space (hP.1 v hv).2 hp0 hc⟩ (by
        simp only [hp', Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm)
      rw [← hzy]
      refine h.trans ?_
      simp only [hval, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
  have hV : (Matrix.of fun k j => (p' k : V →₀ ℝ) (v j)) =
      A * Matrix.of fun i j => (p i : V →₀ ℝ) (v j) := by
    ext k j
    simp [hp', Matrix.mul_apply]
  have hU : (Matrix.of fun k j => (e'.toEquiv (e.toEquiv (p' k)) : U →₀ ℝ) (u j)) =
      A * Matrix.of fun i j => ((e.trans e').toEquiv (p i) : U →₀ ℝ) (u j) := by
    ext k j
    rw [Matrix.of_apply, hval]
    simp [Matrix.mul_apply]
  rw [hV, Matrix.det_mul] at h1
  rw [hU, Matrix.det_mul] at h2
  have hb := det_ne_zero_of_linearIndependent ht' hli
  generalize (Matrix.of fun i j => (p i : V →₀ ℝ) (v j)).det = a at h1 ⊢
  generalize (Matrix.of fun i j => ((e.trans e').toEquiv (p i) : U →₀ ℝ) (u j)).det = c at h2 ⊢
  generalize (Matrix.of fun k j => (e.toEquiv (p' k) : W →₀ ℝ) (w j)).det = b at h1 h2 hb
  by_contra hneg
  nlinarith [mul_nonneg h1 h2, mul_pos (mul_pos (mul_self_pos.2 hb) (mul_self_pos.2 hA))
    (neg_pos.2 (lt_of_not_ge hneg))]

/-- Of two orientations to which one orientation is carried, each contains the other. -/
theorem IsOrientationPreserving.subset {Q' : Set (Fin 4 → W)} (hP : K.IsOrientation P)
    (hQ : L.IsOrientation Q) (hQ' : L.IsOrientation Q') (he : IsOrientationPreserving e P Q)
    (he' : IsOrientationPreserving e P Q') : Q ⊆ Q' := by
  intro w hw
  obtain ⟨hwi, hwL⟩ := hQ.1 w hw
  by_contra hw'
  have hswap : w ∘ Equiv.swap 0 1 ∈ Q' :=
    (hQ'.2.1 w hwi hwL _).2 (iff_of_false hw' (by decide))
  have hmem : ∀ i, w i ∈ Finset.univ.image w := fun i =>
    Finset.mem_image_of_mem w (Finset.mem_univ i)
  let q : Fin 4 → L.realization.space := fun i => ⟨Finsupp.single (w i) 1,
    mem_space_iff.2 ⟨_, (image_single_mem_faces_onFinsupp L _).2 hwL, subset_convexHull ℝ _
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hmem i)))⟩⟩
  have hq : ∀ i, ∀ y ∉ Finset.univ.image w, (q i : W →₀ ℝ) y = 0 := fun i y hy =>
    Finsupp.single_eq_of_ne fun h => hy (h ▸ hmem i)
  obtain ⟨A, t, q', hA, -, htK, hq', ht, haff, hli⟩ := exists_affine_piece e.symm hwL hq
    ((Finsupp.linearIndependent_single_one ℝ W).comp w hwi)
  obtain ⟨v, hv, rfl⟩ := exists_mem_image_eq hP htK
    (le_antisymm (hP.2.2.2.2 t htK) (four_le_card ht hli))
  have hq0 : ∀ i, ∀ y ∉ Set.range w, (q' i : W →₀ ℝ) y = 0 := fun i y hy => by
    simp [hq', hq _ y fun h => hy (by simpa using h)]
  have hp0 : ∀ i, ∀ x ∉ Set.range v, (e.symm.toEquiv (q' i) : V →₀ ℝ) x = 0 := fun i x hx =>
    ht i x fun h => hx (by simpa using h)
  have h1 := he.symm hQ w hw v hv q' hq0 hp0 haff
  have h2 := he'.symm hQ' _ hswap v hv q' (fun i y hy => hq0 i y fun h => hy (by
    rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ])) hp0 haff
  have hdet : (Matrix.of fun i j => (q' i : W →₀ ℝ) (w j)) = A := by
    ext i j
    simp [hq', q, Finsupp.single_apply, hwi.eq_iff]
  have hneg : (Matrix.of fun i j => (q' i : W →₀ ℝ) ((w ∘ Equiv.swap 0 1) j)).det = -A.det := by
    rw [← hdet]
    refine (Matrix.det_permute' (Equiv.swap 0 1)
      (Matrix.of fun i j => (q' i : W →₀ ℝ) (w j))).trans ?_
    simp
  rw [hdet] at h1
  rw [hneg, neg_mul] at h2
  exact mul_ne_zero hA (det_ne_zero_of_linearIndependent hp0 hli)
    (le_antisymm (neg_nonneg.1 h2) h1)

/-- An orientation is carried to at most one orientation. -/
theorem IsOrientationPreserving.unique {Q' : Set (Fin 4 → W)} (hP : K.IsOrientation P)
    (hQ : L.IsOrientation Q) (hQ' : L.IsOrientation Q') (he : IsOrientationPreserving e P Q)
    (he' : IsOrientationPreserving e P Q') : Q = Q' :=
  (he.subset hP hQ hQ' he').antisymm (he'.subset hP hQ' hQ he)

end FurtherNotions.OrientedPL

end
