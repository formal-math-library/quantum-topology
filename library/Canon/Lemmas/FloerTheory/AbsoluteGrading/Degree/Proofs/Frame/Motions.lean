/-
Diffeomorphisms that turn circles and move points off thin sets.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.BandSwap
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.Stab.RegionCharts

/-!
# Turning circles and moving points off thin sets

Disjoint circles are turned along themselves by any angles by a diffeomorphism of positive
Jacobian that fixes a given closed set off them.  Finitely many points off a closed set `A` are
moved off a closed set without interior by one that fixes `A`.

## Main results

* `FloerTheory.AbsoluteGrading.exists_turn`: the turns.
* `FloerTheory.AbsoluteGrading.exists_nudge`: the motion of the points.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBand)
open FloerAnalysis.Surgery (IsShift bandShift)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- A composite of diffeomorphisms of positive Jacobian has one. -/
theorem det_trans_pos {T U : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [TopologicalSpace U]
    [ChartedSpace ℂ U] {f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T} {g : T ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ U}
    (hf : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det)
    (hg : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det) (x : S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.trans g) x : ℂ →L[ℝ] ℂ).det := by
  rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.trans g) x = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x)).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) from mfderiv_comp x (g.contMDiff.mdifferentiable (by simp) _)
      (f.contMDiff.mdifferentiable (by simp) x)]
  exact det_comp_pos (hg (f x)) (hf x)

omit [RiemannSurface S] in
/-- The identity has positive Jacobian. -/
theorem det_refl_pos (x : S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞) x : ℂ →L[ℝ] ℂ).det := by
  rw [Diffeomorph.coe_refl, mfderiv_id]
  show 0 < (ContinuousLinearMap.id ℝ ℂ).det
  simp [ContinuousLinearMap.det]

/-- **Turning circles.**  Disjoint circles are turned along themselves by given angles, by a
diffeomorphism of positive Jacobian that fixes a closed set off them. -/
theorem exists_turn [SigmaCompactSpace S] {n : ℕ} {c : Fin n → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {K : Set S} (hK : IsClosed K) (hKc : ∀ i, Disjoint (range (c i)) K) (θ : Fin n → ℝ) :
    ∃ k : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k x : ℂ →L[ℝ] ℂ).det) ∧ (∀ x ∈ K, k x = x) ∧
      ∀ i u, k (c i u) = c i (Circle.exp (θ i) * u) := by
  classical
  have hsys := Isotopy.isCircleSystem_comp_exp hc hd hKc
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := Isotopy.exists_isBand hsys.contMDiff hsys.periodic
    hsys.velocity_ne_zero hsys.injective hsys.disjoint hK fun i => disjoint_left.2
      fun x ⟨t, ht⟩ hx => hsys.notMem i t (ht.symm ▸ hx)
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hh : ∀ i, IsShift (1 / 2) fun t => θ i * φ t := fun i =>
    ⟨by norm_num, contDiff_const.mul φ.contDiff, fun t ht => ⟨0, by
      simp [φ.zero_of_le_dist (x := t) (by simpa [φ, Real.dist_eq] using ht)]⟩⟩
  suffices key : ∀ s : Finset (Fin n), ∃ k : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k x : ℂ →L[ℝ] ℂ).det) ∧ (∀ x ∈ K, k x = x) ∧
      ∀ i r, k (G i (r, 0)) = G i (r + if i ∈ s then θ i else 0, 0) by
    obtain ⟨k, hk, hkK, hkc⟩ := key Finset.univ
    refine ⟨k, hk, hkK, fun i u => ?_⟩
    obtain ⟨r, rfl⟩ := Circle.exp_surjective u
    have h := hkc i r
    rw [hG0, hG0, if_pos (Finset.mem_univ i)] at h
    simpa [comp_def, mul_comm, ← Circle.exp_add, add_comm] using h
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, det_refl_pos, fun x _ => rfl, fun i r => by simp⟩
  | insert j s hj ih =>
    obtain ⟨k, hk, hkK, hkc⟩ := ih
    refine ⟨k.trans ((hG j).shiftDiffeomorph (hh j)),
      det_trans_pos hk (det_mfderiv_bandShift_pos (hG j) (hh j)), fun x hx => ?_, fun i r => ?_⟩
    · show bandShift (G j) (fun t => θ j * φ t) (k x) = x
      rw [hkK x hx]
      exact Surgery.bandShift_of_notMem _ fun p hp h => hGK j p hp (by rwa [h])
    · show bandShift (G j) (fun t => θ j * φ t) (k (G i (r, 0))) = _
      rw [hkc i r]
      by_cases hij : i = j
      · subst hij
        rw [(hG i).bandShift_apply _ (p := (_, 0)) (by simp)]
        simp [hj, φ.one_of_mem_closedBall (x := 0) (by simp [φ.rIn_pos.le])]
      · rw [Surgery.bandShift_of_notMem _ fun p hp h => hij (hGd i j _ p (by simp) hp h.symm)]
        simp [hij]

/-- **Moving points off a thin set.**  Finitely many points off a closed set `A` are moved off a
closed set without interior by a diffeomorphism of positive Jacobian that fixes `A`. -/
theorem exists_nudge {A T : Set S} (hA : IsClosed A) 
    (hTi : interior T = ∅) {ι : Type*} [Finite ι] {x : ι → S} (hx : Injective x)
    (hxA : ∀ i, x i ∉ A) :
    ∃ k : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k y : ℂ →L[ℝ] ℂ).det) ∧ (∀ y ∈ A, k y = y) ∧
      ∀ i, k.symm (x i) ∉ T := by
  classical
  cases nonempty_fintype ι
  have := ChartedSpace.locallyConnectedSpace ℂ S
  suffices key : ∀ s : Finset ι, ∃ k : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k y : ℂ →L[ℝ] ℂ).det) ∧ (∀ y ∈ A, k y = y) ∧
      ∀ i ∈ s, k.symm (x i) ∉ T by
    obtain ⟨k, hk, hkA, hkT⟩ := key Finset.univ
    exact ⟨k, hk, hkA, fun i => hkT i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, det_refl_pos, fun y _ => rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨k, hk, hkA, hkT⟩ := ih
    set F := (fun j => k.symm (x j)) '' (s : Set ι)
    set O := (A ∪ F)ᶜ
    have hOo : IsOpen O := (hA.union (s.finite_toSet.image _).isClosed).isOpen_compl
    have hmem : k.symm (x i) ∈ O := by
      rintro (h | ⟨j, hj, h⟩)
      · have := hkA _ h
        rw [k.apply_symm_apply] at this
        exact hxA i (this.symm ▸ h)
      · exact hi (hx (k.symm.injective h) ▸ hj)
    set W := connectedComponentIn O (k.symm (x i))
    have hWo : IsOpen W := hOo.connectedComponentIn
    have hW : k.symm (x i) ∈ W := mem_connectedComponentIn hmem
    obtain ⟨t, ht, htT⟩ : ∃ t ∈ W, t ∉ T := by
      by_contra h
      push Not at h
      exact (hTi ▸ interior_maximal h hWo hW : k.symm (x i) ∈ (∅ : Set S))
    obtain ⟨m, hm, hmt, hmW⟩ :=
      Stab.exists_diffeomorph_moving hWo isPreconnected_connectedComponentIn ht hW
    have hfix : ∀ y, y ∉ O → m y = y := fun y hy =>
      hmW y fun h => hy (connectedComponentIn_subset _ _ h)
    refine ⟨m.trans k, det_trans_pos hm hk, fun y hy => ?_, fun j hj => ?_⟩
    · show k (m y) = y
      rw [hfix y fun h => h (Or.inl hy), hkA y hy]
    · show m.symm (k.symm (x j)) ∉ T
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rwa [← hmt, m.symm_apply_apply]
      · rw [← hfix (k.symm (x j)) fun h => h (Or.inr ⟨j, hj, rfl⟩), m.symm_apply_apply]
        exact hkT j hj

end FloerTheory.AbsoluteGrading

end
