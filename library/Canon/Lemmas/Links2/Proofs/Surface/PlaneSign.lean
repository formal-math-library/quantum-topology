/-
The sign of a map of the plane into an oriented surface: the notion of the proofs and the official
one.
-/
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Surface.Wajnryb.Proofs.ChainsSign

/-!
# The sign of a map of the plane into an oriented surface

`Surface.planeSign o G z` is the sign with which a map `G` of the complex plane, injective and
continuous near `z`, carries an orientation of the plane, the same for all maps, to the orientation
`o` of a surface.  The official `Manifold.Orientation.HasLocalSign` is the same for the standard
orientation of `ℝ²`.  So the two signs are equal for all maps or opposite for all maps.

## Main results

* `Published2.Links.PlaneSign.hasLocalSign_iff`: the two signs agree, up to the sign of the
  orientation of the plane.
-/

open Set Topology Manifold Module
open scoped Manifold

noncomputable section

namespace Published2.Links.PlaneSign

/-- The sign of the standard orientation of the plane with respect to the orientation that the
proofs fix. -/
def planeUnit : ℤ :=
  open Classical in
  if (Manifold.Orientation.euclidean 2).toFun 0 = Surface.planeModelOrientation then 1 else -1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {G : ℂ → S} {U : Set ℂ} {z : ℂ}

/-- An orientation of a surface at a point, compared with the standard orientation of the plane. -/
theorem sign_eq {x : S} {s : ℤ} {e u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (he : e = (Manifold.Orientation.euclidean 2).toFun 0) (hu : u = o.toFun x)
    (h : s = 1 ∧ e = u ∨ s = -1 ∧ e = -u) :
    o.sign Surface.planeModelOrientation x = s * planeUnit := by
  classical
  have h₁ : o.sign Surface.planeModelOrientation x =
      if u = Surface.planeModelOrientation then 1 else -1 := by
    subst hu
    rw [Manifold.Orientation.sign]
  have h₂ : planeUnit = if e = Surface.planeModelOrientation then 1 else -1 := by
    subst he
    rw [planeUnit]
    congr
  rw [h₁, h₂]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · split_ifs <;> norm_num
  · rcases _root_.Orientation.eq_or_eq_neg u Surface.planeModelOrientation (Fintype.card_fin _)
      with h | h
    · rw [if_pos h, if_neg fun h' => Module.Ray.ne_neg_self _ (h.trans h'.symm)]
      norm_num
    · rw [if_neg fun h' => Module.Ray.ne_neg_self _ (h'.symm.trans h), if_pos ?_]
      · norm_num
      · rw [h]
        exact _root_.neg_neg Surface.planeModelOrientation

/-- **The signs agree.**  A map of the plane into an oriented surface that is injective and
continuous on an open set has at a point of that set the official local sign `s` if and only if its
sign in the proofs is `s`, or `-s` if the proofs orient the plane by the opposite of the standard
orientation. -/
theorem hasLocalSign_iff (hU : IsOpen U) (hc : ContinuousOn G U) (hi : InjOn G U) (hz : z ∈ U)
    {s : ℤ} : o.HasLocalSign (G ∘ planeToComplex) (planeToComplex.symm z) s ↔
      Surface.planeSign o G z = s * planeUnit := by
  obtain ⟨y, rfl⟩ := planeToComplex.surjective z
  rw [planeToComplex.symm_apply_apply]
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := planeToComplex.toContinuousLinearEquiv
  set f : EuclideanSpace ℝ (Fin 2) → S := G ∘ planeToComplex with hf
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => extChartAt (𝓡 2) (f y) (f w)
  have hloc : IsOrientationPreservingAt (planarChart (𝓡 2) (f y) ∘ G) (L y) ↔
      IsOrientationPreservingAt h y := by
    have e : planarChart (𝓡 2) (f y) ∘ G = L ∘ h ∘ L.symm := funext fun w => by
      show planeToComplex (extChartAt (𝓡 2) (f y) (G w)) =
        planeToComplex (extChartAt (𝓡 2) (f y) (G (L (L.symm w))))
      rw [L.apply_symm_apply]
    rw [e]
    refine ⟨fun hp => ?_, fun hp => hp.conj L⟩
    have hp' := hp.conj L.symm
    rw [L.symm_apply_apply] at hp'
    convert hp' using 1
    funext w
    simp
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hc' : ContinuousOn f (L ⁻¹' U) := hc.comp L.continuous.continuousOn fun _ hw => hw
  have hi' : InjOn f (L ⁻¹' U) := fun a ha b hb e => L.injective (hi ha hb e)
  have key : ∀ {s : ℤ}, o.HasLocalSign f y s → Surface.planeSign o G (L y) = s * planeUnit := by
    rintro s ⟨A, hA, hop⟩
    have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Fintype.card_fin _
    have hsign : Surface.planeSign o G (L y) =
      (open Classical in
        if IsOrientationPreservingAt (planarChart (𝓡 2) (f y) ∘ G) (L y) then (1 : ℝ) else -1) *
          o.sign Surface.planeModelOrientation (f y) := rfl
    let Λ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := A.toContinuousLinearEquiv
    have hΛ : h = Λ ∘ fun w => A.symm (extChartAt (𝓡 2) (f y) (f w)) := funext fun w =>
      (A.apply_symm_apply _).symm
    obtain ⟨e, he⟩ : ∃ e : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))),
        e = (Manifold.Orientation.euclidean 2).toFun 0 := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))), u = o.toFun (f y) := ⟨_, rfl⟩
    replace hA : s = 1 ∧ _root_.Orientation.map _ A e = u ∨
      s = -1 ∧ _root_.Orientation.map _ A e = -u := by rw [he, hu]; exact hA
    rcases lt_or_gt_of_ne (LinearEquiv.isUnit_det' A).ne_zero with hdet | hdet
    · have hneg : ¬ IsOrientationPreservingAt h y := by
        rw [hΛ]
        refine LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg
          (U := L ⁻¹' U ∩ f ⁻¹' (extChartAt (𝓡 2) (f y)).source)
          (hc'.isOpen_inter_preimage hU' (isOpen_extChartAt_source _)) ?_ ?_
          ⟨hz, mem_extChartAt_source _⟩ Λ hdet hop
        · exact Λ.symm.continuous.comp_continuousOn ((continuousOn_extChartAt (f y)).comp
            (hc'.mono inter_subset_left) fun _ hw => hw.2)
        · exact fun a ha b hb e => hi' ha.1 hb.1
            ((extChartAt (𝓡 2) (f y)).injOn ha.2 hb.2 (A.symm.injective e))
      rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ _ hcard).2 hdet] at hA
      rw [hsign, if_neg fun h => hneg (hloc.1 h), sign_eq (s := -s) he hu ?_]
      · push_cast; ring
      · rcases hA with ⟨rfl, hA⟩ | ⟨rfl, hA⟩
        · exact Or.inr ⟨rfl, hA ▸ (_root_.neg_neg e).symm⟩
        · exact Or.inl ⟨rfl, neg_injective hA⟩
    · have hpos : IsOrientationPreservingAt h y := by
        rw [hΛ]
        exact (isOrientationPreservingAt_linear_comp_iff Λ hdet).2 hop
      rw [(_root_.Orientation.map_eq_iff_det_pos _ _ hcard).2 hdet] at hA
      rw [hsign, if_pos (hloc.2 hpos), one_mul]
      exact sign_eq he hu hA
  refine ⟨fun hs => key hs, fun hs => ?_⟩
  obtain ⟨t, ht⟩ := Manifold.Orientation.exists_hasLocalSign le_rfl o hU' hc' hi' hz
  have hst : (s : ℝ) * planeUnit = t * planeUnit := hs.symm.trans (key ht)
  have hu : (planeUnit : ℝ) ≠ 0 := by
    unfold planeUnit
    split_ifs <;> norm_num
  have hst' : s = t := by exact_mod_cast mul_right_cancel₀ hu hst
  exact hst' ▸ ht

end Published2.Links.PlaneSign
