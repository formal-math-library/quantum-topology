/-
Roundings of polygons that change them only near the vertices.
-/
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.FloerApplications.HaydenSundberg.SupportedRun

/-!
# Close roundings

A polygonal link has smooth roundings that leave it only near its vertices.

## Main results

* `FurtherProofs.HaydenSundberg.exists_closeRounding`
-/

noncomputable section

open Set Function Knot PolyLink Diagram
open FarFloer.HaydenSundberg (IsRoundedWithin exists_isotopicWithin_of_isNear realises_mem
  realises_polygonLoop)
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **Close roundings.**  An embedded polygonal link in an open set has a rounding there, each point
of which lies on an edge or close to its first end. -/
theorem exists_closeRounding {n : ℕ} {U : Set E3} (hU : IsOpen U) {P : PolyLink n}
    (hP : P.Embedded) (hc : P.carrier ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : Link 𝓘(ℝ, E3) E3 n, IsRoundedWithin U P M ∧ ∀ i t,
      ∃ e ∈ edgeList (P i), M i t ∈ segment ℝ e.1 e.2 ∨ ‖M i t - e.1‖ ≤ δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨M, hM⟩ := IsRoundedWithin.exists_link hU hP hc
    exact ⟨M, hM, fun i => i.elim0⟩
  have hlen : ∀ i, (P i).length - 1 + 1 = (P i).length := fun i => by
    have := hP.three_le i
    omega
  let v : (i : Fin n) → Fin ((P i).length - 1 + 1) → E3 := fun i j => (P i).get (j.cast (hlen i))
  have hPv : (fun i => List.ofFn (v i)) = P := by
    funext i
    refine List.ext_getElem (by simp [hlen i]) fun j hj hj' => ?_
    rw [List.getElem_ofFn]
    simp [v]
  obtain ⟨γ, hR⟩ := realises_polygonLoop (v := v) fun i =>
    (hP.nodup i).injective_get.comp (Fin.cast_injective _)
  rw [hPv] at hR
  have hγ : 0 < γ := hR.pos ⟨0, hn⟩
  have hinj := hR.injective hP
  have hloc : ∀ i, LocDir (polygonLoop (v i)) (γ / 2) := fun i =>
    (hR.pl i).locDir hγ hR.lt_pi fun s t hst => (hinj i i s t hst).2
  obtain ⟨ρ, hρ, ε, hε, H⟩ := exists_isotopicWithin_of_isNear hU (fun i => hR.continuous i)
    hR.periodic (half_pos hγ) hinj hloc (realises_mem hR hc)
  obtain ⟨c, hc0, hfar⟩ := exists_farSep (K := Unit) (fun _ i => polygonLoop (v i))
    (fun i => (hR.continuous i).comp continuous_snd) (fun _ => hR.periodic) (fun _ => hinj)
    (half_pos (half_pos hγ))
  -- a bump of small radius
  obtain ⟨η₁, hη₁, H₁⟩ := exists_forall_norm_mollify_sub_le (fun i => hR.continuous i) hR.periodic
    (lt_min (lt_min hε (by linarith : 0 < c / 3)) (half_pos hδ))
  choose η hη H₂ using fun i =>
    exists_forall_norm_sub_le_of_periodic (hR.continuous i) (hR.periodic i) (half_pos hδ)
  obtain ⟨η₂, hη₂, h₂⟩ := exists_pos_forall_le_of_finite η hη
  obtain ⟨r, hr, hr₁, hr₂, hrρ, hrγ⟩ : ∃ r, 0 < r ∧ r ≤ η₁ ∧ r ≤ η₂ ∧ r < ρ ∧ r < γ / 8 := by
    refine ⟨min (min η₁ η₂) (min ρ (γ / 8)) / 2, by positivity, ?_, ?_, ?_, ?_⟩ <;>
      linarith [lt_min (lt_min hη₁ hη₂) (lt_min hρ (by linarith : 0 < γ / 8)),
        min_le_left (min η₁ η₂) (min ρ (γ / 8)), min_le_right (min η₁ η₂) (min ρ (γ / 8)),
        min_le_left η₁ η₂, min_le_right η₁ η₂, min_le_left ρ (γ / 8), min_le_right ρ (γ / 8)]
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hφ := H₁ φ hr₁
  obtain ⟨M, hM⟩ := Link.exists_of_isNear (half_pos (half_pos hγ)) (by linarith) (hfar ()) hloc
    (by linarith : c / 3 < c / 2) (fun i => contDiff_mollify φ (hR.continuous i))
    (fun i => periodic_mollify φ (hR.periodic i)) (isNear_mollify φ (fun i => hR.continuous i)
      (ρ := γ / 8) hrγ fun i x => (hφ i x).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hM' : (M : Fin n → ℝ → E3) = fun i => mollify φ (polygonLoop (v i)) :=
    funext fun i => funext (hM i)
  refine ⟨M, ⟨_, _, _, hR, ρ, hρ, ε, hε, fun L hL => H L M hL (hM' ▸ isNear_mollify φ
    (fun i => hR.continuous i) hrρ fun i x =>
      (hφ i x).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩, fun i t => ?_⟩
  have hE : ∀ k, (v i k, v i (k + 1)) ∈ edgeList (P i) := fun k =>
    (congrArg (fun l => (v i k, v i (k + 1)) ∈ edgeList l) (congrFun hPv i)).mp (ofFn_edge (v i) k)
  rw [hM i t]
  by_cases h : ∀ z : ℤ, φ.rOut ≤ |t - polygonAngle ((P i).length - 1) z|
  · rw [mollify_polygonLoop_eq_of_far _ φ h, polygonLoop, polygonRun_eq]
    generalize polygonEdgeAt _ _ = k
    refine ⟨_, hE k, Or.inl ?_⟩
    rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  · push Not at h
    obtain ⟨z, hz⟩ := h
    have h1 := (hφ i t).trans (min_le_right _ _)
    have h2 := H₂ i (polygonAngle _ z) t (hz.trans_le (hr₂.trans (h₂ i)))
    rw [polygonLoop_polygonAngle, polygonRun_eq, Int.fract_intCast,
      AffineMap.lineMap_apply_zero] at h2
    generalize polygonEdgeAt _ _ = k at h2
    refine ⟨_, hE k, Or.inr ?_⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub (mollify φ (polygonLoop (v i)) t)
      (polygonLoop (v i) t) (v i k)]

end FurtherProofs.HaydenSundberg

end
