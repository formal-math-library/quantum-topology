/-
The map that cuts the exterior of a knot from the tubes is a bijection.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.CutLocal

/-!
# The cut is a bijection

## Main result

* `SingularDetection.bijOn_cutMap`: the map is a bijection of the complements of the tori.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Lasagna.SphereSquare
open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {m δ : ℝ} {G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}

/-- The two tori on the other side: one between the two great circles of the 3-sphere and one in the
closure. -/
def cutTori' (T : Knot.Tube K) (m : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ Closed T) :=
  {x | (∃ a b : Circle, .inl (unitPoint ((a : ℂ), (b : ℂ))) = x) ∨
    ∃ p η, ‖η‖ = rexp (-m) ∧ .inr (closurePlanePoint T m p η) = x}

/-- The points of the tori in the meridian coordinate. -/
theorem meridianPoint_mem_cutTori_iff (h : IsPlaneMap m δ G) {p : Circle} {ξ : ℂ} (hξ : ξ ≠ 0) :
    meridianPoint T p ξ ∈ cutTori T m ↔ ‖ξ‖ = rexp m ∨ ‖ξ + 1‖ = rexp (-m) := by
  refine ⟨?_, fun h1 => ⟨p, ξ, h1, rfl⟩⟩
  rintro ⟨q, ζ, h1, h2⟩
  have h3 : ζ ≠ 0 := by
    rcases h1 with h1 | h1
    · exact norm_pos_iff.1 (h1 ▸ exp_pos m)
    · exact norm_pos_iff.1 (by linarith [(h.norm_mem_Ioo_of_lt h1.le).1])
  rwa [← (meridianPoint_injective T h3 hξ h2).2]

/-- The points near the knot are off the tori. -/
theorem tubePoint_notMem_cutTori (h : IsPlaneMap m δ G) (a : Circle) {w : ℂ}
    (hw : ‖w‖ < rexp (-m)) : tubePoint T a w ∉ cutTori T m := by
  rintro ⟨q, ζ, h1, h2⟩
  have h3 : ‖ζ‖ ≤ rexp m := by
    rcases h1 with h1 | h1
    · exact h1.le
    · exact (h.norm_mem_Ioo_of_lt h1.le).2.le
  have h4 : 0 < ‖ζ‖ := by
    rcases h1 with h1 | h1
    · exact h1 ▸ exp_pos m
    · linarith [(h.norm_mem_Ioo_of_lt h1.le).1]
  have h5 := T.disc_eq_of_apply_eq h2
  rw [← h5, norm_disc_meridianPoint, Real.exp_neg, inv_lt_inv₀ h4 (exp_pos m)] at hw
  exact hw.not_ge h3

/-- The points off the tube are off the tori. -/
theorem notMem_cutTori_of_notMem (h : IsPlaneMap m δ G)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∉ T 0 '' (univ ×ˢ ball 0 2)) :
    y ∉ cutTori T m := by
  rintro ⟨q, ζ, h1, rfl⟩
  have h3 : 1 / 2 < ‖ζ‖ := by
    rcases h1 with h1 | h1
    · linarith [Real.one_le_exp h.pos.le]
    · exact (h.norm_mem_Ioo_of_lt h1.le).1
  refine hy ⟨_, ⟨trivial, ?_⟩, rfl⟩
  rw [mem_ball_zero_iff, norm_disc_meridianPoint, inv_lt_comm₀ (by linarith) two_pos, ← one_div]
  exact h3

/-- The places between the circles are those of the annulus off the core. -/
theorem IsPlaneMap.mem_cutPlane (h : IsPlaneMap m δ G) {ξ : ℂ} (h1 : G ξ ∈ planeDomain m)
    (h2 : ‖G ξ‖ ∈ Ioo (rexp (-m)) (rexp m)) : ξ ∈ cutPlane m := by
  refine ⟨not_le.1 fun h3 => ?_, not_le.1 fun h3 => ?_, not_le.1 fun h3 => ?_⟩
  · obtain ⟨z, hz, e⟩ := (h.core ξ).1 h3
    refine h1.2 ?_
    rw [← e, torusPlanePoint_planePoint h.pos.ne']
    exact ⟨(1, z), ⟨trivial, hz⟩, rfl⟩
  · rw [h.eq_self ξ (by linarith [h.delta_pos])] at h2
    exact h3.not_gt h2.2
  · rw [h.eq_add_one ξ (by linarith [h.delta_pos])] at h2
    exact h3.not_gt h2.1

/-- The torus between the great circles. -/
theorem inl_fst_mem_cutTori'_iff {a : Circle} {w : ℂ} :
    .inl (unitPoint ((a : ℂ), w)) ∈ cutTori' T m ↔ ‖w‖ = 1 := by
  refine ⟨?_, fun h => Or.inl ⟨a, ⟨w, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩⟩
  rintro (⟨b, c, h⟩ | ⟨p, η, -, h⟩)
  · rw [← (unitPoint_fst_injective (Sum.inl_injective h)).2, Circle.norm_coe]
  · exact absurd h Sum.inr_ne_inl

/-- The torus between the great circles. -/
theorem inl_snd_mem_cutTori'_iff {p : Circle} {z : ℂ} :
    .inl (unitPoint (z, (p : ℂ))) ∈ cutTori' T m ↔ ‖z‖ = 1 := by
  refine ⟨?_, fun h => Or.inl ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, p, rfl⟩⟩
  rintro (⟨b, c, h⟩ | ⟨p, η, -, h⟩)
  · rw [← (unitPoint_snd_injective (Sum.inl_injective h)).2, Circle.norm_coe]
  · exact absurd h Sum.inr_ne_inl

/-- The places of the torus in the closure. -/
theorem mem_planeDomain_of_norm_eq (hm : 0 < m) {η : ℂ} (hη : ‖η‖ = rexp (-m)) :
    η ∈ planeDomain m := by
  refine mem_planeDomain_of_notMem hm (norm_pos_iff.1 (hη ▸ exp_pos _)) ?_ fun h => ?_
  · rw [hη, Real.log_exp, abs_neg, abs_of_pos hm]
    linarith
  · have h1 := (norm_mem_Icc_of_mem_core hm h).1
    rw [hη, Real.exp_le_exp] at h1
    linarith

/-- The torus in the closure. -/
theorem inr_mem_cutTori'_iff (hm : 0 < m) {p : Circle} {η : ℂ} (hη : η ∈ planeDomain m)
    (h1 : -m ≤ Real.log ‖η‖) (h2 : Real.log ‖η‖ < m) :
    .inr (closurePlanePoint T m p η) ∈ cutTori' T m ↔ ‖η‖ = rexp (-m) := by
  refine ⟨?_, fun h => Or.inr ⟨p, η, h, rfl⟩⟩
  rintro (⟨b, c, h⟩ | ⟨q, ζ, h3, h⟩)
  · exact absurd h Sum.inl_ne_inr
  · rw [← (closurePlanePoint_injective hm (mem_planeDomain_of_norm_eq hm h3) hη ?_
      (Sum.inr_injective h)).2, h3]
    rw [h3, Real.log_exp, abs_lt]
    constructor <;> linarith

/-- The points off the tube go to points off the tori. -/
theorem inr_outerPoint_notMem_cutTori' (hm : 0 < m)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∉ T 0 '' (univ ×ˢ ball 0 2)) :
    .inr (outerPoint T y) ∉ cutTori' T m := by
  rintro (⟨b, c, h⟩ | ⟨q, ζ, h3, h⟩)
  · exact absurd h Sum.inl_ne_inr
  · exact hy (mem_of_outerPoint_eq (mem_exteriorInterior_of_notMem hy)
      (mem_planeDomain_of_norm_eq hm h3) (Sum.inr_injective h).symm).1

/-- The points off the tori and their images. -/
theorem exists_cutMap_eq (h : IsPlaneMap m δ G) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ cutTori T m) :
    (∃ (a : Circle) (w : ℂ), ‖w‖ < 1 ∧ tubePoint T (-a : Circle) (rexp (-m) * w) = y ∧
        cutMap T m G y = .inl (unitPoint ((a : ℂ), w))) ∨
      (∃ (p : Circle) (z : ℂ), ‖z‖ < 1 ∧ meridianPoint T p (-(rexp (-m) * z) - 1) = y ∧
        cutMap T m G y = .inl (unitPoint (z, (p : ℂ)))) ∨
      (∃ p, ∃ ξ ∈ cutPlane m, meridianPoint T p ξ = y ∧
        cutMap T m G y = .inr (closurePlanePoint T m p (G ξ))) ∨
      (y ∉ T 0 '' (univ ×ˢ ball 0 2) ∧ cutMap T m G y = .inr (outerPoint T y)) := by
  have h0 : (rexp (-m) : ℂ) * rexp m = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have h1 {w : ℂ} (hw : ‖w‖ < rexp (-m)) : ‖(rexp m : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos m).le, ← Real.exp_zero,
      ← add_neg_cancel m, Real.exp_add]
    exact mul_lt_mul_of_pos_left hw (exp_pos m)
  rcases exists_of_notMem_cutTori hy with ⟨a, w, hw, rfl⟩ | ⟨p, ξ, hξ, rfl⟩ | ⟨p, ξ, hξ, rfl⟩ | hy'
  · refine Or.inl ⟨-a, _, h1 hw, ?_, cutMap_tubePoint h.pos G a hw⟩
    rw [neg_neg, ← mul_assoc, h0, one_mul]
  · refine Or.inr (Or.inl ⟨p, _, (norm_neg _).trans_lt (h1 hξ), ?_,
      cutMap_of_norm_add_one_lt h p hξ⟩)
    congr 1
    linear_combination (ξ + 1) * h0
  · exact Or.inr (Or.inr (Or.inl ⟨p, ξ, hξ, rfl, cutMap_of_mem_cutPlane G p hξ⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hy', cutMap_of_notMem m G hy'⟩))

/-- The map goes to the complement of the tori. -/
theorem mapsTo_cutMap (h : IsPlaneMap m δ G) :
    MapsTo (cutMap T m G) (cutTori T m)ᶜ (cutTori' T m)ᶜ := by
  intro y hy
  rcases exists_cutMap_eq h hy with ⟨a, w, h1, -, e⟩ | ⟨p, z, h1, -, e⟩ | ⟨p, ξ, h1, -, e⟩ | ⟨h1, e⟩
  · rw [e]
    exact inl_fst_mem_cutTori'_iff.not.2 h1.ne
  · rw [e]
    exact inl_snd_mem_cutTori'_iff.not.2 h1.ne
  · rw [e]
    have h2 := h.norm_mem_Ioo h1.2.1 h1.2.2
    have h3 := abs_lt.1 (abs_log_norm_lt h2)
    exact (inr_mem_cutTori'_iff h.pos (h.mapsTo h1) h3.1.le h3.2).not.2 h2.1.ne'
  · rw [e]
    exact inr_outerPoint_notMem_cutTori' h.pos h1

/-- The map is injective. -/
theorem injOn_cutMap (h : IsPlaneMap m δ G) : InjOn (cutMap T m G) (cutTori T m)ᶜ := by
  have h34 {p : Circle} {ξ : ℂ} {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (h1 : ξ ∈ cutPlane m) (h2 : y ∉ T 0 '' (univ ×ˢ ball 0 2))
      (e : closurePlanePoint T m p (G ξ) = outerPoint T y) : False :=
    h2 (mem_of_outerPoint_eq (mem_exteriorInterior_of_notMem h2) (h.mapsTo h1) e.symm).1
  intro y hy y' hy' e
  rcases exists_cutMap_eq h hy with ⟨a, w, h1, e1, e2⟩ | ⟨p, z, h1, e1, e2⟩ |
      ⟨p, ξ, h1, e1, e2⟩ | ⟨h1, e2⟩ <;>
    rcases exists_cutMap_eq h hy' with ⟨b, v, h3, e3, e4⟩ | ⟨q, v, h3, e3, e4⟩ |
      ⟨q, ζ, h3, e3, e4⟩ | ⟨h3, e4⟩ <;>
    rw [e2, e4] at e
  all_goals first | exact absurd e Sum.inl_ne_inr | exact absurd e Sum.inr_ne_inl | skip
  · obtain ⟨rfl, rfl⟩ := unitPoint_fst_injective (Sum.inl_injective e)
    exact e1.symm.trans e3
  · exact absurd (Sum.inl_injective e) (unitPoint_fst_ne_snd h1 h3)
  · exact absurd (Sum.inl_injective e).symm (unitPoint_fst_ne_snd h3 h1)
  · obtain ⟨rfl, rfl⟩ := unitPoint_snd_injective (Sum.inl_injective e)
    exact e1.symm.trans e3
  · have h5 := abs_lt.1 (abs_log_norm_lt (h.norm_mem_Ioo h1.2.1 h1.2.2))
    have h6 := abs_lt.1 (abs_log_norm_lt (h.norm_mem_Ioo h3.2.1 h3.2.2))
    obtain ⟨rfl, h7⟩ := closurePlanePoint_injective h.pos (h.mapsTo h1) (h.mapsTo h3)
      (abs_lt.2 ⟨by linarith, by linarith⟩) (Sum.inr_injective e)
    rw [← e1, ← e3, G.injective h7]
  · exact (h34 h1 h3 (Sum.inr_injective e)).elim
  · exact (h34 h3 h1 (Sum.inr_injective e).symm).elim
  · have h5 := Sum.inr_injective e
    rw [outerPoint_eq (mem_exteriorInterior_of_notMem h1),
      outerPoint_eq (mem_exteriorInterior_of_notMem h3)] at h5
    exact congrArg Subtype.val ((gluing T).inl_injective h5)

/-- The factor between the unit disc and the small disc. -/
theorem norm_exp_neg_mul_lt {w : ℂ} (hw : ‖w‖ < 1) : ‖(rexp (-m) : ℂ) * w‖ < rexp (-m) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_lt_of_lt_one_right (exp_pos _) hw

/-- **The map is a bijection** of the complements of the tori. -/
theorem bijOn_cutMap (h : IsPlaneMap m δ G) :
    BijOn (cutMap T m G) (cutTori T m)ᶜ (cutTori' T m)ᶜ := by
  refine ⟨mapsTo_cutMap h, injOn_cutMap h, ?_⟩
  have he : (rexp m : ℂ) * rexp (-m) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rintro (x | x) hx
  · rcases exists_unitPoint_eq x with ⟨a, w, h1, rfl⟩ | ⟨p, z, h1, rfl⟩ | ⟨a, b, rfl⟩
    · refine ⟨tubePoint T (-a : Circle) (rexp (-m) * w), tubePoint_notMem_cutTori h _ ?_, ?_⟩
      · exact norm_exp_neg_mul_lt h1
      · rw [cutMap_tubePoint h.pos G _ (norm_exp_neg_mul_lt h1), ← mul_assoc, he, one_mul]
        simp
    · have h2 : ‖-((rexp (-m) : ℂ) * z) - 1 + 1‖ < rexp (-m) := by
        rw [sub_add_cancel, norm_neg]
        exact norm_exp_neg_mul_lt h1
      have h3 := h.norm_mem_Ioo_of_lt h2.le
      refine ⟨meridianPoint T p (-(rexp (-m) * z) - 1), ?_, ?_⟩
      · refine (meridianPoint_mem_cutTori_iff h (norm_pos_iff.1 (by linarith [h3.1]))).not.2 ?_
        exact not_or.2 ⟨h3.2.ne, h2.ne⟩
      · rw [cutMap_of_norm_add_one_lt h p h2, sub_add_cancel, mul_neg, ← mul_assoc, he, one_mul,
          neg_neg]
    · exact absurd (Or.inl ⟨a, b, rfl⟩) hx
  · rcases exists_outerPoint_or_closurePlanePoint h.pos x with ⟨y, hy, rfl⟩ |
      ⟨p, η, h1, h2, h3, rfl⟩
    · exact ⟨y, notMem_cutTori_of_notMem h hy, cutMap_of_notMem m G hy⟩
    · obtain ⟨ξ, rfl⟩ := G.surjective η
      have h4 : 0 < ‖G ξ‖ := norm_pos_iff.2 h1.1
      have h5 : ξ ∈ cutPlane m := by
        refine h.mem_cutPlane h1 ⟨lt_of_le_of_ne ?_ ?_, (Real.log_lt_iff_lt_exp h4).1 h3⟩
        · exact (Real.le_log_iff_exp_le h4).1 h2
        · exact fun h6 => hx (Or.inr ⟨p, G ξ, h6.symm, rfl⟩)
      refine ⟨meridianPoint T p ξ, ?_, cutMap_of_mem_cutPlane G p h5⟩
      exact (meridianPoint_mem_cutTori_iff h (norm_pos_iff.1 (by linarith [h5.1]))).not.2
        (not_or.2 ⟨h5.2.1.ne, h5.2.2.ne'⟩)

end FurtherProofs.SingularDetection
