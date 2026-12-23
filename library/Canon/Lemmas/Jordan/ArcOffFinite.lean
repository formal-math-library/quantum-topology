/-
An arc of a Jordan curve from a given point that avoids a finite set.
-/
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Jordan.ArcChain

/-!
# Arcs of a Jordan curve off a finite set

* `Jordan.IsJordanCurve.exists_arcs_of_finite`: on a Jordan curve, a point is the end of an arc
  of the curve that meets a given finite set at most in that point; the rest of the curve is an
  arc with the same end points.
-/

open Set Metric Topology

namespace Jordan

/-- On a Jordan curve `J`, at a point `z₀`, there is an arc `γ` of `J` from `z₀` that misses a
given finite set `F` except possibly at `z₀`; the rest of `J` is an arc `Γ` with the same end
points. -/
theorem IsJordanCurve.exists_arcs_of_finite {J F : Set ℂ} {z₀ : ℂ} (hJ : IsJordanCurve J)
    (hz₀ : z₀ ∈ J) (hF : F.Finite) :
    ∃ (γ Γ : Set ℂ) (z₁ : ℂ), IsArc γ z₀ z₁ ∧ IsArc Γ z₀ z₁ ∧ γ ∪ Γ = J ∧
      γ ∩ Γ = {z₀, z₁} ∧ γ ∩ F ⊆ {z₀} := by
  -- a second point of the curve, and the two arcs between the two points
  obtain ⟨z', hz', hne⟩ : ∃ z' ∈ J, z₀ ≠ z' := by
    obtain ⟨c, -, hinj, rfl⟩ := hJ
    obtain ⟨x, rfl⟩ := hz₀
    by_cases hx : x = 1
    · refine ⟨c (Circle.exp Real.pi), mem_range_self _, fun h => ?_⟩
      rw [hx] at h
      exact Circle.exp_pi_ne_one (hinj h).symm
    · exact ⟨c 1, mem_range_self _, fun h => hx (hinj h)⟩
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hun, hint⟩ := hJ.exists_arcs hz₀ hz' hne
  obtain ⟨g, hg, hinj, rfl, rfl, rfl⟩ := hJ₁
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the parameters of the points of `F` other than `z₀` stay away from `0`
  have hZfin : (Icc (0 : ℝ) 1 ∩ g ⁻¹' (F \ {g 0})).Finite :=
    Set.Finite.of_finite_image (hF.subset fun _ ⟨t, ht, htz⟩ => htz ▸ ht.2.1)
      (hinj.mono inter_subset_left)
  have hZ0 : (0 : ℝ) ∉ Icc (0 : ℝ) 1 ∩ g ⁻¹' (F \ {g 0}) := fun h => h.2.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZfin.isClosed.isOpen_compl 0 hZ0
  have hs0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hs1 : min (ε / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsε : min (ε / 2) (1 / 2) < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsub₁ : Icc 0 (min (ε / 2) (1 / 2)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs1.le
  have hsub₂ : Icc (min (ε / 2) (1 / 2)) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0.le le_rfl
  have hγ : IsArc (g '' Icc 0 (min (ε / 2) (1 / 2))) (g 0) (g (min (ε / 2) (1 / 2))) :=
    IsArc.of_Icc hs0 (hg.mono hsub₁) (hinj.mono hsub₁)
  have hrest : IsArc (g '' Icc (min (ε / 2) (1 / 2)) 1) (g (min (ε / 2) (1 / 2))) (g 1) :=
    IsArc.of_Icc hs1 (hg.mono hsub₂) (hinj.mono hsub₂)
  have h0rest : g 0 ∉ g '' Icc (min (ε / 2) (1 / 2)) 1 := by
    rintro ⟨t, ht, h⟩
    have := hinj (hsub₂ ht) h0 h
    linarith [ht.1]
  have h1γ : g 1 ∉ g '' Icc 0 (min (ε / 2) (1 / 2)) := by
    rintro ⟨t, ht, h⟩
    have := hinj (hsub₁ ht) h1 h
    linarith [ht.2]
  have hΓ : IsArc (g '' Icc (min (ε / 2) (1 / 2)) 1 ∪ J₂) (g (min (ε / 2) (1 / 2))) (g 0) := by
    refine hrest.union hJ₂.symm
      (Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hrest.right_mem, hJ₂.right_mem⟩))
    rintro x ⟨hx₁, hx₂⟩
    rcases hint.subset ⟨image_mono hsub₂ hx₁, hx₂⟩ with rfl | rfl
    · exact absurd hx₁ h0rest
    · rfl
  refine ⟨_, _, _, hγ, hΓ.symm, ?_, ?_, ?_⟩
  · rw [← union_assoc, ← image_union, Icc_union_Icc_eq_Icc hs0.le hs1.le, hun]
  · rw [inter_union_distrib_left, ← hinj.image_inter hsub₁ hsub₂,
      Icc_inter_Icc_eq_singleton hs0.le hs1.le, image_singleton]
    have h2 : g '' Icc 0 (min (ε / 2) (1 / 2)) ∩ J₂ = {g 0} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hγ.left_mem, hJ₂.left_mem⟩)
      rintro x ⟨hx₁, hx₂⟩
      rcases hint.subset ⟨image_mono hsub₁ hx₁, hx₂⟩ with rfl | rfl
      · rfl
      · exact absurd hx₁ h1γ
    rw [h2, union_comm]
    rfl
  · rintro _ ⟨⟨t, ht, rfl⟩, htF⟩
    by_contra hne0
    have htball : t ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hsε
    exact hball htball ⟨hsub₁ ht, htF, hne0⟩

end Jordan
