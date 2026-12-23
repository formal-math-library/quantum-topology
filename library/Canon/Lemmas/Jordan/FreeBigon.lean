/-
An arc off a Jordan curve bounds, with part of the curve, a disc away from a given inner point.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.InversionDomain

/-!
# A free bigon on a Jordan curve

Let `J` be a Jordan curve of the plane with `0` inside, and `δ` an arc that meets `J` in its two
end points only and avoids `0`. One of the two arcs of `J` between the end points bounds with `δ`
an embedded disc that avoids `0` and whose open part misses `J`: if `δ` runs inside, this is the
theta-curve theorem, and otherwise it is the same theorem seen through an inversion about `0`.

## Main results

* `Jordan.exists_free_side`: the arc of `J`.
* `Jordan.exists_free_bigon`: the disc.
-/

open Set Metric PlaneCurve

namespace Jordan

variable {J J₁ J₂ δ : Set ℂ} {p q : ℂ}

/-- A crosscut of a Jordan curve round `0` that avoids `0` leaves a side without `0`. -/
theorem exists_free_side_of_subset_inside (hJ : IsJordanCurve J) (h₁ : IsArc J₁ p q)
    (h₂ : IsArc J₂ p q) (hun : J₁ ∪ J₂ = J) (hint : J₁ ∩ J₂ = {p, q}) (hδ : IsArc δ p q)
    (hδJ : δ ⊆ inside J ∪ {p, q}) :
    ∃ α, (α = J₁ ∨ α = J₂) ∧ IsJordanCurve (α ∪ δ) ∧ (0 : ℂ) ∉ inside (α ∪ δ) ∧
      inside (α ∪ δ) ⊆ inside J := by
  obtain ⟨hc₁, hc₂, hdisj, heq⟩ := inside_eq_union_of_crosscut hJ h₁ h₂ hun hint hδ hδJ
  by_cases h : (0 : ℂ) ∈ inside (J₁ ∪ δ)
  · exact ⟨J₂, .inr rfl, hc₂, fun h' => hdisj.le_bot ⟨h, h'⟩,
      fun z hz => heq.ge (.inl (.inr hz))⟩
  · exact ⟨J₁, .inl rfl, hc₁, h, fun z hz => heq.ge (.inl (.inl hz))⟩

/-- An arc from `p` to `q` off a Jordan curve round `0` and off `0` cuts, with one of the arcs of
the curve, a domain that avoids `0` and the curve. -/
theorem exists_free_side (hJ : IsJordanCurve J) (h0 : (0 : ℂ) ∈ inside J) (hδ : IsArc δ p q)
    (hδJ : δ ∩ J = {p, q}) (hδ0 : (0 : ℂ) ∉ δ) :
    ∃ α, IsArc α p q ∧ α ⊆ J ∧ IsJordanCurve (α ∪ δ) ∧ (0 : ℂ) ∉ inside (α ∪ δ) ∧
      Disjoint (inside (α ∪ δ)) J := by
  have hpJ : p ∈ J := (hδJ.ge (.inl rfl)).2
  have hqJ : q ∈ J := (hδJ.ge (.inr rfl)).2
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs hpJ hqJ hδ.ne
  have hsub : ∀ α, α = J₁ ∨ α = J₂ → IsArc α p q ∧ α ⊆ J := by
    rintro α (rfl | rfl)
    exacts [⟨h₁, hun ▸ subset_union_left⟩, ⟨h₂, hun ▸ subset_union_right⟩]
  have hoff : ∀ z ∈ δ \ {p, q}, z ∉ J := fun z hz hzJ => hz.2 (hδJ.le ⟨hz.1, hzJ⟩)
  have hconn : IsPreconnected (δ \ {p, q}) := hδ.isPreconnected_diff_endpoints
  obtain ⟨w, hwδ, hwp, hwq⟩ := hδ.exists_mem_ne
  have hw : w ∈ δ \ {p, q} := ⟨hwδ, by simp [hwp, hwq]⟩
  rcases mem_inside_or_mem_outside (hoff w hw) with hin | hout
  · obtain ⟨α, hα, hc, h0', hi⟩ := exists_free_side_of_subset_inside hJ h₁ h₂ hun hint hδ
      fun z hz => or_iff_not_imp_right.2 fun hne =>
        subset_inside_of_isPreconnected hconn (disjoint_left.2 hoff) hw hin ⟨hz, hne⟩
    exact ⟨α, (hsub α hα).1, (hsub α hα).2, hc, h0',
      disjoint_left.2 fun z hz hzJ => (hi hz).1 hzJ⟩
  -- through the inversion the arc runs inside
  set g : ℂ → ℂ := inversion 0
  have hg : Function.Injective g := (inversion_involutive 0).injective
  have hJ0 : J ⊆ {(0 : ℂ)}ᶜ := fun z hz hz0 => h0.1 (hz0 ▸ hz)
  have hgc := continuousOn_inversion (0 : ℂ)
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
  have hJ' : IsJordanCurve (g '' range γ) := ⟨fun u => g (γ u),
    hgc.comp_continuous hγ fun u => hJ0 (mem_range_self u), hg.comp hγi, range_comp g γ⟩
  have hins : inside (g '' range γ) = insert 0 (g '' outside (range γ)) :=
    inside_inversion hγ hγi h0
  have harc : ∀ {A}, IsArc A p q → A ⊆ {(0 : ℂ)}ᶜ → IsArc (g '' A) (g p) (g q) :=
    fun hA hA0 => hA.image (hgc.mono hA0) hg.injOn
  have hout' : δ \ {p, q} ⊆ outside (range γ) :=
    subset_outside_of_isPreconnected hconn (disjoint_left.2 hoff) hw hout
  obtain ⟨β, hβ, hc, h0', hi⟩ := exists_free_side_of_subset_inside hJ'
    (harc h₁ ((hun ▸ subset_union_left : J₁ ⊆ range γ).trans hJ0))
    (harc h₂ ((hun ▸ subset_union_right : J₂ ⊆ range γ).trans hJ0))
    (by rw [← image_union, hun]) (by rw [← image_inter hg, hint, image_pair])
    (harc hδ fun z hz hz0 => hδ0 (hz0 ▸ hz)) (by
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzp : z ∈ ({p, q} : Set ℂ)
      · exact .inr (image_pair g p q ▸ mem_image_of_mem g hzp)
      · exact .inl (hins.ge (.inr ⟨z, hout' ⟨hz, hzp⟩, rfl⟩)))
  obtain ⟨α, hα, rfl⟩ : ∃ α, (α = J₁ ∨ α = J₂) ∧ β = g '' α := by
    rcases hβ with rfl | rfl
    exacts [⟨J₁, .inl rfl, rfl⟩, ⟨J₂, .inr rfl, rfl⟩]
  obtain ⟨hαarc, hαJ⟩ := hsub α hα
  rw [← image_union] at hc h0' hi
  set K : Set ℂ := α ∪ δ
  have hK0 : K ⊆ {(0 : ℂ)}ᶜ := union_subset (hαJ.trans hJ0) fun z hz hz0 => hδ0 (hz0 ▸ hz)
  have hK : IsJordanCurve K := by
    refine hαarc.isJordanCurve_union hδ.symm (Subset.antisymm
      (fun z hz => hδJ.le ⟨hz.2, hαJ hz.1⟩) ?_)
    rintro z (rfl | rfl)
    exacts [⟨hαarc.left_mem, hδ.left_mem⟩, ⟨hαarc.right_mem, hδ.right_mem⟩]
  -- the image of the free domain
  set V := inside (g '' K)
  have hgg : ∀ z, g (g z) = z := inversion_involutive 0
  have hcl : closure V = V ∪ g '' K := hc.closure_inside
  have hcl0 : closure V ⊆ {(0 : ℂ)}ᶜ := by
    rw [hcl]
    refine union_subset (fun z hz hz0 => h0' (hz0 ▸ hz)) ?_
    rintro _ ⟨z, hz, rfl⟩ hz0
    exact hK0 hz ((hgg z).symm.trans ((congrArg g hz0).trans (inversion_self 0)))
  have hclc : IsCompact (closure V) :=
    (isBounded_inside hc.isCompact).isCompact_closure
  have himg : IsCompact (g '' closure V) := hclc.image_of_continuousOn (hgc.mono hcl0)
  have hU : inside K = g '' V := by
    refine hK.inside_eq_of_frontier_subset (isOpen_image_inversion hc.isOpen_inside h0')
      (hc.isConnected_inside.image g (hgc.mono (subset_closure.trans hcl0)))
      (himg.isBounded.subset (image_mono subset_closure)) ?_ ?_
    · rintro z ⟨hz, hzi⟩
      rw [(isOpen_image_inversion hc.isOpen_inside h0').interior_eq] at hzi
      obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono subset_closure) himg.isClosed hz
      rw [hcl] at hy
      rcases hy with hy | ⟨x, hx, rfl⟩
      · exact absurd (mem_image_of_mem g hy) hzi
      · rwa [hgg]
    · rw [disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ hyK
      exact hy.1 ⟨g y, hyK, hgg y⟩
  refine ⟨α, hαarc, hαJ, hK, fun h => ?_, disjoint_left.2 fun z hz hzJ => ?_⟩
  · obtain ⟨y, hy, hy0⟩ := hU.le h
    exact h0' ((show y = 0 from (hgg y).symm.trans
      ((congrArg g hy0).trans (inversion_self 0))) ▸ hy)
  · obtain ⟨y, hy, rfl⟩ := hU.le hz
    rcases hins.le (hi hy) with rfl | ⟨x, hx, rfl⟩
    · exact h0' hy
    · exact hx.1 (hgg x ▸ hzJ)

/-- **A free bigon.** The disc bounded by the arc and one side of the curve. -/
theorem exists_free_bigon (hJ : IsJordanCurve J) (h0 : (0 : ℂ) ∈ inside J) (hδ : IsArc δ p q)
    (hδJ : δ ∩ J = {p, q}) (hδ0 : (0 : ℂ) ∉ δ) :
    ∃ (α : Set ℂ) (G : ℂ → ℂ), IsArc α p q ∧ α ⊆ J ∧ ContinuousOn G (closedBall 0 1) ∧
      InjOn G (closedBall 0 1) ∧ G '' sphere 0 1 = α ∪ δ ∧ MapsTo G (closedBall 0 1) {0}ᶜ ∧
      Disjoint (G '' ball 0 1) J := by
  obtain ⟨α, hα, hαJ, ⟨γ, hγ, hγi, hγr⟩, h0', hdisj⟩ := exists_free_side hJ h0 hδ hδJ hδ0
  obtain ⟨H, hHc, hHi, hH, hHγ⟩ := schoenflies (γ := fun u : Circle => (u : ℂ)) (γ' := γ)
    continuous_subtype_val Circle.coe_injective hγ hγi
  have hcell : cell (range fun u : Circle => (u : ℂ)) = closedBall 0 1 := by
    rw [range_coe_circle, cell, inside_sphere one_pos, ball_union_sphere]
  rw [hcell, hγr] at hH
  rw [hcell] at hHc hHi
  have hsph : H '' sphere 0 1 = α ∪ δ := by
    rw [← hγr, ← range_coe_circle, ← range_comp]
    exact congrArg range (funext hHγ)
  refine ⟨α, H, hα, hαJ, hHc, hHi, hsph, fun z hz hz0 => ?_, disjoint_left.2 ?_⟩
  · rcases (hH.le ⟨z, hz, rfl⟩ : H z ∈ cell (α ∪ δ)) with h | h | h
    · exact h0' (hz0 ▸ h)
    · exact h0.1 (hz0 ▸ hαJ h)
    · exact hδ0 (hz0 ▸ h)
  · rintro _ ⟨z, hz, rfl⟩ hzJ
    rcases (hH.le ⟨z, ball_subset_closedBall hz, rfl⟩ : H z ∈ cell (α ∪ δ)) with h | h
    · exact hdisj.le_bot ⟨h, hzJ⟩
    · obtain ⟨y, hy, hyz⟩ := hsph.ge h
      obtain rfl := hHi (sphere_subset_closedBall hy) (ball_subset_closedBall hz) hyz
      exact sphere_disjoint_ball.le_bot ⟨hy, hz⟩

end Jordan
