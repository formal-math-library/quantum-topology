/-
Any two Jordan curves with crosscuts are equivalent under a homeomorphism of the plane.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.CutHomeomorph

/-!
# Equivalence of crosscuts

A crosscut of a Jordan curve is carried onto any crosscut of any Jordan curve by a homeomorphism
of the plane, which can be chosen to map the two arcs of the first curve onto the two arcs of
the second.

* `Jordan.IsCut.exists_map_curve`: homeomorphisms between the arcs of the two curves fit
  together to a homeomorphism between the curves.
* `Jordan.IsCut.exists_homeomorph_plane_of`: the equivalence, from the global form of the
  Schoenflies theorem and the exchange of two crosscuts with the same end points.
* `Jordan.IsCut.exists_homeomorph_plane`: the equivalence.
-/

open Set Topology

namespace Jordan

variable {J J₁ J₂ L J' J₁' J₂' L' : Set ℂ} {p q p' q' : ℂ}

/-- A Jordan curve with a crosscut is mapped homeomorphically onto any other, the arcs onto the
arcs and the end points onto the end points. -/
theorem IsCut.exists_map_curve (h : IsCut J J₁ J₂ L p q) (h' : IsCut J' J₁' J₂' L' p' q') :
    ∃ h₀ : ℂ → ℂ, ContinuousOn h₀ J ∧ InjOn h₀ J ∧ h₀ '' J₁ = J₁' ∧ h₀ '' J₂ = J₂' ∧
      h₀ p = p' ∧ h₀ q = q' := by
  classical
  obtain ⟨f₁, hf₁c, hf₁inj, hf₁img, hf₁p, hf₁q⟩ := h.left.exists_map h'.left
  obtain ⟨f₂, hf₂c, hf₂inj, hf₂img, hf₂p, hf₂q⟩ := h.right.exists_map h'.right
  have hk₁ : EqOn (fun z => if z ∈ J₁ then f₁ z else f₂ z) f₁ J₁ := fun z hz => if_pos hz
  have hk₂ : EqOn (fun z => if z ∈ J₁ then f₁ z else f₂ z) f₂ J₂ := by
    intro z hz
    by_cases hz₁ : z ∈ J₁
    · have hz' : z ∈ ({p, q} : Set ℂ) := h.inter_eq ▸ (⟨hz₁, hz⟩ : z ∈ J₁ ∩ J₂)
      simp only [if_pos hz₁]
      rcases hz' with rfl | rfl
      · rw [hf₁p, hf₂p]
      · rw [hf₁q, hf₂q]
    · simp only [if_neg hz₁]
  have hcross : ∀ x ∈ J₁, ∀ y ∈ J₂, f₁ x = f₂ y → x = y := by
    intro x hx y hy hxy
    have hv : f₁ x ∈ ({p', q'} : Set ℂ) :=
      h'.inter_eq ▸ (⟨hf₁img ▸ mem_image_of_mem f₁ hx, hxy ▸ hf₂img ▸ mem_image_of_mem f₂ hy⟩ :
        f₁ x ∈ J₁' ∩ J₂')
    rcases hv with hv | hv
    · rw [hf₁inj hx h.left.left_mem (hv.trans hf₁p.symm),
        hf₂inj hy h.right.left_mem ((hxy.symm.trans hv).trans hf₂p.symm)]
    · rw [hf₁inj hx h.left.right_mem (hv.trans hf₁q.symm),
        hf₂inj hy h.right.right_mem ((hxy.symm.trans hv).trans hf₂q.symm)]
  refine ⟨fun z => if z ∈ J₁ then f₁ z else f₂ z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.union_eq]
    exact (hf₁c.congr hk₁).union_of_isClosed (hf₂c.congr hk₂) h.left.isClosed h.right.isClosed
  · rw [← h.union_eq]
    rintro x (hx | hx) y (hy | hy) hxy
    · rw [hk₁ hx, hk₁ hy] at hxy
      exact hf₁inj hx hy hxy
    · rw [hk₁ hx, hk₂ hy] at hxy
      exact hcross x hx y hy hxy
    · rw [hk₂ hx, hk₁ hy] at hxy
      exact (hcross y hy x hx hxy.symm).symm
    · rw [hk₂ hx, hk₂ hy] at hxy
      exact hf₂inj hx hy hxy
  · rw [hk₁.image_eq, hf₁img]
  · rw [hk₂.image_eq, hf₂img]
  · rw [hk₁ h.left.left_mem, hf₁p]
  · rw [hk₁ h.left.right_mem, hf₁q]

/-- **Any two crosscuts are equivalent**, given the global form of the Schoenflies theorem
(`hglobal`: a homeomorphism between two Jordan curves extends to the plane) and the exchange of
two crosscuts with the same end points (`hfix`).  For two Jordan curves with crosscuts there is
a homeomorphism of the plane which maps the two arcs of the first curve onto the two arcs of the
second and the first crosscut onto the second. -/
theorem IsCut.exists_homeomorph_plane_of
    (hglobal : ∀ {K K' : Set ℂ} {h₀ : ℂ → ℂ}, IsJordanCurve K → IsJordanCurve K' →
      ContinuousOn h₀ K → InjOn h₀ K → h₀ '' K = K' → ∃ G : ℂ ≃ₜ ℂ, EqOn G h₀ K)
    (hfix : ∀ {K K₁ K₂ M M' : Set ℂ} {a b : ℂ}, IsCut K K₁ K₂ M a b → IsCut K K₁ K₂ M' a b →
      ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside K → g z = z) ∧ g '' M = M')
    (h : IsCut J J₁ J₂ L p q) (h' : IsCut J' J₁' J₂' L' p' q') :
    ∃ G : ℂ ≃ₜ ℂ, G '' J₁ = J₁' ∧ G '' J₂ = J₂' ∧ G '' L = L' ∧ G p = p' ∧ G q = q' := by
  obtain ⟨h₀, hc, hinj, h₁, h₂, hp, hq⟩ := h.exists_map_curve h'
  have himg : h₀ '' J = J' := by rw [← h.union_eq, image_union, h₁, h₂, h'.union_eq]
  obtain ⟨G₀, hG₀⟩ := hglobal h.isJordanCurve h'.isJordanCurve hc hinj himg
  have hG₁ : G₀ '' J₁ = J₁' := by rw [(hG₀.mono h.left_subset).image_eq, h₁]
  have hG₂ : G₀ '' J₂ = J₂' := by rw [(hG₀.mono h.right_subset).image_eq, h₂]
  have hGp : G₀ p = p' := (hG₀ h.left_mem).trans hp
  have hGq : G₀ q = q' := (hG₀ h.right_mem).trans hq
  have hcut : IsCut J' J₁' J₂' (G₀ '' L) p' q' := by
    have := h.image G₀
    rwa [hG₀.image_eq, himg, hG₁, hG₂, hGp, hGq] at this
  obtain ⟨g, hg, hgL⟩ := hfix hcut h'
  have hgJ : ∀ z ∈ J', g z = z := fun z hz =>
    hg z fun hz' => (Jordan.disjoint_inside J').le_bot ⟨hz', hz⟩
  have hgid : ∀ {A : Set ℂ}, A ⊆ J' → g '' A = A := fun {A} hA =>
    (image_congr fun z hz => hgJ z (hA hz)).trans (image_id' A)
  have hcomp : ⇑(G₀.trans g) = g ∘ G₀ := rfl
  refine ⟨G₀.trans g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomp, image_comp, hG₁, hgid h'.left_subset]
  · rw [hcomp, image_comp, hG₂, hgid h'.right_subset]
  · rw [hcomp, image_comp, hgL]
  · rw [Homeomorph.trans_apply, hGp, hgJ p' h'.left_mem]
  · rw [Homeomorph.trans_apply, hGq, hgJ q' h'.right_mem]

/-- **Any two crosscuts are equivalent.**  For two Jordan curves with crosscuts there is a
homeomorphism of the plane which maps the two arcs of the first curve onto the two arcs of the
second and the first crosscut onto the second. -/
theorem IsCut.exists_homeomorph_plane (h : IsCut J J₁ J₂ L p q)
    (h' : IsCut J' J₁' J₂' L' p' q') :
    ∃ G : ℂ ≃ₜ ℂ, G '' J₁ = J₁' ∧ G '' J₂ = J₂' ∧ G '' L = L' ∧ G p = p' ∧ G q = q' :=
  h.exists_homeomorph_plane_of Jordan.exists_homeomorph_plane
    (fun hc hc' => hc.exists_homeomorph_fix hc') h'

end Jordan
