/-
Two crosscuts of a Jordan curve with the same end points are exchanged by a homeomorphism of the
plane that fixes the complement of the inside of the curve; the complementary arc of an arc on a
Jordan curve.
-/
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Moving a crosscut by a homeomorphism of the plane

The Schoenflies theorem with a crosscut, applied with the identity on the curve, gives a
homeomorphism of the closed Jordan domain that fixes the curve and carries one crosscut onto
another with the same end points.  Pasted with the identity outside, it is a homeomorphism of
the plane.

## Main results

* `Jordan.exists_homeomorph_of_bijective`: a continuous bijection of the plane is a
  homeomorphism (invariance of domain).
* `Jordan.IsCut.exists_homeomorph_fix`: two crosscuts with the same end points are exchanged by
  a homeomorphism of the plane that does not move the points off the inside of the curve.
* `Jordan.IsArc.eq_of_subset`: an arc lying on an arc with the same end points is that arc.
* `Jordan.IsJordanCurve.exists_arc_compl`: an arc on a Jordan curve has a complementary arc.
-/

open Set Topology

namespace Jordan

/-- A continuous bijection of the plane is a homeomorphism. -/
theorem exists_homeomorph_of_bijective {k : ℂ → ℂ} (hk : Continuous k)
    (hb : Function.Bijective k) : ∃ g : ℂ ≃ₜ ℂ, ∀ z, g z = k z :=
  ⟨(Equiv.ofBijective k hb).toHomeomorphOfContinuousOpen hk fun U hU => by
    have h := Complex.isOpen_image_of_continuousOn_of_injOn hU hk.continuousOn hb.1.injOn
    exact h, fun z => rfl⟩

/-- Two crosscuts of a Jordan curve with the same end points are exchanged by a homeomorphism
of the plane that does not move the points off the inside of the curve. -/
theorem IsCut.exists_homeomorph_fix {J J₁ J₂ L L' : Set ℂ} {p q : ℂ}
    (h : IsCut J J₁ J₂ L p q) (h' : IsCut J J₁ J₂ L' p q) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → g z = z) ∧ g '' L = L' := by
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHL⟩ := h.exists_homeomorph_cell h' (h₀ := id)
    continuousOn_id (injOn_id _) (image_id _) (image_id _) rfl rfl
  have hJ := h.isJordanCurve
  have hA₁ : IsClosed (cell J) := hJ.isCompact_cell.isClosed
  have hA₂ : IsClosed (inside J)ᶜ := hJ.isOpen_inside.isClosed_compl
  have hinter : cell J ∩ (inside J)ᶜ = J := by
    ext z
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro hz
      exact ⟨Or.inr hz, fun hzi => inside_subset_compl hzi hz⟩
  have hunion : cell J ∪ (inside J)ᶜ = univ := by
    ext z
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hz : z ∈ inside J
    · exact Or.inl (Or.inl hz)
    · exact Or.inr hz
  obtain ⟨k, hkc, hkinj, hk₁, hk₂⟩ := exists_glue_of_isClosed hA₁ hA₂ hHc
    (continuousOn_id (s := (inside J)ᶜ)) hHinj (injOn_id _)
    (by rw [hinter]; exact hHeq)
    (by
      rw [hHimg, image_id, hinter]
      intro z hz
      exact ⟨z, hz, hHeq hz⟩)
  rw [hunion] at hkc hkinj
  have hkcont : Continuous k := continuousOn_univ.1 hkc
  have hksurj : Function.Surjective k := by
    intro w
    by_cases hw : w ∈ cell J
    · rw [← hHimg] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨z, hk₁ hz⟩
    · have hw' : w ∈ (inside J)ᶜ := fun hwi => hw (Or.inl hwi)
      exact ⟨w, hk₂ hw'⟩
  obtain ⟨g, hg⟩ := exists_homeomorph_of_bijective hkcont ⟨injOn_univ.1 hkinj, hksurj⟩
  refine ⟨g, fun z hz => ?_, ?_⟩
  · rw [hg]
    exact hk₂ hz
  · have hLc : L ⊆ cell J := h.arc_subset_cell
    rw [← hHL]
    exact image_congr fun z hz => by rw [hg]; exact hk₁ (hLc hz)

/-- An arc that lies on an arc with the same end points is that arc. -/
theorem IsArc.eq_of_subset {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X} {p q : X}
    (hA : IsArc A p q) (hB : IsArc B p q) (hAB : A ⊆ B) : A = B := by
  refine Subset.antisymm hAB fun x hx => ?_
  by_contra hxA
  have hxp : x ≠ p := fun h => hxA (h ▸ hA.left_mem)
  have hxq : x ≠ q := fun h => hxA (h ▸ hA.right_mem)
  obtain ⟨B₁, B₂, h₁, h₂, hun, hint⟩ := hB.exists_split hx hxp hxq
  obtain ⟨y, hyA, hy⟩ := isPreconnected_closed_iff.1 hA.isPreconnected B₁ B₂ h₁.isClosed
    h₂.isClosed (hun ▸ hAB) ⟨p, hA.left_mem, h₁.left_mem⟩ ⟨q, hA.right_mem, h₂.right_mem⟩
  rw [hint] at hy
  exact hxA (hy ▸ hyA)

/-- An arc on a Jordan curve has a complementary arc. -/
theorem IsJordanCurve.exists_arc_compl {J A : Set ℂ} {p q : ℂ} (hJ : IsJordanCurve J)
    (hA : IsArc A p q) (hAJ : A ⊆ J) :
    ∃ A' : Set ℂ, IsArc A' p q ∧ A ∪ A' = J ∧ A ∩ A' = {p, q} := by
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ :=
    hJ.exists_arcs (hAJ hA.left_mem) (hAJ hA.right_mem) hA.ne
  -- the arc without its ends lies on one of the two arcs of the curve
  have hside : A ⊆ J₁ ∨ A ⊆ J₂ := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨x, hxA, hx₁⟩ := not_subset.1 hcon.1
    obtain ⟨y, hyA, hy₂⟩ := not_subset.1 hcon.2
    have hxpq : x ∉ ({p, q} : Set ℂ) := by
      rintro (rfl | rfl)
      · exact hx₁ h₁.left_mem
      · exact hx₁ h₁.right_mem
    have hypq : y ∉ ({p, q} : Set ℂ) := by
      rintro (rfl | rfl)
      · exact hy₂ h₂.left_mem
      · exact hy₂ h₂.right_mem
    have hx₂ : x ∈ J₂ := ((hun ▸ hAJ hxA : x ∈ J₁ ∪ J₂)).resolve_left hx₁
    have hy₁ : y ∈ J₁ := ((hun ▸ hAJ hyA : y ∈ J₁ ∪ J₂)).resolve_right hy₂
    obtain ⟨z, ⟨hzA, hzpq⟩, hz⟩ := isPreconnected_closed_iff.1 hA.isPreconnected_diff J₁ J₂
      h₁.isClosed h₂.isClosed (fun w hw => hun ▸ hAJ hw.1) ⟨y, ⟨hyA, hypq⟩, hy₁⟩
      ⟨x, ⟨hxA, hxpq⟩, hx₂⟩
    rw [hint] at hz
    exact hzpq hz
  rcases hside with hs | hs
  · have hAJ₁ : A = J₁ := hA.eq_of_subset h₁ hs
    exact ⟨J₂, h₂, hAJ₁ ▸ hun, hAJ₁ ▸ hint⟩
  · have hAJ₂ : A = J₂ := hA.eq_of_subset h₂ hs
    refine ⟨J₁, h₁, ?_, ?_⟩
    · rw [hAJ₂, union_comm]
      exact hun
    · rw [hAJ₂, inter_comm]
      exact hint

end Jordan
