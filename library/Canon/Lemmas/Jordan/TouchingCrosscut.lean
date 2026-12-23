/-
Crosscuts of a Jordan curve which are touched by another Jordan curve.
-/
import Canon.Lemmas.Jordan.Access
import Canon.Lemmas.Jordan.CutCompletion
import Canon.Lemmas.Jordan.TouchingCurves

/-!
# Crosscuts with a curve that touches them

Let a second Jordan curve touch a crosscut of a Jordan curve `J` in one point, on a given side.  All
such pictures with the same end points on `J` are carried onto each other by homeomorphisms of the
plane which move no point off the inside of `J`.

## Main results

* `Jordan.IsCut.exists_homeomorph_split`: crosscuts with marked points are exchanged.
* `Jordan.IsCut.exists_homeomorph_touching`: crosscuts with curves touching them are exchanged.
-/

open Set Metric

namespace Jordan

variable {J J₁ J₂ A B A' B' : Set ℂ} {p q m m' : ℂ}

/-- Two crosscuts of a Jordan curve with the same end points, each cut into two arcs, are exchanged
by a homeomorphism of the plane that does not move the points off the inside of the curve. -/
theorem IsCut.exists_homeomorph_split (h : IsCut J J₁ J₂ (A ∪ B) p q)
    (h' : IsCut J J₁ J₂ (A' ∪ B') p q) (hA : IsArc A p m) (hB : IsArc B m q) (hi : A ∩ B = {m})
    (hA' : IsArc A' p m') (hB' : IsArc B' m' q) (hi' : A' ∩ B' = {m'}) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → g z = z) ∧ g '' A = A' ∧ g '' B = B' ∧ g m = m' := by
  obtain ⟨g₁, hg₁, hi₁, him₁, hp₁, hm₁⟩ := hA.exists_map hA'
  obtain ⟨g₂, hg₂, hi₂, him₂, hm₂, hq₂⟩ := hB.exists_map hB'
  obtain ⟨k, hk, hki, hk₁, hk₂⟩ := exists_glue_of_isClosed hA.isClosed hB.isClosed hg₁ hg₂ hi₁ hi₂
    (by
      rw [hi]
      rintro z rfl
      rw [hm₁, hm₂]) (by rw [him₁, him₂, hi', hi, image_singleton, hm₁])
  have hJ := h.isJordanCurve
  obtain ⟨H, hHc, hHi, hHm, hHe, hHL⟩ := exists_homeomorph_cell_extending_crosscuts {()} hJ hJ
    continuousOn_id (injOn_id J) (image_id J) (fun _ => A ∪ B) (fun _ => A' ∪ B') (fun _ => p)
    (fun _ => q) (fun _ _ => h.arc) (fun _ _ => h.subset) (fun _ _ => h.left_mem)
    (fun _ _ => h.right_mem) (fun _ _ _ _ hne => absurd rfl hne) (fun _ _ => h'.arc)
    (fun _ _ => h'.subset) (fun _ _ _ _ hne => absurd rfl hne) (fun _ => k) fun _ _ =>
      ⟨hk, hki, by rw [image_union, hk₁.image_eq, hk₂.image_eq, him₁, him₂],
        (hk₁ hA.left_mem).trans hp₁, (hk₂ hB.right_mem).trans hq₂⟩
  obtain ⟨g, hg, hgH⟩ := hJ.exists_homeomorph_of_eqOn hHc hHi hHm hHe
  have hgk : EqOn g k (A ∪ B) := fun z hz =>
    (hgH (h.arc_subset_cell hz)).trans (hHL () (Finset.mem_singleton_self _) hz)
  exact ⟨g, hg, ((hgk.mono subset_union_left).trans hk₁).image_eq.trans him₁,
    ((hgk.mono subset_union_right).trans hk₂).image_eq.trans him₂,
    (hgk (Or.inl hA.right_mem)).trans ((hk₁ hA.right_mem).trans hm₁)⟩

/-- The image of the inside of a curve under a homeomorphism of the plane. -/
theorem subset_inside_image {K S T : Set ℂ} (g : ℂ ≃ₜ ℂ) (h : S ⊆ inside K ∪ T) :
    g '' S ⊆ inside (g '' K) ∪ g '' T := by
  rw [inside_image, ← image_union]
  exact image_mono h

/-- **Two crosscuts of a Jordan curve with curves that touch them** on the same side are exchanged
by a homeomorphism of the plane that does not move the points off the inside of the curve. -/
theorem IsCut.exists_homeomorph_touching {K K' : Set ℂ} (h : IsCut J J₁ J₂ (A ∪ B) p q)
    (h' : IsCut J J₁ J₂ (A' ∪ B') p q) (hA : IsArc A p m) (hB : IsArc B m q) (hi : A ∩ B = {m})
    (hA' : IsArc A' p m') (hB' : IsArc B' m' q) (hi' : A' ∩ B' = {m'}) (hK : IsJordanCurve K)
    (hK' : IsJordanCurve K') (hm : m ∈ K) (hm' : m' ∈ K')
    (hKL : K ⊆ inside (J₂ ∪ (A ∪ B)) ∪ {m})
    (hKL' : K' ⊆ inside (J₂ ∪ (A' ∪ B')) ∪ {m'}) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → g z = z) ∧ g '' A = A' ∧ g '' B = B' ∧ g '' K = K' := by
  obtain ⟨g₁, hg₁, hgA, hgB, hgm⟩ := h.exists_homeomorph_split h' hA hB hi hA' hB' hi'
  have hJ₂ : g₁ '' J₂ = J₂ := (image_congr fun z hz => hg₁ z fun hz' =>
    hz'.1 (h.right_subset hz)).trans (image_id' J₂)
  have hd : ∀ i ∈ ({()} : Finset Unit), ∀ j ∈ ({()} : Finset Unit), i ≠ j → False :=
    fun _ _ _ _ h => h rfl
  have hm₀ : m' ∈ J₂ ∪ (A' ∪ B') := Or.inr (Or.inl hA'.right_mem)
  obtain ⟨g₂, hg₂, hgK⟩ := exists_homeomorph_of_touching (s := {()}) (K := fun _ => g₁ '' K)
    (K' := fun _ => K') (p := fun _ => m') h'.isJordanCurve_right
    ⟨fun _ _ => hK.image g₁, fun _ _ => hgm ▸ mem_image_of_mem g₁ hm, fun _ _ => hm₀, fun _ _ => by
      have := subset_inside_image g₁ hKL
      rwa [image_union, hJ₂, image_union, hgA, hgB, image_singleton, hgm] at this,
      fun i hi j hj h => (hd i hi j hj h).elim⟩
    ⟨fun _ _ => hK', fun _ _ => hm', fun _ _ => hm₀, fun _ _ => hKL',
      fun i hi j hj h => (hd i hi j hj h).elim⟩
  replace hgK := hgK () (Finset.mem_singleton_self _)
  have hfix : ∀ {X : Set ℂ}, X ⊆ A' ∪ B' → g₂ '' X = X := fun hX =>
    (image_congr fun z hz => hg₂ z fun hz' => hz'.1 (Or.inr (hX hz))).trans (image_id' _)
  refine ⟨g₁.trans g₂, fun z hz => ?_, ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hg₁ z hz]
    exact hg₂ z fun h => hz (h'.inside_right_subset h)
  · change (g₂ ∘ g₁) '' A = A'
    rw [image_comp, hgA, hfix subset_union_left]
  · change (g₂ ∘ g₁) '' B = B'
    rw [image_comp, hgB, hfix subset_union_right]
  · change (g₂ ∘ g₁) '' K = K'
    rw [image_comp, hgK]

end Jordan
