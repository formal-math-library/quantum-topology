/-
Twists of coherent sheaves on the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.Fractions

/-!
# Twists of coherent sheaves

## Main results

* `Supplements.HilbertKTheory.IsCoherent.shift`: a twist of a coherent sheaf is coherent.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {F G : Site s ⥤ ModuleCat.{0} ℂ} {A B : Site s}

/-- A multiplication, seen as one of a twisted sheaf. -/
theorem InvertibleOn.exists_up {A' : Site s} {v : ℤ × ℤ} {k : A.up v ⟶ A'}
    (h : InvertibleOn k B) : ∃ (A₁ : Site s) (k₁ : A ⟶ A₁) (j : A' ⟶ A₁.up v),
      k ≫ j = Hom.up k₁ v ∧ InvertibleOn k₁ B := by
  obtain ⟨hA, hB, hu⟩ := h
  have hAA' : A.chart ⊆ A'.chart := Hom.le (A := A.up v) k
  have hA : A'.chart ⊆ A.chart := hA
  let A₁ : Site s := Site.mk A'.chart A'.image_card (A'.weight - v)
  refine ⟨A₁, homOf (B := A₁) hAA' (Hom.mem k) ?_, restrict (B := A₁.up v) (subset_refl _)
    (sub_add_cancel _ _).symm, hom_ext ?_, hA, hB, hu⟩
  · show A'.weight - v - A.weight = A'.weight - (A.weight + v)
    abel
  · rw [comp_fn, restrict_fn, mul_one, up_fn, homOf_fn]
    exact res_self _ _

/-- A twist of a coherent sheaf is coherent. -/
protected theorem IsCoherent.shift (hF : IsCoherent F) (v : ℤ × ℤ) : IsCoherent (shift v ⋙ F) := by
  refine isCoherent_of (fun c f g h hfg => hF.linear c (Hom.up f v) (Hom.up g v) (Hom.up h v) hfg)
    (fun {A B} ρ hρ y => ?_) (fun {A B} ρ hρ x hx => ?_) fun A => ?_
  · obtain ⟨A', k, x, hk, h⟩ := hF.exists_eq (ρ := Hom.up ρ v) hρ y
    obtain ⟨A₁, k₁, j, hj, hk₁⟩ := InvertibleOn.exists_up (B := B) hk
    refine ⟨A₁, k₁, F.map j x, hk₁, fun {C} f g hfg => ?_⟩
    refine (map_map j (Hom.up f v) x).trans (h _ (Hom.up g v) ?_)
    rw [← Category.assoc, hj, ← up_comp, hfg, up_comp]
  · obtain ⟨A', k, hk, h⟩ := hF.exists_map_eq_zero (ρ := Hom.up ρ v) hρ hx
    obtain ⟨A₁, k₁, j, hj, hk₁⟩ := InvertibleOn.exists_up (B := B) hk
    refine ⟨A₁, k₁, hk₁, ?_⟩
    show F.map (Hom.up k₁ v) x = 0
    rw [← hj]
    exact (map_map k j x).symm.trans ((congrArg _ h).trans (map_zero _))
  · obtain ⟨n, w, x, hx⟩ := hF.finite A
    let j : ∀ i, A.up (w i) ⟶ (A.up (w i - v)).up v := fun i =>
      restrict (A := A.up (w i)) (B := (A.up (w i - v)).up v) (subset_refl _) (by
        show A.weight + w i = A.weight + (w i - v) + v
        abel)
    refine ⟨Fin n, inferInstance, fun i => w i - v, fun i => F.map (j i) (x i), fun u y => ?_⟩
    let l : A.up (u + v) ⟶ (A.up u).up v := restrict (A := A.up (u + v)) (B := (A.up u).up v)
      (subset_refl _) (add_assoc _ _ _).symm
    let l' : (A.up u).up v ⟶ A.up (u + v) := restrict (A := (A.up u).up v) (B := A.up (u + v))
      (subset_refl _) (add_assoc _ _ _)
    obtain ⟨f, hf⟩ := hx (u + v) (F.map l' y)
    refine ⟨fun i => homOf (A := A.up (w i - v)) (B := A.up u) (subset_refl _) (Hom.mem (f i)) (by
      show A.weight + u - (A.weight + (w i - v)) = A.weight + (u + v) - (A.weight + w i)
      abel), ?_⟩
    have hl : l' ≫ l = 𝟙 _ := hom_ext ((mul_one _).trans (map_one _))
    have h1 : F.map (l' ≫ l) y = _ := (map_map l' l y).symm.trans (congrArg (F.map l) hf)
    rw [hl, F.map_id, map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (map_map _ _ _).trans (Eq.trans ?_ (map_map (j i) _ _).symm)
    refine map_congr ?_ _
    exact ((mul_one _).trans (res_self _ _)).trans ((one_mul _).symm.trans
      (congrArg (· * _) (map_one _).symm))

end Supplements.HilbertKTheory

end
