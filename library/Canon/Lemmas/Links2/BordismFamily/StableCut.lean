import Canon.Bordism.Higher.Stable
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Published2.BordismFamily.RegularCut

/-!
# Regular cuts of a family embedded in more room

A family of bordisms embedded in `ℝ^r × ℝ^d` is also embedded in `ℝ^(r+1) × ℝ^d`.  Its regular cuts
do not depend on the room.

## Main results

* `Published2.BordismFamily.isRegularCut_congr`: two families with the same image in `ℝ^∞` have the
  same regular cuts.
-/

open HigherBord

namespace Published2.BordismFamily

variable {r r' n n' d l : ℕ} {k k' : Fin d → ℕ} {S : Set (Fin d)} {J : S → ExtSimplex l → Set ℝ}

/-- A cut is regular for a family regarded as embedded in `ℝ^(r+1) × ℝ^d` exactly when it is regular
for the family. -/
theorem isRegularCut_stabilize_iff (σ : PBordSimplex r n d k l) :
    IsRegularCut σ.stabilize.M S J ↔ IsRegularCut σ.M S J := by
  constructor
  · intro H x hx hJ t
    have hd : Total.dropLast ((Fin.snoc x.1 0 : Fin (r + 1) → ℝ), x.2) = x :=
      Prod.ext (funext fun i => by simp [Total.dropLast]) rfl
    have hx' : ((Fin.snoc x.1 0 : Fin (r + 1) → ℝ), x.2) ∈ σ.stabilize.M :=
      ⟨hd.symm ▸ hx, by simp⟩
    obtain ⟨v, hv, hvt⟩ := H _ hx' hJ t
    exact ⟨_, hd ▸ ((σ.mem_verticalSpace_stabilize hx' v).1 hv).1, hvt⟩
  · intro H x hx hJ t
    obtain ⟨v, hv, hvt⟩ := H x.dropLast hx.1 hJ t
    refine ⟨(Fin.snoc v.1 0, v.2), (σ.mem_verticalSpace_stabilize hx _).2 ⟨?_, by simp⟩, hvt⟩
    convert hv using 1
    exact Prod.ext (funext fun i => by simp) rfl

/-- A family embedded in `ℝ^r × ℝ^d` is also embedded in `ℝ^r' × ℝ^d` for each `r' ≥ r`, with the
same regular cuts. -/
theorem exists_isRegularCut_iff (h : r ≤ r') (σ : PBordSimplex r n d k l) :
    ∃ τ : PBordSimplex r' n d k l, τ.I = σ.I ∧ Total.toInf '' τ.M = Total.toInf '' σ.M ∧
      ∀ (S : Set (Fin d)) (J : S → ExtSimplex l → Set ℝ),
        IsRegularCut τ.M S J ↔ IsRegularCut σ.M S J := by
  induction r', h using Nat.le_induction with
  | base => exact ⟨σ, rfl, rfl, fun _ _ => Iff.rfl⟩
  | succ r' _ ih =>
    obtain ⟨τ, hI, hM, hJ⟩ := ih
    exact ⟨τ.stabilize, hI, τ.toInf_image_stabilize.trans hM,
      fun S J => (isRegularCut_stabilize_iff τ).trans (hJ S J)⟩

/-- Two families of bordisms with the same image in `ℝ^∞ × ℝ^d × |Δ^l|_e` have the same regular
cuts. -/
theorem isRegularCut_congr (σ : PBordSimplex r n d k l) (τ : PBordSimplex r' n' d k' l)
    (h : Total.toInf '' σ.M = Total.toInf '' τ.M) :
    IsRegularCut σ.M S J ↔ IsRegularCut τ.M S J := by
  rcases le_total r r' with hr | hr
  · obtain ⟨σ', -, hM, hJ⟩ := exists_isRegularCut_iff hr σ
    rw [← hJ, Total.toInf_injective.image_injective (hM.trans h)]
  · obtain ⟨τ', -, hM, hJ⟩ := exists_isRegularCut_iff hr τ
    rw [← hJ, Total.toInf_injective.image_injective (hM.trans h.symm)]

end Published2.BordismFamily
