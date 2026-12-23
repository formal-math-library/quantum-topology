/-
Pictures which are read from isotopic foams: changes of the time and of the height.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Frame
import Canon.Lemmas.FoamCategories.SpaceFoam.Reading

/-!
# Pictures which are read from isotopic foams: changes of the time and of the height
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {O : Finset ℕ} {x y : List ℕ} {A B : List Layer}

theorem IsTube.symm {F : ℝ → SpaceFoam ι} {h h' : ℕ → ℝ → ℝ} (hF : IsTube κ N F h h') :
    IsTube κ N (fun s => F (1 - s)) h h' where
  isLeftDirected _ := hF.isLeftDirected _
  gap k := (hF.gap k).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  dot i := (hF.dot i).comp (contDiff_const.sub contDiff_id)
  fixed _ k z hz := (hF.fixed _ k z hz).trans (hF.fixed _ k z hz).symm
  below _ := hF.below _
  above _ := hF.above _

theorem AreIsotopic.symm (h : AreIsotopic N O x y A B) : AreIsotopic N O x y B A := by
  obtain ⟨ι, _, κ, F, h, h', hF, hx, hy, h₀, h₁⟩ := h
  exact ⟨ι, inferInstance, κ, _, h, h', hF.symm, hx, hy, by simpa using h₁, by simpa using h₀⟩

theorem IsTube.flip {F : ℝ → SpaceFoam ι} {h h' : ℕ → ℝ → ℝ} (hF : IsTube κ N F h h') :
    IsTube κ N (fun s => (F s).flip) h' h where
  toIsIsotopy := hF.toIsIsotopy.flip
  below s k z hz := by
    simpa [SpaceFoam.flip] using hF.above s k (starRingEnd ℂ z) (by simpa using le_neg.1 hz)
  above s k z hz := by
    simpa [SpaceFoam.flip] using hF.below s k (starRingEnd ℂ z) (by simpa using hz)

/-- Isotopic pictures stay isotopic when below and above are exchanged. -/
theorem AreIsotopic.flip (h : AreIsotopic N O x y A B) :
    AreIsotopic N O y x (A.map fun l => (l.1, l.2.1.flip, l.2.2)).reverse
      (B.map fun l => (l.1, l.2.1.flip, l.2.2)).reverse := by
  obtain ⟨ι, _, κ, F, h, h', hF, hx, hy, h₀, h₁⟩ := h
  exact ⟨ι, inferInstance, κ, _, h', h, hF.flip, hy, hx, by simpa using h₀.flip,
    by simpa using h₁.flip⟩

end FoamCat.SpaceFoam
