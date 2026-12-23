/-
Closed surfaces of even genus vanish before genus three is evaluated.
-/
import Canon.Lemmas.FurtherTheory.UnevaluatedGenusThree.Source

/-!
# Closed surfaces of even genus

Cutting a neck turns a handle into two dots, and two dots may be split off with a third on a sphere
of their own.  As a sphere with two dots vanishes, so does every closed connected surface without
seams on which handles and dots are even in number, whatever the value of genus three.

## Main results

* `FurtherTheory.UnevaluatedGenusThree.sphereBeside_even_mem`: spheres with dots.
* `FurtherTheory.UnevaluatedGenusThree.single_connected_mem`: closed connected surfaces.
-/

noncomputable section

open scoped Classical

namespace FurtherTheory.UnevaluatedGenusThree

open CategoryTheory Sum ClarkMorrisonWalker ClarkMorrisonWalker.DisorientedSurface
  ClarkMorrisonWalker.LocalPicture ClarkMorrisonWalker.DotReplacement
  ClarkMorrisonWalker.HalvedHandles ClarkMorrisonWalker.DeloopBeside

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A sphere with an even number of dots vanishes before genus three is evaluated. -/
theorem sphereBeside_even_mem (T : DisorientedSmoothing) (n : ℕ) :
    (sphereBeside T (2 * n) : Free.of R T ⟶ _) ∈ relationSpan (relations R ω) _ _ := by
  induction n with
  | zero => exact sphereBeside_zero_mem T
  | succ n ih =>
    have ht : (neck : LocalCombination R) ∈ relations R ω := mem_relations_neck
    have h := comp_mem_relationSpan (single (cupBeside T 2) : Free.of R T ⟶ _)
      (capBeside_sub_mem T ht (2 * n))
    simp only [Preadditive.comp_sub, ← Category.assoc, cup_comp_cap] at h
    convert add_mem (add_mem h (mem_relationSpan_comp (sphereBeside_two_mem T
      mem_relations_dottedSphere ht) (sphereBeside T (1 + 2 * n))))
      (comp_mem_relationSpan (sphereBeside T 3 : Free.of R T ⟶ _) ih) using 1
    rw [show 2 * (n + 1) = 2 + 2 * n by ring]
    abel

variable {Y Y' : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}

/-- Closed connected surfaces without seams are classified by genus and dots. -/
theorem isHomeomorphic_of_isEmpty_seam [IsEmpty Y.Seam] [IsEmpty Y'.Seam] [Subsingleton Y.Region]
    [Subsingleton Y'.Region] (r : Y.Region) (r' : Y'.Region) (he : Y'.euler r' = Y.euler r)
    (hd : Y'.dots r' = Y.dots r) : Y.IsHomeomorphic Y' :=
  ⟨Equiv.equivOfIsEmpty _ _, ⟨fun _ => r', fun _ => r, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun m => isEmptyElim (Y.seamOf m),
    fun _ => Subsingleton.elim _ _, fun x => by rw [Subsingleton.elim x r]; exact he,
    fun x => by rw [Subsingleton.elim x r]; exact hd⟩

/-- A closed connected surface of genus `g` with `d` dots vanishes if `g + d` is even. -/
theorem single_connected_mem (g d : ℕ) (h : Even (g + d)) :
    (single (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty g d) :
      Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) ∈
        relationSpan (relations R ω) _ _ := by
  let E := DisorientedSmoothing.empty
  have (g d : ℕ) : IsEmpty (Handle.connected E E g d).Seam := inferInstanceAs (IsEmpty PEmpty)
  have (g d : ℕ) : Subsingleton (Handle.connected E E g d).Region :=
    inferInstanceAs (Subsingleton Unit)
  induction g generalizing d with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ n, d = 2 * n := by simpa [even_iff_exists_two_mul] using h
    let P := DisorientedSurface.product E
    let _ : IsEmpty P.Region := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
    let _ : IsEmpty (P.addSphere (2 * n)).Seam := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
    let _ : Subsingleton (P.addSphere (2 * n)).Region :=
      inferInstanceAs (Subsingleton (Option P.Region))
    have hh : (P.addSphere (2 * n)).IsHomeomorphic (Handle.connected E E 0 (2 * n)) :=
      isHomeomorphic_of_isEmpty_seam none () (by simp [Handle.connected, addSphere]) rfl
    exact single_congr (R := R) hh ▸ sphereBeside_even_mem E n
  | succ g ih =>
    let X := Handle.connected E E g d
    have : IsEmpty (addHandle X ()).Seam := inferInstanceAs (IsEmpty PEmpty)
    have : IsEmpty (X.addDot ()).Seam := inferInstanceAs (IsEmpty PEmpty)
    have : Subsingleton (addHandle X ()).Region := inferInstanceAs (Subsingleton Unit)
    have : Subsingleton (X.addDot ()).Region := inferInstanceAs (Subsingleton Unit)
    have h₁ : (addHandle X ()).IsHomeomorphic (Handle.connected E E (g + 1) d) :=
      isHomeomorphic_of_isEmpty_seam () () (by simp [X, Handle.connected, addHandle]; ring) rfl
    have h₂ : (X.addDot ()).IsHomeomorphic (Handle.connected E E g (d + 1)) :=
      isHomeomorphic_of_isEmpty_seam () () rfl (by simp [X, Handle.connected, addDot, withDots])
    have hd := ih (d + 1) (by rwa [show g + (d + 1) = g + 1 + d by ring])
    have hh := addHandle_sub_mem (mem_relations_neck (R := R) (ω := ω)) X ()
    rw [single_congr h₁, single_congr h₂] at hh
    convert add_mem hh (add_mem hd hd) using 1
    abel

end FurtherTheory.UnevaluatedGenusThree

end
