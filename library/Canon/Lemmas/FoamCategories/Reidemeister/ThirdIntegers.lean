/-
The entries of a third move between equal webs are integers.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdFamily
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdVanish

/-!
# Entries of a third move between equal webs

Between equal webs a map of degree zero, made of the same pieces in the disc whatever lies outside,
is an integer times the identity foam.  On the two sides of a third move such webs are two with one
thick edge and two with two.

* `FoamCat.exists_integer_of_inverse`: **maps between equal webs.**
* `KhovanovStudies.LasagnaBraid.IsThirdDifference.exists_integer_edge`,
  `IsThirdDifference.exists_integer_pair`: those of a third move.
-/

open GlFoam GlFoam.BraidCorner FloerLinks FloerLinks.ThirdMove KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {x y : BraidCorner}

/-- **Maps of degree zero between equal webs are integers**, the same whatever lies outside. -/
theorem exists_integer_of_inverse (hx : IsRigid x)
    {f φ : ∀ (P : Placed) o, PlacedSpace P N true o x →ₗ[SymPoly N ℤ] PlacedSpace P N false o y}
    {ψ : ∀ (P : Placed) o, PlacedSpace P N false o y →ₗ[SymPoly N ℤ] PlacedSpace P N true o x}
    (hf : IsGradedPart true false 0 f) (hψ : IsGradedPart false true 0 ψ)
    (h : ∀ P o v, φ P o (ψ P o v) = v) : ∃ z : ℤ, ∀ P o, f P o = z • φ P o := by
  have hg := hψ.comp hf
  rw [add_zero] at hg
  obtain ⟨z, hz⟩ := exists_integer hx hg
  refine ⟨z, fun P o => LinearMap.ext fun v => ?_⟩
  have e := congrArg (φ P o) (LinearMap.congr_fun (hz P o) v)
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_zsmul] at e
  exact (h P o _).symm.trans e

end FoamCat

namespace KhovanovStudies.LasagnaBraid.IsThirdDifference

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {w w' : Fin 3 → Bool} {i j : Fin 3}
  {d : ∀ (P : Placed) o x y, PlacedSpace P N true o x →ₗ[SymPoly N ℤ] PlacedSpace P N false o y}
  (h : IsThirdDifference true w w' i j d)

include h

/-- The components are graded maps in the disc. -/
theorem isGradedPart (x y : BraidCorner) :
    IsGradedPart true false (x.height - y.height) fun P o => d P o x y :=
  isGradedPart_of_mem_part (h.terms x y) fun P o => h.mem_part P o x y

/-- One thick edge on either side. -/
theorem exists_integer_edge :
    (∃ z : ℤ, ∀ P o, d P o .a .b = z • ((placedMatch P N o).c.toLinearMap ∘ₗ
      (placedCube P N true o).turn)) ∧
    ∃ z : ℤ, ∀ P o, d P o .b .c = z • (placedMatch P N o).b.toLinearMap := by
  obtain ⟨⟨-, b⟩, -, c⟩ := isGradedPart_matchedEdge (N := N)
  have t := isGradedPart_turn.2.comp c
  rw [add_zero] at t
  exact ⟨exists_integer_of_inverse (.inr rfl) (h.isGradedPart .a .b) t fun P o v => by simp,
    exists_integer_of_inverse (.inr rfl) (h.isGradedPart .b .c) b fun P o v => by simp⟩

/-- Two thick edges on either side. -/
theorem exists_integer_pair :
    (∃ z : ℤ, ∀ P o, d P o .ab .bc = z • (placedMatch P N o).ab.toLinearMap) ∧
    ∃ z : ℤ, ∀ P o, d P o .bc .ab = z • (placedMatch P N o).bc.toLinearMap := by
  obtain ⟨⟨-, a⟩, -, b⟩ := isGradedPart_matchedPair (N := N)
  exact ⟨exists_integer_of_inverse (.inr rfl) (h.isGradedPart .ab .bc) a fun P o v => by simp,
    exists_integer_of_inverse (.inl rfl) (h.isGradedPart .bc .ab) b fun P o v => by simp⟩

end KhovanovStudies.LasagnaBraid.IsThirdDifference

end
