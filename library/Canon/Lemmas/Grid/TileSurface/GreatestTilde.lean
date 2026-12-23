/-
Lemmas only: tilde homology modulo a number in grading the genus gives genus detection.
-/
import Canon.Lemmas.Grid.PrimeCoefficients
import Canon.Lemmas.Grid.TileSurface.Exists
import Canon.Lemmas.Grid.TileSurface.TildeTop

/-!
# Genus detection from tilde homology modulo a number

The complex of the decorations of a knot diagram is the one that is compared with the Floer
complex of the exterior with meridional sutures.  If, on one diagram of a knot, its homology
modulo `p` on the states whose grading is the genus is not zero, then the genus is the greatest
grading of nonzero integral hat homology on every diagram
(`Grid.Diagram.isGreatest_genus_of_nontrivial_avoidingHomology_zmod`): hat homology modulo `p` is
then not zero in some grading at least the genus, and none is above it.
-/

open scoped DirectSum Manifold

namespace Grid.Diagram

open Classical in
/-- **Genus detection from tilde homology modulo `p`.** -/
theorem isGreatest_genus_of_nontrivial_avoidingHomology_zmod
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {p : ℕ} [NeZero p] {l : ℕ} (H : Diagram l) (hH : H.Presents K) (S₁ : SignAssignment l)
    {d : ℤ}
    (hne : Nontrivial (H.avoidingHomology (ZMod p) S₁.sign H.markCells
      {x | H.alexander x = fun _ => ((Knot.genus K : ℤ) : ℚ)} d))
    {m : ℕ} (G : Diagram m) (hG : G.Presents K) (S : SignAssignment m) (i : Fin m) :
    IsGreatest {t : ℤ | Nontrivial (⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (t : ℚ))}
      (Knot.genus K : ℤ) := by
  refine ⟨?_, fun t ht => G.le_genus_of_nontrivial K hG S i ht⟩
  set g : ℤ := (Knot.genus K : ℤ) with hgdef
  have : Subsingleton H.Component := Fintype.card_le_one_iff_subsingleton.1 hH.card_eq.le
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le
  have hcomp : ∀ a b, H.comp a = H.comp b := fun a b => Subsingleton.elim _ _
  obtain ⟨start, -⟩ := presents_iff_exists_presentsAt.mp hH
  obtain ⟨e⟩ := H.nonempty_avoidingHomology_markCells_equiv (S₁.isSignFunction (ZMod p)) d
    fun _ => (g : ℚ)
  -- the hat group in some grading `g + j` is not zero, and `j` is zero
  obtain ⟨j, hj⟩ := H.exists_nontrivial_gridHomology_singleton hcomp (ZMod p)
    (S₁.isSignFunction (ZMod p)) (start 0) (@Equiv.nontrivial _ _ e.symm.toEquiv hne)
  obtain ⟨e', he'⟩ := H.exists_nontrivial_gridHomology_of_zmod S₁ {start 0} _ hj
  have hle := H.le_genus_of_nontrivial K hH S₁ (start 0) (s := g + j)
    ((DirectSum.nontrivial_iff_exists _).2 ⟨e', he'⟩)
  obtain rfl : j = 0 := by omega
  rw [Nat.cast_zero, add_zero] at he'
  refine (DirectSum.nontrivial_iff_exists _).2 ⟨e', ?_⟩
  obtain ⟨a⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton hcomp S₁ (start 0) e' g
  obtain ⟨b⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton
    (fun a b => Subsingleton.elim (G.comp a) (G.comp b)) S i e' g
  obtain ⟨c⟩ := KnotFloer.nonempty_hatHomology_addEquiv_of_presents K G H hG hH S S₁
    ⟨fun _ => i, fun c => Subsingleton.elim _ _⟩ ⟨fun _ => start 0, fun c => Subsingleton.elim _ _⟩
    ((e' : ℤ) : ℚ) g
  exact ((b.symm.trans c).trans a).toEquiv.nontrivial

end Grid.Diagram
