/-
Lemmas only: the top group of a knot read on a tiled diagram, and a criterion against rank one.
-/
import Canon.Lemmas.Grid.TileSurface.RankTwo

/-!
# The top group from tiles

On a diagram of a knot with a tiled surface of `R` tiles, `R - n + 1 = 2 g`, the homology of the
complex of the decorations in grading `g` is the top group of every diagram of the knot
(`Grid.Diagram.IsTiling.nonempty_top_addEquiv`).  Hence two branches of layers with nonzero
counts show that this group is not infinite cyclic
(`Grid.Diagram.IsTiling.isEmpty_top_addEquiv_int`).
-/

open scoped DirectSum Manifold

namespace Grid.Diagram

variable {n : ℕ} {G : Diagram n} {ι : Type*} [Fintype ι] {T : ι → RectB n} {σ : ι → ℤˣ}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The top group.**  The homology of the decorations in grading `g` of the tiled diagram,
summed over the degrees, is the hat homology in grading `g` of every diagram of the knot. -/
theorem IsTiling.nonempty_top_addEquiv (hK : G.Presents K) (hT : G.IsTiling T σ) {g : ℤ}
    (hg : (Fintype.card ι : ℤ) - n + 1 = 2 * g) (S : SignAssignment n) {m : ℕ} (G' : Diagram m)
    (hK' : G'.Presents K) (S' : SignAssignment m) (i : Fin m) :
    Nonempty ((⨁ d, G.avoidingHomology ℤ S.sign G.markCells
        {x | G.alexander x = fun _ => (g : ℚ)} d) ≃+
      ⨁ d : ℤ, G'.gridHomology ℤ S'.sign {i} d fun _ => (g : ℚ)) := by
  classical
  have hcomp : ∀ {l : ℕ} (H : Diagram l), H.Presents K → ∀ a b, H.comp a = H.comp b :=
    fun H hH a b => by
      have : Subsingleton H.Component :=
        Fintype.card_le_one_iff_subsingleton.1 hH.card_eq.le
      exact Subsingleton.elim _ _
  obtain ⟨start, -⟩ := presents_iff_exists_presentsAt.mp hK
  have hG := hcomp G hK
  have hG' := hcomp G' hK'
  have hS := S.isSignFunction ℤ
  have key : ∀ d, Nonempty (G.avoidingHomology ℤ S.sign G.markCells
      {x | G.alexander x = fun _ => (g : ℚ)} d ≃+
      G'.gridHomology ℤ S'.sign {i} d fun _ => (g : ℚ)) := by
    intro d
    obtain ⟨e₁⟩ := G.nonempty_avoidingHomology_markCells_equiv hS d fun _ => (g : ℚ)
    obtain ⟨e₂⟩ := G.nonempty_gridHomology_univ_equiv_singleton hG hS (start 0) d g fun j hj => by
      obtain ⟨e⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton hG S (start 0) (d + j)
        (g + j)
      by_contra hne
      have := hT.two_mul_le_of_nontrivial hK G hK S _ _ (g + j)
        (@Equiv.nontrivial _ _ e.toEquiv (not_subsingleton_iff_nontrivial.1 hne))
      omega
    obtain ⟨e₃⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton hG S (start 0) d g
    obtain ⟨e₄⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton hG' S' i d g
    obtain ⟨e₅⟩ := KnotFloer.nonempty_hatHomology_addEquiv_of_presents K G G' hK hK' S S'
      ⟨fun _ => start 0, fun c => by
        obtain ⟨j, rfl⟩ := G.comp_surjective c
        exact hG _ _⟩
      ⟨fun _ => i, fun c => by
        obtain ⟨j, rfl⟩ := G'.comp_surjective c
        exact hG' _ _⟩ (d : ℚ) g
    exact ⟨(e₁.trans e₂).toAddEquiv.trans (e₃.symm.trans (e₅.trans e₄))⟩
  exact ⟨DFinsupp.mapRange.addEquiv fun d => (key d).some⟩

open Classical in
/-- **Two branches against rank one.**  If the states of a refinement of grading `g` contain two
disjoint closed sets that refine to ends of nonzero signed count, the hat homology in grading `g`
of no diagram of the knot is infinite cyclic. -/
theorem IsTiling.isEmpty_top_addEquiv_int (hK : G.Presents K) (hT : G.IsTiling T σ) {g : ℤ}
    (hg : (Fintype.card ι : ℤ) - n + 1 = 2 * g) {Q' : Set (Fin n × Fin n)}
    {C' B B' : Set (Equiv.Perm (Fin n))}
    (h : G.RefinesTo G.markCells {x | G.alexander x = fun _ => (g : ℚ)} Q' C')
    (hdisj : Disjoint B B') (hBC : B ∪ B' ⊆ C') (hB : IsClosedUnder Q' B)
    (hB' : IsClosedUnder Q' B') {Q₁ Q₂ : Set (Fin n × Fin n)}
    {C₁ C₂ : Set (Equiv.Perm (Fin n))} (h₁ : G.RefinesTo Q' B Q₁ C₁)
    (h₂ : G.RefinesTo Q' B' Q₂ C₂)
    (hcount₁ : ∑ x ∈ Finset.univ.filter (fun x => x ∈ C₁), ((G.maslov x).negOnePow : ℤ) ≠ 0)
    (hcount₂ : ∑ x ∈ Finset.univ.filter (fun x => x ∈ C₂), ((G.maslov x).negOnePow : ℤ) ≠ 0)
    {m : ℕ} (G' : Diagram m) (hK' : G'.Presents K) (S' : SignAssignment m) (i : Fin m) :
    IsEmpty ((⨁ d : ℤ, G'.gridHomology ℤ S'.sign {i} d fun _ => (g : ℚ)) ≃+ ℤ) := by
  obtain ⟨S⟩ := nonempty_signAssignment n
  obtain ⟨e⟩ := hT.nonempty_top_addEquiv hK hg S G' hK' S' i
  have hG : ∀ a b, G.comp a = G.comp b := fun a b => by
    have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hK.card_eq.le
    exact Subsingleton.elim _ _
  have hstart : IsClosedUnder G.markCells {x | G.alexander x = fun _ => (g : ℚ)} := fun r hr => by
    simp only [Set.mem_ofPred_eq, (G.containsMarks_markCells.grading_tgt r hr).2]
  have hempty := RefinesTo.not_addEquiv_int hG (S := S) G.containsMarks_markCells hstart h hdisj
    hBC hB hB' h₁ h₂ hcount₁ hcount₂
  exact ⟨fun φ => hempty.false (e.trans φ)⟩

end Grid.Diagram
