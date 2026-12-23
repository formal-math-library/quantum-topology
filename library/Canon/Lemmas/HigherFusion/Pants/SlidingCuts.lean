/-
Sliding the cuts of planar bordisms without critical points.
-/
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarFamily

/-!
# Sliding the cuts of planar bordisms

Along surfaces without critical points the cuts in the direction `t₁` can be moved.

* `HigherFusion.PlanarFamily.slide`: the surfaces with cuts that move to other ones of them.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.PlanarFamily

variable {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (P : PlanarFamily m k l)

/-- In the box of the cuts the surfaces have no critical points. -/
def IsRegular : Prop :=
  ∀ β (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily P.I →
    P.h β (s.1, x, t 0) = t 1 → ∃ v, fderiv ℝ (fun q => P.h β (s.1, q)) (x, t 0) v ≠ 0

variable (c : Fin (l + 1) → ℝ) (g : ∀ i, Fin (k i + 1) →o Fin (k i + 1))

/-- The cuts on their way stay in the box. -/
theorem boxFamily_conv_subset :
    boxFamily (fun i => IntSimplex.conv c (P.I i) ((P.I i).reindex (g i))) ⊆ boxFamily P.I := by
  rintro ⟨t, s⟩ ht i
  obtain ⟨h0, h1⟩ := ht i
  have hw0 := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
  have hw1 := Real.smoothTransition.le_one (ExtSimplex.affine c s)
  have ha := (P.I i).a_mono 0 (g i 0) (Fin.zero_le _) s
  have hb := (P.I i).b_mono (g i (Fin.last _)) (Fin.last _) (Fin.le_last _) s
  refine ⟨lt_of_le_of_lt ?_ h0, h1.trans_le ?_⟩
  · exact (convex_Ici ((P.I i).a 0 s)) (mem_Ici.2 le_rfl) (mem_Ici.2 ha) (sub_nonneg.2 hw1) hw0
      (sub_add_cancel _ _)
  · exact (convex_Iic ((P.I i).b (Fin.last _) s)) (mem_Iic.2 le_rfl) (mem_Iic.2 hb)
      (sub_nonneg.2 hw1) hw0 (sub_add_cancel _ _)

variable {P g}

/-- **Sliding cuts**: at the vertices with `c = 0` the surfaces have their own cuts, at those with
`c = 1` the ones selected by `g`. -/
def slide (hP : P.IsRegular) (hg : g 0 = OrderHom.id) : PlanarFamily m k l where
  I i := IntSimplex.conv c (P.I i) ((P.I i).reindex (g i))
  h := P.h
  contDiff := P.contDiff
  bounded := P.bounded.imp fun _ hR β s x t ht => hR β s x t (P.boxFamily_conv_subset c g ht)
  disjoint β β' s x t ht := P.disjoint β β' s x t (P.boxFamily_conv_subset c g ht)
  cut_zero β j s x t ht h hj := P.cut_zero β j s x t (P.boxFamily_conv_subset c g ht) h (by
    rwa [hg, IntSimplex.reindex_id, IntSimplex.conv_self] at hj)
  cut_one β j s x t ht h _ := hP β s x t (P.boxFamily_conv_subset c g ht) h

/-- Where the cuts have not moved. -/
theorem toTuple_slide_zero (hP : P.IsRegular) (hg : g 0 = OrderHom.id) (hc : ∀ j, c j = 0) :
    (slide c hP hg).toTuple = P.toTuple := by
  have h : (slide c hP hg).I = P.I := funext fun i => IntSimplex.conv_eq_left hc _ _
  exact toTuple_eq h fun β => by
    unfold graph
    rw [h]
    rfl

/-- Where the cuts have arrived. -/
theorem toTuple_slide_one (hP : P.IsRegular) (hg : g 0 = OrderHom.id) (hc : ∀ j, c j = 1) :
    (slide c hP hg).toTuple = P.toTuple.reindex g := by
  have h : (slide c hP hg).I = (P.reindex g).I := funext fun i => IntSimplex.conv_eq_right hc _ _
  rw [toTuple_reindex]
  exact toTuple_eq h fun β => by
    unfold graph
    rw [h]
    rfl

/-- Surfaces without critical points pull back. -/
theorem IsRegular.spatial (hP : P.IsRegular) {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    (P.spatial f).IsRegular :=
  fun β s x t ht => hP β (ExtSimplex.map f s) x t ht

/-- Sliding cuts pull back. -/
theorem toTuple_slide_spatial (hP : P.IsRegular) (hg : g 0 = OrderHom.id) {l' : ℕ}
    (f : Fin (l' + 1) → Fin (l + 1)) :
    (slide c hP hg).toTuple.spatial f = (slide (c ∘ f) (hP.spatial f) hg).toTuple := by
  have h : ((slide c hP hg).spatial f).I = (slide (c ∘ f) (hP.spatial f) hg).I :=
    funext fun i => IntSimplex.conv_spatial f c _ _
  rw [toTuple_spatial]
  exact toTuple_eq h fun β => by
    unfold graph
    rw [h]
    rfl

end HigherFusion.PlanarFamily
