import Canon.Lemmas.DefectTQFT.Orbifold.DualParts
import Canon.Lemmas.FurtherTheory.SurfaceDual.Curves

/-!
# Decorated duals of triangulated surfaces

For an orbifold datum of dimension two the decorated dual of a triangulated closed curve is an
object, and that of a triangulated bordism of closed curves is a bordism between the duals of its
ends.

## Main results

* `FurtherTheory.SurfaceDual.exists_defectObj`: the objects.
* `FurtherTheory.SurfaceDual.exists_defectBordism`: the bordisms.
-/

open Finset Pachner DefectTQFT CategoryTheory

namespace FurtherTheory.SurfaceDual

universe u w

section Duals

variable {n c d : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) {X : Type*}
  [TopologicalSpace X] {T : TriangulationB X} (ε : T.Simplex d → ℤˣ)

/-- The sign of a listing by numbers. -/
theorem natSign_map_val {N : ℕ} (ι : Fin T.numVertices → Fin N) (l : List (Fin N)) :
    natSign (numberedSign ε fun v => (ι v : ℕ)) (l.map Fin.val) =
      listingSign (fun F => extendSign ε (univ.filter fun v => ι v ∈ F)) l := by
  rw [natSign, listingSign, inversions_map_of_strictMono Fin.val_strictMono, numberedSign]
  congr 3
  ext v
  simp [Fin.val_inj]

/-- The dual of a triangulation, its vertices seen as numbers. -/
theorem dualComplex_eq :
    A.dualComplex c T.complex.toPreAbstractSimplicialComplex (extendSign ε) =
      A.natDual c (numberedFaces T Fin.val) (isFiniteComplex_numberedFaces T Fin.val)
        (natSign (numberedSign ε Fin.val)) :=
  A.dualComplex_eq_natDual _ _ _ _ fun l => (natSign_map_val ε id l).trans (by simp)

/-- The dual of a triangulation with the numbers of its vertices in a greater one. -/
theorem natDual_numbered (hc : c ≤ n) {N : ℕ} {ι : Fin T.numVertices → Fin N}
    (hι : StrictMono ι) :
    Set.InjOn (partBarycentre ι)
        (A.dualComplex c T.complex.toPreAbstractSimplicialComplex (extendSign ε)).vertices ∧
      A.natDual c (numberedFaces T fun v => (ι v : ℕ)) (isFiniteComplex_numberedFaces T _)
          (natSign (numberedSign ε fun v => (ι v : ℕ))) =
        (A.dualComplex c T.complex.toPreAbstractSimplicialComplex (extendSign ε)).map
          (partBarycentre ι) := by
  obtain ⟨hinj, h⟩ := A.natDual_part (K₁ := T.complex.toPreAbstractSimplicialComplex)
    (σ := fun F => extendSign ε (univ.filter fun v => ι v ∈ F)) hι hc
    (σ₁ := extendSign ε) fun t _ _ => by simp [hι.injective.mem_finset_image]
  have e : rename (natMap ι) (natFaces T.complex.toPreAbstractSimplicialComplex) =
      numberedFaces T fun v => (ι v : ℕ) := by
    simp only [natFaces, numberedFaces, rename, Set.image_image, image_image]
    exact Set.image_congr fun s _ => image_congr fun v _ => natMap_val ι v
  refine ⟨hinj, .trans ?_ h⟩
  simp only [e]
  refine OrbifoldLabels.natDual_congr A _ fun l _ hl _ => ?_
  have hlt : ∀ x ∈ l, x < N := fun x hx => by
    obtain ⟨s, -, hs⟩ := hl
    obtain ⟨v, -, rfl⟩ := mem_image.1 (hs.ge (List.mem_toFinset.2 hx))
    exact (ι v).isLt
  lift l to List (Fin N) using hlt
  rw [finListing_map_val, natSign_map_val]

end Duals

variable {D : DefectData.{u} (1 + 1)} {k : Type w} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided] (A : OrbifoldDatum Z)

/-- **The decorated dual of a triangulated closed curve** is an object. -/
theorem exists_defectObj {X : BordismB.ClosedOrientedManifold 1} (τ : OrderedTriangulation X) :
    ∃ M : DefectObj D, M.complex = A.toOrbifoldLabels.dualObjectComplex τ := by
  obtain ⟨M, hM⟩ := A.exists_defectObj_natDual (N := 1) rfl
    (isFiniteComplex_numberedFaces τ.toTriangulation Fin.val)
    (σ := numberedSign τ.sign Fin.val) (ω := orderingSign τ.sign Fin.val)
    (fun s hs hne _ => isSphere_link_curve τ hs hne) fun s hs hne =>
      IsCycleAround.of_isOrientation (isOrientation_closed τ)
        (fun g hg hm => (if_pos ⟨hg, hm⟩).symm)
        (fun {t u} ht hu => subset_empty.1 (hu.trans (Set.mem_singleton_iff.1 ht).subset))
        hne.ne_empty
  exact ⟨M, hM.trans (dualComplex_eq A.toOrbifoldLabels τ.sign).symm⟩

/-- **The decorated dual of a triangulated bordism of closed curves** is a bordism between those of
its ends. -/
theorem exists_defectBordism {X Y : BordismB.ClosedOrientedManifold 1} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)
    {M N : DefectObj D} (hM : M.complex = A.toOrbifoldLabels.dualObjectComplex τ₁)
    (hN : N.complex = A.toOrbifoldLabels.dualObjectComplex τ₂) :
    ∃ B : DefectBordism M N, B.complex = A.toOrbifoldLabels.dualBordismComplex t ∧
      B.inMap = OrbifoldLabels.endBarycentre t.inVertex ∧
      B.outMap = OrbifoldLabels.endBarycentre t.outVertex := by
  obtain ⟨y, y', hy, hy', hbd⟩ := W.exists_isFundamentalCycle_ends t.isFundamentalCycle
  obtain ⟨hi₁, e₁⟩ := natDual_numbered A.toOrbifoldLabels τ₁.sign (c := 1) (by norm_num)
    t.strictMono_inVertex
  obtain ⟨hi₂, e₂⟩ := natDual_numbered A.toOrbifoldLabels τ₂.sign (c := 1) (by norm_num)
    t.strictMono_outVertex
  rw [← OrbifoldLabels.dualObjectComplex, ← hM] at hi₁ e₁
  rw [← OrbifoldLabels.dualObjectComplex, ← hN] at hi₂ e₂
  have hdisj : ∀ a b, W.inEnd a ≠ W.outEnd b := fun a b => W.inCollar_ne_outCollar _ _
  obtain ⟨B, hB, hBi, hBo⟩ := A.exists_defectBordism_natDual
    (isFiniteComplex_numberedFaces τ₁.toTriangulation _)
    (isFiniteComplex_numberedFaces τ₂.toTriangulation _) (isFilling_endComplex t)
    (disjoint_ends t) (isOrientation_endComplex t) (fun g hg hm => (if_pos ⟨hg, hm⟩).symm)
    (fun f hf hm => finsum_orderingSign_end τ₁ (j := W.inEnd)
      W.isClosedEmbedding_inCollar_zero.injective (j' := W.outEnd) hdisj hy (y' := y') (-1)
      (by rw [hbd, Units.val_neg, Units.val_one, neg_one_smul, sub_eq_neg_add])
      t.strictMono_inVertex t.inVertex_mem (apply_inVertex t) hf hm)
    (fun f hf hm => finsum_orderingSign_end τ₂ (j := W.outEnd)
      W.isClosedEmbedding_outCollar_zero.injective (j' := W.inEnd) (fun a b => (hdisj b a).symm)
      hy' (y' := -y) 1
      (by rw [hbd, Units.val_one, one_smul, map_neg, sub_eq_add_neg])
      t.strictMono_outVertex t.outVertex_mem (apply_outVertex t) hf hm)
    hi₁ hi₂ e₁ e₂
  exact ⟨B, hB.trans (dualComplex_eq A.toOrbifoldLabels t.sign).symm, hBi, hBo⟩

end FurtherTheory.SurfaceDual
