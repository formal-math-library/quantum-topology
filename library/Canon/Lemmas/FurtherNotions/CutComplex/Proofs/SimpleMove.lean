/-
Simple moves of cut systems in terms of curves.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transversality
import Canon.Lemmas.FurtherTheory.CutSystem.PlanarComplement

/-!
# Simple moves replace a curve by one that crosses it once

The simple moves between cut systems are defined by the isotopy classes of the curves.  As in the
paper of Hatcher and Thurston, a simple move replaces one curve of a cut system by a curve that
crosses it once and misses the others, all curves being drawn on the surface at the same time.

* `Surface.CutSystem.isSimpleMove_iff_exists_curves`
-/

open Set Function

namespace Surface.CutSystem

variable {X : Type*} [TopologicalSpace X] {g : ℕ} {s t : CutSystem X g}

/-- The curves of a family that differs from `c` in one place. -/
theorem range_eq_insert {ι α : Type*} {c d : ι → α} {i : ι} (hc : Injective c)
    (h : ∀ j, j ≠ i → c j = d j) : range d = insert (d i) (range c \ {c i}) := by
  refine Subset.antisymm ?_ (insert_subset (mem_range_self i) ?_)
  · rintro _ ⟨j, rfl⟩
    rcases eq_or_ne j i with rfl | hj
    · exact mem_insert _ _
    · exact Or.inr (h j hj ▸ ⟨mem_range_self j, fun e => hj (hc e)⟩)
  · rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact ⟨j, (h j fun e => hj (e ▸ rfl)).symm⟩

/-- The curves of a cut system have different classes. -/
theorem injective_of_curves_eq {f : Fin g → CurveClass X} (h : s.curves = range f) :
    Injective f := by
  have h1 := s.ncard_curves
  rw [h, ← image_univ] at h1
  exact injOn_univ.1 ((ncard_image_iff finite_univ).1 (h1.trans (by simp)))

/-- Two cut systems that differ by a simple move have curves of which two, one in each, cross once
and the others are common to both. -/
theorem IsSimpleMove.exists_curves (h : s.IsSimpleMove t) :
    ∃ (c d : Fin g → Set X) (hc : ∀ i, IsSimpleClosedCurve (c i))
      (hd : ∀ i, IsSimpleClosedCurve (d i)) (i : Fin g),
      Pairwise (Disjoint on c) ∧ IsConnected (⋃ i, c i)ᶜ ∧
        s.curves = range (fun i => CurveClass.mk (c i) (hc i)) ∧
      Pairwise (Disjoint on d) ∧ IsConnected (⋃ i, d i)ᶜ ∧
        t.curves = range (fun i => CurveClass.mk (d i) (hd i)) ∧
      CrossOnce (c i) (d i) ∧ ∀ j, j ≠ i → c j = d j := by
  obtain ⟨e⟩ := s.isOfType.nonempty_homeomorph_standardCollar
  obtain ⟨x₀⟩ := Canon.StandardSurface.nonempty_cutVertex g
  have : ConnectedSpace (Canon.StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface g))
  let o := (Canon.StandardCollar.surface g).orientation
  obtain ⟨x, y, ⟨i, ⟨ht, h1⟩, hxy⟩, hx, hy⟩ :=
    Canon.CutVertex.exists_isSimpleStep_of_adj o x₀ (h.map e.symm)
  have hcurves : ∀ {s : CutSystem X g} {x : Canon.CutVertex g _}, x.toCutSystem o = s.map e.symm →
      s.curves = range fun i => CurveClass.mk (e '' (x.curve i).range)
        ((x.curve i).isSimpleClosedCurve_range.image e.isEmbedding) := fun {s x} hx => by
    have h2 := congrArg (fun s => (s.map e).curves) hx
    simp only [← CutSystem.map_trans, e.symm_trans_self, CutSystem.map_refl] at h2
    rw [← h2]
    exact (range_comp _ _).symm
  have hconn : ∀ x : Canon.CutVertex g (Canon.StandardCollar.surface g).carrier,
      IsConnected (⋃ i, e '' (x.curve i).range)ᶜ := fun x => by
    rw [← image_iUnion, ← e.image_compl]
    exact x.isCutSystem.2.image _ e.continuous.continuousOn
  exact ⟨fun i => e '' (x.curve i).range, fun i => e '' (y.curve i).range,
    fun i => (x.curve i).isSimpleClosedCurve_range.image e.isEmbedding,
    fun i => (y.curve i).isSimpleClosedCurve_range.image e.isEmbedding, i,
    fun i j hij => (disjoint_image_iff e.injective).2 (x.isCutSystem.1 hij), hconn x, hcurves hx,
    fun i j hij => (disjoint_image_iff e.injective).2 (y.isCutSystem.1 hij), hconn y, hcurves hy,
    (Transversality.crossOnce_of_isTransverse o ht h1).image e.isOpenEmbedding,
    fun j hj => congrArg (e '' ·) (hxy j hj)⟩

/-- **A simple move replaces one curve of a cut system by a curve that crosses it once.**  Two cut
systems differ by a simple move if and only if they are the classes of disjoint simple closed curves
`c 1, …, c g` and of disjoint simple closed curves `d 1, …, d g` such that `c i` and `d i` cross
transversally in one point, for one `i`, and `c j = d j` for the other `j`. -/
theorem isSimpleMove_iff_exists_curves :
    s.IsSimpleMove t ↔ ∃ (c d : Fin g → Set X) (hc : ∀ i, IsSimpleClosedCurve (c i))
      (hd : ∀ i, IsSimpleClosedCurve (d i)) (i : Fin g),
      Pairwise (Disjoint on c) ∧ Pairwise (Disjoint on d) ∧
        CrossOnce (c i) (d i) ∧ (∀ j, j ≠ i → c j = d j) ∧
        s.curves = range (fun i => CurveClass.mk (c i) (hc i)) ∧
        t.curves = range fun i => CurveClass.mk (d i) (hd i) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨c, d, hc, hd, i, hcd, -, hs, hdd, -, ht, hx, he⟩ := h.exists_curves
    exact ⟨c, d, hc, hd, i, hcd, hdd, hx, he, hs, ht⟩
  · rintro ⟨c, d, hc, hd, i, -, -, hx, he, hs, ht⟩
    have hsi := injective_of_curves_eq hs
    have hf : ∀ j, j ≠ i → CurveClass.mk (c j) (hc j) = CurveClass.mk (d j) (hd j) :=
      fun j hj => by simp only [he j hj]
    obtain ⟨h1, h2⟩ := FurtherTheory.CurveSurgery.geometricIntersection_eq_one_of_crossOnce
      s.isOfType (hc i) (hd i) hx
    refine ⟨s.curves \ {CurveClass.mk (c i) (hc i)}, CurveClass.mk (c i) (hc i),
      CurveClass.mk (d i) (hd i), fun h => h.2 rfl, ?_, h2, ?_, ?_, h1⟩
    · rw [hs]
      rintro ⟨⟨j, hj⟩, hji⟩
      have hne : j ≠ i := fun e => hji (e ▸ hj.symm)
      exact hne (injective_of_curves_eq ht ((hf j hne).symm.trans hj))
    · rw [insert_sdiff_singleton, insert_eq_of_mem (hs ▸ mem_range_self i)]
    · rw [ht, hs, range_eq_insert hsi hf]

end Surface.CutSystem
