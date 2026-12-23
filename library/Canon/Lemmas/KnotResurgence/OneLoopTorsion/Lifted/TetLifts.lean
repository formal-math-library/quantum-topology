/-
Lifts of the tetrahedra of a glued space to a convex covering space.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.Charts
import Canon.Lemmas.Triangulation.UniversalChains.Lifts

/-!
# Lifted tetrahedra

Let the glued space be a retract of a space covered by a convex set.  A tetrahedron and an element
of the fundamental group give a lift of the tetrahedron: over a point of it the end of the lift of
the class with that element as chart.  The lifts agree across the glued sides.

* `TuraevViro.GluedTetrahedra.exists_tetLifts`: the lifts.
-/

noncomputable section

open scoped unitInterval

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))

/-- The class of paths to a point of a tetrahedron with a given chart. -/
def chartClass (t : T.Tet) (g : FundamentalGroup M x₀) (x : truncatedTetrahedron (T.ideal t)) :
    Path.Homotopic.Quotient x₀ (T.tetMap t x) :=
  (FundamentalGroup.toPath g).trans ((γ t).trans (T.centreClass t x).symm)

/-- The chart of the class. -/
theorem chartLabel_chartClass (t : T.Tet) (g : FundamentalGroup M x₀)
    (x : truncatedTetrahedron (T.ideal t)) :
    T.chartLabel γ (T.chartClass γ t g x) t x rfl = g := by
  rw [chartClass, chartLabel_trans, chartLabel, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc _ (T.centreClass t x),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_symm]
  exact one_mul g

/-- The chart determines the class. -/
theorem eq_of_chartLabel_eq {y : M} {c d : Path.Homotopic.Quotient x₀ y} {t : T.Tet}
    {x : truncatedTetrahedron (T.ideal t)} {h : T.tetMap t x = y}
    (e : T.chartLabel γ c t x h = T.chartLabel γ d t x h) : c = d := by
  subst h
  simp only [chartLabel, Path.Homotopic.Quotient.cast_rfl_rfl] at e
  have e' := congrArg (fun a : FundamentalGroup M x₀ =>
    (FundamentalGroup.toPath a).trans ((γ t).trans (T.centreClass t x).symm)) e
  simp only [FundamentalGroup.toPath, FundamentalGroup.fromPath,
    Path.Homotopic.Quotient.trans_assoc] at e'
  simpa [← Path.Homotopic.Quotient.trans_assoc (γ t).symm,
    ← Path.Homotopic.Quotient.trans_assoc (T.centreClass t x)] using e'

variable {Y : Type*} [TopologicalSpace Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} (hC : Convex ℝ C) {p : C(C, Y)} (hp : IsCoveringMap p) (i : C(M, Y)) (r : C(Y, M))
  (hri : ∀ x, r (i x) = x) (c₀ : C) (hc₀ : p c₀ = i x₀)

include hp hri hc₀ hC in
/-- **Lifted tetrahedra.** -/
theorem exists_tetLifts (hf : (r.comp p) c₀ = x₀) :
    ∃ L : ∀ t, FundamentalGroup M x₀ → C(truncatedTetrahedron (T.ideal t), C),
      ∃ hL : ∀ t g x, T.tetMap t x = (r.comp p) (L t g x),
      (∀ t g x, T.chartLabel γ
        (TriangulationB.segmentClass (r.comp p) hC c₀ hf (L t g x)) t x (hL t g x) = g) ∧
      ∀ (f : T.Face) (g : FundamentalGroup M x₀)
        (a : truncatedTetrahedron (T.ideal (T.side (f, false)).1))
        (b : truncatedTetrahedron (T.ideal (T.side (f, true)).1)),
        (a : Fin 4 → ℝ) (T.side (f, false)).2 = 0 →
        (b : Fin 4 → ℝ) = (a : Fin 4 → ℝ) ∘ (T.perm f).symm →
          L _ (T.crossingLoop γ f * g) b = L _ g a := by
  have hsc : ∀ t, SimplyConnectedSpace (truncatedTetrahedron (T.ideal t)) := fun t =>
    TriangulationB.simplyConnectedSpace_of_convex (convex_truncatedTetrahedron _) (T.centrePoint t)
  have hlpc : ∀ t, LocallyPathConnectedSpace (truncatedTetrahedron (T.ideal t)) := fun t =>
    (convex_truncatedTetrahedron _).locallyPathConnectedSpace
  let q : ∀ t, FundamentalGroup M x₀ → p ⁻¹' {i (T.centre t)} := fun t g =>
    hp.monodromy (((FundamentalGroup.toPath g).trans (γ t)).map i) ⟨c₀, hc₀⟩
  choose L hL0 hLp using fun (t : T.Tet) (g : FundamentalGroup M x₀) =>
    (hp.existsUnique_continuousMap_lifts (i.comp (T.tetMap t)) (T.centrePoint t) (q t g).1
      (q t g).2).exists
  have hpL : ∀ t g x, p (L t g x) = i (T.tetMap t x) := fun t g x => congr_fun (hLp t g) x
  have hL : ∀ t g x, T.tetMap t x = (r.comp p) (L t g x) := fun t g x =>
    ((congrArg r (hpL t g x)).trans (hri _)).symm
  have hval : ∀ t g x, L t g x =
      (hp.monodromy ((T.chartClass γ t g x).map i) ⟨c₀, hc₀⟩).1 := by
    intro t g x
    let P := (TriangulationB.segmentPath (convex_truncatedTetrahedron _) x (T.centrePoint t)).symm
    have key : hp.monodromy ((T.centreClass t x).symm.map i) (q t g) = ⟨L t g x, hpL t g x⟩ := by
      refine hp.monodromy_eq_of_map_eq
        ((Path.Homotopic.Quotient.mk (P.map (L t g).continuous)).cast (hL0 t g).symm rfl) ?_
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => hpL t g (P s)))
    refine (congrArg Subtype.val key).symm.trans (congrArg Subtype.val ?_)
    simp only [q]
    rw [← hp.monodromy_trans_apply]
    congr 1
    rw [← Path.Homotopic.Quotient.map_trans, chartClass, Path.Homotopic.Quotient.trans_assoc]
  refine ⟨L, hL, fun t g x => ?_, fun f g a b ha hb => ?_⟩
  · have h1 : (r.comp p) (hp.monodromy ((T.chartClass γ t g x).map i) ⟨c₀, hc₀⟩).1 =
        T.tetMap t x := (congrArg r (hp.monodromy _ _).2).trans (hri _)
    have h2 := TriangulationB.segmentClass_monodromy hC hp i r hri c₀ hc₀ hf
      (T.chartClass γ t g x) h1
    generalize hc : (hp.monodromy ((T.chartClass γ t g x).map i) ⟨c₀, hc₀⟩).1 = c at h1 h2
    obtain rfl : c = L t g x := hc.symm.trans (hval t g x).symm
    rw [h2]
    refine Eq.trans ?_ (T.chartLabel_chartClass γ t g x)
    unfold chartLabel
    simp
  · have hy : T.tetMap (T.side (f, false)).1 a = T.tetMap (T.side (f, true)).1 b :=
      T.tetMap_eq_of_glueStep (p := ⟨_, a⟩) (q := ⟨_, b⟩) ⟨f, rfl, ha, rfl, hb⟩
    have hclass : T.chartClass γ _ (T.crossingLoop γ f * g) b =
        (T.chartClass γ _ g a).cast rfl hy.symm := by
      refine T.eq_of_chartLabel_eq γ (h := rfl) ((T.chartLabel_chartClass γ _ _ b).trans ?_)
      rw [T.chartLabel_glue γ _ f a b ha hb hy rfl]
      congr 1
      refine (T.chartLabel_chartClass γ _ g a).symm.trans ?_
      unfold chartLabel
      simp
    rw [hval, hval, hclass]
    have hcast : ∀ {y y' : M} (e : y = y') (G : Path.Homotopic.Quotient x₀ y),
        (hp.monodromy ((G.cast rfl e.symm).map i) ⟨c₀, hc₀⟩).1 =
          (hp.monodromy (G.map i) ⟨c₀, hc₀⟩).1 := by
      rintro y _ rfl G
      simp
    exact hcast hy _

end TuraevViro.GluedTetrahedra

end
