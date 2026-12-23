/-
Paths of embedding families of thickened surfaces and the isotopies of pushed links they give.
-/
import Canon.Lemmas.Homfly.SkeinPush

/-!
# Isotopies from paths of embeddings

A smooth path of embedding families moves the union of the images of fixed framed links by an
isotopy, so the two ends of the path give the same class.  Framed links with the same framed
points have the same class, so unions may be compared through their sets of framed points.

## Main results

* `Homfly.IsSurfaceTangle.mk_eq_of_points_eq`: the class depends on the framed points only.
* `Homfly.IsEmbeddingPath.mk_eq`: the two ends of a path of embedding families.
* `Homfly.pushPoints_comp`: the image under a composition.
-/

noncomputable section

namespace Homfly

open Set Function
open scoped ContDiff

/-- Framed points are moved by a composition in two steps. -/
theorem pushPoints_comp {g h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (h q.1)) (hh : DifferentiableAt ℝ h q.1) :
    pushPoints (g ∘ h) q = pushPoints g (pushPoints h q) := by
  simp [pushPoints, fderiv_comp q.1 hg hh]

/-- Maps that agree on an open set move the framed points over it alike. -/
theorem pushPoints_congr {g h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (e : EqOn g h U)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q.1 ∈ U) : pushPoints g q = pushPoints h q := by
  have he : g =ᶠ[nhds q.1] h := e.eventuallyEq_of_mem (hU.mem_nhds hq)
  simp [pushPoints, he.fderiv_eq, he.eq_of_nhds]

/-- Pushing points by the identity changes nothing. -/
@[simp]
theorem pushPoints_id :
    pushPoints (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = id := by
  funext q
  simp [pushPoints]

/-- Tangles of a surface with the same framed points are isotopic, by the constant family. -/
theorem IsSurfaceTangle.mk_eq_of_points_eq {F Qin Qout : Set ℂ}
    (L L' : {L // IsSurfaceTangle F Qin Qout L}) (h : L.1.points = L'.1.points) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) L = Quot.mk _ L' := by
  obtain ⟨⟨m, n, A, C⟩, hL⟩ := L
  exact Quot.sound ⟨m, n, fun _ i => (A i).1, fun _ i => (A i).2, fun _ j => (C j).1,
    fun _ j => (C j).2,
    fun i => ⟨(hL.1 i).1.comp contDiff_snd, (hL.1 i).2.1.comp contDiff_snd⟩,
    fun j => ⟨(hL.2.1 j).1.comp contDiff_snd, (hL.2.1 j).2.1.comp contDiff_snd⟩,
    fun _ _ => hL, rfl, h⟩

/-- The maps `H i u` form, for every `u` in the unit interval, an embedding family, and depend
smoothly on the point and on `u`. -/
structure IsEmbeddingPath (F F' : Set ℂ) {k : ℕ}
    (H : Fin k → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- each path is smooth -/
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => H i p.1 p.2)
    (univ ×ˢ thickening F)
  /-- at each time there is an embedding family -/
  isEmbeddingFamily : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbeddingFamily (fun _ => F) F' fun i => H i u

namespace IsEmbeddingPath

variable {F F' : Set ℂ} {k : ℕ}
  {H : Fin k → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A curve moved by the path, and a field carried by its differential, are smooth in the time and
the parameter. -/
theorem contDiff_comp (hH : IsEmbeddingPath F F' H) (i : Fin k) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {c f : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (hf : ContDiff ℝ ∞ f) (hm : ∀ t, c t ∈ thickening F) :
    (ContDiff ℝ ∞ fun p : ℝ × ℝ => H i (σ p.1) (c p.2)) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ (H i (σ p.1)) (c p.2) (f p.2) := by
  have ho : IsOpen (univ ×ˢ thickening F : Set (ℝ × EuclideanSpace ℝ (Fin 3))) :=
    isOpen_univ.prod (isOpen_thickening _)
  have harg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, c p.2) :=
    (hσ.comp contDiff_fst).prodMk (hc.comp contDiff_snd)
  refine ⟨(hH.smooth i).comp_contDiff harg fun p => ⟨mem_univ _, hm p.2⟩, ?_⟩
  have h1 := ((hH.smooth i).fderiv_of_isOpen ho (m := ∞) le_rfl).comp_contDiff harg
    fun p => ⟨mem_univ _, hm p.2⟩
  convert h1.clm_apply ((contDiff_const (c := (0 : ℝ))).prodMk (hf.comp contDiff_snd)) using 1
  funext p
  have h2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => H i q.1 q.2)
      (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => H i q.1 q.2) (σ p.1, c p.2))
      (σ p.1, c p.2) :=
    (((hH.smooth i).contDiffAt (ho.mem_nhds ⟨mem_univ _, hm p.2⟩)).differentiableAt
      (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (H i (σ p.1)) _ (c p.2) :=
    h2.comp (c p.2) ((hasFDerivAt_const (σ p.1) (c p.2)).prodMk (hasFDerivAt_id (c p.2)))
  rw [h3.fderiv]
  rfl

/-- **Moving by a path.**  Two links made of the images of the same links under the two ends of a
path of embedding families are isotopic. -/
theorem mk_eq (hH : IsEmbeddingPath F F' H) (D : Fin k → ClosedLink F) (L L' : ClosedLink F')
    (hL : L.1.points = ⋃ i, pushPoints (H i 0) '' (D i).1.points)
    (hL' : L'.1.points = ⋃ i, pushPoints (H i 1) '' (D i).1.points) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F' ∅ ∅)) L = Quot.mk _ L' := by
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let Z : ℝ → FramedCurves := fun u =>
    pushUnion (fun i => H i (Real.smoothTransition u)) fun i => (D i).1
  have hpts : ∀ u, (Z u).points =
      ⋃ i, pushPoints (H i (Real.smoothTransition u)) '' (D i).1.points := fun u =>
    (hH.isEmbeddingFamily _ (hσ u)).points_pushUnion fun i => (D i).2
  apply Quot.sound
  refine ⟨0, ∑ i, (D i).1.2.1, fun _ l => l.elim0, fun _ l => l.elim0,
    fun u j => ((Z u).2.2.2 j).1, fun u j => ((Z u).2.2.2 j).2, fun l => l.elim0, fun j => ?_,
    fun u _ => ?_, ?_, ?_⟩
  · exact hH.contDiff_comp _ Real.smoothTransition.contDiff ((D _).2.2.1 _).1 ((D _).2.2.1 _).2.1
      ((D _).2.2.2.2.2.2.2.1 _)
  · convert (hH.isEmbeddingFamily _ (hσ u)).isSurfaceTangle_pushUnion fun i => (D i).2 using 1
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    exact Prod.ext (funext fun l => l.elim0) rfl
  all_goals
    rw [IsEmbeddingFamily.points_congr_arcs _ Fin.elim0]
    refine (hpts _).trans ?_
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, hL, hL']

end IsEmbeddingPath

end Homfly
