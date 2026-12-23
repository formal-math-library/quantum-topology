/-
Maps from the disjoint union to the model of a long neck near the split tuples.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Theta

/-!
# The split tuples of a long neck

A tuple of the surface and a point of the torus near the cross give a tuple of the model of a long
neck: glued to it where no point is in a small disc about the centre, and by some map where one
point is in the unit disc and the others are those of a given open set.  Here such a map at the
inner tuples is extended by gluing to all split tuples.

## Main definitions

* `FurtherTheory.FloerNaturality.IsTupleMap`: the properties of the map.

## Main results

* `FurtherTheory.FloerNaturality.exists_isTupleMap`: the extension.
* `FurtherTheory.FloerNaturality.IsTupleMap.torus_iff`: it takes the tori to the tori.
* `FurtherTheory.FloerNaturality.IsTupleMap.map_generator`: it takes generators to generators.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X] {d : ℕ}

/-- The properties of a map from the tuples of the surface and the points of the torus to the tuples
of the model of a long neck of size `l`, defined at the tuples without a point within `2 r` of the
centre, where it is gluing, and at the inner tuples of `O`. -/
structure IsTupleMap (c c₀ : BoundaryCoordinates X 1) (l r : ℝ) (β : ℂ → ℝ)
    (O : Set (SymmetricProductSpace X d))
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
      (SymmetricProductSpace (ModelSurface c) (d + 1))) : Prop where
  /-- Its domain: the outer tuples and the inner ones, with a point near the cross. -/
  source_eq : Θ.source = (fun p : SymmetricProductSpace X d × AngleTorus =>
    sumTuple p.1 p.2) '' ((outerTuples c₀ r ∪ innerTuples c₀ O) ×ˢ crossNbhd 1)
  /-- Its image. -/
  target_eq : Θ.target = (fun p : SymmetricProductSpace X d × AngleTorus =>
    gluePoint (oldMap c) (p.1, newMap c p.2)) '' (outerTuples c₀ r ×ˢ crossNbhd 1) ∪
      innerTargets c c₀ l β O
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source
  /-- So is its inverse. -/
  contMDiffOn_symm :
    ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ.symm Θ.target
  /-- On the outer tuples it is gluing. -/
  eq_glue : ∀ x ∈ outerTuples c₀ r, ∀ e ∈ crossNbhd 1,
    Θ (sumTuple x e) = gluePoint (oldMap c) (x, newMap c e)
  /-- It takes the inner tuples to inner tuples. -/
  mem_innerTargets : ∀ x ∈ innerTuples c₀ O, ∀ e ∈ crossNbhd 1,
    Θ (sumTuple x e) ∈ innerTargets c c₀ l β O
  /-- At the outer tuples it carries the path of the disjoint union to every path that is the
  product there. -/
  intertwines_outer : ∀ {J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y},
    IsThetaPath c c₀ r l β ∅ J J' →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x) →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ outerTuples c₀ r, ∀ e ∈ crossNbhd 1, ∀ v : Fin (d + 1) → ℂ,
      mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ (sumTuple x e)
          (sumPath J s (sumTuple x e) v) =
        J' s (Θ (sumTuple x e))
          (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ (sumTuple x e) v)

variable {c c₀ : BoundaryCoordinates X 1} {r l : ℝ} {β : ℂ → ℝ}
  {O : Set (SymmetricProductSpace X d)}

omit [RiemannSurface X] [Nonempty X] in
/-- An outer tuple has no point near the neck. -/
theorem four_mul_le_norm_of_mem_outerTuples (hc : IsShrunkCoordinate c c₀ l) (hlr : 4 * l ≤ r)
    (hr : 2 * r < 4) {x : SymmetricProductSpace X d} (hx : x ∈ outerTuples c₀ r) {a : X}
    (ha : a ∈ points x) (ha' : a ∈ (c₀.coord 0).source) : 4 * l ≤ ‖c₀.coord 0 a‖ := by
  linarith [(notMem_disc_iff hc.target₀ hr).1 (hx a ha) ha', hc.pos]

omit [Nonempty X] in
/-- The points of an outer tuple are old points of the model. -/
theorem mem_oldMap_source_of_mem_outerTuples (hc : IsShrunkCoordinate c c₀ l) (hlr : 4 * l ≤ r)
    (hr : 2 * r < 4) {x : SymmetricProductSpace X d} (hx : x ∈ outerTuples c₀ r) {a : X}
    (ha : a ∈ points x) : a ∈ (oldMap c).source :=
  hc.mem_oldMap_source fun h => by
    linarith [four_mul_le_norm_of_mem_outerTuples hc hlr hr hx ha h.1, h.2, hc.pos]

/-- **The extension by gluing.**  A map at the inner tuples onto those of the model that is gluing
where they are outer ones extends to all split tuples. -/
theorem exists_isTupleMap (hc : IsShrunkCoordinate c c₀ l) (hlr : 4 * l ≤ r) (hr : 2 * r < 4)
    (hl : 4 * l ≤ 1) {Θ₂ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
      (SymmetricProductSpace (ModelSurface c) (d + 1))}
    (hs₂ : Θ₂.source = (fun p : SymmetricProductSpace X d × AngleTorus => sumTuple p.1 p.2) ''
      (innerTuples c₀ O ×ˢ crossNbhd 1)) (ht₂ : Θ₂.target = innerTargets c c₀ l β O)
    (hv₂ : ∀ x ∈ innerTuples c₀ O, x ∈ outerTuples c₀ r → ∀ e ∈ crossNbhd 1,
      Θ₂ (sumTuple x e) = gluePoint (oldMap c) (x, newMap c e))
    (hsm₂ : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ₂ Θ₂.source)
    (hsm₂' : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ₂.symm Θ₂.target) :
    ∃ Θ, IsTupleMap c c₀ l r β O Θ ∧ EqOn Θ Θ₂ Θ₂.source := by
  classical
  obtain ⟨Θ₁, hs₁, ht₁, hv₁, hsm₁, hsm₁', hJ₁⟩ := hc.exists_outerMap (d := d) hlr hr
  have hold : ∀ x ∈ outerTuples (d := d) c₀ r, ∀ a ∈ points x, a ∈ (oldMap c).source :=
    fun x hx a ha => mem_oldMap_source_of_mem_outerTuples hc hlr hr hx ha
  have hne : ∀ e ∈ crossNbhd 1, e ∈ (newMap c).source := fun e he =>
    (mem_newMap_source_crossNbhd hc.target he).1
  have heq : ∀ y ∈ Θ₁.source, y ∈ Θ₂.source → Θ₁ y = Θ₂ y := by
    intro y hy hy'
    rw [hs₁] at hy
    rw [hs₂] at hy'
    obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
    obtain ⟨⟨x', e'⟩, ⟨hx', he'⟩, h⟩ := hy'
    obtain ⟨rfl, rfl⟩ := sumTuple_inj h
    exact (hv₁ _ hx _ he).trans (hv₂ _ hx' hx _ he).symm
  have himg : ∀ y ∈ Θ₁.target, y ∈ Θ₂.target → Θ₁.symm y ∈ Θ₂.source := by
    intro y hy hy'
    rw [ht₁] at hy
    rw [ht₂] at hy'
    obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
    obtain ⟨h2, ⟨x', hx', hxy⟩, -⟩ := hy'
    rw [hc.countP_innerSide_gluePoint hl (hold x hx) (hne e he)] at h2
    rw [hc.map_oldRetract_gluePoint hl (hold x hx) (hne e he)] at hxy
    have hcol : SymmetricProductSpace.map (collapseDisc c₀ 1) x = x' := by
      have := congrArg points hxy
      rw [points_appendPoint, points_appendPoint, Multiset.cons_inj_right] at this
      exact (SymmetricProductSpace.ext this).symm
    show Θ₁.symm (gluePoint (oldMap c) (x, newMap c e)) ∈ Θ₂.source
    rw [show gluePoint (oldMap c) (x, newMap c e) = Θ₁ (sumTuple x e) from (hv₁ x hx e he).symm,
      Θ₁.left_inv (hs₁ ▸ mem_image_of_mem _ (mk_mem_prod hx he)), hs₂]
    exact mem_image_of_mem _ (mk_mem_prod
      (show x ∈ innerTuples c₀ O from ⟨Nat.succ_injective h2, hcol ▸ hx'⟩) he)
  have : Nonempty (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)) :=
    ⟨SymmetricProductSpace.mk fun _ => Sum.inr torusCenter⟩
  obtain ⟨Θ, hsrc, htgt, hE₁, hE₂, hsm, hsm'⟩ :=
    Manifold.exists_openPartialHomeomorph_union Θ₁ Θ₂ hsm₁ hsm₁' hsm₂ hsm₂' heq himg
  refine ⟨Θ, ⟨?_, by rw [htgt, ht₁, ht₂], hsm, hsm', fun x hx e he => ?_, fun x hx e he => ?_,
    fun hJ' hJ s hs x hx e he v => ?_⟩, hE₂⟩
  · rw [hsrc, hs₁, hs₂, ← image_union, ← union_prod]
  · exact (hE₁ (hs₁ ▸ mem_image_of_mem _ (mk_mem_prod hx he))).trans (hv₁ x hx e he)
  · have hy : sumTuple x e ∈ Θ₂.source := by
      rw [hs₂]
      exact mem_image_of_mem _ (mk_mem_prod hx he)
    rw [hE₂ hy, ← ht₂]
    exact Θ₂.map_source hy
  · have hy : sumTuple x e ∈ Θ₁.source := hs₁ ▸ mem_image_of_mem _ (mk_mem_prod hx he)
    rw [(hE₁.eventuallyEq_of_mem (Θ₁.open_source.mem_nhds hy)).mfderiv_eq, hE₁ hy]
    exact hJ₁ β ∅ _ _ hJ' hJ s hs _ hy v

variable {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
  (SymmetricProductSpace (ModelSurface c) (d + 1))}

/-- The outer and the inner tuples with a point near the cross are in the domain. -/
theorem IsTupleMap.mem_source (h : IsTupleMap c c₀ l r β O Θ) {x : SymmetricProductSpace X d}
    (hx : x ∈ outerTuples c₀ r ∨ x ∈ innerTuples c₀ O) {e : AngleTorus} (he : e ∈ crossNbhd 1) :
    sumTuple x e ∈ Θ.source := by
  rw [h.source_eq]
  exact ⟨(x, e), ⟨hx, he⟩, rfl⟩

end Surface

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J} {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)} {l r : ℝ} {β : ℂ → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hs : IsShrunkCoordinate c S.coord l) (hlr : 4 * l ≤ r) (hr : 2 * r < 4) (hl : 4 * l ≤ 1)
  (h : IsTupleMap c S.coord l r β O Θ)
include hs hlr hr hl h

/-- **It takes the tori to the tori.** -/
theorem IsTupleMap.torus_iff {y : SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1)}
    (hy : y ∈ Θ.source) :
    (Θ y ∈ torus (range ∘ (modelDiagram D c hc hdis).lower) ↔
        y ∈ torus (sumCurves D D.lower torusLower)) ∧
      (Θ y ∈ torus (range ∘ (modelDiagram D c hc hdis).upper) ↔
        y ∈ torus (sumCurves D D.upper torusUpper)) := by
  classical
  rw [h.source_eq] at hy
  obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
  beta_reduce
  rcases hx with hx | hx
  · have hfar := fun a (ha : a ∈ points x) (ha' : a ∈ (S.coord.coord 0).source) =>
      four_mul_le_norm_of_mem_outerTuples hs hlr hr hx ha ha'
    rw [h.eq_glue x hx e he]
    exact ⟨gluePoint_mem_torus_model_lower_iff hs hfar he,
      gluePoint_mem_torus_model_upper_iff hs hfar he⟩
  · obtain ⟨b, hb, hbd⟩ : ∃ b ∈ points x,
        b ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 b‖ < 1 :=
      Multiset.countP_pos.1 (by rw [hx.1]; exact one_pos)
    obtain ⟨hl', hu'⟩ := notMem_torus_model_of_countP_eq_two (hdis := hdis) (hc := hc) hs hl
      (h.mem_innerTargets x hx e he).1
    obtain ⟨hl₀, hu₀⟩ := S.sumTuple_notMem_torus ⟨b, hb, hbd.1⟩ e
    exact ⟨iff_of_false hl' hl₀, iff_of_false hu' hu₀⟩

omit hlr hl in
/-- **It takes generators to the corresponding ones.** -/
theorem IsTupleMap.map_generator (x : D.Generator) :
    Θ (sumTuple x.1 (AngleTorus.mk 1 1)) = (modelGenerator hc hdis x).1 := by
  rw [coe_modelGenerator_oldMap]
  exact h.eq_glue _ (fun a ha => (notMem_disc_iff hs.target₀ hr).2
    fun h => absurd h (S.generator_notMem_source x a ha)) _ (mk_one_mem_crossNbhd one_pos)

end FurtherTheory.FloerNaturality

end
