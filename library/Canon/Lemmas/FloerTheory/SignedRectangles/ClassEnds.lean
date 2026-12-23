/-
The signs of the configurations that splice to one class of rectangles add up to zero.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.EndSets
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity

/-!
# The signed ends of a class of rectangles

A class of rectangles of index zero in a multi-diagram ends at six kinds of configurations: discs of
index one at the four vertices of rectangles of index minus one and the two kinds of pairs of
triangles.  When coordinates orient the space and each configuration forms an end directed by its
sign, the six sums of signs add up to zero (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 8.16, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.FirstEnds`, `SecondEnds`, `ThirdEnds`, `LastEnds`, `UpperEnds`,
  `LowerEnds`: the six kinds of configurations of a class.

## Main results

* `FloerTheory.SignedRectangles.sum_sign_class_ends_eq_zero`: the six sums add up to zero.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis
open scoped Manifold

noncomputable section

namespace FloerTheory.SignedRectangles

open GLUB (stripPointIn)

variable {n : ℕ} (D : MultiDiagram n) {i j l o : Fin n} (S : D.EndSelection i j l o)
  (J : Fin n → Fin n → D.PathOn)
  (Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
  {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
  (k : D.RectClass x y z v)

/-- The rectangles with a disc at the first vertex that splice to the class. -/
abbrev FirstEnds : Type :=
  {t : Σ x' : D.Generator i j,
    D.SelectedDiscs S.disc₁ (J i j) x x' × D.SelectedRectangles S.rect Jr x' y z v //
    spliceRectangleFirst t.2.1.1.1 t.2.2.1.1 = k}

/-- The rectangles with a disc at the second vertex that splice to the class. -/
abbrev SecondEnds : Type :=
  {t : Σ y' : D.Generator j l,
    D.SelectedDiscs S.disc₂ (J j l) y y' × D.SelectedRectangles S.rect Jr x y' z v //
    spliceRectangleSecond t.2.1.1.1 t.2.2.1.1 = k}

/-- The rectangles with a disc at the third vertex that splice to the class. -/
abbrev ThirdEnds : Type :=
  {t : Σ z' : D.Generator l o,
    D.SelectedDiscs S.disc₃ (J l o) z z' × D.SelectedRectangles S.rect Jr x y z' v //
    spliceRectangleThird t.2.1.1.1 t.2.2.1.1 = k}

/-- The rectangles with a disc at the last vertex that splice to the class. -/
abbrev LastEnds : Type :=
  {t : Σ v' : D.Generator i o,
    D.SelectedRectangles S.rect Jr x y z v' × D.SelectedDiscs S.disc₄ (J i o) v' v //
    spliceRectangleLast t.2.1.1.1 t.2.2.1.1 = k}

variable (K₁ K₂ K₃ K₄ : D.FamilyOn)

/-- The pairs of triangles of the first kind that splice to the class. -/
abbrev UpperEnds : Type :=
  {t : Σ p : D.Generator i l,
    D.SelectedTriangles S.upper₁ K₁ x y p × D.SelectedTriangles S.upper₂ K₂ p z v //
    spliceFirstPair t.2.1.1.1 t.2.2.1.1 = k}

/-- The pairs of triangles of the second kind that splice to the class. -/
abbrev LowerEnds : Type :=
  {t : Σ p : D.Generator j o,
    D.SelectedTriangles S.lower₁ K₃ y z p × D.SelectedTriangles S.lower₂ K₄ x p v //
    spliceSecondPair t.2.1.1.1 t.2.2.1.1 = k}

variable {D S J Jr k K₁ K₂ K₃ K₄}

/-- A map that is not constant is not constant after a half turn. -/
theorem exists_halfTurn_ne {X : Type*} [TopologicalSpace X]
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (h : ∃ p q, u p ≠ u q) :
    ∃ p q, Duality.halfTurn u p ≠ Duality.halfTurn u q := by
  obtain ⟨p, q, hne⟩ := h
  refine ⟨Duality.negDisk p, Duality.negDisk q, fun e => hne ?_⟩
  rw [← Duality.halfTurn_halfTurn u]
  exact e

/-- The values of a rectangle of the space at its vertices. -/
theorem apply_vertex_of_mem {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} {R : D.RectClass x y z v}
    {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : q ∈ rectangleModuli Jr R) (m : Fin 4) :
    q.2 (rectangleVertex q.1 m) = ![x.1, y.1, z.1, v.1] m :=
  apply_rectangleVertex hq.2.1 m

/-- A map of the disc is not constant on a reading whose two vertices have different values. -/
theorem exists_rectangleReading_ne {X : Type*} [MetricSpace X]
    {U : C(Metric.closedBall (0 : ℂ) 1, X)} {h : ℝ} (hh : 0 < h) {m : Fin 4}
    (hne : U (rectangleVertex h m) ≠ U (rectangleVertex h (m + 1))) :
    ∃ s t, U (rectangleReading m h s t) ≠ U (rectangleVertex h (m + 1)) := by
  refine GLUB.exists_stripCurve_ne (e := id) Function.injective_id (u := U.comp (vertexTurn m h))
    ⟨vertexPoint 0, vertexPoint 2, ?_⟩ _
  simpa only [ContinuousMap.comp_apply,
    vertexTurn_I m hh (ζ := vertexPoint 0) (by simp [vertexPoint]),
    vertexTurn_negI m hh (ζ := vertexPoint 2) (by simp [vertexPoint])] using hne

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} {he : IsEmbedding e}

/-- **The signs of the configurations of a class add up to zero.**  If the rectangles of the class
`k` have ends for a selection, coordinates orient them, and every configuration forms an end
directed by its sign, whichever disc represents its orbit, the six sums of signs add up to zero. -/
theorem sum_sign_class_ends_eq_zero (hij : i < j) (hjl : j < l) (hlo : l < o)
    (h : D.HasEndsOver he S J Jr K₁ K₂ K₃ K₄ k)
    [Finite (UpperEnds D S k K₁ K₂)] [Finite (LowerEnds D S k K₃ K₄)]
    [Finite (FirstEnds D S J Jr k)] [Finite (SecondEnds D S J Jr k)]
    [Finite (ThirdEnds D S J Jr k)] [Finite (LastEnds D S J Jr k)]
    {C : Set (Set ↥(rectangleModuli Jr k) × (↥(rectangleModuli Jr k) → ℝ))}
    (hC : GLUB.IsOrientingFamily C) {τ : UpperEnds D S k K₁ K₂ → ℤ}
    {τ' : LowerEnds D S k K₃ K₄ → ℤ} {σ₀ : FirstEnds D S J Jr k → ℤ}
    {σ₁ : SecondEnds D S J Jr k → ℤ} {σ₂ : ThirdEnds D S J Jr k → ℤ}
    {σ₃ : LastEnds D S J Jr k → ℤ}
    (hupper : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t, IsSignedEnd C (neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1)
        t.1.2.1.2.1 t.1.2.2.2.1) (τ t))
    (hlower : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t, IsSignedEnd C (lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) t.1.2.1.2.1 (turnedUpperTriangle t.1.2.2.2.1)) (τ' t))
    (hfirst : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t, ∀ u ∈ t.1.2.1.2.1, IsSignedEnd C (vertexEndSet
        (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 0 t.1.2.2.2.1.1 t.1.2.2.2.1.2
        (Duality.halfTurn u)) (σ₀ t))
    (hsecond : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t, ∀ u ∈ t.1.2.1.2.1, IsSignedEnd C (vertexEndSet
        (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 1 t.1.2.2.2.1.1 t.1.2.2.2.1.2
        (Duality.halfTurn u)) (σ₁ t))
    (hthird : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t, ∀ u ∈ t.1.2.1.2.1, IsSignedEnd C (vertexEndSet
        (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 2 t.1.2.2.2.1.1 t.1.2.2.2.1.2
        (Duality.halfTurn u)) (σ₂ t))
    (hlast : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t, ∀ u ∈ t.1.2.2.2.1, IsSignedEnd C (vertexEndSet
        (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 3 t.1.2.1.2.1.1 t.1.2.1.2.1.2
        u) (σ₃ t)) :
    ∑ᶠ t, τ t + ∑ᶠ t, τ' t + ∑ᶠ t, σ₀ t + ∑ᶠ t, σ₁ t + ∑ᶠ t, σ₂ t + ∑ᶠ t, σ₃ t = 0 := by
  classical
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hil : i < l := hij.trans hjl
  have hio : i < o := hil.trans hlo
  have hjo : j < o := hjl.trans hlo
  choose u₀ hu₀ hO₀ using fun t : FirstEnds D S J Jr k => t.1.2.1.2.2
  choose u₁ hu₁ hO₁ using fun t : SecondEnds D S J Jr k => t.1.2.1.2.2
  choose u₂ hu₂ hO₂ using fun t : ThirdEnds D S J Jr k => t.1.2.1.2.2
  choose u₃ hu₃ hO₃ using fun t : LastEnds D S J Jr k => t.1.2.2.2.2
  let ι := ((FirstEnds D S J Jr k ⊕ SecondEnds D S J Jr k) ⊕ ThirdEnds D S J Jr k) ⊕
    LastEnds D S J Jr k
  let m : ι → Fin 4 :=
    Sum.elim (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 2) fun _ => 3
  let rect : ι → ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (Sum.elim (fun t => t.1.2.2.2.1) fun t => t.1.2.2.2.1) fun t => t.1.2.2.2.1)
      fun t => t.1.2.1.2.1
  let disc : ι → C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (Sum.elim (fun t => Duality.halfTurn (u₀ t))
      fun t => Duality.halfTurn (u₁ t)) fun t => Duality.halfTurn (u₂ t)) fun t => u₃ t
  -- the rectangle and the disc of a configuration at their vertices
  have data : ∀ c : ι, 0 < (rect c).1 ∧
      disc c (vertexPoint 2) = (rect c).2 (rectangleVertex (rect c).1 (m c)) ∧
      (rect c).2 (rectangleVertex (rect c).1 (m c + 1)) = ![y.1, z.1, v.1, x.1] (m c) ∧
      disc c (vertexPoint 0) = ![x.1, y.1, z.1, v.1] (m c) ∧
      (rect c).2 (rectangleVertex (rect c).1 (m c)) ≠ ![y.1, z.1, v.1, x.1] (m c) ∧
      ∃ p q, disc c p ≠ disc c q := by
    rintro (((t | t) | t) | t)
    · have hW := Duality.isWhitneyDisk_halfTurn (hu₀ t).2.1
      have hq := apply_vertex_of_mem t.1.2.2.2.2
      refine ⟨t.1.2.2.2.2.1, (hW.1 _ rfl).trans (hq 0).symm, hq 1, hW.2.1 _ rfl, ?_,
        exists_halfTurn_ne (D.exists_ne_of_index_one hij.ne (S.index₁ _ _ _ t.1.2.1.1.2) (hu₀ t))⟩
      exact (hq 0).trans_ne fun e => D.notMem_torus_of_mem hij.ne hjl.ne hil.ne t.1.1.2.1 t.1.1.2.2
        (show t.1.1.1 ∈ torus (range ∘ D.curve l) by
          rw [show t.1.1.1 = y.1 from e]; exact y.2.2)
    · have hW := Duality.isWhitneyDisk_halfTurn (hu₁ t).2.1
      have hq := apply_vertex_of_mem t.1.2.2.2.2
      refine ⟨t.1.2.2.2.2.1, (hW.1 _ rfl).trans (hq 1).symm, hq 2, hW.2.1 _ rfl, ?_,
        exists_halfTurn_ne (D.exists_ne_of_index_one hjl.ne (S.index₂ _ _ _ t.1.2.1.1.2) (hu₁ t))⟩
      exact (hq 1).trans_ne fun e => D.notMem_torus_of_mem hjl.ne hlo.ne hjo.ne t.1.1.2.1 t.1.1.2.2
        (show t.1.1.1 ∈ torus (range ∘ D.curve o) by
          rw [show t.1.1.1 = z.1 from e]; exact z.2.2)
    · have hW := Duality.isWhitneyDisk_halfTurn (hu₂ t).2.1
      have hq := apply_vertex_of_mem t.1.2.2.2.2
      refine ⟨t.1.2.2.2.2.1, (hW.1 _ rfl).trans (hq 2).symm, hq 3, hW.2.1 _ rfl, ?_,
        exists_halfTurn_ne (D.exists_ne_of_index_one hlo.ne (S.index₃ _ _ _ t.1.2.1.1.2) (hu₂ t))⟩
      exact (hq 2).trans_ne fun e => D.notMem_torus_of_mem hlo.ne hio.ne' hil.ne' t.1.1.2.1
        t.1.1.2.2 (show t.1.1.1 ∈ torus (range ∘ D.curve i) by
          rw [show t.1.1.1 = v.1 from e]; exact v.2.1)
    · have hW := (hu₃ t).2.1
      have hq := apply_vertex_of_mem t.1.2.1.2.2
      refine ⟨t.1.2.1.2.2.1, (hW.1 _ rfl).trans (hq 3).symm, hq 0, hW.2.1 _ rfl, ?_,
        D.exists_ne_of_index_one hio.ne (S.index₄ _ _ _ t.1.2.2.1.2) (hu₃ t)⟩
      exact (hq 3).trans_ne fun e => D.notMem_torus_of_mem hij.ne hjo.ne hio.ne x.2.1 x.2.2
        (show x.1 ∈ torus (range ∘ D.curve o) from (show t.1.1.1 = x.1 from e) ▸ t.1.1.2.2)
  have hinj : ∀ c c', m c = m c' → (rect c).1 = (rect c').1 → (rect c).2 = (rect c').2 →
      (∃ r : ℝ, ∀ s t, disc c (stripPointIn s t) = disc c' (stripPointIn s (t - r))) → c = c' := by
    rintro (((t | t) | t) | t) (((t' | t') | t') | t') hm h₁ h₂ ⟨r, hr⟩ <;>
      first
        | (exfalso; revert hm; simp [m]; done)
        | skip
    · refine congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Subtype.ext ?_)
      exact sigma_prod_ext (D.discPoints_ext_of_start (p := ⟨t'.1.1, t'.1.2.1⟩)
          (p' := ⟨t.1.1, t.1.2.1⟩) (hu₀ t') (hO₀ t') (hu₀ t) (hO₀ t)
          (isTranslate_of_halfTurn hr)).symm
        (Sigma.mk.inj (D.rectanglePoints_injective S.rect Jr (a₁ := ⟨⟨t.1.1, y, z, v⟩, t.1.2.2⟩)
          (a₂ := ⟨⟨t'.1.1, y, z, v⟩, t'.1.2.2⟩) (Prod.ext h₁ h₂))).2
    · refine congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Subtype.ext ?_)
      exact sigma_prod_ext (D.discPoints_ext_of_start (p := ⟨t'.1.1, t'.1.2.1⟩)
          (p' := ⟨t.1.1, t.1.2.1⟩) (hu₁ t') (hO₁ t') (hu₁ t) (hO₁ t)
          (isTranslate_of_halfTurn hr)).symm
        (Sigma.mk.inj (D.rectanglePoints_injective S.rect Jr (a₁ := ⟨⟨x, t.1.1, z, v⟩, t.1.2.2⟩)
          (a₂ := ⟨⟨x, t'.1.1, z, v⟩, t'.1.2.2⟩) (Prod.ext h₁ h₂))).2
    · refine congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext ?_)
      exact sigma_prod_ext (D.discPoints_ext_of_start (p := ⟨t'.1.1, t'.1.2.1⟩)
          (p' := ⟨t.1.1, t.1.2.1⟩) (hu₂ t') (hO₂ t') (hu₂ t) (hO₂ t)
          (isTranslate_of_halfTurn hr)).symm
        (Sigma.mk.inj (D.rectanglePoints_injective S.rect Jr (a₁ := ⟨⟨x, y, t.1.1, v⟩, t.1.2.2⟩)
          (a₂ := ⟨⟨x, y, t'.1.1, v⟩, t'.1.2.2⟩) (Prod.ext h₁ h₂))).2
    · refine congrArg Sum.inr (Subtype.ext ?_)
      have hp := D.discPoints_ext_of_end (p := ⟨t'.1.1, t'.1.2.2⟩) (p' := ⟨t.1.1, t.1.2.2⟩)
        (hu₃ t') (hO₃ t') (hu₃ t) (hO₃ t) (isTranslate_of_readings hr)
      have hq := (Sigma.mk.inj (D.rectanglePoints_injective S.rect Jr
        (a₁ := ⟨⟨x, y, z, t.1.1⟩, t.1.2.1⟩) (a₂ := ⟨⟨x, y, z, t'.1.1⟩, t'.1.2.1⟩)
        (Prod.ext h₁ h₂))).2
      exact sigma_prod_ext (Sigma.ext (congrArg Sigma.fst hp.symm :) hq)
        (Sigma.mk.inj hp.symm).2
  have hV : Function.Injective fun q : UpperEnds D S k K₁ K₂ => (q.1.2.1.2.1, q.1.2.2.2.1) := by
    rintro ⟨⟨p, T, T'⟩, hk⟩ ⟨⟨p', V, V'⟩, hk'⟩ h
    cases D.trianglePoints_injective S.upper₁ K₁ (a₁ := ⟨⟨x, y, p⟩, T⟩) (a₂ := ⟨⟨x, y, p'⟩, V⟩)
      (congrArg Prod.fst h)
    cases D.trianglePoints_injective S.upper₂ K₂ (a₁ := ⟨⟨p, z, v⟩, T'⟩) (a₂ := ⟨⟨p, z, v⟩, V'⟩)
      (congrArg Prod.snd h)
    rfl
  have hW : Function.Injective fun q : LowerEnds D S k K₃ K₄ =>
      (q.1.2.1.2.1, turnedUpperTriangle q.1.2.2.2.1) := by
    rintro ⟨⟨p, T, T'⟩, hk⟩ ⟨⟨p', V, V'⟩, hk'⟩ h
    cases D.trianglePoints_injective S.lower₁ K₃ (a₁ := ⟨⟨y, z, p⟩, T⟩) (a₂ := ⟨⟨y, z, p'⟩, V⟩)
      (congrArg Prod.fst h)
    cases D.trianglePoints_injective S.lower₂ K₄ (a₁ := ⟨⟨x, p, v⟩, T'⟩) (a₂ := ⟨⟨x, p, v⟩, V'⟩)
      (injective_turnedUpperTriangle (congrArg Prod.snd h))
    rfl
  have hrefl : ∀ {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {u},
      O = {w | IsTranslate u w} → u ∈ O := fun hO => hO ▸ IsTranslate.refl _
  let σ : ι → ℤ := Sum.elim (Sum.elim (Sum.elim σ₀ σ₁) σ₂) σ₃
  have key := sum_sign_rectangle_ends_eq_zero (A := ↥(rectangleModuli Jr k))
    (ev := fun a => a.1.2) (ℓ := fun a => a.1.1) h.chart height_pos_of_mem hC
    (ι := ι) (m := m) (h₀ := fun c => (rect c).1) (fun c => (data c).1)
    (U := fun c => (rect c).2) (D := disc) (fun c => (data c).2.1)
    (fun c c' hm => (data c).2.2.1.trans (hm ▸ (data c').2.2.1.symm))
    (fun c c' hm => (data c).2.2.2.1.trans (hm ▸ (data c').2.2.2.1.symm))
    (fun c => exists_rectangleReading_ne (data c).1 ((data c).2.2.1 ▸ (data c).2.2.2.2.1))
    (fun c => (data c).2.2.2.2.2) hinj hV hW (σ := σ) ?_ hupper hlower fun w => ?_
  · have := Fintype.ofFinite (UpperEnds D S k K₁ K₂)
    have := Fintype.ofFinite (LowerEnds D S k K₃ K₄)
    have := Fintype.ofFinite (FirstEnds D S J Jr k)
    have := Fintype.ofFinite (SecondEnds D S J Jr k)
    have := Fintype.ofFinite (ThirdEnds D S J Jr k)
    have := Fintype.ofFinite (LastEnds D S J Jr k)
    simp only [ι, σ, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr] at key ⊢
    linarith
  · rintro (((t | t) | t) | t)
    exacts [hfirst t _ (hrefl (hO₀ t)), hsecond t _ (hrefl (hO₁ t)),
      hthird t _ (hrefl (hO₂ t)), hlast t _ (hrefl (hO₃ t))]
  rcases h.breaking w with hl | ⟨s, hs, hb⟩
  · exact Or.inl hl
  -- a subsequence near a translate of a chosen disc is near the chosen configuration
  have near : ∀ (c : ι) {D' : C(Metric.closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d)} {r : ℝ},
      (∀ a b, D' (stripPointIn a b) = disc c (stripPointIn a (b + r))) →
      (∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) (m c) (rect c).1 (rect c).2 D' ε) →
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) (m c) (rect c).1 (rect c).2 (disc c) ε := fun c _ r hD' he' ε hε => by
    obtain ⟨ε', hε', hsub⟩ :=
      exists_vertexEndSet_subset_of_shift (data c).1 (data c).2.1 hD' hε
    exact (he' ε' hε').mono fun N hN => hsub hN
  have hhalf : ∀ {u' u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      IsTranslate u' u → ∃ r : ℝ, ∀ a b, Duality.halfTurn u (stripPointIn a b) =
        Duality.halfTurn u' (stripPointIn a (b + r)) := fun h => by
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq h
    exact ⟨-τ, fun a b => (halfTurn_translate_stripPointIn τ _ a b).trans (by rw [sub_eq_add_neg])⟩
  right
  rcases hb with ⟨x', φ, R, hw, hR, hk, u, hu, q, hq, hev⟩ |
      ⟨y', φ, R, hw, hR, hk, u, hu, q, hq, hev⟩ |
      ⟨z', φ, R, hw, hR, hk, u, hu, q, hq, hev⟩ |
      ⟨v', φ, R, hw, hR, hk, u, hu, q, hq, hev⟩ |
      ⟨p, ψ, ψ', hw, hw', hk, U, hU, U', hU', hev⟩ |
      ⟨p, ψ, ψ', hw, hw', hk, U, hU, U', hU', hev⟩
  · let t : FirstEnds D S J Jr k := ⟨⟨x', ⟨⟨φ, hw⟩, ⟨_, u, hu, rfl⟩⟩, ⟨⟨R, hR⟩, ⟨q, hq⟩⟩⟩, hk⟩
    obtain ⟨r, hr⟩ := hhalf ((Set.ext_iff.1 (hO₀ t) u).1 (IsTranslate.refl u))
    exact Or.inl ⟨.inl (.inl (.inl t)), s, hs, near (.inl (.inl (.inl t))) hr hev⟩
  · let t : SecondEnds D S J Jr k := ⟨⟨y', ⟨⟨φ, hw⟩, ⟨_, u, hu, rfl⟩⟩, ⟨⟨R, hR⟩, ⟨q, hq⟩⟩⟩, hk⟩
    obtain ⟨r, hr⟩ := hhalf ((Set.ext_iff.1 (hO₁ t) u).1 (IsTranslate.refl u))
    exact Or.inl ⟨.inl (.inl (.inr t)), s, hs, near (.inl (.inl (.inr t))) hr hev⟩
  · let t : ThirdEnds D S J Jr k := ⟨⟨z', ⟨⟨φ, hw⟩, ⟨_, u, hu, rfl⟩⟩, ⟨⟨R, hR⟩, ⟨q, hq⟩⟩⟩, hk⟩
    obtain ⟨r, hr⟩ := hhalf ((Set.ext_iff.1 (hO₂ t) u).1 (IsTranslate.refl u))
    exact Or.inl ⟨.inl (.inr t), s, hs, near (.inl (.inr t)) hr hev⟩
  · let t : LastEnds D S J Jr k := ⟨⟨v', ⟨⟨R, hR⟩, ⟨q, hq⟩⟩, ⟨⟨φ, hw⟩, ⟨_, u, hu, rfl⟩⟩⟩, hk⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show IsTranslate (u₃ t) u from (Set.ext_iff.1 (hO₃ t) u).1 (IsTranslate.refl u))
    exact Or.inl ⟨.inr t, s, hs, near (.inr t) (r := τ)
      (fun a b => (congrArg (fun U => U (stripPointIn a b)) hτ.symm).trans
        (GLUB.translate_stripPointIn τ _ a b)) hev⟩
  · exact Or.inr (Or.inl ⟨⟨⟨p, ⟨⟨ψ, hw⟩, U, hU⟩, ⟨⟨ψ', hw'⟩, U', hU'⟩⟩, hk⟩, s, hs, hev⟩)
  · exact Or.inr (Or.inr ⟨⟨⟨p, ⟨⟨ψ, hw⟩, U, hU⟩, ⟨⟨ψ', hw'⟩, U', hU'⟩⟩, hk⟩, s, hs, hev⟩)

end FloerTheory.SignedRectangles

end
