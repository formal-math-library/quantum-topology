/-
Lemmas only: the generators of one class across a small finger.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Generators
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.GuardLoops
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.SpinShift
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.StepClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.StageSteps

/-!
# Partners of the generators of one class

Across a finger with small regions at the top of its waves and classes of discs between the ends of
its lens, the generators of one `Spinᶜ` class are the translates of those before and pairs along
the lens, and neither a translate nor the second end of a pair has the first new crossing: the
triangles along the regions keep the class and so do the classes of the lens (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Sections 2.6 and 7.3).

## Main results

* `FloerTheory.Finger.exists_restrictedEquiv`: a matching of generators on sets that it respects.
* `FloerTheory.Finger.exists_partners`: the matching on the generators of one label.
* `FloerTheory.Finger.exists_fingerPartners`: the matching on the generators of one class.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Canon FloerAnalysis
  FloerAnalysis.MOV FloerAnalysis.Degeneration
open FloerAnalysis.Isotopy (IsBandFamily IsDiagramFamily bandCurve topPoint topPoint_mem
  withCircles)
open FarFloer.Signs (IsBirthCrossing HasWaveRegion moveTriple)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.Finger

/-- A matching of sources with targets restricts to sets that it respects. -/
theorem exists_restrictedEquiv {α β : Type*} {E : Type*} (e : α ⊕ (E ⊕ E) ≃ β) (S : Set α)
    (S' : Set β) (hα : ∀ x, x ∈ S ↔ e (.inl x) ∈ S')
    (hE : ∀ q, e (.inr (.inl q)) ∈ S' ↔ e (.inr (.inr q)) ∈ S') :
    ∃ e' : ↥S ⊕ ({q // e (.inr (.inl q)) ∈ S'} ⊕ {q // e (.inr (.inl q)) ∈ S'}) ≃ ↥S',
      ∀ z, (e' z).1 = e (Sum.map Subtype.val (Sum.map Subtype.val Subtype.val) z) := by
  let F : ↥S ⊕ ({q // e (.inr (.inl q)) ∈ S'} ⊕ {q // e (.inr (.inl q)) ∈ S'}) → ↥S' := fun z =>
    ⟨e (Sum.map Subtype.val (Sum.map Subtype.val Subtype.val) z), by
      rcases z with x | q | q
      exacts [(hα x.1).1 x.2, q.2, (hE q.1).1 q.2]⟩
  refine ⟨Equiv.ofBijective F ⟨fun z z' h => ?_, fun y => ?_⟩, fun _ => rfl⟩
  · exact Sum.map_injective.2 ⟨Subtype.val_injective,
      Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩⟩
      (e.injective (congrArg Subtype.val h))
  · obtain ⟨z, hz⟩ := e.surjective y.1
    rcases z with x | q | q
    · exact ⟨.inl ⟨x, (hα x).2 (hz ▸ y.2)⟩, Subtype.ext hz⟩
    · exact ⟨.inr (.inl ⟨q, hz ▸ y.2⟩), Subtype.ext hz⟩
    · exact ⟨.inr (.inr ⟨q, (hE q).2 (hz ▸ y.2)⟩), Subtype.ext hz⟩

/-- **The matching of the generators of one label across a finger.** -/
theorem exists_partners {D : PointedDiagram} {K : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
    {k ε : ℝ} {a : Fin D.d → Circle → D.Surface} (hG : IsBandFamily K G) (hk1 : |k| < 1)
    (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D (bandCurve G (-k, 0)))
    (hc : IsDiagramFamily D (bandCurve G (k, 0))) (hab : Crosses a (bandCurve G (-k, 0)))
    (hac : Crosses a (bandCurve G (k, 0)))
    (hbc : Crosses (bandCurve G (-k, 0)) (bandCurve G (k, 0)))
    (h3 : Manifold3.circleSet a ∩ Manifold3.circleSet (bandCurve G (-k, 0)) ∩
      Manifold3.circleSet (bandCurve G (k, 0)) = ∅)
    {S : Set (withCircles ha hb hab).Generator} {S' : Set (withCircles ha hc hac).Generator}
    (hS : ∀ x y, Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ bandCurve G (-k, 0)))
      (torus (range ∘ bandCurve G (k, 0))) x.1
      (SymmetricProductSpace.mk (topPoint G (-k, 0) (k, 0))) y.1) → (x ∈ S ↔ y ∈ S'))
    (hS' : FlavourLevels.IsClassClosed (withCircles ha hc hac) S')
    {k₀ i₀ : Fin D.d} {T : D.Surface → D.Surface} {p p' : D.Surface}
    (hcr : IsBirthCrossing (range ∘ a) (range ∘ bandCurve G (-k, 0))
      (range ∘ bandCurve G (k, 0)) k₀ i₀ T p p')
    (hreg : ∀ j i, ∀ x ∈ range (a j) ∩ range (bandCurve G (-k, 0) i),
      HasWaveRegion G a ε (-k, 0) (k, 0) j i x (T x))
    (hlens : ∀ (x y : (withCircles ha hc hac).Generator) (R : Multiset D.Surface),
      SymmetricProductSpace.points x.1 = p ::ₘ R → SymmetricProductSpace.points y.1 = p' ::ₘ R →
      Nonempty (Cls a (bandCurve G (k, 0)) x y)) :
    ∃ (E : Type) (_ : Finite E) (e : ↥S ⊕ (E ⊕ E) ≃ ↥S'),
      (∀ x, ∃ (τ : Equiv.Perm (Fin D.d)) (r : Fin D.d → D.Surface),
        x.1.1 = SymmetricProductSpace.mk r ∧ (e (.inl x)).1.1 = SymmetricProductSpace.mk (T ∘ r) ∧
        ∀ j, HasWaveRegion G a ε (-k, 0) (k, 0) j (τ j) (r j) (T (r j))) ∧
      (∀ q, ∃ R, SymmetricProductSpace.points (e (.inr (.inl q))).1.1 = p ::ₘ R ∧
        SymmetricProductSpace.points (e (.inr (.inr q))).1.1 = p' ::ₘ R) ∧
      ∀ z, p ∉ SymmetricProductSpace.points (e (Sum.map id Sum.inr z)).1.1 := by
  classical
  obtain ⟨E, rest, e, hold, hrest, hleft, hright, hinj⟩ := hcr.exists_birthGeneratorEquiv
  let D₁ := withCircles ha hb hab
  let D₂ := withCircles ha hc hac
  -- the old generators
  have hold' : ∀ x : D₁.Generator, ∃ (τ : Equiv.Perm (Fin D.d)) (r : Fin D.d → D.Surface),
      x.1 = SymmetricProductSpace.mk r ∧ (e (.inl x)).1 = SymmetricProductSpace.mk (T ∘ r) ∧
      ∀ j, HasWaveRegion G a ε (-k, 0) (k, 0) j (τ j) (r j) (T (r j)) := by
    rintro ⟨x, ⟨r, hr, rfl⟩, r', hr', hrr'⟩
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r' r).1 hrr'
    exact ⟨σ, r, rfl, hold _ r hr rfl, fun j => hreg j (σ j) (r j)
      ⟨hr j, (congrFun hσ j).symm ▸ hr' (σ j)⟩⟩
  have hk2 : |-k| + |(0 : ℝ)| < 1 ∧ |k| + |(0 : ℝ)| < 1 := by
    rw [abs_neg, abs_zero, add_zero]
    exact ⟨hk1, hk1⟩
  set N := moveTriple ha hb hc hab hbc hac h3
  have hθ : SymmetricProductSpace.mk (topPoint G (-k, 0) (k, 0)) ∈
      torus (range ∘ N.curve 1) ∩ torus (range ∘ N.curve 2) :=
    ⟨⟨_, fun i => (topPoint_mem hG (-k, 0) (k, 0) i).1, rfl⟩,
      ⟨_, fun i => (topPoint_mem hG (-k, 0) (k, 0) i).2, rfl⟩⟩
  have hα : ∀ x : D₁.Generator, x ∈ S ↔ (e (.inl x) : D₂.Generator) ∈ S' := fun x => by
    obtain ⟨τ, r, hx, hy, hr⟩ := hold' x
    obtain ⟨ψ, -⟩ := exists_class_of_waveRegions (D := N) (i := 0) (j := 1) (l := 2) hG hk2.1 hk2.2
      rfl rfl (empty_subset K) (θ := ⟨_, hθ⟩) rfl (fun _ h => absurd h (notMem_empty _))
      (x := ⟨x.1, x.2⟩) (y := ⟨(e (.inl x)).1, (e (.inl x)).2⟩) τ hx hy hr
    exact hS x (e (.inl x)) ⟨ψ⟩
  -- the pairs
  have hpts : ∀ q, ∃ R, SymmetricProductSpace.points (e (.inr (.inl q))).1 = p ::ₘ R ∧
      SymmetricProductSpace.points (e (.inr (.inr q))).1 = p' ::ₘ R := fun q => by
    refine ⟨(Finset.univ.erase k₀).val.map (rest q), ?_, ?_⟩
    · rw [hleft, SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
        ← Multiset.cons_erase (Finset.mem_univ_val k₀), Multiset.map_cons, (hrest q).2.1]
      rfl
    · rw [hright, SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
        ← Multiset.cons_erase (Finset.mem_univ_val k₀), Multiset.map_cons, update_self]
      refine congrArg _ (Multiset.map_congr rfl fun j hj => ?_)
      rw [update_of_ne ((Finset.mem_erase (s := Finset.univ)).1 hj).1]
  have hpair : ∀ q, (e (.inr (.inl q)) : D₂.Generator) ∈ S' ↔
      (e (.inr (.inr q)) : D₂.Generator) ∈ S' := fun q => by
    obtain ⟨R, h₁, h₂⟩ := hpts q
    exact hS' _ _ (hlens _ _ R h₁ h₂)
  obtain ⟨e', he'⟩ := exists_restrictedEquiv (α := D₁.Generator) (β := D₂.Generator) e S S' hα hpair
  have : Finite ↥(torus (range ∘ a) ∩ torus (range ∘ bandCurve G (k, 0))) := D₂.finite_generator
  have hEfin : Finite E := Finite.of_injective (fun q => (e (.inr (.inl q)) : D₂.Generator))
    fun q q' h => Sum.inl_injective (Sum.inr_injective (e.injective h))
  refine ⟨_, Subtype.finite, e', fun x => ?_, fun q => ?_, ?_⟩
  · rw [he']
    exact hold' x.1
  · rw [he', he']
    exact hpts q.1
  -- a target avoids the first new point
  rintro z
  have hT : ∀ {y}, y ∈ T '' ((⋃ j, range (a j)) ∩ ⋃ j, range (bandCurve G (-k, 0) j)) → y ≠ p := by
    rintro y ⟨y', hy', rfl⟩ e
    exact (hcr.bijOn.mapsTo hy').2 (Or.inl e)
  rw [he']
  rcases z with x | q
  · obtain ⟨τ, r, hx, hy, hr⟩ := hold' x.1
    show p ∉ SymmetricProductSpace.points (e (.inl x.1)).1
    rw [hy, SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn]
    rintro ⟨j, hj⟩
    revert hj
    refine hT (mem_image_of_mem T ⟨?_, FloerAnalysis.HS.mem_iUnion_of_mk_mem (hx ▸ x.1.2.2) j⟩)
    exact FloerAnalysis.HS.mem_iUnion_of_mk_mem (hx ▸ x.1.2.1) j
  · show p ∉ SymmetricProductSpace.points (e (.inr (.inr q.1))).1
    rw [hright, SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn]
    rintro ⟨j, hj'⟩
    revert hj'
    rcases eq_or_ne j k₀ with rfl | hj
    · rw [update_self]
      exact hcr.ne.symm
    · rw [update_of_ne hj]
      exact hT ((hrest q.1).2.2 j hj)

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- The generators of a class on the stage of a pair are the tuples of the class. -/
theorem mem_spinTuples_iff_mem_spinSet (g : A.IsSystemPair a b)
    (x : g.stage.diagram.Generator) : x.1 ∈ A.spinTuples s a b ↔ x ∈ g.stage.spinSet s := by
  refine ⟨fun h => spinTuples_subset_spinSet g h, fun h => ?_⟩
  exact (Stage.mem_spinTuples_iff (a := a) (c := b)
    ⟨g.lower.isSmoothEmbedding, g.lower.disjoint, fun k h => g.diagram.w_notMem k (.inl h),
      g.diagram.lower_component⟩
    ⟨g.upper.isSmoothEmbedding, g.upper.disjoint, fun k h => g.diagram.w_notMem k (.inr h),
      g.diagram.upper_component⟩ g.crosses).2
    ⟨g.stage.placed.lower_null, g.stage.placed.upper_null, x.2, h⟩

variable [ConnectedSpace M.carrier] {K : Set A.diagram.Surface}
  {G : Fin A.diagram.d → ℝ × ℝ → A.diagram.Surface} {k ε : ℝ}

/-- **The matching of the generators of one class across a finger.** -/
theorem exists_fingerPartners (hA : IsSide A.side) (hG : IsBandFamily K G)
    (hw : range A.diagram.w ⊆ K) (hk : k ≠ 0) (hk1 : 9 * |k| < 1)
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ Manifold3.circleSet a)
    (g₁ : A.IsSystemPair a (bandCurve G (-k, 0))) (g₂ : A.IsSystemPair a (bandCurve G (k, 0)))
    (hbc : Crosses (bandCurve G (-k, 0)) (bandCurve G (k, 0)))
    (h3 : Manifold3.circleSet a ∩ Manifold3.circleSet (bandCurve G (-k, 0)) ∩
      Manifold3.circleSet (bandCurve G (k, 0)) = ∅)
    {k₀ i₀ : Fin A.diagram.d} {T : A.diagram.Surface → A.diagram.Surface}
    {p p' : A.diagram.Surface}
    (hcr : IsBirthCrossing (range ∘ a) (range ∘ bandCurve G (-k, 0))
      (range ∘ bandCurve G (k, 0)) k₀ i₀ T p p')
    (hreg : ∀ j i, ∀ x ∈ range (a j) ∩ range (bandCurve G (-k, 0) i),
      HasWaveRegion G a ε (-k, 0) (k, 0) j i x (T x))
    (hlens : ∀ (x y : g₂.stage.diagram.Generator) (R : Multiset A.diagram.Surface),
      SymmetricProductSpace.points x.1 = p ::ₘ R → SymmetricProductSpace.points y.1 = p' ::ₘ R →
      Nonempty (Cls g₂.stage.diagram.lower g₂.stage.diagram.upper x y)) :
    ∃ (E : Type) (_ : Finite E)
      (e : ↥(g₁.stage.spinSet s) ⊕ (E ⊕ E) ≃ ↥(g₂.stage.spinSet s)),
      (∀ x, ∃ (τ : Equiv.Perm (Fin A.diagram.d)) (r : Fin A.diagram.d → A.diagram.Surface),
        x.1.1 = SymmetricProductSpace.mk r ∧ (e (.inl x)).1.1 = SymmetricProductSpace.mk (T ∘ r) ∧
        ∀ j, HasWaveRegion G a ε (-k, 0) (k, 0) j (τ j) (r j) (T (r j))) ∧
      (∀ q, ∃ R, SymmetricProductSpace.points (e (.inr (.inl q))).1.1 = p ::ₘ R ∧
        SymmetricProductSpace.points (e (.inr (.inr q))).1.1 = p' ::ₘ R) ∧
      ∀ z, p ∉ SymmetricProductSpace.points (e (Sum.map id Sum.inr z)).1.1 := by
  have hfam : ∀ {b : Fin A.diagram.d → Circle → A.diagram.Surface} (g : A.IsSystemPair a b),
      IsDiagramFamily A.diagram a ∧ IsDiagramFamily A.diagram b := fun g =>
    ⟨⟨g.lower.isSmoothEmbedding, g.lower.disjoint, fun k h => g.diagram.w_notMem k (.inl h),
      g.diagram.lower_component⟩,
    ⟨g.upper.isSmoothEmbedding, g.upper.disjoint, fun k h => g.diagram.w_notMem k (.inr h),
      g.diagram.upper_component⟩⟩
  exact exists_partners (D := A.diagram) hG (by linarith [abs_nonneg k]) (hfam g₁).1 (hfam g₁).2
    (hfam g₂).2 g₁.crosses g₂.crosses hbc h3 (S := g₁.stage.spinSet s) (S' := g₂.stage.spinSet s)
    (fun x y hT => (mem_spinTuples_iff_mem_spinSet g₁ x).symm.trans ((mem_iff_of_waves
      (FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage.respectsSteps_spinTuples
        hA (hfam g₁).1 (hfam g₁).2 (hfam g₂).2 g₁.crosses g₂.crosses)
      hG hw hk hk1 hoff x.2 y.2 hT).trans (mem_spinTuples_iff_mem_spinSet g₂ y)))
    (Stage.isClassClosed_spinSet (A := g₂.stage) hA s) hcr hreg hlens

end FloerTheory.Finger

end
