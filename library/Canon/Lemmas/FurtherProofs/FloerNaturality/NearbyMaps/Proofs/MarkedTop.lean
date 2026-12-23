/-
Lemmas only: top generators over marked surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TorsionBlock
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepChainMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedDiagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.Relabelled

/-!
# Top generators over marked surfaces

Torsion generators, their classes and their degrees do not depend on the complex structure of the
surface.  So a chain represents the top generator over one marked surface when it does so over
another one, with a path that has as many discs between torsion generators.

## Main results

* `FurtherProofs.FloerNaturality.isTopCycle_relabel`: relabelled top cycles.
* `FurtherProofs.FloerNaturality.isTopGenerator_marked`: other marked surfaces.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

section Relabel

variable {R G G' : Type*} [CommRing R] {L : Set ℤ} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}
  {M : G → ℤ} {M' : G' → ℤ} {e : ℤ} {θ : G × L →₀ R}

/-- The highest class of a complex with relabelled generators. -/
theorem isTopCycle_relabel (h : IsTopCycle c M L e θ) (ε : G ≃ G')
    (hc : ∀ x y n, c' (ε x) (ε y) n = c x y n) (hM : ∀ x, M' (ε x) = M x) :
    IsTopCycle c' M' L e (relabel R L ε θ) := by
  have hd : ∀ v, levelDifferential c' L (relabel R L ε v) =
      relabel R L ε (levelDifferential c L v) := fun v =>
    (LinearMap.congr_fun (isEquivariantChainMap_relabel (L := L) ε hc).2 v).symm
  have hb := bijective_relabel (R := R) (L := L) ε
  have hdeg : ∀ k v, relabel R L ε v ∈ degreeChains R L M' k ↔ v ∈ degreeChains R L M k := by
    intro k v
    have hinj : Injective (Prod.map ε id : G × L → G' × L) := ε.injective.prodMap injective_id
    simp only [degreeChains, Finsupp.mem_supported']
    constructor
    · intro hv p hp
      rw [← Finsupp.mapDomain_apply hinj v p]
      exact hv _ fun hp' => hp (by simpa [levelDegree, hM] using hp')
    · intro hv q hq
      obtain ⟨p, rfl⟩ : ∃ p : G × L, Prod.map ε id p = q :=
        ⟨(ε.symm q.1, q.2), Prod.ext (ε.apply_symm_apply _) rfl⟩
      refine (Finsupp.mapDomain_apply hinj v p).trans (hv p fun hp => hq ?_)
      simpa [levelDegree, hM] using hp
  have hr : ∀ v, relabel R L ε v ∈ LinearMap.range (levelDifferential c' L) ↔
      v ∈ LinearMap.range (levelDifferential c L) := by
    intro v
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨u, rfl⟩ := hb.2 u
      exact ⟨u, hb.1 ((hd u).symm.trans hu)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨relabel R L ε u, hd u⟩
  have h0 : ∀ v, levelDifferential c' L (relabel R L ε v) = 0 ↔ levelDifferential c L v = 0 :=
    fun v => by rw [hd, map_eq_zero_iff _ hb.1]
  refine ⟨(hdeg _ _).2 h.mem_degreeChains, (h0 _).2 h.differential_eq_zero,
    fun hm => h.notMem_range ((hr _).1 hm), fun w hw hw0 => ?_, fun k hk w hw hw0 => ?_⟩
  · obtain ⟨v, rfl⟩ := hb.2 w
    obtain ⟨r, hvr⟩ := h.exists_sub_mem_range v ((hdeg _ _).1 hw) ((h0 _).1 hw0)
    exact ⟨r, by rw [← map_smul, ← map_sub]; exact (hr _).2 hvr⟩
  · obtain ⟨v, rfl⟩ := hb.2 w
    exact (hr _).2 (h.mem_range_of_lt k hk v ((hdeg _ _).1 hw) ((h0 _).1 hw0))

end Relabel

variable {D : PointedDiagram} {X Y : MarkedSurface D.Surface}

/-- Torsion does not depend on the complex structure of the surface. -/
theorem isTorsionGenerator_marked_iff (m : Fin D.k) (X : MarkedSurface D.Surface)
    {x : D.Generator} :
    IsTorsionGenerator (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
        ((markedDiagram D X).w m) (markedGenerator D X x) ↔
      IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) (D.w m) x := by
  have hμ := D.isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn x x
  have hn := D.isClassMultiplicity_pushClass_iff X.map X.isOrientationPreservingOn x.1 x.1
  constructor
  · exact fun h φ μ n h₁ h₂ => h _ μ n ((hμ φ μ).2 h₁) ((hn φ _ n).2 h₂)
  · intro h φ μ n h₁ h₂
    obtain ⟨φ, rfl⟩ := (D.pushClass X.map X.isOrientationPreservingOn x.1 x.1).surjective φ
    exact h φ μ n ((hμ φ μ).1 h₁) ((hn φ _ n).1 h₂)

/-- Classes of discs do not depend on the complex structure of the surface. -/
theorem areInOneSpinClass_marked_iff (m : Fin D.k) (X : MarkedSurface D.Surface)
    {x y : D.Generator} :
    AreInOneSpinClass (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
        ((markedDiagram D X).w m) (markedGenerator D X x) (markedGenerator D X y) ↔
      AreInOneSpinClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x y := by
  have hμ := D.isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn x y
  have hn := D.isClassMultiplicity_pushClass_iff X.map X.isOrientationPreservingOn x.1 y.1
  constructor
  · rintro ⟨φ, μ, n, h₁, h₂⟩
    obtain ⟨φ, rfl⟩ := (D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).surjective φ
    exact ⟨φ, μ, n, (hμ φ μ).1 h₁, (hn φ _ n).1 h₂⟩
  · exact fun ⟨φ, μ, n, h₁, h₂⟩ => ⟨_, μ, n, (hμ φ μ).2 h₁, (hn φ _ n).2 h₂⟩

/-- Degrees of torsion generators do not depend on the complex structure of the surface. -/
theorem isTorsionDegree_marked_iff (m : Fin D.k) (X : MarkedSurface D.Surface)
    {M : (markedDiagram D X).Generator → ℤ} :
    IsTorsionDegree (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
        ((markedDiagram D X).w m) M ↔
      IsTorsionDegree (range ∘ D.lower) (range ∘ D.upper) (D.w m) (M ∘ markedGenerator D X) := by
  have hμ := fun x y => D.isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn x y
  have hn := fun (x y : D.Generator) =>
    D.isClassMultiplicity_pushClass_iff X.map X.isOrientationPreservingOn x.1 y.1
  constructor
  · exact fun h x y hx hy φ μ n h₁ h₂ => h _ _ ((isTorsionGenerator_marked_iff m X).2 hx)
      ((isTorsionGenerator_marked_iff m X).2 hy) _ μ n ((hμ x y φ μ).2 h₁) ((hn x y φ _ n).2 h₂)
  · intro h x y hx hy φ μ n h₁ h₂
    obtain ⟨x, rfl⟩ := (markedGenerator D X).surjective x
    obtain ⟨y, rfl⟩ := (markedGenerator D X).surjective y
    obtain ⟨φ, rfl⟩ := (D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).surjective φ
    exact h x y ((isTorsionGenerator_marked_iff m X).1 hx)
      ((isTorsionGenerator_marked_iff m X).1 hy) φ μ n ((hμ x y φ μ).1 h₁) ((hn x y φ _ n).1 h₂)

/-- **Top generators over other marked surfaces**, for a path with as many discs between torsion
generators. -/
theorem isTopGenerator_marked (m : Fin D.k)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d)}
    (hcount : ∀ x y : D.Generator,
      IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) (D.w m) x →
      IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) (D.w m) y → ∀ n,
      levelCount SymmetricProductSpace.mk (range ∘ (markedDiagram D Y).lower)
          (range ∘ (markedDiagram D Y).upper) ((markedDiagram D Y).w m) J'
          (markedGenerator D Y x).1 (markedGenerator D Y y).1 n =
        levelCount SymmetricProductSpace.mk (range ∘ (markedDiagram D X).lower)
          (range ∘ (markedDiagram D X).upper) ((markedDiagram D X).w m) J
          (markedGenerator D X x).1 (markedGenerator D X y).1 n)
    {θ : D.Generator × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (h : IsTopGenerator (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
      ((markedDiagram D X).w m) J (relabel (ZMod 2) _ (markedGenerator D X) θ)) :
    IsTopGenerator (range ∘ (markedDiagram D Y).lower) (range ∘ (markedDiagram D Y).upper)
      ((markedDiagram D Y).w m) J' (relabel (ZMod 2) _ (markedGenerator D Y) θ) := by
  have hS := fun (Z : MarkedSurface D.Surface)
      (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)) =>
    show RespectsBlock (fun x y : (markedDiagram D Z).Generator =>
        levelCount SymmetricProductSpace.mk (range ∘ (markedDiagram D Z).lower)
          (range ∘ (markedDiagram D Z).upper) ((markedDiagram D Z).w m) J x.1 y.1)
        {x | IsTorsionGenerator (range ∘ (markedDiagram D Z).lower)
          (range ∘ (markedDiagram D Z).upper) ((markedDiagram D Z).w m) x} _ from
      fun x y _ hne => FurtherTheory.TriangleEdges.isClassClosed_torsion (markedDiagram D Z) m x y
        (nonempty_cls_of_count_ne_zero hne)
  obtain ⟨hspin, M, e, u, hM, hu, hθ⟩ := (isTopGenerator_iff (hS X J)).1 h
  set ε := (markedGenerator D X).symm.trans (markedGenerator D Y) with hε
  have hεX : ∀ x, ε (markedGenerator D X x) = markedGenerator D Y x := fun x =>
    congrArg (markedGenerator D Y) ((markedGenerator D X).symm_apply_apply x)
  refine (isTopGenerator_iff (hS Y J')).2 ⟨fun y y' hy hy' => ?_, M ∘ ε.symm, e, ?_⟩
  · obtain ⟨y, rfl⟩ := (markedGenerator D Y).surjective y
    obtain ⟨y', rfl⟩ := (markedGenerator D Y).surjective y'
    rw [isTorsionGenerator_marked_iff] at hy hy'
    exact (areInOneSpinClass_marked_iff m Y).2 ((areInOneSpinClass_marked_iff m X).1
      (hspin _ _ ((isTorsionGenerator_marked_iff m X).2 hy)
        ((isTorsionGenerator_marked_iff m X).2 hy')))
  have htor : ∀ x, x ∈ {x | IsTorsionGenerator (range ∘ (markedDiagram D X).lower)
      (range ∘ (markedDiagram D X).upper) ((markedDiagram D X).w m) x} ↔
      ε x ∈ {x | IsTorsionGenerator (range ∘ (markedDiagram D Y).lower)
        (range ∘ (markedDiagram D Y).upper) ((markedDiagram D Y).w m) x} := fun x => by
    obtain ⟨x, rfl⟩ := (markedGenerator D X).surjective x
    rw [hεX]
    exact (isTorsionGenerator_marked_iff m X).trans (isTorsionGenerator_marked_iff m Y).symm
  refine ⟨relabel _ _ (ε.subtypeEquiv htor) u, ?_, isTopCycle_relabel hu _ ?_ fun x => ?_, ?_⟩
  · refine (isTorsionDegree_marked_iff m Y).2 ?_
    convert (isTorsionDegree_marked_iff m X).1 hM using 1
    exact funext fun x => congrArg M ((congrArg ε.symm (hεX x).symm).trans (ε.symm_apply_apply _))
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ n
    obtain ⟨x, rfl⟩ := (markedGenerator D X).surjective x
    obtain ⟨y, rfl⟩ := (markedGenerator D X).surjective y
    refine Eq.trans ?_ (hcount x y ((isTorsionGenerator_marked_iff m X).1 hx)
      ((isTorsionGenerator_marked_iff m X).1 hy) n)
    show levelCount _ _ _ _ J' (ε _).1 (ε _).1 n = _
    rw [hεX, hεX]
  · exact congrArg M (ε.symm_apply_apply _)
  · have h1 : relabel (ZMod 2) (Iic (0 : ℤ)) (markedGenerator D Y) θ =
        relabel (ZMod 2) _ ε (relabel (ZMod 2) _ (markedGenerator D X) θ) := by
      simp only [relabel, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
      exact congrArg (Finsupp.mapDomain · θ) (funext fun q => Prod.ext (hεX q.1).symm rfl)
    rw [h1, ← hθ]
    simp only [relabel, ofBlock, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    rfl

end FurtherProofs.FloerNaturality
