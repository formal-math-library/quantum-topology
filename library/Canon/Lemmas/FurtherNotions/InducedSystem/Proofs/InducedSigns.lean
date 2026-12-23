/-
The signs of induced systems of orientations on decomposed diagrams, in both directions.
-/
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.InducedExistence
import Canon.FurtherNotions.InducedSystem

/-!
# The signs of the systems that a surface diagram induces

Every disk of index one of an admissible decomposed diagram has a sign, which for an induced system
is that of its image.  As signs are unique, the disk has every sign that its image has.

## Main results

* `FurtherNotions.InducedSystem.exists_isInducedSystem`: every system of orientations of a surface
  diagram induces systems of its decomposed diagram.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace FarFloer.Sutured

noncomputable section

namespace FurtherNotions.InducedSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}
  {D : BalancedDiagram γ} [Nonempty D.Surface] {C : SurfaceCut D.Surface}
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]

/-- The disks of an induced system have the signs of their images. -/
theorem isInducedOrientation_of_isInducedSystem
    {Q : DecomposedDiagram (range ∘ D.lower) (range ∘ D.upper) (range ∘ D'.lower)
      (range ∘ D'.upper)} {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)} {or : T.Orientations}
    {or' : T'.Orientations} (h : Q.IsInducedSystem or or') : IsInducedOrientation Q.proj or or' :=
  fun x y x' y' φ φ' hμ u hu u' hu' huv ε => (h x y x' y' φ φ' hμ u hu u' hu' huv ε).1

variable (e : D'.Surface ≃ₜ C.Decomposed) (ha : D.IsAdaptedTo C S) {hd : D'.size = D.size}
  (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
  (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))

include ha hel heu in
/-- **The induced system** exists on an admissible decomposed diagram, for all data. -/
theorem exists_isInducedSystem (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
    (hpic : Nonempty D.Generator → Nonempty (D.NicePicture C)) (hD' : D'.IsAdmissible)
    {Q : DecomposedDiagram (range ∘ D.lower) (range ∘ D.upper) (range ∘ D'.lower)
      (range ∘ D'.upper)} (hQ : Q.proj = fun p => C.proj (e p))
    (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper))
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (or : T.Orientations) :
    ∃ or' : T'.Orientations, Q.IsInducedSystem or or' := by
  obtain ⟨or', hor'⟩ := exists_isInducedOrientation e ha hel heu he hpic T' or
  refine ⟨or', fun x y x' y' φ φ' hμ u hu u' hu' huv ε => ?_⟩
  rw [hQ] at huv
  refine ⟨hor' x y x' y' φ φ' hμ u hu u' hu' huv ε, fun hε => ?_⟩
  -- a sign of the disk
  suffices h : ∃ ε', or'.HasDiskSign (complexStructurePath D'.SymProduct) φ'
      {v | IsTranslate u' v} ε' by
    obtain ⟨ε', hε'⟩ := h
    rwa [Orientation.hasDiskSign_unique or hε (hor' x y x' y' φ φ' hμ u hu u' hu' huv ε' hε')]
  have hφ' := isCounted_of_hasClassMaslovIndex hμ
  have h' : 0 < D'.size := Nat.pos_of_ne_zero fun h => D'.not_isCounted_of_size_eq_zero h _ _ _ hφ'
  obtain ⟨N⟩ := hpic ⟨x⟩
  have hloc := isLocalDiffeomorph_proj_comp e he
  have hx : points x.1 = (points x'.1).map fun p => C.proj (e p) := by
    rw [← hu.2.choose.1 ⟨-Complex.I, by simp⟩ rfl, ← hu'.2.choose.1 ⟨-Complex.I, by simp⟩ rfl, huv]
  have hy : points y.1 = (points y'.1).map fun p => C.proj (e p) := by
    rw [← hu.2.choose.2.1 ⟨Complex.I, by simp⟩ rfl, ← hu'.2.choose.2.1 ⟨Complex.I, by simp⟩ rfl,
      huv]
  obtain ⟨Φ, hΦ⟩ := exists_outerEquiv e hel heu ha
  have hout : ∀ {z : D.Generator} {z' : D'.Generator},
      points z.1 = (points z'.1).map (fun p => C.proj (e p)) → ∀ p ∈ points z.1, p ∉ C.region :=
    fun {z z'} hz => by
      rw [hz, ← hΦ z']
      exact (mem_outerGenerators_iff_forall ha _).1 (Φ z').2
  obtain ⟨hl', hu''⟩ := range_eq_decomposedPair e N hloc ha hel heu
  obtain ⟨Ψ₀, hΨ₀, -⟩ := FloerAnalysis.exists_equiv_indexOneDomains (S := D'.Surface) hd hl' hu''
  obtain ⟨f, hf, hφf, -⟩ := exists_compact_injOn_disc e N hloc ha hel heu (hout hx) (hout hy)
    (hΨ₀ x') (hΨ₀ y') hx hy h' hφ' hu'
  obtain ⟨hedge, hfree⟩ := freeEdge_facts N ha
  obtain ⟨_, -, hσ⟩ := exists_polygonSigns hl' hu'' hedge
    (Or.inl (N.sep_decomposedPair e hloc ha.disjoint_lower ha.disjoint_upper)) hfree hD' h' or'
  obtain ⟨σ, -, hσ⟩ := hσ x' y' _ _ (hΨ₀ x') (hΨ₀ y')
    (proj_notMem_closure_of_outer e N (hout hx) (hout hy) (hΨ₀ x') (hΨ₀ y') hx hy)
  exact ⟨σ f, hσ f hf φ' u' hφf hu'⟩

end FurtherNotions.InducedSystem

end
