/-
Every system of orientations of a diagram induces one of its decomposed diagram.
-/
import Canon.Lemmas.FurtherNotions.InducedSystem.Existence
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.InducedCounts

/-!
# Existence of induced systems on decomposed diagrams

The projection of a decomposed surface carries the circles of the decomposed diagram one to one onto
those of the diagram, and over a nice picture it is one to one on the points of every disk that
counts.  So every system of orientations of the diagram induces one of the decomposed diagram.

## Main results

* `FurtherNotions.InducedSystem.exists_isInducedOrientation`: the induced system.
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
  (e : D'.Surface ≃ₜ C.Decomposed) (ha : D.IsAdaptedTo C S) {hd : D'.size = D.size}
  (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
  (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))

include ha hel heu in
omit [Nonempty D.Surface] [Nonempty D'.Surface] in
/-- The circles of the decomposed diagram go onto those of the diagram. -/
theorem proj_image_circles :
    (∀ k, (fun p => C.proj (e p)) '' range (D'.lower k) = range (D.lower (Fin.cast hd k))) ∧
      ∀ k, (fun p => C.proj (e p)) '' range (D'.upper k) = range (D.upper (Fin.cast hd k)) := by
  refine ⟨fun k => (proj_image_lower e hel k).antisymm ?_,
    fun k => (proj_image_upper e heu k).antisymm ?_⟩
  · rintro _ ⟨s, rfl⟩
    have hB : D.lower (Fin.cast hd k) s ∉ C.edgeB :=
      disjoint_left.1 (ha.disjoint_lower _) (mem_range_self s)
    obtain ⟨p, hp, hpe⟩ := (hel k).symm.subset
      (show C.liftA ⟨_, hB⟩ ∈ C.lowerLift (range ∘ D.lower) (Fin.cast hd k) from
        ⟨⟨_, hB⟩, mem_range_self s, rfl⟩)
    exact ⟨p, hp, by simp only [hpe, C.proj_liftA]⟩
  · rintro _ ⟨s, rfl⟩
    have hA : D.upper (Fin.cast hd k) s ∉ C.edgeA :=
      disjoint_left.1 (ha.disjoint_upper _) (mem_range_self s)
    obtain ⟨p, hp, hpe⟩ := (heu k).symm.subset
      (show C.liftB ⟨_, hA⟩ ∈ C.upperLift (range ∘ D.upper) (Fin.cast hd k) from
        ⟨⟨_, hA⟩, mem_range_self s, rfl⟩)
    exact ⟨p, hp, by simp only [hpe, C.proj_liftB]⟩

include ha hel heu in
/-- **The induced system** exists on the decomposed diagram, for all data. -/
theorem exists_isInducedOrientation (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
    (hpic : Nonempty D.Generator → Nonempty (D.NicePicture C))
    (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper))
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (or : T.Orientations) :
    ∃ or' : T'.Orientations, IsInducedOrientation (fun p => C.proj (e p)) or or' := by
  have hε := isLocalDiffeomorph_proj_comp e he
  obtain ⟨hl, hu⟩ := proj_image_circles e ha hel heu
  obtain ⟨or', hor'⟩ := exists_induced hd hε (injOn_proj_lower e hel) (injOn_proj_upper e heu) hl hu
    T' or
  refine ⟨or', fun x y x' y' φ φ' hμ u hum u' hum' huv ε hε' => ?_⟩
  have hφ' := isCounted_of_hasClassMaslovIndex hμ
  have h' : 0 < D'.size := Nat.pos_of_ne_zero fun h => D'.not_isCounted_of_size_eq_zero h _ _ _ hφ'
  obtain ⟨N⟩ := hpic ⟨x⟩
  have hx : points x.1 = (points x'.1).map fun p => C.proj (e p) := by
    rw [← hum.2.choose.1 ⟨-Complex.I, by simp⟩ rfl, ← hum'.2.choose.1 ⟨-Complex.I, by simp⟩ rfl,
      huv]
  have hy : points y.1 = (points y'.1).map fun p => C.proj (e p) := by
    rw [← hum.2.choose.2.1 ⟨Complex.I, by simp⟩ rfl, ← hum'.2.choose.2.1 ⟨Complex.I, by simp⟩ rfl,
      huv]
  obtain ⟨Φ, hΦ⟩ := exists_outerEquiv e hel heu ha
  have hout : ∀ {z : D.Generator} {z' : D'.Generator},
      points z.1 = (points z'.1).map (fun p => C.proj (e p)) → ∀ p ∈ points z.1, p ∉ C.region :=
    fun {z z'} hz => by
      rw [hz, ← hΦ z']
      exact (mem_outerGenerators_iff_forall ha _).1 (Φ z').2
  obtain ⟨hl', hu'⟩ := range_eq_decomposedPair e N hε ha hel heu
  obtain ⟨Ψ₀, hΨ₀, -⟩ := FloerAnalysis.exists_equiv_indexOneDomains (S := D'.Surface) hd hl' hu'
  obtain ⟨-, -, -, K, hK, hinj, huK, -⟩ := exists_compact_injOn_disc e N hε ha hel heu (hout hx)
    (hout hy) (hΨ₀ x') (hΨ₀ y') hx hy h' hφ' hum'
  exact hor' x' y' x y hx hy φ' φ u' K hK hinj huK u huv hum ε hε'

end FurtherNotions.InducedSystem

end
