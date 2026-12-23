/-
Lifts of isomorphisms of bifold bundles over parts of a bifold, moved in coordinates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts

/-!
# Lifts over parts of a bifold

Isomorphisms of bifold bundles which lift to determinant one over two disjoint open sets lift over
their union.  Over an open set with coordinates they lift if the coordinates can be moved into a set
over which they do.

## Main results

* `FurtherProofs.Orbifold.Official.isCompatible_union`
* `FurtherProofs.Orbifold.Official.isCompatible_image_of_homotopy`
-/

open Set Topology InstantonWeb

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} {A : BifoldAtlas n I M K} {P Q : BifoldBundle A} {R R' : Set M}
  {L : SpinLift P R} {L' : SpinLift Q R'} {τ : FrameZeroForm A}

/-- Isomorphisms which lift to determinant one over two disjoint open sets lift over the union. -/
theorem isCompatible_union {V V' : Set M} (hV : IsOpen V) (hV' : IsOpen V') (hd : Disjoint V V')
    (h : L.IsCompatible L' V τ) (h' : L.IsCompatible L' V' τ) : L.IsCompatible L' (V ∪ V') τ := by
  classical
  obtain ⟨u, hu⟩ := isCompatible_iff.1 h
  obtain ⟨u', hu'⟩ := isCompatible_iff.1 h'
  have h1 {m : M} (hm : m ∈ V') : m ∉ V := disjoint_right.1 hd hm
  refine isCompatible_iff.2 ⟨fun p q x y => if A.chart p.1 x ∈ V then u p q x y else u' p q x y,
    fun {p q x y} hp hq hx hy e hm => ?_,
    fun {p p' q q' x x' y y'} hp hp' hq hq' hx hx' hy hy' e e' e'' hm => ?_,
    fun {p q U ψ} hp hq hψ r hr => ?_⟩
  · rcases hm with hm | hm
    · rw [if_pos hm]
      exact hu.liftsRotation hp hq hx hy e hm
    · rw [if_neg (h1 hm)]
      exact hu'.liftsRotation hp hq hx hy e hm
  · rcases hm with hm | hm
    · rw [if_pos hm, if_pos (e ▸ hm)]
      exact hu.mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' hm
    · rw [if_neg (h1 hm), if_neg (e ▸ h1 hm)]
      exact hu'.mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' hm
  · have h2 {O : Set M} (hO : IsOpen O) (hr' : A.chart p.1 r ∈ O) :
        ∀ᶠ s in 𝓝[{r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ V ∪ V'}] r, A.chart p.1 s ∈ O :=
      nhdsWithin_le_nhds (((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
        ((L.isOpen_piece p hp).2 r hr.1.2).1.1)).eventually (hO.mem_nhds hr'))
    rcases hr.2.2 with hm | hm
    · exact ((hu.continuousOn hp hq hψ r ⟨hr.1, hr.2.1, hm⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin, h2 hV hm] with s hs hs' using ⟨hs.1, hs.2.1, hs'⟩)
        ).congr_of_eventuallyEq ((h2 hV hm).mono fun s hs => if_pos hs) (if_pos hm)
    · exact ((hu'.continuousOn hp hq hψ r ⟨hr.1, hr.2.1, hm⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin, h2 hV' hm] with s hs hs' using ⟨hs.1, hs.2.1, hs'⟩)
        ).congr_of_eventuallyEq ((h2 hV' hm).mono fun s hs => if_neg (h1 hs)) (if_neg (h1 hm))

/-- **Isomorphisms which lift to determinant one** over a set lift over every open set whose
coordinates can be moved into it. -/
theorem isCompatible_image_of_homotopy {Z : Type*} [TopologicalSpace Z]
    (φ : OpenPartialHomeomorph Z M) (hτ : P.IsBundleIso Q τ) {U : Set Z} (hU : IsOpen U)
    (hUφ : U ⊆ φ.source) (hUR : φ '' U ⊆ R ∩ R') {T : Set M} (hT : L.IsCompatible L' T τ)
    {f : ℝ × Z → Z} (hf : ContinuousOn f (Icc 0 1 ×ˢ U)) (hfU : MapsTo f (Icc 0 1 ×ˢ U) U)
    (h0 : ∀ z ∈ U, f (0, z) = z) (h1 : ∀ z ∈ U, φ (f (1, z)) ∈ T) :
    L.IsCompatible L' (φ '' U) τ := by
  have h2 {z : Z} (hz : z ∈ U) : φ.symm (φ z) = z := φ.left_inv (hUφ hz)
  have h3 : MapsTo (Prod.map id φ.symm) (Icc (0 : ℝ) 1 ×ˢ (φ '' U)) (Icc 0 1 ×ˢ U) := by
    rintro ⟨u, _⟩ ⟨hu, z, hz, rfl⟩
    rw [Prod.map_apply, h2 hz]
    exact ⟨hu, hz⟩
  refine isCompatible_of_homotopy hτ (φ.isOpen_image_of_subset_source hU hUφ) hUR hT
    (h := fun q => φ (f (q.1, φ.symm q.2))) (φ.continuousOn.comp (hf.comp ?_ h3) fun q hq =>
      hUφ (hfU (h3 hq))) (fun q hq => mem_image_of_mem _ (hfU (h3 hq))) ?_ ?_
  · refine continuousOn_id.prodMap (φ.continuousOn_symm.mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_source (hUφ hz)
  · rintro _ ⟨z, hz, rfl⟩
    rw [h2 hz, h0 z hz]
  · rintro _ ⟨z, hz, rfl⟩
    rw [h2 hz]
    exact h1 z hz

end FurtherProofs.Orbifold.Official
