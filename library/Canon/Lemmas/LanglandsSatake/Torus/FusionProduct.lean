import Canon.Lemmas.LanglandsSatake.Torus.PairCohomology
import Canon.Lemmas.LanglandsSatake.Torus.SectionPoint

/-!
# The exchange of fusion products on the Grassmannian of a torus

The exchange `v ⊗ w ↦ w ⊗ v` takes the horizontal sections of the fusion product of `A` and `B` to
those of the fusion product of `B` and `A`, along the exchange of the two points of the curve.  Over
two equal points there is exactly one isomorphism of the convolutions which agrees with it.

## Main results

* `LanglandsStatement.IsFusionProductSection.exchange`: the exchange of fusion products.
* `LanglandsStatement.eq_of_map_eq_exchangeFactors`: isomorphisms that agree over equal points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Topology DirectSum
open LanglandsSatake LanglandsSatake.Torus

namespace LanglandsStatement

open scoped Classical

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left] {A B : TorusSatakeCat k M} {f g : PairPoint M X → pairCohomology A B}
  {V W : Set (PairPoint M X)}

/-- A vector gives a section of the fusion product over every set. -/
theorem isFusionProductSection_filter (v : pairCohomology A B) (V : Set (PairPoint M X)) :
    IsFusionProductSection A B (fun y => v.filter fun p => y ∈ closure (pairStratum p.1 p.2)) V :=
  fun _ _ => ⟨v, .of_forall fun _ => rfl⟩

/-- On a smaller open set only the values there matter. -/
theorem IsFusionProductSection.congr (h : IsFusionProductSection A B f V) (hW : IsOpen W)
    (hWV : W ⊆ V) (hfg : Set.EqOn f g W) : IsFusionProductSection A B g W := fun y hy =>
  (h y (hWV hy)).imp fun v hv => by
    filter_upwards [hv, hW.mem_nhds hy] with z hz hzW
    rw [← hfg hzW, hz]

/-- The sum of two sections of the fusion product. -/
theorem IsFusionProductSection.add (hf : IsFusionProductSection A B f V)
    (hg : IsFusionProductSection A B g V) : IsFusionProductSection A B (f + g) V := fun y hy => by
  obtain ⟨v, hv⟩ := hf y hy
  obtain ⟨w, hw⟩ := hg y hy
  refine ⟨v + w, ?_⟩
  filter_upwards [hv, hw] with z hz hz'
  rw [Pi.add_apply, hz, hz', DFinsupp.filter_add]

/-- A multiple of a section of the fusion product. -/
theorem IsFusionProductSection.smul (r : k) (hf : IsFusionProductSection A B f V) :
    IsFusionProductSection A B (r • f) V := fun y hy => by
  obtain ⟨v, hv⟩ := hf y hy
  refine ⟨r • v, ?_⟩
  filter_upwards [hv] with z hz
  rw [Pi.smul_apply, hz, DFinsupp.filter_smul]

omit [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] in
/-- The exchange of the components of a vector at a point of `Gr_{T,X²}`. -/
theorem exchangeFactors_filter (v : pairCohomology A B) (y : PairPoint M X) :
    exchangeFactors A B (v.filter fun p => y.exchange ∈ closure (pairStratum p.1 p.2)) =
      (exchangeFactors A B v).filter fun p => y ∈ closure (pairStratum p.1 p.2) := by
  refine DFinsupp.ext fun q => (exchangeFactors_apply _ q).trans ?_
  rw [DFinsupp.filter_apply, DFinsupp.filter_apply, exchangeFactors_apply]
  have hq : y.exchange ∈ closure (pairStratum q.swap.1 q.swap.2) ↔
    y ∈ closure (pairStratum q.1 q.2) := PairPoint.exchange_mem_closure_iff
  by_cases h : y ∈ closure (pairStratum q.1 q.2)
  · rw [if_pos h, if_pos (hq.2 h)]
  · rw [if_neg h, if_neg (h ∘ hq.1), map_zero]

/-- **The exchange takes horizontal sections to horizontal sections.** -/
theorem IsFusionProductSection.exchange (h : IsFusionProductSection A B f V) :
    IsFusionProductSection B A (fun y => exchangeFactors A B (f y.exchange))
      (PairPoint.exchange ⁻¹' V) := by
  intro y hy
  obtain ⟨v, hv⟩ := h _ hy
  refine ⟨exchangeFactors A B v, ?_⟩
  filter_upwards [PairPoint.continuous_exchange.continuousAt.eventually hv] with z hz
  rw [hz, exchangeFactors_filter]

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- An isomorphism of convolutions which over two equal points of the curve is the exchange of the
values of sections of the fusion product is the plain symmetry. -/
theorem eq_of_map_eq_exchangeFactors (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left]
    {c c' : convolve A B ≅ convolve B A}
    (hc : ∀ (v : pairCohomology A B) (y : PairPoint M X), y.coordinate false = y.coordinate true →
      (TorusSatakeCat.deRhamCohomology.map c.hom).hom (pairToConvolution A B
          (v.filter fun p => y ∈ closure (pairStratum p.1 p.2))) =
        (TorusSatakeCat.deRhamCohomology.map c'.hom).hom (pairToConvolution A B
          (v.filter fun p => y ∈ closure (pairStratum p.1 p.2)))) : c = c' := by
  refine Iso.ext (deRhamCohomology_map_injective (ModuleCat.hom_ext (LinearMap.ext fun w => ?_)))
  obtain ⟨w, rfl⟩ := pairToConvolution_surjective A B w
  suffices h : (TorusSatakeCat.deRhamCohomology.map c.hom).hom ∘ₗ pairToConvolution A B =
      (TorusSatakeCat.deRhamCohomology.map c'.hom).hom ∘ₗ pairToConvolution A B from
    LinearMap.congr_fun h w
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => ?_
  obtain ⟨y, hy, hyy⟩ := exists_mem_closure_coordinate_eq (X := X) p.1 p.2
  have hv : DFinsupp.filter (fun p => y ∈ closure (pairStratum p.1 p.2)) (lof k _ _ p v) =
    (lof k _ _ p v : pairCohomology A B) := DFinsupp.filter_single_pos _ _ hy
  have := hc (lof k _ _ p v) y hyy
  rw [hv] at this
  exact this

end LanglandsStatement

end
