/-
Inner pairs of a capped surface with the generators of chosen Spin^c structures.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Selection
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.PairBridge
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.RealisedPairs

/-!
# Chosen generators of inner pairs

A pair of circle families inside the surface of a capped balanced diagram is realised by balanced
diagrams with this surface and these circles.  A generator of the pair is chosen when its crossings
have a structure in `O` in every such diagram.  Two inner pairs are related when they are realised
together and then have selected partners on these generators; the relation is traced through the
moves.  When classes of crossings depend on the curves only, the chosen generators of a pair are
closed and have partners on a capping of each realisation.

## Main definitions

* `FurtherTheory.SuturedGraded.pairIn`: the chosen generators of a pair.
* `FurtherTheory.SuturedGraded.RelatedIn`: the relation of inner pairs.

## Main results

* `FurtherTheory.SuturedGraded.isClassClosed_pairIn`: the chosen generators are closed.
* `FurtherTheory.SuturedGraded.exists_capping_pairIn`: they have partners on a capping.
-/

open Set Function HeegaardFloer FloerAnalysis FarFloer.Sutured FarFloer.Sutured.Nodes
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram)
open FarFloer.Based.Isotopy (withCircles)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D E : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {O : Set γ.Spinc}

/-- The generators of an inner pair whose crossings have chosen structures. -/
def pairIn (O : Set γ.Spinc) {p : CirclePair (cappedDiagram C hs)}
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) :
    Set (withCircles hp.lower hp.upper hp.crosses).Generator :=
  {z | ∀ E, IsRealisedBy p E → ∀ q : Fin D.size → C.Closed,
    (SymmetricProductSpace.mk q : SymmetricProductSpace C.Closed D.size) = z.1 →
      ∀ s, E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ q)) s → s ∈ O}

/-- Both pairs are inner; one is realised if and only if the other is, and then their chosen
generators are selected partners in both directions. -/
def RelatedIn (O : Set γ.Spinc) (p q : CirclePair (cappedDiagram C hs)) : Prop :=
  ∃ (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q),
    ((∃ E, IsRealisedBy p E) ↔ ∃ E, IsRealisedBy q E) ∧
      ∀ E, IsRealisedBy p E →
        HasSelectedPartners (withCircles hp.lower hp.upper hp.crosses)
            (withCircles hq.lower hq.upper hq.crosses) (pairIn O hp) (pairIn O hq) ∧
          HasSelectedPartners (withCircles hq.lower hq.upper hq.crosses)
            (withCircles hp.lower hp.upper hp.crosses) (pairIn O hq) (pairIn O hp)

variable {p q r : CirclePair (cappedDiagram C hs)}

/-- The relation is symmetric. -/
theorem RelatedIn.symm (h : RelatedIn O p q) : RelatedIn O q p := by
  obtain ⟨hp, hq, hiff, hrel⟩ := h
  refine ⟨hq, hp, hiff.symm, fun E hE => ?_⟩
  obtain ⟨E', hE'⟩ := hiff.2 ⟨E, hE⟩
  exact (hrel E' hE').symm

/-- The relation is transitive. -/
theorem RelatedIn.trans (h : RelatedIn O p q) (h' : RelatedIn O q r) :
    RelatedIn O p r := by
  obtain ⟨hp, hq, hiff, hrel⟩ := h
  obtain ⟨_, hr, hiff', hrel'⟩ := h'
  refine ⟨hp, hr, hiff.trans hiff', fun E hE => ?_⟩
  obtain ⟨h₁, h₂⟩ := hrel E hE
  obtain ⟨E', hE'⟩ := hiff.1 ⟨E, hE⟩
  obtain ⟨h₁', h₂'⟩ := hrel' E' hE'
  exact ⟨h₁.trans h₁', h₂'.trans h₂⟩

/-- **Equal classes give the same chosen generators**: of pairs that are realised together. -/
theorem pairIn_iff_of_classes (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q)
    (hiff : (∃ E, IsRealisedBy p E) ↔ ∃ E, IsRealisedBy q E)
    (x : (withCircles hp.lower hp.upper hp.crosses).Generator)
    (v : (withCircles hq.lower hq.upper hq.crosses).Generator) {r r' : Fin D.size → C.Closed}
    (hr : (SymmetricProductSpace.mk r : SymmetricProductSpace C.Closed D.size) = x.1)
    (hr' : (SymmetricProductSpace.mk r' : SymmetricProductSpace C.Closed D.size) = v.1)
    (h : ∀ E E', IsRealisedBy p E → IsRealisedBy q E' → ∀ s s',
      E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r)) s →
      E'.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r')) s' → s = s') :
    x ∈ pairIn O hp ↔ v ∈ pairIn O hq := by
  have hrange : ∀ {u u' : Fin D.size → C.Closed},
      (SymmetricProductSpace.mk u : SymmetricProductSpace C.Closed D.size) =
        SymmetricProductSpace.mk u' →
      range (D.inclusion ∘ C.map.symm ∘ u) = range (D.inclusion ∘ C.map.symm ∘ u') :=
    fun {u u'} huu => by
      rw [← comp_assoc, range_comp, range_eq_of_mk_eq huu, ← range_comp, comp_assoc]
  constructor
  · intro hx E' hE' u hu s' hs'
    obtain ⟨E, hE⟩ := hiff.2 ⟨E', hE'⟩
    obtain ⟨s, hs⟩ := exists_hasClassAt_pair hp hE x hr
    rw [hrange (hu.trans hr'.symm)] at hs'
    exact h E E' hE hE' s s' hs hs' ▸ hx E hE r hr s hs
  · intro hv E hE u hu s hs
    obtain ⟨E', hE'⟩ := hiff.1 ⟨E, hE⟩
    obtain ⟨s', hs'⟩ := exists_hasClassAt_pair hq hE' v hr'
    rw [hrange (hu.trans hr.symm)] at hs
    exact (h E E' hE hE' s s' hs hs').symm ▸ hv E' hE' r' hr' s' hs'

variable (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
  A.HasClassAt P s → B.HasClassAt P s)

include hfield

/-- A generator of an inner pair is chosen exactly when the generator with the same crossings of
a realisation is. -/
theorem mem_pairIn_iff [Nonempty E.Surface]
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (hE : IsRealisedBy p E)
    {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} {K₀ : Set E.Surface} {C₀ : E.Capping K₀}
    {f : C.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C₀.Closed}
    (he : ∀ x, D.inclusion (e x) = E.inclusion x)
    (hpt : ∀ x ∈ C₀.map.source, e x ∈ C.map.source ∧ C₀.map x = f (C.map (e x)))
    (z : (withCircles hp.lower hp.upper hp.crosses).Generator) (x : E.Generator)
    (hzx : SymmetricProductSpace.points (C₀.generatorEquiv x).1 =
      (SymmetricProductSpace.points z.1).map f) :
    z ∈ pairIn O hp ↔ x ∈ generatorsIn O E := by
  obtain ⟨r, hr⟩ := SymmetricProductSpace.mk_surjective (x : E.SymProduct)
  obtain ⟨σ, -, hσ, -, hrinj⟩ := E.exists_perm_mem_circles hr
  have hrs : ∀ k, r k ∈ C₀.map.source := fun k => C₀.lower_mem_source _ (hσ k)
  have hP : ∀ q : Fin D.size → C.Closed,
      (SymmetricProductSpace.mk q : SymmetricProductSpace C.Closed D.size) = z.1 →
        range (D.inclusion ∘ C.map.symm ∘ q) = range (E.inclusion ∘ r) := by
    intro q hq
    have hq' : range q = range fun k => C.map (e (r k)) := by
      refine (show Injective (f : C.Closed → C₀.Closed) from f.injective).image_injective ?_
      rw [← range_comp, ← range_comp]
      ext y
      have h1 : y ∈ SymmetricProductSpace.points (C₀.generatorEquiv x).1 ↔
          ∃ k, C₀.map (r k) = y := by
        rw [BalancedDiagram.Capping.coe_generatorEquiv, ← hr]
        show y ∈ (SymmetricProductSpace.points (SymmetricProductSpace.mk r)).map C₀.map ↔ _
        simp [Multiset.mem_map, SymmetricProductSpace.mem_points_mk]
      have h2 : y ∈ (SymmetricProductSpace.points z.1).map f ↔ ∃ k, f (q k) = y := by
        rw [← hq]
        simp [Multiset.mem_map, SymmetricProductSpace.mem_points_mk]
      rw [hzx, h2] at h1
      exact h1.trans (exists_congr fun k => by rw [(hpt _ (hrs k)).2]; rfl)
    rw [← comp_assoc, range_comp (D.inclusion ∘ C.map.symm), hq', ← range_comp]
    refine congrArg range (funext fun k => ?_)
    show D.inclusion (C.map.symm (C.map (e (r k)))) = E.inclusion (r k)
    rw [C.map.left_inv (hpt _ (hrs k)).1, he]
  refine ⟨fun hz s hs => ?_, fun hx E' hE' q hq s hcl => ?_⟩
  · obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective z.1
    exact hz E hE q hq s ⟨x, r, hr, (hP q hq).symm, hs⟩
  · have hsame : E'.SameCurves E :=
      ⟨hE.range_inclusion.trans hE'.range_inclusion.symm, hE.lower.trans hE'.lower.symm,
        hE.upper.trans hE'.upper.symm⟩
    obtain ⟨x', r', hr', hrr, hs⟩ := hfield hsame hcl
    obtain ⟨-, -, -, -, hinj⟩ := E.exists_perm_mem_circles hr'
    rw [hP q hq, range_comp, range_comp] at hrr
    obtain rfl : x' = x := Subtype.ext (hr'.symm.trans
      ((SmallIsotopy.mk_eq_mk_of_range_eq hinj hrinj
        (E.isEmbedding.injective.image_injective hrr)).trans hr))
    exact hx s hs

/-- **The chosen generators of an inner pair are closed** under the hat classes. -/
theorem isClassClosed_pairIn (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) :
    IsClassClosed (pairIn O hp) := by
  by_cases hex : ∃ E, IsRealisedBy p E
  swap
  · exact fun u v _ _ => iff_of_true (fun E hE => absurd ⟨E, hE⟩ hex)
      fun E hE => absurd ⟨E, hE⟩ hex
  obtain ⟨E, hE⟩ := hex
  have hs' := hE.size_pos
  have : Nonempty E.Surface := ⟨E.lower ⟨0, hs'⟩ 1⟩
  obtain ⟨e, C₀, f, he, hpt, hf, -⟩ := exists_capping_of_isRealisedBy hp hE hs' isCompact_empty
    fun x hx => absurd hx (notMem_empty x)
  obtain ⟨g, hg, hcl⟩ := exists_generator_image (P := withCircles hp.lower hp.upper hp.crosses)
    (Q := cappedDiagram C₀ hs') f hf.2.1 hf.2.2.1
  intro u v φ _
  obtain ⟨ψ⟩ := hcl u v φ
  obtain ⟨x, hx⟩ := C₀.generatorEquiv.surjective (g u)
  obtain ⟨y, hy⟩ := C₀.generatorEquiv.surjective (g v)
  rw [mem_pairIn_iff hfield hp hE he hpt u x (by rw [hx]; exact hg u),
    mem_pairIn_iff hfield hp hE he hpt v y (by rw [hy]; exact hg v)]
  rw [← hx, ← hy] at ψ
  obtain ⟨s, hsx, hsy⟩ := exists_isGeneratorSpinc_of_capped_class C₀ ψ
  exact mem_generatorsIn_congr hsx hsy

/-- **The bridge to a capping of a realisation.**  The chosen generators of an inner pair and
those of the realising diagram on a suitable capping are selected partners in both directions. -/
theorem exists_capping_pairIn [Nonempty E.Surface]
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (hE : IsRealisedBy p E)
    (hs' : 0 < E.size) {K₀ : Set E.Surface} (hK₀ : IsCompact K₀)
    (hsrc : ∀ x ∈ K₀, E.inclusion x ∈ D.inclusion '' C.map.source) :
    ∃ C₀ : E.Capping K₀,
      HasSelectedPartners (withCircles hp.lower hp.upper hp.crosses) (cappedDiagram C₀ hs')
          (pairIn O hp) (cappedIn O C₀ hs') ∧
        HasSelectedPartners (cappedDiagram C₀ hs') (withCircles hp.lower hp.upper hp.crosses)
          (cappedIn O C₀ hs') (pairIn O hp) := by
  obtain ⟨e, C₀, f, he, hpt, hf, hadm⟩ := exists_capping_of_isRealisedBy hp hE hs' hK₀ hsrc
  refine ⟨C₀, hasSelectedPartners_of_isPointedDiffeomorphism f hp.admissible hadm hf
    (isClassClosed_pairIn hfield hp) (isClassClosed_cappedIn C₀ hs') fun z w hzw => ?_⟩
  obtain ⟨x, rfl⟩ := C₀.generatorEquiv.surjective w
  rw [mem_pairIn_iff hfield hp hE he hpt z x hzw]
  exact C₀.generatorEquiv.injective.mem_set_image.symm

end FurtherTheory.SuturedGraded

end
