/-
The moduli space of flat SU(n)-connections is connected and its flat bundles are trivial.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.FlatSection
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Lowering
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Tube
import Canon.Lemmas.Gauge.SpecialUnitaryConnected

/-!
# Flat bundles over the moduli space

Squares of tuples can be pushed into every neighbourhood of the tuples with a given central value at
the relator, in genus at least two.  So these tuples form a connected space, whose flat bundles are
trivial, and so do their conjugacy classes.

## Main results

* `FurtherTheory.Faithful.hasLowering_relator`: squares can be pushed to the tuples of the relator.
* `FurtherTheory.Faithful.connectedSpace_moduli`: the moduli space is connected.
* `FurtherTheory.Faithful.isFlatAcyclic_moduli`: flat bundles over the moduli space are trivial.
* `FurtherTheory.Faithful.connectedSpace_irreducibleModuli` and
  `FurtherTheory.Faithful.isFlatAcyclic_irreducibleModuli`: the same for the irreducible locus, when
  every representation is irreducible.
-/

open Filter Topology Matrix FlatConnection Set QuantumRep.SUn
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {A : Type*} [CommGroup A]

/-- The tuples form a simply connected space. -/
theorem simplyConnectedSpace_tuple : SimplyConnectedSpace (Tuple g n) := by
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup n
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨⟨⟨1⟩, fun x y => ⟨Path.pi fun i => PathConnectedSpace.somePath (x i) (y i)⟩⟩,
    fun x y => ⟨fun p q => ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  exact congrArg _ (funext fun i => Subsingleton.elim _ _)

/-- The tuples form a locally path connected space. -/
theorem locallyPathConnectedSpace_tuple : LocallyPathConnectedSpace (Tuple g n) := by
  have h (a : Tuple g n) : map (moved a) (𝓝 0) = 𝓝 a := by
    obtain ⟨coord, h0, h1, h2, -, -⟩ := exists_tupleCoord a
    refine le_antisymm ?_ fun s hs => ?_
    · exact (Relator.continuous_moved continuous_const continuous_id).tendsto' 0 a (moved_zero a)
    · have h3 : Tendsto (fun b => coord (values b)) (𝓝 a) (𝓝 0) := by
        have := h1.self_of_nhds.continuousAt.tendsto.comp continuous_values.continuousAt.tendsto
        rwa [h0] at this
      filter_upwards [h2, h3 hs] with b hb hb'
      have h4 : moved a (coord (values b)) ∈ s := hb'
      rwa [hb] at h4
  refine .of_bases (fun a => h a ▸ Metric.nhds_basis_ball.map _) fun a r hr => ?_
  exact ((convex_ball _ r).isPathConnected ⟨0, Metric.mem_ball_self hr⟩).image
    (Relator.continuous_moved continuous_const continuous_id)

/-- **Squares of tuples can be pushed to the tuples of a central value of the relator.** -/
theorem hasLowering_relator (hg : 2 ≤ g) (hn : 0 < n) (d : ZMod n) :
    HasLowering {a : Tuple g n | FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) =
      (specialUnitaryCentre n d).1} :=
  fun _ hO hRO => Relator.exists_lowered hg hn rfl hO hRO

/-- A space embedded onto a set without flat bundles has none. -/
theorem IsFlatAcyclic.of_isEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) (h : IsFlatAcyclic A (range f)) :
    IsFlatAcyclic A (univ : Set X) := by
  intro c hc
  obtain hX | hX := isEmpty_or_nonempty X
  · exact ⟨fun _ => 1, fun x => isEmptyElim x⟩
  have hs := Function.leftInverse_invFun hf.injective
  obtain ⟨b, hb⟩ := h (fun p q => c (Function.invFun f p) (Function.invFun f q)) <| by
    rintro _ ⟨x, rfl⟩
    obtain ⟨O, hO, hOc⟩ := hc x (mem_univ x)
    rw [nhdsWithin_univ] at hO
    refine ⟨f '' O, hf.map_nhds_eq x ▸ image_mem_map hO, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
    simp only [hs _]
    exact hOc p hp q hq r hr
  refine ⟨fun x => b (f x), ?_⟩
  have h := hb.comp (W := univ) hf.continuous.continuousOn fun x _ => mem_range_self x
  simpa only [hs _] using h

/-- The representations with a given central holonomy, given by their values on the generators of
the surface group. -/
theorem isEmbedding_generators : IsEmbedding
    fun (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (x : Fin g × Fin 2) =>
      ρ.1 (some x) := by
  refine ⟨?_, fun ρ ρ' h => Subtype.ext (funext fun o => ?_)⟩
  · refine IsInducing.of_comp (g := fun (a : Tuple g n) (o : Option (Fin g × Fin 2)) =>
      o.elim (specialUnitaryCentre n d).1 a) (continuous_pi fun x =>
        (continuous_apply (some x)).comp continuous_subtype_val) (continuous_pi fun o => ?_) ?_
    · cases o with
      | none => exact continuous_const
      | some x => exact continuous_apply x
    · convert IsInducing.subtypeVal using 1
      funext ρ o
      cases o with
      | none => exact ρ.2.2.symm
      | some x => rfl
  · cases o with
    | none => exact ρ.2.2.trans ρ'.2.2.symm
    | some x => exact congrFun h x

/-- The values of the representations on the generators are the tuples with the given value at the
relator. -/
theorem range_generators : range
    (fun (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (x : Fin g × Fin 2) =>
      ρ.1 (some x)) = {a : Tuple g n | FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) =
        (specialUnitaryCentre n d).1} := by
  have hm (ρ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ)
      (w : FreeGroup (Fin g × Fin 2)) :
      FreeGroup.lift ρ (FreeGroup.map some w) = FreeGroup.lift (fun x => ρ (some x)) w :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift ρ).comp (FreeGroup.map some))
      (FreeGroup.lift fun x => ρ (some x)) fun x => by simp) w
  ext a
  constructor
  · rintro ⟨ρ, rfl⟩
    have h := ρ.2.1 _ (mem_insert _ _)
    rwa [map_mul, map_inv, FreeGroup.lift_apply_of, hm, mul_inv_eq_one, ρ.2.2] at h
  · intro ha
    refine ⟨⟨fun o => o.elim (specialUnitaryCentre n d).1 a, ?_, rfl⟩, rfl⟩
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, hm, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.2 ha
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      show (specialUnitaryCentre n d).1 * a x * (specialUnitaryCentre n d).1⁻¹ * (a x)⁻¹ = 1
      rw [← Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 (a x), mul_inv_cancel_right,
        mul_inv_cancel]

attribute [local instance] compactSpace_variety simplyConnectedSpace_tuple
  locallyPathConnectedSpace_tuple

/-- **The representations with a given central holonomy form a connected space.** -/
theorem connectedSpace_variety (hg : 2 ≤ g) (hn : 0 < n) :
    ConnectedSpace (centralHolonomyVariety g _ (specialUnitaryCentre n d)) := by
  have h := hasLowering_relator hg hn d
  rw [← range_generators] at h
  have h := h.isConnected (isCompact_range isEmbedding_generators.continuous).isClosed
  rw [← image_univ] at h
  rw [connectedSpace_iff_univ]
  exact ⟨h.nonempty.of_image, isEmbedding_generators.isInducing.isPreconnected_image.1 h.2⟩

/-- Flat bundles over the representations with a given central holonomy are trivial. -/
theorem isFlatAcyclic_variety (hg : 2 ≤ g) (hn : 0 < n) : IsFlatAcyclic A
    (univ : Set (centralHolonomyVariety g _ (specialUnitaryCentre n d))) := by
  have h := hasLowering_relator hg hn d
  rw [← range_generators] at h
  exact .of_isEmbedding isEmbedding_generators
    (h.isFlatAcyclic (isCompact_range isEmbedding_generators.continuous))

/-- **The moduli space is connected.** -/
theorem connectedSpace_moduli (hg : 2 ≤ g) (hn : 0 < n) :
    ConnectedSpace (SpecialUnitaryModuli g n d) := by
  have := connectedSpace_variety (d := d) hg hn
  exact isOpenQuotientMap_mk.surjective.connectedSpace isOpenQuotientMap_mk.continuous

/-- **Flat bundles over the moduli space are trivial.** -/
theorem isFlatAcyclic_moduli (hg : 2 ≤ g) (hn : 0 < n) :
    IsFlatAcyclic A (univ : Set (SpecialUnitaryModuli g n d)) := by
  refine (isFlatAcyclic_variety hg hn).of_isOpenMap isOpenQuotientMap_mk.continuous
    isOpenQuotientMap_mk.isOpenMap isOpenQuotientMap_mk.surjective fun m => ?_
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective m
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup n
  convert isPreconnected_range (f := fun k => ConjAct.toConjAct k • ρ)
    (continuous_conj.comp (continuous_id.prodMk continuous_const)) using 1
  ext ρ'
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Where every representation is irreducible, the irreducible locus is connected. -/
theorem connectedSpace_irreducibleModuli (hg : 2 ≤ g) (hn : 0 < n)
    (h : irreducibleModuli g n d = univ) : ConnectedSpace (irreducibleModuli g n d) := by
  have := connectedSpace_moduli (d := d) hg hn
  rw [h]
  exact (Homeomorph.Set.univ _).symm.surjective.connectedSpace
    (Homeomorph.Set.univ _).symm.continuous

/-- Where every representation is irreducible, flat bundles over the irreducible locus are
trivial. -/
theorem isFlatAcyclic_irreducibleModuli (hg : 2 ≤ g) (hn : 0 < n)
    (h : irreducibleModuli g n d = univ) :
    IsFlatAcyclic A (univ : Set (irreducibleModuli g n d)) := by
  refine .of_isEmbedding IsEmbedding.subtypeVal ?_
  rw [Subtype.range_coe, h]
  exact isFlatAcyclic_moduli hg hn

end FurtherTheory.Faithful
