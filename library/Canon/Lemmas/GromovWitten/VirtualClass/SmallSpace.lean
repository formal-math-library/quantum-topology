/-
The space of stable maps to the sphere as a space in `Type`.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Euler
import Canon.Lemmas.GromovWitten.VirtualClass.FibreUnique
import Canon.Lemmas.GromovWitten.VirtualClass.RegularValue

/-!
# The small copy of the space of stable maps

The isomorphism classes of stable maps are a type in the second universe.  A stable map is, up to
isomorphism, a map on a representative of the class of a stable curve, its domain with the points
over three values as further marked points.  So the classes form a small type, and there is a copy
of the space of stable maps in `Type`, with the action of the multiplicative group.  On it the
equivariant cohomology is defined.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.SmallModuli`: the space of stable maps as a space in `Type`.
* `GromovWitten.FixedMaps.StableMap.toSmallModuli`: the equivariant homeomorphism to it.
-/

open Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section Constant

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  {f : Y → OnePoint ℂ}

/-- A holomorphic map of a compact surface takes a value only finitely often on the components on
which it is not constant. -/
theorem finite_preimage_not_const (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (a : ℂ) :
    {x | (¬ ∀ y ∈ connectedComponent x, f y = f x) ∧ f x = a}.Finite := by
  have hm : RiemannSurface.MeromorphicOn (fun y => coordinate (f y) - a) univ := fun y _ =>
    (order_coordinate hf y).1.sub (MeromorphicAt.const _ _)
  refine (finite_order_ne_zero hm (isClopen_setOf_not_const f).1 fun x hx h =>
    hx (eq_of_order_sub_eq_top hf h)).subset fun x hx => ⟨hx.1, fun h0 => ?_⟩
  obtain ⟨c, hc0, hc⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm x trivial)).2 h0
  have h1 := ((mdifferentiableAt_coordinate (hf x) (hx.2.trans_ne (coe_ne_infty a))).sub
    (mdifferentiableAt_const (c := a))).continuousAt
  have h2 := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h2
  refine hc0 (tendsto_nhds_unique hc ?_)
  exact ((h1.tendsto.comp h2).mono_left (nhdsWithin_le_nhds (s := {chartAt ℂ x x}ᶜ))).mono_right
    (congrArg 𝓝 (show coordinate (f x) - a = 0 by rw [hx.2, coordinate_coe, sub_self])).le

/-- If only finitely many values are taken finitely often, the map is constant on components. -/
theorem const_of_finite_ncard_ne_zero (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (h : {q | (f ⁻¹' {q}).ncard ≠ 0}.Finite) (x : Y) : ∀ y ∈ connectedComponent x, f y = f x := by
  by_contra hx
  have hB : (f '' {x | ∀ y ∈ connectedComponent x, f y = f x}).Finite := by
    have := ChartedSpace.locallyConnectedSpace ℂ Y
    refine (finite_range fun K : ConnectedComponents Y => f K.out).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨ConnectedComponents.mk z, hz _ (ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _))⟩
  refine infinite_univ (α := ℂ) ?_
  refine ((h.union hB).preimage coe_injective.injOn).subset fun a _ => ?_
  by_cases ha : (a : OnePoint ℂ) ∈ f '' {x | ∀ y ∈ connectedComponent x, f y = f x}
  · exact Or.inr ha
  refine Or.inl fun h0 => ?_
  obtain ⟨y, hy, hya⟩ := exists_mem_connectedComponent_eq hf (by simpa using hx) (a : OnePoint ℂ)
  exact ((ncard_eq_zero ((finite_preimage_not_const hf a).subset fun z hz =>
    ⟨fun hzc => ha ⟨z, hzc, hz⟩, hz⟩)).1 h0).le hya

end Constant

namespace StableMap

variable {g n d : ℕ}

/-- Every stable map has a fibre curve over some three values; in degree zero these are values that
it does not take. -/
theorem exists_exists_isFibreCurve (f : StableMap g n d) :
    ∃ (q : Fin 3 → OnePoint ℂ) (C : StableNodalCurve g (n + 3 * d)), IsFibreCurve f q C := by
  have := f.curve.compactSpace
  rcases d.eq_zero_or_pos with rfl | hd
  · have hr : (range f.toFun).Finite := by
      have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
      refine (finite_range fun K : ConnectedComponents f.curve.carrier => f.toFun K.out).subset ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨ConnectedComponents.mk z, const_of_finite_ncard_ne_zero f.mdifferentiable
        f.finite_ncard_ne z _ (ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _))⟩
    have := hr.infinite_compl.to_subtype
    let q : Fin 3 → OnePoint ℂ := fun i => Infinite.natEmbedding ↥(range f.toFun)ᶜ i
    have hq : Injective q := fun i j h =>
      Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext h))
    obtain ⟨C, e, h1, h2, h3⟩ := f.exists_fibreCurve hq (x := fun p => p.2.elim0)
      (fun p => p.2.elim0) (fun p => p.2.elim0) fun i => by
        ext z
        exact ⟨fun hz => ((Infinite.natEmbedding ↥(range f.toFun)ᶜ i).2 ⟨z, hz⟩).elim,
          fun ⟨j, _⟩ => j.elim0⟩
    refine ⟨q, C, e, h1, h2, fun i => ?_⟩
    ext z
    exact ⟨fun hz => ((Infinite.natEmbedding ↥(range f.toFun)ᶜ i).2 ⟨z, hz⟩).elim,
      fun ⟨j, _⟩ => j.elim0⟩
  · have := f.finite_not_isRegularValue.infinite_compl.to_subtype
    refine ⟨fun i => Infinite.natEmbedding ↥{q | ¬ f.IsRegularValue q}ᶜ i,
      f.exists_isFibreCurve hd (fun i j h =>
        Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext h))) fun i =>
          not_not.1 (Infinite.natEmbedding ↥{q | ¬ f.IsRegularValue q}ᶜ i).2⟩

/-- The isomorphism classes of stable maps form a small type. -/
instance small_moduli : Small.{0} (Moduli g n d) := by
  obtain ⟨r, hr⟩ : ∃ r : StableNodalCurve.Moduli g (n + 3 * d) → StableNodalCurve g (n + 3 * d),
      ∀ y, StableNodalCurve.Moduli.mk (r y) = y := ⟨fun y => Quot.out y, Quot.out_eq⟩
  let R (p : Σ y, (r y).carrier → OnePoint ℂ) (f : StableMap g n d) : Prop :=
    ∃ e : RiemannSurface.Biholomorph (r p.1).carrier f.curve.carrier,
      Sym2.map e.toEquiv '' (r p.1).nodePairs = f.curve.nodePairs ∧
        (∀ i, e.toEquiv ((r p.1).mark (Fin.castAdd (3 * d) i)) = f.curve.mark i) ∧
          ∀ z, f.toFun (e.toEquiv z) = p.2 z
  have hR (f : StableMap g n d) : ∃ p, R p f := by
    obtain ⟨q, C, e, h1, h2, -⟩ := f.exists_exists_isFibreCurve
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 (hr (.mk C))
    refine ⟨⟨.mk C, fun z => f.toFun (e.toEquiv (a.toEquiv z))⟩, biholTrans a e, ?_, fun i => ?_,
      fun z => rfl⟩
    · rw [← h1, ← ha.1, ← image_comp]
      simp [biholTrans, Sym2.map_map, comp_def]
    · rw [← h2, ha.2]
      rfl
  choose p hp using fun x : Moduli g n d => hR x.out
  refine small_of_injective (f := p) fun x x' h => ?_
  obtain ⟨e, h1, h2, h3⟩ := hp x
  obtain ⟨e', h1', h2', h3'⟩ := h ▸ hp x'
  refine (Quotient.out_eq x).symm.trans ((toModuli_eq_iff.2 ⟨biholTrans (biholSymm e) e', ?_,
    fun i => ?_, fun z => ?_⟩).trans (Quotient.out_eq x'))
  · rw [← h1, ← h1', ← image_comp]
    simp [biholTrans, biholSymm, Sym2.map_map, comp_def]
  · rw [← h2, ← h2']
    simp [biholTrans, biholSymm]
  · simpa [biholTrans, biholSymm] using (h3' (e.toEquiv.symm z)).trans (h3 (e.toEquiv.symm z)).symm

variable (g n d) in
/-- **The space of stable maps** to the sphere as a space in `Type`. -/
abbrev SmallModuli : Type :=
  Shrink.{0} (Moduli g n d)

variable (g n d) in
/-- The homeomorphism to the small copy. -/
def toSmallModuli : Moduli g n d ≃ₜ SmallModuli g n d :=
  Shrink.homeomorph _

/-- The multiplicative group acts on the small copy as on the space of stable maps. -/
theorem toSmallModuli_smul (t : Unit → ℂˣ) (x : Moduli g n d) :
    toSmallModuli g n d (t • x) = t • toSmallModuli g n d x :=
  congrArg (fun y => equivShrink _ (t • y)) ((equivShrink _).symm_apply_apply x).symm

instance [ContinuousSMul (Unit → ℂˣ) (Moduli g n d)] :
    ContinuousSMul (Unit → ℂˣ) (SmallModuli g n d) where
  continuous_smul := (toSmallModuli g n d).continuous.comp
    (continuous_fst.smul ((toSmallModuli g n d).symm.continuous.comp continuous_snd))

instance [T2Space (Moduli g n d)] : T2Space (SmallModuli g n d) :=
  (toSmallModuli g n d).t2Space

instance [CompactSpace (Moduli g n d)] : CompactSpace (SmallModuli g n d) :=
  (toSmallModuli g n d).compactSpace

end StableMap

end GromovWitten.FixedMaps
