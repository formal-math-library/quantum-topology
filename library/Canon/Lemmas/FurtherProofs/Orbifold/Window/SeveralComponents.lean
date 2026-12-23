/-
Regular perturbations of the equation of anti-self-duality on a four-orbifold whose ends have slices
with several components.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Components
import Canon.Lemmas.FurtherProofs.Orbifold.Window.SymmetricEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Automorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SliceParts

/-!
# Slices with several components

The slices of the ends of a four-orbifold may have several components.  The automorphisms which are
gauge transformations over a set are symmetries of the slices.  If all connections which are
reducible over a region have such automorphisms, then perturbations by twin traces between two given
times of the ends make all solutions of dimension at most one regular.

## Main result

* `FurtherProofs.Orbifold.exists_isRegularTo_of_innerOver`
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

section Component

variable {N : SliceDatum (𝓡 3)} (l : ConnectedComponents N.Slice)

/-- Components are those of points. -/
private theorem exists_componentPart_eq :
    ∃ x, (N.componentPart l : Set N.Slice) = connectedComponent x := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe l
  exact ⟨x, connectedComponents_preimage_singleton⟩

/-- The part of a region over a component. -/
private theorem isPreconnected_component {R : Set N.Slice}
    (h : ∀ x, IsPreconnected (R ∩ connectedComponent x)) :
    IsPreconnected {y | N.inclusion l y ∈ R} := by
  obtain ⟨x, hx⟩ := exists_componentPart_eq l
  have h1 : IsPreconnected (Subtype.val ⁻¹' R : Set (N.componentPart l)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    exact ((Subtype.image_preimage_coe _ R).trans (inter_comm _ _)).symm ▸ hx ▸ h x
  exact h1

/-- The components are regular slices. -/
private theorem isMorse_component (hl : N.term.IsLocal) (hr : N.term.IsRegular)
    [Nonempty N.CriticalClass] (h : ∀ x, (N.component l).perturbation.problem.IsRegularTo
      {z | z.2 ∈ (N.component l).cylinder.withLimits x} 2) : (N.component l).IsMorse :=
  have hr := SliceDatum.isRegular_component hl hr l
  { connectedSpace := inferInstance
    finite := (N.component l).term.finite_criticalClass hr
    isRegular := hr
    isRegularTo := fun _ _ z hz L hL hF hk => h _ z hz L hL hF (hk.trans (by norm_num)) }

/-- Reducible connections over a component have symmetries. -/
private theorem exists_carry_eq (hl : N.term.IsLocal) {R O : Set N.Slice}
    (h : ∀ a, N.bundle.IsConnection a → ∀ x,
      ¬N.bundle.IsIrreducibleOver (R ∩ connectedComponent x) a → ∃ u ∈ N.bundle.innerOver O,
        u x ≠ 1 ∧ ∃ c, ∃ h : N.bundle.IsTurn N.bundle u c, h.carry a = a)
    {a : (N.component l).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (N.component l).bundle.IsConnection a)
    (ha' : ¬(N.component l).bundle.IsIrreducibleOver {y | N.inclusion l y ∈ R} a) :
    ∃ u ∈ (N.component l).bundle.innerOver {y | N.inclusion l y ∈ O}, u ≠ 1 ∧
      ∃ c, ∃ h : (N.component l).bundle.IsTurn (N.component l).bundle u c, h.carry a = a := by
  have hj := N.isClopenPart_component l
  have h0 := SliceDatum.areLocalParts_inclusion hl
  obtain ⟨x, hx⟩ := exists_componentPart_eq l
  have hxl : x ∈ N.componentPart l := hx.superset mem_connectedComponent
  have h1 : Function.extend (N.inclusion l) a 0 ∘ N.inclusion l = a :=
    Function.extend_comp hj.injective _ _
  obtain ⟨u, hu, hux, c, hc, hca⟩ := h _ (hj.isConnection_extend ha) x fun h2 => ha' (by
    have h3 := h2.comp hj
    rw [h1] at h3
    convert h3 using 1
    ext y
    exact (and_iff_left (hx.subset y.2)).symm)
  have hu' := h0.mem_innerOver_iff.1 hu l
  obtain ⟨d, hd⟩ := (N.component l).bundle.exists_isTurn hu'.1
  refine ⟨_, hu', fun h2 => hux (congrFun h2 ⟨x, hxl⟩), d, hd, ?_⟩
  have h2 := h0.carry_comp hc hd (Function.extend (N.inclusion l) a 0)
  rwa [hca, h1, eq_comm] at h2

variable {U : Opens (RegularPart (𝓡 3) N.Slice)} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o} {R : Set N.Slice}

/-- Full parts meet each component. -/
private theorem nonempty_partOver (hU : IsFull U) : Nonempty (partOver U (N.componentPart l)) :=
  let ⟨_, x, _⟩ := (hU.partOver (O := N.componentPart l)).dense.nonempty; ⟨x⟩

/-- The restriction of a bundle with twin traces to a component. -/
private def twinComponent (Y : TwinBundle N.frame e R)
    (h : Nonempty (partOver U (N.componentPart l))) :
    TwinBundle (N.component l).frame (pullFrame e isLocalDiffeomorph_partInclusion)
      {y | N.inclusion l y ∈ R} := Y.onPart _ h

/-- Perturbations which are given on the components. -/
private theorem areRestrictions_of_isTerm [Fintype (ConnectedComponents N.Slice)]
    (hl : N.term.IsLocal) (h : ∀ l, Nonempty (partOver U (N.componentPart l)))
    {Y : TwinBundle N.frame e R}
    {π : ∀ l, List (ℝ × TwinData {y : partOver U (N.componentPart l) | N.inclusion l y.1.1 ∈ R})}
    {S : SliceTerm Y.bundle} (hS : Y.IsTerm (Finset.univ.toList.map fun l => (π l).map fun t =>
      (t.1, t.2.ofPart)).flatten S) {S' : ∀ l, SliceTerm (twinComponent l Y (h l)).bundle}
    (hS' : ∀ l, (twinComponent l Y (h l)).IsTerm (π l) (S' l)) :
    SliceTerm.AreRestrictions S' S N.inclusion := by
  have hj (l) : Y.bundle.toMetricBundle.IsClopenPart
      (twinComponent l Y (h l)).bundle.toMetricBundle (N.inclusion l) :=
    Y.bundle.toMetricBundle.isClopenPart_onPart (N.isClosed_componentPart l) inferInstance
  refine SliceTerm.areRestrictions_of_function
    (SliceDatum.areLocalParts_inclusion hl).areRestrictions.areParts
    (fun l => (hj l).isIdentification) fun a ha => ?_
  have h1 (f : ℝ × TwinData {y : U | y.1.1 ∈ R} → ℝ) : ((Finset.univ.toList.map fun l =>
      (π l).map fun t => (t.1, t.2.ofPart)).flatten.map f).sum =
        ∑ l, (((π l).map fun t => (t.1, t.2.ofPart)).map f).sum := by
    simp [List.map_flatten, List.sum_flatten, Function.comp_def]
  refine (hS.function_eq ha).trans ((h1 _).trans (Finset.sum_congr rfl fun l _ => ?_))
  exact (Y.eval_onPart (h l) (π l) a).symm.trans
    ((hS' l).function_eq ((hj l).isConnection_comp ha)).symm

end Component

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {κ : Type} [Finite κ] {ε : κ → ℝ}
  {N : κ → SliceDatum (𝓡 3)} {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends N ε}
  {U : ∀ k, Opens (RegularPart (𝓡 3) (N k).Slice)} {o : ∀ k, Manifold.Orientation (𝓡 3) (U k)}
  {e : ∀ k, OrientedFrame (o k)} {R O : ∀ k, Set (N k).Slice} {χ : ∀ k, (ℝ → U k) → ℝ}

/-- **Regular perturbations** by twin traces between two given times of the ends, whose slices may
have several components. -/
theorem exists_isRegularTo_of_innerOver (hN : ∀ k, (N k).term.IsRegular)
    (hN0 : ∀ k, Nonempty (N k).CriticalClass) (hNs : ∀ k, (N k).term.IsSmoothTerm)
    (hNl : ∀ k, (N k).term.IsLocal)
    (hN' : ∀ k l x, ((N k).component l).perturbation.problem.IsRegularTo
      {z | z.2 ∈ ((N k).component l).cylinder.withLimits x} 2)
    (hW : ∀ Z : Set M, IsClopenOnStrata I Z → Z.Nonempty → ∃ y ∈ Z, 0 < W.time y)
    (hM : IsSharp I M) (hν : HasIndexStep 2 I M) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hI' : ∀ x : M, HasSignChart 4 I x) (V : ∀ k, (N k).bundle.Trivialization (e k))
    (hχ : ∀ k, IsSign {y : U k | y.1.1 ∈ R k} (χ k)) (hU : ∀ k, IsFull (U k))
    (hU' : ∀ k x, ∃ y ∈ connectedComponent x, ∀ z : U k, z.1.1 ≠ y) (hR : ∀ k, IsOpen (R k))
    (hR' : ∀ k x, IsPreconnected (R k ∩ connectedComponent x))
    (hR0 : ∀ k x, (R k ∩ connectedComponent x).Nonempty)
    (hirr : ∀ k l a, (0 : SliceTerm ((N k).component l).bundle).IsCritical a →
      ((N k).component l).bundle.IsIrreducibleOver {y | (N k).inclusion l y ∈ R k} a)
    (hG : ∀ k, (N k).IsSymmetryGroup ((N k).bundle.innerOver (O k))) (hRO : ∀ k, R k ⊆ O k)
    (hred : ∀ k a, (N k).bundle.IsConnection a → ∀ x,
      ¬(N k).bundle.IsIrreducibleOver (R k ∩ connectedComponent x) a →
        ∃ u ∈ (N k).bundle.innerOver (O k), u x ≠ 1 ∧
          ∃ c, ∃ h : (N k).bundle.IsTurn (N k).bundle u c, h.carry a = a)
    {α β : ℝ} (hα : 1 / 4 < α) (hβ : α < β) :
    ∃ (φ b : ℝ → ℝ) (π : ∀ k, List (ℝ × TwinData {y : U k | y.1.1 ∈ R k})), ContDiff ℝ ∞ φ ∧
      ContDiff ℝ ∞ b ∧ (∀ t ≤ α, φ t = 0 ∧ b t = 0) ∧ (∀ t, β ≤ t → φ t = 1 ∧ b t = 0) ∧
        ∀ S : ∀ k, SliceTerm (N k).bundle,
          (∀ k, TwinBundle.IsTerm ⟨(N k).bundle, V k, χ k, hχ k⟩ (π k) (S k)) →
            ∀ P : Family F Unit, W.HasWindow φ b S P →
              ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1 := by
  have hO (c : Σ k, ConnectedComponents (N k).Slice) := nonempty_partOver c.2 (hU c.1)
  have hP (c : Σ k, ConnectedComponents (N k).Slice) := exists_componentPart_eq c.2
  obtain ⟨φ, b, π, hφ, hb, h1, h2, h3⟩ := exists_isRegularTo_of_isSymmetryGroup
    (W := W.components) (U := fun c => partOver (U c.1) ((N c.1).componentPart c.2))
    (e := fun c => pullFrame (e c.1) isLocalDiffeomorph_partInclusion)
    (R := fun c => {y | (N c.1).inclusion c.2 y ∈ R c.1})
    (χ := fun c y => χ c.1 fun t => partInclusion (y t))
    (G := fun c => ((N c.1).component c.2).bundle.innerOver {y | (N c.1).inclusion c.2 y ∈ O c.1})
    (fun c => isMorse_component c.2 (hNl c.1) (hN c.1) (hN' c.1 c.2))
    (fun c => SliceDatum.isSmoothTerm_component (hNs c.1) c.2)
    (fun c s t z hz L hL hF hk => hN' c.1 c.2 _ z hz L hL hF (hk.trans (by norm_num)))
    hW hM hν hI hI' (fun c => (V c.1).onPart _ (hO c))
    (fun c => (hχ c.1).comp isLocalDiffeomorph_partInclusion fun _ hx => hx)
    (fun c => (hU c.1).partOver) (fun c => have ⟨x, hx⟩ := hP c; have ⟨y, hy, h⟩ := hU' c.1 x
      ⟨⟨y, hx.superset hy⟩, fun z hz => h (partInclusion z) (congrArg Subtype.val hz)⟩)
    (fun c => (hR c.1).preimage continuous_subtype_val)
    (fun c => isPreconnected_component c.2 (hR' c.1))
    (fun c => have ⟨x, hx⟩ := hP c; have ⟨y, hy, h⟩ := hR0 c.1 x; ⟨⟨y, hx.superset h⟩, hy⟩)
    (fun c => hirr c.1 c.2)
    (fun c => (hG c.1).component (hNl c.1) fun _ => hN0 c.1)
    (fun c u ⟨hu, v, hv⟩ => ⟨hu, v, fun x hx => hv x (hRO c.1 hx)⟩)
    (fun c a => exists_carry_eq c.2 (hNl c.1) (hred c.1)) hα hβ
  have (k : κ) := Fintype.ofFinite (ConnectedComponents (N k).Slice)
  refine ⟨φ, b, fun k => (Finset.univ.toList.map fun l => (π ⟨k, l⟩).map fun t =>
    (t.1, t.2.ofPart)).flatten, hφ, hb, h1, h2, fun S hS P hP x => ?_⟩
  let Y (k : κ) : TwinBundle (N k).frame (e k) (R k) := ⟨(N k).bundle, V k, χ k, hχ k⟩
  choose S' hS' using fun c : Σ k, ConnectedComponents (N k).Slice =>
    (twinComponent c.2 (Y c.1) (hO c)).exists_isTerm (π c)
  have hr (k : κ) : SliceTerm.AreRestrictions (fun l => S' ⟨k, l⟩) (S k) (N k).inclusion :=
    areRestrictions_of_isTerm (hNl k) (fun l => hO ⟨k, l⟩) (hS k) fun l => hS' ⟨k, l⟩
  have h4 : W.components.HasWindow φ b S' P :=
    ⟨hP.metric_eq, hP.term_eq_zero, fun {A c t} y hA ht => by
      have h5 := (W.toEnd c.1).isConnection_slice hA ht
      exact (hP.term_map ((N c.1).inclusion c.2 y) hA ht).trans (congrArg liftForm
        (congrArg₂ (fun p q => φ (ε c.1 * t) • p + b (ε c.1 * t) • q)
          (congrFun ((SliceDatum.areLocalParts_component hNl).toFun_comp c h5) y).symm
          (congrFun ((hr c.1).toFun_comp c.2 h5) y).symm))⟩
  have h5 := h3 S' hS' P h4 fun c => SliceDatum.componentClass (hNl c.1) (x c.1) c.2
  rwa [W.withLimits_components] at h5

end FurtherProofs.Orbifold
