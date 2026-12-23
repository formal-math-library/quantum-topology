/-
Stable maps of Riemann surfaces with boundary to the resolved conifold and the brane of a torus
knot.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Lagrangian
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneRotation
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.SkeinCount.BoundaryTurn
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism

/-!
# Stable maps with boundary on the brane of a torus knot

The maps `u : (Σ, ∂Σ) → (X, L_(P,Q))` of compact nodal Riemann surfaces with boundary to the
resolved conifold `X` and the brane of the `(P, Q)` torus knot.  The circle acts on them through its
action on `X`, which preserves the brane, and the maps that it fixes are those whose isomorphism
class it does not change.

## Main definitions

* `GromovWitten.FixedMaps.BorderedCurve`: the domains, given by their normalisations.
* `GromovWitten.FixedMaps.BorderedMap`: the stable maps.
* `GromovWitten.FixedMaps.BorderedMap.IsIso`: isomorphisms of stable maps.
* `GromovWitten.FixedMaps.BorderedMap.Moduli`: the isomorphism classes.
* `GromovWitten.FixedMaps.BorderedMap.fixedLocus`: the classes that the circle fixes.
-/

open BorderedRiemannSurface Filter Function Set OnePoint SkeinsOnBranes Topology
open GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped ContDiff Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A map of a Riemann surface with boundary to a complex manifold is **holomorphic** if it is
continuous, and holomorphic at the interior points.  The manifold has charts in `E`. -/
def IsHolomorphicMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace E Y] (f : S → Y) : Prop :=
  Continuous f ∧ ∀ e ∈ atlas (EuclideanHalfSpace 2) S,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, E) (f ∘ insideParam e) (insideTarget e)

/-- A compact nodal Riemann surface with `h` boundary circles and `n` marked points inside, given by
its normalisation.

The nodes lie inside.  Nodes on the boundary are left out, because no map that the circle fixes has
one: it sends its nodes to fixed points of `X`, and the circle fixes no point of the brane. -/
structure BorderedCurve (h n : ℕ) where
  /-- The components of the normalisation that have no boundary. -/
  closed : Type
  [closedTopology : TopologicalSpace closed]
  [closedCharts : ChartedSpace ℂ closed]
  [closedSurface : RiemannSurface closed]
  [closedCompact : CompactSpace closed]
  /-- The components of the normalisation that have a boundary. -/
  bordered : Type
  [borderedTopology : TopologicalSpace bordered]
  [borderedCharts : ChartedSpace (EuclideanHalfSpace 2) bordered]
  [borderedSurface : BorderedRiemannSurface bordered]
  [borderedCompact : CompactSpace bordered]
  /-- The boundary circles, each run through once with the surface on the left. -/
  loop : Fin h → ℝ → bordered
  isBoundaryLoops : IsBoundaryLoops loop
  exists_loop : ∀ x, ∃ j, loop j 0 ∈ connectedComponent x
  /-- The number of nodes. -/
  nodes : ℕ
  /-- The two branches of each node. -/
  node : Fin nodes → (closed ⊕ bordered) × (closed ⊕ bordered)
  /-- The marked points. -/
  mark : Fin n → closed ⊕ bordered
  injective_special : Injective (Sum.elim (fun p : Fin nodes × Bool =>
    if p.2 then (node p.1).2 else (node p.1).1) mark)
  ne_loop : ∀ j t, Sum.inr (loop j t) ∉ range (Sum.elim (fun p : Fin nodes × Bool =>
    if p.2 then (node p.1).2 else (node p.1).1) mark)

namespace BorderedCurve

variable {h n : ℕ} (C : BorderedCurve h n)

instance : TopologicalSpace C.closed :=
  C.closedTopology

instance : ChartedSpace ℂ C.closed :=
  C.closedCharts

instance : RiemannSurface C.closed :=
  C.closedSurface

instance : CompactSpace C.closed :=
  C.closedCompact

instance : TopologicalSpace C.bordered :=
  C.borderedTopology

instance : ChartedSpace (EuclideanHalfSpace 2) C.bordered :=
  C.borderedCharts

instance : BorderedRiemannSurface C.bordered :=
  C.borderedSurface

instance : CompactSpace C.bordered :=
  C.borderedCompact

/-- The normalisation. -/
abbrev carrier : Type :=
  C.closed ⊕ C.bordered

/-- The branches of the nodes and the marked points. -/
def specialSet : Set C.carrier :=
  range (Sum.elim (fun p : Fin C.nodes × Bool => if p.2 then (C.node p.1).2 else (C.node p.1).1)
    C.mark)

/-- The nodes as unordered pairs of branches. -/
def nodePairs : Set (Sym2 C.carrier) :=
  range fun k => s((C.node k).1, (C.node k).2)

/-- The nodal surface itself. -/
abbrev Glued : Type :=
  Quot fun x y : C.carrier => ∃ k, C.node k = (x, y)

end BorderedCurve

/-- A **stable map** `u : (Σ, x₁, …, x_n, ∂Σ) → (X, L_(P,Q))` of genus `g`, degree `d` and windings
`μ₁, …, μ_h` to the resolved conifold `X = {xs = wt, ys = zt}` and the brane of the torus knot.

The domain `Σ` is a compact connected nodal Riemann surface of genus `g` with the boundary circles
`R₁, …, R_h`.  The map is holomorphic and given by its coordinates `(x, y, z, w)` and `s / t`.  The
boundary goes to the brane, and `R_j` to a loop that is homotopic in the brane to the knot run
through `μ_j` times.  The class of `u` is that of `d` lines and the discs bounded by these loops:
`u` meets the fibre of `X` over each point near `∞`, but `∞`, in `d` points.  A component on which
the map is constant has only finitely many automorphisms. -/
@[ext]
structure BorderedMap (P Q : ℕ) (ε : ℝ) (g n d : ℕ) {h : ℕ} (μ : Fin h → ℕ) where
  /-- The domain. -/
  curve : BorderedCurve h n
  /-- The coordinates `x`, `y`, `z`, `w` of the map. -/
  coord : curve.carrier → Fin 4 → ℂ
  /-- The coordinate `s / t` of the map. -/
  base : curve.carrier → OnePoint ℂ
  connected : ConnectedSpace curve.Glued
  genus_eq : (∑ᶠ K : ConnectedComponents curve.carrier,
    Surface.genus {x // ConnectedComponents.mk x = K}) + curve.nodes + 1 =
      g + Nat.card (ConnectedComponents curve.carrier)
  coord_closed : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 4 → ℂ) (coord ∘ Sum.inl)
  coord_bordered : IsHolomorphicMap (Fin 4 → ℂ) (coord ∘ Sum.inr)
  base_closed : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (base ∘ Sum.inl)
  base_bordered : IsHolomorphicMap ℂ (base ∘ Sum.inr)
  mem_conifold : ∀ p, (base p = (∞ : OnePoint ℂ) → coord p 0 = 0 ∧ coord p 1 = 0) ∧
    ∀ ζ : ℂ, base p = ζ → coord p 2 = coord p 1 * ζ ∧ coord p 3 = coord p 0 * ζ
  node_eq : ∀ k, coord (curve.node k).1 = coord (curve.node k).2 ∧
    base (curve.node k).1 = base (curve.node k).2
  boundary : ∀ j, ∃ H : ℝ → ℝ → Fin 3 → ℂ, Continuous (uncurry H) ∧
    (∀ s t, H s t ∈ brane P Q ε ∧ H s (t + 1) = H s t) ∧
      (∀ t, ∃ ζ : ℂ, base (.inr (curve.loop j t)) = ζ ∧
        H 0 t = ![coord (.inr (curve.loop j t)) 0, coord (.inr (curve.loop j t)) 1, ζ]) ∧
      ∀ t : ℝ, H 1 t = discMap P Q (μ j) (Circle.exp (2 * Real.pi * t))
  degree : ∀ᶠ q in 𝓝[≠] (∞ : OnePoint ℂ), (base ⁻¹' {q}).ncard = d
  stable : ∀ p, (∀ q ∈ connectedComponent p, coord q = coord p ∧ base q = base p) →
    2 < 2 * Surface.genus (connectedComponent p) +
      (curve.specialSet ∩ connectedComponent p).ncard +
        {j | .inr (curve.loop j 0) ∈ connectedComponent p}.ncard

/-- A holomorphic map composed with a holomorphic map of the target. -/
theorem IsHolomorphicMap.comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {S Y Z : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace Y] [ChartedSpace E Y]
    [TopologicalSpace Z] [ChartedSpace E' Z] {f : S → Y} (hf : IsHolomorphicMap E f) {g : Y → Z}
    (hg : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') g) : IsHolomorphicMap E' (g ∘ f) :=
  ⟨hg.continuous.comp hf.1, fun e he => hg.comp_mdifferentiableOn (hf.2 e he)⟩

/-- The rotations of the sphere preserve the punctured neighbourhoods of `∞`. -/
theorem tendsto_turn_infty (c : Circle) :
    Tendsto (turn c) (𝓝[≠] (∞ : OnePoint ℂ)) (𝓝[≠] ∞) :=
  tendsto_nhdsWithin_iff.2 ⟨((mdifferentiable_turn c).continuous.tendsto' _ _
    (turn_infty c)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ hq h =>
      hq ((bijective_turn c).1 (h.trans (turn_infty c).symm))⟩

/-- The circle acts on the coordinates `x`, `y`, `z`, `w` with the weights `Q`, `P`, `-Q`, `-P`. -/
def turnCoord (P Q : ℕ) (c : Circle) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun i => c ^ ((![Q, P, -Q, -P] : Fin 4 → ℤ) i) • v i

theorem turnCoord_one (P Q : ℕ) (v : Fin 4 → ℂ) : turnCoord P Q 1 v = v := by
  funext i
  simp [turnCoord]

theorem turnCoord_mul (P Q : ℕ) (a b : Circle) (v : Fin 4 → ℂ) :
    turnCoord P Q (a * b) v = turnCoord P Q a (turnCoord P Q b v) := by
  funext i
  simp [turnCoord, mul_zpow, mul_smul]

theorem turnCoord_injective (P Q : ℕ) (c : Circle) : Injective (turnCoord P Q c) :=
  LeftInverse.injective (g := turnCoord P Q c⁻¹) fun v => by
    rw [← turnCoord_mul, inv_mul_cancel, turnCoord_one]

theorem differentiable_turnCoord (P Q : ℕ) (c : Circle) : Differentiable ℂ (turnCoord P Q c) :=
  differentiable_pi.2 fun i => (differentiable_apply i).const_smul _

namespace BorderedMap

variable {P Q : ℕ} {ε : ℝ} {g n d h : ℕ} {μ : Fin h → ℕ}

/-- The circle acts on the stable maps through its action on the conifold, with the weights `Q`, `P`
and `-(P + Q)` of the coordinates `x`, `y` and `s / t`. -/
instance : SMul Circle (BorderedMap P Q ε g n d μ) where
  smul c u :=
    { u with
      coord := fun p => turnCoord P Q c (u.coord p)
      base := fun p => turn (c ^ (-(P + Q) : ℤ)) (u.base p)
      coord_closed := (differentiable_turnCoord P Q c).mdifferentiable.comp u.coord_closed
      coord_bordered := u.coord_bordered.comp (differentiable_turnCoord P Q c).mdifferentiable
      base_closed := (mdifferentiable_turn _).comp u.base_closed
      base_bordered := u.base_bordered.comp (mdifferentiable_turn _)
      mem_conifold := fun p => by
        have h1 : (c : ℂ) ^ (P : ℤ) * (c : ℂ) ^ (-(P + Q) : ℤ) = (c : ℂ) ^ (-Q : ℤ) := by
          rw [← zpow_add₀ c.coe_ne_zero]
          ring_nf
        have h2 : (c : ℂ) ^ (Q : ℤ) * (c : ℂ) ^ (-(P + Q) : ℤ) = (c : ℂ) ^ (-P : ℤ) := by
          rw [← zpow_add₀ c.coe_ne_zero]
          ring_nf
        obtain ⟨h3, h4⟩ := u.mem_conifold p
        induction h5 : u.base p using OnePoint.rec with
        | infty =>
          obtain ⟨h6, h7⟩ := h3 h5
          refine ⟨fun _ => ?_, fun ζ h8 => ?_⟩
          · simp [turnCoord, h6, h7]
          · rw [turn_infty] at h8
            exact (OnePoint.infty_ne_coe ζ h8).elim
        | coe ζ =>
          obtain ⟨h6, h7⟩ := h4 ζ h5
          refine ⟨fun h8 => (OnePoint.coe_ne_infty _ h8).elim, fun ξ h8 => ?_⟩
          obtain rfl := OnePoint.coe_injective h8
          simp only [turnCoord, Circle.smul_def, Circle.coe_zpow, h6, h7]
          constructor
          · show (c : ℂ) ^ (-Q : ℤ) * _ = (c : ℂ) ^ (P : ℤ) * _ * _
            rw [← h1]
            ring
          · show (c : ℂ) ^ (-P : ℤ) * _ = (c : ℂ) ^ (Q : ℤ) * _ * _
            rw [← h2]
            ring
      node_eq := fun k => ⟨congrArg _ (u.node_eq k).1, congrArg _ (u.node_eq k).2⟩
      boundary := fun j => by
        obtain ⟨H, hH, hL, h0, h1⟩ := u.boundary j
        refine ⟨fun s t => rotation P Q (Circle.exp ((1 - s) * Complex.arg (c : ℂ))) (H s t), ?_,
          fun s t => ⟨rotation_mem_brane _ (hL s t).1, congrArg _ (hL s t).2⟩, fun t => ?_,
          fun t => ?_⟩
        · refine continuous_pi fun i => Continuous.smul ?_ ((continuous_apply i).comp hH)
          have h2 : Continuous fun q : ℝ × ℝ => Circle.exp ((1 - q.1) * Complex.arg (c : ℂ)) :=
            Circle.exp.continuous.comp (by fun_prop)
          exact continuous_subtype_val.comp (h2.zpow _)
        · obtain ⟨ζ, h2, h3⟩ := h0 t
          refine ⟨((c ^ (-(P + Q) : ℤ) : Circle) : ℂ) * ζ, by rw [h2, turn_coe], ?_⟩
          beta_reduce
          rw [h3, sub_zero, one_mul, Circle.exp_arg]
          funext i
          fin_cases i <;> rfl
        · beta_reduce
          rw [sub_self, zero_mul, Circle.exp_zero, h1]
          funext i
          simp [TorusKnotBrane.rotation]
      degree := by
        filter_upwards [(tendsto_turn_infty (c ^ (-(P + Q) : ℤ))⁻¹).eventually u.degree] with q hq
        refine (congrArg ncard (ext fun p => ?_)).trans hq
        rw [mem_preimage, mem_singleton_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun h => by rw [← h, turn_inv_turn], fun h => by rw [h, turn_turn_inv]⟩
      stable := fun p hp => u.stable p fun q hq =>
        ⟨turnCoord_injective P Q c (hp q hq).1, (bijective_turn _).1 (hp q hq).2⟩ }

instance : MulAction Circle (BorderedMap P Q ε g n d μ) where
  one_smul u := BorderedMap.ext rfl (heq_of_eq (funext fun _ => turnCoord_one P Q _))
    (heq_of_eq (funext fun p => by
      show turn (1 ^ (-(P + Q) : ℤ)) (u.base p) = u.base p
      rw [one_zpow, turn_one]))
  mul_smul a b u := BorderedMap.ext rfl (heq_of_eq (funext fun _ => turnCoord_mul P Q a b _))
    (heq_of_eq (funext fun p => by
      show turn ((a * b) ^ (-(P + Q) : ℤ)) (u.base p) = turn _ (turn _ (u.base p))
      rw [mul_zpow, turn_mul]))

/-- A biholomorphism `e` of the components without boundary and a biholomorphism `e'` of those with
boundary form an **isomorphism of stable maps**: they respect the nodes, the marked points, the
boundary circles and the maps. -/
def IsIso (u u' : BorderedMap P Q ε g n d μ)
    (e : RiemannSurface.Biholomorph u.curve.closed u'.curve.closed)
    (e' : u.curve.bordered ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ u'.curve.bordered) : Prop :=
  let σ : u.curve.carrier ≃ u'.curve.carrier := e.toEquiv.sumCongr e'.toEquiv
  IsBiholomorphism e' ∧ Sym2.map σ '' u.curve.nodePairs = u'.curve.nodePairs ∧
    (∀ i, σ (u.curve.mark i) = u'.curve.mark i) ∧
    (∀ j, e' '' range (u.curve.loop j) = range (u'.curve.loop j)) ∧
    ∀ p, u'.coord (σ p) = u.coord p ∧ u'.base (σ p) = u.base p

theorem isIso_refl (u : BorderedMap P Q ε g n d μ) :
    IsIso u u (biholRefl u.curve.closed) (Diffeomorph.refl (𝓡∂ 2) u.curve.bordered _) := by
  have h : (biholRefl u.curve.closed).toEquiv.sumCongr
      (Diffeomorph.refl (𝓡∂ 2) u.curve.bordered (⊤ : ℕ∞)).toEquiv = Equiv.refl _ :=
    Equiv.sumCongr_refl
  refine ⟨isBiholomorphism_refl, ?_, fun i => ?_, fun j => image_id _, fun p => ?_⟩
  · rw [h]
    simp
  · rw [h, Equiv.refl_apply]
  · rw [h]
    exact ⟨rfl, rfl⟩

variable {u u' u'' : BorderedMap P Q ε g n d μ}
  {e : RiemannSurface.Biholomorph u.curve.closed u'.curve.closed}
  {e' : u.curve.bordered ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ u'.curve.bordered}

theorem IsIso.symm (h : IsIso u u' e e') : IsIso u' u (biholSymm e) e'.symm := by
  set σ : u.curve.carrier ≃ u'.curve.carrier := e.toEquiv.sumCongr e'.toEquiv
  have hσ : (biholSymm e).toEquiv.sumCongr e'.symm.toEquiv = σ.symm := rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.symm, ?_, fun i => ?_, fun j => ?_, fun p => ?_⟩
  · rw [hσ, ← h2, ← image_comp]
    refine (image_congr fun z _ => ?_).trans (image_id _)
    rw [comp_apply, Sym2.map_map, σ.symm_comp_self, Sym2.map_id]
  · rw [hσ, σ.symm_apply_eq, h3]
  · rw [← h4, ← image_comp]
    exact (image_congr fun z _ => e'.symm_apply_apply z).trans (image_id _)
  · rw [hσ]
    obtain ⟨h6, h7⟩ := h5 (σ.symm p)
    rw [σ.apply_symm_apply] at h6 h7
    exact ⟨h6.symm, h7.symm⟩

theorem IsIso.trans (h : IsIso u u' e e')
    {f : RiemannSurface.Biholomorph u'.curve.closed u''.curve.closed}
    {f' : u'.curve.bordered ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ u''.curve.bordered} (h' : IsIso u' u'' f f') :
    IsIso u u'' (biholTrans e f) (e'.trans f') := by
  set σ : u.curve.carrier ≃ u'.curve.carrier := e.toEquiv.sumCongr e'.toEquiv
  set τ : u'.curve.carrier ≃ u''.curve.carrier := f.toEquiv.sumCongr f'.toEquiv
  have hσ : (biholTrans e f).toEquiv.sumCongr (e'.trans f').toEquiv = σ.trans τ := by
    ext (x | x) <;> rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨k1, k2, k3, k4, k5⟩ := h'
  refine ⟨h1.trans k1, ?_, fun i => ?_, fun j => ?_, fun p => ?_⟩
  · rw [hσ, ← k2, ← h2, ← image_comp]
    exact congrArg (· '' _) (funext fun z => by rw [comp_apply, Sym2.map_map]; rfl)
  · rw [hσ, Equiv.trans_apply, h3, k3]
  · rw [← k4, ← h4, ← image_comp]
    rfl
  · rw [hσ, Equiv.trans_apply, (k5 _).1, (k5 _).2]
    exact h5 p

/-- The isomorphism classes of stable maps. -/
instance setoid (P Q : ℕ) (ε : ℝ) (g n d : ℕ) (μ : Fin h → ℕ) :
    Setoid (BorderedMap P Q ε g n d μ) where
  r u u' := ∃ e e', IsIso u u' e e'
  iseqv := ⟨fun u => ⟨_, _, isIso_refl u⟩, fun ⟨_, _, h⟩ => ⟨_, _, h.symm⟩,
    fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.trans h'⟩⟩

/-- The **moduli space of stable maps with boundary on the brane**, as a set: the isomorphism
classes. -/
def Moduli (P Q : ℕ) (ε : ℝ) (g n d : ℕ) (μ : Fin h → ℕ) : Type 1 :=
  Quotient (setoid P Q ε g n d μ)

/-- The isomorphism class of a stable map. -/
def toModuli (u : BorderedMap P Q ε g n d μ) : Moduli P Q ε g n d μ :=
  Quotient.mk _ u

theorem toModuli_eq_iff : u.toModuli = u'.toModuli ↔ ∃ e e', IsIso u u' e e' :=
  Quotient.eq

/-- The circle acts on the isomorphism classes. -/
instance : MulAction Circle (Moduli P Q ε g n d μ) where
  smul c := Quotient.map (c • ·) fun _ _ ⟨e, e', h⟩ => ⟨e, e', h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun p => ⟨congrArg (turnCoord P Q c) (h.2.2.2.2 p).1,
      congrArg (turn (c ^ (-(P + Q) : ℤ))) (h.2.2.2.2 p).2⟩⟩
  one_smul := Quotient.ind fun u => congrArg (Quotient.mk _) (one_smul Circle u)
  mul_smul a b := Quotient.ind fun u => congrArg (Quotient.mk _) (mul_smul a b u)

theorem smul_toModuli (c : Circle) (u : BorderedMap P Q ε g n d μ) :
    c • u.toModuli = (c • u).toModuli :=
  rfl

/-- The **fixed locus**: the isomorphism classes of the stable maps that the circle does not
change. -/
def fixedLocus (P Q : ℕ) (ε : ℝ) (g n d : ℕ) (μ : Fin h → ℕ) : Set (Moduli P Q ε g n d μ) :=
  MulAction.fixedPoints Circle (Moduli P Q ε g n d μ)

/-- A stable map is fixed when it has, for every `c` in the circle, an automorphism of its domain
that turns it by `c`. -/
theorem toModuli_mem_fixedLocus : u.toModuli ∈ fixedLocus P Q ε g n d μ ↔ ∀ c : Circle,
    ∃ (e : RiemannSurface.Biholomorph u.curve.closed u.curve.closed)
      (e' : u.curve.bordered ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ u.curve.bordered),
      let σ : u.curve.carrier ≃ u.curve.carrier := e.toEquiv.sumCongr e'.toEquiv
      IsBiholomorphism e' ∧ Sym2.map σ '' u.curve.nodePairs = u.curve.nodePairs ∧
        (∀ i, σ (u.curve.mark i) = u.curve.mark i) ∧
        (∀ j, e' '' range (u.curve.loop j) = range (u.curve.loop j)) ∧
        ∀ p, u.coord (σ p) = turnCoord P Q c (u.coord p) ∧
          u.base (σ p) = turn (c ^ (-(P + Q) : ℤ)) (u.base p) :=
  forall_congr' fun c => toModuli_eq_iff (u := c • u) (u' := u)

end BorderedMap

end GromovWitten.FixedMaps
