import Canon.Lemmas.FiniteGauge.FieldTheory
import Canon.Lemmas.FiniteGauge.SurfaceStateSpace
import Canon.Lemmas.FurtherTheory.DijkgraafWitten.EdgeColouring
import Canon.Lemmas.FurtherTheory.TuraevViro.Coordinates
import Canon.Lemmas.FurtherTheory.TuraevViro.SumColourings

/-!
# Dijkgraaf–Witten theory as a state sum

The gauge theory with a finite gauge group twisted by a group `3`-cocycle, defined by integrals over
flat bundles, is computed on triangulated surfaces and bordisms by sums over flat colourings.

## Main definitions

* `FurtherTheory.gaugeCoordinates`: the flat colourings and the sums over them.

## Main statements

* `FurtherTheory.gaugeCoordinates_computes`: they compute Dijkgraaf–Witten theory.
-/

open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DefectTQFT FiniteGauge
open scoped Manifold Matrix

noncomputable section

namespace FurtherTheory

variable {G : Type} [Group G] {α : G → G → G → Circle}

section Phase

variable {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z}

/-- The value of a cochain on the signed sum of the simplices of a triangulation. -/
theorem chainPhase_signedChain {d : ℕ} (φ : singularCochain Z (Additive Circle) d)
    (ε : T.Simplex d → ℤˣ) :
    chainPhase φ (T.signedChain ε) = ∏ s, (φ s.toSSet).toMul ^ ((ε s : ℤˣ) : ℤ) := by
  rw [chainPhase, TriangulationB.signedChain, map_sum, toMul_sum]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Finsupp.linearCombination_single, toMul_zsmul]

/-- The action of a path transport is that of its colouring. -/
theorem chainPhase_cochain₃_signedChain (ρ : PathTransport Z G) (ε : T.Simplex 3 → ℤˣ) :
    chainPhase (ρ.cochain₃ α) (T.signedChain ε) = colouringPhase α ε (edgeColouring T ρ) := by
  rw [chainPhase_signedChain, colouringPhase]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [edgeColouring_edge, edgeColouring_edge, edgeColouring_edge]
  rfl

/-- The prism cochain of a gauge transformation depends, on the simplices of a triangulation, on the
colouring and on the values at the vertices. -/
theorem chainPhase_prism₃_signedChain_congr {ρ ρ' : PathTransport Z G}
    (hρ : edgeColouring T ρ = edgeColouring T ρ') {k k' : Z → G}
    (h : ∀ i, k (T.toHomeomorph (T.complex.vertex i)) = k' (T.toHomeomorph (T.complex.vertex i)))
    (ε : T.Simplex 2 → ℤˣ) : chainPhase (ρ.prism₃ α k) (T.signedChain ε) =
      chainPhase (ρ'.prism₃ α k') (T.signedChain ε) := by
  rw [chainPhase_signedChain, chainPhase_signedChain]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [PathTransport.prism₃, PrincipalBundleB.toMap_toSSet_vertex, h]
  rw [← edgeColouring_edge ρ s 0 1 (by decide), ← edgeColouring_edge ρ s 1 2 (by decide), hρ,
    edgeColouring_edge, edgeColouring_edge]

end Phase

section States

variable {hα : groupCohomology.IsMulCocycle₃B α} {X : ClosedOrientedManifold 2}

/-- A function of the path transports that transforms as a state on one fundamental cycle is the
restriction of a state. -/
theorem exists_state_apply_eq (hα : groupCohomology.IsMulCocycle₃B α)
    {y₀ : singularChain X.carrier 2} (hy₀ : Manifold.IsFundamentalCycle X.orientation y₀)
    {v : PathTransport X.carrier G → ℂ}
    (hv : ∀ ρ k, v (ρ.gauge k) = (chainPhase (ρ.prism₃ α k) y₀ : ℂ) * v ρ) :
    ∃ f : StateSpace₃ α hα X, ∀ ρ, f ρ y₀ = v ρ := by
  classical
  choose! a ha using fun y (hy : Manifold.IsFundamentalCycle X.orientation y) =>
    X.exists_boundary_eq_sub hy₀ hy
  have hph : ∀ (ρ : PathTransport X.carrier G) (c c' : singularChain X.carrier 3),
      singularChainBoundary X.carrier 3 c = singularChainBoundary X.carrier 3 c' →
      chainPhase (ρ.cochain₃ α) c = chainPhase (ρ.cochain₃ α) c' := fun ρ c c' h => by
    obtain ⟨b, hb⟩ := X.exists_boundary_eq (c := c - c') (by rw [map_sub, h, sub_self])
    have h1 := chainPhase_cochain₃_boundary hα ρ b
    rw [hb, chainPhase_sub_right] at h1
    exact div_eq_one.1 h1
  refine ⟨⟨fun ρ y => if Manifold.IsFundamentalCycle X.orientation y then
      (chainPhase (ρ.cochain₃ α) (a y) : ℂ) * v ρ else 0,
    fun ρ y hy => if_neg hy, fun ρ k y hy => ?_, fun ρ y b hy => ?_⟩, fun ρ => ?_⟩
  · have e : chainPhase (ρ.prism₃ α k) y = chainPhase (ρ.prism₃ α k) y₀ *
        chainPhase (ρ.prism₃ α k) (singularChainBoundary X.carrier 3 (a y)) := by
      rw [← chainPhase_add_right, ha y hy, add_sub_cancel]
    simp only [if_pos hy]
    rw [hv, chainPhase_cochain₃_gauge hα, e]
    push_cast
    ring
  · have hy' := hy.add_boundary b rfl
    have e : chainPhase (ρ.cochain₃ α) (a (y + singularChainBoundary X.carrier 3 b)) =
        chainPhase (ρ.cochain₃ α) (b + a y) := hph ρ _ _ (by
      rw [ha _ hy', map_add, ha y hy]
      abel)
    simp only [if_pos hy, if_pos hy']
    rw [e, chainPhase_add_right]
    push_cast
    ring
  · change (if _ then _ else _) = _
    rw [if_pos hy₀, hph ρ (a y₀) 0 (by rw [ha y₀ hy₀, sub_self, map_zero]), chainPhase_zero_right,
      Circle.coe_one, one_mul]

variable (τ : OrderedTriangulation X)

/-- The values of a state on path transports with one colouring are equal. -/
theorem state_apply_eq (f : StateSpace₃ α hα X) {ρ ρ' : PathTransport X.carrier G}
    (h : edgeColouring τ.toTriangulation ρ = edgeColouring τ.toTriangulation ρ') :
    f ρ (τ.toTriangulation.signedChain τ.sign) = f ρ' (τ.toTriangulation.signedChain τ.sign) := by
  obtain ⟨k, hk, rfl⟩ := exists_eq_gauge_of_edgeValue_eq τ.toTriangulation ρ ρ'
    fun e => congrFun (congrArg Subtype.val h) e
  rw [f.apply_gauge ρ k τ.isFundamentalCycle,
    chainPhase_prism₃_signedChain_congr (ρ := ρ) rfl (k' := fun _ => 1) hk,
    StateSpace₃.chainPhase_prism₃_one hα ρ τ.isFundamentalCycle.boundary_eq_zero, Circle.coe_one,
    one_mul]

variable (α hα) in
/-- A state as a function of the flat colourings of a triangulation. -/
def colouringValues [Finite G] :
    StateSpace₃ α hα X →ₗ[ℂ] (τ.toTriangulation.FlatColouring G → ℂ) where
  toFun f c := f (edgeColouring_surjective τ.toTriangulation c).choose
    (τ.toTriangulation.signedChain τ.sign)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a state at the colouring of a path transport. -/
theorem colouringValues_edgeColouring [Finite G] (f : StateSpace₃ α hα X)
    (ρ : PathTransport X.carrier G) :
    colouringValues α hα τ f (edgeColouring τ.toTriangulation ρ) =
      f ρ (τ.toTriangulation.signedChain τ.sign) :=
  state_apply_eq τ f (edgeColouring_surjective τ.toTriangulation _).choose_spec

/-- A state is determined by its values at the flat colourings. -/
theorem colouringValues_injective [Finite G] : Function.Injective (colouringValues α hα τ) :=
  (injective_iff_map_eq_zero _).2 fun f hf => by
    refine StateSpace₃.eq_of_forall_apply_eq τ.isFundamentalCycle fun ρ => ?_
    rw [← colouringValues_edgeColouring, hf]
    rfl

end States

/-- The flat colourings of triangulated surfaces, and the sums of the actions of the flat colourings
of triangulated bordisms. -/
def gaugeCoordinates [Finite G] (α : G → G → G → Circle) : Coordinates ℂ where
  Index τ := τ.toTriangulation.FlatColouring G
  fintype _ := Fintype.ofFinite _
  matrix {_ _ _ _ τ₂} t c₂ c₁ :=
    (Nat.card G : ℂ)⁻¹ ^ (t.toTriangulation.numVertices - τ₂.toTriangulation.numVertices) *
      ∑ᶠ c : {c : t.toTriangulation.FlatColouring G //
        restrictFlat (isSubtriangulation_in t) c = c₁ ∧
          restrictFlat (isSubtriangulation_out t) c = c₂}, (colouringPhase α t.sign c.1 : ℂ)
  IsSum f₁ f₂ a b c := (∀ e e', e'.1 = e.1.image f₁ → c e' = a e) ∧
    ∀ e e', e'.1 = e.1.image f₂ → c e' = b e

section Amplitude

variable [Finite G] {hα : groupCohomology.IsMulCocycle₃B α} {X Y : ClosedOrientedManifold 2}
  {W : BordismB X Y} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  (t : BordismTriangulation W τ₁ τ₂)

/-- The amplitude of a triangulated bordism as a sum over flat colourings. -/
theorem colouringValues_amplitude (f : StateSpace₃ α hα X)
    (c₂ : τ₂.toTriangulation.FlatColouring G) :
    colouringValues α hα τ₂ (amplitude α hα W f) c₂ =
      (Nat.card G : ℂ)⁻¹ ^ (t.toTriangulation.numVertices - τ₂.toTriangulation.numVertices) *
        ∑ᶠ c : {c : t.toTriangulation.FlatColouring G //
          restrictFlat (isSubtriangulation_out t) c = c₂},
          (colouringPhase α t.sign c.1 : ℂ) *
            colouringValues α hα τ₁ f (restrictFlat (isSubtriangulation_in t) c.1) := by
  have : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) W.carrier
  have : LocallyPathConnectedSpace Y.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) Y.carrier
  obtain ⟨ρ₂, rfl⟩ := edgeColouring_surjective τ₂.toTriangulation c₂
  have := W.finite_quotient_gaugeSetoid_outEnd (G := G) ρ₂
  have hb := singularChainBoundary_signedChain_bordism t
  rw [colouringValues_edgeColouring, isAmplitude_amplitude W f ρ₂ _ _ _ t.isFundamentalCycle
    τ₁.isFundamentalCycle τ₂.isFundamentalCycle hb]
  refine bundleIntegral_eq_sum (isSubtriangulation_out t) ρ₂ _
    (fun c => (colouringPhase α t.sign c : ℂ) *
      colouringValues α hα τ₁ f (restrictFlat (isSubtriangulation_in t) c))
    (fun ρ k hk => amplitude_integrand_gauge hα W f _ _ _ τ₁.isFundamentalCycle
      τ₂.isFundamentalCycle hb ρ k hk) fun ρ => ?_
  rw [chainPhase_cochain₃_signedChain, ← edgeColouring_comap, colouringValues_edgeColouring]

omit [Finite G] in
/-- The action of a flat colouring of a bordism under a gauge transformation of the target. -/
theorem colouringPhase_gauge (hα : groupCohomology.IsMulCocycle₃B α) (ρ : PathTransport W.carrier G)
    (k : Y.carrier → G) :
    colouringPhase α t.sign (edgeColouring t.toTriangulation
        (ρ.gauge (Function.extend W.outEnd k 1))) =
      colouringPhase α t.sign (edgeColouring t.toTriangulation ρ) *
        chainPhase ((ρ.comap W.outEnd).prism₃ α k)
          (τ₂.toTriangulation.signedChain τ₂.sign) := by
  have hout : Function.extend W.outEnd k 1 ∘ W.outEnd = k :=
    Function.extend_comp (isSubtriangulation_out t).injective k 1
  have hin : Function.extend W.outEnd k 1 ∘ W.inEnd = fun _ => (1 : G) := funext fun x =>
    Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => inEnd_ne_outEnd W x y hy.symm
  have e1 : (ρ.prism₃ α (Function.extend W.outEnd k 1)) ∘ singularSimplexMap 2 W.inEnd =
      (ρ.comap W.inEnd).prism₃ α (Function.extend W.outEnd k 1 ∘ W.inEnd) := rfl
  have e2 : (ρ.prism₃ α (Function.extend W.outEnd k 1)) ∘ singularSimplexMap 2 W.outEnd =
      (ρ.comap W.outEnd).prism₃ α (Function.extend W.outEnd k 1 ∘ W.outEnd) := rfl
  rw [← chainPhase_cochain₃_signedChain, chainPhase_cochain₃_gauge hα,
    singularChainBoundary_signedChain_bordism t, chainPhase_sub_right, chainPhase_singularChainPush,
    chainPhase_singularChainPush, e1, e2, hin, hout,
    StateSpace₃.chainPhase_prism₃_one hα _ τ₁.isFundamentalCycle.boundary_eq_zero, div_one,
    chainPhase_cochain₃_signedChain]

/-- The values of the state sums of a bordism are states of its target. -/
theorem exists_colouringValues_eq (hα : groupCohomology.IsMulCocycle₃B α)
    (v : τ₁.toTriangulation.FlatColouring G → ℂ) :
    ∃ f : StateSpace₃ α hα Y, ∀ c₂, colouringValues α hα τ₂ f c₂ =
      ∑ᶠ c : {c : t.toTriangulation.FlatColouring G //
          restrictFlat (isSubtriangulation_out t) c = c₂},
        (colouringPhase α t.sign c.1 : ℂ) * v (restrictFlat (isSubtriangulation_in t) c.1) := by
  let F : τ₂.toTriangulation.FlatColouring G → ℂ := fun c₂ =>
    ∑ᶠ c : {c : t.toTriangulation.FlatColouring G //
          restrictFlat (isSubtriangulation_out t) c = c₂},
      (colouringPhase α t.sign c.1 : ℂ) * v (restrictFlat (isSubtriangulation_in t) c.1)
  have hF : ∀ (ρ : PathTransport Y.carrier G) (k : Y.carrier → G),
      F (edgeColouring τ₂.toTriangulation (ρ.gauge k)) =
        (chainPhase (ρ.prism₃ α k) (τ₂.toTriangulation.signedChain τ₂.sign) : ℂ) *
          F (edgeColouring τ₂.toTriangulation ρ) := fun ρ k => by
    -- the gauge transformation of the colourings of the bordism
    let h : Fin t.toTriangulation.numVertices → G := fun i =>
      (Function.extend W.outEnd k 1 (t.toTriangulation.toHomeomorph
        (t.toTriangulation.complex.vertex i)))⁻¹
    have hout : Function.extend W.outEnd k 1 ∘ W.outEnd = k :=
      Function.extend_comp (isSubtriangulation_out t).injective k 1
    have hin : Function.extend W.outEnd k 1 ∘ W.inEnd = fun _ => (1 : G) := funext fun x =>
      Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => inEnd_ne_outEnd W x y hy.symm
    have hres : ∀ c : t.toTriangulation.FlatColouring G,
        restrictFlat (isSubtriangulation_in t) (c.gauge h) =
            restrictFlat (isSubtriangulation_in t) c ∧
          restrictFlat (isSubtriangulation_out t) (c.gauge h) =
            (restrictFlat (isSubtriangulation_out t) c).gauge fun i =>
              (k (τ₂.toTriangulation.toHomeomorph (τ₂.toTriangulation.complex.vertex i)))⁻¹ :=
      fun c => by
      obtain ⟨σ, rfl⟩ := edgeColouring_surjective t.toTriangulation c
      rw [← edgeColouring_gauge_eq, ← edgeColouring_comap, ← edgeColouring_comap,
        ← edgeColouring_comap, ← edgeColouring_comap, PathTransport.comap_gauge,
        PathTransport.comap_gauge, hin, hout, PathTransport.gauge_one, edgeColouring_gauge_eq]
      exact ⟨rfl, rfl⟩
    have hinv : ∀ c : t.toTriangulation.FlatColouring G, (c.gauge h).gauge h⁻¹ = c ∧
        (c.gauge h⁻¹).gauge h = c := fun c => by
      rw [TriangulationB.FlatColouring.gauge_gauge, TriangulationB.FlatColouring.gauge_gauge,
        inv_mul_cancel, mul_inv_cancel]
      exact ⟨TriangulationB.FlatColouring.ext' fun e => by
        simp [TriangulationB.FlatColouring.gauge_apply],
        TriangulationB.FlatColouring.ext' fun e => by
        simp [TriangulationB.FlatColouring.gauge_apply]⟩
    have hinj : ∀ k' : Fin τ₂.toTriangulation.numVertices → G, Function.Injective
        (TriangulationB.FlatColouring.gauge (T := τ₂.toTriangulation) k') := fun k' c c' e =>
      TriangulationB.FlatColouring.ext' fun s => by
        have := congrFun (congrArg Subtype.val e) s
        exact mul_left_cancel (mul_right_cancel this)
    let e : {c // restrictFlat (isSubtriangulation_out t) c = edgeColouring τ₂.toTriangulation ρ} →
        {c // restrictFlat (isSubtriangulation_out t) c =
          edgeColouring τ₂.toTriangulation (ρ.gauge k)} := fun c =>
      ⟨c.1.gauge h, by rw [(hres c.1).2, c.2, edgeColouring_gauge_eq]⟩
    have he : Function.Bijective e := by
      refine ⟨fun c c' hcc => Subtype.ext ?_, fun c => ?_⟩
      · rw [← (hinv c.1).1, ← (hinv c'.1).1]
        exact congrArg (fun c => c.1.gauge h⁻¹) hcc
      · refine ⟨⟨c.1.gauge h⁻¹, hinj (fun i => (k (τ₂.toTriangulation.toHomeomorph
          (τ₂.toTriangulation.complex.vertex i)))⁻¹) ?_⟩, Subtype.ext (hinv c.1).2⟩
        rw [← (hres _).2, (hinv c.1).2, c.2, edgeColouring_gauge_eq]
    rw [mul_finsum _ _]
    refine (finsum_eq_of_bijective e he fun c => ?_).symm
    obtain ⟨c, hc⟩ := c
    obtain ⟨σ, rfl⟩ := edgeColouring_surjective t.toTriangulation c
    have h1 := colouringPhase_gauge t hα σ k
    rw [edgeColouring_gauge_eq] at h1
    rw [← edgeColouring_comap] at hc
    rw [(hres _).1, h1, chainPhase_prism₃_signedChain_congr hc fun _ => rfl]
    push_cast
    ring
  obtain ⟨f, hf⟩ := exists_state_apply_eq (v := fun ρ => F (edgeColouring τ₂.toTriangulation ρ)) hα
    τ₂.isFundamentalCycle hF
  refine ⟨f, fun c₂ => ?_⟩
  obtain ⟨ρ, rfl⟩ := edgeColouring_surjective τ₂.toTriangulation c₂
  rw [colouringValues_edgeColouring, hf]

/-- The values of the state sum of a bordism. -/
theorem gaugeCoordinates_mulVec (v : τ₁.toTriangulation.FlatColouring G → ℂ)
    (c₂ : τ₂.toTriangulation.FlatColouring G) :
    ((gaugeCoordinates α).matrix t *ᵥ v) c₂ =
      (Nat.card G : ℂ)⁻¹ ^ (t.toTriangulation.numVertices - τ₂.toTriangulation.numVertices) *
        ∑ᶠ c : {c : t.toTriangulation.FlatColouring G //
          restrictFlat (isSubtriangulation_out t) c = c₂},
          (colouringPhase α t.sign c.1 : ℂ) * v (restrictFlat (isSubtriangulation_in t) c.1) := by
  classical
  let _ := Fintype.ofFinite (τ₁.toTriangulation.FlatColouring G)
  let _ := Fintype.ofFinite (t.toTriangulation.FlatColouring G)
  have key : ∀ (p : t.toTriangulation.FlatColouring G → Prop) [DecidablePred p]
      (f : t.toTriangulation.FlatColouring G → ℂ),
      ∑ᶠ c : {c // p c}, f c.1 = ∑ c, if p c then f c else 0 := fun p _ f =>
    (finsum_subtype_eq_finsum_cond (f := f) p).trans ((finsum_congr fun g => finsum_eq_if).trans
      (finsum_eq_sum_of_fintype _))
  rw [key _ fun c => (colouringPhase α t.sign c : ℂ) * v (restrictFlat (isSubtriangulation_in t) c)]
  let N : ℂ := (Nat.card G : ℂ)⁻¹ ^ (t.toTriangulation.numVertices - τ₂.toTriangulation.numVertices)
  have h1 : ((gaugeCoordinates α).matrix t *ᵥ v) c₂ = ∑ c₁ : τ₁.toTriangulation.FlatColouring G,
      N * (∑ c : t.toTriangulation.FlatColouring G,
          if restrictFlat (isSubtriangulation_in t) c = c₁ ∧
            restrictFlat (isSubtriangulation_out t) c = c₂ then (colouringPhase α t.sign c : ℂ)
          else 0) * v c₁ := Finset.sum_congr rfl fun c₁ _ => congrArg (N * · * v c₁)
    (key (fun c => restrictFlat (isSubtriangulation_in t) c = c₁ ∧
      restrictFlat (isSubtriangulation_out t) c = c₂) fun c => (colouringPhase α t.sign c : ℂ))
  change _ = N * _
  rw [h1, Finset.mul_sum]
  simp only [mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (restrictFlat (isSubtriangulation_in t) c)]
  · by_cases h : restrictFlat (isSubtriangulation_out t) c = c₂ <;> simp [h]
  · intro c₁ _ hc₁
    rw [if_neg fun h => hc₁ h.1.symm, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Amplitude

section Sum

variable {X Y : ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

/-- The chain of a triangulated disjoint union is the sum of the chains of its parts. -/
theorem signedChain_sum (h : τ.IsSum τ₁ τ₂ f₁ f₂) : τ.toTriangulation.signedChain τ.sign =
    singularChainPush 2 ContinuousMap.sumInl (τ₁.toTriangulation.signedChain τ₁.sign) +
      singularChainPush 2 ContinuousMap.sumInr (τ₂.toTriangulation.signedChain τ₂.sign) := by
  obtain ⟨c₁, c₂, -, -, hc⟩ := Manifold.IsFundamentalCycle.exists_sum (o := X.orientation)
    (o' := Y.orientation) τ.isFundamentalCycle
  have h₁ := (isSubtriangulation_inl h).eq_sum_single (c := fun s => (τ.sign s : ℤ))
    (fun σ => singularChainPush_apply_eq_zero (fun _ _ => Sum.inl_ne_inr) c₂ σ) hc
  have h₂ := (isSubtriangulation_inr h).eq_sum_single (c := fun s => (τ.sign s : ℤ))
    (fun σ => singularChainPush_apply_eq_zero (fun _ _ => Sum.inr_ne_inl) c₁ σ)
    (hc.trans (add_comm _ _))
  simp only [(sign_simplex_sum h).1, (sign_simplex_sum h).2] at h₁ h₂
  rw [hc, h₁, h₂]
  rfl

end Sum

/-- **Dijkgraaf–Witten theory as a state sum.** -/
theorem gaugeCoordinates_computes [Finite G] (hα : groupCohomology.IsMulCocycle₃B α) :
    (gaugeCoordinates α).Computes (dwTQFT α hα) := by
  refine ⟨fun τ => colouringValues α hα τ, fun X τ => colouringValues_injective τ,
    fun X τ W t ht => ?_, fun X Y W τ₁ τ₂ t y => ?_, fun τ c => ?_,
    fun X Y τ₁ τ₂ τ f₁ f₂ h a b c habc y z => ?_⟩
  · have hmap : ∀ y : StateSpace₃ α hα X,
        (gaugeCoordinates α).matrix t *ᵥ colouringValues α hα τ y = colouringValues α hα τ y :=
      fun y => by
      have hid : amplitude α hα W y = y := by
        have h1 := (dwFunctor_map_mk α hα W).symm.trans ((congrArg (dwFunctor α hα).map ht).trans
          ((dwFunctor α hα).map_id X))
        exact congrArg (fun f => f.hom y) h1
      exact funext fun c => (gaugeCoordinates_mulVec t _ c).trans
        ((colouringValues_amplitude t y c).symm.trans
          (congrArg (fun y => colouringValues α hα τ y c) hid))
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, hmap y⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨f, hf⟩ := exists_colouringValues_eq t hα v
      let N : ℂ :=
        (Nat.card G : ℂ)⁻¹ ^ (t.toTriangulation.numVertices - τ.toTriangulation.numVertices)
      exact ⟨N • f, funext fun c => (congrFun ((colouringValues α hα τ).map_smul N f) c).trans
        ((congrArg (N * ·) (hf c)).trans (gaugeCoordinates_mulVec t v c).symm)⟩
  · funext c
    exact (colouringValues_amplitude t y c).trans (gaugeCoordinates_mulVec t _ c).symm
  · exact StateSpace₃.unitEquiv_apply 1 _ _
  · obtain ⟨ρ, rfl⟩ := edgeColouring_surjective τ.toTriangulation c
    have ha : edgeColouring τ₁.toTriangulation (ρ.comap ContinuousMap.sumInl) = a := by
      rw [edgeColouring_comap (isSubtriangulation_inl h)]
      exact TriangulationB.FlatColouring.ext' fun e => habc.1 e _ rfl
    have hb : edgeColouring τ₂.toTriangulation (ρ.comap ContinuousMap.sumInr) = b := by
      rw [edgeColouring_comap (isSubtriangulation_inr h)]
      exact TriangulationB.FlatColouring.ext' fun e => habc.2 e _ rfl
    refine (colouringValues_edgeColouring τ _ ρ).trans ?_
    rw [signedChain_sum h, ← ha, ← hb]
    refine (StateSpace₃.tensorEquiv_tmul_apply y z ρ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
    · exact (colouringValues_edgeColouring τ₁ y _).symm
    · exact (colouringValues_edgeColouring τ₂ z _).symm

end FurtherTheory

end
