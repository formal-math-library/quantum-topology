/-
The deformations of the fixed maps with boundary as natural representations of the circle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BraneIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.ConifoldFibres
import Canon.Lemmas.GromovWitten.FixedMaps.DiscModes
import Canon.Lemmas.GromovWitten.FixedMaps.RealFibres
import Canon.Lemmas.GromovWitten.TorusKnotBrane.DiscGenerator

/-!
# The circle on the deformations of a map with discs

Let `u : (Σ, ∂Σ) → (X, L)` be a map to the resolved conifold and the brane of a torus knot that
consists of a closed stable map `f`, whose domain is put together along a numbered graph, and of
invariant discs.  The infinitesimal deformations of the map `u` are the holomorphic sections of
`u^*TX` with boundary values tangent to `L`.  They consist of a section of `f^*TX` and of one along
every disc, with equal values at the nodes.  The circle fixes `u` and acts on them.

## Main definition

* `GromovWitten.FixedMaps.NaturalRealRepresentation.joinSections`
-/

open Complex Filter Metric RiemannSurface Set Topology
open GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.TorusKnotBrane

variable {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)

include hP hQ hμ in
theorem finiteDimensional_discH0 : FiniteDimensional ℝ (discH0 P Q ε μ) := by
  obtain ⟨L, -⟩ := FixedMaps.exists_equiv_discH0 hP hQ hμ ε
  exact Module.Finite.equiv L.symm

/-- The **generator of the circle** on the deformations of a disc. -/
def discH0Generator : Module.End ℝ (discH0 P Q ε μ) :=
  (discGenerator P Q μ).restrict fun _ hs =>
    have : FiniteDimensional ℝ (interiorSections P Q μ ⊓ boundarySections P Q ε μ).toSubmodule :=
      finiteDimensional_discH0 hP hQ hμ ε
    discGenerator_mem _ hs

end GromovWitten.TorusKnotBrane

namespace GromovWitten.FixedMaps

/-- The generator on a section that extends to the interior of the disc. -/
theorem exists_discGenerator_eqOn {P Q μ : ℕ} {s : puncturedSections} {G : ℂ → Fin 3 → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hs : EqOn s.1 G puncturedDisc) :
    ∃ G' : ℂ → Fin 3 → ℂ, DifferentiableOn ℂ G' (ball 0 1) ∧
      EqOn (discGenerator P Q μ s).1 G' puncturedDisc ∧
        ∀ i, G' 0 i = discWeight P Q μ i * I * G 0 i := by
  refine ⟨fun z i => I * (discWeight P Q μ i * G z i - z * deriv (fun w => G w i) z),
    differentiableOn_pi.2 fun i => (((differentiableOn_pi.1 hG i).const_mul _).sub
      (differentiableOn_id.mul ((differentiableOn_pi.1 hG i).deriv isOpen_ball))).const_mul I,
    fun z hz => funext fun i => ?_, fun i => by ring⟩
  have h : (fun w => s.1 w i) =ᶠ[𝓝 z] fun w => G w i :=
    Filter.eventually_of_mem (isOpen_puncturedDisc.mem_nhds hz) fun w hw => congrFun (hs hw) i
  rw [discGenerator_apply s hz, hs hz, h.deriv_eq]

theorem centreValue_discGenerator {P Q μ : ℕ} {s : puncturedSections}
    (hs : s ∈ (interiorSections P Q μ).toSubmodule)
    (hs' : discGenerator P Q μ s ∈ (interiorSections P Q μ).toSubmodule) (i : Fin 3) :
    centreValue P Q μ ⟨discGenerator P Q μ s, hs'⟩ i =
      discWeight P Q μ i * I * centreValue P Q μ ⟨s, hs⟩ i := by
  obtain ⟨G, hG, hsG⟩ := hs
  obtain ⟨G', hG', hsG', h⟩ := exists_discGenerator_eqOn (P := P) (Q := Q) (μ := μ) hG hsG
  rw [centreValue_eq hG hsG, centreValue_eq hG' hsG', h]

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- The weights of a disc are multiples of those of the circle on the tangent space of `X`. -/
theorem discWeight_eq (P Q μ : ℕ) (i : Fin 3) :
    (discWeight P Q μ i : ℂ) = μ * braneWeights P Q 1 i.rev := by
  fin_cases i <;> simp [discWeight, braneWeights] <;> ring

/-- The torus on the value of a section at a special point of the domain. -/
theorem sectionAction_special (A : AssembledMap Γ m) (t w : ℂ) {l : ℤ}
    (v : lineSections A.map.curve.node A.map.toFun l) {y : A.map.curve.carrier}
    (hy : y ∈ A.map.curve.specialSet) :
    (sectionAction A.map.mdifferentiable (A.isTorusField t) w l v).1 false y = w * v.1 false y := by
  by_cases hb : A.map.toFun y = framePole false
  · rw [((sectionAction A.map.mdifferentiable (A.isTorusField t) w l v).2.1 false y).2 hb,
      (v.2.1 false y).2 hb, mul_zero]
  · refine (sectionAction_apply A.map.mdifferentiable (A.isTorusField t) w l v hb).trans ?_
    have h : fieldDerivative (A.torusField t) (v.1 false) y = 0 :=
      mul_eq_zero_of_left ((A.isRotation t).mem.2 y hy) _
    exact (congrArg (_ - ·) h).trans (sub_zero _)

variable {P Q : ℕ} {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (ε : ℝ)

/-- The generator of the circle on the sections over the closed part and over the discs. -/
def partsGenerator (A : AssembledMap Γ m) : Module.End ℝ
    ((∀ i, lineSections A.map.curve.node A.map.toFun (lineDegree i)) × ∀ j, discH0 P Q ε (μ j)) :=
  LinearMap.prodMap
    ((NaturalRepresentation.tangentSections Γ m (-(P + Q)) (braneWeights P Q 1)).toReal.generator A)
    (LinearMap.pi fun j => (μ j : ℝ)⁻¹ • discH0Generator hP hQ (hμ j) ε ∘ₗ LinearMap.proj j)

/-- The circle turns the differences of the values at the nodes. -/
theorem nodeDifference_partsGenerator (A : AssembledMap Γ m) (p) (j : Fin h) (i : Fin 3) :
    nodeDifference A.map P Q ε μ (partsGenerator hP hQ hμ ε A p) j i =
      braneWeights P Q 1 i.rev * I * nodeDifference A.map P Q ε μ p j i := by
  have hμ' : (μ j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hμ j).ne'
  have h1 := sectionAction_special A (-(P + Q)) (braneWeights P Q 1 i.rev) (p.1 i.rev)
    (y := A.map.curve.mark (j.castAdd n)) (.inr ⟨_, rfl⟩)
  have h2 := centreValue_discGenerator (p.2 j).2.1 (discH0Generator hP hQ (hμ j) ε (p.2 j)).2.1 i
  have h3 := congrFun (map_smul (centreValue P Q (μ j)) (μ j : ℝ)⁻¹
    ⟨(discH0Generator hP hQ (hμ j) ε (p.2 j)).1, (discH0Generator hP hQ (hμ j) ε (p.2 j)).2.1⟩) i
  refine (congrArg₂ (fun x y : ℂ => I * x - y) h1
    (h3.trans (congrArg ((μ j : ℝ)⁻¹ • ·) h2))).trans (Eq.trans ?_ (mul_sub _ _ _).symm)
  rw [discWeight_eq, real_smul, ofReal_inv, ofReal_natCast]
  refine congrArg₂ (· - ·) (by ring) ?_
  rw [mul_assoc (μ j : ℂ), mul_assoc (μ j : ℂ), inv_mul_cancel_left₀ hμ']

/-- Isomorphisms of the closed parts respect the differences of the values at the nodes. -/
theorem nodeDifference_map {A A' : AssembledMap Γ m} (I : A.Iso A') (p :
    (∀ i, lineSections A.map.curve.node A.map.toFun (lineDegree i)) × ∀ j, discH0 P Q ε (μ j)) :
    nodeDifference A'.map P Q ε μ ((NaturalRepresentation.tangentSections Γ m (-(P + Q))
      (braneWeights P Q 1)).map I p.1, p.2) = nodeDifference A.map P Q ε μ p :=
  funext₂ fun _ i => congrArg (· - _) (congrArg ((p.1 i.rev).1 false) (I.symm.isIso.2.1 _))

/-- The **deformations of the maps with discs**, as representations of the circle: the holomorphic
sections of `u^*TX` with boundary values tangent to the brane.  They converge when their values do
so.  For every cover of the curve they are its Čech group `H⁰`
(`GromovWitten.FixedMaps.NodeCover.equivJoinSections`), and they consist of the sections over the
closed part and of the modes of the discs (`GromovWitten.FixedMaps.joinSectionsEquiv`). -/
def NaturalRealRepresentation.joinSections : NaturalRealRepresentation Γ m where
  space A := LinearMap.ker (nodeDifference A.map P Q ε μ)
  generator A := (partsGenerator hP hQ hμ ε A).restrict fun p hp => funext₂ fun j i => by
    rw [nodeDifference_partsGenerator, LinearMap.mem_ker.1 hp]
    exact mul_zero _
  map {A A'} I := (((NaturalRepresentation.tangentSections Γ m (-(P + Q))
    (braneWeights P Q 1)).map I).restrictScalars ℝ |>.prodMap LinearMap.id).restrict fun p hp =>
      (nodeDifference_map ε I p).trans hp
  map_generator {A A'} I p := Subtype.ext (Prod.ext ((NaturalRepresentation.tangentSections Γ m
    (-(P + Q)) (braneWeights P Q 1)).toReal.map_generator I p.1.1) rfl)
  TendsTo h p p₀ := (NaturalRepresentation.tangentSections Γ m (-(P + Q))
    (braneWeights P Q 1)).TendsTo h (fun k => (p k).1.1) p₀.1.1 ∧
      ∀ j z, Tendsto (fun k => ((p k).1.2 j).1.1 z) atTop (𝓝 ((p₀.1.2 j).1.1 z))

end GromovWitten.FixedMaps
