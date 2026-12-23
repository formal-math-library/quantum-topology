import Canon.Lemmas.Links2.ManifoldSpace.Continuous
import Canon.Published2.ManifoldSpace.Space

/-!
# The topological space of submanifolds with structure

The presheaf of the continuous families of submanifolds with structure consists of the continuous
maps to a topological space. Its points are the submanifolds with structure. Two of them are near
one another when the submanifolds are, and when the values of the structures over a compact set are.

## Main results

* `Published2.ManifoldSpace.continuous_iff_isStructuredFamily`: the continuous maps to this space.
* `Published2.ManifoldSpace.representableBy_structuredFamilies`: the space represents the presheaf.
-/

open CategoryTheory Opposite Set Filter HigherBord
open scoped Topology

namespace Published2.ManifoldSpace

section Topology

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]

/-- The submanifolds of `U` with a `ξ`-structure, as the graphs of the structures. -/
def StructuredSubmanifold (d : ℕ) (U : Set V) (ξ : Y → Submodule ℝ V) : Type _ :=
  {W : Set (V × Y) // IsStructuredFamily ⊤ d U ξ fun _ : Unit => W}

variable {d : ℕ} {U : Set V} {ξ : Y → Submodule ℝ V}

/-- The submanifold under a submanifold with structure. -/
def StructuredSubmanifold.carrier (W : StructuredSubmanifold d U ξ) : SubmanifoldSpace U d :=
  ⟨Prod.fst '' W.1, isContinuousFamily_const_iff.1 W.2.isContinuousFamily⟩

/-- The topology of the space of submanifolds with structure: the coarsest one for which the
submanifold depends continuously on the submanifold with structure, and for which the values of the
structure over a compact set lie in a given open set on an open set of manifolds. -/
instance : TopologicalSpace (StructuredSubmanifold d U ξ) :=
  .induced StructuredSubmanifold.carrier inferInstance ⊓ .generateFrom
    {s | ∃ (K : Set V) (O : Set Y), IsCompact K ∧ K ⊆ U ∧ IsOpen O ∧
      s = {W | ∀ z ∈ W.1, z.1 ∈ K → z.2 ∈ O}}

/-- **The continuous maps to the space of submanifolds with structure** are the continuous families
with control of all derivatives. -/
theorem continuous_iff_isStructuredFamily {P : Type*} [TopologicalSpace P] [FiniteDimensional ℝ V]
    (hU : IsOpen U) {F : P → StructuredSubmanifold d U ξ} :
    Continuous F ↔ IsStructuredFamily ⊤ d U ξ fun p => (F p).1 := by
  have := FiniteDimensional.proper ℝ V
  refine (continuous_inf_rng.trans (and_congr (continuous_induced_rng.trans
    (continuous_iff_isContinuousFamily hU)) continuous_generateFrom_iff)).trans ?_
  constructor
  · rintro ⟨h, hO⟩
    refine ⟨fun {p} => (F p).2.eq_of_mem (p := ()), h, fun {p x y} hy O hO' => ?_,
      fun {p} => (F p).2.tangentSpace_eq (p := ())⟩
    obtain ⟨O', hOO, hO', hyO⟩ := mem_nhds_iff.1 hO'
    have h1 := (F p).2.eventually_mem (p := ()) hy O' (hO'.mem_nhds hyO)
    have h2 : ∀ᶠ x' in 𝓝 x, x' ∈ U ∧ ∀ y', (x', y') ∈ (F p).1 → y' ∈ O' :=
      (eventually_mem_set.2 (hU.mem_nhds (h.subset p ⟨_, hy, rfl⟩))).and
        ((show Continuous fun x' : V => ((), x') by fun_prop).continuousAt.eventually h1)
    obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
    have h3 := (hO _ ⟨Metric.closedBall x r, O', isCompact_closedBall x r, fun z hz => (hrO hz).1,
      hO', rfl⟩).mem_nhds (x := p) fun z hz hzK => (hrO hzK).2 z.2 hz
    filter_upwards [prod_mem_nhds h3 (Metric.closedBall_mem_nhds x hr)] with z hz y' hy'
    exact hOO (hz.1 _ hy' hz.2)
  · refine fun h => ⟨h.isContinuousFamily, ?_⟩
    rintro _ ⟨K, O, hK, hKU, hO, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    have h1 : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, ∀ y, (x, y) ∈ (F q).1 → y ∈ O := by
      refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
      by_cases hxp : ∃ y, (x, y) ∈ (F p).1
      · obtain ⟨y, hy⟩ := hxp
        exact h.eventually_mem hy O (hO.mem_nhds (hp _ hy hx))
      · have h2 : (p, x) ∉ closure {z : P × V | z.2 ∈ Prod.fst '' (F z.1).1} := fun h3 => by
          obtain ⟨z, hz, rfl⟩ := h.isContinuousFamily.mem_of_mem_closure _ h3 (hKU hx)
          exact hxp ⟨_, hz⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h2] with z hz y hy
        exact (hz (subset_closure (mem_image_of_mem Prod.fst hy : z.2 ∈ _))).elim
    exact h1.mono fun q hq z hz hzK => hq _ hzK _ hz

end Topology

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace Y] {d : ℕ} {U : Set V} {ξ : Y → Submodule ℝ V}

/-- The topological space of submanifolds with structure represents the presheaf of the continuous
families with control of all derivatives. -/
def representableBy_structuredFamilies (hU : IsOpen U) :
    (structuredFamilies ⊤ d U ξ).RepresentableBy (TopCat.of (StructuredSubmanifold d U ξ)) where
  homEquiv :=
    { toFun f := ⟨fun p => (f.hom p).1, (continuous_iff_isStructuredFamily hU).1 f.hom.continuous⟩
      invFun W := TopCat.ofHom ⟨fun p => ⟨W.member p, W.isStructuredFamily.const ⊤ p⟩,
        (continuous_iff_isStructuredFamily hU).2 W.isStructuredFamily⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  homEquiv_comp _ _ := rfl

end Published2.ManifoldSpace
