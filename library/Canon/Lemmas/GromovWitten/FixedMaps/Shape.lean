/-
The vertices, covers and automorphisms of a stable map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The shape of a stable map

The components of a stable map on which it is not constant are its covers.  Its vertices over a
point are the parts that nodes and constant components join together.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.automorphisms`: the automorphisms, a group of permutations.
* `GromovWitten.FixedMaps.StableMap.Cover`, `GromovWitten.FixedMaps.StableMap.Vertex`.
-/

open Function Set Topology

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} (f : StableMap g n d)

/-- The automorphisms of a stable map, as permutations of the normalisation. -/
def automorphisms : Subgroup (Equiv.Perm f.curve.carrier) where
  carrier := {σ | ∃ e, IsIso f f e ∧ e.toEquiv = σ}
  one_mem' := ⟨_, isIso_refl f, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    exact ⟨_, he'.trans he, rfl⟩
  inv_mem' := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨_, he.symm, rfl⟩

variable {f} in
theorem mem_automorphisms {σ : Equiv.Perm f.curve.carrier} :
    σ ∈ f.automorphisms ↔ ∃ e, IsIso f f e ∧ e.toEquiv = σ :=
  Iff.rfl

variable {f} in
/-- Automorphisms are continuous. -/
theorem continuous_automorphism (σ : f.automorphisms) : Continuous σ.1 := by
  obtain ⟨_, e, -, rfl⟩ := σ
  exact e.mdifferentiable_toFun.continuous

variable {f} in
/-- Automorphisms respect the map. -/
theorem toFun_automorphism (σ : f.automorphisms) (x : f.curve.carrier) :
    f.toFun (σ.1 x) = f.toFun x := by
  obtain ⟨_, e, he, rfl⟩ := σ
  exact he.2.2 x

variable {f} in
/-- Automorphisms respect the nodes. -/
theorem map_mem_nodePairs (σ : f.automorphisms) {z : Sym2 f.curve.carrier}
    (hz : z ∈ f.curve.nodePairs) : Sym2.map σ.1 z ∈ f.curve.nodePairs := by
  obtain ⟨_, e, he, rfl⟩ := σ
  exact he.1 ▸ mem_image_of_mem _ hz

/-- The **covers** in a stable map: the components of the normalisation on which the map is not
constant. -/
def Cover : Type :=
  {K : ConnectedComponents f.curve.carrier //
    ∃ x y, ConnectedComponents.mk x = K ∧ ConnectedComponents.mk y = K ∧ f.toFun x ≠ f.toFun y}

/-- The **vertices** of a stable map over a point `q` of the sphere: the classes of points over `q`
that lie on one component of the normalisation or are joined by a node.  On a cover `z ↦ z ^ d` one
point lies over `0` and one over `∞`, so that for the maps which the circle fixes these are the
connected components of the fibres over `0` and `∞`. -/
def Vertex (q : OnePoint ℂ) : Type :=
  Quot fun x y : {x // f.toFun x = q} =>
    ConnectedComponents.mk x.1 = ConnectedComponents.mk y.1 ∨ s(x.1, y.1) ∈ f.curve.nodePairs

instance : MulAction f.automorphisms f.Cover where
  smul σ K := ⟨(continuous_automorphism σ).connectedComponentsMap K.1, by
    obtain ⟨_, x, y, rfl, hy, hxy⟩ := K
    refine ⟨σ.1 x, σ.1 y, rfl, ?_, ?_⟩
    · exact congrArg (continuous_automorphism σ).connectedComponentsMap hy
    · rwa [toFun_automorphism, toFun_automorphism]⟩
  one_smul := by
    rintro ⟨_, x, y, rfl, _⟩
    rfl
  mul_smul := by
    rintro σ τ ⟨_, x, y, rfl, _⟩
    rfl

instance (q : OnePoint ℂ) : MulAction f.automorphisms (f.Vertex q) where
  smul σ := Quot.map (fun x => ⟨σ.1 x, (toFun_automorphism σ x.1).trans x.2⟩) fun x y h =>
    h.imp (congrArg (continuous_automorphism σ).connectedComponentsMap) (map_mem_nodePairs σ)
  one_smul := by
    rintro ⟨x⟩
    rfl
  mul_smul := by
    rintro σ τ ⟨x⟩
    rfl

/-- The normalisation has finitely many components. -/
theorem finite_connectedComponents : Finite (ConnectedComponents f.curve.carrier) := by
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  infer_instance

instance : Finite f.Cover :=
  have := f.finite_connectedComponents
  Subtype.finite

instance (q : OnePoint ℂ) : Finite (f.Vertex q) := by
  have := f.finite_connectedComponents
  refine Finite.of_surjective (fun K : {K : ConnectedComponents f.curve.carrier //
    ∃ x : {x // f.toFun x = q}, ConnectedComponents.mk x.1 = K} => Quot.mk _ K.2.choose) ?_
  rintro ⟨x⟩
  exact ⟨⟨_, x, rfl⟩, Quot.sound (Or.inl (Exists.choose_spec (⟨x, rfl⟩ : ∃ y : {x // f.toFun x = q},
    ConnectedComponents.mk y.1 = ConnectedComponents.mk x.1)))⟩

end GromovWitten.FixedMaps.StableMap
