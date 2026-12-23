import Canon.Lemmas.GarsideBaxter.Polyhedron.Basic
import Canon.Lemmas.Topology.CompactlyNull

/-!
# The weak topology on a polyhedron

The realisation of a complex has the points of the polyhedron, with the finest topology for which
all closed simplices map continuously into it. A compact set of it lies in a finite subcomplex, so
the realisation of a finitely null complex is compactly null.

* `GarsideBaxter.Polyhedron.Realization`: the space.
* `GarsideBaxter.Polyhedron.exists_finite_of_isCompact`: compact sets are in finite subcomplexes.
* `GarsideBaxter.Polyhedron.isCompactlyNull_realization`: finitely null gives compactly null.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {V : Type*}

/-- The realisation of a complex: the points of its polyhedron. -/
@[ext]
structure Realization (K : PreAbstractSimplicialComplex V) where
  /-- The weights of the point on the vertices. -/
  weight : V → ℝ
  /-- The weights lie in the polyhedron. -/
  mem : weight ∈ carrier K

variable {K L : PreAbstractSimplicialComplex V}

/-- The map of the simplex of a face into the realisation. -/
def ofSimplex {σ : Finset V} (hσ : σ ∈ K.faces) (z : simplex σ) : Realization K :=
  ⟨z, mem_carrier.2 ⟨σ, hσ, z.2⟩⟩

/-- The weak topology. -/
instance : TopologicalSpace (Realization K) :=
  ⨆ σ : K.faces, TopologicalSpace.coinduced (ofSimplex σ.2) inferInstance

/-- A set is closed when its traces on the simplices are. -/
theorem isClosed_iff_simplex {C : Set (Realization K)} :
    IsClosed C ↔ ∀ σ (hσ : σ ∈ K.faces), IsClosed (ofSimplex hσ ⁻¹' C) := by
  simp only [← isOpen_compl_iff, isOpen_iSup_iff, isOpen_coinduced, preimage_compl, Subtype.forall]

/-- A map out of the realisation is continuous when it is so on the simplices. -/
theorem continuous_iff_simplex {Y : Type*} [TopologicalSpace Y] {f : Realization K → Y} :
    Continuous f ↔ ∀ σ (hσ : σ ∈ K.faces), Continuous (f ∘ ofSimplex hσ) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom, Subtype.forall]

/-- The simplices map continuously into the realisation. -/
theorem continuous_ofSimplex {σ : Finset V} (hσ : σ ∈ K.faces) : Continuous (ofSimplex hσ) :=
  continuous_iff_simplex.1 continuous_id σ hσ

/-- The weights are continuous. -/
theorem continuous_weight : Continuous (Realization.weight : Realization K → V → ℝ) :=
  continuous_iff_simplex.2 fun _ _ => continuous_subtype_val

/-- A map whose weights are continuous and stay in a finite subcomplex is continuous. -/
theorem continuous_of_finite {Z : Type*} [TopologicalSpace Z] {f : Z → Realization K}
    (hf : Continuous fun x => (f x).weight) (hL : L.faces.Finite) (h : L ≤ K)
    (hfL : ∀ x, (f x).weight ∈ carrier L) : Continuous f := by
  have := hL.to_subtype
  refine (locallyFinite_of_finite fun σ : L.faces => {x | (f x).weight ∈ simplex σ.1}).continuous
    (eq_univ_of_forall fun x => ?_) (fun σ => (isCompact_simplex σ.1).isClosed.preimage hf)
    fun σ => continuousOn_iff_continuous_domRestrict.2
      (((continuous_ofSimplex (h σ.2)).comp
        ((hf.comp continuous_subtype_val).subtype_mk fun x => x.2)).congr fun _ => rfl)
  obtain ⟨σ, hσ, hx⟩ := mem_carrier.1 (hfL x)
  exact mem_iUnion.2 ⟨⟨σ, hσ⟩, hx⟩

/-- The polyhedron of a finite subcomplex maps continuously into the realisation. -/
def ofCarrier (hL : L.faces.Finite) (h : L ≤ K) : C(carrier L, Realization K) :=
  ⟨fun z => ⟨z, carrier_mono h z.2⟩,
    continuous_of_finite continuous_subtype_val hL h fun z => z.2⟩

/-- A compact set lies in a finite subcomplex. -/
theorem exists_finite_of_isCompact {C : Set (Realization K)} (hC : IsCompact C) :
    ∃ L : PreAbstractSimplicialComplex V, L.faces.Finite ∧ L ≤ K ∧
      ∀ z ∈ C, z.weight ∈ carrier L := by
  choose supp hsupp hmem hpos using fun z : Realization K => exists_support z.mem
  let S : Set (Finset V) := supp '' C
  choose a haC hsa using fun σ : S => σ.2
  -- one point over each support: such a set is closed, and so are its subsets
  have hclosed : ∀ B ⊆ range a, IsClosed B := fun B hB => isClosed_iff_simplex.2 fun τ hτ => by
    have hfin : (a '' {σ : S | σ.1 ⊆ τ}).Finite :=
      (τ.powerset.finite_toSet.preimage Subtype.val_injective.injOn |>.subset fun σ hσ =>
        Finset.mem_powerset.2 hσ).image a
    refine Set.Finite.isClosed ((hfin.preimage (f := ofSimplex hτ)
      fun x _ y _ hxy => Subtype.ext (congrArg Realization.weight hxy)).subset fun z hz => ?_)
    obtain ⟨σ, hσ⟩ := hB hz
    refine ⟨σ, fun v hv => ?_, hσ⟩
    by_contra h
    have hpos' := hpos (a σ) v ((hsa σ).symm ▸ hv)
    rw [hσ] at hpos'
    exact hpos'.ne' (z.2.2.1 v h)
  have hS : S.Finite := by
    have hrange : (range a).Finite := by
      have hd : DiscreteTopology (range a) := discreteTopology_iff_forall_isClosed.2 fun T => by
        rw [← preimage_image_eq T Subtype.val_injective]
        exact (hclosed _ (Subtype.coe_image_subset _ _)).preimage continuous_subtype_val
      exact (hC.of_isClosed_subset (hclosed _ subset_rfl)
        (range_subset_iff.2 haC)).finite (isDiscrete_iff_discreteTopology.2 hd)
    exact (hrange.image supp).subset fun σ hσ => ⟨a ⟨σ, hσ⟩, mem_range_self _, hsa ⟨σ, hσ⟩⟩
  refine ⟨generated S, finite_generated hS, generated_le (image_subset_iff.2 fun z _ => hsupp z),
    fun z hz => mem_carrier.2 ⟨supp z, mem_generated ⟨z, hz, rfl⟩
      (K.isRelLowerSet_faces (hsupp z)).1, hmem z⟩⟩

/-- The realisation of a finitely null complex is compactly null. -/
theorem isCompactlyNull_realization (hK : IsFinitelyNull K) :
    IsCompactlyNull (univ : Set (Realization K)) := by
  obtain ⟨σ, hσ⟩ := hK.1
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  classical
  refine ⟨⟨⟨_, mem_carrier.2 ⟨σ, hσ, single_mem_simplex hv⟩⟩, trivial⟩, fun Z _ _ _ f => ?_⟩
  obtain ⟨L, hL, hLK, hf⟩ := exists_finite_of_isCompact
    (isCompact_range (continuous_subtype_val.comp f.continuous))
  let g : C(Z, carrier L) := ⟨fun x => ⟨(f x).1.weight, hf _ ⟨x, rfl⟩⟩,
    (continuous_weight.comp (continuous_subtype_val.comp f.continuous)).subtype_mk _⟩
  obtain ⟨L', h, hL', hL'K, hnull⟩ := hK.2 Z L hL hLK g
  exact hnull.comp_right
    ⟨fun z => (⟨ofCarrier hL' hL'K z, trivial⟩ : (univ : Set (Realization K))), by fun_prop⟩

end GarsideBaxter.Polyhedron
