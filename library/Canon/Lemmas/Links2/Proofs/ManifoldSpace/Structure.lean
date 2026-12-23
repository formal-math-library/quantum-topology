/-
Continuous families of submanifolds with a field, as submanifolds with a tangential structure.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.StructuredValues
import Canon.CobordismProgram.Submanifolds.Proofs.Space
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Family
import Canon.Lemmas.Links2.Proofs.RepresentingSpace.FamilyClass
import Canon.Lemmas.Tangle.Higher.Rectilinear
import Canon.Published2.ManifoldSpace.Space

/-!
# Spaces of submanifolds with a field

In the proofs a submanifold of a Euclidean space `E` carries a field, and the kind of the field says
which values may sit at a point with a given tangent space.  The planes with an admissible value are
a space over the Grassmannian.  So a field is officially a tangential structure, a lift of the Gauss
map to this space, and the submanifold with the field is the graph of the structure.  For every kind
of fields the two notions have the same continuous families.

## Main definitions

* `Published2.Links.ManifoldSpace.ValuePlane D d`: the `d`-planes with an admissible value.
* `Published2.Links.ManifoldSpace.planeOf`: the plane, as a map to the subspaces of `E`.
* `Published2.Links.ManifoldSpace.graph d μ`: the graph of the structure of a member.

## Main results

* `Published2.Links.ManifoldSpace.isFamily_iff_isStructuredFamily`: continuous families.
* `Published2.Links.ManifoldSpace.familiesIso`: classes of families with members in a given set.
* `Published2.Links.ManifoldSpace.familyClassIso`: the spaces of submanifolds closed in an open set.
-/

open CategoryTheory CobordismProgram CobordismProgram.Submanifolds Filter HigherBord Set
open Published2.ManifoldSpace
open scoped Topology

noncomputable section

namespace Published2.Links.ManifoldSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `d`-dimensional planes of `E` with an admissible value of a kind of fields. -/
abbrev ValuePlane (D : FieldKind E) (d : ℕ) : Type :=
  {y : RealGrassmannian d E × D.Value // D.IsAdmissible y.1.toSubmodule y.2}

variable {D : FieldKind E} {d : ℕ} {U : Set E} {P : Type}

/-- The tangential structure of a kind of fields: the plane under a plane with a value. -/
def planeOf (y : ValuePlane D d) : Submodule ℝ E :=
  y.1.1.toSubmodule

theorem valuePlane_ext {y y' : ValuePlane D d} (h : planeOf y = planeOf y')
    (h' : y.1.2 = y'.1.2) : y = y' :=
  Subtype.ext (Prod.ext (RealGrassmannian.eq_of_toSubmodule_eq h) h')

variable (d) in
/-- The graph of the tangential structure of a member: its points with their tangent planes and
values. -/
def graph (μ : Member D) : Set (E × ValuePlane D d) :=
  {z | μ z.1 = some z.2.1.2 ∧ planeOf z.2 = tangentSpace (carrier μ) z.1}

variable [TopologicalSpace P] {v : P → Member D} {W : P → Set (E × ValuePlane D d)}

/-- The tangent plane and the value at a point of a family. -/
private def valuePlane (h : Submanifolds.IsFamily D d U v) (p : familyGraph v) : ValuePlane D d :=
  ⟨(Smoothing.tangentPlane h.isSubmanifold p, fieldValue v p), by
    rw [Smoothing.toSubmodule_tangentPlane]
    exact h.isAdmissible p⟩

private theorem mem_graph_iff (h : Submanifolds.IsFamily D d U v) {s : P} {e : E}
    {y : ValuePlane D d} : (e, y) ∈ graph d (v s) ↔
      ∃ he : (e, s) ∈ familyGraph v, valuePlane h ⟨(e, s), he⟩ = y := by
  have hT (he : (e, s) ∈ familyGraph v) :
      planeOf (valuePlane h ⟨(e, s), he⟩) = tangentSpace (carrier (v s)) e :=
    (Smoothing.toSubmodule_tangentPlane h.isSubmanifold _).trans
      (tangentSpan_eq_tangentSpace ((isFamily_iff.1 h).1.isSubmanifold s) he)
  constructor
  · rintro ⟨hy, hp⟩
    have he : (e, s) ∈ familyGraph v := Option.isSome_iff_exists.2 ⟨_, hy⟩
    exact ⟨he, valuePlane_ext ((hT he).trans hp.symm)
      (Option.some_injective _ ((some_fieldValue v _).trans hy))⟩
  · rintro ⟨he, rfl⟩
    exact ⟨(some_fieldValue v ⟨(e, s), he⟩).symm, hT he⟩

theorem fst_image_graph (h : Submanifolds.IsFamily D d U v) (s : P) :
    Prod.fst '' graph d (v s) = carrier (v s) := by
  ext e
  constructor
  · rintro ⟨⟨e, y⟩, hy, rfl⟩
    exact ((mem_graph_iff h).1 hy).1
  · exact fun he => ⟨_, (mem_graph_iff h).2 ⟨he, rfl⟩, rfl⟩

/-- The graphs of the members of a family are a continuous family of submanifolds with structure. -/
theorem isStructuredFamily_graph (h : Submanifolds.IsFamily D d U v) :
    IsStructuredFamily ⊤ d U planeOf fun s => graph d (v s) where
  eq_of_mem h1 h2 := by
    obtain ⟨-, rfl⟩ := (mem_graph_iff h).1 h1
    obtain ⟨-, rfl⟩ := (mem_graph_iff h).1 h2
    rfl
  isContinuousFamily := by
    simpa only [fst_image_graph h] using (isFamily_iff.1 h).1
  eventually_mem {s e y} hy O hO := by
    obtain ⟨he, rfl⟩ := (mem_graph_iff h).1 hy
    have hc : Continuous (valuePlane h) :=
      ((Smoothing.continuous_tangentPlane h.isSubmanifold).prodMk h.continuous_value).subtype_mk _
    have h1 := hc.continuousAt.eventually hO
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [(continuous_swap.tendsto (s, e)).eventually h1] with z hz y' hy'
    obtain ⟨he', rfl⟩ := (mem_graph_iff h).1 hy'
    exact hz _ rfl
  tangentSpace_eq hy := by
    rw [fst_image_graph h]
    exact hy.2.symm

open Classical in
/-- The member with a given graph. -/
def ofGraph (W : Set (E × ValuePlane D d)) : Member D := fun e =>
  if h : ∃ y, (e, y) ∈ W then some h.choose.1.2 else none

private theorem ofGraph_of_mem (hW : IsStructuredFamily ⊤ d U planeOf W) {s : P} {e : E}
    {y : ValuePlane D d} (hy : (e, y) ∈ W s) : ofGraph (W s) e = some y.1.2 := by
  have h : ∃ y, (e, y) ∈ W s := ⟨y, hy⟩
  rw [ofGraph, dif_pos h, hW.eq_of_mem h.choose_spec hy]

private theorem carrier_ofGraph (W : Set (E × ValuePlane D d)) :
    carrier (ofGraph W) = Prod.fst '' W := by
  ext e
  by_cases h : ∃ y, (e, y) ∈ W <;> simp [carrier, ofGraph]

/-- A continuous family of submanifolds with structure comes from a family of the proofs. -/
theorem isFamily_ofGraph (h : IsStructuredFamily ⊤ d U planeOf W) :
    Submanifolds.IsFamily D d U fun s => ofGraph (W s) := by
  have hval (p : familyGraph fun s => ofGraph (W s)) :
      ∃ y, (p.1.1, y) ∈ W p.1.2 ∧ fieldValue (fun s => ofGraph (W s)) p = y.1.2 := by
    obtain ⟨⟨e, y⟩, hy, he⟩ := (carrier_ofGraph _).subset p.2
    obtain rfl : e = p.1.1 := he
    exact ⟨y, hy, Option.some_injective _ ((some_fieldValue _ p).trans (ofGraph_of_mem h hy))⟩
  refine isFamily_iff.2 ⟨?_, continuous_iff_continuousAt.2 fun p => ?_, fun p => ?_⟩
  · simpa only [carrier_ofGraph] using h.isContinuousFamily
  · obtain ⟨y, hy, hp⟩ := hval p
    refine fun O hO => mem_map.2 ?_
    rw [hp] at hO
    have h1 := h.eventually_mem hy _ ((continuous_subtype_val.snd.tendsto y).eventually hO)
    have h2 : Tendsto (fun q : familyGraph fun s => ofGraph (W s) => q.1.swap) (𝓝 p)
        (𝓝 (p.1.2, p.1.1)) := (continuous_swap.comp continuous_subtype_val).tendsto p
    filter_upwards [h2.eventually h1] with q hq
    obtain ⟨y', hy', hq'⟩ := hval q
    rw [mem_preimage, hq']
    exact hq y' hy'
  · obtain ⟨y, hy, hp⟩ := hval p
    rw [hp, carrier_ofGraph, h.tangentSpace_eq hy]
    exact y.2

theorem graph_ofGraph (h : IsStructuredFamily ⊤ d U planeOf W) (s : P) :
    graph d (ofGraph (W s)) = W s := by
  ext ⟨e, y⟩
  constructor
  · rintro ⟨hy, hp⟩
    have he : e ∈ carrier (ofGraph (W s)) := Option.isSome_iff_exists.2 ⟨_, hy⟩
    rw [carrier_ofGraph] at he hp
    obtain ⟨⟨e, y'⟩, hy', rfl⟩ := he
    obtain rfl : y' = y := valuePlane_ext ((h.tangentSpace_eq hy').symm.trans hp.symm)
      (Option.some_injective _ ((ofGraph_of_mem h hy').symm.trans hy))
    exact hy'
  · intro hy
    refine ⟨ofGraph_of_mem h hy, ?_⟩
    rw [carrier_ofGraph, h.tangentSpace_eq hy]

private theorem ofGraph_graph_aux (h : IsStructuredFamily ⊤ d U planeOf fun s => graph d (v s))
    {s : P} (hs : Prod.fst '' graph d (v s) = carrier (v s)) : ofGraph (graph d (v s)) = v s := by
  funext e
  by_cases he : e ∈ carrier (v s)
  · obtain ⟨⟨e, y⟩, hy, rfl⟩ := hs.superset he
    exact (ofGraph_of_mem h hy).trans hy.1.symm
  · rw [eq_none_of_notMem he]
    exact eq_none_of_notMem (by rwa [carrier_ofGraph, hs])

theorem ofGraph_graph (h : Submanifolds.IsFamily D d U v) (s : P) :
    ofGraph (graph d (v s)) = v s :=
  ofGraph_graph_aux (isStructuredFamily_graph h) (fst_image_graph h s)

/-- **Continuous families of submanifolds with a field.**  Members with a field of any kind are a
family of the proofs exactly when all their values sit at tangent planes for which they are
admissible, and the graphs of the members are officially a continuous family of submanifolds with a
tangential structure. -/
theorem isFamily_iff_isStructuredFamily : Submanifolds.IsFamily D d U v ↔
    (∀ s, Prod.fst '' graph d (v s) = carrier (v s)) ∧
      IsStructuredFamily ⊤ d U planeOf fun s => graph d (v s) :=
  ⟨fun h => ⟨fst_image_graph h, isStructuredFamily_graph h⟩, fun h => by
    have h1 := isFamily_ofGraph h.2
    rwa [funext fun s => ofGraph_graph_aux h.2 (h.1 s)] at h1⟩

/-- **Classes of families of submanifolds.**  Take a class of families in the proofs: the families
of submanifolds closed in `U`, with a field of any kind, whose members have their graphs in a set
`S`.  It is the official space of submanifolds of `U` with structure that belong to `S`, by the
graphs. -/
def familiesIso {F : FamilyClass (Member D)} {S : Set (Set (E × ValuePlane D d))}
    (hF : ∀ {P : Type} [TopologicalSpace P] (v : P → Member D),
      F.IsMember v ↔ Submanifolds.IsFamily D d U v ∧ ∀ s, graph d (v s) ∈ S) :
    RepresentingSpace.families F ≅ (subspace ⊤ d U planeOf S).toFunctor :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun v := ⟨⟨fun s => graph d (v.1 s), isStructuredFamily_graph ((hF _).1 v.2).1⟩,
        ((hF _).1 v.2).2⟩
      invFun W := ⟨fun s => ofGraph (W.1.member s), (hF _).2
        ⟨isFamily_ofGraph W.1.isStructuredFamily,
          fun s => (graph_ofGraph W.1.isStructuredFamily s).symm ▸ W.2 s⟩⟩
      left_inv v := Subtype.ext (funext (ofGraph_graph ((hF _).1 v.2).1))
      right_inv W := Subtype.ext
        (StructuredFamily.ext (funext (graph_ofGraph W.1.isStructuredFamily))) })
    fun _ => rfl

/-- **Spaces of submanifolds.**  The class of the families of submanifolds closed in `U` with a
field of any kind is the official space of the submanifolds of `U` with structure. -/
def familyClassIso (D : FieldKind E) (d : ℕ) (U : Set E) :
    RepresentingSpace.families (familyClass D d U) ≅
      structuredFamilies ⊤ d U (planeOf : ValuePlane D d → Submodule ℝ E) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun v := ⟨fun s => graph d (v.1 s), isStructuredFamily_graph v.2⟩
      invFun W := ⟨fun s => ofGraph (W.member s), isFamily_ofGraph W.isStructuredFamily⟩
      left_inv v := Subtype.ext (funext (ofGraph_graph v.2))
      right_inv W := StructuredFamily.ext (funext (graph_ofGraph W.isStructuredFamily)) })
    fun _ => rfl

end Published2.Links.ManifoldSpace
