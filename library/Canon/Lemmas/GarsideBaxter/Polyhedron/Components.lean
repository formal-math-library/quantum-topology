import Canon.Lemmas.GarsideBaxter.Polyhedron.Basic
import Mathlib.Logic.Relation
import Mathlib.Topology.LocallyFinite

/-!
# Connectedness of a complex

Two vertices are adjacent when a face holds both. In a finitely null complex every vertex is
reached from every other, and the inclusions of finite subcomplexes contract.

* `GarsideBaxter.Polyhedron.continuous_of_simplices`: gluing over the simplices.
* `GarsideBaxter.Polyhedron.IsFinitelyNull.exists_nullhomotopic`: inclusions contract.
* `GarsideBaxter.Polyhedron.IsFinitelyNull.reach`: connectedness.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {V : Type*} {K L : PreAbstractSimplicialComplex V}

/-- Two vertices lie in one face. -/
def Adj (K : PreAbstractSimplicialComplex V) (u v : V) : Prop := ∃ σ ∈ K.faces, u ∈ σ ∧ v ∈ σ

/-- One vertex is reached from another through faces. -/
def Reach (K : PreAbstractSimplicialComplex V) : V → V → Prop := Relation.ReflTransGen (Adj K)

/-- More faces reach more vertices. -/
theorem Reach.mono {u v : V} (hKL : K ≤ L) (h : Reach K u v) : Reach L u v :=
  Relation.ReflTransGen.mono (fun _ _ ⟨σ, hσ, hu, hv⟩ => ⟨σ, hKL hσ, hu, hv⟩) _ _ h

/-- The vertices of a face are reached from one another. -/
theorem reach_of_mem {σ : Finset V} (hσ : σ ∈ K.faces) {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) :
    Reach K u v :=
  Relation.ReflTransGen.single ⟨σ, hσ, hu, hv⟩

/-- A vertex of a face is a face. -/
theorem singleton_mem {σ : Finset V} (hσ : σ ∈ K.faces) {v : V} (hv : v ∈ σ) : {v} ∈ K.faces :=
  (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

/-- A walk uses finitely many faces. -/
theorem Reach.exists_finite {u v : V} (h : Reach K u v) :
    ∃ L : PreAbstractSimplicialComplex V, L.faces.Finite ∧ L ≤ K ∧ Reach L u v := by
  induction h with
  | refl => exact ⟨generated ∅, finite_generated finite_empty, generated_le (empty_subset _), .refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨L, hL, hLK, hub⟩ := ih
    obtain ⟨σ, hσ, hb, hc⟩ := hbc
    exact ⟨L ⊔ generated {σ}, hL.union (finite_generated (finite_singleton σ)),
      sup_le hLK (generated_le (singleton_subset_iff.2 hσ)),
      (hub.mono le_sup_left).trans <| reach_of_mem
        ((le_sup_right : generated {σ} ≤ L ⊔ generated {σ})
          (mem_generated (mem_singleton σ) ⟨b, hb⟩)) hb hc⟩

/-- A point of a polyhedron is positive at some vertex. -/
theorem exists_pos {z : V → ℝ} (hz : z ∈ carrier K) : ∃ v, 0 < z v := by
  obtain ⟨σ, hσ, -, h⟩ := exists_support hz
  exact (K.isRelLowerSet_faces hσ).1.imp fun v hv => h v hv

/-- A point of a simplex is positive only on its vertices. -/
theorem mem_of_pos {σ : Finset V} {z : V → ℝ} (hz : z ∈ simplex σ) {v : V} (hv : 0 < z v) :
    v ∈ σ :=
  by_contra fun h => hv.ne' (hz.2.1 v h)

/-- A map on the polyhedron of a finite complex is continuous when it is so on each simplex. -/
theorem continuous_of_simplices {Y : Type*} [TopologicalSpace Y] (hL : L.faces.Finite)
    {f : carrier L → Y} (h : ∀ σ ∈ L.faces, ∃ g : (V → ℝ) → Y,
      ContinuousOn g (simplex σ) ∧ ∀ z : carrier L, (z : V → ℝ) ∈ simplex σ → f z = g z) :
    Continuous f := by
  have := hL.to_subtype
  refine (locallyFinite_of_finite
    fun σ : L.faces => ((↑) : carrier L → V → ℝ) ⁻¹' simplex (σ : Finset V)).continuous
    (eq_univ_of_forall fun z => ?_)
    (fun σ => (isCompact_simplex _).isClosed.preimage continuous_subtype_val) fun σ => ?_
  · obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.2
    exact mem_iUnion.2 ⟨⟨σ, hσ⟩, hz⟩
  · obtain ⟨g, hg, hfg⟩ := h σ σ.2
    exact (hg.comp continuous_subtype_val.continuousOn fun _ hz => hz).congr hfg

/-- The polyhedron of a finite complex is homeomorphic to a compact set of some `Fin n → ℝ`. -/
theorem exists_homeomorph_fin (hL : L.faces.Finite) :
    ∃ (n : ℕ) (Z : Set (Fin n → ℝ)), IsCompact Z ∧ Nonempty (carrier L ≃ₜ Z) := by
  classical
  let S : Finset V := hL.toFinset.biUnion id
  have : CompactSpace (carrier L) := isCompact_iff_compactSpace.1 (isCompact_carrier hL)
  let e : carrier L → Fin S.card → ℝ := fun z i => (z : V → ℝ) (S.equivFin.symm i)
  have he : Continuous e := continuous_pi fun i =>
    (continuous_apply _).comp continuous_subtype_val
  have hinj : Function.Injective e := by
    intro z z' h
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ S
    · simpa [e] using congrFun h (S.equivFin ⟨v, hv⟩)
    · have hzero : ∀ y : carrier L, (y : V → ℝ) v = 0 := fun y => by
        obtain ⟨σ, hσ, hy⟩ := mem_carrier.1 y.2
        exact hy.2.1 v fun h => hv (Finset.mem_biUnion.2 ⟨σ, hL.mem_toFinset.2 hσ, h⟩)
      rw [hzero, hzero]
  exact ⟨S.card, range e, isCompact_range he,
    ⟨(he.isClosedEmbedding hinj).isEmbedding.toHomeomorph⟩⟩

/-- In a finitely null complex the inclusion of a finite subcomplex contracts in a larger one. -/
theorem IsFinitelyNull.exists_nullhomotopic (hK : IsFinitelyNull K) (hL : L.faces.Finite)
    (hLK : L ≤ K) : ∃ (L' : PreAbstractSimplicialComplex V) (h : L ≤ L'),
      L'.faces.Finite ∧ L' ≤ K ∧ (inclusion h).Nullhomotopic := by
  obtain ⟨n, Z, hZ, ⟨e⟩⟩ := exists_homeomorph_fin hL
  have := isCompact_iff_compactSpace.1 hZ
  obtain ⟨L', h, hfin, hL'K, hnull⟩ := hK.2 Z L hL hLK (e.symm : C(Z, carrier L))
  refine ⟨L', h, hfin, hL'K, ?_⟩
  have := hnull.comp_left (e : C(carrier L, Z))
  rwa [ContinuousMap.comp_assoc, Homeomorph.symm_comp_toContinuousMap, ContinuousMap.comp_id]
    at this

/-- A finitely null complex is connected. -/
theorem IsFinitelyNull.reach (hK : IsFinitelyNull K) {u v : V} (hu : {u} ∈ K.faces)
    (hv : {v} ∈ K.faces) : Reach K u v := by
  classical
  have hf : (generated ({{u}, {v}} : Set (Finset V))).faces.Finite :=
    finite_generated (toFinite _)
  obtain ⟨L', hle, hfin, hL'K, c, ⟨H⟩⟩ := hK.exists_nullhomotopic hf
    (generated_le (insert_subset hu (singleton_subset_iff.2 hv)))
  let s : carrier L' → Prop := fun z => Reach L' u (exists_pos z.2).choose
  have hs : ∀ σ ∈ L'.faces, ∀ z : carrier L', (z : V → ℝ) ∈ simplex σ → ∀ w ∈ σ,
      (s z ↔ Reach L' u w) := fun σ hσ z hz w hw =>
    have hp := mem_of_pos hz (exists_pos z.2).choose_spec
    ⟨fun h => h.trans (reach_of_mem hσ hp hw), fun h => h.trans (reach_of_mem hσ hw hp)⟩
  have hcont : Continuous fun z => decide (s z) := continuous_of_simplices hfin fun σ hσ => by
    obtain ⟨w, hw⟩ := (L'.isRelLowerSet_faces hσ).1
    exact ⟨fun _ => decide (Reach L' u w), continuousOn_const,
      fun z hz => decide_eq_decide.2 (hs σ hσ z hz w hw)⟩
  have hvert : ∀ w, ({w} : Finset V) ∈ ({{u}, {v}} : Set (Finset V)) →
      (decide (Reach L' u w) = decide (s c)) := by
    intro w hw
    have hmem := mem_generated hw (Finset.singleton_nonempty w)
    let x : carrier (generated ({{u}, {v}} : Set (Finset V))) :=
      ⟨Pi.single w 1, mem_carrier.2 ⟨_, hmem, single_mem_simplex (Finset.mem_singleton_self w)⟩⟩
    refine Eq.trans ?_ (congrArg (fun z => decide (s z)) (H.apply_one x))
    refine Eq.trans ?_ ((IsPreconnected.constant isPreconnected_univ
      (hcont.comp (by fun_prop : Continuous fun t : unitInterval => H (t, x))).continuousOn
      (mem_univ 0) (mem_univ 1)))
    simp only [Function.comp_apply, H.apply_zero]
    exact (decide_eq_decide.2 (hs {w} (hle hmem) _ (single_mem_simplex
      (Finset.mem_singleton_self w)) w (Finset.mem_singleton_self w))).symm
  have h := (hvert v (mem_insert_of_mem _ rfl)).trans (hvert u (mem_insert _ _)).symm
  exact ((decide_eq_decide.1 h).2 .refl).mono hL'K

end GarsideBaxter.Polyhedron
