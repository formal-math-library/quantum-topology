/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Exists

/-!
# Parts of regions

A region is a part of another if it is embedded into the other, with its orientation and with the
degrees of paths.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Part`: parts of regions.
* `FurtherTheorems.GraphHQFT.Region.Part.ofMap`: parts by an embedding of the manifolds around.
* `FurtherTheorems.GraphHQFT.Region.Part.lift`: the embedding of the spaces of systems.
* `FurtherTheorems.GraphHQFT.Region.Part.pull`: a system in a part with the degrees of the larger
  region.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology
open scoped Manifold

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

/-- **A part of a region**: an embedding of the one region into the other.  It preserves
orientation, read in local homology, and leads points off the graph to points off the graph.  The
degrees of paths off the graphs agree up to a gauge that is one at the vertices of the triangles. -/
structure Part (Q P : Region X x) (φ : FundamentalGroup.Concat X x ≃* G) where
  /-- The embedding, which is used on the region only. -/
  map : Q.around.W → P.around.W
  continuousOn : ContinuousOn map Q.carrier
  injOn : InjOn map Q.carrier
  mapsTo : MapsTo map Q.carrier P.carrier
  isLocalCycleAt : ∀ q : Q.carrier, (q : Q.around.W) ∉ Q.rim → ∀ c : singularChain Q.carrier 3,
    Manifold.IsLocalCycleAt Q.around.orientation.toOrientation
        (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) q →
      Manifold.IsLocalCycleAt P.around.orientation.toOrientation
        (singularChainPush 3 ⟨Q.carrier.domRestrict map, continuousOn.domRestrict⟩ c) (map q)
  notMem_graph : ∀ q ∈ Q.carrier, q ∉ Q.graph → map q ∉ P.graph
  /-- The gauge. -/
  gauge : Q.around.W → G
  gauge_vertex : ∀ i l, gauge (Q.face i (stdSimplex.vertex l)) = 1
  deg_eq : ∀ {a b : ↥Q.graphᶜ} {a' b' : ↥P.graphᶜ} (p : Path a b) (p' : Path a' b'),
    (∀ s, (p s : Q.around.W) ∈ Q.carrier) → (∀ s, (p' s : P.around.W) = map (p s)) →
      (pathsDegree φ P.map P.path).deg p' =
        (gauge a)⁻¹ * (pathsDegree φ Q.map Q.path).deg p * gauge b

namespace Part

variable {Q P : Region X x} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A part by an embedding of the manifolds around. -/
@[simps map gauge]
def ofMap (f : C(Q.around.W, P.around.W)) (hf : Injective f) (hm : MapsTo f Q.carrier P.carrier)
    (hl : ∀ q ∈ Q.carrier \ Q.rim, ∀ c : singularChain Q.around.W 3,
      Manifold.IsLocalCycleAt Q.around.orientation.toOrientation c q →
        Manifold.IsLocalCycleAt P.around.orientation.toOrientation (singularChainPush 3 f c) (f q))
    (hg : ∀ q ∈ Q.carrier, q ∉ Q.graph → f q ∉ P.graph) (l : Q.around.W → G)
    (hv : ∀ i r, l (Q.face i (stdSimplex.vertex r)) = 1)
    (hd : ∀ {a b : ↥Q.graphᶜ} {a' b' : ↥P.graphᶜ} (p : Path a b) (p' : Path a' b'),
      (∀ s, (p s : Q.around.W) ∈ Q.carrier) → (∀ s, (p' s : P.around.W) = f (p s)) →
        (pathsDegree φ P.map P.path).deg p' =
          (l a)⁻¹ * (pathsDegree φ Q.map Q.path).deg p * l b) : Q.Part P φ where
  map := f
  continuousOn := f.continuous.continuousOn
  injOn := hf.injOn
  mapsTo := hm
  isLocalCycleAt q hq c h := by
    have := hl q ⟨q.2, hq⟩ _ h
    rwa [← singularChainPush_comp] at this
  notMem_graph := hg
  gauge := l
  gauge_vertex := hv
  deg_eq := hd

variable (f : Q.Part P φ) (S : Q.System φ) (T : P.System φ)

theorem _root_.FurtherTheorems.GraphHQFT.Region.System.place_mem (z : S.Space) :
    S.place z ∈ Q.carrier :=
  S.range_place ▸ mem_range_self z

/-- The space of a system in a part, embedded into the manifold around the larger region. -/
def onSpace : C(S.Space, P.around.W) :=
  ⟨fun z => f.map (S.place z), f.continuousOn.comp_continuous S.place.continuous S.place_mem⟩

theorem injective_onSpace : Injective (f.onSpace S) := fun a b h =>
  S.isEmbedding.injective (f.injOn (S.place_mem a) (S.place_mem b) h)

theorem map_place_mem (z : S.Space) : f.map (S.place z) ∈ range T.place :=
  T.range_place ▸ f.mapsTo (S.place_mem z)

/-- The embedding of the spaces of systems. -/
def lift : C(S.Space, T.Space) :=
  ⟨fun z => T.isEmbedding.toHomeomorph.symm ⟨f.onSpace S z, f.map_place_mem S T z⟩,
    T.isEmbedding.toHomeomorph.symm.continuous.comp ((f.onSpace S).continuous.subtype_mk _)⟩

theorem place_lift (z : S.Space) : T.place (f.lift S T z) = f.map (S.place z) :=
  congrArg Subtype.val (T.isEmbedding.toHomeomorph.apply_symm_apply _)

theorem injective_lift : Injective (f.lift S T) := fun a b h =>
  f.injective_onSpace S (by
    show f.map (S.place a) = f.map (S.place b)
    rw [← f.place_lift S T, h, f.place_lift])

/-- The inner points of the tetrahedra are not on the triangles. -/
theorem _root_.FurtherTheorems.GraphHQFT.Region.System.place_cell_notMem {t : Fin S.system.card}
    {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i) : S.place (S.system.cell t y) ∉ Q.rim :=
  fun h => by
    have h0 : (Finset.univ.filter fun i => y i = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ => (hy i).ne'
    obtain ⟨j, hj, -⟩ := (S.system.mem_boundary t y (by rw [h0]; exact zero_le_one)).1 h
    exact (hy j).ne' hj

/-- The chain of a system in a part is a local cycle in the larger region. -/
theorem isLocalCycleAt_place {z : S.Space} (hz : S.place z ∉ Q.rim) :
    Manifold.IsLocalCycleAt P.around.orientation.toOrientation
      (singularChainPush 3 (f.onSpace S) S.system.chain) (f.map (S.place z)) := by
  have h := f.isLocalCycleAt ⟨_, S.place_mem z⟩ hz (singularChainPush 3
    ⟨fun z => ⟨S.place z, S.place_mem z⟩, S.place.continuous.subtype_mk _⟩ S.system.chain)
  rw [← singularChainPush_comp, ← singularChainPush_comp] at h
  exact h (S.isLocalCycleAt z hz)

/-- A system in a part with the degrees of the larger region. -/
def pull (hT : ∀ z, T.gauge z = 1) : Q.System φ :=
  { S with
    degree := T.degree.comap (f.lift S T)
    gauge := fun z => f.gauge (S.place z)
    gauge_vertex := fun z i l h => by rw [h, f.gauge_vertex]
    degree_free := fun {a b} p => by
      have hj : ∀ q : Q.free S.place, f.lift S T q.1 ∈ P.free T.place := fun q => by
        show T.place _ ∉ P.graph
        rw [place_lift]
        exact f.notMem_graph _ (S.place_mem q.1) q.2
      let j : C(Q.free S.place, P.free T.place) :=
        ⟨fun q => ⟨f.lift S T q.1, hj q⟩,
          ((f.lift S T).continuous.comp continuous_subtype_val).subtype_mk hj⟩
      refine (T.degree_free (p.map j.continuous)).trans ?_
      rw [hT, hT, inv_one, one_mul, mul_one]
      exact f.deg_eq (p.map (Q.freeMap S.place).continuous) _
        (fun s => S.place_mem (p s).1) fun s => f.place_lift S T _ }

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}

/-- A weight on a part, read on the larger region. -/
theorem weight_extend (hQ : Q.IsProper) {Ψ : (Q.around.W → R.Label) → (Q.around.W → ℕ) → k}
    (hΨ : Q.IsWeight R Ψ) (χ : T.Space → R.Label) (s : T.Space → ℕ) (b : P.around.W → R.Label)
    (b' : P.around.W → ℕ) (b₀ : Q.around.W → R.Label) (b₀' : Q.around.W → ℕ) :
    Ψ (extend T.place χ b ∘ f.map) (extend T.place s b' ∘ f.map) =
      Ψ (extend S.place (χ ∘ f.lift S T) b₀) (extend S.place (s ∘ f.lift S T) b₀') := by
  have hex : ∀ i q, ∃ z, S.place z = Q.face i q := fun i q => S.range_place.ge (hQ.face_mem i q)
  refine hΨ (fun i m => ?_) fun i => ?_
  · obtain ⟨z, hz⟩ := hex i (sideMiddlePoint m)
    rw [← hz, comp_apply, ← f.place_lift S T, T.isEmbedding.injective.extend_apply,
      S.isEmbedding.injective.extend_apply, comp_apply]
  · obtain ⟨z, hz⟩ := hex i stdSimplex.barycenter
    rw [← hz, comp_apply, ← f.place_lift S T, T.isEmbedding.injective.extend_apply,
      S.isEmbedding.injective.extend_apply, comp_apply]

end Part

end FurtherTheorems.GraphHQFT.Region

end
