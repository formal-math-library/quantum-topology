import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.DefectTQFT.Orbifold.Triangulation.Sanity
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.SuspendedSphere
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.Triangulation.SingularChainValue

/-!
# Triangulated closed manifolds as triangulated bordisms

A triangulation of a closed oriented manifold, with the signs of its top simplices, is one of the
bordism that the manifold is between two empty manifolds.

* `FurtherTheory.BordismStateSum.nonempty_orderedTriangulation`: closed manifolds are triangulated.
* `FurtherTheory.BordismStateSum.ofClosed`
* `FurtherTheory.BordismStateSum.suspension`: the 3-sphere with six vertices.
* `FurtherTheory.BordismStateSum.numVertices_eq_zero`: a manifold without points has no vertices.
* `FurtherTheory.BordismStateSum.exists_orientation`: the signs of a closed manifold.
* `FurtherTheory.BordismStateSum.relativeStateSum_eq_invariant_of_isEmpty`: without vertices at the
  ends the relative state sum is the invariant of the complex.
-/

noncomputable section

namespace FurtherTheory.BordismStateSum

open AlgebraicTopology DefectTQFT
open scoped Manifold ContDiff

/-- Every closed oriented manifold of positive dimension has an ordered triangulation. -/
theorem nonempty_orderedTriangulation {m : ℕ} (X : BordismB.ClosedOrientedManifold (m + 1)) :
    Nonempty (OrderedTriangulation X) := by
  obtain ⟨T, hT⟩ := SmoothTriangulation.exists_isOfClass_one (𝓡 (m + 1)) X.carrier
  obtain ⟨o, ho⟩ := hT.exists_orientation_isFundamental X.orientation finrank_euclideanSpace_fin
  exact ⟨⟨T, hT, o.sign, o.isFundamentalCycle_singularChain_iff.2 ho⟩⟩

/-- A signed triangulation of a bordism between two empty manifolds is one of a bordism. -/
def ofClosed {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}
    [IsEmpty X.carrier] [IsEmpty Y.carrier] {W : BordismB X Y} (T : TriangulationB W.carrier)
    (hT : T.IsOfClass (𝓡∂ (m + 1)) 1) (sign : T.Simplex (m + 1) → ℤˣ)
    (h : Manifold.IsFundamentalCycle W.orientation (T.signedChain sign)) :
    BordismTriangulation W (EmptyModel.triangulation X) (EmptyModel.triangulation Y) where
  toTriangulation := T
  isOfClass := hT
  sign := sign
  isFundamentalCycle := h
  inVertex v := v.elim0
  outVertex v := v.elim0
  strictMono_inVertex v := v.elim0
  strictMono_outVertex v := v.elim0
  inVertex_mem _ hs := hs.elim
  outVertex_mem _ hs := hs.elim
  inVertex_apply y := isEmptyElim ((EmptyModel.triangulation X).toTriangulation.toHomeomorph y)
  outVertex_apply y := isEmptyElim ((EmptyModel.triangulation Y).toTriangulation.toHomeomorph y)

/-- The 3-sphere as the suspension of the boundary of a tetrahedron, a triangulated bordism between
empty surfaces. -/
def suspension : BordismTriangulation (BordismB.sphere 2) (EmptyModel.triangulation _)
    (EmptyModel.triangulation _) :=
  have h : Manifold.IsFundamentalCycle SphereCobordism.orientation
      (suspendedSphere.signedChain suspendedSphereOrientation.sign) :=
    suspendedSphereOrientation.isFundamentalCycle_singularChain_iff.2
      exists_isFundamental_suspendedSphere.choose_spec
  ofClosed (W := BordismB.sphere 2) suspendedSphere isOfClass_suspendedSphere
    suspendedSphereOrientation.sign h

/-- A triangulation of a manifold without points has no vertices. -/
theorem numVertices_eq_zero {m : ℕ} {X : BordismB.ClosedOrientedManifold m}
    [IsEmpty X.carrier] (τ : OrderedTriangulation X) : τ.toTriangulation.numVertices = 0 := by
  by_contra h
  let v : Fin τ.toTriangulation.numVertices := ⟨0, Nat.pos_of_ne_zero h⟩
  exact isEmptyElim (τ.toTriangulation.toHomeomorph ⟨_, Set.mem_iUnion₂.2
    ⟨{v}, τ.toTriangulation.singleton_mem v,
      AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_singleton_self v)⟩⟩)

/-- The signs of a triangulated bordism between manifolds without points are an orientation. -/
theorem exists_orientation {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}
    [IsEmpty X.carrier] [IsEmpty Y.carrier] {W : BordismB X Y} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂) :
    ∃ o : t.toTriangulation.Orientation (m + 1), o.sign = t.sign := by
  classical
  have h0 : singularChainBoundary W.carrier (m + 1) (t.toTriangulation.signedChain t.sign) = 0 := by
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun s hs => ?_)
    have h := (mem_singularChainsIn_iff _).1 t.isFundamentalCycle.2.1 s hs stdSimplex.barycenter
    rw [W.boundary_eq] at h
    rcases h with ⟨⟨-, y⟩, -⟩ | ⟨⟨-, y⟩, -⟩ <;> exact isEmptyElim y
  refine ⟨⟨t.sign, fun f hf => ?_⟩, rfl⟩
  rw [finsum_eq_sum_of_fintype]
  by_cases hc : f.card = m + 1
  · let f' : t.toTriangulation.Simplex m := ⟨f, hf, hc⟩
    rw [TriangulationB.singularChainBoundary_signedChain] at h0
    have h := DFunLike.congr_fun h0 f'.toSSet
    rwa [Finsupp.finsetSum_apply, Finset.sum_eq_single f' (fun u _ hu => by
      rw [Finsupp.single_apply, if_neg fun e => hu (TriangulationB.Simplex.injective_toSSet e)])
      (fun hu => absurd (Finset.mem_univ f') hu), Finsupp.single_eq_same] at h
  · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => if_neg fun h => hc ?_
    rw [← h, Finset.card_erase_of_mem
      (show s.vertex i ∈ s.1 from Finset.orderEmbOfFin_mem _ _ i), s.2.2]
    rfl

section Colouring

open CategoryTheory PreAbstractSimplicialComplex

universe u v₁ u₁

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}}

/-- Without vertices there is one colouring. -/
theorem subsingleton_colouring {n : ℕ} (h : n = 0) (K : PreAbstractSimplicialComplex (Fin n)) :
    Subsingleton (Colouring k S K fun _ => Finset.univ) := by
  subst h
  exact ⟨fun _ _ => Sigma.ext (funext fun e => e.1.1.elim0)
    (Function.hfunext rfl fun t => t.1.1.elim0)⟩

/-- Without vertices at the ends the relative state sum is the invariant. -/
theorem relativeStateSum_eq_invariant_of_isEmpty {m n₀ n₁ : ℕ} (h₀ : n₀ = 0) (h₁ : n₁ = 0)
    (hS : Function.Injective S)
    (hJ : ∀ Y : C, IsSimpleObject k Y → ∃! a : {Y : C // IsSimpleObject k Y},
      a ∈ Set.range S ∧ Nonempty (Y ≅ (a : C)))
    {K : PreAbstractSimplicialComplex (Fin m)} {P : Set (Fin 4 → Fin m)}
    (hK : K.IsSingularManifold) (hv : ∀ v, {v} ∈ K.faces) (hP : K.IsOrientation P)
    (K₀ : PreAbstractSimplicialComplex (Fin n₀)) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
    (f₀ : Fin n₀ → Fin m) (f₁ : Fin n₁ → Fin m) (c₀ : Colouring k S K₀ fun _ => Finset.univ)
    (c₁ : Colouring k S K₁ fun _ => Finset.univ) :
    relativeStateSum k S Finset.univ K (fun _ => Finset.univ) P K₀ (fun _ => Finset.univ) f₀ K₁
        (fun _ => Finset.univ) f₁ c₁ c₀ = StateSum.invariant k (Set.range S) K P := by
  subst h₀ h₁
  have hbot (K : PreAbstractSimplicialComplex (Fin 0)) : K = ⊥ := bot_unique fun s hs =>
    (K.nonempty_of_mem hs).elim fun v _ => v.elim0
  obtain rfl := hbot K₀
  obtain rfl := hbot K₁
  obtain rfl : f₀ = Fin.elim0 := funext fun v => v.elim0
  obtain rfl : f₁ = Fin.elim0 := funext fun v => v.elim0
  exact relativeStateSum_eq_invariant S hS hJ hK hv hP _ _ c₀ c₁

end Colouring

end FurtherTheory.BordismStateSum

end
