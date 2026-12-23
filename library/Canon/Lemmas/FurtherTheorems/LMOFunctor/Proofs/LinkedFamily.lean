/-
Families of Y-graphs whose leaves are linked as the half-edges of a Jacobi diagram.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Independence
import Canon.FiniteTypeFoundations.FiniteType.Realisation

/-!
# Linked families of Y-graphs

Fission splits a clasper into Y-graphs.  The leaves of these at the leaves of the clasper are
push-offs of framed curves on the boundary, and the two leaves at a cut edge lie in a copy of space
as two fixed loops.  What surgery along the Y-graphs sees of this is the classes of the parallels of
the leaves off the cores of the others.

## Main definitions and results

* `FurtherTheorems.LMOFunctor.eq_of_leafChart_eq`: the charts of the leaves of a clasper do not meet.
* `FurtherTheorems.LMOFunctor.LinksWith`: two loops in space have a linking number `1` or `-1`.
* `FurtherTheorems.LMOFunctor.IsLinkedFamily`: Y-graphs with leaves linked as a diagram.
* `FurtherTheorems.LMOFunctor.HasLeafClasses`: flat models whose leaves have the classes of a diagram.
* `FurtherTheorems.LMOFunctor.IsLeafBracket`: the signed sums over surgeries along such models.
-/

open Set Metric Topology Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- The points at height zero near the core of a leaf. -/
theorem mem_leafDomain {ζ : ℂ} (hζ : ‖ζ‖ ∈ Icc (1 : ℝ) (3 / 2)) : ((0 : ℝ), ζ) ∈ leafDomain :=
  ⟨.inl ⟨by simp, by linarith [hζ.2]⟩, by linarith [hζ.1]⟩

/-- Away from the bands the star charts of the leaves are injective and do not meet. -/
theorem eq_of_leafChart_eq {nl nd nn ne : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
    {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
    {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
    {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {l l' : Fin nl} {p p' : ℝ × ℂ}
    (hp : p ∈ leafDomain) (hp' : p' ∈ leafDomain) (hn : ‖p'.2‖ ≤ 3 / 2)
    (e : χ (.inl l) p = χ (.inl l') p') : l = l' ∧ p = p' := by
  rcases (h.2.2.2.2.2.2.1 (.inl l') (.inl l) p' p hp' hp).1 e.symm with ⟨h1, h2⟩ |
    ⟨x, y, -, -, -, -, q, hq, h2, -⟩
  · exact ⟨(Sum.inl_injective h1).symm, h2.symm⟩
  · have h3 : ‖p'.2‖ = ‖q.2‖ := by
      rw [h2, slotRot, norm_mul, norm_slotDir, one_mul]
    have := hq.2.1
    linarith [Complex.re_le_norm q.2]

/-- The loops `k false` and `k true` in space **link with the sign `ε`**: whenever they are the
cores of two leaves of flat models in an oriented copy of space, each core is `ε` times the meridian
of the other one in the complement of the other one. -/
def LinksWith (k : Bool → Circle → Space) (ε : ℤˣ) : Prop :=
  ∀ {g f n : ℕ} {M : Cobordism g f} (P : M.InteriorPiece) {J : Fin n → ℝ × ℂ → P.space.carrier},
    IsLeafModel P J → ∀ (s₀ s : Fin n × Fin 3) (φ : Space → P.space.carrier) (β : Bool),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ → Function.Injective φ →
      (haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp);
        (Manifold.Orientation.euclidean 3).Preserves P.space.orientation φ) →
      (∀ z : Circle, leafPoint P J s (leafCoreMap z) = P.map (φ (k β z)) ∧
        leafPoint P J s₀ (leafCoreMap z) = P.map (φ (k (!β) z))) →
      ∀ γ γ₀ : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀}),
        (∀ z, (γ z).1 = leafPoint P J s (leafCoreMap z)) →
        (∀ z, (γ₀ z).1 = leafPoint P J s₀ (leafMeridianMap z)) →
        circleClass γ = (ε : ℤ) • circleClass γ₀

variable {g f n m : ℕ} {M : Cobordism g f}

/-- The Y-graphs `S`, with star charts `χ` without twists and with the leaf `leafAt v i` at the slot
`i` of the node of `S v`, are **linked as the diagram `D`** by the loops `k`.

* The leaf at a slot whose edge ends at a leg `l` has the core of the push-off `leg l` of the framed
  curve of the colour of `l`, and its parallel slides to that of the push-off off the cores of all
  these push-offs.
* The leaves at the two halves of an edge between vertices have the two loops `k` as cores in an
  oriented copy of space, and each of them bounds a disc off the cores of all other leaves. -/
structure IsLinkedFamily (k : Bool → Circle → Space) (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) (P : M.InteriorPiece)
    (S : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
      Fin (S v).numEdges × Bool)
    (χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ →
      P.space.carrier)
    (leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves) (leg : Fin m → ℝ × ℂ → P.space.carrier) :
    Prop where
  legsOnVertices : D.LegsOnVertices
  isYGraph : ∀ v, (S v).IsYGraph
  disjoint : Pairwise fun v w => Disjoint (S v).carrier (S w).carrier
  isAtlas : ∀ v, IsAtlas P.space.orientation ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge
    (ends v) (fun _ => false) (χ v)
  bijective_leafAt : ∀ v, Function.Bijective (leafAt v)
  ends_leafAt : ∀ v i u, (ends v (Sum.inl (leafAt v i))).1 = (ends v (Sum.inr (Sum.inr (u, i)))).1
  exists_isPushOff : ∃ (c : modelSurface g f × ℝ → M.carrier) (d : Fin m → ℝ),
    IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c) ∧ (∀ x, c (x, 0) = M.param x) ∧
    Function.Injective d ∧ (∀ l, d l ∈ Ioo (0 : ℝ) 1) ∧
    ∀ l, IsPushOff P c (d l) (colourCurve (col l)) (leg l)
  continuousOn_leg : ∀ l, ContinuousOn (fun ζ : ℂ => leg l (0, ζ)) {ζ | ‖ζ‖ ∈ Icc (1 : ℝ) (3 / 2)}
  leg_inj : ∀ l l' (ζ ζ' : ℂ), ‖ζ‖ ∈ Icc (1 : ℝ) (3 / 2) → ‖ζ'‖ ∈ Icc (1 : ℝ) (3 / 2) →
    leg l (0, ζ) = leg l' (0, ζ') → l = l' ∧ ζ = ζ'
  core_leg : ∀ v i l, D.pair (Sum.inl (v, i)) = Sum.inr l → ∀ z : Circle,
    χ v (Sum.inl (leafAt v i)) (0, (z : ℂ)) = leg l (0, (z : ℂ))
  parallel_leg : ∀ v i l, D.pair (Sum.inl (v, i)) = Sum.inr l →
    ∃ H : ℝ → Circle → P.space.carrier,
      ContinuousOn (fun p : ℝ × Circle => H p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
      (∀ z : Circle, H 0 z = χ v (Sum.inl (leafAt v i)) (0, ((101 / 100 : ℝ) : ℂ) * z)) ∧
      (∀ z : Circle, H 1 z = leg l (0, ((101 / 100 : ℝ) : ℂ) * z)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z l' (z' : Circle), H t z ≠ leg l' (0, (z' : ℂ))
  core_edge : ∀ a b, D.pair (Sum.inl a) = Sum.inl b → ∃ (φ : Space → P.space.carrier) (β : Bool),
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
    (haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp);
      (Manifold.Orientation.euclidean 3).Preserves P.space.orientation φ) ∧
    ∀ z : Circle, χ a.1 (Sum.inl (leafAt a.1 a.2)) (0, (z : ℂ)) = φ (k β z) ∧
      χ b.1 (Sum.inl (leafAt b.1 b.2)) (0, (z : ℂ)) = φ (k (!β) z)
  disc_edge : ∀ a b, D.pair (Sum.inl a) = Sum.inl b →
    ∃ d : C(closedBall (0 : ℂ) 1, P.space.carrier),
      (∀ z : Circle, d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ =
        χ a.1 (Sum.inl (leafAt a.1 a.2)) (0, (z : ℂ))) ∧
      ∀ s, s ≠ a → s ≠ b → ∀ w (z : Circle), d w ≠ χ s.1 (Sum.inl (leafAt s.1 s.2)) (0, (z : ℂ))

/-- The leaves of the flat models `J` **have the classes of the diagram `D`**.

* Off the core of a leaf on a leg, the parallel of a leaf on a leg, the same one or another, is the
  meridian of the colour of its leg, run backwards.
* A leaf on an edge between vertices has, off the core of the other leaf on this edge, a parallel
  which is `ε` times the meridian of that core.
* Off the cores of all further leaves the parallel of a leaf on such an edge is null homologous. -/
structure HasLeafClasses (ε : ℤˣ) (D : Jacobi.Diagram (Fin n) (Fin m)) (col : Fin m → Fin g ⊕ Fin f)
    (P : M.InteriorPiece) (J : Fin n → ℝ × ℂ → P.space.carrier) : Prop where
  leg : ∀ s s₀ l l', D.pair (Sum.inl s) = Sum.inr l → D.pair (Sum.inl s₀) = Sum.inr l' →
    ∀ (m' : C(modelSurface g f, {y : M.carrier // y ∉ leafCore P J s₀}))
      (γ : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀})), (∀ x, (m' x).1 = M.param x) →
      (∀ z, (γ z).1 = leafPoint P J s (leafParallelMap z)) →
      circleClass γ = -firstHomologyMap m' (modelMeridian (col l))
  edge : ∀ a b, D.pair (Sum.inl a) = Sum.inl b →
    ∀ γ γ₀ : C(Circle, {y : M.carrier // y ∉ leafCore P J b}),
      (∀ z, (γ z).1 = leafPoint P J a (leafParallelMap z)) →
      (∀ z, (γ₀ z).1 = leafPoint P J b (leafMeridianMap z)) →
      circleClass γ = (ε : ℤ) • circleClass γ₀
  other : ∀ a b s₀, D.pair (Sum.inl a) = Sum.inl b → s₀ ≠ a → s₀ ≠ b →
    ∀ γ : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀}),
      (∀ z, (γ z).1 = leafPoint P J a (leafParallelMap z)) → circleClass γ = 0

/-- The combination `x` is **a bracket with the leaves of the diagram `D`**: the signed sum over the
surgeries along flat models whose leaves have the classes of `D`. -/
def IsLeafBracket (ε : ℤˣ) (M₀ : LagrangianClass g f) (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) (P : M.InteriorPiece) (x : yGraphClass M₀ →₀ ℚ) : Prop :=
  ∃ (J : Fin n → ℝ × ℂ → P.space.carrier) (R : Finset (Fin n) → Cobordism g f)
    (W : Finset (Fin n) → yGraphClass M₀), IsLeafModel P J ∧ HasLeafClasses ε D col P J ∧
    (∀ p, Quot.mk _ (R p) = (W p).1.1 ∧
      M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => J x.1.1 ∘ flatYTube x.2) (R p)) ∧
    x = ∑ p : Finset (Fin n), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1

end FurtherTheorems.LMOFunctor

end
