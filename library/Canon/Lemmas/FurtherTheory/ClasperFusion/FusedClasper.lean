/-
The graph clasper that arises from the Y-graphs of a diagram by joining their bands.
-/
import Canon.Lemmas.FurtherTheory.ClasperFusion.DiagramClasper
import Canon.Lemmas.FurtherTheory.ClasperFusion.FusedSurface
import Canon.Lemmas.FurtherTheory.ClasperFusion.SurfaceStars

/-!
# The graph clasper of a diagram split into Y-graphs

A diagram without struts is split into disjoint Y-graphs with a Hopf link of two leaves for each
edge between vertices.  Undoing the splitting gives a graph clasper of the shape of the diagram.

## Main results

* `FurtherTheory.ClasperFusion.exists_fusedClasper`: the graph clasper.
-/

open Set Clasper FurtherTheory.HomologyCylinders
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n m : ℕ}

/-- The band between the core of a leaf and its parallel lies in the standard annulus. -/
theorem mem_stdAnnulus {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (3 / 2)) (t : ℝ) :
    ((0 : ℝ), (r : ℂ) * Complex.exp (t * Complex.I)) ∈ stdAnnulus := by
  have h : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr.1])]
  refine ⟨⟨rfl, by rw [h]; linarith [hr.2], fun k => (Complex.re_le_norm _).trans ?_⟩,
    by rw [h]; linarith [hr.1]⟩
  rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul, h]
  linarith [hr.2]

/-- **The joined clasper.**  It has the shape of the diagram, the nodes of the Y-graphs, and their
leaves at the legs; outside the balls of the Hopf links its surface is theirs, and each ball meets
one edge only. -/
theorem exists_fusedClasper {D : Jacobi.Diagram (Fin n) (Fin m)} (hD : D.LegsOnVertices)
    {S : Fin n → GraphClasper o (∅ : Set M)} (hY : ∀ v, (S v).IsYGraph)
    (hdis : Pairwise fun v w => Disjoint (S v).carrier (S w).carrier)
    {ends' : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
      Fin (S v).numEdges × Bool}
    {χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M}
    {leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves}
    {φ : Fin n × Fin 3 → EuclideanSpace ℝ (Fin 3) → M}
    (hχ : ∀ v, IsAtlas o ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends' v)
      (fun _ => false) (χ v))
    (hleaf : ∀ v, Function.Bijective (leafAt v))
    (hslot : ∀ v i u, (ends' v (.inl (leafAt v i))).1 = (ends' v (.inr (.inr (u, i)))).1)
    (hballs : ∀ a b a' b', toLex a < toLex b → toLex a' < toLex b' →
      D.pair (.inl a) = .inl b → D.pair (.inl a') = .inl b' → a ≠ a' →
      Disjoint (range (φ a)) (range (φ a')))
    (hball : ∀ a b, toLex a < toLex b → D.pair (.inl a) = .inl b →
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ a) ∧ Function.Injective (φ a) ∧
      (∀ x ∈ ({a, b} : Set (Fin n × Fin 3)), (S x.1).leaf (leafAt x.1 x.2) ⊆ range (φ a)) ∧
      (∀ w, (S w).carrier ∩ range (φ a) ⊆
        ⋃ x ∈ {x : Fin n × Fin 3 | x = a ∨ x = b}, ⋃ (_ : x.1 = w),
          (S x.1).leaf (leafAt x.1 x.2) ∪
            (S x.1).edge (ends' x.1 (.inl (leafAt x.1 x.2))).1) ∧
      ∀ t : ℝ, χ a.1 (.inl (leafAt a.1 a.2)) (0, Complex.exp (t * Complex.I)) =
          φ a (hopfCircle false 1 t) ∧
        χ b.1 (.inl (leafAt b.1 b.2)) (0, Complex.exp (t * Complex.I)) =
          φ a (hopfCircle true 1 t)) :
    ∃ (C : GraphClasper o (∅ : Set M)) (node : Fin n ≃ Fin C.numNodes)
      (leaf : Fin m ≃ Fin C.numLeaves)
      (ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃
        Fin C.numEdges × Bool)
      (ψ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → M),
      C.numDiskLeaves = 0 ∧
      IsAtlas o ∅ C.leaf C.diskLeaf C.node C.edge ends (fun _ => false) ψ ∧
      (∀ x, (ends (Sum.elim (fun a => .inr (.inr (node a.1, a.2))) (fun l => .inl (leaf l)) x)).1 =
        (ends (Sum.elim (fun a => .inr (.inr (node a.1, a.2))) (fun l => .inl (leaf l))
          (D.pair x))).1) ∧
      (∀ v i l, D.pair (.inl (v, i)) = .inr l →
        EqOn (ψ (.inl (leaf l))) (χ v (.inl (leafAt v i))) stdAnnulus) ∧
      range C.node = ⋃ v, range (S v).node ∧
      C.carrier \ ⋃ a ∈ {a | ∃ b, toLex a < toLex b ∧ D.pair (.inl a) = .inl b}, range (φ a) =
        (⋃ v, (S v).carrier) \ ⋃ a ∈ {a | ∃ b, toLex a < toLex b ∧ D.pair (.inl a) = .inl b},
          range (φ a) ∧
      ∀ a ∈ {a | ∃ b, toLex a < toLex b ∧ D.pair (.inl a) = .inl b},
        ∃ e, C.carrier ∩ range (φ a) ⊆ C.edge e := by
  obtain ⟨k, ends, hends⟩ := exists_diagramEnds D
  obtain ⟨ψ, hψ, hnode, hleg, hout, hin⟩ :=
    exists_fused hD hY hdis hχ hleaf hslot hballs hball hends
  obtain ⟨ξ, hξ, hξψ⟩ := hψ.exists_isStarAtlas
  have hcar : hξ.clasper.carrier = ⋃ c, ψ c '' closedStar c := by
    rw [hξ.carrier_clasper]
    exact iUnion_congr fun c => (hξψ c).image_eq
  have hpiece : ∀ c, EqOn (ξ c) (ψ c) (starPiece c) := fun c => (hξψ c).mono subset_union_left
  have hplace : ∀ x, ((numberedPlace (Equiv.refl _) (Equiv.refl _)).trans (ends.trans
      ((Equiv.refl _).prodCongr (Equiv.refl _)))) (Sum.elim (fun a => .inr (.inr (a.1, a.2)))
        (fun l => .inl l) x) = ends x.swap := by
    rintro (a | l) <;> rfl
  refine ⟨hξ.clasper, Equiv.refl _, Equiv.refl _, _, _, rfl,
    hξ.isAtlas (Equiv.refl _) (Equiv.refl _) (Equiv.refl _), fun x => ?_, fun v i l hl => ?_, ?_,
    by rw [hcar, hout], fun a ha => ?_⟩
  · exact (congrArg Prod.fst (hplace x)).trans (((hends _ _).2 (.inr (D.pair_pair x).symm)).trans
      (congrArg Prod.fst (hplace _)).symm)
  · exact (hpiece (.inl l)).trans (hleg v i l hl)
  · have h1 : ∀ v, hξ.clasper.node v = ψ (.inr v) '' stdDisc := fun v => (hpiece (.inr v)).image_eq
    ext s
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := hnode v
      exact mem_iUnion.2 ⟨v, u, ((h1 v).trans hu).symm⟩
    · intro hs
      obtain ⟨v, u, rfl⟩ := mem_iUnion.1 hs
      obtain ⟨u', hu⟩ := hnode v
      have : Subsingleton (Fin (S v).numNodes) := by rw [(hY v).1]; infer_instance
      exact ⟨v, ((h1 v).trans hu).trans (congrArg _ (Subsingleton.elim _ _))⟩
  · obtain ⟨x, hx⟩ := hin a ha
    refine ⟨(ends x).1, ?_⟩
    rw [hcar, hξ.edge_clasper]
    refine hx.trans (Eq.subset ?_)
    exact ((hξψ (placeStar x)).mono fun p hp => .inr (mem_iUnion₂.2 ⟨x, rfl, hp⟩)).image_eq.symm

end FurtherTheory.ClasperFusion

end
