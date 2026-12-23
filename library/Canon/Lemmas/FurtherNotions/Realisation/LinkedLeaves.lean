/-
The leaves of a realisation of a Jacobi diagram.
-/
import Canon.Lemmas.FurtherTheory.ClasperFission.Untwisted
import Canon.Lemmas.FurtherTheory.ClasperFusion.FusedClasper

/-!
# The leaves of a realisation

The Y-graphs that realise a Jacobi diagram have a leaf at each half-edge of a vertex. At a leg it is
a push-off of the curve of the colour, and at an edge between vertices it is linked with the leaf at
the other half in a ball that no further leaf meets.

## Main results

* `FurtherNotions.Realisation.exists_linkedLeaves`: the charts of these leaves.
-/

open Set Topology Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Realisation

variable {g f n m : ℕ} {M : Cobordism g f} {D : Jacobi.Diagram (Fin n) (Fin m)}
  {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
  {S : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}

/-- A diagram with a realisation has no struts. -/
theorem legsOnVertices (h : IsRealisation D col P S) : D.LegsOnVertices :=
  let ⟨_, _, _, _, hC, _⟩ := h
  hC.1

/-- A realisation consists of Y-graphs. -/
theorem isYGraph (h : IsRealisation D col P S) (v : Fin n) : (S v).IsYGraph :=
  let ⟨_, _, _, _, _, hS⟩ := h
  hS.2.2.1 v

/-- The Y-graphs of a realisation are disjoint. -/
theorem pairwise_disjoint (h : IsRealisation D col P S) :
    Pairwise fun v w => Disjoint (S v).carrier (S w).carrier :=
  let ⟨_, _, _, _, _, hS⟩ := h
  hS.2.2.2.1

/-- **The leaves of a realisation.** The leaf `leafAt v i` hangs at the slot `i` of the vertex `v`.
At a leg it is a push-off of the curve of the colour in a collar. At an edge between vertices it is
a circle of the standard Hopf link in an oriented ball, with framing zero, the leaf at the other
half is the other circle, and no further leaf meets the ball. -/
theorem exists_linkedLeaves (h : IsRealisation D col P S) :
    ∃ (ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
        Fin (S v).numEdges × Bool)
      (ψ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ →
        P.space.carrier)
      (leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves) (c : modelSurface g f × ℝ → M.carrier)
      (d : Fin m → ℝ),
      (∀ v, IsAtlas P.space.orientation ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends v)
        (fun _ => false) (ψ v)) ∧
      (∀ v, Function.Bijective (leafAt v)) ∧
      (∀ v i u, (ends v (.inl (leafAt v i))).1 = (ends v (.inr (.inr (u, i)))).1) ∧
      IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c) ∧ (∀ x, c (x, 0) = M.param x) ∧
      Function.Injective d ∧ (∀ l, d l ∈ Ioo (0 : ℝ) 1) ∧
      (∀ v i l, D.pair (.inl (v, i)) = .inr l →
        IsPushOff P c (d l) (colourCurve (col l)) (ψ v (.inl (leafAt v i)))) ∧
      ∀ a b, D.pair (.inl a) = .inl b → ∃ (φ : Space → P.space.carrier) (s : Bool),
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
        (Manifold.Orientation.euclidean 3).Preserves P.space.orientation φ ∧
        (S a.1).leaf (leafAt a.1 a.2) ⊆ range φ ∧
        (∀ x, ¬ Disjoint ((S x.1).leaf (leafAt x.1 x.2)) (range φ) → x = a ∨ x = b) ∧
        ∀ t : ℝ, ψ a.1 (.inl (leafAt a.1 a.2)) (0, Complex.exp (t * Complex.I)) =
            φ (hopfCircle s 1 t) ∧
          ψ a.1 (.inl (leafAt a.1 a.2)) (0, (3 / 2 : ℝ) * Complex.exp (t * Complex.I)) =
            φ (hopfCircle s (11 / 10) t) ∧
          ψ b.1 (.inl (leafAt b.1 b.2)) (0, Complex.exp (t * Complex.I)) =
            φ (hopfCircle (!s) 1 t) := by
  have hY := isYGraph h
  obtain ⟨C, node, ends, χ, ⟨-, -, hχ, leaf, c, d, hpair, hc, hc0, hdi, hd, hpush⟩, hS⟩ := h
  obtain ⟨ends', ψ, leafAt, φ, hψ, hslot, hann, hballs, hball⟩ :=
    FurtherTheory.ClasperFission.exists_untwisted hS
  let slot (a : Fin n × Fin 3) : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 :=
    .inr (.inr (node a.1, a.2))
  have hinj : Function.Injective slot := Sum.inr_injective.comp
    (Sum.inr_injective.comp (node.injective.prodMap Function.injective_id))
  -- an edge between vertices, with the leaves in its ball
  have hedge : ∀ {a b}, D.pair (.inl a) = .inl b → (ends (slot b)).1 = (ends (slot a)).1 ∧
      (ends (slot b)).2 = !(ends (slot a)).2 := fun {a b} hab => by
    have h1 : (ends (slot b)).1 = (ends (slot a)).1 := by
      have := hpair (.inl a)
      rw [hab] at this
      exact this.symm
    refine ⟨h1, ?_⟩
    have h2 : (ends (slot b)).2 ≠ (ends (slot a)).2 := fun h2 =>
      D.pair_ne (.inl a) (by rw [hab, hinj (ends.injective (Prod.ext h1 h2))])
    revert h2
    cases (ends (slot b)).2 <;> cases (ends (slot a)).2 <;> simp
  have hA : ∀ {a b}, D.pair (.inl a) = .inl b → ∀ s, ∃ x,
      ends (.inr (.inr x)) = ((ends (slot a)).1, s) := fun {a b} hab s => by
    obtain ⟨h1, h2⟩ := hedge hab
    rcases eq_or_ne s (ends (slot a)).2 with rfl | hs
    · exact ⟨_, rfl⟩
    · refine ⟨(node b.1, b.2), Prod.ext h1 (h2.trans ?_)⟩
      revert hs
      cases s <;> cases (ends (slot a)).2 <;> simp
  have hleg : ∀ {x l}, D.pair (.inl x) = .inr l → (ends (slot x)).1 = (ends (.inl (leaf l))).1 :=
    fun {x l} hx => by
      have := hpair (.inl x)
      rwa [hx] at this
  refine ⟨ends', ψ, leafAt, c, d, hψ, fun v =>
    FurtherTheory.ClasperFission.bijective_leafAt (hY v) (hslot v), hslot, hc, hc0, hdi, hd,
    fun v i l hl t => ?_, fun a b hab => ?_⟩
  · have e : ∀ r ∈ Icc (1 : ℝ) (3 / 2),
        ψ v (.inl (leafAt v i)) (0, (r : ℂ) * Complex.exp (-(t * Complex.I))) =
          χ (.inl (leaf l)) (0, (r : ℂ) * Complex.exp (-(t * Complex.I))) := fun r hr => by
      simpa using hann v i _ (hleg hl) (FurtherTheory.ClasperFusion.mem_stdAnnulus hr (-t))
    obtain ⟨h1, h2⟩ := hpush l t
    exact ⟨by simpa using (congrArg P.map (e 1 (by norm_num))).trans (by simpa using h1),
      fun r hr => (congrArg (P.map · ∈ _) (e r hr)).mpr (h2 r hr)⟩
  · obtain ⟨h1, h2⟩ := hedge hab
    obtain ⟨hφ, hφi, hφo, hband, hbe, hin⟩ := hball _ (hA hab)
    obtain ⟨ha, ha'⟩ := hin a.1 a.2 (ends (slot a)).2 rfl
    obtain ⟨-, hb'⟩ := hin b.1 b.2 (!(ends (slot a)).2) (Prod.ext h1 h2)
    refine ⟨φ (ends (slot a)).1, (ends (slot a)).2, hφ, hφi, hφo, ha, fun x hx => ?_,
      fun t => ⟨(ha' t).1, (ha' t).2, (hb' t).1⟩⟩
    -- the two places at the ends of the edge
    have hends : ∀ y, (ends y).1 = (ends (slot a)).1 → y = slot a ∨ y = slot b := fun y hy =>
      eq_or_eq_of_ends_fst_eq (fun e => D.pair_ne (.inl a) (by rw [hab, hinj e])) h1 hy
    rcases hp : D.pair (.inl x) with y | l
    · obtain ⟨-, -, -, -, -, hin⟩ := hball _ (hA hp)
      have hx' := (hin x.1 x.2 (ends (slot x)).2 rfl).1
      have he : (ends (slot x)).1 = (ends (slot a)).1 := by
        by_contra he
        exact hx ((hballs (hA hp) (hA hab) he).mono_left hx')
      exact (hends _ he).imp (fun e => hinj e) fun e => hinj e
    · obtain ⟨q, hq, hqφ⟩ := not_disjoint_iff.1 hx
      rw [(hψ x.1).2.2.1, (hann x.1 x.2 _ (hleg hp)).image_eq, ← hχ.2.2.1] at hq
      have hqC : q ∈ C.carrier := .inl (.inl (.inl (mem_iUnion.2 ⟨_, hq⟩)))
      have hqe := hbe (hband.subset ⟨hqC, hqφ⟩)
      have he := (FurtherTheory.ClasperFission.disjoint_edge_leaf_iff hχ _ (leaf l)).not.1
        (not_disjoint_iff.2 ⟨q, hqe, hq⟩)
      exact ((hends _ (not_not.1 he)).elim (fun e => absurd e Sum.inl_ne_inr)
        fun e => absurd e Sum.inl_ne_inr)

end FurtherNotions.Realisation

end
