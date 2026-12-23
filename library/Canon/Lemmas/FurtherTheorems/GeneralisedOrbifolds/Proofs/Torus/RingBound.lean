/-
The number of independent pairs of a ring of tetrahedra.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Pairs.Dimension
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.EndMarks
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.CouponDimension
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.Genus
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.RingPairs
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The number of independent pairs of a solid torus

A solid torus is a ring of tetrahedra.  The pairs with simple colours at the common faces span, and
the morphisms at the tetrahedra for these colours are as many as the dimension of the space of the
boundary.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.finrank_strandPairs_ring_le`: the bound.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set Module
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open RibbonDiagramB (signedObj)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
    {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
    {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

include hr hr' in
/-- **The number of independent pairs of a ring** of tetrahedra. -/
theorem finrank_span_ring_le (h₀₁ : ∃ σ, HasReduction hθ.1.2 hθ'.1.2 σ 0 1)
    (h₃₄ : ∃ σ, HasReduction hθ.1.2 hθ'.1.2 σ 3 4) (h₁₄ : ∀ σ, HasReduction hθ.1.2 hθ'.1.2 σ 1 4)
    (hor : T.IsOriented V.orientation) (hglue : T.IsGlued) {N : ℕ} (hN : N ≠ 0)
    {t : Fin (N + 1) ≃ Fin T.card} {i o : Fin (N + 1) → Fin 4} (hT : IsRing T t i o)
    (hside : ∀ x, (o x, i (x + 1)) ∈ ({(0, 0), (3, 3), (1, 3), (3, 1)} : Finset (Fin 4 × Fin 4)))
    [Fintype (TensorCat.SimpleClass D.CrossingObject)] {d₀ : T.DualData D.CrossingObject}
    (hd₀ : HasSmoothEnds (S := S) (S' := S') (V := V) d₀)
    {d : (Fin (N + 1) → TensorCat.SimpleClass D.CrossingObject) → T.DualData D.CrossingObject}
    (hd : ∀ s x, (d s).obj (t x, i x) = (s x).out ∧ (d s).obj (t x, o x) = (s (x + 1)).out)
    (hfree : ∀ s a, T.mate a = none → (d s).obj a = d₀.obj a) :
    finrank k (Submodule.span k (strandPairs (S := S) (S' := S') Z Z' n T)) ≤
      ∑ s, ∏ c, finrank k (Coupon (d s) c) := by
  have := hθ'.1.1
  refine finrank_span_le_sum (n := n) hθ hr hor hglue (fun s => hasSmoothEnds_congr hd₀ (hfree s))
    (fun X Y => IsLocallyFinite.finite_hom X Y) (Submodule.span_le.2 ?_)
  rintro p ⟨d', hp⟩
  refine Submodule.span_mono ?_
    (IsStrandPair.mem_span_ring hθ hr hθ' hr' h₀₁ h₃₄ h₁₄ hor hglue hN hT hside hp)
  rintro q ⟨⟨X, hX, f⟩, hq, hs⟩
  choose s hs using hs
  have hd' : HasSmoothEnds (S := S) (S' := S') (V := V) ⟨X, hX, f⟩ := by
    obtain ⟨-, -, h, -⟩ := hq
    exact h
  obtain rfl : X = (d fun x => s (x - 1)).obj := by
    funext ⟨c, j⟩
    obtain ⟨x, rfl⟩ := t.surjective c
    by_cases hj : j = i x
    · subst hj
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, (sub_add_cancel _ _).symm⟩
      rw [(hd _ _).1, add_sub_cancel_right, ← hs]
      exact hX _ _ (hT.mate_in y)
    · by_cases hj' : j = o x
      · subst hj'
        rw [(hd _ _).2, add_sub_cancel_right, ← hs]
      · have hm := hT.mate_eq_none x j hj hj'
        rw [hfree _ _ hm]
        exact obj_eq_of_mate_eq_none hd₀ hd' hm
  exact ⟨_, f, hq⟩

/-- The free sides of a tetrahedron of a ring. -/
def freeSides (a b : Fin 4) : List (Fin 4) :=
  (List.finRange 4).filter fun j => j ≠ a ∧ j ≠ b

theorem perm_freeSides {a b : Fin 4} (h : a ≠ b) :
    (a :: b :: freeSides a b).Perm (List.finRange 4) := by
  revert h
  revert a b
  decide

section Faces

variable {W : Type} [TopologicalSpace W] {B : Set W} {R : TetraSystem W B} {N : ℕ}
  {t : Fin (N + 1) ≃ Fin R.card} {i o : Fin (N + 1) → Fin 4}

/-- The free faces of a ring. -/
theorem IsRing.exists_freeFaces (hR : IsRing R t i o) :
    let F := (List.ofFn fun x => (freeSides (i x) (o x)).map fun j => (t x, j)).flatten
    F.Nodup ∧ ∀ a, a ∈ F ↔ R.mate a = none := by
  refine ⟨List.nodup_flatten.2 ⟨?_, ?_⟩, fun ⟨c, j⟩ => ?_⟩
  · simp only [List.mem_ofFn]
    rintro _ ⟨x, rfl⟩
    exact ((List.nodup_finRange 4).filter _).map fun j j' h => congrArg Prod.snd h
  · refine List.pairwise_ofFn.2 fun x y hxy => List.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j', -, h⟩ := List.mem_map.1 ha'
    exact hxy.ne' (t.injective (congrArg Prod.fst h))
  · obtain ⟨x, rfl⟩ := t.surjective c
    have : (t x, j) ∈ (List.ofFn fun x => (freeSides (i x) (o x)).map fun j => (t x, j)).flatten ↔
        j ≠ i x ∧ j ≠ o x := by
      simp only [List.mem_flatten, List.mem_ofFn, exists_exists_eq_and, List.mem_map, Prod.mk.injEq,
        EmbeddingLike.apply_eq_iff_eq]
      refine ⟨fun ⟨y, j', hj, hy, hj'⟩ => ?_, fun h => ⟨x, j, ?_, rfl, rfl⟩⟩
      · subst hy hj'
        simpa [freeSides] using hj
      · simpa [freeSides] using h
    rw [this]
    refine ⟨fun h => hR.mate_eq_none x j h.1 h.2, fun h => ⟨?_, ?_⟩⟩
    · rintro rfl
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, (sub_add_cancel _ _).symm⟩
      simp [hR.mate_in] at h
    · rintro rfl
      simp [hR.mate_out] at h

end Faces

include hr hr' in
/-- **The number of independent pairs of a solid torus**, as a bordism from its boundary, is at most
the dimension of the space of the boundary. -/
theorem finrank_strandPairs_ring_le (h₀₁ : ∃ σ, HasReduction hθ.1.2 hθ'.1.2 σ 0 1)
    (h₃₄ : ∃ σ, HasReduction hθ.1.2 hθ'.1.2 σ 3 4) (h₁₄ : ∀ σ, HasReduction hθ.1.2 hθ'.1.2 σ 1 4)
    (hor : T.IsOriented V.orientation) (hglue : T.IsGlued) {N : ℕ} (hN : N ≠ 0)
    {t : Fin (N + 1) ≃ Fin T.card} {i o : Fin (N + 1) → Fin 4} (hT : IsRing T t i o)
    (hside : ∀ x, (o x, i (x + 1)) ∈ ({(0, 0), (3, 3), (1, 3), (3, 1)} : Finset (Fin 4 × Fin 4)))
    (hS' : S'.marks = ∅) [ConnectedSpace S.surface.carrier]
    (e : S.surface.carrier ≃ₜ BordismB.circle.carrier × Circle) :
    finrank k (Submodule.span k (strandPairs (S := S) (S' := S') Z Z' n T)) ≤
      finrank k (Z'.obj S) := by
  classical
  have := hθ'.1.1
  have := SimpleClass.finite_of_isFiniteAbelian k D.CrossingObject
  let _ := Fintype.ofFinite (TensorCat.SimpleClass D.CrossingObject)
  have hsimple (X : D.CrossingObject) (hX : Simple X) : IsSimpleObject k X :=
    (isSimpleObject_iff_simple_of_isSemisimple k X).2 hX
  rcases (strandPairs (S := S) (S' := S') Z Z' n T).eq_empty_or_nonempty with h | ⟨p, d₀, hp⟩
  · rw [h, Submodule.span_empty, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨-, -, hd₀, -⟩ := hp
  choose d hd hfree using fun s : Fin (N + 1) → TensorCat.SimpleClass D.CrossingObject =>
    hT.exists_dualData d₀ fun x => (s x).out
  refine (finrank_span_ring_le hθ hr hθ' hr' h₀₁ h₃₄ h₁₄ hor hglue hN hT hside hd₀ hd
    hfree).trans ?_
  obtain ⟨g, m, enum, henum, ⟨φ⟩, hle⟩ := exists_sum_finrank_le_finrank_obj hθ' hsimple hr' Z' S
  obtain rfl : g = 1 := genus_eq_one (φ.toHomeomorph.trans e)
  refine le_trans (le_of_eq ?_) hle
  let up (x : Fin (N + 1)) : Bool := T.outgoing (t x, i x)
  let l (x : Fin (N + 1)) : List D.CrossingObject :=
    (freeSides (i x) (o x)).map fun j => signedObj (d₀.obj (t x, j), !T.outgoing (t x, j))
  have hout (x : Fin (N + 1)) : (!T.outgoing (t x, o x)) = up (x + 1) := by
    rw [T.outgoing_mate (hT.mate_out x), Bool.not_not]
  have hlist (s : Fin (N + 1) → TensorCat.SimpleClass D.CrossingObject) (x : Fin (N + 1)) :
      ((i x :: o x :: freeSides (i x) (o x)).map fun j =>
        signedObj ((d s).obj (t x, j), !T.outgoing (t x, j))) =
      signedObj ((s x).out, !up x) :: signedObj ((s (x + 1)).out, up (x + 1)) :: l x := by
    rw [List.map_cons, List.map_cons, (hd s x).1, (hd s x).2, hout]
    refine congrArg _ (congrArg _ (List.map_congr_left fun j hj => ?_))
    obtain ⟨hi, ho⟩ : j ≠ i x ∧ j ≠ o x := by simpa [freeSides] using hj
    rw [hfree s _ (hT.mate_eq_none x j hi ho)]
  refine (Finset.sum_congr rfl fun s _ => ((Equiv.prod_comp t _).symm.trans
    (Finset.prod_congr rfl fun x _ =>
      (finrank_coupon_opposite (d s) (t x) (perm_freeSides (hT.ne x))).trans
        (congrArg (fun L => finrank k (𝟙_ D.CrossingObject ⟶ RibbonGraphB.tensorList L))
          (hlist s x))))).trans ((sum_prod_finrank_ring hsimple up l).trans
            (Finset.sum_congr rfl fun a _ => ?_))
  obtain ⟨hF, hmem⟩ := hT.exists_freeFaces
  have hperm := perm_inMarks hS' hd₀ hF hmem enum henum
  rw [List.map_flatten, List.map_ofFn] at hperm
  have hl : l = List.map (fun a => signedObj (d₀.obj a, !T.outgoing a)) ∘ fun x =>
      (freeSides (i x) (o x)).map fun j => (t x, j) :=
    funext fun x => by simp [l, Function.comp_def]
  exact (Linear.homCongr k (Iso.refl _) (whiskerRightIso
    (SkeinStructure.GraphBasis.nonempty_tensorList_iso_of_perm (hl ▸ hperm)).some _)).finrank_eq

end FurtherTheorems.GeneralisedOrbifolds

end
