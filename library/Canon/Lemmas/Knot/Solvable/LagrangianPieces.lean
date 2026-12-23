/-
Dual classes of the pieces of a 4-manifold.
-/
import Canon.Lemmas.Knot.Solvable.LagrangianTower
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Dual classes of pieces

Let disjoint pieces of a compact oriented 4-manifold carry its second homology.  If each of them has
dual classes, so has the whole manifold.  The levels may go down on the way, and they go
up if the loops of a piece lie deep in the derived series.

## Main results

* `Supplements.HasDualClasses.of_pieces`: several pieces.
* `Supplements.HasDualClasses.of_pair`: two pieces.
* `Supplements.HasDualClasses.of_piece`: one piece.
-/

open Supplements
open AlgebraicTopology CategoryTheory Set SingularHomology MixedLemmas MixedLemmas.HalfSolvable
open Topology

noncomputable section

universe u v

/-- The rank of a module that is the direct sum of the images of two maps. -/
theorem Module.rank_eq_add_of_bijective {R : Type u} {A B C : Type v} [CommRing R] [IsDomain R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] C) (g : B →ₗ[R] C) (h : Function.Bijective fun p : A × B => f p.1 + g p.2) :
    Module.rank R C = Module.rank R A + Module.rank R B := by
  have h1 := (LinearMap.fst R A B).rank_range_add_rank_ker
  rw [LinearMap.ker_fst, LinearMap.range_eq_top.2 LinearMap.fst_surjective, rank_top,
    ← (LinearEquiv.ofInjective (LinearMap.inr R A B) LinearMap.inr_injective).rank_eq] at h1
  exact (LinearEquiv.ofBijective (f.coprod g) h).rank_eq.symm.trans h1.symm

namespace TopManifold

variable {V V' W : Type} [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace W]

/-- **Disjoint pieces.**  The dual classes of disjoint pieces that carry the second homology are
dual classes of the whole manifold. -/
theorem _root_.Supplements.HasDualClasses.of_pieces {ι : Type} [Fintype ι] {V : ι → Type}
    [∀ s, TopologicalSpace (V s)] [∀ s, CompactSpace (V s)] [CompactSpace W] [ConnectedSpace W]
    (hV : ∀ s, IsTopologicalManifold (2 + 2) (V s)) (hW : IsTopologicalManifold (2 + 2) W)
    (hor : Nonempty (Orientation (2 + 2) W)) {f : ∀ s, C(V s, W)}
    (hf : ∀ s, IsOpenEmbedding ((manifoldInterior (2 + 2) (V s)).domRestrict (f s)))
    (hd : ∀ s t, s ≠ t → Disjoint (f s '' manifoldInterior (2 + 2) (V s))
      (f t '' manifoldInterior (2 + 2) (V t)))
    (hrank : Module.rank ℤ (integralH2 W) = ∑ s, Module.rank ℤ (integralH2 (V s))) {a b : ℕ}
    (hab : b ≤ a) {a' b' : ι → ℕ}
    (ha : ∀ s v, (derivedSeries (FundamentalGroup (V s) v) (a' s)).map
      (FundamentalGroup.map (f s) v) ≤ derivedSeries (FundamentalGroup W (f s v)) a)
    (hb : ∀ s v, (derivedSeries (FundamentalGroup (V s) v) (b' s)).map
      (FundamentalGroup.map (f s) v) ≤ derivedSeries (FundamentalGroup W (f s v)) b)
    (h : ∀ s, HasDualClasses (a' s) (b' s) (V s)) : HasDualClasses a b W := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty W)
  obtain ⟨oW⟩ := hor
  obtain ⟨E', E, _, _, r, q, e, o', o, -, _, _, hp, hps, hq, hpN, hqN, ho', ho⟩ :=
    exists_tower hW oW hab x₀
  choose k l d hll hld hl hd' hk using fun s => (h s).exists_piece (hV s) hW (hf s) (ha s) (hb s)
    hp hps hq (fun T _ _ _ g s e' => exists_lift_of_range_eq_derivedSeries hp.isCoveringMap hpN g)
    (fun T _ _ _ g s e' => exists_lift_of_range_eq_derivedSeries hq.isCoveringMap hqN g) o' o
  let σ : Fin (Fintype.card (Σ s, Fin (k s))) ≃ Σ s, Fin (k s) := (Fintype.equivFin _).symm
  have h1 : ∀ (u v : Σ s, Fin (k s)) (τ : deckTransformations (q.comp r)),
      IsIntersectionNumber o' (l u.1 u.2) (integralH2Map (τ.1 : C(E', E')) (l v.1 v.2)) 0 := by
    rintro ⟨s, i⟩ ⟨t, j⟩ τ
    rcases eq_or_ne s t with rfl | hst
    · exact hll s i j τ
    · exact (hl s i).isIntersectionNumber_zero (hV s) (hV t) hW (hf s) (hf t) (hd s t hst)
        hp.isCoveringMap o' ((hl t j).deck τ)
  have h2 : ∀ (u v : Σ s, Fin (k s)) (τ : deckTransformations q), IsIntersectionNumber o
      (integralH2Map r (l u.1 u.2)) (integralH2Map (τ.1 : C(E, E)) (d v.1 v.2))
        (if u = v ∧ τ = 1 then 1 else 0) := by
    rintro ⟨s, i⟩ ⟨t, j⟩ τ
    rcases eq_or_ne s t with rfl | hst
    · simpa using hld s i j τ
    · rw [if_neg fun h => hst (congrArg Sigma.fst h.1)]
      exact (hl s i).push.isIntersectionNumber_zero (hV s) (hV t) hW (hf s) (hf t) (hd s t hst)
        hq.isCoveringMap o ((hd' t j).deck τ)
  refine ⟨E', E, _, _, r, q, e, o', o, _, fun i => l (σ i).1 (σ i).2, fun i => d (σ i).1 (σ i).2,
    fun i j => ?_, fun i j => ?_, ?_⟩
  · have h := FurtherNotions.Wall.isIntersectionNumber_of_deck (P := False) hp hps ⟨oW, ho'⟩ hpN
      fun τ => by
        rw [if_neg fun h => h.1]
        exact h1 (σ i) (σ j) τ
    rwa [if_neg not_false] at h
  · refine FurtherNotions.Wall.isIntersectionNumber_of_deck hq (.of_comp hps) ⟨oW, ho⟩ hqN fun τ => ?_
    simpa using h2 (σ i) (σ j) τ
  · refine hrank.trans ?_
    simp only [hk, Fintype.card_sigma, Fintype.card_fin, ← Finset.mul_sum, Nat.cast_sum]

/-- **One piece.**  Dual classes of a piece that carries the second homology give dual classes of
the whole manifold, of the same or of lower levels. -/
theorem _root_.Supplements.HasDualClasses.of_piece [CompactSpace V] [CompactSpace W]
    [ConnectedSpace W] (hV : IsTopologicalManifold (2 + 2) V) (hW : IsTopologicalManifold (2 + 2) W)
    (hor : Nonempty (Orientation (2 + 2) W)) {f : C(V, W)}
    (hf : IsOpenEmbedding ((manifoldInterior (2 + 2) V).domRestrict f))
    (hrank : Module.rank ℤ (integralH2 W) = Module.rank ℤ (integralH2 V)) {a b a' b' : ℕ}
    (hab : b' ≤ a') (ha : a' ≤ a) (hb : b' ≤ b) (h : HasDualClasses a b V) :
    HasDualClasses a' b' W :=
  .of_pieces (ι := Unit) (fun _ => hV) hW hor (fun _ => hf)
    (fun _ _ h => absurd (Subsingleton.elim _ _) h) (by simpa using hrank) hab
    (fun _ v => (map_derivedSeries_le_derivedSeries _ _).trans (derivedSeries_antitone _ ha))
    (fun _ v => (map_derivedSeries_le_derivedSeries _ _).trans (derivedSeries_antitone _ hb))
    fun _ => h

/-- **Two pieces** that split the second homology. -/
theorem _root_.Supplements.HasDualClasses.of_pair [CompactSpace V] [CompactSpace V']
    [CompactSpace W] [ConnectedSpace W] (hV : IsTopologicalManifold (2 + 2) V)
    (hV' : IsTopologicalManifold (2 + 2) V') (hW : IsTopologicalManifold (2 + 2) W)
    (hor : Nonempty (Orientation (2 + 2) W)) {f : C(V, W)} {f' : C(V', W)}
    (hf : IsOpenEmbedding ((boundary 4 V)ᶜ.domRestrict f))
    (hf' : IsOpenEmbedding ((boundary 4 V')ᶜ.domRestrict f'))
    (hdisj : Disjoint (f '' (boundary 4 V)ᶜ) (f' '' (boundary 4 V')ᶜ))
    (hH : Function.Bijective fun p : integralH2 V × integralH2 V' =>
      integralH2Map f p.1 + integralH2Map f' p.2) {a b c d c' d' : ℕ} (hab : b ≤ a)
    (hc : ∀ v, (derivedSeries (FundamentalGroup V v) c).map (FundamentalGroup.map f v) ≤
      derivedSeries (FundamentalGroup W (f v)) a)
    (hd : ∀ v, (derivedSeries (FundamentalGroup V v) d).map (FundamentalGroup.map f v) ≤
      derivedSeries (FundamentalGroup W (f v)) b)
    (hc' : ∀ v, (derivedSeries (FundamentalGroup V' v) c').map (FundamentalGroup.map f' v) ≤
      derivedSeries (FundamentalGroup W (f' v)) a)
    (hd' : ∀ v, (derivedSeries (FundamentalGroup V' v) d').map (FundamentalGroup.map f' v) ≤
      derivedSeries (FundamentalGroup W (f' v)) b)
    (h : HasDualClasses c d V) (h' : HasDualClasses c' d' V') :
    HasDualClasses a b W := by
  have hI : ∀ (X : Type) [TopologicalSpace X], (boundary 4 X)ᶜ = manifoldInterior (2 + 2) X :=
    fun X _ => Set.ext fun x => ⟨fun h _ => h, fun h => h⟩
  rw [hI] at hf hf' hdisj
  rw [hI] at hdisj
  let U : Bool → Type := fun s => cond s V V'
  let t : ∀ s, TopologicalSpace (U s) := Bool.rec ‹TopologicalSpace V'› ‹TopologicalSpace V›
  let F : ∀ s, C(U s, W) := Bool.rec f' f
  refine @HasDualClasses.of_pieces W _ Bool _ U t (Bool.forall_bool.2 ⟨‹_›, ‹_›⟩) _ _
    (Bool.forall_bool.2 ⟨hV', hV⟩) hW hor F (fun s => ?_) (fun s s' hs => ?_)
    ((Module.rank_eq_add_of_bijective _ _ hH).trans
      (Fintype.sum_bool fun s => Module.rank ℤ (integralH2 (U s))).symm) a b hab
    (fun s => cond s c c') (fun s => cond s d d') (fun s => ?_) (fun s => ?_)
    (Bool.forall_bool.2 ⟨h', h⟩)
  · cases s
    exacts [hf', hf]
  · cases s <;> cases s'
    exacts [absurd rfl hs, hdisj.symm, hdisj, absurd rfl hs]
  · cases s
    exacts [hc', hc]
  · cases s
    exacts [hd', hd]

end TopManifold
