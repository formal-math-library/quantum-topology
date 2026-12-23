/-
Signs of solutions on a common part of two spaces with necks of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetMatrices
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.JoinedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.PartExchange

/-!
# Signs of a common part

The first space without its necks is the disjoint union of halves, and one of them is also the
second space without its necks.  The solutions on this common part are closed up by letters in the
necks, and in the first space also by solutions on the other halves.  Two such solutions may
exchange what follows at their ends, and the product of the signs does not change.

## Main definition

* `FurtherProofs.PropertyP.closingSign`: the sign of a solution on the common part and of the way
  to close it up.

## Main result

* `FurtherProofs.PropertyP.NetPiece.exchange_closings`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

open LabelledHalf NetSigns

variable {ϑ N K D κ I J α : Type}

variable [Fintype ϑ] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] [Nonempty N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {V : Set N} {r r' : ℝ≥0}
  {U : Ultrafilter ℝ} {p : κ → NetPiece ϑ N ℤˣ K} {t : D → NetPiece ϑ N ℤˣ K} {d : κ → D}
  {T : D → NeckTerm hf K} {A : D → N → Matrix (Fin 4) (Fin 4) ℝ} {c : D → N → ℍ[ℝ]}
  {u₁ : κ → ℝ} {u₂ : D → ℝ} [Fintype α] [DecidableEq α] {E : α → Type} [∀ a, Fintype (E a)]
  {P : ∀ a, NetPiece ϑ N (E a) K} [Fintype I] [Nonempty I] [Fintype J] {θ : J → D}
  {g : ∀ a, E a → J × ℤˣ} {u₃ : α → ℝ} {O : NetPiece ϑ N (J × ℤˣ) K}
  {s : (∀ a, (P a).solutions) → O.solutions} {o : α} {u : I × Bool ≃ E o} {π : I × Bool → J}
  {δ : (Σ k, (p k).solutions) → ℤˣ} {ζ : (∀ a, (P a).solutions) → ℤˣ} {ζ' : (P o).solutions → ℤˣ}
  {l' : (∀ a : {a // a ≠ o}, (P a).solutions) → J × Bool → K}

omit [Fintype ϑ] in
/-- A family as a sum. -/
private theorem univ_map_eq_sum {X Y : Type*} [Fintype X] (F : X → Y) :
    Finset.univ.val.map F = ∑ x, ({F x} : Multiset Y) := by
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map F), Multiset.map_map]
  rfl

/-- The sign of a solution on the common part and of the way to close up. -/
def closingSign (ζ : (∀ a, (P a).solutions) → ℤˣ) (ζ' : (P o).solutions → ℤˣ)
    (b : Option (∀ a : {a // a ≠ o}, (P a).solutions)) (v : (P o).solutions) : ℤˣ :=
  b.elim (ζ' v) fun b => ζ ((Equiv.piSplitAt o fun a => (P a).solutions).symm (v, b))

/-- **Two solutions on the common part** may exchange what follows at their ends: there are letters
first, and then other halves or cylinders. -/
theorem NetPiece.exchange_closings {ht : IsTwist f pairTwist}
    (hT : ∀ d, (T d).term.IsLoopSum ht V)
    (hp : ∀ k, (p k).IsRegular r (fun s => -s) (fun _ => T (d k)) V (u₁ k))
    (hpe : ∀ k, (p k).HasEnds f (fun s => -s) (fun _ => A (d k)) fun _ => c (d k))
    (hq : ∀ d, (t d).IsRegular r' (fun s => -s) (fun _ => T d) V (u₂ d))
    (hqe : ∀ d, (t d).HasEnds f (fun s => -s) (fun _ => A d) fun _ => c d)
    (τ : ∀ d, K ≃ (t d).solutions) (hU : (U : Filter ℝ) ≤ atTop)
    -- the parts of the first space
    (hP : ∀ a, (P a).IsRegular r (fun e => (g a e).2) (fun e => T (θ (g a e).1)) V (u₃ a))
    (hPe : ∀ a, (P a).HasEnds f (fun e => (g a e).2) (fun e => A (θ (g a e).1))
      fun e => c (θ (g a e).1))
    (hg : Bijective fun e : Σ a, E a => g e.1 e.2)
    (hO : ∀ v, ∃ (φ : ∀ a, (P a).slices → O.slices) (j : _) (i : _),
      (O.solved r (s v)).IsSum (fun a => (P a).solved r (v a)) φ j i ∧
        ∀ a e y, φ a ((P a).copy e y) = O.copy (g a e) y)
    (hs : ∀ v a e, O.point (s v) (g a e) = (P a).point (v a) e)
    -- the ends of the common part
    (hu : ∀ k, g o (u k) = (π k, tubeEnd.symm k.2)) (hθ : ∀ i, θ (π (i, false)) = θ (π (i, true)))
    (hl' : ∀ b a (ha : a ≠ o) e, l' b ((g a e).1, tubeEnd (g a e).2) = (P a).point (b ⟨a, ha⟩) e)
    -- the signs
    (hζ : ∀ v (w : J → List (Σ k, (p k).solutions)),
      (∀ j, Leads (SolvedChain.point p fun k _ => d k) (θ j, O.point (s v) (j, 1)) (w j)
        (θ j, O.point (s v) (j, -1))) →
      HasNetSign U (wordLeft (fun k => (p k.1).labelled r k.2) (SolvedChain.point p fun k _ => d k)
          (O.labelled r (s v)) (fun a => (θ a.1, O.point (s v) a)) wordLabel w)
        (wordRight (fun b => (t b.1).labelled r' (τ b.1 b.2)) (SolvedChain.point p fun k _ => d k)
          (fun a => (θ a.1, O.point (s v) a)) wordLabel w) (ζ v * ∏ j, ((w j).map δ).prod : ℤˣ))
    (hζ' : ∀ v (w : I → List (Σ k, (p k).solutions)),
      (∀ i, Leads (SolvedChain.point p fun k _ => d k)
        (θ (π (i, false)), (P o).point v (u (i, false))) (w i)
        (θ (π (i, false)), (P o).point v (u (i, true)))) →
      HasNetSign U (wordLeft (fun k => (p k.1).labelled r k.2) (SolvedChain.point p fun k _ => d k)
          (((P o).labelled r v).map fun e => ((u.symm e).1, tubeEnd.symm (u.symm e).2))
          (fun a => (θ (π (a.1, false)), (P o).point v (u (a.1, tubeEnd a.2)))) wordLabel w)
        (wordRight (fun b => (t b.1).labelled r' (τ b.1 b.2)) (SolvedChain.point p fun k _ => d k)
          (fun a => (θ (π (a.1, false)), (P o).point v (u (a.1, tubeEnd a.2)))) wordLabel w)
        (ζ' v * ∏ i, ((w i).map δ).prod : ℤˣ))
    ⦃a a' : (P o).solutions⦄ ⦃b b' : Option (∀ a : {a // a ≠ o}, (P a).solutions)⦄
    ⦃x x' y y' : I × Bool → List (Σ k, (p k).solutions)⦄ ⦃q q₁ q₂ : I × Bool → K⦄
    (hxy : ∀ k, ∀ c ∈ x k ++ x' k ++ (y k ++ y' k), d c.1 = θ (π k))
    (hx : ∀ k, IsWayOut (fun c : Σ k, (p k).solutions => (p c.1).point c.2 1)
      (fun c => (p c.1).point c.2 (-1)) k.2 ((P o).point a (u k)) (x k) (q k))
    (hx' : ∀ k, IsWayOut (fun c : Σ k, (p k).solutions => (p c.1).point c.2 1)
      (fun c => (p c.1).point c.2 (-1)) k.2 ((P o).point a' (u k)) (x' k) (q k))
    (hy : ∀ k, IsWayOut (fun c : Σ k, (p k).solutions => (p c.1).point c.2 1)
      (fun c => (p c.1).point c.2 (-1)) k.2 (q k) (y k) (q₁ k))
    (hy' : ∀ k, IsWayOut (fun c : Σ k, (p k).solutions => (p c.1).point c.2 1)
      (fun c => (p c.1).point c.2 (-1)) k.2 (q k) (y' k) (q₂ k))
    (hq₁ : Closes π l' b q₁) (hq₂ : Closes π l' b' q₂) :
    closingSign ζ ζ' b a * closingSign ζ ζ' b' a' =
      closingSign ζ ζ' b' a * closingSign ζ ζ' b a' := by
  obtain ⟨he, he', ht', T', hT', hI⟩ := NetPiece.exists_forall_isAt (ϑ := ϑ) hT A c
  have hθ' : ∀ i b, θ (π (i, b)) = θ (π (i, false)) := fun i b => by
    cases b
    exacts [rfl, (hθ i).symm]
  have hue : ∀ e : E o, u ((u.symm e).1, tubeEnd (tubeEnd.symm (u.symm e).2)) = e := fun e => by
    rw [tubeEnd.apply_symm_apply]
    exact u.apply_symm_apply e
  have key : ∀ (b : Option (∀ a : {a // a ≠ o}, (P a).solutions)) (q : I × Bool → K),
      Closes π l' b q → ∃ (ι : Type) (_ : Fintype ι) (φ : I × Bool → ι × ℤˣ) (ψ : J × ℤˣ → ι × ℤˣ)
        (l : ι × ℤˣ → I × Bool ⊕ J × ℤˣ) (M : Multiset (LabelledHalf ϑ N (J × ℤˣ) (𝓡 3)))
        (R : (P o).solutions → LabelledHalf ϑ N (ι × ℤˣ) (𝓡 3))
        (Q : (P o).solutions → ι × ℤˣ → D × K) (m : ι → D × K),
        (∀ p ∈ M, (p.map fun n => (θ n.1, n.2)).IsAt
          (fun (l : D × ℤˣ) y => ((l.2 : ℤ) : ℝ) • A l.1 y)
          (fun l => c l.1) T' V) ∧
        Finset.univ.val.map l = Finset.univ.val.map Sum.inl + (labels M).map Sum.inr ∧
        (∀ k, (φ k).2 = tubeEnd.symm k.2) ∧ (∀ k, l (φ k) = .inl k) ∧
        (∀ n, Sum.elim φ ψ (l n) = n) ∧
        (∀ n, Sum.elim (fun k => (θ (π k), tubeEnd.symm k.2)) (fun n => (θ n.1, n.2)) (l n) =
          ((m n.1).1, n.2)) ∧
        (∀ v, Surjective (R v).label) ∧
        (∀ v, ∃ χ, (R v).half.IsNet ((((P o).labelled r v).map u.symm).map φ ::ₘ
          M.map (.map ψ)) χ ∧ ∀ a y, χ ((R v).label a) y = (R v).copy a y) ∧
        (∀ v n, (∀ k, φ k = n → Q v n = (θ (π k), (P o).point v (u k)) ∧
          m n.1 = (θ (π k), q k)) ∧ ((∀ k, φ k ≠ n) → Q v n = m n.1)) ∧
        ∀ v (z : ι → List (Σ k, (p k).solutions)), (∀ n, Leads (SolvedChain.point p fun k _ => d k)
            (Q v (n, 1)) (z n) (Q v (n, -1))) →
          HasNetSign U (wordLeft (fun k => (p k.1).labelled r k.2)
              (SolvedChain.point p fun k _ => d k) (R v) (Q v) wordLabel z)
            (wordRight (fun b => (t b.1).labelled r' (τ b.1 b.2))
              (SolvedChain.point p fun k _ => d k) (Q v) wordLabel z)
            (closingSign ζ ζ' b v * ∏ n, ((z n).map δ).prod : ℤˣ) := by
    intro b q hq
    cases b with
    | none =>
      let i₀ : I := Classical.arbitrary I
      refine ⟨I, inferInstance, fun k => (k.1, tubeEnd.symm k.2), fun _ => (i₀, 1),
        fun n => .inl (n.1, tubeEnd n.2), 0,
        fun v => ((P o).labelled r v).map fun e => ((u.symm e).1, tubeEnd.symm (u.symm e).2),
        fun v n => (θ (π (n.1, false)), (P o).point v (u (n.1, tubeEnd n.2))),
        fun i => (θ (π (i, false)), q (i, false)), fun p hp => absurd hp (Multiset.notMem_zero p),
        ?_, fun k => rfl, fun k => by simp, fun n => by simp,
        fun n => Prod.ext (hθ' _ _) (tubeEnd.symm_apply_apply _), fun v n => ?_, fun v => ?_,
        fun v n => ⟨?_, fun h => (h (n.1, tubeEnd n.2) (by simp)).elim⟩, fun v z hz => ?_⟩
      · have h := Multiset.map_univ_val_equiv (Equiv.prodCongr (Equiv.refl I) tubeEnd)
        refine Eq.trans ?_ (add_zero _).symm
        rw [← h, Multiset.map_map]
        rfl
      · exact ⟨u (n.1, tubeEnd n.2), by simp [LabelledHalf.map]⟩
      · refine ⟨fun n => (P o).copy (u (n.1, tubeEnd n.2)), ⟨Unit, _, fun _ => _, fun _ => id,
          fun _ => id, _, by simp; rfl, SolvedHalf.isSum_self _, fun _ e y => ?_⟩, fun e y => ?_⟩
        · exact congrArg (fun e => (P o).copy e y) (hue e).symm
        · exact congrArg (fun e => (P o).copy e y) (hue e)
      · rintro k rfl
        refine ⟨Prod.ext (hθ' _ _).symm (by simp), Prod.ext (hθ' _ _).symm ?_⟩
        obtain ⟨i, _ | _⟩ := k
        exacts [rfl, hq i]
      · exact hζ' v z hz
    | some b =>
      let S : (P o).solutions → ∀ a, (P a).solutions := fun v =>
        (Equiv.piSplitAt o fun a => (P a).solutions).symm (v, b)
      have hS : ∀ v, S v o = v := fun v => congrArg Prod.fst
        ((Equiv.piSplitAt o fun a => (P a).solutions).apply_symm_apply (v, b))
      have hS' : ∀ v (a : {a // a ≠ o}), S v a = b a := fun v a => congrFun (congrArg Prod.snd
        ((Equiv.piSplitAt o fun a => (P a).solutions).apply_symm_apply (v, b))) a
      have hπ : Injective fun k => (π k, tubeEnd.symm k.2) := fun k k' h => u.injective (by
        have h2 : (⟨o, u k⟩ : Σ a, E a) = ⟨o, u k'⟩ := hg.1 ((hu k).trans (h.trans (hu k').symm))
        simpa using h2)
      have hπ' : Injective fun k => (π k, k.2) := fun k k' h => hπ (by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Prod.ext h1 (congrArg tubeEnd.symm h2))
      have hq' : ∀ j e, extend (fun k => (π k, k.2)) q (l' b) (j, e) =
          extend (fun k => (π k, k.2)) q (l' b) (j, false) := fun j e => by
        cases e
        exacts [rfl, (hq j).symm]
      have hE : ∀ n, (∃ k, (π k, tubeEnd.symm k.2) = n) ∨ ∃ a, ∃ e : E a, a ≠ o ∧ g a e = n ∧
          ∀ k, (π k, tubeEnd.symm k.2) ≠ n := fun n => by
        obtain ⟨⟨a, e⟩, rfl⟩ := hg.2 n
        by_cases ha : a = o
        · subst ha
          obtain ⟨k, rfl⟩ := u.surjective e
          exact .inl ⟨k, (hu k).symm⟩
        · refine .inr ⟨a, e, ha, rfl, fun k hk => ha ?_⟩
          exact (congrArg Sigma.fst (hg.1 (a₁ := ⟨o, u k⟩) (a₂ := ⟨a, e⟩) ((hu k).trans hk))).symm
      refine ⟨J, inferInstance, fun k => (π k, tubeEnd.symm k.2), id,
        extend (fun k => (π k, tubeEnd.symm k.2)) .inl .inr,
        Finset.univ.val.map fun a : {a // a ≠ o} => ((P a).labelled r (b a)).map (g a),
        fun v => O.labelled r (s (S v)), fun v n => (θ n.1, O.point (s (S v)) n),
        fun j => (θ j, extend (fun k => (π k, k.2)) q (l' b) (j, false)), fun p hp => ?_, ?_,
        fun k => rfl, hπ.extend_apply _ _, fun n => ?_, fun n => ?_, fun v => surjective_id,
        fun v => ?_, fun v n => ⟨?_, fun h => ?_⟩, fun v z hz => hζ (S v) z hz⟩
      · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hp
        exact (hI (P a) r (fun e => (g a e).2) (fun e => θ (g a e).1) _ (b a)).1 (hP a) (hPe a)
      · have h1 : ∀ (F : ∀ a, E a → I × Bool ⊕ J × ℤˣ),
            ∑ a, Finset.univ.val.map (F a) = Finset.univ.val.map fun e : Σ a, E a => F e.1 e.2 :=
          fun F => by simp only [univ_map_eq_sum, Fintype.sum_sigma]
        have h2 : Finset.univ.val.map (Equiv.ofBijective _ hg) = Finset.univ.val :=
          Multiset.map_univ_val_equiv _
        have h3 : ∀ a (ha : a ≠ o) e, extend (fun k => (π k, tubeEnd.symm k.2))
            (Sum.inl : _ → I × Bool ⊕ J × ℤˣ) .inr (g a e) = .inr (g a e) := fun a ha e =>
          extend_apply' _ _ _ fun ⟨k, hk⟩ => ha (congrArg Sigma.fst
            (hg.1 (a₁ := ⟨o, u k⟩) (a₂ := ⟨a, e⟩) ((hu k).trans hk))).symm
        have h4 : ∀ k, extend (fun k => (π k, tubeEnd.symm k.2))
            (Sum.inl : _ → I × Bool ⊕ J × ℤˣ) .inr (g o (u k)) = .inl k := fun k =>
          (congrArg _ (hu k)).trans (hπ.extend_apply _ _ k)
        have h5 : labels (Finset.univ.val.map fun a : {a // a ≠ o} =>
            ((P a).labelled r (b a)).map (g a)) =
              ∑ a : {a // a ≠ o}, Finset.univ.val.map (g a) := by
          rw [univ_map_eq_sum, labels_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Multiset.map_singleton, labels_map]
          exact congrArg _ ((Multiset.singleton_bind _ _).trans (Multiset.map_id _))
        have h6 : (∑ a : {a // a ≠ o}, Finset.univ.val.map (g a)).map
            (Sum.inr : _ → I × Bool ⊕ J × ℤˣ) =
              ∑ a : {a // a ≠ o}, (Finset.univ.val.map (g a)).map .inr :=
          map_sum (Multiset.mapAddMonoidHom _) _ _
        rw [← h2, Multiset.map_map, h5, h6]
        refine (h1 fun a e => extend (fun k => (π k, tubeEnd.symm k.2)) .inl .inr
          (g a e)).symm.trans ((Fintype.sum_eq_add_sum_subtype_ne _ o).trans
            (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => ?_)))
        · rw [← Multiset.map_univ_val_equiv u, Multiset.map_map]
          exact Multiset.map_congr rfl fun k _ => h4 k
        · refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
          exact Multiset.map_congr rfl fun e _ => h3 a a.2 e
      · rcases hE n with ⟨k, rfl⟩ | ⟨a, e, -, -, h⟩
        · exact congrArg (Sum.elim _ _) (hπ.extend_apply _ _ k)
        · exact congrArg (Sum.elim _ _) (extend_apply' _ _ _ (not_exists.2 h))
      · rcases hE n with ⟨k, rfl⟩ | ⟨a, e, -, -, h⟩
        · exact congrArg (Sum.elim _ _) (hπ.extend_apply _ _ k)
        · exact congrArg (Sum.elim _ _) (extend_apply' _ _ _ (not_exists.2 h))
      · obtain ⟨φ, j, i, h1, h2⟩ := hO (S v)
        refine ⟨O.copy, ?_, fun e y => rfl⟩
        have h3 := NetPiece.isNet h1 h2
        rw [univ_map_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ o, ← univ_map_eq_sum,
          Multiset.singleton_add] at h3
        refine (iff_of_eq (congrArg (fun m => SolvedHalf.IsNet _ m _)
          (congrArg₂ Multiset.cons ?_ ?_))).1 h3
        · rw [hS v]
          exact congrArg (fun w => LabelledHalf.map w ((P o).labelled r v)) (funext fun e =>
            (congrArg (g o) (u.apply_symm_apply e).symm).trans (hu _))
        · refine Eq.trans ?_ (Multiset.map_id _).symm
          exact Multiset.map_congr rfl fun a _ => by rw [hS' v a]
      · rintro k rfl
        refine ⟨Prod.ext rfl ?_, Prod.ext rfl ?_⟩
        · exact (congrArg _ (hu k).symm).trans ((hs _ _ _).trans (by rw [hS v]))
        · exact (hq' _ k.2).symm.trans (hπ'.extend_apply _ _ k)
      · obtain ⟨a, e, ha, rfl, -⟩ := (hE n).resolve_left (not_exists.2 h)
        refine Prod.ext rfl ((hs _ _ _).trans ?_)
        rw [hS' v ⟨a, ha⟩, ← hl' b a ha e]
        refine Eq.trans (extend_apply' _ _ _ fun hk => ?_).symm (hq' _ _)
        obtain ⟨k, hk⟩ := hk
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
        exact h k (Prod.ext h1 (tubeEnd.symm_apply_eq.2 h2))
  -- words outwards from the ends
  have hleads : ∀ {w : List (Σ k, (p k).solutions)} {x x' : K} {e : D}, (∀ c ∈ w, d c.1 = e) →
      IsWalk (fun c : Σ k, (p k).solutions => (p c.1).point c.2 1)
        (fun c => (p c.1).point c.2 (-1)) x w x' →
      Leads (SolvedChain.point p fun k _ => d k) (e, x) w (e, x') := fun {w x x' e} hw h => by
    induction w generalizing x with
    | nil => exact congrArg (Prod.mk e) h
    | cons c w ih =>
      obtain ⟨rfl, hw⟩ := List.forall_mem_cons.1 hw
      obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, ih hw h⟩
  let v : Bool → (P o).solutions := fun i => bif i then a' else a
  let β : Bool → Option (∀ a : {a // a ≠ o}, (P a).solutions) := fun j => bif j then b' else b
  let X : Bool → I × Bool → List (Σ k, (p k).solutions) := fun i => bif i then x' else x
  let Y : Bool → I × Bool → List (Σ k, (p k).solutions) := fun j => bif j then y' else y
  let Z : Bool → I × Bool → K := fun j => bif j then q₂ else q₁
  have hX : ∀ i k, IsWayOut (fun c : Σ k, (p k).solutions => (p c.1).point c.2 1)
      (fun c => (p c.1).point c.2 (-1)) k.2 ((P o).point (v i) (u k)) (X i k) (q k) :=
    Bool.rec hx hx'
  have hY : ∀ j k, IsWayOut (fun c : Σ k, (p k).solutions => (p c.1).point c.2 1)
      (fun c => (p c.1).point c.2 (-1)) k.2 (q k) (Y j k) (Z j k) := Bool.rec hy hy'
  have hXd : ∀ i k, ∀ c ∈ X i k, d c.1 = θ (π k) := fun i k c hc => hxy k c (by
    cases i <;> simp [X] at hc <;> simp [hc])
  have hYd : ∀ j k, ∀ c ∈ Y j k, d c.1 = θ (π k) := fun i k c hc => hxy k c (by
    cases i <;> simp [Y] at hc <;> simp [hc])
  choose ι hι φ ψ l M R Q m hM hMl hφ hl hl' hm hR hR' hQ hs using fun j => key (β j) (Z j)
    (Bool.rec (motive := fun j => Closes π l' (β j) (Z j)) hq₁ hq₂ j)
  let w : Bool → Bool → I × Bool → List (Σ k, (p k).solutions) := fun i j k => X i k ++ Y j k
  let W : Bool → ∀ j, ι j × ℤˣ → List (Σ k, (p k).solutions) := fun i j =>
    extend (φ j) (w i j) fun _ => []
  have hφi : ∀ j, Injective (φ j) := fun j k k' h =>
    Sum.inl_injective ((hl j k).symm.trans (h ▸ hl j k'))
  have hW : ∀ i j n, (∃ k, φ j k = n ∧ W i j n = w i j k) ∨ (∀ k, φ j k ≠ n) ∧ W i j n = [] :=
    fun i j n => by
      by_cases h : ∃ k, φ j k = n
      · obtain ⟨k, rfl⟩ := h
        exact .inl ⟨k, rfl, (hφi j).extend_apply _ _ k⟩
      · exact .inr ⟨not_exists.1 h, extend_apply' _ _ _ h⟩
  have hwk : ∀ i j k, IsWayOut (fun c : Σ k, (p k).solutions => (p c.1).point c.2 1)
      (fun c => (p c.1).point c.2 (-1)) k.2 ((P o).point (v i) (u k)) (w i j k) (Z j k) :=
    fun i j k => (hX i k).append (hY j k)
  have hwd : ∀ i j k, ∀ c ∈ w i j k, d c.1 = θ (π k) := fun i j k c hc =>
    (List.mem_append.1 hc).elim (hXd i k c) (hYd j k c)
  have h1 : ∀ i j n, Leads (SolvedChain.point p fun k _ => d k) (Q j (v i) (n, 1)) (W i j (n, 1))
      (m j n) := fun i j n => by
    rcases hW i j (n, 1) with ⟨k, hk, h1⟩ | ⟨hk, h1⟩
    · obtain ⟨h2, h3⟩ := (hQ j (v i) (n, 1)).1 k hk
      have h4 : k.2 = false := tubeEnd.symm_apply_eq.1 ((hφ j k).symm.trans (congrArg Prod.snd hk))
      have h5 := hwk i j k
      rw [h4] at h5
      rw [h1, h2, h3]
      exact hleads (hwd i j k) h5
    · rw [h1, (hQ j (v i) (n, 1)).2 hk]
      rfl
  have h2 : ∀ i j n, Leads (SolvedChain.point p fun k _ => d k) (m j n) (W i j (n, -1)).reverse
      (Q j (v i) (n, -1)) := fun i j n => by
    rcases hW i j (n, -1) with ⟨k, hk, h1⟩ | ⟨hk, h1⟩
    · obtain ⟨h2, h3⟩ := (hQ j (v i) (n, -1)).1 k hk
      have h4 : k.2 = true := tubeEnd.symm_apply_eq.1 ((hφ j k).symm.trans (congrArg Prod.snd hk))
      have h5 := hwk i j k
      rw [h4] at h5
      rw [h1, h2, h3]
      exact hleads (fun c hc => hwd i j k c (List.mem_reverse.1 hc)) h5
    · rw [h1, (hQ j (v i) (n, -1)).2 hk]
      rfl
  have h3 : ∀ i j, ∏ n, ((W i j (n, 1) ++ (W i j (n, -1)).reverse).map δ).prod =
      ∏ k, ((w i j k).map δ).prod := fun i j => by
    have h3 : ∀ F : ℤˣ → ℤˣ, ∏ s, F s = F 1 * F (-1) := fun F =>
      Finset.prod_pair (by decide : (1 : ℤˣ) ≠ -1)
    refine Eq.trans ?_ (Fintype.prod_of_injective (φ j) (hφi j) _ (fun n => ((W i j n).map δ).prod)
      (fun n hn => ?_) fun k => ?_).symm
    · rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [h3, List.map_append, List.prod_append]
      exact congrArg _ (((List.reverse_perm _).map δ).prod_eq)
    · rcases hW i j n with ⟨k, hk, -⟩ | ⟨-, h4⟩
      · exact (hn ⟨k, hk⟩).elim
      · rw [h4]
        rfl
    · rw [show W i j (φ j k) = w i j k from (hφi j).extend_apply _ _ k]
  have hlab : ∀ {E : Type} [Fintype E] (p : NetPiece ϑ N E K) (r : ℝ≥0) (v : p.solutions),
      labels {p.labelled r v} = Finset.univ.val := fun p r v =>
    (Multiset.singleton_bind _ _).trans (Multiset.map_id _)
  have H := HasNetSign.exchange_parts (hf := hf) (he' := he') ht hT' (γ := Prod.fst)
    (point := SolvedChain.point p fun k _ => d k) (h := fun k => (p k.1).labelled r k.2)
    (t := fun b => (t b.1).labelled r' (τ b.1 b.2)) (d := fun k => θ (π k))
    (σ := fun k => tubeEnd.symm k.2) (e := fun n => (θ n.1, n.2))
    (V := fun i => ((P o).labelled r (v i)).map u.symm) (x := X) (y := Y) (M := M) (φ := φ)
    (ψ := ψ) (l := l) (O := fun i j => R j (v i)) (P := fun i j => Q j (v i)) (r := m)
    (z := fun i j n => W i j (n, 1) ++ (W i j (n, -1)).reverse)
    (s := fun i j => ((closingSign ζ ζ' (β j) (v i) * ∏ k, ((w i j k).map δ).prod : ℤˣ) : ℤ))
    (fun _ => rfl) (fun k => ?_) (fun k => hlab _ _ _) (fun b => ?_) (fun b => hlab _ _ _)
    (fun i => ?_) (fun i => ?_) hXd hYd hM hMl hφ hl hl' hm
    (fun i j => hR j (v i)) (fun i j => hR' j (v i)) (fun i j n => rfl) h1 h2 hU (fun i j => ?_)
    false true false true
  · have h4 : ∀ i j, ∏ k, ((w i j k).map δ).prod =
        (∏ k, ((X i k).map δ).prod) * ∏ k, ((Y j k).map δ).prod := fun i j => by
      simp only [w, List.map_append, List.prod_append, Finset.prod_mul_distrib]
    simp only [← Units.val_mul, Units.val_inj, h4] at H
    refine mul_right_cancel (b := (∏ k, ((X false k).map δ).prod) * (∏ k, ((X true k).map δ).prod) *
      ((∏ k, ((Y false k).map δ).prod) * ∏ k, ((Y true k).map δ).prod)) ?_
    refine Eq.trans ?_ (H.trans ?_)
    · change closingSign ζ ζ' (β false) (v false) * closingSign ζ ζ' (β true) (v true) * _ = _
      ac_rfl
    · change _ = closingSign ζ ζ' (β true) (v false) * closingSign ζ ζ' (β false) (v true) * _
      ac_rfl
  · exact (hI (p k.1) r (fun s => -s) (fun _ => d k.1) _ k.2).1 (hp k.1) (hpe k.1)
  · exact (hI (t b.1) r' (fun s => s) (fun _ => b.1) _ (τ b.1 b.2)).2 (hq b.1) (hqe b.1)
  · have h4 := (hI (P o) r (fun e => (g o e).2) (fun e => θ (g o e).1) _ (v i)).1 (hP o) (hPe o)
    rw [show (fun e => (θ (g o e).1, (g o e).2)) = fun e => (θ (π (u.symm e)),
      tubeEnd.symm (u.symm e).2) from funext fun e => by
        conv_lhs => rw [← u.apply_symm_apply e, hu]] at h4
    exact h4
  · rw [← Multiset.map_singleton, labels_map, hlab]
    exact Multiset.map_univ_val_equiv _
  · have h4 := hs j (v i) _ fun n => (h1 i j n).append (h2 i j n)
    rwa [h3] at h4

end FurtherProofs.PropertyP
