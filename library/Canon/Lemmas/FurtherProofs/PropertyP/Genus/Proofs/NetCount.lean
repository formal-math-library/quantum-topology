/-
The numbers of two spaces with a common part and necks of genus two, from pieces of nets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LetterCycle
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetExchange
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SplitPieces

/-!
# Numbers of spaces with a common part

Two spaces have a common part which is bounded by necks of genus two, and solutions on this part, on
the other part of the first space and on the necks are given.  Each solution on a neck with one copy
of the surface leads from one of four critical points to the next one.  If all four occur for every
neck, then the numbers of both spaces are those of one family of signs.  If one of them is missing,
then there are no solutions with four copies of the surface in every neck.

## Main definition

* `FurtherProofs.PropertyP.HasNetCount π a b`

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.hasNetCount`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold Filter
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Count

variable {I J : Type} [Fintype I] {π : I × Bool → J} {a : (J → ℕ) → ℤ} {b : (I → ℕ) → ℤ}

variable (π a b) in
open scoped Classical in
/-- The numbers `a` and `b` of two spaces with necks are those of one family of signs, or both are
zero if there are at least four copies of the surface in every neck. -/
def HasNetCount : Prop :=
  (∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (S : NetSigns I A B Unit) (p q : ℚ),
    p ≠ 0 ∧ q ≠ 0 ∧
    (∀ n : I × Bool → ℕ, (a fun j => ∑ k with π k = j, (n k + 1) : ℚ) = p * S.number (n + 1)) ∧
    ∀ n : I → ℕ, (b (n + 1) : ℚ) = q * S.loopNumber (n + 1)) ∨
  (∀ n, (∀ j, 4 ≤ n j) → a n = 0) ∧ ∀ n, (∀ i, 4 ≤ n i) → b n = 0

/-- Other ways to close up. -/
def NetSigns.comap {I A B B' C : Type*} (S : NetSigns I A B C) (g : B' → B) :
    NetSigns I A B' C where
  start := S.start
  sign a x b := S.sign a x (b.map g)
  loop := S.loop
  sign_none := S.sign_none
  stop_eq := S.stop_eq
  ne_zero := S.ne_zero
  sign_mul_sign := S.sign_mul_sign

/-- The numbers of the first space may be replaced by zero. -/
theorem HasNetCount.zero (h : HasNetCount π a b) : HasNetCount π 0 b := by
  rcases h with ⟨A, B, _, _, S, p, q, hp, hq, -, h⟩ | h
  · exact .inl ⟨A, Empty, inferInstance, inferInstance, S.comap Empty.elim, p, q, hp, hq,
      fun n => by simp [NetSigns.number], h⟩
  · exact .inr ⟨fun _ _ => rfl, h.2⟩

open scoped Classical in
/-- The numbers of two spaces are those of one family of signs, if they are zero for one copy of the
surface in every neck whenever they are zero for four copies. -/
theorem HasNetCount.exists_netSigns {s : Equiv.Perm Bool} (hπ : Surjective π)
    (h : HasNetCount (fun k => π (k.1, s k.2)) a b)
    (ha : (∀ n, (∀ j, 4 ≤ n j) → a n = 0) → ∀ n, (∀ j, 0 < n j) → a n = 0)
    (hb : (∀ n, (∀ i, 4 ≤ n i) → b n = 0) → ∀ n, (∀ i, 0 < n i) → b n = 0) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (S : NetSigns I A B Unit) (p q : ℚ),
      p ≠ 0 ∧ q ≠ 0 ∧
      (∀ n : I × Bool → ℕ, (a fun j => ∑ k with π k = j, (n k + 1) : ℚ) = p * S.number (n + 1)) ∧
      ∀ n : I → ℕ, (b (n + 1) : ℚ) = q * S.loopNumber (n + 1) := by
  rcases h with ⟨A, B, hA, hB, S, p, q, hp, hq, h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨S', h3, h4⟩ := S.exists_perm s
    refine ⟨A, B, hA, hB, S', p, q, hp, hq, fun n => ?_, fun n => (h2 n).trans (by rw [h4])⟩
    rw [h3]
    refine Eq.trans (congrArg _ (congrArg a (funext fun j => ?_))) (h1 fun k => n (k.1, s k.2))
    rw [Finset.sum_filter, Finset.sum_filter]
    exact (((Equiv.refl I).prodCongr s).sum_comp fun k => if π k = j then n k + 1 else 0).symm
  · refine ⟨Empty, Empty, inferInstance, inferInstance, ⟨Empty.elim, Empty.elim, Empty.elim,
      fun a => a.elim, fun {a} => a.elim, fun {a} => a.elim, fun {a} => a.elim⟩, 1, 1, one_ne_zero,
      one_ne_zero, fun n => ?_, fun n => ?_⟩
    · rw [ha h1 _ fun j => ?_]
      · simp [NetSigns.number]
      · obtain ⟨k, rfl⟩ := hπ j
        exact Finset.sum_pos (fun _ _ => Nat.succ_pos _) ⟨k, by simp⟩
    · rw [hb h2 (n + 1) fun j => Nat.succ_pos _]
      simp [NetSigns.loopNumber]

end Count

section Cycle

variable {C P Θ : Type} [Fintype P] [DecidableEq P] {kind : C → Θ} {start stop : C → P}
  {pt : ZMod 4 → P} (hpt : Injective pt) (hC : ∀ c, ∃ z, start c = pt z ∧ stop c = pt (z + 1))
  {t : Θ}

include hpt hC

omit [Fintype P] [DecidableEq P] in
/-- From the end of a letter of a word one comes back to its start by letters of the same kind, if
there are such letters from all points of the cycle, or if the word is long. -/
private theorem exists_isWalk_kind {w : List C} {p q : P} (hw : IsWalk start stop p w q)
    (hk : ∀ c ∈ w, kind c = t) (h : (∀ z, ∃ c, kind c = t ∧ start c = pt z) ∨ 4 ≤ w.length)
    (c : C) : ∃ w', (∀ c ∈ w', kind c = t) ∧ IsWalk start stop (stop c) w' (start c) := by
  refine exists_isWalk_back hpt hC (h.elim id fun h z => ?_) c
  obtain ⟨c, hc, h1⟩ := hw.exists_start_eq hpt hC h z
  exact ⟨c, hk c hc, h1⟩

/-- Long words of one kind contain letters from all points of the cycle. -/
private theorem exists_start_of_pow_ne_zero {M : Matrix P P ℤ}
    (hM : ∀ p q, M p q ≠ 0 → ∃ c, kind c = t ∧ start c = p ∧ stop c = q) {n : ℕ} (hn : 4 ≤ n)
    {p q : P} (h : (M ^ n) p q ≠ 0) (z : ZMod 4) : ∃ c, kind c = t ∧ start c = pt z := by
  have h1 (p q) (h : M p q ≠ 0) : ∃ z, p = pt z ∧ q = pt (z + 1) := by
    obtain ⟨c, -, rfl, rfl⟩ := hM p q h
    exact hC c
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨⟨w, rfl⟩, w', rfl⟩ := pow_succ_apply_ne_zero h1 h
  rw [pow_apply_point hpt h1] at h
  obtain ⟨i, hi, h2⟩ : ∃ i < 4, w + (i : ℕ) = z :=
    ⟨(z - w).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
  have h3 := Finset.prod_ne_zero_iff.1 (ite_ne_right_iff.1 h).2 i
    (Finset.mem_range.2 (hi.trans_le hn))
  rw [cond_false, h2] at h3
  obtain ⟨c, h4, h5, -⟩ := hM _ _ h3
  exact ⟨c, h4, h5⟩

end Cycle

section Parts

variable {α : Type} [DecidableEq α] {o : α}

/-- Families with a property, as pairs of a member and the other members. -/
private def splitSubtype (o : α) {Z : α → Type} (P : ∀ a, Z a → Prop) :
    {x : Z o // P o x} × {y : ∀ a : {a // a ≠ o}, Z a // ∀ a : {a // a ≠ o}, P a (y a)} ≃
      {v : ∀ a, Z a // ∀ a, P a (v a)} :=
  Equiv.subtypeProdEquivProd.symm.trans (Equiv.subtypeEquiv (Equiv.piSplitAt o Z).symm fun v => by
    refine ⟨fun h a => ?_, fun h => ⟨?_, fun a => ?_⟩⟩
    · by_cases ha : a = o
      · subst ha
        simpa [Equiv.piSplitAt] using h.1
      · simpa [Equiv.piSplitAt, ha] using h.2 ⟨a, ha⟩
    · simpa [Equiv.piSplitAt] using h o
    · simpa [Equiv.piSplitAt, a.2] using h a)

variable {I J K : Type} {π : I × Bool → J} {E : α → Type} {g : ∀ a, E a → J × ℤˣ}
  (hg : Bijective fun e : Σ a, E a => g e.1 e.2) {u : I × Bool ≃ E o}
  (hu : ∀ k, g o (u k) = (π k, tubeEnd.symm k.2))

include hg hu

omit [DecidableEq α] in
/-- The ends of the part `o` are different ends of the necks `J`. -/
private theorem injective_neckEnd : Injective fun k : I × Bool => (π k, k.2) := fun k k' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 : g o (u k) = g o (u k') := by
    rw [hu, hu]
    exact Prod.ext h1 (congrArg tubeEnd.symm h2)
  exact u.injective (eq_of_heq (Sigma.mk.inj (hg.1 (a₁ := ⟨o, u k⟩) (a₂ := ⟨o, u k'⟩) h3)).2)

omit [DecidableEq α] in
/-- The points at the ends of the necks `J`, from those at the ends `I × Bool` of the part `o` and
those at the ends of the other parts. -/
private theorem extend_point_eq {x : ∀ a, E a → K} {y : J × ℤˣ → K}
    (hy : ∀ a e, y (g a e) = x a e) {z : J × Bool → K}
    (hz : ∀ a ≠ o, ∀ e, z ((g a e).1, tubeEnd (g a e).2) = x a e) (j : J) (σ : ℤˣ) :
    extend (fun k : I × Bool => (π k, k.2)) (fun k => x o (u k)) z (j, tubeEnd σ) = y (j, σ) := by
  obtain ⟨⟨a, e⟩, he⟩ := hg.2 (j, σ)
  dsimp only at he
  by_cases ha : o = a
  · subst ha
    obtain ⟨k, rfl⟩ := u.surjective e
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hu k).symm.trans he)
    rw [← he, hy, ← (injective_neckEnd hg hu).extend_apply (g := fun k => x o (u k)) (e' := z) k]
    exact congrArg _ (Prod.ext h1.symm (tubeEnd.symm_apply_eq.1 h2).symm)
  · have h1 := hz a (Ne.symm ha) e
    rw [he] at h1
    rw [extend_apply', h1, ← he, hy]
    rintro ⟨k, hk⟩
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hk
    have h4 : g o (u k) = g a e := by
      rw [hu, he]
      exact Prod.ext h2 (tubeEnd.symm_apply_eq.2 h3)
    exact ha (congrArg Sigma.fst (hg.1 (a₁ := ⟨o, u k⟩) (a₂ := ⟨a, e⟩) h4))

end Parts

variable {ϑ N Θ I J α : Type} {E : α → Type} [Fintype ϑ] [Fintype I] [Nonempty I]
  [Fintype J] [Fintype α] [DecidableEq α] [∀ a, Fintype (E a)]
  [∀ a, DecidableEq (E a)] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N]
  [CompactSpace N] [T2Space N] [Nonempty N] [MeasurableSpace N] [BorelSpace N]
  {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁} {ht : IsTwist f.toFun pairTwist}
  {A : Θ → N → Matrix (Fin 4) (Fin 4) ℝ} {c : Θ → N → ℍ[ℝ]} {M : SurfaceNeck}
  {Φ : ℝ × N → M.piece} {p t : Θ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)}
  {T : NeckTerm f.isFrame (Fin 3 → ℤˣ)} {V : Set N} {r r' : ℝ≥0} {δ : ℝ}
  {P : ∀ a, NetPiece ϑ N (E a) (Fin 3 → ℤˣ)} {O : NetPiece ϑ N (J × ℤˣ) (Fin 3 → ℤˣ)} {θ : J → Θ}
  {g : ∀ a, E a → J × ℤˣ} {o : α} {u : I × Bool ≃ E o} {π : I × Bool → J}
  {s : (∀ a, (P a).solutions) ≃ O.solutions} {X Y : TwistedSpace} {e : J → M.piece → X.toPiece}
  {e' : I → M.piece → Y.toPiece} {j : O.half.toPiece → X.toPiece}
  {j' : (P o).half.toPiece → Y.toPiece} {ε ε' : ℤˣ}

section Leads

variable {C D K κ : Type} {p : κ → NetPiece ϑ N ℤˣ K} {d : κ → D}

omit [Fintype ϑ] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N]
  [MeasurableSpace N] [BorelSpace N] in
/-- Words of letters of one colour. -/
private theorem leads_iff {w : List (Σ k, (p k).solutions)} {e e' : D} {x x' : K} :
    Leads (SolvedChain.point p fun k _ => d k) (e, x) w (e', x') ↔ (∀ c ∈ w, d c.1 = e) ∧ e = e' ∧
      IsWalk (fun c : Σ k, (p k).solutions => (p c.1).point c.2 1)
        (fun c => (p c.1).point c.2 (-1)) x w x' := by
  induction w generalizing x with
  | nil => simp [IsWalk]
  | cons c w ih =>
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨h, hw⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨h1, h2, h3⟩ := ih.1 hw
      exact ⟨⟨rfl, h1⟩, h2, rfl, h3⟩
    · rintro ⟨⟨rfl, h1⟩, h2, rfl, h3⟩
      exact ⟨rfl, ih.2 ⟨h1, h2, h3⟩⟩

end Leads

open LabelledHalf NetSigns in
open scoped Classical in
/-- **The numbers of two spaces with a common part** `P o`, from pieces of nets: the rest `O` of the
space `X` without its necks consists of the parts `P a`, and `P o` is the rest of `Y`. -/
theorem SurfaceNeck.IsCylinder.hasNetCount (hM : M.IsCylinder Φ f.toFun)
    (hX : O.IsRest f.toFun (fun j => A (θ j)) (fun j => c (θ j)) (Equiv.refl _) Φ e j ε)
    (hY : (P o).IsRest f.toFun (fun i => A (θ (π (i, false)))) (fun i => c (θ (π (i, false))))
      (u.symm.trans ((Equiv.refl I).prodCongr tubeEnd.symm)) Φ e' j' ε')
    (hp : ∀ k, (p k).IsTube f.toFun (A k) (c k) [fun z => conj (M.plane (Φ z)) + 1])
    (hq : ∀ b, (t b).IsTube f.toFun (A b) (c b) [])
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (hT : T.term.IsLoopSum ht V)
    (hOr : O.IsRegular r (fun e => e.2) (fun _ => T) V
      (∑ e : J × ℤˣ, G e.2 - O.half.degree δ))
    (hPr : ∀ a, (P a).IsRegular r (fun e => (g a e).2) (fun _ => T) V
      (∑ e, G (g a e).2 - (P a).half.degree δ))
    (hpr : ∀ k, (p k).IsRegular r (fun s => -s) (fun _ => T) V
      (∑ s, G (-s) - (p k).half.degree δ))
    (hqr : ∀ b, (t b).IsRegular r' (fun s => -s) (fun _ => T) V
      (-∑ s, G s - (t b).half.degree (-δ)))
    (τ : ∀ b, (Fin 3 → ℤˣ) ≃ (t b).solutions) (hτ : ∀ b x, (t b).point (τ b x) = fun _ => x)
    (hpp : ∀ k v, (p k).point v 1 1 = (p k).point v 1 0 ∧
      (p k).point v (-1) = nextSigns 1 1 ((p k).point v 1))
    -- the parts of the first space
    (hPe : ∀ a, (P a).HasEnds f.toFun (fun e => (g a e).2) (fun e => A (θ (g a e).1))
      fun e => c (θ (g a e).1))
    (hg : Bijective fun e : Σ a, E a => g e.1 e.2)
    (hO : ∀ v, ∃ (φ : ∀ a, (P a).slices → O.slices) (j : _) (i : _),
      (O.solved r (s v)).IsSum (fun a => (P a).solved r (v a)) φ j i ∧
        ∀ a e y, φ a ((P a).copy e y) = O.copy (g a e) y)
    (hs : ∀ v a e, O.point (s v) (g a e) = (P a).point (v a) e)
    (hu : ∀ k, g o (u k) = (π k, tubeEnd.symm k.2)) (hθ : ∀ i, θ (π (i, false)) = θ (π (i, true)))
    (hπ : Surjective π)
    -- the other surfaces
    {l l₁ : List (Place X.toPiece)} {m m₁ : List (Place Y.toPiece)}
    (hl₁ : List.Forall₂ (Place.IsImage j) O.places l₁)
    (hll₁ : List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁) (hl : IsSeparated l)
    (hle : ∀ p ∈ l, ∀ a, Disjoint p.zeros (range (e a)))
    (hm₁ : List.Forall₂ (Place.IsImage j') (P o).places m₁)
    (hmm₁ : List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') m m₁) (hm : IsSeparated m)
    (hme : ∀ p ∈ m, ∀ a, Disjoint p.zeros (range (e' a))) :
    HasNetCount π (fun n => number X (M.allPlaces hX.isPart n ++ l)) fun n =>
      number Y (M.allPlaces hY.isPart n ++ m) := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop := ⟨_, Ultrafilter.of_le _⟩
  have hs' : ∀ v, HasTrivialEnds O.half.toPiece.frame pairTwist O.half.time (O.value (s v)).1 ↔
      ∀ a, HasTrivialEnds (P a).half.toPiece.frame pairTwist (P a).half.time
        ((P a).value (v a)).1 := fun v => by
    obtain ⟨φ, j, i, h, -⟩ := hO v
    exact h.hasTrivialEnds_iff
  have hθ' : ∀ i b, θ (π (i, b)) = θ (π (i, false)) := fun i b => by
    cases b
    exacts [rfl, (hθ i).symm]
  let h1 : ∀ y, Fintype (bif y then I else J) := fun y => match y with
    | true => ‹Fintype I›
    | false => ‹Fintype J›
  have h2 : ∀ y, Nonempty (bif y then I else J) := fun y => match y with
    | true => ‹Nonempty I›
    | false => ⟨π (Classical.arbitrary _)⟩
  let h4 : ∀ y, Fintype (bif y then E o else J × ℤˣ) := fun y => match y with
    | true => inferInstanceAs (Fintype (E o))
    | false => inferInstanceAs (Fintype (J × ℤˣ))
  let h5 : ∀ y, DecidableEq (bif y then E o else J × ℤˣ) := fun y => match y with
    | true => inferInstanceAs (DecidableEq (E o))
    | false => inferInstanceAs (DecidableEq (J × ℤˣ))
  obtain ⟨δ', ζ, -, hζ, hn⟩ := hM.exists_matrices (ht := ht) (Y := Bool) (κ := Θ) (D := Θ)
    (K := Fin 3 → ℤˣ) (ι := fun y => bif y then I else J) (E := fun y => bif y then E o else J × ℤˣ)
    (A := A) (c := c) (d := fun k _ => k) (T := fun _ => T) (V := V) (δ := δ) (r := r) (r' := r')
    (X := fun y => bif y then Y else X) (J := ∅) (σ := fun _ _ => 1)
    (o := fun y => match y with | true => P o | false => O)
    (η := fun y => match y with
      | true => u.symm.trans ((Equiv.refl I).prodCongr tubeEnd.symm)
      | false => Equiv.refl _)
    (d₀ := fun y => match y with
      | true => fun a => θ (π (a.1, false))
      | false => fun a => θ a.1)
    (e := fun y => match y with | true => e' | false => e)
    (g := fun y => match y with | true => j' | false => j)
    (ε := fun y => match y with | true => ε' | false => ε)
    (p := p) (t := t)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) a <;> rfl) (by rintro (_ | _) a <;> rfl)
    (by rintro (_ | _); exacts [hX, hY]) hp hq hδ G (fun _ => hT)
    (by
      rintro (_ | _)
      · exact hOr
      · have h6 : (fun e => (g o e).2) = fun e => tubeEnd.symm (u.symm e).2 := funext fun e => by
          have h6 := congrArg Prod.snd (hu (u.symm e))
          rwa [u.apply_symm_apply] at h6
        have h7 := hPr o
        simp only [congrFun h6] at h7
        exact h7) hpr hqr τ hτ hU fun k hk => hk.elim
  have hC : ∀ c : Σ k, (p k).solutions, ∃ z, (p c.1).point c.2 1 = cyclePoint z ∧
      (p c.1).point c.2 (-1) = cyclePoint (z + 1) := fun c => by
    obtain ⟨h6, h7⟩ := hpp c.1 c.2
    obtain ⟨z, hz⟩ := exists_cyclePoint_eq h6
    exact ⟨z, hz.symm, by rw [h7, ← hz, nextSigns_cyclePoint]⟩
  -- the ways back
  let F (t : Θ) : Prop :=
    ∀ z, ∃ c : Σ k, (p k).solutions, c.1 = t ∧ (p c.1).point c.2 1 = cyclePoint z
  have hF {w : List (Σ k, (p k).solutions)} {Q Q' : Θ × (Fin 3 → ℤˣ)}
      (hw : Leads (SolvedChain.point p fun k _ => k) Q w Q') (h : F Q.1 ∨ 4 ≤ w.length) (c)
      (hc : c ∈ w) : ∃ w', Leads (SolvedChain.point p fun k _ => k)
        (SolvedChain.point p (fun k _ => k) c (-1)) w'
          (SolvedChain.point p (fun k _ => k) c 1) := by
    obtain ⟨h6, -, h7⟩ := leads_iff.1 hw
    obtain ⟨w', hw', h8⟩ := exists_isWalk_kind injective_cyclePoint hC h7 h6 h c
    exact ⟨w', leads_iff.2 ⟨fun c' hc' => (hw' c' hc').trans (h6 c hc).symm, rfl, h8⟩⟩
  -- the matrices
  let m₀ : Θ → Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ := fun t =>
    letterMatrix (p t).point fun z => (δ' t z : ℤ)
  have hM1 : ∀ t q q', m₀ t q q' ≠ 0 → ∃ c : Σ k, (p k).solutions, c.1 = t ∧
      (p c.1).point c.2 1 = q ∧ (p c.1).point c.2 (-1) = q' := fun t q q' h => by
    obtain ⟨z, hz, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨⟨t, z⟩, rfl, (Finset.mem_filter.1 hz).2⟩
  have hM2 : ∀ t n q q', 4 ≤ n → (m₀ t ^ n) q q' ≠ 0 → F t := fun t n q q' hn h z =>
    exists_start_of_pow_ne_zero injective_cyclePoint hC (hM1 t) hn h z
  -- the numbers
  have hrep : ∀ (t : Θ) n, IsWalk (fun k : Θ => k) (fun k => k) t (List.replicate n t) t :=
    fun t n => by
      induction n with
      | zero => rfl
      | succ n ih => exact ⟨rfl, ih⟩
  have hback : ∀ {t : Θ} {n : ℕ}, (F t ∨ 4 ≤ n) → ∀ (v : List (Σ k, (p k).solutions)) x x',
      v.map Sigma.fst = List.replicate n t → Leads (SolvedChain.point p fun k _ => k) x v x' →
        ∀ k ∈ v, ∃ v', Leads (SolvedChain.point p fun k _ => k)
          (SolvedChain.point p (fun k _ => k) k (-1)) v' (SolvedChain.point p (fun k _ => k) k 1) :=
    fun {t n} h v x x' hv hw c hc => by
      have h6 : c.1 = t := List.eq_of_mem_replicate (hv ▸ List.mem_map_of_mem hc)
      have h7 : v.length = n := by simpa using congrArg List.length hv
      refine hF hw ?_ c hc
      rwa [← (leads_iff.1 hw).1 c hc, h6, h7]
  obtain ⟨b, hb⟩ := hn false
  obtain ⟨b', hb'⟩ := hn true
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := finite_signFunctions N
  have hX' : ∀ n : J → ℕ, (∀ j, F (θ j) ∨ 4 ≤ n j) → b ≠ 0 ∧
      number X (M.allPlaces hX.isPart n ++ l) = ε * (b * ∑ v with HasTrivialEnds
        O.half.toPiece.frame pairTwist O.half.time (O.value v).1, ζ false v *
          ∏ j, (m₀ (θ j) ^ n j) (O.point v (j, 1)) (O.point v (j, -1))) := fun n h => by
    obtain ⟨h6, h7⟩ := hb (fun j => List.replicate (n j) (θ j)) (fun j => hrep _ _)
      fun j => hback (h j)
    refine ⟨fun h8 => ?_, ?_⟩
    · rw [h8, zero_mul] at h6
      exact (Nat.mul_pos two_pos (pow_pos (Nat.card_pos (α := signFunctions N)) _)).ne h6
    · have h8 := h7 l l₁ hl₁ hll₁ hl hle
      simp only [List.length_replicate, List.map_replicate, List.prod_replicate] at h8
      exact h8
  have hY' : ∀ n : I → ℕ, (∀ i, F (θ (π (i, false))) ∨ 4 ≤ n i) → b' ≠ 0 ∧
      number Y (M.allPlaces hY.isPart n ++ m) = ε' * (b' * ∑ v with HasTrivialEnds
        (P o).half.toPiece.frame pairTwist (P o).half.time ((P o).value v).1, ζ true v *
          ∏ i, (m₀ (θ (π (i, false))) ^ n i) ((P o).point v (u (i, false)))
            ((P o).point v (u (i, true)))) := fun n h => by
    obtain ⟨h6, h7⟩ := hb' (fun i => List.replicate (n i) (θ (π (i, false)))) (fun j => hrep _ _)
      fun i => hback (h i)
    refine ⟨fun h8 => ?_, ?_⟩
    · rw [h8, zero_mul] at h6
      exact (Nat.mul_pos two_pos (pow_pos (Nat.card_pos (α := signFunctions N)) _)).ne h6
    · have h8 := h7 m m₁ hm₁ hmm₁ hm hme
      simp only [List.length_replicate, List.map_replicate, List.prod_replicate] at h8
      exact h8
  by_cases hfull : ∀ j, F (θ j)
  · left
    have hXa := fun n => hX' n fun j => .inl (hfull j)
    have hYa := fun n => hY' n fun i => .inl (hfull _)
    let g' := Equiv.ofBijective _ hg
    let L : (∀ a : {a // a ≠ o}, (P a).solutions) → (Σ a, E a) → Fin 3 → ℤˣ := fun b e =>
      if h : e.1 = o then 1 else (P e.1).point (b ⟨e.1, h⟩) e.2
    let l' : (∀ a : {a // a ≠ o}, (P a).solutions) → J × Bool → Fin 3 → ℤˣ := fun b k =>
      L b (g'.symm (k.1, tubeEnd.symm k.2))
    have hl' : ∀ b a (ha : a ≠ o) e, l' b ((g a e).1, tubeEnd (g a e).2) =
        (P a).point (b ⟨a, ha⟩) e := fun b a ha e => by
      have h6 : g'.symm ((g a e).1, tubeEnd.symm (tubeEnd (g a e).2)) = ⟨a, e⟩ :=
        g'.symm_apply_eq.2 (by rw [tubeEnd.symm_apply_apply]; rfl)
      exact (congrArg (L b) h6).trans (dif_neg ha)
    have hext (v : ∀ a, (P a).solutions) (j σ) := extend_point_eq hg hu (y := O.point (s v))
      (x := fun a => (P a).point (v a)) (hs v) (z := l' fun c => v c) (hl' fun c => v c) j σ
    let A' := {v : (P o).solutions // HasTrivialEnds (P o).half.toPiece.frame pairTwist
      (P o).half.time ((P o).value v).1}
    let B' := {b : ∀ a : {a // a ≠ o}, (P a).solutions // ∀ a : {a // a ≠ o}, HasTrivialEnds
      (P a).half.toPiece.frame pairTwist (P a).half.time ((P a).value (b a)).1}
    have hcl : ∀ {b : Option B'} {q : I × Bool → Fin 3 → ℤˣ}, Closes π (fun b : B' => l' b.1) b q →
        Closes π l' (b.map Subtype.val) q := fun {b q} h => by cases b <;> exact h
    obtain ⟨A₁, B₁, hA₁, hB₁, S, hS, hS'⟩ := NetSigns.exists_netSigns (injective_neckEnd hg hu) hπ
      hθ injective_cyclePoint (kind := Sigma.fst) hM1 hC (A := A') (B := B')
      (l := fun a k => (P o).point a.1 (u k))
      (l' := fun b => l' b.1) (η := fun b a =>
        closingSign (fun v => ζ false (s v)) (ζ true) (b.map Subtype.val) a.1)
      fun a a' b b' x x' y y' q q₁ q₂ hxy hx hx' hy hy' hq₁ hq₂ =>
        NetPiece.exchange_closings (ht := ht) (d := fun k => k) (T := fun _ => T) (fun _ => hT) hpr
          (fun k => (hp k).hasEnds) hqr (fun k => (hq k).hasEnds) τ hU hPr hPe hg hO hs hu hθ hl'
          (fun v w hw => hζ false (s v) w hw fun j => hF (hw j) (.inl (hfull j)))
          (fun v w hw => hζ true v w hw fun i => hF (hw i) (.inl (hfull _)))
          hxy hx hx' hy hy' (hcl hq₁) (hcl hq₂)
    obtain ⟨hb0, -⟩ := hXa 0
    obtain ⟨hb0', -⟩ := hYa 0
    refine ⟨A₁, B₁, hA₁, hB₁, S, ε * b, ε' * b', mul_ne_zero ?_ (Nat.cast_ne_zero.2 hb0),
      mul_ne_zero ?_ (Nat.cast_ne_zero.2 hb0'), fun n => ?_, fun n => ?_⟩
    · exact Int.cast_ne_zero.2 (Units.ne_zero _)
    · exact Int.cast_ne_zero.2 (Units.ne_zero _)
    · let w : A' × B' ≃ {v : O.solutions // HasTrivialEnds O.half.toPiece.frame pairTwist
          O.half.time (O.value v).1} := (splitSubtype o fun a v => HasTrivialEnds
        (P a).half.toPiece.frame pairTwist (P a).half.time ((P a).value v).1).trans
          (Equiv.subtypeEquiv s fun v => (hs' v).symm)
      beta_reduce
      rw [(hXa _).2, hS, Finset.sum_subtype (F := inferInstance) _ Finset.mem_filter_univ,
        ← w.sum_comp, Fintype.sum_prod_type, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        ← mul_assoc]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_))
      let v := (Equiv.piSplitAt o fun a => (P a).solutions).symm (a.1, b.1)
      obtain ⟨h6, h7⟩ : v o = a.1 ∧ (fun c : {a // a ≠ o} => v c) = b.1 :=
        Prod.ext_iff.1 ((Equiv.piSplitAt o fun a => (P a).solutions).apply_symm_apply (a.1, b.1))
      have h8 : ∀ j σ, O.point (s v) (j, σ) = extend (fun k : I × Bool => (π k, k.2))
          (fun k => (P o).point a.1 (u k)) (l' b.1) (j, tubeEnd σ) := fun j σ => by
        rw [← hext, h6, h7]
      exact congrArg _ (Finset.prod_congr rfl fun j _ => congrArg₂ _ (h8 j 1) (h8 j (-1)))
    · beta_reduce
      rw [(hYa _).2, hS', Finset.sum_subtype (F := inferInstance) _ Finset.mem_filter_univ,
        Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← mul_assoc]
      rfl
  · right
    obtain ⟨j₀, hj₀⟩ := not_forall.1 hfull
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;> beta_reduce
    · rw [(hX' n fun j => .inr (hn j)).2, Finset.sum_eq_zero fun v _ => ?_, mul_zero, mul_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀), mul_zero]
      by_contra h
      exact hj₀ (hM2 _ _ _ _ (hn _) h)
    · obtain ⟨⟨i₀, β⟩, rfl⟩ := hπ j₀
      rw [(hY' n fun j => .inr (hn j)).2, Finset.sum_eq_zero fun v _ => ?_, mul_zero, mul_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀), mul_zero]
      by_contra h
      exact hj₀ (hθ' i₀ β ▸ hM2 _ _ _ _ (hn _) h)

end FurtherProofs.PropertyP
