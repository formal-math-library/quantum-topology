/-
The labels of points and the strands along walls.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Halves
import Canon.Lemmas.FurtherNotions.RTDefect.StateProjection

/-!
# The labels of points as images of projections

The labels of a point are the morphisms in the images of all strands along the pieces of the walls
around it.  A strand may also be joined at one end of a piece alone.  Then the labels are the
morphisms for which it gives the same at both ends.

## Main results

* `FurtherNotions.RTDefect.exists_submodule_label`: the labels form a vector space.
* `FurtherNotions.RTDefect.exists_label_iff_strand`: the labels are in the images of all strands.
* `FurtherNotions.RTDefect.exists_label_iff_of_isPiece`: strands with one end at the two rows.
* `FurtherNotions.RTDefect.exists_label_iff`: the same if no wall comes back to a puncture.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect StratifiedComplex
open FurtherTheory.RTDefect MonObj ComonObj

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

section Strands

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] (k : Type*)
  [CommRing k] [Preadditive B] [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B]
  {n : Bool → ℕ} {X : ∀ b, Fin (n b) → B} {A : B} [FrobeniusObj A]

/-- The strand along a piece, where `r` says whether it runs to the right in one row. -/
theorem alongWall_eq_alongPiece (θ : 𝟭 B ≅ 𝟭 B) {behind r b c : Bool} {i : Fin (n b)}
    {j : Fin (n c)} {back m m' : ℕ} (hb : decide (m < back) = behind)
    (h : b = c → ((if i.1 = j.1 then m < m' else i.1 < j.1 ↔ behind = false) ↔
      (r ^^ behind) = true)) (a : A ⊗ X b i ⟶ X b i) (a' : A ⊗ X c j ⟶ X c j)
    (f : orderedTensor (X false) ⟶ orderedTensor (X true)) :
    alongWall θ (η[A] ≫ Δ[A]) back m m' b c i j a a' f = alongPiece k behind b c i j
      (strandTurn θ behind (if b then -1 else 1) b c (!r).toNat r.toNat A ▷ _ ≫ a)
      (strandTurn θ behind (if c then 1 else -1) c b r.toNat (!r).toNat A ▷ _ ≫ a') f := by
  have e (h' : b = c) : rowTurn θ behind i j m m' A =
    if r ^^ behind then θ.hom.app A else 𝟙 A := if_congr (h h') rfl rfl
  rcases b <;> rcases c <;> cases r <;> cases behind <;> simp [alongWall, hb, alongPiece,
    betweenStrands, arc, joinEnds, strandTurn, e, passAlong_restrict]

end Strands

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : EquatorialSphere P E}

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj wallFrobenius

/-- The strands along the pieces of the walls are the maps of which the cylinder is the product. -/
theorem isPieceStrand_iff {p : Module.End k (orderedTensor (d.obj false) ⟶
      orderedTensor (d.obj true))} : IsPieceStrand d p ↔
    ∃ b c i j l, ∃ m n u t : ℕ, ∃ w s a a', (d.around b i)[m]? = some u ∧
      (d.around c j)[n]? = some t ∧ (d.strand b i).actions[m]? = some ⟨w, if b then -1 else 1, a⟩ ∧
      (d.strand c j).actions[n]? = some ⟨w, s, a'⟩ ∧
      IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [(d.marks b)[i], u] <+: l ∧
      [(d.marks c)[j], t] <+: l.reverse ∧ ⇑p = alongWall (X := d.obj)
        (regionProduct E d.regions).twist (η ≫ Δ[(w.mon E).X]) (d.back b i) m n b c i j a a' := by
  have key {b c : Bool} {i : Fin (d.marks b).length} {j : Fin (d.marks c).length} {l : List ℕ}
      {m n u t : ℕ} {behind : Bool} (hu : (d.around b i)[m]? = some u)
      (ht : (d.around c j)[n]? = some t) (hb : decide (m < d.back b i) = behind)
      (hb' : decide (n < d.back c j) = behind) (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
      (hp : [(d.marks b)[i], u] <+: l) (hq : [(d.marks c)[j], t] <+: l.reverse) (h : b = c) :
      (if i.1 = j.1 then m < n else i.1 < j.1 ↔ behind = false) ↔
        (decide (IsLeftOf d behind i u j t) ^^ behind) = true := by
    subst h
    split_ifs with hij
    · obtain rfl := Fin.ext hij
      have h := xor_isLeftOf hu ht hb hb' fun e => by
        obtain rfl : u = t := Option.some.inj (hu.symm.trans (e ▸ ht))
        exact iff_not_self (isInward_of_isPiece d hl hp hq)
      simp only [true_and] at h
      simp [h]
    · cases behind <;> simp [IsLeftOf, hij]
  constructor
  · rintro ⟨hi, hj, hs, rfl, l, hl, hp, hq⟩
    obtain rfl := sign_of_isPiece hi hj hs hl hp hq
    obtain ⟨m, hu, hm, rfl⟩ := mem_ends_iff_getElem?.1 hi
    obtain ⟨n, ht, hn, hb⟩ := mem_ends_iff_getElem?.1 hj
    subst hs
    exact ⟨_, _, _, _, l, m, n, _, _, _, _, _, _, hu, ht, hm, hn, hl, hp, hq, funext fun f =>
      (alongWall_eq_alongPiece k (X := d.obj) _ rfl (key hu ht rfl hb hl hp hq) _ _ f).symm⟩
  · rintro ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', hu, ht, hm, hn, hl, hp, hq, h⟩
    have hi := mem_ends_iff_getElem?.2 ⟨m, hu, hm, rfl⟩
    have hj := mem_ends_iff_getElem?.2 ⟨n, ht, hn, rfl⟩
    have hb := behind_eq_of_isPiece d hl hp hq (List.of_mem_zip hi).1 (List.of_mem_zip hj).1
    rw [← hb] at hj
    obtain rfl := sign_of_isPiece hi hj rfl hl hp hq
    obtain rfl := LinearMap.ext fun f => (congrFun h f).trans
      (alongWall_eq_alongPiece k (X := d.obj) _ rfl (key hu ht rfl hb.symm hl hp hq) a a' f)
    exact ⟨hi, hj, rfl, rfl, l, hl, hp, hq⟩

/-- The labels of a point are the morphisms that are not changed by the strands along the pieces of
the walls. -/
theorem exists_label_iff_strand {f : orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)} :
    (∃ x : d.Label, x.hom = f) ↔ ∀ p, IsPieceStrand d p → p f = f := by
  constructor
  · rintro ⟨⟨_, ps, hf, h⟩, rfl⟩
    exact ((prod_isPieceStrand fun p => (h p).trans isPieceStrand_iff.symm).2 _).1 hf
  · refine fun hf => ⟨⟨f, (finite_isPieceStrand d).toFinset.toList, ?_, fun p => ?_⟩, rfl⟩
    · exact ((prod_isPieceStrand fun p => by simp).2 f).2 hf
    · exact Iff.trans (by simp) isPieceStrand_iff

variable (d) in
/-- The labels of a point form a vector space. -/
theorem exists_submodule_label :
    ∃ L : Submodule k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)),
      ∀ f, f ∈ L ↔ ∃ x : d.Label, x.hom = f :=
  ⟨⨅ p ∈ {p | IsPieceStrand d p}, LinearMap.eqLocus p 1, fun f => by
    simp [exists_label_iff_strand, Submodule.mem_iInf]⟩

/-- If no wall comes back to a puncture, the pieces of the walls are arcs. -/
theorem isArc_of_isPiece (hd : d.HasArcs) {l : List ℕ} {u w : ℕ}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (h : [u, w] <:+: l) :
    IsArc d.sphere {v | ∃ b, v ∈ d.marks b} l := by
  obtain ⟨l', hl', h'⟩ := hd u w (List.isChain_pair.1 (hl.1.infix h))
  have hM (v x) (h : d.sphere.label {v} = some ⟨1, x⟩) : v ∈ {v | ∃ b, v ∈ d.marks b} :=
    ⟨_, d.mem_marks v x h⟩
  rwa [eq_of_isPiece (isDefectSphere_sphere d).1 hM hl (isArc_iff.1 hl').2 h h']

/-- The turn of a strand depends on the order of its two ends in one row. -/
theorem strandTurn_congr {B : Type*} [Category* B] (θ : 𝟭 B ≅ 𝟭 B) {behind b c : Bool} (s : ℤˣ)
    {m n m' n' : ℕ} (h : b = c → (n < m ↔ n' < m')) (A : B) :
    strandTurn θ behind s b c m n A = strandTurn θ behind s b c m' n' A :=
  if_congr (and_congr_right fun _ => and_congr_right fun hb => iff_congr (h hb) Iff.rfl) rfl rfl

/-- Of two ends of walls in a row one is left of the other one. -/
theorem isLeftOf_iff_not {behind b : Bool} {i j : Fin (d.marks b).length} {u t : ℕ}
    (hu : u ∈ d.next b i behind) (h : i = j → u ≠ t) :
    IsLeftOf d behind j t i u ↔ ¬ IsLeftOf d behind i u j t := by
  simp only [IsLeftOf, true_and]
  rcases eq_or_ne i j with rfl | hij
  · have := (List.idxOf_inj (y := t) (mem_nextRight.2 hu)).not.2 (h rfl)
    omega
  · have := Fin.val_ne_of_ne hij
    omega

/-- The labels of a point are the morphisms for which a strand of the algebra of a wall gives the
same at both ends of a piece of the wall.  The numbers `m` and `n` say which end is left of the
other one. -/
theorem exists_label_iff_of_isPiece
    {f : orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)} :
    (∃ x : d.Label, x.hom = f) ↔ ∀ behind b i u c j t w s s' a a',
      (u, (⟨w, s, a⟩ : WallAction P E _)) ∈ d.ends b i behind →
      (t, (⟨w, s', a'⟩ : WallAction P E _)) ∈ d.ends c j behind →
      (∃ l, IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [(d.marks b)[i], u] <+: l ∧
        [(d.marks c)[j], t] <+: l.reverse) →
      ∀ m n : ℕ, (b = c → m ≠ n ∧ (m < n ↔ IsLeftOf d behind i u j t)) →
      withStrand f behind b i
          (strandTurn (regionProduct E d.regions).twist behind s b c m n _ ▷ _ ≫ a) =
        withStrand f behind c j
          (strandTurn (regionProduct E d.regions).twist behind s' c b n m _ ▷ _ ≫ a') := by
  rw [exists_label_iff_strand]
  constructor
  · intro h behind b i u c j t w s s' a a' hi hj ⟨l, hl, hp, hq⟩ m n hmn
    have key {b : Bool} {i : Fin (d.marks b).length} {u : ℕ} {c : Bool}
        {j : Fin (d.marks c).length} {t : ℕ} {s s' : ℤˣ}
        {a : (w.mon E).X ⊗ d.obj b i ⟶ d.obj b i} {a' : (w.mon E).X ⊗ d.obj c j ⟶ d.obj c j}
        (hi : (u, ⟨w, s, a⟩) ∈ d.ends b i behind) (hj : (t, ⟨w, s', a'⟩) ∈ d.ends c j behind)
        (hs : s = if b then -1 else 1) {l : List ℕ}
        (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hp : [(d.marks b)[i], u] <+: l)
        (hq : [(d.marks c)[j], t] <+: l.reverse) {m n : ℕ}
        (hmn : b = c → m ≠ n ∧ (m < n ↔ IsLeftOf d behind i u j t)) := by
      have h' := (isProj_of_ends hi hj hs hl hp hq rfl).map_mem f
      rw [h _ ⟨hi, hj, hs, rfl, l, hl, hp, hq⟩, LinearMap.mem_eqLocus, strandMap_apply,
        strandMap_apply, strandTurn_congr _ s (m' := m) (n' := n) ?_,
        strandTurn_congr _ s' (m' := n) (n' := m) ?_] at h'
      · exact h'
      all_goals
        intro e
        have := hmn (by tauto)
        by_cases hr : IsLeftOf d behind i u j t <;> simp [hr] at this ⊢ <;> omega
    by_cases hs : s = if b then -1 else 1
    · exact key hi hj hs hl hp hq hmn
    · refine (key hj hi ?_ (isPiece_reverse hl) hq (l.reverse_reverse.symm ▸ hp) fun e => ?_).symm
      · have h' := isInward_of_isPiece d hl hp hq
        rw [(label_end d b i behind hi).2, (label_end d c j behind hj).2] at h'
        exact (by decide : ∀ (b c : Bool) (s s' : ℤˣ), (s = (if b then 1 else -1) ↔
          ¬ s' = if c then 1 else -1) → ¬ s = (if b then -1 else 1) → s' = if c then -1 else 1)
          b c s s' h' hs
      · subst e
        have := hmn rfl
        rw [isLeftOf_iff_not (List.of_mem_zip hi).1 ?_]
        · exact ⟨this.1.symm, by rw [← this.2]; omega⟩
        · rintro rfl rfl
          exact iff_not_self (isInward_of_isPiece d hl hp hq)
  · rintro h _ ⟨hi, hj, hs, rfl, l, hl, hp, hq⟩
    refine (isProj_of_ends hi hj hs hl hp hq rfl).map_id _ (LinearMap.mem_eqLocus.2 ?_)
    rw [strandMap_apply, strandMap_apply]
    refine h _ _ _ _ _ _ _ _ _ _ _ _ hi hj ⟨l, hl, hp, hq⟩ _ _ fun _ => ?_
    have h' (r : Bool) : (!r).toNat ≠ r.toNat ∧ ((!r).toNat < r.toNat ↔ r = true) := by
      revert r
      decide
    exact (h' _).imp_right fun h => h.trans decide_eq_true_iff

/-- The same if no wall comes back to a puncture. -/
theorem exists_label_iff (hd : d.HasArcs)
    {f : orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)} :
    (∃ x : d.Label, x.hom = f) ↔ ∀ behind b i u c j t w s s' a a',
      (u, (⟨w, s, a⟩ : WallAction P E _)) ∈ d.ends b i behind →
      (t, (⟨w, s', a'⟩ : WallAction P E _)) ∈ d.ends c j behind →
      (∃ l, IsArc d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [(d.marks b)[i], u] <+: l ∧
        [(d.marks c)[j], t] <+: l.reverse) →
      withStrand f behind b i
          (strandTurn (regionProduct E d.regions).twist behind s b c i j _ ▷ _ ≫ a) =
        withStrand f behind c j
          (strandTurn (regionProduct E d.regions).twist behind s' c b j i _ ▷ _ ≫ a') := by
  rw [exists_label_iff_of_isPiece]
  refine forall_congr' fun behind => forall₃_congr fun b i u => forall₃_congr fun c j t =>
    forall₃_congr fun w s s' => forall₄_congr fun a a' hi hj => ?_
  have key {l : List ℕ} (hl : IsArc d.sphere {v | ∃ b, v ∈ d.marks b} l)
      (hp : [(d.marks b)[i], u] <+: l) (hq : [(d.marks c)[j], t] <+: l.reverse) (h : b = c) :
      i.1 ≠ j.1 ∧ (i.1 < j.1 ↔ IsLeftOf d behind i u j t) := by
    subst h
    have h : i.1 ≠ j.1 := fun e =>
      ne_of_ends hl.1 hp hq (congrArg (fun i => (d.marks b)[i]) (Fin.ext e))
    simp [IsLeftOf, h]
  constructor
  · exact fun h ⟨l, hl, hp, hq⟩ => h ⟨l, (isArc_iff.1 hl).2, hp, hq⟩ _ _ (key hl hp hq)
  · intro h ⟨l, hl, hp, hq⟩ m n hmn
    replace hl := isArc_of_isPiece hd hl hp.isInfix
    rw [strandTurn_congr _ s (m' := i) (n' := j) fun e => ?_,
      strandTurn_congr _ s' (m' := j) (n' := i) fun e => ?_]
    · exact h ⟨l, hl, hp, hq⟩
    all_goals
      have h₁ := hmn (by tauto)
      have h₂ := key hl hp hq (by tauto)
      rw [← h₂.2] at h₁
      omega

end FurtherNotions.RTDefect

end
