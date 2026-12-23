/-
The signs of chains of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainNet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetLabels
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordSigns

/-!
# The signs of chains

A half has two ends in each neck, and in the necks there are halves with two ends each, its letters,
which are joined by tubes.  The half and the letters belong to given families, and they have
solutions with the same limits.  Then the sign of the glued solution is the product of signs of the
letters and a sign of the first half.

## Main definition

* `FurtherProofs.PropertyP.SolvedChain`: chains of halves with solutions.

## Main results

* `FurtherProofs.PropertyP.NetPiece.hasNetSign`: the signs in the formula for the number of
  solutions are signs of nets.
* `FurtherProofs.PropertyP.SolvedChain.exists_signs`: the signs of chains are products.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N K : Type}

section Net

variable [Fintype ϑ] {α β S : Type} [Fintype α] [Fintype β] {E : α → Type} [∀ a, Fintype (E a)]
  {p : ∀ a, NetPiece ϑ N (E a) K} {q : β → NetPiece ϑ N ℤˣ K} {r r' : ℝ≥0} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [MulAction (Fin 2 → ℤˣ) S] [IsManifold (𝓡 3) ∞ S]
  [MeasurableSpace S] [BorelSpace S] [Nonempty S] {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y}
  {A : S → Matrix (Fin 4) (Fin 4) ℝ} {c : S → ℍ[ℝ]} {φ : ∀ a, (p a).slices → S}
  {φ' : ∀ b, (q b).slices → S} {μ : (Σ a, E a) → β × ℤˣ} {v : ∀ a, (p a).solutions}
  {v' : ∀ b, (q b).solutions} {U : Ultrafilter ℝ} {s : ℤ}

/-- The sign of a family of solutions in `NetPiece.exists_forall_number_eq` is the sign of a net. -/
theorem NetPiece.hasNetSign
    (hφ : ∀ a e y, φ a ((p a).copy e y) = φ' (μ ⟨a, e⟩).1 ((q _).copy (μ ⟨a, e⟩).2 y))
    (h : ∃ (L : SolvedHalf ϑ F A c) (R : SolvedHalf ϑ (fun i y => -F i y) (fun y => -A y) c)
      (j : _) (g : _) (j' : _) (g' : _), L.IsSum (fun a => (p a).solved r (v a)) φ j g ∧
      R.IsSum (fun b => (q b).solved r' (v' b)) φ' j' g' ∧
      (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
        (Q : SliceTerm hF pairTwist) (V : Set S), L.IsRegular Q V) ∧
      (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -F i y) univ)
        (Q : SliceTerm hF pairTwist) (V : Set S), R.IsRegular Q V) ∧ L.Glues R ∧
      SolvedHalf.HasSign U L R s) :
    HasNetSign U (Finset.univ.val.map fun a => ((p a).labelled r (v a)).map fun e => μ ⟨a, e⟩)
      (Finset.univ.val.map fun b => ((q b).labelled r' (v' b)).map (Prod.mk b)) s := by
  obtain ⟨L, R, j, g, j', g', hL, hR, h⟩ := h
  exact ⟨S, _, _, _, ‹_›, _, ‹_›, ‹_›, F, A, c, L, R, fun l y => φ' l.1 ((q l.1).copy l.2 y),
    NetPiece.isNet hL hφ, NetPiece.isNet hR fun _ _ _ => rfl, h⟩

end Net

/-- A chain of halves with solutions.  It consists of the half `o`, of letters of the family `p` and
of tubes of the family `t`.  The letter `p k` is joined to the tubes `t (d k 1)` and `t (d k (-1))`,
and the half `o` to the tubes `t (d₀ i)`. -/
structure SolvedChain {ι E κ D : Type} (η : E ≃ ι × ℤˣ) (o : NetPiece ϑ N E K)
    (p : κ → NetPiece ϑ N ℤˣ K) (t : D → NetPiece ϑ N ℤˣ K) (d₀ : ι × ℤˣ → D) (d : κ → ℤˣ → D) where
  /-- The number of letters in a neck. -/
  length : ι → ℕ
  /-- The letters. -/
  letter : (Σ i, Fin (length i)) → κ
  /-- The tubes. -/
  tube : (Σ i, Fin (length i + 1)) → D
  /-- The solutions on the halves. -/
  left : ∀ a, (NetPiece.chain o (fun a => p (letter a)) a).solutions
  /-- The solutions on the tubes. -/
  right : ∀ b, (t (tube b)).solutions
  tube_rest (e : E) : tube (chainJoint η length ⟨none, e⟩).1 = d₀ (η e)
  tube_letter (a : Σ i, Fin (length i)) (s : ℤˣ) :
    tube (chainJoint η length ⟨some a, s⟩).1 = d (letter a) s
  point_eq (a : Option (Σ i, Fin (length i))) (e : ChainEnd _ E a) :
    (NetPiece.chain o (fun a => p (letter a)) a).point (left a) e =
      (t _).point (right (chainJoint η length ⟨a, e⟩).1) (chainJoint η length ⟨a, e⟩).2

namespace SolvedChain

open LabelledHalf

section

variable {ι E κ D : Type} {η : E ≃ ι × ℤˣ} {o : NetPiece ϑ N E K} {p : κ → NetPiece ϑ N ℤˣ K}
  {t : D → NetPiece ϑ N ℤˣ K} {d₀ : ι × ℤˣ → D} {d : κ → ℤˣ → D}

/-- The chain with the labels of the tubes has the sign `s`. -/
def HasSign [Fintype ϑ] [Fintype ι] [Fintype E] (U : Ultrafilter ℝ) (r r' : ℝ≥0)
    (C : SolvedChain η o p t d₀ d) (s : ℤ) : Prop :=
  HasNetSign U
    (Finset.univ.val.map fun a => ((NetPiece.chain o (fun a => p (C.letter a)) a).labelled r
      (C.left a)).map fun e => chainJoint η C.length ⟨a, e⟩)
    (Finset.univ.val.map fun b => ((t (C.tube b)).labelled r' (C.right b)).map (Prod.mk b)) s

/-- The tube and the critical point at the end `s` of a letter with a solution. -/
def point (p : κ → NetPiece ϑ N ℤˣ K) (d : κ → ℤˣ → D) (c : Σ k, (p k).solutions) (s : ℤˣ) :
    D × K :=
  (d c.1 s, (p c.1).point c.2 s)

/-- The label in a chain. -/
private def place {Q : Type} {m : ι → ℕ} (z : (Q × ℤˣ) × ι × ℕ) : (Σ i, Fin (m i + 1)) × ℤˣ :=
  (⟨z.2.1, Fin.ofNat _ z.2.2⟩, z.1.2)

/-- The words of a chain. -/
def word (C : SolvedChain η o p t d₀ d) (i : ι) : List (Σ k, (p k).solutions) :=
  List.ofFn fun j => ⟨C.letter ⟨i, j⟩, C.left (some ⟨i, j⟩)⟩

/-- The left halves of the net of words. -/
private theorem left_eq [Fintype ι] [Fintype E] (C : SolvedChain η o p t d₀ d) (r : ℝ≥0)
    (u : ι × ℤˣ → D × K) :
    (wordLeft (fun c => (p c.1).labelled r c.2) (point p d) ((o.labelled r (C.left none)).map η) u
      wordLabel C.word).map (.map (place (m := C.length))) =
      Finset.univ.val.map fun a => ((NetPiece.chain o (fun a => p (C.letter a)) a).labelled r
        (C.left a)).map fun e => chainJoint η C.length ⟨a, e⟩ := by
  have h1 : ∀ e, place (m := C.length) (wordLabel (η e).1 (if (η e).2 = 1 then 0 else
      C.length (η e).1) (u (η e)) (η e).2) = chainJoint η C.length ⟨none, e⟩ := fun e => by
    change _ = outerTube C.length (η e)
    rw [wordLabel, place, outerTube]
    split_ifs
    · rfl
    · exact congrArg (fun j => ((⟨_, j⟩ : Σ i, Fin (C.length i + 1)), _))
        (Fin.ext (Nat.mod_eq_of_lt (by simp)))
  have h2 : ∀ a (s : ℤˣ), place (m := C.length) (wordLabel a.1 (if s = 1 then a.2 else a.2 + 1)
      (point p d ⟨C.letter a, C.left (some a)⟩ s) (-s)) = chainJoint η C.length ⟨some a, s⟩ :=
    fun a s => by
      change _ = (_, _)
      rw [wordLabel, place]
      refine congrArg (fun j => ((⟨_, j⟩ : Σ i, Fin (C.length i + 1)), _)) ?_
      split_ifs <;> exact Fin.ext (Nat.mod_eq_of_lt (by simp))
  have h3 := wordLeft_ofFn (letter := fun c => (p c.1).labelled r c.2) (point := point p d)
    (r := (o.labelled r (C.left none)).map η) (q := u) wordLabel fun a =>
      (⟨C.letter a, C.left (some a)⟩ : Σ k, (p k).solutions)
  refine (congrArg _ h3).trans ?_
  rw [Multiset.map_add, Multiset.map_singleton, Multiset.map_map]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (((Multiset.map_cons _ _ _).trans (congrArg₂ Multiset.cons
    rfl (Multiset.map_map _ _ _))).trans (Multiset.singleton_add _ _).symm).symm
  · exact congrArg (fun g => {(o.labelled r (C.left none)).map g}) (funext h1)
  · exact Multiset.map_congr rfl fun a _ =>
      congrArg ((p (C.letter a)).labelled r (C.left (some a))).map (funext (h2 a))

section

variable (h : ∀ d v, (t d).point v (-1) = (t d).point v 1)

include h

/-- The critical point of a tube. -/
private theorem point_tube (C : SolvedChain η o p t d₀ d) {a : Option (Σ i, Fin (C.length i))}
    {e : ChainEnd _ E a} {z : (Σ i, Fin (C.length i + 1)) × ℤˣ}
    (hz : chainJoint η C.length ⟨a, e⟩ = z) : (t (C.tube z.1)).point (C.right z.1) 1 =
      (NetPiece.chain o (fun a => p (C.letter a)) a).point (C.left a) e := by
  subst hz
  rw [C.point_eq]
  rcases Int.units_eq_one_or (chainJoint η C.length ⟨a, e⟩).2 with h1 | h1 <;> rw [h1]
  exact (h _ _).symm

/-- The tubes at the ends of the first half. -/
private theorem tube_rest_eq (C : SolvedChain η o p t d₀ d) (i : ι × ℤˣ)
    {b : Σ i, Fin (C.length i + 1)}
    (hb : (⟨i.1, if i.2 = 1 then 0 else Fin.last _⟩ : Σ i, Fin (C.length i + 1)) = b) :
    (C.tube b, (t _).point (C.right b) 1) = (d₀ i, o.point (C.left none) (η.symm i)) := by
  have h1 : chainJoint η C.length ⟨none, η.symm i⟩ = (b, i.2) :=
    (congrArg (outerTube _) (η.apply_symm_apply i)).trans (congrArg (Prod.mk · _) hb)
  refine Prod.ext ?_ (C.point_tube h h1)
  have h2 := C.tube_rest (η.symm i)
  rwa [h1, η.apply_symm_apply] at h2

/-- The tubes at the ends of a letter. -/
private theorem tube_letter_eq (C : SolvedChain η o p t d₀ d) (a : Σ i, Fin (C.length i)) (s : ℤˣ)
    {b : Σ i, Fin (C.length i + 1)} (hb :
      (⟨a.1, if s = 1 then a.2.castSucc else a.2.succ⟩ : Σ i, Fin (C.length i + 1)) = b) :
    (C.tube b, (t _).point (C.right b) 1) = point p d ⟨C.letter a, C.left (some a)⟩ s := by
  have h1 : chainJoint η C.length ⟨some a, s⟩ = (b, -s) := congrArg (Prod.mk · _) hb
  refine Prod.ext ?_ (C.point_tube h h1)
  have h2 := C.tube_letter a s
  rwa [h1] at h2

/-- The right halves of the net of words. -/
private theorem right_eq [Fintype ι] (C : SolvedChain η o p t d₀ d) (r : ℝ≥0)
    {τ : ∀ d, K → (t d).solutions} (hτ : ∀ d v, τ d ((t d).point v 1) = v) :
    (wordRight (fun q => (t q.1).labelled r (τ q.1 q.2)) (point p d)
      (fun i => (d₀ i, o.point (C.left none) (η.symm i))) wordLabel C.word).map
        (.map (place (m := C.length))) =
      Finset.univ.val.map fun b => ((t (C.tube b)).labelled r (C.right b)).map (Prod.mk b) := by
  have h1 : ∀ b q s, place (m := C.length) (wordLabel b.1 b.2 (Q := D × K) q s) = (b, s) :=
    fun b q s => congrArg (fun j => ((⟨_, j⟩ : Σ i, Fin (C.length i + 1)), s))
      (Fin.ext (Nat.mod_eq_of_lt b.2.2))
  have h2 := wordRight_ofFn (tube := fun q : D × K => (t q.1).labelled r (τ q.1 q.2))
    (point := point p d) (q := fun i => (d₀ i, o.point (C.left none) (η.symm i))) wordLabel
    (c := fun a => (⟨C.letter a, C.left (some a)⟩ : Σ k, (p k).solutions))
    (P := fun b => (C.tube b, (t _).point (C.right b) 1)) (fun i => C.tube_rest_eq h (i, 1) rfl)
    fun i j => C.tube_letter_eq h ⟨i, j⟩ (-1) rfl
  refine (congrArg _ h2).trans ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun b _ => ?_
  refine (congrArg ((t (C.tube b)).labelled r (τ (C.tube b) ((t _).point (C.right b) 1))).map
    (funext (h1 b (C.tube b, (t _).point (C.right b) 1)))).trans ?_
  rw [hτ]

/-- The words of a chain lead from end to end. -/
private theorem leads_word (C : SolvedChain η o p t d₀ d) (i : ι) :
    Leads (point p d) (d₀ (i, 1), o.point (C.left none) (η.symm (i, 1))) (C.word i)
      (d₀ (i, -1), o.point (C.left none) (η.symm (i, -1))) :=
  isWalk_ofFn.2 ⟨fun j => (C.tube ⟨i, j⟩, (t _).point (C.right ⟨i, j⟩) 1),
    C.tube_rest_eq h (i, 1) rfl, C.tube_rest_eq h (i, -1) rfl, fun j =>
      ⟨(C.tube_letter_eq h ⟨i, j⟩ 1 rfl).symm, (C.tube_letter_eq h ⟨i, j⟩ (-1) rfl).symm⟩⟩

end

/-- Chains with given words. -/
theorem exists_word {τ : ∀ d, K → (t d).solutions} (hτ : ∀ d x s, (t d).point (τ d x) s = x)
    {v : o.solutions} {w : ι → List (Σ k, (p k).solutions)}
    (hw : ∀ i, Leads (point p d) (d₀ (i, 1), o.point v (η.symm (i, 1))) (w i)
      (d₀ (i, -1), o.point v (η.symm (i, -1)))) :
    ∃ C : SolvedChain η o p t d₀ d, C.left none = v ∧ C.word = w := by
  have h1 : ∀ i, Leads (point p d) (d₀ (i, 1), o.point v (η.symm (i, 1))) (List.ofFn (w i).get)
      (d₀ (i, -1), o.point v (η.symm (i, -1))) := fun i => (List.ofFn_get (w i)).symm ▸ hw i
  choose P h2 h3 h4 using fun i => isWalk_ofFn.1 (h1 i)
  have h5 : ∀ e, P (η e).1 (if (η e).2 = 1 then 0 else Fin.last _) = (d₀ (η e), o.point v e) :=
    fun e => by
      obtain ⟨⟨i, s⟩, rfl⟩ := η.symm.surjective e
      rw [η.apply_symm_apply]
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact h2 i
      · exact h3 i
  have h6 : ∀ (a : Σ i, Fin (w i).length) (s : ℤˣ),
      P a.1 (if s = 1 then a.2.castSucc else a.2.succ) = point p d ((w a.1).get a.2) s :=
    fun a s => by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact (h4 a.1 a.2).1.symm
      · exact (h4 a.1 a.2).2.symm
  let C : SolvedChain η o p t d₀ d :=
    { length := fun i => (w i).length
      letter := fun a => ((w a.1).get a.2).1
      tube := fun b => (P b.1 b.2).1
      left := fun | none => v | some a => ((w a.1).get a.2).2
      right := fun b => τ _ (P b.1 b.2).2
      tube_rest := fun e => congrArg Prod.fst (h5 e)
      tube_letter := fun a s => congrArg Prod.fst (h6 a s)
      point_eq := fun
        | none, e => ((hτ _ _ _).trans (congrArg Prod.snd (h5 e))).symm
        | some a, s => ((hτ _ _ _).trans (congrArg Prod.snd (h6 a s))).symm }
  exact ⟨C, rfl, funext fun i => List.ofFn_get (w i)⟩

end

variable [Fintype ϑ] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] [Nonempty N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {V : Set N} {r r' : ℝ≥0}
  {U : Ultrafilter ℝ} {X κ D : Type} {ι E : X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
  [∀ x, Fintype (E x)] {η : ∀ x, E x ≃ ι x × ℤˣ} {o : ∀ x, NetPiece ϑ N (E x) K}
  {p : κ → NetPiece ϑ N ℤˣ K} {t : D → NetPiece ϑ N ℤˣ K} {d₀ : ∀ x, ι x × ℤˣ → D}
  {d : κ → ℤˣ → D} {T : D → NeckTerm hf K} {A : D → N → Matrix (Fin 4) (Fin 4) ℝ} {c : D → N → ℍ[ℝ]}
  {u : X → ℝ} {u₁ : κ → ℝ} {u₂ : D → ℝ}

/-- **The signs of chains** are products of signs `ε` of the letters and a sign `ζ` of the first
half, and also the signs of the same nets as nets of words.  From the end of every letter there has
to be a way back to its start. -/
theorem exists_signs {hft : IsTwist f pairTwist} (hT : ∀ d, (T d).term.IsLoopSum hft V)
    (ho : ∀ x, (o x).IsRegular r (fun e => (η x e).2) (fun e => T (d₀ x (η x e))) V (u x))
    (hoe : ∀ x, (o x).HasEnds f (fun e => (η x e).2) (fun e => A (d₀ x (η x e)))
      fun e => c (d₀ x (η x e)))
    (hp : ∀ k, (p k).IsRegular r (fun s => -s) (fun s => T (d k s)) V (u₁ k))
    (hpe : ∀ k, (p k).HasEnds f (fun s => -s) (fun s => A (d k s)) fun s => c (d k s))
    (ht : ∀ d, (t d).IsRegular r' (fun s => -s) (fun _ => T d) V (u₂ d))
    (hte : ∀ d, (t d).HasEnds f (fun s => -s) (fun _ => A d) fun _ => c d)
    (τ : ∀ d, K ≃ (t d).solutions) (hτ : ∀ d x, (t d).point (τ d x) = fun _ => x)
    (hU : (U : Filter ℝ) ≤ atTop)
    (hs : ∀ x (C : SolvedChain (η x) (o x) p t (d₀ x) d), ∃ s : ℤˣ, C.HasSign U r r' s) :
    ∃ (ε : (Σ k, (p k).solutions) → ℤˣ) (ζ : (Σ x, (o x).solutions) → ℤˣ),
      (∀ x v (w : ι x → List (Σ k, (p k).solutions)),
        (∀ i, Leads (point p d) (d₀ x (i, 1), (o x).point v ((η x).symm (i, 1))) (w i)
          (d₀ x (i, -1), (o x).point v ((η x).symm (i, -1)))) →
        (∀ i, ∀ c ∈ w i, ∃ w, Leads (point p d) (point p d c (-1)) w (point p d c 1)) →
        HasNetSign U (wordLeft (fun c => (p c.1).labelled r c.2) (point p d)
            (((o x).labelled r v).map (η x)) (fun i => (d₀ x i, (o x).point v ((η x).symm i)))
              wordLabel w)
          (wordRight (fun q => (t q.1).labelled r' (τ q.1 q.2)) (point p d)
            (fun i => (d₀ x i, (o x).point v ((η x).symm i))) wordLabel w)
          (ζ ⟨x, v⟩ * ∏ i, ((w i).map ε).prod : ℤˣ)) ∧
      ∀ x (C : SolvedChain (η x) (o x) p t (d₀ x) d),
        (∀ a, ∃ w, Leads (point p d) (point p d ⟨_, C.left (some a)⟩ (-1)) w
          (point p d ⟨C.letter a, C.left (some a)⟩ 1)) →
        ∀ s : ℤ, C.HasSign U r r' s →
          s = (ζ ⟨x, C.left none⟩ *
            ∏ a : Σ i, Fin (C.length i), ε ⟨C.letter a, C.left (some a)⟩ : ℤˣ) := by
  obtain ⟨he, he', ht', T', hT', hI⟩ := NetPiece.exists_forall_isAt (ϑ := ϑ) hT A c
  have h0 : ∀ d v, τ d ((t d).point v 1) = v := fun d v => by
    obtain ⟨x, rfl⟩ := (τ d).surjective v
    rw [hτ]
  have h0' : ∀ d v, (t d).point v (-1) = (t d).point v 1 := fun d v => by
    obtain ⟨x, rfl⟩ := (τ d).surjective v
    rw [hτ]
  have h1 : ∀ k : Σ k, (p k).solutions, ((((p k.1).labelled r k.2).map fun s =>
      (point p d k s, -s)).IsAt (fun l y => ((l.2 : ℤ) : ℝ) • A l.1.1 y) (fun l => c l.1.1)
        (fun l => T' (l.1.1, l.2)) V) := fun k =>
    have h := (hI (p k.1) r (fun s => -s) (d k.1) _ k.2).1 (hp k.1) (hpe k.1)
    ⟨h.bijective, h.exists_isRegular⟩
  have h2 : ∀ q : D × K, ((((t q.1).labelled r' (τ q.1 q.2)).map fun s => (q, s)).IsAt
      (fun l y => -(((l.2 : ℤ) : ℝ) • A l.1.1 y)) (fun l => c l.1.1)
        (fun l => (T' (l.1.1, l.2)).reverse (he' (l.1.1, l.2))) V) := fun q =>
    have h := (hI (t q.1) r' (fun s => s) (fun _ => q.1) _ (τ q.1 q.2)).2 (ht q.1) (hte q.1)
    ⟨h.bijective, h.exists_isRegular⟩
  have h3 : ∀ a : Σ x, (o x).solutions, (((((o a.1).labelled r a.2).map (η a.1)).map fun i =>
      ((d₀ a.1 i, (o a.1).point a.2 ((η a.1).symm i)), i.2)).IsAt
        (fun l y => ((l.2 : ℤ) : ℝ) • A l.1.1 y) (fun l => c l.1.1)
        (fun l => T' (l.1.1, l.2)) V) := fun a =>
    have h := (hI (o a.1) r (fun e => (η a.1 e).2) (fun e => d₀ a.1 (η a.1 e)) _ a.2).1 (ho a.1)
      (hoe a.1)
    ⟨h.bijective, h.exists_isRegular⟩
  have h4 : ∀ a : Σ x, (o x).solutions, Finset.univ.val.map
      (((o a.1).labelled r a.2).map (η a.1)).label = Finset.univ.val := fun a =>
    congrArg Finset.val (Finset.map_univ_equiv (η a.1))
  have h5 : ∀ x (C : SolvedChain (η x) (o x) p t (d₀ x) d) (s : ℤ), C.HasSign U r r' s →
      HasNetSign U (wordLeft (fun c => (p c.1).labelled r c.2) (point p d)
        (((o x).labelled r (C.left none)).map (η x))
          (fun i => (d₀ x i, (o x).point (C.left none) ((η x).symm i))) wordLabel C.word)
        (wordRight (fun q => (t q.1).labelled r' (τ q.1 q.2)) (point p d)
          (fun i => (d₀ x i, (o x).point (C.left none) ((η x).symm i))) wordLabel C.word) s :=
    fun x C s hs => by
      refine HasNetSign.of_map (u := place (m := C.length)) ?_
      rwa [left_eq, right_eq h0' C r' h0]
  have h6 : ∀ x v (w : ι x → List (Σ k, (p k).solutions)),
      (∀ i, Leads (point p d) (d₀ x (i, 1), (o x).point v ((η x).symm (i, 1))) (w i)
        (d₀ x (i, -1), (o x).point v ((η x).symm (i, -1)))) → ∃ s : ℤˣ,
      HasNetSign U (wordLeft (fun c => (p c.1).labelled r c.2) (point p d)
          (((o x).labelled r v).map (η x)) (fun i => (d₀ x i, (o x).point v ((η x).symm i)))
            wordLabel w)
        (wordRight (fun q => (t q.1).labelled r' (τ q.1 q.2)) (point p d)
          (fun i => (d₀ x i, (o x).point v ((η x).symm i))) wordLabel w) s := fun x v w hw => by
    obtain ⟨C, rfl, rfl⟩ := exists_word (η := η x) (o := o x) (d₀ := d₀ x) (v := v)
      (τ := fun d => τ d) (fun d x s => congrFun (hτ d x) s) hw
    obtain ⟨s, hs⟩ := hs x C
    exact ⟨s, h5 x C s hs⟩
  obtain ⟨ε, ζ, h⟩ := exists_wordSigns (ι := fun a : Σ x, (o x).solutions => ι a.1) hf hft
    (fun l : (D × K) × ℤˣ => hT' (l.1.1, l.2)) (fun c => Multiset.map_id _)
    (fun q => Multiset.map_id _) h1 h2 h4 h3 hU fun a => h6 a.1 a.2
  refine ⟨ε, ζ, fun x v w hw hc => ?_, fun x C hC s hs => ?_⟩
  · obtain ⟨s, hs⟩ := h6 x v w hw
    rwa [h ⟨x, v⟩ w hw hc s hs] at hs
  · have h7 : ∀ i, ∀ c ∈ C.word i, ∃ w, Leads (point p d) (point p d c (-1)) w (point p d c 1) :=
      fun i c hc => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
        exact hC ⟨i, j⟩
    rw [h ⟨x, C.left none⟩ C.word (C.leads_word h0') h7 s (h5 x C s hs), Fintype.prod_sigma]
    refine congrArg (fun s : ℤˣ => ((ζ _ * s : ℤˣ) : ℤ)) (Finset.prod_congr rfl fun i _ => ?_)
    rw [word, List.map_ofFn, List.prod_ofFn]
    rfl

end SolvedChain

end FurtherProofs.PropertyP
