/-
The signs of rings which consist of two equal halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RingWords

/-!
# The signs of rings of two equal halves

Two copies of a half with two ends are joined by two tubes to a ring.  The solution on the half has
the same limit at both ends.  Then the sign of the ring is that of any other such ring which can be
reached by words of halves with two ends each: it does not matter whether there are torus ends.

## Main result

* `FurtherProofs.PropertyP.NetPiece.sign_eq_of_ring`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Words of letters with other names. -/
private theorem isWalk_map {C C' Q : Type*} {start stop : C → Q} (g : C' → C) {w : List C'}
    {p q : Q} : IsWalk start stop p (w.map g) q ↔
      IsWalk (fun c => start (g c)) (fun c => stop (g c)) p w q := by
  induction w generalizing p with
  | nil => rfl
  | cons c w ih => exact and_congr Iff.rfl ih

namespace LabelledHalf

variable {ϑ N C C' Q ι Λ E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [Fintype ι] (g : C' → C)
  {letter : C → LabelledHalf ϑ N ℤˣ J} {tube : Q → LabelledHalf ϑ N ℤˣ J} {point : C → ℤˣ → Q}
  {r : LabelledHalf ϑ N (ι × ℤˣ) J} {q : ι × ℤˣ → Q} {ν : ι → ℕ → Q → ℤˣ → Λ} {w : ι → List C'}

private theorem mapIdx_map {α β γ : Type*} (f : α → β) (F : ℕ → β → γ) (l : List α) :
    (l.map f).mapIdx F = l.mapIdx fun i a => F i (f a) :=
  List.ext_getElem (by simp) fun i h h' => by simp

private theorem wordLeft_map : wordLeft letter point r q ν (fun i => (w i).map g) =
    wordLeft (fun c => letter (g c)) (fun c => point (g c)) r q ν w := by
  simp only [wordLeft, letters, mapIdx_map, List.length_map]

private theorem wordRight_map : wordRight tube point q ν (fun i => (w i).map g) =
    wordRight tube (fun c => point (g c)) q ν w := by
  simp only [wordRight, allTubes, tubes, mapIdx_map]

end LabelledHalf

open LabelledHalf

variable {ϑ N K : Type} [Fintype ϑ] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {V : Set N} {r r' : ℝ≥0}
  {U : Ultrafilter ℝ} {κ D : Type} {p : κ → NetPiece ϑ N ℤˣ K} {t : D → NetPiece ϑ N ℤˣ K}
  {d : κ → ℤˣ → D} {T : D → NeckTerm hf K} {A : D → N → Matrix (Fin 4) (Fin 4) ℝ} {c : D → N → ℍ[ℝ]}
  {u₁ : κ → ℝ} {u₂ : D → ℝ} {u₃ : Bool → ℝ} {q : Bool → NetPiece ϑ N ℤˣ K} {e : Bool → D}
  {z : ∀ i, (q i).solutions} {x : Bool → K} {O O' : LabelledHalf ϑ N (Bool × ℤˣ) (𝓡 3)}
  {P P' : Bool × ℤˣ → D × K} {w : Bool → List (Σ k, (p k).solutions)} {s₁ s₃ : ℤ} {s₂ : ℤˣ}

/-- **The sign of a ring of two equal halves** `q true` is that of a ring of two equal halves
`q false`, if the words `w` lead from `q true` to `q false` and back.  The half `O` consists of
`q true` and `q false`, and the half `O'` of two copies of `q true`. -/
theorem NetPiece.sign_eq_of_ring {hft : IsTwist f pairTwist} (hT : ∀ d, (T d).term.IsLoopSum hft V)
    (hp : ∀ k, (p k).IsRegular r (fun s => -s) (fun s => T (d k s)) V (u₁ k))
    (hpe : ∀ k, (p k).HasEnds f (fun s => -s) (fun s => A (d k s)) fun s => c (d k s))
    (ht : ∀ d, (t d).IsRegular r' (fun s => -s) (fun _ => T d) V (u₂ d))
    (hte : ∀ d, (t d).HasEnds f (fun s => -s) (fun _ => A d) fun _ => c d)
    (τ : ∀ d, K → (t d).solutions) (hU : (U : Filter ℝ) ≤ atTop)
    (hq : ∀ i, (q i).IsRegular r (fun s => -s) (fun _ => T (e i)) V (u₃ i))
    (hqe : ∀ i, (q i).HasEnds f (fun s => -s) (fun _ => A (e i)) fun _ => c (e i))
    (hO : O.IsPair fun i => (q i).labelled r (z i))
    (hO' : O'.IsPair fun _ => (q true).labelled r (z true))
    (hP : ∀ i s, P (ringJoint ⟨i, s⟩) = (e i, x i))
    (hP' : ∀ i s, P' (ringJoint ⟨i, s⟩) = (e true, x true))
    (hw : ∀ i, Leads (SolvedChain.point p d) (e i, x i) (w i) (e (!i), x (!i)))
    (h₁ : HasNetSign U (Finset.univ.val.map fun a : Bool =>
        ((q false).labelled r (z false)).map fun s => ringJoint ⟨a, s⟩)
      (Finset.univ.val.map fun b : Bool =>
        ((t (e false)).labelled r' (τ (e false) (x false))).map (Prod.mk b)) s₁)
    (h₂ : HasNetSign U
      (wordLeft (fun c => (p c.1).labelled r c.2) (SolvedChain.point p d) O P wordLabel w)
      (wordRight (fun b => (t b.1).labelled r' (τ b.1 b.2)) (SolvedChain.point p d) P wordLabel w)
      s₂)
    (h₃ : HasNetSign U
      (wordLeft (fun c => (p c.1).labelled r c.2) (SolvedChain.point p d) O' P' wordLabel
        fun _ => w true ++ w false)
      (wordRight (fun b => (t b.1).labelled r' (τ b.1 b.2)) (SolvedChain.point p d) P' wordLabel
        fun _ => w true ++ w false) s₃) : s₁ = s₃ := by
  obtain ⟨he, he', ht', T', hT', hI⟩ := NetPiece.exists_forall_isAt (ϑ := ϑ) hT A c
  let letter : (Σ k, (p k).solutions) ⊕ Bool → LabelledHalf ϑ N ℤˣ (𝓡 3) :=
    Sum.elim (fun c => (p c.1).labelled r c.2) fun i => (q i).labelled r (z i)
  let point : (Σ k, (p k).solutions) ⊕ Bool → ℤˣ → D × K :=
    Sum.elim (SolvedChain.point p d) fun i _ => (e i, x i)
  let tube : D × K → LabelledHalf ϑ N ℤˣ (𝓡 3) := fun b => (t b.1).labelled r' (τ b.1 b.2)
  have h1 : ∀ k, ((letter k).map fun s => (point k s, -s)).IsAt
      (fun l y => ((l.2 : ℤ) : ℝ) • A l.1.1 y) (fun l => c l.1.1) (fun l => T' (l.1.1, l.2)) V := by
    rintro (k | i)
    · have h := (hI (p k.1) r (fun s => -s) (d k.1) _ k.2).1 (hp k.1) (hpe k.1)
      exact ⟨h.bijective, h.exists_isRegular⟩
    · have h := (hI (q i) r (fun s => -s) (fun _ => e i) _ (z i)).1 (hq i) (hqe i)
      exact ⟨h.bijective, h.exists_isRegular⟩
  have h2 : ∀ b, ((tube b).map fun s => (b, s)).IsAt
      (fun l y => -(((l.2 : ℤ) : ℝ) • A l.1.1 y)) (fun l => c l.1.1)
        (fun l => (T' (l.1.1, l.2)).reverse (he' (l.1.1, l.2))) V := fun b =>
    have h := (hI (t b.1) r' (fun s => s) (fun _ => b.1) _ (τ b.1 b.2)).2 (ht b.1) (hte b.1)
    ⟨h.bijective, h.exists_isRegular⟩
  have h3 := mul_eq_mul_self_of_isPair hf hft (fun l : (D × K) × ℤˣ => hT' (l.1.1, l.2))
    (letter := letter) (tube := tube) (point := point)
    (Sum.rec (fun _ => Multiset.map_id _) fun _ => Multiset.map_id _) (fun _ => Multiset.map_id _)
    h1 h2 hU (a := .inr) (w := fun i => (w i).map .inl) rfl hO hO' hP hP'
    (fun i => (isWalk_map _).2 (hw i)) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) ?_ ?_ ?_
  · rw [← Units.val_mul, Int.units_mul_self, Units.val_one] at h3
    exact Int.eq_of_mul_eq_one h3
  · refine HasNetSign.of_map (u := fun l : ((D × K) × ℤˣ) × Unit × ℕ => (l.2.2 == 0, l.1.2))
      ((iff_of_eq (congrArg₂ (fun m n => HasNetSign U m n s₁) ?_ ?_)).2 h₁)
    · let g : Bool → ℤˣ → Bool × ℤˣ := fun a s =>
        ((if cond a (-s) s = 1 then 0 else 1 : ℕ) == 0, -s)
      have h4 : g = fun a s => ringJoint ⟨a, s⟩ := by decide
      rw [wordLeft, Fintype.sum_unique]
      refine Eq.trans ?_ (congrArg (fun g : Bool → ℤˣ → Bool × ℤˣ =>
        Finset.univ.val.map fun a => ((q false).labelled r (z false)).map (g a)) h4)
      rfl
    · rw [wordRight, Fintype.sum_unique]
      rfl
  · rw [wordLeft_map, wordRight_map]
    exact h₂
  · simp only [← List.map_append]
    rw [wordLeft_map, wordRight_map]
    exact h₃

end FurtherProofs.PropertyP
