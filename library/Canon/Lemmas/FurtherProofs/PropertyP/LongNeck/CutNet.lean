/-
Closed nets which are cut at base points in their necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MixedLabels
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordBlock

/-!
# Cutting a net

If the words in the necks of a net pass a base point, then the net is cut there into blocks.

## Main definitions

* `FurtherProofs.PropertyP.MixedPiece.block`: a half with words between its ends and the base
  points.
* `FurtherProofs.PropertyP.MixedPiece.IsCut`: the words lead to the base points.

## Main results

* `FurtherProofs.PropertyP.HasWordSigns.hasNetSign`: the sign of a net is that of its blocks.
* `FurtherProofs.PropertyP.MixedPiece.exists_forall_isAt_block`: the data at the ends of blocks.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

open MarkedHalf WordBlock

namespace MarkedHalf

variable {ϑ I ι E' H' : Type} {N : I → Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

theorem inNeck_append {i : I} {z : ℤ} {w w' : List (MarkedHalf ϑ (fun _ : ℤˣ => N i) J)} :
    inNeck i z (w ++ w') = inNeck i z w + inNeck i (z + 2 * w.length) w' := by
  induction w generalizing z with
  | nil => simp [inNeck]
  | cons q w ih =>
    rw [List.cons_append, inNeck_cons, inNeck_cons, ih, Multiset.cons_add, List.length_cons,
      Nat.cast_succ, mul_add, mul_one, add_assoc z, add_comm (2 : ℤ)]

/-- Halves with other labels. -/
theorem map_atEnds {E : Type} {ρ : ι → I} {σ : ι → ℤ} {κ : E → ι} {P P' : E → ℤ}
    {p : MarkedHalf ϑ (fun e => N (ρ (κ e))) J} (h : ∀ e, P e + σ (κ e) = P' e) :
    map (N' := fun x : I × ℤ => N x.1) (fun x : ι × ℤ => (ρ x.1, x.2 + σ x.1))
      (atEnds (N := fun i => N (ρ i)) κ P p) = atEnds (fun e => ρ (κ e)) P' p := by
  obtain rfl : (fun e => P e + σ (κ e)) = P' := funext h
  rfl

/-- Halves in a neck with other labels. -/
theorem map_inNeck {ρ : ι → I} {σ : ι → ℤ} {i : ι} {z : ℤ}
    {w : List (MarkedHalf ϑ (fun _ : ℤˣ => N (ρ i)) J)} :
    (inNeck (N := fun i => N (ρ i)) i z w).map (map (N' := fun x : I × ℤ => N x.1)
      fun x : ι × ℤ => (ρ x.1, x.2 + σ x.1)) = inNeck (ρ i) (z + σ i) w := by
  induction w generalizing z with
  | nil => rfl
  | cons q w ih =>
    rw [inNeck_cons, inNeck_cons, Multiset.map_cons, ih, add_right_comm]
    exact congrArg (· ::ₘ _) (map_atEnds fun s => add_right_comm _ _ _)

end MarkedHalf

/-- The points before the letters of a word and after it. -/
theorem IsWalk.cons_map_eq {Q C : Type*} {start stop : C → Q} {p q : Q} {w : List C}
    (h : IsWalk start stop p w q) : p :: w.map stop = w.map start ++ [q] := by
  induction w generalizing p with
  | nil => exact congrArg (fun q => [q]) h
  | cons c w ih =>
    obtain ⟨rfl, h⟩ := h
    rw [List.map_cons, List.map_cons, List.cons_append, ih h]

section Block

variable {ϑ K I E : Type} [Fintype ϑ] {N : I → Type} [Fintype E] (κ : E → I × ℤˣ)
  (p : MixedPiece ϑ (fun e => N (κ e).1) K) (a t : ∀ i, NetPiece ϑ (N i) ℤˣ K)
  (τ : ∀ i, K ≃ (t i).solutions) (s : ℝ≥0) (k₀ : K) (x : p.solutions)
  (u : ∀ e, List (a (κ e).1).solutions)

/-- The half `p` with the solution `x`, and words `u e` between its ends and the base points. -/
def MixedPiece.block : WordBlock ϑ (fun e => N (κ e).1) (𝓡 3) where
  half := p.marked s x
  letters e := (u e).map fun c => (a _).marked s c
  tubes e := (u e).map fun c => (t _).marked s (τ _ ((a _).point c (κ e).2))

/-- The words `u e` lead from the ends of the half to the base point `k₀`, or back. -/
def MixedPiece.IsCut : Prop :=
  ∀ e, IsWalk (fun c => (a (κ e).1).point c 1) (fun c => (a (κ e).1).point c (-1))
    (if (κ e).2 = 1 then p.point x e else k₀) (u e) (if (κ e).2 = 1 then k₀ else p.point x e)

theorem MixedPiece.isLabelled_block : (p.block κ a t τ s x u).IsLabelled where
  length_eq e := by simp [block]
  half := Multiset.map_id _
  letters e q hq := by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hq
    exact Multiset.map_id _
  tubes e q hq := by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hq
    exact Multiset.map_id _

end Block

section Net

variable {ϑ K I ι R : Type} {N : I → Type} {E : R → Type} {ρ : ι → I} {η : (Σ r, E r) ≃ ι × ℤˣ}
  {p : ∀ r, MixedPiece ϑ (fun e : E r => N (ρ (η ⟨r, e⟩).1)) K}
  {a t : ∀ i, NetPiece ϑ (N i) ℤˣ K} {τ : ∀ i, K ≃ (t i).solutions} {s : ℝ≥0} {k₀ : K}
  {y : ∀ r, (p r).solutions} {w : ∀ j : ι × ℤˣ, List (a (ρ j.1)).solutions}

/-- The words of a net which is cut. -/
theorem isWalk_of_isCut
    (h : ∀ r, (p r).IsCut (endPlace ρ η r) a k₀ (y r) fun e => w (η ⟨r, e⟩)) (j : ι × ℤˣ) :
    IsWalk (fun c => (a (ρ j.1)).point c 1) (fun c => (a (ρ j.1)).point c (-1))
      (if j.2 = 1 then (p _).point (y (η.symm j).1) (η.symm j).2 else k₀) (w j)
      (if j.2 = 1 then k₀ else (p _).point (y (η.symm j).1) (η.symm j).2) := by
  have h1 : ∀ j', j' = j → IsWalk (fun c => (a (ρ j'.1)).point c 1)
      (fun c => (a (ρ j'.1)).point c (-1))
      (if j'.2 = 1 then (p _).point (y (η.symm j).1) (η.symm j).2 else k₀) (w j')
      (if j'.2 = 1 then k₀ else (p _).point (y (η.symm j).1) (η.symm j).2) →
    IsWalk (fun c => (a (ρ j.1)).point c 1) (fun c => (a (ρ j.1)).point c (-1))
      (if j.2 = 1 then (p _).point (y (η.symm j).1) (η.symm j).2 else k₀) (w j)
      (if j.2 = 1 then k₀ else (p _).point (y (η.symm j).1) (η.symm j).2) := by
    rintro _ rfl h
    exact h
  exact h1 _ (η.apply_symm_apply j) (h _ _)

variable [Fintype ϑ] [Fintype ι] [Fintype R] [∀ r, Fintype (E r)]

private theorem map_sum' {α β κ : Type*} [Fintype κ] (f : α → β) (m : κ → Multiset α) :
    (∑ k, m k).map f = ∑ k, (m k).map f :=
  map_sum (Multiset.mapAddMonoidHom f) m _

variable (p a t τ s y w) in
/-- The halves and the letters of a net are those of its blocks. -/
theorem map_wordLeft : (wordLeft η p (fun i => a (ρ i)) s y fun i => w (i, 1) ++ w (i, -1)).map
    (map (N' := fun x : I × ℤ => N x.1) fun x : ι × ℤ =>
      (ρ x.1, x.2 + -(2 * (w (x.1, 1)).length))) =
      ∑ r, ((p r).block (endPlace ρ η r) a t τ s (y r) fun e => w (η ⟨r, e⟩)).left
        (endPlace ρ η r) := by
  have h0 : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [WordBlock.left, ← Multiset.singleton_add, Finset.sum_add_distrib]
  rw [wordLeft, Multiset.map_add, map_sum', map_sum']
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_) ?_
  · rw [Multiset.map_singleton]
    refine congrArg (fun q => ({q} : Multiset _)) (map_atEnds
      (σ := fun i => -(2 * ((w (i, 1)).length : ℤ))) fun e => ?_)
    have h1 : ∀ {j : ι × ℤˣ} {σ : ℤˣ}, j.2 = σ → (w j).length = (w (j.1, σ)).length := by
      rintro j _ rfl
      rfl
    rcases Int.units_eq_one_or (η ⟨r, e⟩).2 with h2 | h2
    · simp [MixedPiece.block, h2, h1 h2]
    · simp [MixedPiece.block, h2, h0, h1 h2]
      ring
  · let F (j : ι × ℤˣ) : Multiset (MarkedHalf ϑ (fun x : I × ℤ => N x.1) (𝓡 3)) :=
      inNeck (ρ j.1) (if j.2 = 1 then 1 - 2 * ((w j).length : ℤ) else 1)
        ((w j).map fun c => (a (ρ j.1)).marked s c)
    have h1 : ∀ r e, inNeck (endPlace ρ η r e).1 (if (endPlace ρ η r e).2 = 1 then
        1 - 2 * ((((p r).block (endPlace ρ η r) a t τ s (y r) fun e => w (η ⟨r, e⟩)).letters
          e).length : ℤ) else 1) (((p r).block (endPlace ρ η r) a t τ s (y r) fun e =>
            w (η ⟨r, e⟩)).letters e) = F (η ⟨r, e⟩) := fun r e => by
      simp only [MixedPiece.block, List.length_map]
      rfl
    simp only [h1]
    rw [sum_ends η F]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_append, inNeck_append, Multiset.map_add]
    refine (congrArg₂ (· + ·) (map_inNeck (σ := fun i => -(2 * ((w (i, 1)).length : ℤ))))
      (map_inNeck (σ := fun i => -(2 * ((w (i, 1)).length : ℤ))))).trans
        (congrArg₂ (· + ·) (congrArg (inNeck (ρ i) · _) ?_) (congrArg (inNeck (ρ i) · _) ?_))
    · simp [sub_eq_add_neg]
    · simp [h0]

/-- The tubes of a net are those of its blocks and the tubes at the base points. -/
theorem map_wordRight (h : ∀ r, (p r).IsCut (endPlace ρ η r) a k₀ (y r) fun e => w (η ⟨r, e⟩)) :
    (wordRight η p (fun i => a (ρ i)) (fun i => t (ρ i)) (fun i => τ (ρ i)) s y
      fun i => w (i, 1) ++ w (i, -1)).map (map (N' := fun x : I × ℤ => N x.1) fun x : ι × ℤ =>
        (ρ x.1, x.2 + -(2 * (w (x.1, 1)).length))) =
      ∑ r, ((p r).block (endPlace ρ η r) a t τ s (y r) fun e => w (η ⟨r, e⟩)).right
        (endPlace ρ η r) +
      ∑ i, inNeck (ρ i) 0 [(t (ρ i)).marked s (τ (ρ i) k₀)] := by
  have h0 : (-1 : ℤˣ) ≠ 1 := by decide
  let F (j : ι × ℤˣ) : Multiset (MarkedHalf ϑ (fun x : I × ℤ => N x.1) (𝓡 3)) :=
    inNeck (ρ j.1) (if j.2 = 1 then -(2 * ((w j).length : ℤ)) else 2)
      ((w j).map fun c => (t (ρ j.1)).marked s (τ (ρ j.1) ((a (ρ j.1)).point c j.2)))
  have h1 : ∀ r e, inNeck (endPlace ρ η r e).1 (if (endPlace ρ η r e).2 = 1 then
      -(2 * ((((p r).block (endPlace ρ η r) a t τ s (y r) fun e => w (η ⟨r, e⟩)).tubes
        e).length : ℤ)) else 2) (((p r).block (endPlace ρ η r) a t τ s (y r) fun e =>
          w (η ⟨r, e⟩)).tubes e) = F (η ⟨r, e⟩) := fun r e => by
    simp only [MixedPiece.block, List.length_map]
    rfl
  simp only [WordBlock.right, h1]
  rw [sum_ends η F, wordRight, map_sum', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := isWalk_of_isCut h (i, 1)
  simp only [if_true] at h2
  rw [List.map_append, ← List.cons_append, h2.cons_map_eq, List.map_append, List.map_append,
    inNeck_append, inNeck_append, Multiset.map_add, Multiset.map_add]
  have h3 {z z' : ℤ} {L L' : List (MarkedHalf ϑ (fun _ : ℤˣ => N (ρ i)) (𝓡 3))}
      (hz : z + -(2 * ((w (i, 1)).length : ℤ)) = z') (hL : L = L') :
      (inNeck (N := fun i => N (ρ i)) i z L).map (map (N' := fun x : I × ℤ => N x.1)
        fun x : ι × ℤ => (ρ x.1, x.2 + -(2 * ((w (x.1, 1)).length : ℤ)))) = inNeck (ρ i) z' L' :=
    (map_inNeck (σ := fun i => -(2 * ((w (i, 1)).length : ℤ)))).trans (hz ▸ hL ▸ rfl)
  refine Eq.trans ?_ (add_right_comm (F (i, 1)) _ (F (i, -1)))
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (h3 ?_ ?_) (h3 ?_ rfl)) (h3 ?_ ?_)
  · simp
  · simp
  · simp
  · simp [h0]
    ring
  · simp

/-- **The sign of a net which is cut** is the sign of the net of its blocks. -/
theorem HasWordSigns.hasNetSign {U : Ultrafilter ℝ}
    {S : (∀ r, (p r).solutions) → (∀ i, List (a (ρ i)).solutions) → ℤ}
    (hS : HasWordSigns η p (fun i => a (ρ i)) (fun i => t (ρ i)) (fun i => τ (ρ i)) s U S)
    (hρ : Injective ρ)
    (h : ∀ r, (p r).IsCut (endPlace ρ η r) a k₀ (y r) fun e => w (η ⟨r, e⟩)) :
    (S y (fun i => w (i, 1) ++ w (i, -1)) = 1 ∨ S y (fun i => w (i, 1) ++ w (i, -1)) = -1) ∧
    HasNetSign U (∑ r, ((p r).block (endPlace ρ η r) a t τ s (y r) fun e => w (η ⟨r, e⟩)).left
        (endPlace ρ η r))
      (∑ r, ((p r).block (endPlace ρ η r) a t τ s (y r) fun e => w (η ⟨r, e⟩)).right
        (endPlace ρ η r) + ∑ i, inNeck (ρ i) 0 [(t (ρ i)).marked s (τ (ρ i) k₀)])
      (S y fun i => w (i, 1) ++ w (i, -1)) := by
  have h0 : (-1 : ℤˣ) ≠ 1 := by decide
  obtain ⟨h1, h2⟩ := hS y (fun i => w (i, 1) ++ w (i, -1)) fun i => by
    have h1 := isWalk_of_isCut h (i, 1)
    have h2 := isWalk_of_isCut h (i, -1)
    simp only [if_true, h0, if_false] at h1 h2
    exact h1.append h2
  refine ⟨h1, ?_⟩
  rw [← map_wordLeft, ← map_wordRight h, hasNetSign_map_iff (N' := fun x : I × ℤ => N x.1)]
  · exact h2
  · rintro ⟨i, z⟩ ⟨i', z'⟩ hi
    obtain rfl := hρ (congrArg Prod.fst hi)
    exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd hi))

end Net

section Data

variable {ϑ K I : Type} [Fintype ϑ] {N : I → Type} [∀ i, TopologicalSpace (N i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N i)] [∀ i, IsManifold (𝓡 3) ∞ (N i)]
  [∀ i, MeasurableSpace (N i)] [∀ i, BorelSpace (N i)] [∀ i, MulAction (Fin 2 → ℤˣ) (N i)]
  [∀ i, CompactSpace (N i)] [∀ i, T2Space (N i)]
  {f : ∀ i, Fin 3 → (y : N i) → TangentSpace (𝓡 3) y}
  {hf : ∀ i, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f i) univ}
  {ht : ∀ i, IsTwist (f i) pairTwist} {T : ∀ i, NeckTerm (hf i) K} {V : ∀ i, Set (N i)}
  {A : ∀ i, N i → Matrix (Fin 4) (Fin 4) ℝ} {c : ∀ i, N i → ℍ[ℝ]}
  {a t : ∀ i, NetPiece ϑ (N i) ℤˣ K} {s : ℝ≥0} {u u' : I → ℝ}

/-- **The data at the ends of blocks.** -/
theorem MixedPiece.exists_forall_isAt_block (hT : ∀ i, (T i).term.IsLoopSum (ht i) (V i))
    (ha : ∀ i, (a i).IsRegular s (fun σ => -σ) (fun _ => T i) (V i) (u i))
    (hae : ∀ i, (a i).HasEnds (f i) (fun σ => -σ) (fun _ => A i) fun _ => c i)
    (hq : ∀ i, (t i).IsRegular s (fun σ => -σ) (fun _ => T i) (V i) (u' i))
    (hqe : ∀ i, (t i).HasEnds (f i) (fun σ => -σ) (fun _ => A i) fun _ => c i)
    (τ : ∀ i, K ≃ (t i).solutions) :
    ∃ (hf' : ∀ k : I × ℤˣ, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i y => ((k.2 : ℤ) : ℝ) • f k.1 i y) univ)
      (hf₁ : ∀ k : I × ℤˣ, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i y => -(((k.2 : ℤ) : ℝ) • f k.1 i y)) univ)
      (ht' : ∀ k : I × ℤˣ, IsTwist (fun i y => ((k.2 : ℤ) : ℝ) • f k.1 i y) pairTwist)
      (T' : ∀ k, SliceTerm (hf' k) pairTwist), (∀ k, (T' k).IsLoopSum (ht' k) (V k.1)) ∧
      (∀ i k, (MarkedHalf.map (N' := fun k : I × ℤˣ => N k.1) (fun σ => (i, σ))
        ((t i).marked s (τ i k))).IsAt (fun k y => -(((k.2 : ℤ) : ℝ) • A k.1 y))
          (fun k => c k.1) (fun k => (T' k).reverse (hf₁ k)) fun k => V k.1) ∧
      ∀ {E : Type} [Fintype E] {κ : E → I × ℤˣ} {p : MixedPiece ϑ (fun e => N (κ e).1) K} {u : ℝ},
        p.IsRegular s (fun e => (κ e).2) (fun e => T (κ e).1) (fun e => V (κ e).1) u →
        p.HasEnds (fun e => f (κ e).1) (fun e => (κ e).2) (fun e => A (κ e).1)
          (fun e => c (κ e).1) → ∀ x w, (p.block κ a t τ s x w).IsAt (κ := κ)
            (fun k i y => ((k.2 : ℤ) : ℝ) • f k.1 i y) hf₁ (fun k y => ((k.2 : ℤ) : ℝ) • A k.1 y)
              (fun k => c k.1) T' fun k => V k.1 := by
  obtain ⟨hf', hf₁, ht', T', hT', hI⟩ := exists_forall_isAt (ϑ := ϑ) hT A c
  have h1 : ∀ i v, (MarkedHalf.map (N' := fun k : I × ℤˣ => N k.1) (fun σ => (i, σ))
      ((t i).marked s v)).IsAt (fun k y => -(((k.2 : ℤ) : ℝ) • A k.1 y)) (fun k => c k.1)
        (fun k => (T' k).reverse (hf₁ k)) fun k => V k.1 := fun i v =>
    (hI (fun σ => (i, σ)) (t i) s _ v).2 (hq i) (hqe i).mixed
  refine ⟨hf', hf₁, ht', T', hT', fun i k => h1 i _, fun {E} _ κ p u hp hpe x w =>
    ⟨(hI κ p s u x).1 hp hpe, fun e q hq => ?_, fun e q hq => ?_⟩⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hq
    exact (hI (fun σ => ((κ e).1, -σ)) (a (κ e).1) s _ v).1 (ha _) (hae _).mixed
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hq
    exact h1 _ _

end Data

end FurtherProofs.PropertyP
