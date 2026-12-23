/-
The effect of four further insertions in a neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.WordMatrix

/-!
# Four further insertions in a neck of genus two

A twisted space contains a neck around a surface of genus two with several parallel copies of the
surface.  The term on the slices between them is one of two terms.  For each pair of these terms
there are solutions on a tube with one copy of the surface, and for different terms their signed
numbers are known and not zero.  Then four further copies of the surface multiply the number of
solutions on the space by the product of four of these numbers, up to a sign.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_letterMatrices`
* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_eq_mul`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold Filter
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Words

/-- The word of four letters at which the sign of the term changes. -/
private abbrev fourTurns : List (ℤˣ × ℤˣ) := [(1, -1), (-1, 1), (1, -1), (-1, 1)]

private theorem isWalk_replicate (i : ℕ) :
    IsWalk Prod.fst Prod.snd (1 : ℤˣ) (List.replicate i ((1, 1) : ℤˣ × ℤˣ)) 1 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ⟨rfl, ih⟩

private theorem isWalk_fourTurns (k : ℕ) :
    IsWalk Prod.fst Prod.snd (1 : ℤˣ) (List.replicate k fourTurns).flatten 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨rfl, rfl, rfl, rfl, ih⟩

private theorem countP_fourTurns (k : ℕ) :
    (List.replicate k fourTurns).flatten.countP (fun k => k.1 = k.2) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih]
    decide

private theorem length_fourTurns (k : ℕ) : (List.replicate k fourTurns).flatten.length = 4 * k := by
  simp [mul_comm]

private theorem prod_fourTurns {R : Type*} [Monoid R] (M : ℤˣ × ℤˣ → R) (k : ℕ) :
    ((List.replicate k fourTurns).flatten.map M).prod =
      (M (1, -1) * M (-1, 1) * M (1, -1) * M (-1, 1)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih, pow_succ']
    simp [mul_assoc]

end Words

variable {ϑ N Y Λ : Type} [Fintype ϑ] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N]
  [CompactSpace N] [T2Space N] [Nonempty N] [MeasurableSpace N] [BorelSpace N]
  {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c : N → ℍ[ℝ]} {M : SurfaceNeck} {Φ : ℝ × N → M.piece}
  {p : ℤˣ × ℤˣ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)} {t : ℤˣ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)}
  {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)} {V : Set N} {r r' : ℝ≥0} {δ : ℝ}
  {η : ∀ k, (p k).solutions → ℤ} {ht : IsTwist f.toFun pairTwist}

section

variable {X : Y → TwistedSpace} {k : ∀ y, M.piece → (X y).toPiece}
  {o : Y → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)} {g : ∀ y, (o y).half.toPiece → (X y).toPiece} {ε : Y → ℤˣ}
  {σ : Y → ℤˣ}

open scoped Classical in
/-- **The matrices of the letters** are the same for all spaces `X y`.  The term at the ends of the
rest of this space is `T 1` and `T (σ y)`. -/
theorem SurfaceNeck.IsCylinder.exists_letterMatrices (hM : M.IsCylinder Φ f.toFun)
    (hk : ∀ y, Piece.IsPart (k y))
    (ho : ∀ y, (o y).IsRest f.toFun (fun _ => A) (fun _ => c) (Equiv.uniqueProd ℤˣ Unit).symm Φ
      (fun _ => k y) (g y) (ε y))
    (hp : ∀ k, (p k).IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1])
    (hq : ∀ b, (t b).IsTube f.toFun A c [])
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (hT : ∀ b, (T b).term.IsLoopSum ht V)
    (hor : ∀ y, (o y).IsRegular r (fun s => s) (fun s => T (if s = 1 then 1 else σ y)) V
      (∑ s, G s - (o y).half.degree δ))
    (hpr : ∀ k, (p k).IsRegular r (fun s => -s) (fun s => T (if s = 1 then k.1 else k.2)) V
      (∑ s, G (-s) - (p k).half.degree δ))
    (hqr : ∀ b, (t b).IsRegular r' (fun s => -s) (fun _ => T b) V
      (-∑ s, G s - (t b).half.degree (-δ)))
    (τ : ∀ b, (Fin 3 → ℤˣ) ≃ (t b).solutions) (hτ : ∀ b x, (t b).point (τ b x) = fun _ => x)
    (hpp : ∀ k v, (p k).point v 1 1 = (p k).point v 1 0 ∧
      (p k).point v (-1) = nextSigns k.1 k.2 ((p k).point v 1))
    (hη : ∀ σ, (p (σ, -σ)).HasSigns (η (σ, -σ)))
    (hη' : ∀ σ x, x 1 = x 0 → ∑ v with (p (σ, -σ)).point v 1 = x, η (σ, -σ) v ≠ 0) :
    ∃ Q : ℤˣ → ℤˣ → Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ,
      (∀ σ σ' x y, Q σ σ' x y ≠ 0 → x 1 = x 0 ∧ y = nextSigns σ σ' x) ∧
      (∀ s, turnedCycle Q s ≠ 0 ∧ |turnedCycle Q s| =
        ∏ σ, ∏ r, |∑ v with (p (σ, -σ)).point v 1 = ![s, s, r], η (σ, -σ) v|) ∧
      ∀ y, ∃ η' : (o y).solutions → ℤ, ∀ l l₁ : List (Place (X y).toPiece),
        List.Forall₂ (Place.IsImage (g y)) (o y).places l₁ →
        List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁ → IsSeparated l →
        (∀ p ∈ l, Disjoint p.zeros (range (k y))) →
        (σ y = 1 → ∀ i m j, i + j ≠ 1 →
          number (X y) (M.places (hk y) (i + 4 * m + j) ++ l) = ∑ v with HasTrivialEnds
            (o y).half.toPiece.frame pairTwist (o y).half.time ((o y).value v).1, η' v *
              (Q 1 1 ^ i * (Q 1 (-1) * Q (-1) 1 * Q 1 (-1) * Q (-1) 1) ^ m * Q 1 1 ^ j)
                ((o y).point v 1) ((o y).point v (-1))) ∧
        (σ y = -1 → ∀ m, number (X y) (M.places (hk y) (1 + 4 * m) ++ l) = ∑ v with HasTrivialEnds
            (o y).half.toPiece.frame pairTwist (o y).half.time ((o y).value v).1, η' v *
              ((Q 1 (-1) * Q (-1) 1 * Q 1 (-1) * Q (-1) 1) ^ m * Q 1 (-1))
                ((o y).point v 1) ((o y).point v (-1))) := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop := ⟨_, Ultrafilter.of_le _⟩
  obtain ⟨-, ζ, Q, hQ, hQc, -, h⟩ := hM.exists_wordMatrices
    (d₀ := fun y a => if a.2 = 1 then 1 else σ y) ho hp hq hδ G hT hor hpr hqr τ hτ hU hpp hη hη'
  refine ⟨Q, hQ, hQc, fun y => ?_⟩
  have hpl : ∀ m, M.allPlaces (fun _ : Unit => hk y) (fun _ => m) = M.places (hk y) m := fun m => by
    simp [SurfaceNeck.allPlaces]
  obtain ⟨b, -, hb⟩ := h y
  refine ⟨fun v => (ε y : ℤ) * ((b : ℤ) * ζ y v), fun l l₁ hl₁ hll₁ hl hlk => ?_⟩
  have key : ∀ w : List (ℤˣ × ℤˣ), IsWalk Prod.fst Prod.snd 1 w (σ y) →
      w.countP (fun k => k.1 = k.2) ≠ 1 → number (X y) (M.places (hk y) w.length ++ l) =
        ∑ v with HasTrivialEnds (o y).half.toPiece.frame pairTwist (o y).half.time
          ((o y).value v).1, (ε y : ℤ) * ((b : ℤ) * ζ y v) *
            (w.map fun k => Q k.1 k.2).prod ((o y).point v 1) ((o y).point v (-1)) :=
    fun w hw hw' => by
      rw [← hpl, hb (fun _ => w) (fun _ => hw) (fun _ => hw') l l₁ hl₁ hll₁ hl
        fun p hp _ => hlk p hp, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Fintype.prod_unique, mul_assoc]
      rfl
  refine ⟨fun hσ i m j hij => ?_, fun hσ m => ?_⟩
  · rw [hσ] at key
    have h2 := key (List.replicate i (1, 1) ++ ((List.replicate m fourTurns).flatten ++
      List.replicate j (1, 1))) ((isWalk_replicate i).append ((isWalk_fourTurns m).append
        (isWalk_replicate j))) (by
          rw [List.countP_append, List.countP_append, countP_fourTurns, List.countP_replicate,
            List.countP_replicate]
          simpa using hij)
    rw [List.length_append, List.length_append, length_fourTurns, List.length_replicate,
      List.length_replicate, List.map_append, List.map_append, List.prod_append, List.prod_append,
      prod_fourTurns fun k => Q k.1 k.2, List.map_replicate, List.map_replicate,
      List.prod_replicate, List.prod_replicate, ← add_assoc, ← mul_assoc] at h2
    exact h2
  · rw [hσ] at key
    have h2 := key ((List.replicate m fourTurns).flatten ++ [(1, -1)])
      ((isWalk_fourTurns m).append ⟨rfl, rfl⟩) (by
        rw [List.countP_append, countP_fourTurns]
        decide)
    rw [List.length_append, length_fourTurns, List.map_append, List.prod_append,
      prod_fourTurns fun k => Q k.1 k.2, List.map_singleton, List.prod_singleton, add_comm] at h2
    exact h2

end

variable {X : TwistedSpace} {k : M.piece → X.toPiece}
  {o : Λ × ℤˣ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)} {g : ∀ y, (o y).half.toPiece → X.toPiece}
  {ε : Λ × ℤˣ → ℤˣ}

/-- **Four further insertions** in a neck of genus two multiply the numbers by a constant, which is
the same for all lists `l` of other surfaces.  The half `o (e, s)` is the rest of the space for the
list `l e`, with the term `T 1` at one end and `T s` at the other one. -/
theorem SurfaceNeck.IsCylinder.exists_eq_mul (hM : M.IsCylinder Φ f.toFun) (hk : Piece.IsPart k)
    (ho : ∀ y, (o y).IsRest f.toFun (fun _ => A) (fun _ => c) (Equiv.uniqueProd ℤˣ Unit).symm Φ
      (fun _ => k) (g y) (ε y))
    (hp : ∀ k, (p k).IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1])
    (hq : ∀ b, (t b).IsTube f.toFun A c [])
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (hT : ∀ b, (T b).term.IsLoopSum ht V)
    (hor : ∀ y, (o y).IsRegular r (fun s => s) (fun s => T (if s = 1 then 1 else y.2)) V
      (∑ s, G s - (o y).half.degree δ))
    (hpr : ∀ k, (p k).IsRegular r (fun s => -s) (fun s => T (if s = 1 then k.1 else k.2)) V
      (∑ s, G (-s) - (p k).half.degree δ))
    (hqr : ∀ b, (t b).IsRegular r' (fun s => -s) (fun _ => T b) V
      (-∑ s, G s - (t b).half.degree (-δ)))
    (τ : ∀ b, (Fin 3 → ℤˣ) ≃ (t b).solutions) (hτ : ∀ b x, (t b).point (τ b x) = fun _ => x)
    (hpp : ∀ k v, (p k).point v 1 1 = (p k).point v 1 0 ∧
      (p k).point v (-1) = nextSigns k.1 k.2 ((p k).point v 1))
    (hη : ∀ σ, (p (σ, -σ)).HasSigns (η (σ, -σ)))
    (hη' : ∀ σ x, x 1 = x 0 → ∑ v with (p (σ, -σ)).point v 1 = x, η (σ, -σ) v ≠ 0)
    {l : Λ → List (Place X.toPiece)} {l₁ : Λ × ℤˣ → List (Place X.toPiece)}
    (hl₁ : ∀ y, List.Forall₂ (Place.IsImage (g y)) (o y).places (l₁ y))
    (hll₁ : ∀ y, List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') (l y.1) (l₁ y))
    (hl : ∀ e, IsSeparated (l e)) (hlk : ∀ e, ∀ p ∈ l e, Disjoint p.zeros (range k)) :
    ∃ c : ℤ, |c| = ∏ σ, ∏ r, |∑ v with (p (σ, -σ)).point v 1 = ![1, 1, r], η (σ, -σ) v| ∧
      ∀ e m, number X (M.places hk (m + 5) ++ l e) = c * number X (M.places hk (m + 1) ++ l e) := by
  obtain ⟨Q, hQ, hQc, h⟩ := hM.exists_letterMatrices (σ := Prod.snd) (fun _ => hk) ho hp hq hδ G hT
    hor hpr hqr τ hτ hpp hη hη'
  refine ⟨turnedCycle Q 1, (hQc 1).2, fun e m => ?_⟩
  obtain ⟨η₁, h1⟩ := h (e, 1)
  obtain ⟨η₂, h2⟩ := h (e, -1)
  exact eq_turnedCycle_mul (n := fun m => number X (M.places hk m ++ l e)) hQ
    ((h1 _ _ (hl₁ _) (hll₁ (e, 1)) (hl e) (hlk e)).1 rfl)
    (fun s => (hQc s).1) ((h2 _ _ (hl₁ _) (hll₁ (e, -1)) (hl e) (hlk e)).2 rfl) m

end FurtherProofs.PropertyP
