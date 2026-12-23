/-
The numbers of solutions on rings with two necks of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.WordMatrix

/-!
# Rings with two necks

A twisted space contains two disjoint necks around a surface of genus two.  Eight copies of the
surface lie in one of the necks and none in the other one.  The terms on the slices between the
copies change at every copy.  So the chains of solutions lead back to the same critical point in
both necks, and each critical point contributes a square to the number of solutions, up to the sign
of the solution on the rest.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_ringSigns`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold Filter
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Sum

open Finset Function

variable {M : ℤˣ → ℤˣ → Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ}

/-- Eight letters at which the sign of the term changes lead back to the same critical point. -/
private theorem turned_pow_two_apply
    (hM : ∀ σ σ' p q, M σ σ' p q ≠ 0 → p 1 = p 0 ∧ q = nextSigns σ σ' p)
    (p q : Fin 3 → ℤˣ) : ((M 1 (-1) * M (-1) 1 * M 1 (-1) * M (-1) 1) ^ 2) p q =
      if p = q ∧ p 1 = p 0 then turnedCycle M (p 0) ^ 2 else 0 := by
  have h1 : ∀ q, p 1 ≠ p 0 → (M 1 (-1) * M (-1) 1 * M 1 (-1) * M (-1) 1) p q = 0 := fun q hp => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
    exact sum_eq_zero fun r _ => by rw [not_ne_iff.1 fun h => hp (hM _ _ _ r h).1, zero_mul]
  by_cases hp : p 1 = p 0
  · have h2 := turned_pow_mul_apply (M' := 1) (q := q) hM (fun h => (h hp).elim) 2
    rw [mul_one] at h2
    rw [h2, Matrix.one_apply]
    split_ifs <;> simp_all
  · have h2 := turned_pow_mul_apply hM (h1 q) 1
    rw [pow_one, ← pow_two] at h2
    rw [h2, h1 q hp, mul_zero, if_neg fun h => hp h.2]

/-- The sum over a ring with eight letters in one of the two necks is not zero, if the rest has the
same sign for all critical points. -/
private theorem ringSum_ne_zero (hM : ∀ σ σ' p q, M σ σ' p q ≠ 0 → p 1 = p 0 ∧ q = nextSigns σ σ' p)
    (h0 : ∀ s, turnedCycle M s ≠ 0) {S : Type*} {s : Finset S} {ζ : S → ℤˣ}
    {l r : Bool → S → Fin 3 → ℤˣ} {x : S} (hx : x ∈ s) (hlx : ∀ a, l a x = r a x)
    (hx' : l false x 1 = l false x 0)
    (hζ : ∀ v ∈ s, (∀ a, l a v = r a v) → l false v 1 = l false v 0 → ζ v = ζ x) :
    ∑ v ∈ s, (ζ v : ℤ) * (((M 1 (-1) * M (-1) 1 * M 1 (-1) * M (-1) 1) ^ 2)
      (l false v) (r false v) * (1 : Matrix _ _ ℤ) (l true v) (r true v)) ≠ 0 := by
  have h1 : ∀ v ∈ s, (ζ v : ℤ) * (((M 1 (-1) * M (-1) 1 * M 1 (-1) * M (-1) 1) ^ 2)
      (l false v) (r false v) * (1 : Matrix _ _ ℤ) (l true v) (r true v)) =
      ζ x * if (∀ a, l a v = r a v) ∧ l false v 1 = l false v 0 then
        turnedCycle M (l false v 0) ^ 2 else 0 := fun v hv => by
    rw [turned_pow_two_apply hM, Matrix.one_apply, ite_zero_mul_ite_zero, mul_one]
    by_cases h2 : (∀ a, l a v = r a v) ∧ l false v 1 = l false v 0
    · rw [if_pos h2, if_pos ⟨⟨h2.1 _, h2.2⟩, h2.1 _⟩, hζ v hv h2.1 h2.2]
    · rw [if_neg h2, if_neg fun h => h2 ⟨Bool.forall_bool.2 ⟨h.1.1, h.2⟩, h.1.2⟩, mul_zero,
        mul_zero]
  rw [sum_congr rfl h1, ← mul_sum]
  refine mul_ne_zero (Units.ne_zero _) (sum_pos' (fun v _ => ?_) ⟨x, hx, ?_⟩).ne'
  · split_ifs
    · exact sq_nonneg _
    · rfl
  · rw [if_pos ⟨hlx, hx'⟩]
    exact pow_two_pos_of_ne_zero (h0 _)

end Sum

variable {X : TwistedSpace} {M : SurfaceNeck} {e : Bool → M.piece → X.toPiece}

/-- The places of the insertions, if one of two necks contains none. -/
private theorem allPlaces_eq (he : ∀ a, Piece.IsPart (e a)) {n : Bool → ℕ} (hn : n true = 0) :
    M.allPlaces he n = M.places (he false) (n false) := by
  have h : ∀ l : List Bool, l.Nodup → (l.flatMap fun a => M.places (he a) (n a)) =
      if false ∈ l then M.places (he false) (n false) else [] := fun l hl => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, ih hl.2]
      cases a with
      | false => simp [hl.1]
      | true => simp [hn, SurfaceNeck.places, Slab.places]
  exact (h _ (Finset.nodup_toList _)).trans (if_pos (by simp))

variable {ϑ N Y : Type} {E : Y → Type} [Fintype ϑ] [∀ y, Fintype (E y)] [∀ y, DecidableEq (E y)]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N] [MeasurableSpace N]
  [BorelSpace N] {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {M : SurfaceNeck} {Φ : ℝ × N → M.piece}
  {η : ∀ y, E y ≃ Bool × ℤˣ} {o : ∀ y, NetPiece ϑ N (E y) (Fin 3 → ℤˣ)} {X : Y → TwistedSpace}
  {e : ∀ y, Bool → M.piece → (X y).toPiece} {g : ∀ y, (o y).half.toPiece → (X y).toPiece}
  {ε : Y → ℤˣ} {p : ℤˣ × ℤˣ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)}
  {t : ℤˣ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)} {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)}
  {d : Y → Bool × ℤˣ → ℤˣ} {V : Set N} {r r' : ℝ≥0} {δ : ℝ} {σ : ∀ k, (p k).solutions → ℤ}
  {ht : IsTwist f.toFun pairTwist} {U : Ultrafilter ℝ}

open LabelledHalf in
open scoped Classical in
/-- **The numbers of solutions on rings**: if a rest with two necks has solutions with the same even
critical point at both ends of each neck, and all of them have the same sign, then the number for
eight copies of the surface in one neck is not zero. -/
theorem SurfaceNeck.IsCylinder.exists_ringSigns (hM : M.IsCylinder Φ f.toFun)
    (ho : ∀ y, (o y).IsRest f.toFun (fun _ => A) (fun _ => c) (η y) Φ (e y) (g y) (ε y))
    (hp : ∀ k, (p k).IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1])
    (hq : ∀ b, (t b).IsTube f.toFun A c [])
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (hT : ∀ b, (T b).term.IsLoopSum ht V)
    (hor : ∀ y, (o y).IsRegular r (fun e => (η y e).2) (fun e => T (d y (η y e))) V
      (∑ e, G (η y e).2 - (o y).half.degree δ))
    (hpr : ∀ k, (p k).IsRegular r (fun s => -s) (fun s => T (letterColour k s)) V
      (∑ s, G (-s) - (p k).half.degree δ))
    (hqr : ∀ b, (t b).IsRegular r' (fun s => -s) (fun _ => T b) V
      (-∑ s, G s - (t b).half.degree (-δ)))
    (τ : ∀ b, (Fin 3 → ℤˣ) ≃ (t b).solutions) (hτ : ∀ b x, (t b).point (τ b x) = fun _ => x)
    (hU : (U : Filter ℝ) ≤ atTop)
    (hpp : ∀ k v, (p k).point v 1 1 = (p k).point v 1 0 ∧
      (p k).point v (-1) = nextSigns k.1 k.2 ((p k).point v 1))
    (hσ : ∀ s, (p (s, -s)).HasSigns (σ (s, -s)))
    (hσ' : ∀ s x, x 1 = x 0 → ∑ v with (p (s, -s)).point v 1 = x, σ (s, -s) v ≠ 0) :
    ∃ (δ' : ∀ k, (p k).solutions → ℤˣ) (ζ : ∀ y, (o y).solutions → ℤˣ),
      (∀ y v (w : Bool → List (Σ k, (p k).solutions)),
        (∀ a, Leads (SolvedChain.point p letterColour)
          (d y (a, 1), (o y).point v ((η y).symm (a, 1))) (w a)
          (d y (a, -1), (o y).point v ((η y).symm (a, -1)))) →
        (∀ a, (w a).countP (fun k => k.1.1 = k.1.2) ≠ 1) →
        HasNetSign U (wordLeft (fun k => (p k.1).labelled r k.2) (SolvedChain.point p letterColour)
            (((o y).labelled r v).map (η y)) (fun a => (d y a, (o y).point v ((η y).symm a)))
              wordLabel w)
          (wordRight (fun b => (t b.1).labelled r' (τ b.1 b.2)) (SolvedChain.point p letterColour)
            (fun a => (d y a, (o y).point v ((η y).symm a))) wordLabel w)
          (ζ y v * ∏ a, ((w a).map fun k => δ' k.1 k.2).prod : ℤˣ)) ∧
      ∀ y, (∀ k, d y k = 1) → (o y).places = [] → ∀ {s : Set (o y).solutions},
        (∀ v, v ∈ s ↔ HasTrivialEnds (o y).half.toPiece.frame pairTwist (o y).half.time
            ((o y).value v).1 ∧
          (∀ a, (o y).point v ((η y).symm (a, 1)) = (o y).point v ((η y).symm (a, -1))) ∧
          (o y).point v ((η y).symm (false, 1)) 1 = (o y).point v ((η y).symm (false, 1)) 0) →
        s.Nonempty → (∀ v ∈ s, ∀ v' ∈ s, ζ y v = ζ y v') →
        number (X y) (M.places ((ho y).isPart false) 8) ≠ 0 := by
  obtain ⟨δ', ζ, Q, hQ, hQ0, hs, hn⟩ := hM.exists_wordMatrices ho hp hq hδ G hT hor hpr hqr τ hτ hU
    hpp hσ hσ'
  refine ⟨δ', ζ, hs, fun y hd hol s hv => ?_⟩
  rintro ⟨x, hx⟩ hζ
  obtain ⟨hx0, hx1, hx2⟩ := (hv x).1 hx
  obtain ⟨b, hb, hn⟩ := hn y
  let w : Bool → List (ℤˣ × ℤˣ) := fun a =>
    cond a [] [(1, -1), (-1, 1), (1, -1), (-1, 1), (1, -1), (-1, 1), (1, -1), (-1, 1)]
  have h1 := hn w (by rintro (_ | _) <;> simp [w, IsWalk, hd]) (by rintro (_ | _) <;> simp [w])
    [] [] (by rw [hol]; exact .nil) .nil .nil (by simp)
  rw [List.append_nil, allPlaces_eq _ rfl] at h1
  refine ne_of_eq_of_ne h1 (mul_ne_zero (Units.ne_zero (ε y)) (mul_ne_zero
    (Nat.cast_ne_zero.2 hb) ?_))
  convert ringSum_ne_zero (s := {v | HasTrivialEnds (o y).half.toPiece.frame pairTwist
    (o y).half.time ((o y).value v).1}) (ζ := ζ y)
    (l := fun a v => (o y).point v ((η y).symm (a, 1)))
    (r := fun a v => (o y).point v ((η y).symm (a, -1))) hQ (fun s => (hQ0 s).1)
    ((Finset.mem_filter_univ _).2 hx0) hx1 hx2 fun v h2 h3 h4 =>
      hζ v ((hv v).2 ⟨(Finset.mem_filter.1 h2).2, h3, h4⟩) x hx using 3 with v
  rw [Fintype.prod_bool, mul_comm]
  simp [w, pow_two, Matrix.mul_assoc]

end FurtherProofs.PropertyP
