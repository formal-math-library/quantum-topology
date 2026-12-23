/-
The numbers of solutions on spaces with necks of genus two, for letters whose numbers are known.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LetterMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LetterWays
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LetterSigns

/-!
# Words of letters in necks of genus two

Twisted spaces contain necks around surfaces of genus two with several parallel copies of the
surface.  The term on the slices between them is one of two terms.  For each pair of these terms
there are solutions on a tube with one copy of the surface, and for different terms their signed
numbers are known and not zero.  Then the numbers of solutions on the spaces are sums of entries of
products of matrices, whose entries lead from one critical point to the next one.

## Main definition

* `FurtherProofs.PropertyP.letterColour`: the terms at the ends of a letter.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_wordMatrices`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold Filter
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Algebra

variable {Z : ℤˣ × ℤˣ → Type} [∀ k, Fintype (Z k)] {point : ∀ k, Z k → ℤˣ → Fin 3 → ℤˣ}
  {ε ε' : ∀ k, Z k → ℤ}

/-- The product of four entries is known up to a sign. -/
private theorem abs_turnedCycle_eq (hp : ∀ k z, point k z (-1) = nextSigns k.1 k.2 (point k z 1))
    (hε : ∀ k z, ε k z = 1 ∨ ε k z = -1) (hε' : ∀ σ z, ε' (σ, -σ) z = 1 ∨ ε' (σ, -σ) z = -1)
    (h : ∀ σ z z', point (σ, -σ) z = point (σ, -σ) z' →
      ε (σ, -σ) z * ε (σ, -σ) z' = ε' (σ, -σ) z * ε' (σ, -σ) z') (s : ℤˣ) :
    |turnedCycle (fun σ σ' => letterMatrix (point (σ, σ')) (ε (σ, σ'))) s| =
      ∏ σ, ∏ r, |∑ z with point (σ, -σ) z 1 = ![s, s, r], ε' (σ, -σ) z| := by
  rw [turnedCycle, Finset.abs_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Finset.abs_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h1 : ∀ z z', point (σ, -σ) z 1 = point (σ, -σ) z' 1 → point (σ, -σ) z = point (σ, -σ) z' :=
    fun z z' h1 => funext fun s => by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact h1
      · rw [hp, hp, h1]
  have h2 : Finset.univ.filter (fun z => point (σ, -σ) z 1 = ![s, s, r] ∧
      point (σ, -σ) z (-1) = nextSigns σ (-σ) ![s, s, r]) =
        Finset.univ.filter fun z => point (σ, -σ) z 1 = ![s, s, r] :=
    Finset.filter_congr fun z _ => and_iff_left_of_imp fun h2 => by rw [hp, h2]
  rw [letterMatrix, Matrix.of_apply, h2]
  exact abs_sum_eq_of_mul_eq (fun z _ => hε _ z) (fun z _ => hε' _ z) fun z hz z' hz' =>
    h σ z z' (h1 z z' (((Finset.mem_filter.1 hz).2).trans (Finset.mem_filter.1 hz').2.symm))

end Algebra

variable {ϑ N Y : Type} {ι E : Y → Type} [Fintype ϑ] [∀ y, Fintype (ι y)] [∀ y, Nonempty (ι y)]
  [∀ y, DecidableEq (ι y)] [∀ y, Fintype (E y)] [∀ y, DecidableEq (E y)] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N]
  [CompactSpace N] [T2Space N] [Nonempty N] [MeasurableSpace N] [BorelSpace N]
  {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c : N → ℍ[ℝ]} {M : SurfaceNeck} {Φ : ℝ × N → M.piece} {η : ∀ y, E y ≃ ι y × ℤˣ}
  {o : ∀ y, NetPiece ϑ N (E y) (Fin 3 → ℤˣ)} {X : Y → TwistedSpace}
  {e : ∀ y, ι y → M.piece → (X y).toPiece} {g : ∀ y, (o y).half.toPiece → (X y).toPiece}
  {ε : Y → ℤˣ} {p : ℤˣ × ℤˣ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)}
  {t : ℤˣ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)} {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)}
  {d₀ : ∀ y, ι y × ℤˣ → ℤˣ} {V : Set N} {r r' : ℝ≥0} {δ : ℝ} {σ : ∀ k, (p k).solutions → ℤ}
  {ht : IsTwist f.toFun pairTwist} {U : Ultrafilter ℝ}

/-- The terms at the start and at the end of a letter. -/
abbrev letterColour (k : ℤˣ × ℤˣ) (s : ℤˣ) : ℤˣ := if s = 1 then k.1 else k.2

open LabelledHalf in
open scoped Classical in
/-- **The numbers of solutions on spaces with necks of genus two**, for letters which lead from one
critical point to the next one and whose signed numbers are not zero if the terms at their ends are
different. -/
theorem SurfaceNeck.IsCylinder.exists_wordMatrices (hM : M.IsCylinder Φ f.toFun)
    (ho : ∀ y, (o y).IsRest f.toFun (fun _ => A) (fun _ => c) (η y) Φ (e y) (g y) (ε y))
    (hp : ∀ k, (p k).IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1])
    (hq : ∀ b, (t b).IsTube f.toFun A c [])
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (hT : ∀ b, (T b).term.IsLoopSum ht V)
    (hor : ∀ y, (o y).IsRegular r (fun e => (η y e).2) (fun e => T (d₀ y (η y e))) V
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
    ∃ (δ' : ∀ k, (p k).solutions → ℤˣ) (ζ : ∀ y, (o y).solutions → ℤˣ)
      (Q : ℤˣ → ℤˣ → Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ),
      (∀ s s' x y, Q s s' x y ≠ 0 → x 1 = x 0 ∧ y = nextSigns s s' x) ∧
      (∀ s, turnedCycle Q s ≠ 0 ∧ |turnedCycle Q s| =
        ∏ s', ∏ r, |∑ v with (p (s', -s')).point v 1 = ![s, s, r], σ (s', -s') v|) ∧
      (∀ y v (w : ι y → List (Σ k, (p k).solutions)),
        (∀ a, Leads (SolvedChain.point p letterColour)
          (d₀ y (a, 1), (o y).point v ((η y).symm (a, 1))) (w a)
          (d₀ y (a, -1), (o y).point v ((η y).symm (a, -1)))) →
        (∀ a, (w a).countP (fun k => k.1.1 = k.1.2) ≠ 1) →
        HasNetSign U (wordLeft (fun k => (p k.1).labelled r k.2) (SolvedChain.point p letterColour)
            (((o y).labelled r v).map (η y)) (fun a => (d₀ y a, (o y).point v ((η y).symm a)))
              wordLabel w)
          (wordRight (fun b => (t b.1).labelled r' (τ b.1 b.2)) (SolvedChain.point p letterColour)
            (fun a => (d₀ y a, (o y).point v ((η y).symm a))) wordLabel w)
          (ζ y v * ∏ a, ((w a).map fun k => δ' k.1 k.2).prod : ℤˣ)) ∧
      ∀ y, ∃ b : ℕ, b ≠ 0 ∧ ∀ w : ι y → List (ℤˣ × ℤˣ),
        (∀ a, IsWalk Prod.fst Prod.snd (d₀ y (a, 1)) (w a) (d₀ y (a, -1))) →
        (∀ a, (w a).countP (fun k => k.1 = k.2) ≠ 1) →
        ∀ l l₁ : List (Place (X y).toPiece), List.Forall₂ (Place.IsImage (g y)) (o y).places l₁ →
          List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁ → IsSeparated l →
          (∀ p ∈ l, ∀ a, Disjoint p.zeros (range (e y a))) →
          number (X y) (M.allPlaces (ho y).isPart (fun a => (w a).length) ++ l) =
            ε y * (b * ∑ v with HasTrivialEnds (o y).half.toPiece.frame pairTwist (o y).half.time
              ((o y).value v).1, ζ y v * ∏ a, ((w a).map fun k => Q k.1 k.2).prod
                ((o y).point v ((η y).symm (a, 1))) ((o y).point v ((η y).symm (a, -1)))) := by
  obtain ⟨δ', ζ, hδ', hs, h⟩ := hM.exists_matrices (d := letterColour) (A := fun _ => A)
    (c := fun _ => c) (d₀ := d₀) (J := {k | k.2 = -k.1}) (σ := σ) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ho hp hq hδ G hT hor hpr hqr τ hτ hU
    fun k hk => by
      obtain ⟨s, s'⟩ := k
      obtain rfl : s' = -s := hk
      exact hσ s
  let P := SolvedChain.point p letterColour
  have hC : ∀ c, (P c 1).2 1 = (P c 1).2 0 ∧
      (P c (-1)).2 = nextSigns (P c 1).1 (P c (-1)).1 (P c 1).2 := fun c => hpp c.1 c.2
  have hCT : ∀ σ x, x 1 = x 0 → ∃ c, P c 1 = (σ, x) ∧ (P c (-1)).1 = -σ := fun s x hx => by
    obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hσ' s x hx)
    exact ⟨⟨(s, -s), v⟩, Prod.ext rfl (Finset.mem_filter.1 hv).2, rfl⟩
  -- the ways back
  have h1 : ∀ v : List (Σ k, (p k).solutions), v.countP (fun k => k.1.1 = k.1.2) ≠ 1 → ∀ x x',
      Leads P x v x' → ∀ k ∈ v, ∃ v', Leads P (P k (-1)) v' (P k 1) :=
    fun v hv x x' hvx k hk => exists_wayBack hC hCT hvx hv hk
  -- the matrices
  let Q : ℤˣ → ℤˣ → Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ := fun s s' =>
    letterMatrix (p (s, s')).point fun z => (δ' (s, s') z : ℤ)
  have hQ : ∀ s s' x y, Q s s' x y ≠ 0 → x 1 = x 0 ∧ y = nextSigns s s' x := fun s s' x y h => by
    obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hv).2
    exact hpp _ v
  have hQc : ∀ s, |turnedCycle Q s| =
      ∏ s', ∏ r, |∑ v with (p (s', -s')).point v 1 = ![s, s, r], σ (s', -s') v| :=
    abs_turnedCycle_eq (point := fun k => (p k).point) (ε := fun k z => (δ' k z : ℤ))
      (fun k z => (hpp k z).2) (fun k z => Int.isUnit_iff.1 (δ' k z).isUnit)
      (fun s => (hσ s).eq_one_or) fun s => hδ' (s, -s) (show -s = -s from rfl)
  refine ⟨δ', ζ, Q, hQ, fun s => ⟨?_, hQc s⟩, fun y v w hw hw' => hs y v w hw fun a =>
    h1 (w a) (hw' a) _ _ (hw a), fun y => ?_⟩
  · rw [← abs_ne_zero, hQc]
    exact Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun r _ =>
      abs_ne_zero.2 (hσ' s _ rfl)
  -- the numbers
  obtain ⟨b, hb⟩ := h y
  have h2 : ∀ w : List (ℤˣ × ℤˣ), w.countP (fun k => k.1 = k.2) ≠ 1 →
      ∀ (v : List (Σ k, (p k).solutions)) x x', v.map Sigma.fst = w → Leads P x v x' → ∀ k ∈ v,
        ∃ v', Leads P (P k (-1)) v' (P k 1) := by
    rintro _ hw v x x' rfl hv
    rw [List.countP_map] at hw
    exact h1 v hw x x' hv
  by_cases h3 : ∃ w : ι y → List (ℤˣ × ℤˣ),
      (∀ a, IsWalk Prod.fst Prod.snd (d₀ y (a, 1)) (w a) (d₀ y (a, -1))) ∧
        ∀ a, (w a).countP (fun k => k.1 = k.2) ≠ 1
  · obtain ⟨w, hw, hw'⟩ := h3
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
    have := finite_signFunctions N
    refine ⟨b, fun h4 => ?_, fun w hw hw' => (hb w hw fun a => h2 _ (hw' a)).2⟩
    have h5 := (hb w hw fun a => h2 _ (hw' a)).1
    rw [h4, zero_mul] at h5
    exact (Nat.mul_pos two_pos (pow_pos (Nat.card_pos (α := signFunctions N)) _)).ne h5
  · exact ⟨1, one_ne_zero, fun w hw hw' => (h3 ⟨w, hw, hw'⟩).elim⟩

end FurtherProofs.PropertyP
