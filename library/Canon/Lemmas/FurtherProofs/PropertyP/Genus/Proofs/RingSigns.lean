/-
Rings with letters as sums of signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LengthClass
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.WordNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.DoubleNet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.JoinedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RingNumbers
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.Letters

/-!
# The signs of a ring

A ring consists of two halves with two ends each, and of tubes with letters between them.  With data
in general position the sum of the signs of its solutions depends on the number of the letters only,
and it vanishes for all numbers but those of one class modulo four.

## Main results

* `FurtherProofs.PropertyP.exists_ringPieces`: data in general position.
* `FurtherProofs.PropertyP.HasRingNumbers.exists_wordSum_eq`: the sums of the signs.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Filter Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ K N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N]
  [MeasurableSpace (Sheets ℤˣ N)] [BorelSpace (Sheets ℤˣ N)]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {P : ∀ s : ℤˣ, TwistedHalf (sheetsFrame (fun _ => s) f.toFun)
    (fun y => ((s : ℤ) : ℝ) • A (Sheets.proj y)) fun y : Sheets ℤˣ N => c (Sheets.proj y)}

/-- The ends of the pieces over the halves of a ring. -/
theorem MixedPiece.HasHalf.hasEnds_sheets {s : ℤˣ} {p : MixedPiece ϑ (fun _ : Bool => N) K}
    (hp : p.HasHalf (P s) fun e => Sheets.mk (tubeEnd.symm e)) :
    p.HasEnds (fun _ => f.toFun) (fun _ => s) (fun _ => A) fun _ => c :=
  hp.hasEnds (fun _ => isFrameEmbedding_sheetsMk (fun _ => s) _)
    (tubeEnd.symm.sigmaCongrLeft (β := fun _ => N)).bijective (fun _ _ => rfl) fun _ _ => rfl

variable [MeasurableSpace N] [BorelSpace N] {ht : IsTwist f.toFun pairTwist} {V : Set N}
  {T : NeckTerm f.isFrame K} {δ : ℝ} {h : ℝ × N → ℂ} [Fintype K]

/-- **The sum of the signs of a ring** depends on the number of the letters only.  The numbers for
which it does not vanish are congruent modulo four. -/
theorem HasRingNumbers.exists_wordSum_eq (hR : HasRingNumbers P h) [Fintype ϑ]
    {p : ℤˣ → MixedPiece ϑ (fun _ : Bool => N) K}
    (hp : ∀ s, (p s).HasHalf (P s) fun e => Sheets.mk (tubeEnd.symm e)) {a t : NetPiece ϑ N ℤˣ K}
    (ha : a.IsTube f.toFun A c [h]) (hq : t.IsTube f.toFun A c [])
    (hδ : ∀ e : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame)
        ((((e : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _))) (G : ℤˣ → ℝ) {r : ℝ≥0}
    (hpr : ∀ s, (p s).IsRegular r (fun _ => s) (fun _ => T) (fun _ => V)
      (∑ _ : Bool, G s - (p s).half.degree δ))
    (har : a.IsRegular r (fun e => -e) (fun _ => T) V (∑ e, G (-e) - a.half.degree δ))
    (hqr : t.IsRegular r (fun e => -e) (fun _ => T) V (-∑ e, G e - t.half.degree (-δ)))
    {τ : K ≃ t.solutions} (hτ : ∀ k, t.point (τ k) = fun _ => k) {U : Ultrafilter ℝ}
    (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ (S : (∀ b, (cond b (p (-1)) (p 1)).solutions) → (Bool → List a.solutions) → ℤ) (ρ : ℕ → ℤ),
      HasWordSigns pairJoint (fun b => cond b (p (-1)) (p 1)) (fun _ => a) (fun _ => t) (fun _ => τ)
        r U S ∧
      (∀ m : Bool → ℕ, (∀ b, 3 ≤ m b) →
        wordSum pairJoint (fun b => cond b (p (-1)) (p 1)) (fun _ => a) S m =
          ρ (m false + m true)) ∧
      (∀ m n, ρ m ≠ 0 → ρ n ≠ 0 → m ≡ n [MOD 4]) ∧ ∃ n ≥ 10, ρ n ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, L, χ, l, R, ξ, j, X, i, k, s, ρ, hL, hR, hX, hXc, ⟨n, hn, hn'⟩,
    hρ⟩ := hR
  obtain ⟨φ, j', hO, hφ⟩ := hL.exists_isSum_half (p := fun b => cond b (p (-1)) (p 1))
    (i := tubeEnd.symm) (ψ := fun _ e => Sheets.mk (tubeEnd.symm e)) (by
      rintro (_ | _)
      exacts [hp 1, hp (-1)])
  obtain ⟨S, d, hd, hS, h1⟩ := exists_number_eq_wordSum (η := pairJoint)
    (p := fun b => cond b (p (-1)) (p 1)) (a := fun _ => a) (t := fun _ => t) (τ := fun _ => τ)
    (h := fun _ => h) (T := fun _ => T) (V := fun _ => V) (f := fun _ => f) (ht := fun _ => ht)
    (δ := δ) (s := r) (U := U) (π := fun e => Sheets.mk (tubeEnd.symm e)) hO hR
    (fun e => by
      simpa using isFrameEmbedding_sheetsMk (J := 𝓡 3) (G := Fin 2 → ℤˣ) (f := f.toFun)
        (fun _ : ℤˣ => 1) (tubeEnd.symm e))
    (tubeEnd.symm.sigmaCongrLeft (β := fun _ => N)).bijective
    (by
      rintro (_ | _) e y
      exacts [hφ false e y, hφ true e y]) hX hXc
    (by
      rintro (_ | _)
      exacts [(hp 1).places_eq, (hp (-1)).places_eq])
    (by
      rintro (_ | _)
      exacts [(hp 1).hasEnds_sheets, (hp (-1)).hasEnds_sheets]) (fun _ => ha) (fun _ => hq)
    (fun _ => hδ) (fun _ => G)
    (by
      rintro (_ | _)
      exacts [hpr 1, hpr (-1)]) (fun _ => har) (fun _ => hqr) (fun _ => hτ) hU
  replace hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hd
  choose q hq' h1 using h1
  have h2 (m : Bool → ℕ) : d * wordSum pairJoint (fun b => cond b (p (-1)) (p 1)) (fun _ => a) S m =
      ρ (m false + m true) := by
    have h2 : HasLetters (fun s z => k (j (z.1, Sheets.mk s z.2))) (fun _ => h)
      (fun s => m (tubeEnd s)) (q m) := HasLetters.comp_equiv (e := tubeEnd) (hq' m)
    rw [← h1, hρ _ _ h2, UnitsInt.univ, Finset.sum_pair (by decide)]
    rfl
  have h3 (m : Bool → ℕ) : (q m).length = m false + m true := by
    obtain ⟨-, p, hp, -⟩ := hq' m
    rw [← Multiset.coe_card, hp, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_sigma, Fintype.sum_bool]
    simp [add_comm]
  let ρ' (n : ℕ) : ℤ := if 6 ≤ n then wordSum pairJoint (fun b => cond b (p (-1)) (p 1))
    (fun _ => a) S (fun b => cond b 3 (n - 3)) else 0
  have h4 (n : ℕ) (hn : 6 ≤ n) : d * ρ' n = ρ n := by
    refine (congrArg _ (if_pos hn)).trans ((h2 _).trans (congrArg ρ ?_))
    simp only [cond_true, cond_false]
    omega
  have h5 (n : ℕ) (hn : ρ' n ≠ 0) : ∃ m : Bool → ℕ, (q m).length = n ∧ number X (q m) ≠ 0 := by
    obtain ⟨hn, h5⟩ := ite_ne_right_iff.1 hn
    refine ⟨fun b => cond b 3 (n - 3), (h3 _).trans ?_, (h1 _).trans_ne (mul_ne_zero hd h5)⟩
    simp only [cond_true, cond_false]
    omega
  refine ⟨S, ρ', hS, fun m hm => ?_, fun m n hm hn => ?_, n, hn, fun h6 => hn' ?_⟩
  · refine mul_left_cancel₀ hd ((h2 m).trans (h4 _ ?_).symm)
    linarith [hm true, hm false]
  · obtain ⟨m', rfl, h6⟩ := h5 m hm
    obtain ⟨n', rfl, h7⟩ := h5 n hn
    exact Int.natCast_modEq_iff.1 (length_modEq_of_number_ne_zero hXc h6 h7)
  · rw [← h4 n (by omega), h6, mul_zero]

variable [ConnectedSpace N] [Nonempty K]
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)}

/-- **The halves of a ring, a letter and a tube** have data in general position, with any large
number of paths and any late start of the necks. -/
theorem exists_ringPieces [∀ s, PreconnectedSpace (P s).toPiece] (hh : IsMiddleSurface h)
    (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    (hT : T.term.IsFlatSystem T.point T.level) (hTr : T.IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hV' : V.Nonempty)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀, ∃ (p : ℤˣ → MixedPiece (Fin n) (fun _ : Bool => N) K)
      (a t : NetPiece (Fin n) N ℤˣ K) (τ : K ≃ t.solutions),
      (∀ s, (p s).HasHalf (P s) fun e => Sheets.mk (tubeEnd.symm e)) ∧
      (∀ s, (p s).IsRegular r (fun _ => s) (fun _ => T) (fun _ => V)
        (∑ _ : Bool, SliceTerm.signFlow ht K₀ δ s - (p s).half.degree δ)) ∧
      a.IsTube f.toFun A c [h] ∧ a.IsRegular r (fun s => -s) (fun _ => T) V 0 ∧
      ∑ s, SliceTerm.signFlow ht K₀ δ (-s) - a.half.degree δ = 0 ∧
      t.IsTube f.toFun A c [] ∧ t.IsRegular r (fun s => -s) (fun _ => T) V
        (-∑ s, SliceTerm.signFlow ht K₀ δ s - t.half.degree (-δ)) ∧
      ∀ k, t.point (τ k) = fun _ => k := by
  let _ : ∀ s, MeasurableSpace (P s).toPiece := fun s => borel _
  have : ∀ s, BorelSpace (P s).toPiece := fun s => ⟨rfl⟩
  obtain ⟨n₁, h1⟩ := hh.exists_letters (Y := Unit) (A := fun _ => A) (c := fun _ => c)
    (T := fun _ _ => T) (fun _ => hA) (fun _ => hA') (fun _ => hAg) (fun _ => hc) (fun _ => hc')
    (fun _ => hcg) (fun _ _ => hT) (fun _ _ => hTr) hK₀ hδ hΨ hV hV' hVG
  obtain ⟨n₂, h2⟩ := TwistedHalf.exists_forall_isRegular_family (E := fun _ => Bool) (L := P)
    (φ := fun _ e => Sheets.mk (tubeEnd.symm e)) (σ := fun s _ => s) (T := fun _ _ => T)
    (l := fun _ => []) (fun s => isLocalFrameOn_sheetsFrame f.isFrame)
    (fun s e => isFrameEmbedding_sheetsMk (fun _ => s) _)
    (fun _ => (tubeEnd.symm.sigmaCongrLeft (β := fun _ => N)).bijective)
    (fun s => isTwist_sheetsFrame ht) (fun _ _ => hTr) hK₀ hδ hΨ hV hVG
    (fun s x => ⟨Classical.arbitrary _, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial⟩) (fun _ => .nil) (by simp)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  obtain ⟨r₁, h1⟩ := h1 n ((le_max_left _ _).trans hn)
  obtain ⟨r₂, h2⟩ := h2 n ((le_max_right _ _).trans hn)
  refine ⟨max r₁ r₂, fun r hr => ?_⟩
  obtain ⟨a, ha⟩ := h1 r ((le_max_left _ _).trans hr)
  choose Q C Z _ k z ξ w hp using h2 r ((le_max_right _ _).trans hr)
  obtain ⟨t, τ, ht, htr, hτ⟩ := NetPiece.exists_isTube (ϑ := Fin n) hA hA' hAg hc hc' hcg hT hTr hK₀
    hδ hV hV' hVG r
  exact ⟨_, a (), t, τ, fun s => ⟨_, _, _, Q s, C s, Z s, _, k s, z s, ξ s, w s, rfl⟩,
    hp, (ha ()).1, (ha ()).2.1, (ha ()).2.2, ht, htr, hτ⟩

end FurtherProofs.PropertyP
