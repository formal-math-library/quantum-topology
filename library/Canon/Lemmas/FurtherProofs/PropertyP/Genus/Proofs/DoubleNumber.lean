/-
The number of solutions on the double of a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.DoubleSums
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.WordNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.BlockSigns

/-!
# The number of solutions on a double

The ends of two copies of a half are joined to the ends of parts in the middle by tubes with
letters.  The number of solutions is not zero for some numbers of letters, if this is so for the
parts in the middle which are closed up.

## Main result

* `FurtherProofs.PropertyP.exists_number_double_ne_zero`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Filter Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ K L : Type} [Fintype ϑ] [Fintype K] [Fintype L] {N : L → Type}
  [∀ l, TopologicalSpace (N l)] [∀ l, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N l)]
  [∀ l, MulAction (Fin 2 → ℤˣ) (N l)] [∀ l, IsManifold (𝓡 3) ∞ (N l)] [∀ l, MeasurableSpace (N l)]
  [∀ l, BorelSpace (N l)] [∀ l, CompactSpace (N l)] [∀ l, T2Space (N l)] [∀ l, Nonempty (N l)]
  {o : ∀ l, Manifold.Orientation (𝓡 3) (N l)} {f : ∀ l, OrientedFrame (o l)}
  {ht : ∀ l, IsTwist (f l).toFun pairTwist} {A : ∀ l, N l → Matrix (Fin 4) (Fin 4) ℝ}
  {c : ∀ l, N l → ℍ[ℝ]} {h : ∀ l, ℝ × N l → ℂ} {V : ∀ l, Set (N l)}
  {T : ∀ l, NeckTerm (f l).isFrame K} {δ : ℝ} {P : MixedPiece ϑ N K}
  {M M' : ∀ l, MixedPiece ϑ (fun _ : Bool => N l) K} {a t : ∀ l, NetPiece ϑ (N l) ℤˣ K}
  {τ : ∀ l, K ≃ (t l).solutions} {r : ℝ≥0} {U : Ultrafilter ℝ}
  -- the double
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [MulAction (Fin 2 → ℤˣ) S] {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y}
  {B : S → Matrix (Fin 4) (Fin 4) ℝ} {b : S → ℍ[ℝ]} {O : TwistedHalf F B b}
  {φ : ∀ x, (doublePiece P M x).slices → S} {j : ∀ x, (doublePiece P M x).half.toPiece → O.toPiece}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
  [MulAction (Fin 2 → ℤˣ) Q] {f₁ : Fin 3 → (y : Q) → TangentSpace (𝓡 3) y}
  {A₁ : Q → Matrix (Fin 4) (Fin 4) ℝ} {c₁ : Q → ℍ[ℝ]} {π : ∀ i : L × Bool, N i.1 → Q}
  {R : TwistedHalf (fun i y => -F i y) (fun y => -B y) b} {φ₁ : ℤˣ → Q → S} {τ₁ : R.toPiece → ℝ}
  {j₁ : OpenPartialHomeomorph (ℝ × Q) R.toPiece} {X : TwistedSpace}
  {i₁ : OpenPartialHomeomorph O.toPiece X} {k₁ : OpenPartialHomeomorph R.toPiece X} {T₁ : ℝ}

/-- **The number of solutions on the double of a half `P`** is not zero for some numbers of letters,
if this is so for the parts `M l` in the middle which are closed up by `M' l`. -/
theorem exists_number_double_ne_zero
    -- the double
    (hO : O.IsSum (fun x => (doublePiece P M x).half) φ j) (hR : R.IsTube f₁ A₁ c₁ φ₁ τ₁ j₁)
    (hπ : ∀ i, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) (f i.1).toFun f₁ (π i))
    (hπb : Bijective fun z : Σ i : L × Bool, N i.1 => π z.1 z.2) (hA : ∀ i y, A₁ (π i y) = A i.1 y)
    (hc : ∀ i y, c₁ (π i y) = c i.1 y) (hφ : ∀ x e y, φ x ((doublePiece P M x).copy e y) =
      φ₁ (doubleJoint L ⟨x, e⟩).2 (π (doubleJoint L ⟨x, e⟩).1 y))
    (hX : O.IsUnion R X i₁ k₁ T₁) (hXc : X.IsConnected)
    -- the pieces
    (hPl : P.places = []) (hMl : ∀ l, (M l).places = [])
    (hPe : P.HasEnds (fun l => (f l).toFun) 1 A c)
    (hMe : ∀ l, (M l).HasEnds (fun _ => (f l).toFun) (-1) (fun _ => A l) fun _ => c l)
    (hMe' : ∀ l, (M' l).HasEnds (fun _ => (f l).toFun) 1 (fun _ => A l) fun _ => c l)
    (ha : ∀ l, (a l).IsTube (f l).toFun (A l) (c l) [h l])
    (hq : ∀ l, (t l).IsTube (f l).toFun (A l) (c l) [])
    (hT : ∀ l, (T l).term.IsLoopSum (ht l) (V l))
    (hδ : ∀ l, ∀ e : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      (f l).isFrame) (sliceOperator (ht l) (f l).isFrame)
        ((((e : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _))) (G : L → ℤˣ → ℝ)
    (hPr : P.IsRegular r 1 T V (∑ l, G l 1 - P.half.degree δ))
    (hMr : ∀ l, (M l).IsRegular r (-1) (fun _ => T l) (fun _ => V l)
      (∑ _ : Bool, G l (-1) - (M l).half.degree δ)) {u : L → ℝ}
    (hMr' : ∀ l, (M' l).IsRegular r 1 (fun _ => T l) (fun _ => V l) (u l))
    (har : ∀ l, (a l).IsRegular r (fun e => -e) (fun _ => T l) (V l)
      (∑ e, G l (-e) - (a l).half.degree δ))
    (hqr : ∀ l, (t l).IsRegular r (fun e => -e) (fun _ => T l) (V l)
      (-∑ e, G l e - (t l).half.degree (-δ)))
    (hτ : ∀ l k, (t l).point (τ l k) = fun _ => k) (hU : (U : Filter ℝ) ≤ atTop)
    -- the critical points
    {k₀ : K} {next : K → K} (hC : ∀ l z, (a l).point z (-1) = next ((a l).point z 1))
    (ho : ∀ l z, ∃! n : Fin 4, next^[n] ((a l).point z 1) = k₀) (ho' : next^[4] k₀ = k₀)
    (hP : P.half.card = 0) (hP₁ : P.HasOneSign fun _ => k₀)
    -- the parts in the middle which are closed up
    {S' : ∀ l, (∀ b, (cond b (M l) (M' l)).solutions) → (Bool → List (a l).solutions) → ℤ}
    (hS' : ∀ l, HasWordSigns pairJoint (fun b => cond b (M l) (M' l)) (fun _ => a l) (fun _ => t l)
      (fun _ => τ l) r U (S' l)) {ρ : L → ℕ → ℤ}
    (hρ : ∀ l, ∀ m : Bool → ℕ, (∀ b, 3 ≤ m b) →
      wordSum pairJoint (fun b => cond b (M l) (M' l)) (fun _ => a l) (S' l) m =
        ρ l (m false + m true))
    (hρ₄ : ∀ l m n, ρ l m ≠ 0 → ρ l n ≠ 0 → m ≡ n [MOD 4]) (hρ₀ : ∀ l, ∃ n ≥ 10, ρ l n ≠ 0) :
    ∃ (m : L × Bool → ℕ) (l : List (Place X.toPiece)), (∀ i, 3 ≤ m i) ∧
      HasLetters (fun i z => k₁ (j₁ (z.1, π i z.2))) (fun i => h i.1) m l ∧ number X l ≠ 0 := by
  classical
  obtain ⟨S, d, hd, h1, h2⟩ := exists_number_eq_wordSum (η := doubleJoint L) (p := doublePiece P M)
    (a := fun i => a i.1) (t := fun i => t i.1) (τ := fun i => τ i.1) (h := fun i => h i.1)
    (T := fun i => T i.1) (V := fun i => V i.1) (f := fun i => f i.1) (ht := fun i => ht i.1)
    (δ := δ) (s := r) (U := U) hO hR hπ hπb hφ hX hXc (fun | .inl _ => hPl | .inr l => hMl l)
    (fun
      | .inl _ => by
        simp only [hA, hc]
        exact hPe
      | .inr l => by
        simp only [hA, hc]
        exact hMe l)
    (fun i => by
      simp only [hA, hc]
      exact ha i.1)
    (fun i => by
      simp only [hA, hc]
      exact hq i.1)
    (fun i => hδ i.1) (fun i => G i.1) (fun | .inl _ => hPr | .inr l => hMr l) (fun i => har i.1)
    (fun i => hqr i.1) (fun i => hτ i.1) hU
  obtain ⟨_, _, _, _, _, h3⟩ := exists_isBlockSign hT hPr hPe hP₁ hMr hMe hMr' hMe' har
    (fun l => (ha l).hasEnds) hqr (fun l => (hq l).hasEnds) hU h1 hS'
  obtain ⟨m, hm, h4⟩ := exists_wordSum_ne_zero h3 hC ho ho' hP hP₁.exists_point_eq hρ hρ₄ hρ₀
  obtain ⟨l, hl, h5⟩ := h2 m
  exact ⟨m, l, hm, hl, h5.trans_ne (mul_ne_zero (Nat.cast_ne_zero.2 hd) h4)⟩

end FurtherProofs.PropertyP
