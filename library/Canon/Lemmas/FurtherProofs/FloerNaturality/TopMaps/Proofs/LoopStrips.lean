/-
Points of index zero weighted by their multiplicity at finitely many points of the surface.
-/
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.PointDiscs
import Canon.Lemmas.FloerAnalysis.Flavours.MapCounts
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts

/-!
# Weighted continuation maps

The numbers of points of index zero, such as the solutions of a continuation equation, commute with
the discs of the two paths.  With the weight of the multiplicities at finitely many points of the
surface they are a homotopy: the chain map commutes with the discs that have this weight.

## Main definitions

* `FurtherProofs.FloerNaturality.loopPoints`: the weighted points of index zero.

## Main results

* `FurtherProofs.FloerNaturality.convolve_loopPoints`: the derivative of the chain map identity.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FurtherTheory.RibbonMaps
open FloerTheory.SignedRectangles (levelCount convolve_derived_leibniz)
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {T ι : Type*} [Fintype ι]

/-- The points of index zero of multiplicity `n` at `z`, weighted by the sum of their multiplicities
at finitely many points of the surface. -/
def loopPoints (N : ∀ x y : Gen α β, Cls α β x y → Set T) (z : S) (q : ι → S) (x y : Gen α β)
    (n : ℤ) : ZMod 2 :=
  ∑ i, levelCount (fun t : Point N x y =>
    valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) t.1.1))
      (fun t => IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1) n

variable {z : S} {q : ι → S}
  {J J' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {N : ∀ x y : Gen α β, Cls α β x y → Set T} {G : Set (Gen α β)} [Finite G]
  (h : DiscLevels.MapInputs α β z J J' N G) (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
  (hclosed : ∀ x y : Gen α β, x ∈ G → Nonempty (Cls α β x y) → y ∈ G)
  (hfin : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (DiscLevels.LevelDisc α β z J x y n))
  (hfin' : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (DiscLevels.LevelDisc α β z J' x y n))
  (hnn : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
    ∀ n, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ n → 0 ≤ n)
  (hnn' : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J' φ).Nonempty →
    ∀ n, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ n → 0 ≤ n)
  (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
  (hq : ∀ i, q i ∈ offCurves (range ∘ α) (range ∘ β))

include h hz hclosed hfin hfin' hnn hnn' hα hβ hαβ hq

/-- **The derivative of the chain map identity** along finitely many points of the surface. -/
theorem convolve_loopPoints (x v : G) (n : ℤ) :
    convolve (fun a b : G => loopDiscs α β z q J a b)
          (fun a b : G => DiscLevels.pointCount N z a b) x v n +
        convolve (fun a b : G => DiscLevels.count α β z J a b)
          (fun a b : G => loopPoints N z q a b) x v n =
      convolve (fun a b : G => loopPoints N z q a b)
          (fun a b : G => DiscLevels.count α β z J' a b) x v n +
        convolve (fun a b : G => DiscLevels.pointCount N z a b)
          (fun a b : G => loopDiscs α β z q J' a b) x v n := by
  classical
  have hu := fun {a b : Gen α β} (φ : Cls α β a b) => existsUnique_mult φ hz
  have hi := fun {a b : Gen α β} (i : ι) (φ : Cls α β a b) => existsUnique_mult φ (hq i)
  let mult := fun {a b : Gen α β} (φ : Cls α β a b) r =>
    IsClassMultiplicity (range ∘ α) (range ∘ β) z φ r
  have hadd : ∀ {a b c : Gen α β} (φ : Cls α β a b) (ψ : Cls α β b c) (k m n : ℤ), mult φ k →
      mult ψ m → (mult (juxtapose φ ψ) n ↔ k + m = n) := fun {a b c} φ ψ k m n hk hm => by
    have := isClassMultiplicity_juxtapose hz a.2 b.2 c.2 hk hm
    exact ⟨fun h' => (hu _).unique this h', fun e => e ▸ this⟩
  let gl : ((Σ x' : G, Disc α β J x.1 x'.1 × Point N x'.1 v.1) ⊕
      (Σ _ : Unit, Empty × Point N x.1 v.1)) ⊕
        (Σ v' : G, Point N x.1 v'.1 × Disc α β J' v'.1 v.1) → Cls α β x.1 v.1 :=
    fun t => match t with
    | .inl (.inl t) => juxtapose t.2.1.1.1 t.2.2.1.1
    | .inl (.inr t) => t.2.1.elim
    | .inr t => juxtapose t.2.1.1.1 t.2.2.1.1
  have heven : ∀ χ, (Nat.card {t // gl t = χ} : ZMod 2) = 0 := fun χ => by
    by_cases hχ : IsMaslovIndex (range ∘ α) (range ∘ β) χ 1
    · rw [← h.ends x.1 v.1 χ hχ]
      refine congrArg Nat.cast (Nat.card_congr
        { toFun := fun t => match t with
            | ⟨.inl (.inl s), e⟩ =>
              .inl ⟨s.1.1, s.2.1.1, ⟨s.2.2.1.1, s.2.2.1.2, e⟩, s.2.1.2, s.2.2.2⟩
            | ⟨.inl (.inr s), _⟩ => s.2.1.elim
            | ⟨.inr s, e⟩ => .inr ⟨s.1.1, s.2.1.1, ⟨s.2.2.1.1, s.2.2.1.2, e⟩, s.2.1.2, s.2.2.2⟩
          invFun := fun t => match t with
            | .inl s => ⟨.inl (.inl ⟨⟨s.1, hclosed _ _ x.2 ⟨s.2.1.1⟩⟩, ⟨s.2.1, s.2.2.2.1⟩,
                ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩), s.2.2.1.2.2⟩
            | .inr s => ⟨.inr ⟨⟨s.1, hclosed _ _ x.2 ⟨s.2.1.1⟩⟩, ⟨s.2.1, s.2.2.2.1⟩,
                ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩, s.2.2.1.2.2⟩
          left_inv := ?_
          right_inv := ?_ })
      · rintro ⟨(s | s) | s, e⟩
        exacts [rfl, s.2.1.elim, rfl]
      · rintro (s | s) <;> rfl
    · have : IsEmpty {t // gl t = χ} := ⟨fun ⟨t, ht⟩ => hχ (by
        rw [← ht]
        rcases t with (t | t) | t
        · exact (isMaslovIndex_juxtapose hα hβ hαβ x.1.2 t.1.1.2 v.1.2 t.2.1.1.2 t.2.2.1.2 1).2 rfl
        · exact t.2.1.elim
        · exact (isMaslovIndex_juxtapose hα hβ hαβ x.1.2 t.1.1.2 v.1.2 t.2.1.1.2 t.2.2.1.2 1).2
            rfl)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have key := fun i => convolve_derived_leibniz (R := ZMod 2) (A := G) (B := Unit) (C := G)
    (DA := fun a b => Disc α β J a.1 b.1) (DB := fun _ _ => Empty)
    (DC := fun a b => Disc α β J' a.1 b.1) (N := fun a _ b => Point N a.1 b.1)
    (MA := fun _ _ t r => mult t.1.1 r) (MB := fun _ _ _ _ => True)
    (MC := fun _ _ t r => mult t.1.1 r) (MN := fun _ _ _ t r => mult t.1.1 r)
    (σA := fun _ _ _ => 1) (σB := fun _ _ _ => 1) (σC := fun _ _ _ => 1) (σN := fun _ _ _ _ => 1)
    (κ := fun _ => 1) (x := x) (y := ()) (v := v) (glue := gl) (MK := fun χ r => mult χ r) n
    (fun x' => ⟨fun t => hu _, fun t => hu _, fun t k => hnn _ _ _ ⟨_, t.2.2⟩ k,
      fun t k => h.nonneg _ _ _ ⟨_, t.2.2⟩ k, fun _ k => hfin _ x.2 _ x'.2 k,
      fun _ k => h.finite _ x'.2 _ v.2 k, fun t u k m n => hadd _ _ k m n⟩)
    (fun y' => ⟨fun t => t.elim, fun t => hu _, fun t => t.elim,
      fun t k => h.nonneg _ _ _ ⟨_, t.2.2⟩ k, fun _ k => inferInstance,
      fun ⟨t⟩ => t.elim, fun t => t.elim⟩)
    (fun v' => ⟨fun t => hu _, fun t => hu _, fun t k => h.nonneg _ _ _ ⟨_, t.2.2⟩ k,
      fun t k => hnn' _ _ _ ⟨_, t.2.2⟩ k, fun _ k => h.finite _ x.2 _ v'.2 k,
      fun _ k => hfin' _ v'.2 _ v.2 k, fun t u k m n => hadd _ _ k m n⟩)
    (fun χ _ hfin => by
      refine (finsum_congr fun t => ?_).trans
        (FurtherTheory.TriangleEdges.finsum_one_eq_natCard.trans (heven χ))
      rcases t.1 with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> simp [FarFloer.Signs.configurationSign])
    (fun χ => valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) χ))
    (fun _ _ t => valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) t.1.1))
    (fun _ _ _ => 0)
    (fun _ _ t => valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) t.1.1))
    (fun _ _ _ t => valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) t.1.1))
    (fun t => valueModTwo_add (hi i _) (hi i _) (hi i _) fun _ _ hm hn =>
      isClassMultiplicity_juxtapose (hq i) x.1.2 t.1.1.2 v.1.2 hm hn)
    (fun t => t.2.1.elim)
    (fun t => valueModTwo_add (hi i _) (hi i _) (hi i _) fun _ _ hm hn =>
      isClassMultiplicity_juxtapose (hq i) x.1.2 t.1.1.2 v.1.2 hm hn)
  have hB : ∀ (w : Empty → ZMod 2) (r : ℤ), levelCount w (fun _ _ => True) r = 0 := fun w r =>
    finsum_of_isEmpty _
  have h0 : ∀ (w : Unit → Unit → Empty → ZMod 2) (g : Unit → G → ℤ → ZMod 2),
      convolve (fun a b => levelCount (w a b) fun _ _ => True) g () v n = 0 := fun w g => by
    simp [convolve, hB]
  have hN : (fun a b : G => DiscLevels.pointCount N z a b) =
      fun a b : G => levelCount (fun _ : Point N a.1 b.1 => 1) fun t r => mult t.1.1 r :=
    funext fun a => funext fun b => funext fun k =>
      have := h.finite _ a.2 _ b.2 k
      FurtherTheory.TriangleEdges.finsum_one_eq_natCard.symm
  have hD : ∀ {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x},
      (∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (DiscLevels.LevelDisc α β z J x y n)) →
      (∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
        ∀ n, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ n → 0 ≤ n) →
      (fun a b : G => DiscLevels.count α β z J a b) =
        fun a b : G => levelCount (fun _ : Disc α β J a.1 b.1 => 1) fun t r => mult t.1.1 r :=
    fun hf hn => funext fun a => funext fun b => funext fun k =>
      (FurtherTheory.TriangleEdges.weightCount_one_eq_count hα hβ hαβ
        (by simpa [offCurves, curveUnion, forall_and] using hz) (fun x y t => hn x y _ ⟨_, t.2.2⟩)
        a b k (hf _ a.2 _ b.2 k)).symm
  simp only [mul_one, one_mul, h0, add_zero] at key
  rw [hN, hD hfin hnn, hD hfin' hnn']
  refine (congrArg₂ (· + ·) (convolve_sum_left (fun i (a b : G) => pointDiscs α β z (q i) J a b) _
    x v n) (convolve_sum_right _ (fun i (a b : G) => levelCount (fun t : Point N a.1 b.1 =>
      valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) t.1.1))
        fun t r => mult t.1.1 r) x v n)).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (convolve_sum_left (fun i (a b : G) => levelCount (fun t : Point N a.1 b.1 =>
      valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) t.1.1))
        fun t r => mult t.1.1 r) _ x v n)
    (convolve_sum_right _ (fun i (a b : G) => pointDiscs α β z (q i) J' a b) x v n)).symm)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => key i

end FurtherProofs.FloerNaturality
