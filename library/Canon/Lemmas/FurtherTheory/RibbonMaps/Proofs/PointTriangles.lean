/-
Triangles weighted by their multiplicity at a point, and the derivative of the Leibniz rule.
-/
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.PointDiscs
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts

/-!
# Triangles weighted by a point

A point off the circles gives each triangle a weight modulo two, its multiplicity at the point.  The
weights add up when pieces are glued, so the weighted discs and triangles satisfy the derivative of
the Leibniz rule.  It says that the maps of triangles commute with the actions of loops up to
homotopy (Ozsváth and Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*,
Section 2.3).

## Main definitions

* `FurtherTheory.RibbonMaps.pointTriangles`, `FurtherTheory.RibbonMaps.loopTriangles`: the triangles
  of each multiplicity, weighted by one point and by finitely many.

## Main results

* `FurtherTheory.RibbonMaps.convolve_pointTriangles`: the derivative of the Leibniz rule.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.SignedRectangles FurtherTheory.TriangleLevels
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.RibbonMaps

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The rigid triangles of multiplicity `n` at `z`, weighted by their multiplicity at `p`. -/
def pointTriangles (α β γ : Fin d → Circle → S) (z p : S)
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) : ZMod 2 :=
  FloerTheory.SignedRectangles.levelCount
    (fun t : Weighted.Triangle α β γ K x y v => valueModTwo (IsTriangleMultiplicity p t.1.1))
    (fun t => IsTriangleMultiplicity z t.1.1) n

/-- The rigid triangles of multiplicity `n` at `z`, weighted by the sum of their multiplicities at
finitely many points. -/
def loopTriangles {ι : Type*} [Fintype ι] (α β γ : Fin d → Circle → S) (z : S) (P : ι → S)
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) : ZMod 2 :=
  ∑ i, pointTriangles α β γ z (P i) K x y v n

/-- Triangles that are not negative at `z` have no weight in negative multiplicities. -/
theorem loopTriangles_of_neg {ι : Type*} [Fintype ι] {α β γ : Fin d → Circle → S} {z : S}
    {P : ι → S} {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
    (h : ∀ (t : Weighted.Triangle α β γ K x y v) (n : ℤ),
      IsTriangleMultiplicity z t.1.1 n → 0 ≤ n) {n : ℤ} (hn : n < 0) :
    loopTriangles α β γ z P K x y v n = 0 := by
  have : IsEmpty {t : Weighted.Triangle α β γ K x y v // IsTriangleMultiplicity z t.1.1 n} :=
    ⟨fun t => hn.not_ge (h t.1 n t.2)⟩
  exact Finset.sum_eq_zero fun i _ => finsum_of_isEmpty _

/-- A convolution depends on the second factor only beyond the entries of the first. -/
theorem convolve_congr_right {A B C R : Type*} [CommRing R] {a : A → B → ℤ → R}
    {b b' : B → C → ℤ → R} {x : A} {v : C}
    (h : ∀ y, (∀ k, a x y k = 0) ∨ ∀ k, b y v k = b' y v k) (n : ℤ) :
    convolve a b x v n = convolve a b' x v n :=
  finsum_congr fun y => Finset.sum_congr rfl fun k _ => by
    rcases h y with h | h
    · rw [h, zero_mul, zero_mul]
    · rw [h]

/-- A convolution depends on the first factor only beyond the entries of the second. -/
theorem convolve_congr_left {A B C R : Type*} [CommRing R] {a a' : A → B → ℤ → R}
    {b : B → C → ℤ → R} {x : A} {v : C}
    (h : ∀ y, (∀ k, b y v k = 0) ∨ ∀ k, a x y k = a' x y k) (n : ℤ) :
    convolve a b x v n = convolve a' b x v n :=
  finsum_congr fun y => Finset.sum_congr rfl fun k _ => by
    rcases h y with h | h
    · rw [h, mul_zero, mul_zero]
    · rw [h]

section Leibniz

variable {α β γ : Fin d → Circle → S} {z p : S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
  [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)]
  {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
  (hat : LevelEndsAt α β γ z Jab Jbc Jac K x y v)
  (hP : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k))
  (heven : ∀ ψ, (Nat.card {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K
    x y v t = ψ} : ZMod 2) = 0)

include hα hβ hγ hαβ hβγ hαγ hat hP heven

/-- **The derivative of the Leibniz rule** along a point, at three corners with finitely many
levels whose configurations are evenly many over each class. -/
theorem convolve_pointTriangles (n : ℤ) :
    let c := fun (x : Gen α β) (y : Gen β γ) (v : Gen α γ) =>
      triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) z K x.1 y.1 v.1
    convolve (pointDiscs α β z p Jab) (fun x' v => c x' y v) x v n +
        convolve (DiscLevels.count α β z Jab)
          (fun x' v => pointTriangles α β γ z p K x' y v) x v n +
        (convolve (pointDiscs β γ z p Jbc) (fun y' v => c x y' v) y v n +
          convolve (DiscLevels.count β γ z Jbc)
            (fun y' v => pointTriangles α β γ z p K x y' v) y v n) =
      convolve (fun x v' => pointTriangles α β γ z p K x y v') (DiscLevels.count α γ z Jac) x v n +
        convolve (fun x v' => c x y v') (pointDiscs α γ z p Jac) x v n := by
  classical
  intro c
  have ha : ∀ k, p ∉ (range ∘ α) k := fun k => (hP k).1
  have hb : ∀ k, p ∉ (range ∘ β) k := fun k => (hP k).2.1
  have hc : ∀ k, p ∉ (range ∘ γ) k := fun k => (hP k).2.2
  have h₁ : ∀ k, z ∉ (range ∘ α) k := fun k => (hat.off k).1
  have h₂ : ∀ k, z ∉ (range ∘ β) k := fun k => (hat.off k).2.1
  have h₃ : ∀ k, z ∉ (range ∘ γ) k := fun k => (hat.off k).2.2
  have hab := fun {x x' : Gen α β} (φ : Cls α β x x') =>
    CLS.existsUnique_hasClassMultiplicity ha hb φ
  have hbc := fun {x x' : Gen β γ} (φ : Cls β γ x x') =>
    CLS.existsUnique_hasClassMultiplicity hb hc φ
  have hac := fun {x x' : Gen α γ} (φ : Cls α γ x x') =>
    CLS.existsUnique_hasClassMultiplicity ha hc φ
  have ht := fun {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x.1 y.1 v.1) =>
    existsUnique_isTriangleMultiplicity ha hb hc ψ
  have key := convolve_derived_leibniz (R := ZMod 2) (DA := Disc α β Jab) (DB := Disc β γ Jbc)
    (DC := Disc α γ Jac) (N := Weighted.Triangle α β γ K)
    (MA := fun _ _ t r => IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 r)
    (MB := fun _ _ t r => IsClassMultiplicity (range ∘ β) (range ∘ γ) z t.1.1 r)
    (MC := fun _ _ t r => IsClassMultiplicity (range ∘ α) (range ∘ γ) z t.1.1 r)
    (MN := fun _ _ _ t r => IsTriangleMultiplicity z t.1.1 r)
    (σA := fun _ _ _ => 1) (σB := fun _ _ _ => 1) (σC := fun _ _ _ => 1) (σN := fun _ _ _ _ => 1)
    (κ := fun _ => 1) (x := x) (y := y) (v := v)
    (glue := MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v)
    (MK := fun ψ r => IsTriangleMultiplicity z ψ r) n
    (fun x' => ⟨fun t => CLS.existsUnique_hasClassMultiplicity h₁ h₂ t.1.1,
      fun t => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t.1.1, hat.nonneg_ab x x',
      hat.nonneg x' y v, fun _ => hat.finite_ab x', hat.finite_first x', fun t u k m n hk hm => by
        have := isTriangleMultiplicity_spliceFirst h₁ h₂ h₃ hk hm
        exact ⟨fun h => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique this h,
          fun e => e ▸ this⟩⟩)
    (fun y' => ⟨fun t => CLS.existsUnique_hasClassMultiplicity h₂ h₃ t.1.1,
      fun t => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t.1.1, hat.nonneg_bc y y',
      hat.nonneg x y' v, fun _ => hat.finite_bc y', hat.finite_second y', fun t u k m n hk hm => by
        have := isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ hk hm
        exact ⟨fun h => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique this h,
          fun e => e ▸ this⟩⟩)
    (fun v' => ⟨fun t => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t.1.1,
      fun t => CLS.existsUnique_hasClassMultiplicity h₁ h₃ t.1.1, hat.nonneg x y v',
      hat.nonneg_ac v' v, hat.finite_third v', fun _ => hat.finite_ac v', fun t u k m n hk hm => by
        have := isTriangleMultiplicity_spliceThird h₁ h₂ h₃ hk hm
        exact ⟨fun h => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique this h,
          fun e => e ▸ this⟩⟩)
    (fun ψ _ hfin => by
      refine (finsum_congr fun t => ?_).trans
        (FurtherTheory.TriangleEdges.finsum_one_eq_natCard.trans (heven ψ))
      rcases t.1 with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> simp [FarFloer.Signs.configurationSign])
    (fun ψ => valueModTwo (IsTriangleMultiplicity p ψ))
    (fun _ _ t => valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1))
    (fun _ _ t => valueModTwo (IsClassMultiplicity (range ∘ β) (range ∘ γ) p t.1.1))
    (fun _ _ t => valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ γ) p t.1.1))
    (fun _ _ _ t => valueModTwo (IsTriangleMultiplicity p t.1.1))
    (fun t => valueModTwo_add (hab _) (ht _) (ht _) fun _ _ hm hn =>
      isTriangleMultiplicity_spliceFirst ha hb hc hm hn)
    (fun t => valueModTwo_add (hbc _) (ht _) (ht _) fun _ _ hm hn =>
      isTriangleMultiplicity_spliceSecond ha hb hc hm hn)
    (fun t => valueModTwo_add (ht _) (hac _) (ht _) fun _ _ hm hn =>
      isTriangleMultiplicity_spliceThird ha hb hc hm hn)
  simp only [mul_one, one_mul] at key
  have hdab := fun x' k => FurtherTheory.TriangleEdges.weightCount_one_eq_count hα hβ hαβ
    (fun k => ⟨(hat.off k).1, (hat.off k).2.1⟩) hat.nonneg_ab x x' k (hat.finite_ab x' k)
  have hdbc := fun y' k => FurtherTheory.TriangleEdges.weightCount_one_eq_count hβ hγ hβγ
    (fun k => ⟨(hat.off k).2.1, (hat.off k).2.2⟩) hat.nonneg_bc y y' k (hat.finite_bc y' k)
  have hdac := fun v' k => FurtherTheory.TriangleEdges.weightCount_one_eq_count hα hγ hαγ
    (fun k => ⟨(hat.off k).1, (hat.off k).2.2⟩) hat.nonneg_ac v' v k (hat.finite_ac v' k)
  have hT : ∀ x' y' v', (∀ k, Finite (MinusTriangle.LevelTriangle α β γ z K x' y' v' k)) → ∀ k,
      c x' y' v' k = FloerTheory.SignedRectangles.levelCount
        (fun _ : Weighted.Triangle α β γ K x' y' v' => (1 : ZMod 2))
        (fun t => IsTriangleMultiplicity z t.1.1) k := fun x' y' v' hf k => by
    have := hf k
    exact (MinusTriangle.triangleLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ hat.off x' y' v'
      k).trans FurtherTheory.TriangleEdges.finsum_one_eq_natCard.symm
  refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (convolve_congr_right (fun x' => ?_) n) (convolve_congr_left (fun x' => Or.inr fun k => ?_) n))
    (congrArg₂ (· + ·) (convolve_congr_right (fun y' => ?_) n)
      (convolve_congr_left (fun y' => Or.inr fun k => ?_) n))) (key.trans (congrArg₂ (· + ·)
        (convolve_congr_right (fun v' => Or.inr fun k => ?_) n)
        (convolve_congr_left (fun v' => ?_) n)))
  · by_cases h : ∀ k, pointDiscs α β z p Jab x x' k = 0
    · exact Or.inl h
    · obtain ⟨k, hk⟩ := not_forall.1 h
      exact Or.inr (hT x' y v fun _ =>
        hat.finite_first x' (nonempty_disc_of_weightDiscs_ne_zero hk) _)
  · exact (hdab x' k).symm
  · by_cases h : ∀ k, pointDiscs β γ z p Jbc y y' k = 0
    · exact Or.inl h
    · obtain ⟨k, hk⟩ := not_forall.1 h
      exact Or.inr (hT x y' v fun _ =>
        hat.finite_second y' (nonempty_disc_of_weightDiscs_ne_zero hk) _)
  · exact (hdbc y' k).symm
  · exact hdac v' k
  · by_cases h : ∀ k, pointDiscs α γ z p Jac v' v k = 0
    · exact Or.inl h
    · obtain ⟨k, hk⟩ := not_forall.1 h
      exact Or.inr fun k => (hT x y v' (fun _ =>
        hat.finite_third v' (nonempty_disc_of_weightDiscs_ne_zero hk) _) k).symm

end Leibniz

end FurtherTheory.RibbonMaps

end
