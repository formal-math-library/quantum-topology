/-
Lemmas only: signed counts of discs and triangles of each multiplicity obey the Leibniz rule.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.SignedConfigurations
import Canon.Lemmas.FloerTheory.TriangleLevels.WeightedFibres
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Flavours.SignedPairCounts

/-!
# The signed Leibniz rule at every multiplicity

Weight the discs and the rigid triangles of each multiplicity at a point.  When the weights of
the configurations over each class of index one add up to zero, the weighted counts obey the
Leibniz rule with the multiplicities adding up, and against a cycle at the middle corner the
counts of triangles commute with those of the discs.  At good paths and a regular family of an
admissible diagram with one basepoint the signs are such weights (Ozsváth and Szabó,
Theorem 8.12, with signs).

## Main definitions

* `FurtherTheory.TriangleLevels.triangleWeightCount`: the weighted count of one multiplicity.
* `FurtherTheory.TriangleLevels.LevelEndsAt`: what the rule at one triple of corners uses.
* `FloerTheory.TriangleLevels.signedDiscs`, `FloerTheory.TriangleLevels.signedTriangles`: the signed
  counts.

## Main results

* `FurtherTheory.TriangleLevels.convolve_weightCounts`: the Leibniz rule of weights.
* `FloerTheory.TriangleLevels.signedLeibniz_of_levelEndsAt`: the rule at good paths and families
  where the levels about the corners are finite.
* `FloerTheory.TriangleLevels.levelEnds_and_signedLeibniz`: the rule on admissible diagrams.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.TriangleLevels

open FloerTheory FloerTheory.TriangleLevels
open FarFloer.Signs

section Weights

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {p : S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {R : Type*} [CommRing R]

/-- The sum of the weights of the rigid triangles of multiplicity `n` at the point. -/
def triangleWeightCount (s : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ),
      MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 → R)
    (p : S) (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) : R :=
  ∑ᶠ t : MinusTriangle.LevelTriangle α β γ p K x y v n, s x y v t.1

variable (h : MinusTriangle.LevelEnds α β γ p Jab Jbc Jac K)
  {a : ∀ x x', Disc α β Jab x x' → R} {b : ∀ y y', Disc β γ Jbc y y' → R}
  {c : ∀ v v', Disc α γ Jac v v' → R}
  {s : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ),
    MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 → R}
  {κ : Gen α β → R}

variable (α β γ p Jab Jbc Jac K) in
/-- What the Leibniz rule at three corners uses: no negative multiplicity, finitely many discs of
each multiplicity at the corners and, where such a disc is, finitely many triangles of each
multiplicity beyond it. -/
structure LevelEndsAt (x : Gen α β) (y : Gen β γ) (v : Gen α γ) : Prop where
  /-- The point lies off the circles. -/
  off : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k)
  /-- The discs of the first pair are non-negative at the point. -/
  nonneg_ab : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') (n : ℤ),
    IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 n → 0 ≤ n
  /-- The discs of the second pair are non-negative at the point. -/
  nonneg_bc : ∀ (y y' : Gen β γ) (t : Disc β γ Jbc y y') (n : ℤ),
    IsClassMultiplicity (range ∘ β) (range ∘ γ) p t.1.1 n → 0 ≤ n
  /-- The discs of the third pair are non-negative at the point. -/
  nonneg_ac : ∀ (v v' : Gen α γ) (t : Disc α γ Jac v v') (n : ℤ),
    IsClassMultiplicity (range ∘ α) (range ∘ γ) p t.1.1 n → 0 ≤ n
  /-- The rigid triangles are non-negative at the point. -/
  nonneg : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ)
    (t : MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1) (n : ℤ),
    IsTriangleMultiplicity p t.1.1 n → 0 ≤ n
  /-- The discs from the first corner of each multiplicity are finitely many. -/
  finite_ab : ∀ x' n, Finite (DiscLevels.LevelDisc α β p Jab x x' n)
  /-- The discs from the second corner of each multiplicity are finitely many. -/
  finite_bc : ∀ y' n, Finite (DiscLevels.LevelDisc β γ p Jbc y y' n)
  /-- The discs to the third corner of each multiplicity are finitely many. -/
  finite_ac : ∀ v' n, Finite (DiscLevels.LevelDisc α γ p Jac v' v n)
  /-- So are the triangles beyond a disc from the first corner. -/
  finite_first : ∀ x', Nonempty (Disc α β Jab x x') →
    ∀ n, Finite (MinusTriangle.LevelTriangle α β γ p K x' y v n)
  /-- So are the triangles beyond a disc from the second corner. -/
  finite_second : ∀ y', Nonempty (Disc β γ Jbc y y') →
    ∀ n, Finite (MinusTriangle.LevelTriangle α β γ p K x y' v n)
  /-- So are the triangles beyond a disc to the third corner. -/
  finite_third : ∀ v', Nonempty (Disc α γ Jac v' v) →
    ∀ n, Finite (MinusTriangle.LevelTriangle α β γ p K x y v' n)

/-- A multiplicity with a weighted count that is not zero has a triangle. -/
theorem nonempty_of_triangleWeightCount_ne_zero {x : Gen α β} {y : Gen β γ} {v : Gen α γ} {n : ℤ}
    (hne : triangleWeightCount s p x y v n ≠ 0) :
    Nonempty (MinusTriangle.LevelTriangle α β γ p K x y v n) := by
  by_contra hc
  rw [not_nonempty_iff] at hc
  exact hne (finsum_of_isEmpty _)

variable (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
  [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)]
  {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
  (hat : LevelEndsAt α β γ p Jab Jbc Jac K x y v)

include hat hα hβ hγ hαβ hβγ hαγ

/-- **The Leibniz rule of weights**, where the weights over each class of index one of the
multiplicity add up to zero once they are finitely many. -/
theorem convolve_weightCounts (n : ℤ)
    (hsum : ∀ ψ, IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 →
      IsTriangleMultiplicity p ψ n →
      Finite {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t
        = ψ} →
      ∑ᶠ t : {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t
        = ψ}, configurationSign a b c s κ x y v t.1 = 0) :
    FlavourLevels.convolve (DiscLevels.weightCount' (fun _ _ t : _ => t.1.1) a p)
        (fun x' v => triangleWeightCount s p x' y v) x v n +
      κ x * FlavourLevels.convolve (DiscLevels.weightCount' (fun _ _ t : _ => t.1.1) b p)
        (fun y' v => triangleWeightCount s p x y' v) y v n =
      FlavourLevels.convolve (fun x v' => triangleWeightCount s p x y v')
        (DiscLevels.weightCount' (fun _ _ t : _ => t.1.1) c p) x v n := by
  classical
  have := Fintype.ofFinite (Gen α β)
  have := Fintype.ofFinite (Gen β γ)
  have := Fintype.ofFinite (Gen α γ)
  have h₁ : ∀ k, p ∉ (range ∘ α) k := fun k => (hat.off k).1
  have h₂ : ∀ k, p ∉ (range ∘ β) k := fun k => (hat.off k).2.1
  have h₃ : ∀ k, p ∉ (range ∘ γ) k := fun k => (hat.off k).2.2
  -- each kind of configuration of multiplicity `n`
  have e₁ := fun x' : Gen α β => finsum_mul_eq_sum_fibres
    (P := fun (t : Disc α β Jab x x') k => IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 k)
    (Q := fun (t : MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x'.1 y.1 v.1)
      k => IsTriangleMultiplicity p t.1.1 k)
    (S := fun t => IsTriangleMultiplicity p (spliceFirst t.1.1.1 t.2.1.1) n) (n := n)
    (fun t => CLS.existsUnique_hasClassMultiplicity h₁ h₂ t.1.1)
    (fun t => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t.1.1)
    (hat.nonneg_ab x x') (hat.nonneg x' y v) (fun _ => hat.finite_ab x') (hat.finite_first x')
    (fun t t' k m hk hm => by
      have := isTriangleMultiplicity_spliceFirst h₁ h₂ h₃ hk hm
      exact ⟨fun h' => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique this h',
        fun e => e ▸ this⟩)
    (a x x') (s x' y v)
  have e₂ := fun y' : Gen β γ => finsum_mul_eq_sum_fibres
    (P := fun (t : Disc β γ Jbc y y') k => IsClassMultiplicity (range ∘ β) (range ∘ γ) p t.1.1 k)
    (Q := fun (t : MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y'.1 v.1)
      k => IsTriangleMultiplicity p t.1.1 k)
    (S := fun t => IsTriangleMultiplicity p (spliceSecond t.1.1.1 t.2.1.1) n) (n := n)
    (fun t => CLS.existsUnique_hasClassMultiplicity h₂ h₃ t.1.1)
    (fun t => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t.1.1)
    (hat.nonneg_bc y y') (hat.nonneg x y' v) (fun _ => hat.finite_bc y')
    (hat.finite_second y')
    (fun t t' k m hk hm => by
      have := isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ hk hm
      exact ⟨fun h' => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique this h',
        fun e => e ▸ this⟩)
    (b y y') (s x y' v)
  have e₃ := fun v' : Gen α γ => finsum_mul_eq_sum_fibres
    (P := fun (t : MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v'.1)
      k => IsTriangleMultiplicity p t.1.1 k)
    (Q := fun (t : Disc α γ Jac v' v) k => IsClassMultiplicity (range ∘ α) (range ∘ γ) p t.1.1 k)
    (S := fun t => IsTriangleMultiplicity p (spliceThird t.1.1.1 t.2.1.1) n) (n := n)
    (fun t => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t.1.1)
    (fun t => CLS.existsUnique_hasClassMultiplicity h₁ h₃ t.1.1)
    (hat.nonneg x y v') (hat.nonneg_ac v' v) (hat.finite_third v') (fun _ => hat.finite_ac v')
    (fun t t' k m hk hm => by
      have := isTriangleMultiplicity_spliceThird h₁ h₂ h₃ hk hm
      exact ⟨fun h' => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique this h',
        fun e => e ▸ this⟩)
    (s x y v') (c v' v)
  let M := fun t : MinusTriangle.Configurations (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K
      x y v => IsTriangleMultiplicity p
        (MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t) n
  let σ := configurationSign a b c s κ x y v
  have : ∀ x' : Gen α β, Finite {f : Disc α β Jab x x' × MinusTriangle.RigidTriangles (range ∘ α)
      (range ∘ β) (range ∘ γ) K x'.1 y.1 v.1 // M (.inl (.inl ⟨x', f⟩))} := fun x' => (e₁ x').1
  have : ∀ y' : Gen β γ, Finite {f : Disc β γ Jbc y y' × MinusTriangle.RigidTriangles (range ∘ α)
      (range ∘ β) (range ∘ γ) K x.1 y'.1 v.1 // M (.inl (.inr ⟨y', f⟩))} := fun y' => (e₂ y').1
  have : ∀ v' : Gen α γ, Finite {f : MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β)
      (range ∘ γ) K x.1 y.1 v'.1 × Disc α γ Jac v' v // M (.inr ⟨v', f⟩)} := fun v' => (e₃ v').1
  obtain ⟨f₁, s₁⟩ := finsum_subtype_sigma (fun t => M (.inl (.inl t))) fun t => σ (.inl (.inl t))
  obtain ⟨f₂, s₂⟩ := finsum_subtype_sigma (fun t => M (.inl (.inr t))) fun t => σ (.inl (.inr t))
  obtain ⟨f₃, s₃⟩ := finsum_subtype_sigma (fun t => M (.inr t)) fun t => σ (.inr t)
  obtain ⟨f₁₂, s₁₂⟩ := finsum_subtype_sum (fun t => M (.inl t)) fun t => σ (.inl t)
  obtain ⟨f, stot⟩ := finsum_subtype_sum M σ
  -- the sum over the configurations is sorted by their classes
  have total : ∑ᶠ t : {t // M t}, σ t.1 = 0 := by
    have := Fintype.ofFinite {t // M t}
    let g := fun t : {t // M t} =>
      MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t.1
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image g)
      (g := g) fun t ht => Finset.mem_image_of_mem _ ht]
    refine Finset.sum_eq_zero fun ψ hψ => ?_
    obtain ⟨⟨t₀, ht₀⟩, -, rfl⟩ := Finset.mem_image.1 hψ
    have hidx : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) (g ⟨t₀, ht₀⟩) 1 := by
      rcases t₀ with ((t | t) | t)
      · exact Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
      · exact Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
      · exact Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
    rw [← hsum _ hidx ht₀ (Finite.of_injective
      (fun t => (⟨t.1, by show IsTriangleMultiplicity p _ n; rw [t.2]; exact ht₀⟩ : {t // M t}))
      fun t t' e => Subtype.ext (congrArg Subtype.val e :))]
    let e : {t : {t // M t} // g t = g ⟨t₀, ht₀⟩} ≃
        {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t =
          g ⟨t₀, ht₀⟩} :=
      { toFun := fun t => ⟨t.1.1, t.2⟩
        invFun := fun t => ⟨⟨t.1, by show IsTriangleMultiplicity p _ n; rw [t.2]; exact ht₀⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
    exact Finset.sum_subtype (p := fun t => g t = g ⟨t₀, ht₀⟩) _
      (fun t => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ t)) _
  rw [stot, s₁₂, s₁, s₂, s₃] at total
  have g₁ : ∀ x', (∑ᶠ f : {f : Disc α β Jab x x' × MinusTriangle.RigidTriangles (range ∘ α)
      (range ∘ β) (range ∘ γ) K x'.1 y.1 v.1 // M (.inl (.inl ⟨x', f⟩))},
      σ (.inl (.inl ⟨x', f.1⟩))) = ∑ k ∈ Finset.Icc 0 n,
        DiscLevels.weightCount' (fun _ _ t : _ => t.1.1) a p x x' k *
          triangleWeightCount s p x' y v (n - k) :=
    fun x' => (e₁ x').2
  have g₂ : ∀ y', (∑ᶠ f : {f : Disc β γ Jbc y y' × MinusTriangle.RigidTriangles (range ∘ α)
      (range ∘ β) (range ∘ γ) K x.1 y'.1 v.1 // M (.inl (.inr ⟨y', f⟩))},
      σ (.inl (.inr ⟨y', f.1⟩))) = κ x * ∑ k ∈ Finset.Icc 0 n,
        DiscLevels.weightCount' (fun _ _ t : _ => t.1.1) b p y y' k *
          triangleWeightCount s p x y' v (n - k) := fun y' => by
    refine Eq.trans ?_ (congrArg (κ x * ·) (e₂ y').2)
    exact (mul_finsum' _ _ (Set.toFinite _)).symm
  have g₃ : ∀ v', (∑ᶠ f : {f : MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
      x.1 y.1 v'.1 × Disc α γ Jac v' v // M (.inr ⟨v', f⟩)},
      σ (.inr ⟨v', f.1⟩)) = -∑ k ∈ Finset.Icc 0 n, triangleWeightCount s p x y v' k *
        DiscLevels.weightCount' (fun _ _ t : _ => t.1.1) c p v' v (n - k) := fun v' => by
    refine Eq.trans ?_ (congrArg Neg.neg (e₃ v').2)
    exact finsum_neg_distrib _
  simp only [g₁, g₂, g₃, Finset.sum_neg_distrib, ← Finset.mul_sum] at total
  simp only [FlavourLevels.convolve, finsum_eq_sum_of_fintype]
  linear_combination total

end Weights

end FurtherTheory.TriangleLevels
end
