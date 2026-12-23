/-
Lemmas only: the signed hat complexes of a model of the surgery triangle modulo a prime.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.FieldRank
import Canon.Lemmas.FloerTheory.InfinityTriangle.Triangular
import Canon.Lemmas.FloerTheory.Invariance.Proofs.SignedDiscs
import Canon.Lemmas.FloerTheory.SignedRectangles.Cancellation
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.ModelOrder
import Canon.Lemmas.FurtherProofs.SignedTriangle.Proofs.ModelTriangle
import Canon.Lemmas.FurtherProofs.SignedTriangle.Proofs.PairDomains
import Canon.Lemmas.FurtherProofs.SignedTriangle.Proofs.UnitTriangles

/-!
# The hat inequality of a model quadruple

In a model of the surgery triangle the weighted counts of multiplicity zero are matrices: the discs
of the three pairs, the triangles at the two tops and the rectangles at both.  They are a triangular
triangle of complexes, so modulo a prime the homology of the middle pair is at most as large as
those of the outer two together (Ozsváth and Szabó, *Holomorphic disks and three-manifold
invariants: properties and applications*, Theorem 9.12, with signs).

## Main definitions

* `FurtherProofs.LensSpaceIntegral.HasHatTriangle`: the inequality at one quadruple.

## Main results

* `FurtherProofs.LensSpaceIntegral.signedDiscs_zero`: the discs of multiplicity zero.
* `FurtherProofs.LensSpaceIntegral.rank_add_le_of_model`: the ranks of the three pairs.
* `FurtherProofs.LensSpaceIntegral.hasHatTriangle_of_counts`: the inequality.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery
open FloerTheory.TriangleLevels (signedDiscs)
open FloerTheory.SignedRectangles FurtherProofs.SignedTriangle
open FarFloer.LensSpace (reduceMod)
open FarFloer.Signs (IsBlockedClass blockedDifferential)
open FarFloer.ContactIndependence (TriangleOrientation)

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

section Counts

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N} (hab : a ≠ b) [Subsingleton (Fin D.k)]
  (m : Fin D.k)
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (os : CoherentOrientation 𝒥 (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)))
  (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))

/-- **The signed discs of multiplicity zero** are those of the hat complex of the pair. -/
theorem signedDiscs_zero (x y : D.Generator a b)
    (hfin : Finite (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) J x y 0)) :
    signedDiscs os J (D.w m) x y 0 =
      os.signedCount J x y (IsBlockedClass (D.pair a b hab) ∅ x y) := by
  classical
  have hiff : ∀ φ : Degeneration.Cls (D.curve a) (D.curve b) x y,
      IsBlockedClass (D.pair a b hab) ∅ x y φ ↔
        IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ 1 ∧
          IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) φ 0 := fun φ =>
    ⟨fun h => ⟨by
        obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := D.pair a b hab) φ
        exact h.1 μ hμ ▸ hμ, (h.2.1 m 0).2 rfl⟩, fun h =>
      ⟨fun μ h' => (TR.existsUnique_isMaslovIndex (D := D.pair a b hab) φ).unique h' h.1,
        fun i k => Subsingleton.elim m i ▸
          ⟨fun h' => (Degeneration.existsUnique_mult φ ((D.pair a b hab).w_notMem m)).unique h' h.2,
            fun e => e ▸ h.2⟩, fun p hp => absurd hp (Finset.notMem_empty p)⟩⟩
  let g : Degeneration.Cls (D.curve a) (D.curve b) x y ×
      Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → ℤ := fun p =>
    if IsBlockedClass (D.pair a b hab) ∅ x y p.1 ∧ p.2 ∈ Degeneration.Orbits _ _ J p.1 then
      os.diskSign J p.1 p.2 else 0
  let T := {p : Degeneration.Cls (D.curve a) (D.curve b) x y ×
      Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
    IsBlockedClass (D.pair a b hab) ∅ x y p.1 ∧ p.2 ∈ Degeneration.Orbits _ _ J p.1}
  let e : DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) J x y 0 ≃ T :=
    { toFun := fun t => ⟨(t.1.1.1, t.1.2.1), (hiff _).2 ⟨t.1.1.2, t.2⟩, t.1.2.2⟩
      invFun := fun p => ⟨⟨⟨p.1.1, ((hiff _).1 p.2.1).1⟩, p.1.2, p.2.2⟩, ((hiff _).1 p.2.1).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hT : T.Finite := Finite.of_equiv _ e
  have hg : support g ⊆ T := fun p hp => by_contra fun h => hp (if_neg h)
  calc signedDiscs os J (D.w m) x y 0
      = ∑ᶠ p : T, g p.1 := by
        rw [← finsum_comp_equiv e]
        exact finsum_congr fun t => (if_pos (e t).2).symm
    _ = ∑ᶠ p, g p := by
        rw [finsum_set_coe_eq_finsum_mem, ← finsum_mem_inter_support, inter_eq_right.2 hg,
          finsum_mem_support]
    _ = ∑ᶠ φ, ∑ᶠ O, g (φ, O) := finsum_curry g (hT.subset hg)
    _ = _ := finsum_congr fun φ => by
        split_ifs with h
        · rw [finsum_mem_def]
          exact finsum_congr fun O => by
            rw [indicator_apply]
            exact if_congr (and_iff_right h) rfl rfl
        · exact finsum_eq_zero_of_forall_eq_zero fun O => if_neg fun h' => h h'.1

end Counts

/-- The rank of a matrix is that of an endomorphism with its entries. -/
theorem rank_eq_finrank_range {G K : Type*} [Fintype G] [Field K] {A : Matrix G G K}
    (f : (G →₀ K) →ₗ[K] (G →₀ K)) (h : ∀ x y, A y x = f (Finsupp.single x 1) y) :
    A.rank = Module.finrank K (LinearMap.range f) := by
  classical
  rw [A.rank_eq_finrank_range_toLin Finsupp.basisSingleOne Finsupp.basisSingleOne,
    show A = LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne f from
      Matrix.ext fun y x => by simp [LinearMap.toMatrix_apply, h], Matrix.toLin_toMatrix]

/-- The matrix of the counts of multiplicity zero. -/
def atZero {A B K : Type*} (c : A → B → ℤ → K) : Matrix B A K :=
  Matrix.of fun y x => c x y 0

/-- Counts of multiplicity zero convolve as matrices. -/
theorem convolve_zero {A B C K : Type*} [Fintype B] [CommRing K] (c : A → B → ℤ → K)
    (d : B → C → ℤ → K) (x : A) (z : C) :
    FlavourLevels.convolve c d x z 0 = (atZero d * atZero c) z x := by
  simp [FlavourLevels.convolve, finsum_eq_sum_of_fintype, Matrix.mul_apply, atZero, mul_comm]

section Rescale

variable {G K : Type*} [Fintype G] [Field K] (ρ : G → Kˣ) {c c' : G → G → ℤ → K}
  (h : ∀ x y n, c' x y n = ρ y * ↑(ρ x)⁻¹ * c x y n)
include h

/-- Rescaled generators keep the rank of the counts of multiplicity zero. -/
theorem rank_atZero_rescale : (atZero c').rank = (atZero c).rank := by
  classical
  have hd : ∀ u : G → Kˣ, IsUnit (Matrix.diagonal fun x => (u x : K)).det := fun u => by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.2 fun x => (u x).isUnit
  rw [show atZero c' = Matrix.diagonal (fun x => (ρ x : K)) * atZero c *
      Matrix.diagonal (fun x => ((ρ x)⁻¹ : Kˣ) : G → K) from Matrix.ext fun y x => by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, atZero, Matrix.of_apply, h]
    exact mul_right_comm _ _ _, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hd fun x => (ρ x)⁻¹),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hd ρ)]

/-- Rescaled generators keep the square zero of the counts of multiplicity zero. -/
theorem atZero_rescale_mul_self (h0 : atZero c * atZero c = 0) : atZero c' * atZero c' = 0 := by
  ext z x
  have h1 : ∑ y, c y z 0 * c x y 0 = 0 := congrFun (congrFun h0 z) x
  rw [Matrix.mul_apply, Matrix.zero_apply, ← mul_zero ((ρ z : K) * ↑(ρ x)⁻¹), ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [atZero, Matrix.of_apply, h]
  have := (ρ y).inv_mul
  linear_combination (ρ z * c y z 0 * ↑(ρ x)⁻¹ * c x y 0) * this

end Rescale

section Pair

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N} (hab : a ≠ b) [Subsingleton (Fin D.k)]
  (m : Fin D.k)
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (os : CoherentOrientation 𝒥 (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)))
  (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))

/-- The rank of the hat differential modulo a number is that of the matrix of discs of
multiplicity zero. -/
theorem rank_signedDiscs_zero [Fintype (D.Generator a b)] (q : ℕ) [Fact q.Prime]
    (hfin : ∀ x y k, Finite (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) J x y k)) :
    (atZero fun x y k => (signedDiscs os J (D.w m) x y k : ZMod q)).rank =
      Module.finrank (ZMod q) (LinearMap.range (reduceMod (blockedDifferential
        (D := D.pair a b hab) ∅ os J) q)) :=
  rank_eq_finrank_range _ fun x y => by
    rw [FarFloer.LensSpace.reduceMod_single_apply,
      FarFloer.Signs.blockedDifferential_single_apply, atZero, Matrix.of_apply,
      signedDiscs_zero hab m os J x y (hfin x y 0)]

end Pair

/-- The discs of multiplicity zero of an admissible pair with one basepoint have square zero. -/
theorem signedDiscs_zero_mul_self [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {a b : Fin N} {hab : a ≠ b} (hk : D.k = 1) (m : Fin D.k)
    [Fintype (D.Generator a b)] (hadm : (D.pair a b hab).IsAdmissible) {J : D.PathOn}
    (hJ : Δ.IsRegularPath 3 a b hab J) (q : ℕ)
    (os : CoherentOrientation {P : D.PathOn | (Δ.pairData a b hab).IsPath P}
      (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))) :
    (atZero fun x y k => (signedDiscs os J (D.w m) x y k : ZMod q)) *
      (atZero fun x y k => (signedDiscs os J (D.w m) x y k : ZMod q)) = 0 := by
  ext z x
  have h := congrFun (congrFun (congrFun (FloerTheory.convolve_signedDiscs_self_eq_zero
    (Δ.pairData a b hab) hk hJ.path m os hJ.isMinusRegular (fun _ h => h)
    (FlavourLevels.isClassClosed_univ _)
    (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ)) ⟨x, trivial⟩) ⟨z, trivial⟩) 0
  have h' : ∑ y : D.Generator a b, signedDiscs os J (D.w m) x y 0 *
      signedDiscs os J (D.w m) y z 0 = 0 := by
    refine Eq.trans ?_ h
    simp only [FlavourLevels.convolve, Finset.Icc_self, Finset.sum_singleton, sub_zero]
    rw [← finsum_eq_sum_of_fintype]
    exact finsum_eq_of_bijective (fun y => ⟨y, trivial⟩)
      (Equiv.Set.univ (D.Generator a b)).symm.bijective fun y => rfl
  have h'' := congrArg (Int.cast : ℤ → ZMod q) h'
  push_cast at h''
  rw [Matrix.mul_apply, Matrix.zero_apply, ← h'']
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M)

/-- At paths with any generic properties some systems of the pairs of the first family have, modulo
`q`, a hat homology of the middle pair at most as large as those of the outer two together. -/
def HasHatTriangle (q : ℕ) : Prop :=
  ∀ R₁ R₂ R₃ : M.PathOn → Prop, (Δ.pairData 0 1 (by decide)).HoldsForGenericPath R₁ →
    (Δ.pairData 0 2 (by decide)).HoldsForGenericPath R₂ →
    (Δ.pairData 0 3 (by decide)).HoldsForGenericPath R₃ →
    ∃ J₁ J₂ J₃ : M.PathOn, R₁ J₁ ∧ R₂ J₂ ∧ R₃ J₃ ∧
      ∃ (o₁ : CoherentOrientation {J : M.PathOn | (Δ.pairData 0 1 (by decide)).IsPath J}
          (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1)))
        (o₂ : CoherentOrientation {J : M.PathOn | (Δ.pairData 0 2 (by decide)).IsPath J}
          (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 2)))
        (o₃ : CoherentOrientation {J : M.PathOn | (Δ.pairData 0 3 (by decide)).IsPath J}
          (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 3))),
        Nat.card (M.Generator 0 2) +
            2 * (Module.finrank (ZMod q) (LinearMap.range (reduceMod (blockedDifferential
                (D := M.pair 0 1 (by decide)) ∅ o₁ J₁) q)) +
              Module.finrank (ZMod q) (LinearMap.range (reduceMod (blockedDifferential
                (D := M.pair 0 3 (by decide)) ∅ o₃ J₃) q))) ≤
          Nat.card (M.Generator 0 1) + Nat.card (M.Generator 0 3) +
            2 * Module.finrank (ZMod q) (LinearMap.range (reduceMod (blockedDifferential
              (D := M.pair 0 2 (by decide)) ∅ o₂ J₂) q))

section Model

variable {Δ} {e : ℕ}
  {c : Fin e → Circle → M.Surface} {Q₀ K₀ : Set M.Surface} {circ : M.Surface → Fin M.d}
  {lo hi : M.Surface → ℝ} {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}
  (H : TriangleModel Δ c Q₀ K₀ circ lo hi ch q z O θ θ' g) (hk : M.k = 1) (hadm : M.IsAdmissible)
  (m : Fin M.k) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 4 → Fin 4 → M.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hgood : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b))
  {L₁ L₂ L₃ L₄ : M.FamilyOn}
  (hL₁ : Δ.IsRegularFamily p J 0 1 2 L₁) (hL₂ : Δ.IsRegularFamily p J 0 2 3 L₂)
  (hL₃ : Δ.IsRegularFamily p J 1 2 3 L₃) (hL₄ : Δ.IsRegularFamily p J 0 1 3 L₄)
  {o01 : CoherentOrientation {P : M.PathOn | (Δ.pairData 0 1 (by decide)).IsPath P}
    (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))}
  {o02 : CoherentOrientation {P : M.PathOn | (Δ.pairData 0 2 (by decide)).IsPath P}
    (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 2))}
  {o03 : CoherentOrientation {P : M.PathOn | (Δ.pairData 0 3 (by decide)).IsPath P}
    (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 3))}
  {o12 : CoherentOrientation {P : M.PathOn | (Δ.pairData 1 2 (by decide)).IsPath P}
    (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2))}
  {o23 : CoherentOrientation {P : M.PathOn | (Δ.pairData 2 3 (by decide)).IsPath P}
    (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3))}
  {o13 : CoherentOrientation {P : M.PathOn | (Δ.pairData 1 3 (by decide)).IsPath P}
    (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 3))}
  {𝒦₁ 𝒦₂ 𝒦₃ 𝒦₄ : Set (EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ)
    (SymmetricProductSpace M.Surface M.d))}
  {G₁ G₄ : Set (M.Generator 0 1)} {G₂ : Set (M.Generator 0 2)} {G₃ : Set (M.Generator 1 2)}
  (o012 : TriangleOrientation o01 o12 o02 (J 0 1) (J 1 2) (J 0 2) 𝒦₁ G₁)
  (o023 : TriangleOrientation o02 o23 o03 (J 0 2) (J 2 3) (J 0 3) 𝒦₂ G₂)
  (o123 : TriangleOrientation o12 o23 o13 (J 1 2) (J 2 3) (J 1 3) 𝒦₃ G₃)
  (o013 : TriangleOrientation o01 o13 o03 (J 0 1) (J 1 3) (J 0 3) 𝒦₄ G₄)
  (hm₁ : L₁ ∈ 𝒦₁) (hm₂ : L₂ ∈ 𝒦₂) (hm₃ : L₃ ∈ 𝒦₃) (hm₄ : L₄ ∈ 𝒦₄)
  {K : Type*} [Field K] {ι : Type*} [Fintype ι] (u : ι → Kˣ) {P Q : ι → M.Surface}
  (hP : ∀ b a k, P b ∉ range (M.curve a k)) (hQ : ∀ b a k, Q b ∉ range (M.curve a k))
include H hk hadm hp hp' hJ hgood hL₁ hL₂ hL₃ hL₄ hm₁ hm₂ hm₃ hm₄ hP hQ

/-- **The rank of the middle hat complex of a model is at least those of the outer two.** -/
theorem rank_add_le_of_model
    [Fintype (M.Generator 0 1)] [Fintype (M.Generator 0 2)] [Fintype (M.Generator 0 3)]
    (hnull : ∀ a : Fin 4, a ≠ 0 → ∀ f : M.Surface → ℤ, IsPeriodicDomain univ
      (circleSet (M.curve 0)) (circleSet (M.curve a)) (range M.w) f →
        ∀ p ∉ circleSet (M.curve 0) ∪ circleSet (M.curve a), f p = 0)
    (hθ : ∀ y k, weightedDiscs u P Q o12 (J 1 2) (M.w m) θ y k = 0)
    (hθ' : ∀ y k, weightedDiscs u P Q o23 (J 2 3) (M.w m) θ' y k = 0)
    (hprod : ∀ y k, weightedTriangles u P Q o123 L₃ (M.w m) θ θ' y k = 0)
    (hdiag₁ : ∀ x, Nat.card (MinusTriangle.LevelTriangle (M.curve 0) (M.curve 1) (M.curve 2)
      (M.w m) L₁ x θ (g (Sum.inl x)) 0) = 1)
    (hdiag₂ : ∀ y, Nat.card (MinusTriangle.LevelTriangle (M.curve 0) (M.curve 2) (M.curve 3)
      (M.w m) L₂ (g (Sum.inr y)) θ' y 0) = 1)
    (hsums : ∃ (σ : ℝ → ℝ) (T a b : ℝ) (Jr : _) (r : _) (κ : M.Generator 0 1 → ℤ)
      (κ' : M.Generator 0 1 → M.Generator 1 2 → ℤ) (μ : M.Generator 0 1 → ℤ),
      IsRegularPlumbing Δ p 0 1 2 3 J L₁ L₂ L₃ L₄ 0 σ T a b Jr ∧
      ∀ x v, HasClassSumsAt J L₁ L₂ L₃ L₄ Jr m 0
        (fun x y t => o01.diskSign (x := x) (y := y) (J 0 1) t.1.1 t.2.1)
        (fun x y t => o12.diskSign (x := x) (y := y) (J 1 2) t.1.1 t.2.1)
        (fun x y t => o23.diskSign (x := x) (y := y) (J 2 3) t.1.1 t.2.1)
        (fun x y t => o03.diskSign (x := x) (y := y) (J 0 3) t.1.1 t.2.1)
        (fun x y v t => o012.triangleSign (x := x) (y := y) (v := v) L₁ t.1.1 t.2.1)
        (fun x y v t => o023.triangleSign (x := x) (y := y) (v := v) L₂ t.1.1 t.2.1)
        (fun x y v t => o123.triangleSign (x := x) (y := y) (v := v) L₃ t.1.1 t.2.1)
        (fun x y v t => o013.triangleSign (x := x) (y := y) (v := v) L₄ t.1.1 t.2.1)
        r κ κ' μ x θ θ' v)
    (sqA : (atZero fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K)) *
      (atZero fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K)) = 0)
    (sqB : (atZero fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K)) *
      (atZero fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K)) = 0) :
    (atZero fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K)).rank +
        (atZero fun x y k => (signedDiscs o03 (J 0 3) (M.w m) x y k : K)).rank ≤
      (atZero fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K)).rank := by
  classical
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h02 := h01.trans h12
  have h13 := h12.trans h23
  have h03 := h02.trans h23
  have : Finite (M.Generator 1 2) := (M.pair 1 2 h12.ne).finite_generator
  have : Finite (M.Generator 2 3) := (M.pair 2 3 h23.ne).finite_generator
  have e₁ := (FloerTheory.TriangleLevels.levelEnds_and_signedLeibniz Δ h01.ne h12.ne h02.ne hp hp'
    hL₁ hk m o012 hm₁ (hgood 0 1 h01) (hgood 1 2 h12) (hgood 0 2 h02) hadm).1
  have e₂ := (FloerTheory.TriangleLevels.levelEnds_and_signedLeibniz Δ h02.ne h23.ne h03.ne hp hp'
    hL₂ hk m o023 hm₂ (hgood 0 2 h02) (hgood 2 3 h23) (hgood 0 3 h03) hadm).1
  have e₃ := (FloerTheory.TriangleLevels.levelEnds_and_signedLeibniz Δ h12.ne h23.ne h13.ne hp hp'
    hL₃ hk m o123 hm₃ (hgood 1 2 h12) (hgood 2 3 h23) (hgood 1 3 h13) hadm).1
  have e₄ := (FloerTheory.TriangleLevels.levelEnds_and_signedLeibniz Δ h01.ne h13.ne h03.ne hp hp'
    hL₄ hk m o013 hm₄ (hgood 0 1 h01) (hgood 1 3 h13) (hgood 0 3 h03) hadm).1
  obtain ⟨ρA, hρA⟩ := exists_weightedDiscs_eq (u := u) (P := P) (Q := Q) h01.ne m
    (hnull 1 h01.ne') hP hQ o01 (J := J 0 1) e₁.finite_ab
  obtain ⟨ρB, hρB⟩ := exists_weightedDiscs_eq (u := u) (P := P) (Q := Q) h02.ne m
    (hnull 2 h02.ne') hP hQ o02 (J := J 0 2) e₁.finite_ac
  obtain ⟨ρC, hρC⟩ := exists_weightedDiscs_eq (u := u) (P := P) (Q := Q) h03.ne m
    (hnull 3 h03.ne') hP hQ o03 (J := J 0 3) e₂.finite_ac
  obtain ⟨σ, T, a, b, Jr, r, κ, κ', μ, hPl, hcls⟩ := hsums
  obtain ⟨r₀, hr₀, low₁, low₂, lowd, lowh⟩ := exists_modelOrder H m
  obtain ⟨T₁, -, hT₁⟩ := hL₁.2
  obtain ⟨T₂, -, hT₂⟩ := hL₂.2
  rw [← rank_atZero_rescale ρA (c := fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K))
      (c' := weightedDiscs u P Q o01 (J 0 1) (M.w m)) hρA,
    ← rank_atZero_rescale ρB (c := fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K))
      (c' := weightedDiscs u P Q o02 (J 0 2) (M.w m)) hρB,
    ← rank_atZero_rescale ρC (c := fun x y k => (signedDiscs o03 (J 0 3) (M.w m) x y k : K))
      (c' := weightedDiscs u P Q o03 (J 0 3) (M.w m)) hρC]
  refine FloerTheory.InfinityTriangle.rank_add_rank_le_of_triangular (RingHom.id K) (RingHom.id K) g
    r₀ (DA := atZero (weightedDiscs u P Q o01 (J 0 1) (M.w m)))
    (DB := atZero (weightedDiscs u P Q o02 (J 0 2) (M.w m)))
    (DC := atZero (weightedDiscs u P Q o03 (J 0 3) (M.w m)))
    (F := atZero fun x v => weightedTriangles u P Q o012 L₁ (M.w m) x θ v)
    (G := atZero fun x v => weightedTriangles u P Q o023 L₂ (M.w m) x θ' v)
    (H := atZero (-fun x v => weightedRectangles u P Q r (M.w m) x θ θ' v))
    (atZero_rescale_mul_self ρA hρA sqA) (atZero_rescale_mul_self ρB hρB sqB)
    (Matrix.ext fun y x => ?_) (Matrix.ext fun y x => ?_) (Matrix.ext fun y x => ?_)
    (fun x => (isUnit_weightedTriangles_zero u P Q Δ h01.ne h12.ne h02.ne hp hp' (hgood 0 1 h01)
      (hgood 1 2 h12) (hgood 0 2 h02) hL₁ m o012 hm₁ (hdiag₁ x)).ne_zero)
    (fun x x' hne (hx : weightedTriangles u P Q o012 L₁ (M.w m) x θ (g (Sum.inl x')) 0 ≠ 0) =>
      low₁ _ _ _ T₁ L₁ hT₁ x x' hne
      (FloerTheory.TriangleLevels.nonempty_of_triangleWeightCount_ne_zero hx))
    (fun y => (isUnit_weightedTriangles_zero u P Q Δ h02.ne h23.ne h03.ne hp hp' (hgood 0 2 h02)
      (hgood 2 3 h23) (hgood 0 3 h03) hL₂ m o023 hm₂ (hdiag₂ y)).ne_zero)
    (fun y y' hne (hy : weightedTriangles u P Q o023 L₂ (M.w m) (g (Sum.inr y)) θ' y' 0 ≠ 0) =>
      low₂ _ _ _ T₂ L₂ hT₂ y y' hne
      (FloerTheory.TriangleLevels.nonempty_of_triangleWeightCount_ne_zero hy))
    (fun y x hx => lowd (J 0 2) (hgood 0 2 h02).path x y ?_) fun x y hxy => ?_
  · rw [← convolve_zero, ← convolve_zero]
    exact (congrFun (congrFun (congrFun (convolve_weightedTriangles_comm u Δ h01.ne h12.ne
      h02.ne hp hp' (hgood 0 1 h01) (hgood 1 2 h12) (hgood 0 2 h02) hL₁ hk m o012 hm₁ hP hQ hadm
      hθ) x) y) 0).symm
  · rw [← convolve_zero, ← convolve_zero]
    exact (congrFun (congrFun (congrFun (convolve_weightedTriangles_comm u Δ h02.ne h23.ne
      h03.ne hp hp' (hgood 0 2 h02) (hgood 2 3 h23) (hgood 0 3 h03) hL₂ hk m o023 hm₂ hP hQ hadm
      hθ') x) y) 0).symm
  · rw [Matrix.add_apply, ← convolve_zero, ← convolve_zero, ← convolve_zero]
    exact convolve_eq_add_of_rows
      (cA := weightedDiscs u P Q o01 (J 0 1) (M.w m))
      (cB := weightedDiscs u P Q o12 (J 1 2) (M.w m))
      (cC := weightedDiscs u P Q o23 (J 2 3) (M.w m))
      (cV := weightedDiscs u P Q o03 (J 0 3) (M.w m))
      (N₁ := weightedTriangles u P Q o012 L₁ (M.w m))
      (N₂ := weightedTriangles u P Q o023 L₂ (M.w m))
      (N₃ := weightedTriangles u P Q o123 L₃ (M.w m))
      (N₄ := weightedTriangles u P Q o013 L₄ (M.w m))
      (H := weightedRectangles u P Q r (M.w m))
      (κ := fun x => (κ x : K)) (κ' := fun x y => (κ' x y : K)) (μ := fun x => (μ x : K))
      hθ hθ' hprod (convolve_weighted_assoc u hp hp' hadm hJ hgood
      h01 h12 h23 hL₁ hL₂ hL₃ hL₄ m hPl e₁ e₂ e₃ e₄ hP hQ (hcls x y) le_rfl)
  · by_contra hne
    rw [not_nonempty_iff] at hne
    exact hx (finsum_of_isEmpty _)
  · refine lowh _ _ Jr hPl.family x y ?_
    by_contra hne
    refine hxy (neg_eq_zero.2 (@finsum_of_isEmpty _ _ _ ⟨fun t => hne ⟨t.1, t.2⟩⟩ _))

end Model

variable {Δ} [Fact (1 ≤ (3 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))] {e : ℕ}
  {c : Fin e → Circle → M.Surface} {Q₀ K₀ : Set M.Surface}
  {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
  {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q₀ : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}

/-- **The hat inequality of a model from its weighted counts.** -/
theorem hasHatTriangle_of_counts (H : TriangleModel Δ c Q₀ K₀ circ lo hi ch q₀ z O θ θ' g)
    (hk : M.k = 1) (hadm : M.IsAdmissible) (m : Fin M.k)
    (hpairs : ∀ j (hj : (0 : Fin 4) ≠ j), ∃ N : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) N.carrier ∧ (M.pair 0 j hj).IsDiagramOf N.orientation)
    {q : ℕ} (hq : q.Prime) (hcounts : HasModelCounts Δ θ θ' g m q) : HasHatTriangle Δ q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have h₁ : (0 : Fin 4) ≠ 1 := by decide
  have h₂ : (0 : Fin 4) ≠ 2 := by decide
  have h₃ : (0 : Fin 4) ≠ 3 := by decide
  have : Finite (M.Generator 0 1) := (M.pair 0 1 h₁).finite_generator
  have : Finite (M.Generator 0 2) := (M.pair 0 2 h₂).finite_generator
  have : Finite (M.Generator 0 3) := (M.pair 0 3 h₃).finite_generator
  have := Fintype.ofFinite (M.Generator 0 1)
  have := Fintype.ofFinite (M.Generator 0 2)
  have := Fintype.ofFinite (M.Generator 0 3)
  intro R₁ R₂ R₃ hR₁ hR₂ hR₃
  obtain ⟨I, -, o₁, o₂, o₃, hc⟩ := hcounts
  obtain ⟨i, J, -, hR, hJ, hgood, L₁, L₂, L₃, L₄, o12, o23, o13, h⟩ :=
    hc univ Filter.univ_mem R₁ R₂ R₃ hR₁ hR₂ hR₃
  obtain ⟨_, _, _, _, _, _, _, _, o012, o023, o123, o013, h⟩ := h
  obtain ⟨ι, _, u, P, Q, hL, hm, hPQ, hθ, hθ', hprod, hd₁, hd₂, hsums⟩ := h
  refine ⟨J 0 1, J 0 2, J 0 3, hR.1, hR.2.1, hR.2.2, o₁ i, o₂ i, o₃ i, ?_⟩
  have hle := rank_add_le_of_model H hk hadm m (p := 4) (by norm_num) ENNReal.ofNat_ne_top hJ
    (fun a b h => (hgood a b h).1) hL.1 hL.2.1 hL.2.2.1 hL.2.2.2 o012 o023 o123 o013 hm.1 hm.2.1
    hm.2.2.1 hm.2.2.2 u hPQ.1 hPQ.2
    (fun a ha f hf => let ⟨_, hN, hD⟩ := hpairs a ha.symm; periodicDomain_eq_zero_pair hk hD hN hf)
    hθ hθ' hprod hd₁ hd₂ (hsums 0)
    (signedDiscs_zero_mul_self Δ hk m (hadm.pair h₁) (hgood 0 1 (by decide)).2 q (o₁ i))
    (signedDiscs_zero_mul_self Δ hk m (hadm.pair h₂) (hgood 0 2 (by decide)).2 q (o₂ i))
  have hfin : ∀ (j : Fin 4) (hj : 0 < j) (x y : M.Generator 0 j) (k : ℤ),
      Finite (DiscLevels.LevelDisc (M.curve 0) (M.curve j) (M.w m) (J 0 j) x y k) :=
    fun j hj => Δ.finite_levelDisc (p := 4) (by norm_num) ENNReal.ofNat_ne_top hk m hadm hj.ne
      (hgood 0 j hj).1
  rw [rank_signedDiscs_zero h₁ m (o₁ i) (J 0 1) q (hfin 1 (by decide)),
    rank_signedDiscs_zero h₂ m (o₂ i) (J 0 2) q (hfin 2 (by decide)),
    rank_signedDiscs_zero h₃ m (o₃ i) (J 0 3) q (hfin 3 (by decide))] at hle
  have hcard := Nat.card_congr g
  rw [Nat.card_sum] at hcard
  omega

end FurtherProofs.LensSpaceIntegral

end
