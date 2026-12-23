/-
Lemmas only: the towers of the middle pair of a model quadruple, with coefficients in a finite
field.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Cancellation
import Canon.Lemmas.FloerTheory.SignedRectangles.HomotopyLimit
import Canon.Lemmas.FloerTheory.SignedRectangles.Rescaling
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.ModelOrder
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedAssociativity
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedCounts
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.RegionUnits

/-!
# The inequality of a model quadruple over a finite field

In a model of the surgery triangle let the two tops be weighted cycles whose weighted product
vanishes in every multiplicity, and let signs add up to zero over the classes of rectangles of each
truncation.  Then the weighted triangles at the tops are chain maps, the weighted rectangles of all
truncations give one null homotopy of their composite, and all of them are triangular at
multiplicity zero, with units at the copies.  As the weights are rescalings on the three pairs at
the first family, the towers of the middle pair are at most those of the outer two together
(Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, proof of Theorem 9.12, with signs).

## Main results

* `FloerTheory.SignedRectangles.isUnit_weightedTriangles_zero`: one triangle counts a unit.
* `FloerTheory.SignedRectangles.finrank_folded_le_add_of_model`: the inequality.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.GradedTower Module
open FloerTheory.TriangleLevels (signedDiscs)
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.SignedRectangles

section Unit

variable {N : ℕ} {D : MultiDiagram N} {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (u : ι → Rˣ) (P Q : ι → D.Surface)
  (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (m : Fin D.k)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)
include hij hjl hil hp hp' hJij hJjl hJil hK hK𝒦

/-- **One triangle counts a unit**, with weights. -/
theorem isUnit_weightedTriangles_zero {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (h : Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
      (D.curve l) (D.w m) K x y v 0) = 1) :
    IsUnit (weightedTriangles u P Q o K (D.w m) x y v 0) := by
  obtain ⟨hs, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  have : Unique (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v
    0) := uniqueOfSubsingleton t
  show IsUnit (∑ᶠ t : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y
    v 0, multiWeight u (fun e => IsTriangleMultiplicity (P e) t.1.1.1)
      (fun e => IsTriangleMultiplicity (Q e) t.1.1.1) *
      (o.triangleSign (x := x) (y := y) (v := v) K t.1.1.1 t.1.2.1 : R))
  rw [finsum_unique]
  refine IsUnit.mul (isUnit_multiWeight u _ _) ?_
  have h1 : IsUnit (o.triangleSign (x := x) (y := y) (v := v) K
      (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v
        0).1.1.1
      (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v
        0).1.2.1) :=
    Int.isUnit_iff.2 (FarFloer.Signs.triangleSign_eq_one_or o
      (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp'
        hJij.toIsRegularPath hJjl.toIsRegularPath hJil.toIsRegularPath
        hK o hK𝒦 (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m)
          K x y v 0).1.1.2 (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
          (D.curve l) (D.w m) K x y v 0).1.2.2))
  exact h1.map (Int.castRingHom R)

end Unit

variable {M : MultiDiagram 4} {Δ : MultiAnalyticData M} {e : ℕ}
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
  {K : Type*} [Field K] [Finite K] {ι : Type*} [Fintype ι] (u : ι → Kˣ) {P Q : ι → M.Surface}
  (hP : ∀ b a k, P b ∉ range (M.curve a k)) (hQ : ∀ b a k, Q b ∉ range (M.curve a k))
include H hk hadm hp hp' hJ hgood hL₁ hL₂ hL₃ hL₄ hm₁ hm₂ hm₃ hm₄ hP hQ

/-- **The towers of the middle pair are at most those of the outer two together.** -/
theorem finrank_folded_le_add_of_model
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
    (hsums : ∀ β : ℕ, ∃ (σ : ℝ → ℝ) (T a b : ℝ) (Jr : _) (r : _) (κ : M.Generator 0 1 → ℤ)
      (κ' : M.Generator 0 1 → M.Generator 1 2 → ℤ) (μ : M.Generator 0 1 → ℤ),
      IsRegularPlumbing Δ p 0 1 2 3 J L₁ L₂ L₃ L₄ β σ T a b Jr ∧
      ∀ x v, HasClassSumsAt J L₁ L₂ L₃ L₄ Jr m β
        (fun x y t => o01.diskSign (x := x) (y := y) (J 0 1) t.1.1 t.2.1)
        (fun x y t => o12.diskSign (x := x) (y := y) (J 1 2) t.1.1 t.2.1)
        (fun x y t => o23.diskSign (x := x) (y := y) (J 2 3) t.1.1 t.2.1)
        (fun x y t => o03.diskSign (x := x) (y := y) (J 0 3) t.1.1 t.2.1)
        (fun x y v t => o012.triangleSign (x := x) (y := y) (v := v) L₁ t.1.1 t.2.1)
        (fun x y v t => o023.triangleSign (x := x) (y := y) (v := v) L₂ t.1.1 t.2.1)
        (fun x y v t => o123.triangleSign (x := x) (y := y) (v := v) L₃ t.1.1 t.2.1)
        (fun x y v t => o013.triangleSign (x := x) (y := y) (v := v) L₄ t.1.1 t.2.1)
        r κ κ' μ x θ θ' v)
    {MA : M.Generator 0 1 → ℤ} {MB : M.Generator 0 2 → ℤ} {MC : M.Generator 0 3 → ℤ}
    (hA : IsGradedBy (fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K)) MA)
    (hB : IsGradedBy (fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K)) MB)
    (hC : IsGradedBy (fun x y k => (signedDiscs o03 (J 0 3) (M.w m) x y k : K)) MC)
    (sqA : ∀ v, foldedDifferential (fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K))
      (foldedDifferential (fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K)) v) = 0)
    (sqB : ∀ v, foldedDifferential (fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K))
      (foldedDifferential (fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K)) v) = 0) :
    finrank K (LinearMap.ker
          (foldedDifferential fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K))) +
        finrank K (LinearMap.range
          (foldedDifferential fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K))) +
          finrank K (LinearMap.range
            (foldedDifferential fun x y k => (signedDiscs o03 (J 0 3) (M.w m) x y k : K))) ≤
      finrank K (LinearMap.ker
          (foldedDifferential fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K))) +
        finrank K (LinearMap.ker
          (foldedDifferential fun x y k => (signedDiscs o03 (J 0 3) (M.w m) x y k : K))) +
          finrank K (LinearMap.range
            (foldedDifferential fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K))) := by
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
  have e₁ := TriangleLevels.levelEnds_and_signedLeibniz Δ h01.ne h12.ne h02.ne hp hp'
    hL₁ hk m o012 hm₁ (hgood 0 1 h01) (hgood 1 2 h12) (hgood 0 2 h02) hadm
  have e₂ := TriangleLevels.levelEnds_and_signedLeibniz Δ h02.ne h23.ne h03.ne hp hp'
    hL₂ hk m o023 hm₂ (hgood 0 2 h02) (hgood 2 3 h23) (hgood 0 3 h03) hadm
  have e₃ := TriangleLevels.levelEnds_and_signedLeibniz Δ h12.ne h23.ne h13.ne hp hp'
    hL₃ hk m o123 hm₃ (hgood 1 2 h12) (hgood 2 3 h23) (hgood 1 3 h13) hadm
  have e₄ := TriangleLevels.levelEnds_and_signedLeibniz Δ h01.ne h13.ne h03.ne hp hp'
    hL₄ hk m o013 hm₄ (hgood 0 1 h01) (hgood 1 3 h13) (hgood 0 3 h03) hadm
  obtain ⟨ρA, hρA⟩ := exists_weightedDiscs_eq (u := u) (P := P) (Q := Q) h01.ne m
    (hnull 1 h01.ne') hP hQ o01 (J := J 0 1) e₁.1.finite_ab
  obtain ⟨ρB, hρB⟩ := exists_weightedDiscs_eq (u := u) (P := P) (Q := Q) h02.ne m
    (hnull 2 h02.ne') hP hQ o02 (J := J 0 2) e₁.1.finite_ac
  obtain ⟨ρC, hρC⟩ := exists_weightedDiscs_eq (u := u) (P := P) (Q := Q) h03.ne m
    (hnull 3 h03.ne') hP hQ o03 (J := J 0 3) e₂.1.finite_ac
  choose σ T a b Jr r κ κ' μ hPl hcls using hsums
  obtain ⟨r₀, hr₀, low₁, low₂, lowd, lowh⟩ := exists_modelOrder H m
  obtain ⟨T₁, -, hT₁⟩ := hL₁.2
  obtain ⟨T₂, -, hT₂⟩ := hL₂.2
  obtain ⟨hkA, hrA⟩ := finrank_foldedDifferential_rescale ρA
    (c := fun x y k => (signedDiscs o01 (J 0 1) (M.w m) x y k : K)) hρA
  obtain ⟨hkB, hrB⟩ := finrank_foldedDifferential_rescale ρB
    (c := fun x y k => (signedDiscs o02 (J 0 2) (M.w m) x y k : K)) hρB
  obtain ⟨hkC, hrC⟩ := finrank_foldedDifferential_rescale ρC
    (c := fun x y k => (signedDiscs o03 (J 0 3) (M.w m) x y k : K)) hρC
  rw [← hkA, ← hrA, ← hkB, ← hrB, ← hkC, ← hrC]
  refine finrank_folded_le_add_of_truncations (isGradedBy_rescale ρA hA hρA)
    (isGradedBy_rescale ρB hB hρB) (isGradedBy_rescale ρC hC hρC)
    (isGradedBy_rescale ρA hA hρA).eq_zero_of_neg (isGradedBy_rescale ρB hB hρB).eq_zero_of_neg
    (isGradedBy_rescale ρC hC hρC).eq_zero_of_neg (foldedDifferential_rescale_sq ρA hρA sqA)
    (foldedDifferential_rescale_sq ρB hρB sqB)
    (fun x v => weightedTriangles u P Q o012 L₁ (M.w m) x θ v)
    (fun x v => weightedTriangles u P Q o023 L₂ (M.w m) x θ' v)
    (fun N => -fun x v => weightedRectangles u P Q (r N) (M.w m) x θ θ' v)
    (fun x y n _ => ?_) (fun x y n _ => ?_) (fun N x y n _ hn => ?_) g r₀
    (fun x => (isUnit_weightedTriangles_zero u P Q Δ h01.ne h12.ne h02.ne hp hp' (hgood 0 1 h01)
      (hgood 1 2 h12) (hgood 0 2 h02) hL₁ m o012 hm₁ (hdiag₁ x)).ne_zero)
    (fun x x' hne hx => low₁ _ _ _ T₁ L₁ hT₁ x x' hne
      (TriangleLevels.nonempty_of_triangleWeightCount_ne_zero hx))
    (fun y => (isUnit_weightedTriangles_zero u P Q Δ h02.ne h23.ne h03.ne hp hp' (hgood 0 2 h02)
      (hgood 2 3 h23) (hgood 0 3 h03) hL₂ m o023 hm₂ (hdiag₂ y)).ne_zero)
    (fun y y' hne hy => low₂ _ _ _ T₂ L₂ hT₂ y y' hne
      (TriangleLevels.nonempty_of_triangleWeightCount_ne_zero hy))
    (fun y x hx => lowd (J 0 2) (hgood 0 2 h02).path x y ?_) fun N x y hxy => ?_
  · exact (congrFun (congrFun (congrFun (convolve_weightedTriangles_comm u Δ h01.ne h12.ne
      h02.ne hp hp' (hgood 0 1 h01) (hgood 1 2 h12) (hgood 0 2 h02) hL₁ hk m o012 hm₁ hP hQ hadm
      hθ) x) y) n).symm
  · exact (congrFun (congrFun (congrFun (convolve_weightedTriangles_comm u Δ h02.ne h23.ne
      h03.ne hp hp' (hgood 0 2 h02) (hgood 2 3 h23) (hgood 0 3 h03) hL₂ hk m o023 hm₂ hP hQ hadm
      hθ') x) y) n).symm
  · exact convolve_eq_add_of_rows
      (cA := weightedDiscs u P Q o01 (J 0 1) (M.w m))
      (cB := weightedDiscs u P Q o12 (J 1 2) (M.w m))
      (cC := weightedDiscs u P Q o23 (J 2 3) (M.w m))
      (cV := weightedDiscs u P Q o03 (J 0 3) (M.w m))
      (N₁ := weightedTriangles u P Q o012 L₁ (M.w m))
      (N₂ := weightedTriangles u P Q o023 L₂ (M.w m))
      (N₃ := weightedTriangles u P Q o123 L₃ (M.w m))
      (N₄ := weightedTriangles u P Q o013 L₄ (M.w m))
      (H := weightedRectangles u P Q (r N) (M.w m))
      (κ := fun x => (κ N x : K)) (κ' := fun x y => (κ' N x y : K)) (μ := fun x => (μ N x : K))
      hθ hθ' hprod (convolve_weighted_assoc u hp hp' hadm hJ hgood
      h01 h12 h23 hL₁ hL₂ hL₃ hL₄ m (hPl N) e₁.1 e₂.1 e₃.1 e₄.1 hP hQ (hcls N x y) hn)
  · by_contra hne
    rw [not_nonempty_iff] at hne
    exact hx (finsum_of_isEmpty _)
  · refine lowh _ _ (Jr N) (hPl N).family x y ?_
    by_contra hne
    refine hxy (neg_eq_zero.2 (@finsum_of_isEmpty _ _ _ ⟨fun t => hne ⟨t.1, t.2⟩⟩ _))

end FloerTheory.SignedRectangles

end
