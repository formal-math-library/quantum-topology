/-
Lemmas only: counts of triangles with a cycle in one corner are homotopic.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleHomotopy

/-!
# Counts of triangles with a cycle in a corner

Coefficients that are, up to each multiplicity, counts of the triangles of regular families with the
same regular paths at the vertices give homotopic maps with one cycle in the last corner, and with
one cycle in the first corner.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleCount.areHomotopicCoefficients_right`: a cycle in the
  last corner.
* `FurtherProofs.FloerNaturality.IsTriangleCount.areHomotopicCoefficients_left`: a cycle in the
  first corner.
-/

open Set HeegaardFloer FloerAnalysis FloerTheory.TriangleEdges FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles HasFlavour)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (convolve HasDomainAntichain IsClassClosed restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData D} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {m : Fin D.k} {J : Fin N → Fin N → D.PathOn} {G₁ : Set (D.Generator i j)}
  {G₂ : Set (D.Generator j l)} {G₃ : Set (D.Generator i l)}
  {c c' : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
  (hc : IsTriangleCount Δ p m J G₁ G₂ G₃ c) (hc' : IsTriangleCount Δ p m J G₁ G₂ G₃ c')
  (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hJij : Δ.IsRegularPath p i j hij (J i j)) (hJjl : Δ.IsRegularPath p j l hjl (J j l))
  (hJil : Δ.IsRegularPath p i l hil (J i l))
  (h₁ : HasDomainAntichain (D.pair i j hij) G₁) (h₁' : IsClassClosed (D.pair i j hij) G₁)
  (h₂ : HasDomainAntichain (D.pair j l hjl) G₂) (h₂' : IsClassClosed (D.pair j l hjl) G₂)
  (h₃ : HasDomainAntichain (D.pair i l hil) G₃) (h₃' : IsClassClosed (D.pair i l hil) G₃)
  (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v) {f : Flavour}

include hc hc' hp hp' hk hJij hJjl hJil h₁ h₁' h₂ h₂' h₃ h₃' hanti

/-- **A cycle in the last corner.**  The maps `x ↦ x · θ` of two such counts are homotopic, if for a
flavour with negative levels the non-negative classes of triangles of index `-1` at the generators
of `θ` have finitely many multiplicities. -/
theorem IsTriangleCount.areHomotopicCoefficients_right
    (θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (hθ : ∀ q ∈ θ.support, q.1 ∈ G₂)
    (hθ₀ : ∀ y' (k : ℤ), k ≤ 0 →
      θ.sum (fun y r => r * discs m (J j l) y.1 y' ((y.2 : ℤ) - k)) = 0)
    (hfin : (-1 : ℤ) ∈ f.levels → ∀ x ∈ G₁, ∀ q ∈ θ.support, ∀ v ∈ G₃,
      {n | ∃ ψ : D.TriClass x q.1 v,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ (-1) ∧
        IsTriangleMultiplicity (D.w m) ψ n ∧
        ∀ p ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity p ψ k → 0 ≤ k}.Finite) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J i j)) G₁ G₁)
      (restrictCoeff (discs m (J i l)) G₃ G₃) (restrictCoeff (cornerSum c θ) G₁ G₃)
      (restrictCoeff (cornerSum c' θ) G₁ G₃) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨h, hh⟩ := hc.exists_isNullHomotopy hc' hp hp' hk hij hjl hil hJij hJjl hJil h₁ h₁' h₂ h₂'
    h₃ h₃' hanti
  have hneg : ∀ x y v n, n < 0 → h x y v n = 0 := fun x y v n hn => by
    by_contra hne
    obtain ⟨ψ, -, hψ, h0⟩ := hh.exists_class x y v n hne
    exact hn.not_ge (h0 _ (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) n hψ)
  refine areHomotopicCoefficients_restrict (h := cornerSum h θ)
    (fun x y n hne => h₁' x y
      (FlavourLevels.nonempty_cls_of_count_ne_zero (D := D.pair i j hij) hne))
    (fun x y n hne => h₃' x y
      (FlavourLevels.nonempty_cls_of_count_ne_zero (D := D.pair i l hil) hne))
    (HasFlavour.cornerSum (t := fun (x : G₁) q (v : G₃) => h x q v) θ
      (fun x q v n hn => hneg x q v n hn) fun hm x v q hq => (hfin hm x x.2 q hq v v.2).subset
        fun n hn => hh.exists_class x q.1 v n hn) fun x hx v hv n => ?_
  have e := cornerSum_homotopy (c := fun x y v n => c x y v n + c' x y v n) hneg
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
    (fun x x' n => DiscLevels.count_of_neg x x') θ (x := x) (v := v) hθ₀ (N := n)
    (fun q hq n _ => hh.equation x hx q.1 (hθ q hq) v hv n) le_rfl
  have hadd : cornerSum (fun x y v n => c x y v n + c' x y v n) θ x v n =
      cornerSum c θ x v n + cornerSum c' θ x v n := by
    simp only [cornerSum, mul_add, Finsupp.sum_add]
  rwa [hadd] at e

/-- **A cycle in the first corner.**  The maps `y ↦ θ · y` of two such counts are homotopic, if for
a flavour with negative levels the non-negative classes of triangles of index `-1` at the generators
of `θ` have finitely many multiplicities. -/
theorem IsTriangleCount.areHomotopicCoefficients_left
    (θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (hθ : ∀ q ∈ θ.support, q.1 ∈ G₁)
    (hθ₀ : ∀ x' (k : ℤ), k ≤ 0 →
      θ.sum (fun x r => r * discs m (J i j) x.1 x' ((x.2 : ℤ) - k)) = 0)
    (hfin : (-1 : ℤ) ∈ f.levels → ∀ q ∈ θ.support, ∀ y ∈ G₂, ∀ v ∈ G₃,
      {n | ∃ ψ : D.TriClass q.1 y v,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ (-1) ∧
        IsTriangleMultiplicity (D.w m) ψ n ∧
        ∀ p ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity p ψ k → 0 ≤ k}.Finite) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J j l)) G₂ G₂)
      (restrictCoeff (discs m (J i l)) G₃ G₃)
      (restrictCoeff (cornerSum (fun y x v => c x y v) θ) G₂ G₃)
      (restrictCoeff (cornerSum (fun y x v => c' x y v) θ) G₂ G₃) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨h, hh⟩ := hc.exists_isNullHomotopy hc' hp hp' hk hij hjl hil hJij hJjl hJil h₁ h₁' h₂ h₂'
    h₃ h₃' hanti
  have hneg : ∀ y x v n, n < 0 → h x y v n = 0 := fun y x v n hn => by
    by_contra hne
    obtain ⟨ψ, -, hψ, h0⟩ := hh.exists_class x y v n hne
    exact hn.not_ge (h0 _ (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) n hψ)
  refine areHomotopicCoefficients_restrict (h := cornerSum (fun y x v => h x y v) θ)
    (fun x y n hne => h₂' x y
      (FlavourLevels.nonempty_cls_of_count_ne_zero (D := D.pair j l hjl) hne))
    (fun x y n hne => h₃' x y
      (FlavourLevels.nonempty_cls_of_count_ne_zero (D := D.pair i l hil) hne))
    (HasFlavour.cornerSum (t := fun (y : G₂) q (v : G₃) => h q y v) θ
      (fun y q v n hn => hneg y q v n hn) fun hm y v q hq => (hfin hm q hq y y.2 v v.2).subset
        fun n hn => hh.exists_class q.1 y v n hn) fun y hy v hv n => ?_
  have e := cornerSum_homotopy (c := fun y x v n => c x y v n + c' x y v n)
    (h := fun y x v => h x y v) hneg
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
    (fun x x' n => DiscLevels.count_of_neg x x') θ (x := y) (v := v) hθ₀ (N := n)
    (fun q hq n _ => (congrArg (· + _) (congrArg (· + _) (add_comm _ _))).trans
      (hh.equation q.1 (hθ q hq) y hy v hv n)) le_rfl
  have hadd : cornerSum (fun y x v n => c x y v n + c' x y v n) θ y v n =
      cornerSum (fun y x v => c x y v) θ y v n + cornerSum (fun y x v => c' x y v) θ y v n := by
    simp only [cornerSum, mul_add, Finsupp.sum_add]
  rwa [hadd] at e

end FurtherProofs.FloerNaturality

end
