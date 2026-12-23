/-
Lemmas only: triangle counts up to a bound are those of generic families with the vertices permuted.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.Proofs.CyclicCount
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.Proofs.TurnedCount

/-!
# Cyclic symmetry up to a bound

The counts of a regular family over the triangle are, up to each bound on the multiplicity, those of
a family with any given generic property for the tori permuted and the paths reversed where the
order of a pair changes.

## Main results

* `FurtherProofs.FloerNaturality.holdsForGeneric_isRegularFamily`: regular families are generic.
* `FurtherProofs.FloerNaturality.exists_multiplicity_le`: a bound for the classes that count.
* `FurtherProofs.FloerNaturality.exists_turnedFamily`: the generic families.
-/

open Filter Function Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- **Regular families are generic** for paths of the data at the vertices. -/
theorem holdsForGeneric_isRegularFamily {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : Fin N → Fin N → D.PathOn} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i l)) :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) (Δ.IsRegularFamily p J i j l) :=
  fun T hT => by
    obtain ⟨hex, U, hU, hd, hUP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil
      hab hbc hac hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (fun T _ => Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T) T hT
    exact ⟨hex, U, hU, hd, fun M hM => ⟨hUP M hM, T, hT, M.2⟩⟩

variable (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {G₁ : Set (D.Generator i j)} {G₂ : Set (D.Generator j l)} {G₃ : Set (D.Generator i l)}
  (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v)

include hk hij hjl hil hanti

/-- **A bound for the classes that count.**  Non-negative classes of triangles of index zero with
multiplicity at most `b` at the basepoint have a common bound on the multiplicities at the marked
points. -/
theorem exists_multiplicity_le (b : ℕ) : ∃ M : ℕ, ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃,
    ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ≤ (b : ℤ), IsTriangleMultiplicity (D.w m) ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hbound : ∀ (x : G₁) (y : G₂) (v : G₃) (n : Icc (0 : ℤ) b), ∃ M : ℕ,
      ∀ ψ : D.TriClass x.1 y.1 v.1,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
        IsTriangleMultiplicity (D.w m) ψ n →
        (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
        ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) := fun x y v n => by
    obtain ⟨M, hM⟩ := FurtherTheory.TriangleLevels.exists_multiplicity_bound_of_antichain Δ hij hjl
      hil (hanti x x.2 y y.2 v v.2) 0 fun _ => (n : ℤ)
    exact ⟨M, fun ψ hψ hn h0 => hM ψ hψ (fun m' => Subsingleton.elim m m' ▸ hn) h0⟩
  choose B hB using hbound
  obtain ⟨M, hM⟩ := (finite_range fun q : G₁ × G₂ × G₃ × Icc (0 : ℤ) b =>
    B q.1 q.2.1 q.2.2.1 q.2.2.2).bddAbove
  exact ⟨M, fun x hx y hy v hv ψ hψ ⟨n, hn, hψn⟩ h0 z hz k hk =>
    (hB ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ ⟨n, h0 _ (Δ.w_mem m) n hψn, hn⟩ ψ hψ hψn h0 z hz k hk).trans
      (Int.ofNat_le.2 (hM ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨v, hv⟩, ⟨n, h0 _ (Δ.w_mem m) n hψn, hn⟩⟩, rfl⟩))⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {J : Fin N → Fin N → D.PathOn}
  (hJij : Δ.IsRegularPath p i j hij (J i j)) (hJjl : Δ.IsRegularPath p j l hjl (J j l))
  (hJil : Δ.IsRegularPath p i l hil (J i l)) (h₁ : IsClassClosed (D.pair i j hij) G₁)
  (h₂ : IsClassClosed (D.pair j l hjl) G₂) (h₃ : IsClassClosed (D.pair i l hil) G₃)
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hp hp' hJij hJjl hJil h₁ h₂ h₃ hK

/-- **Cyclic symmetry up to a bound.**  Every generic property of the families for the tori permuted
holds for one with the counts of the given regular family up to the multiplicity `b`. -/
theorem exists_turnedFamily (b : ℕ) {Q : D.FamilyOn → Prop}
    (hQ : HoldsForGenericTriangleFamily (range ∘ D.curve l) (range ∘ D.curve i)
      (range ∘ D.curve j) Δ.marked Δ.nearDiagonal Δ.metric (fun s => J i l (1 - s)) (J i j)
      (fun s => J j l (1 - s)) Q) :
    ∃ L, Q L ∧ ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ n ≤ (b : ℤ),
      triangleLevelCount (range ∘ D.curve l) (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) L
        v.1 x.1 y.1 n = triangles m K x y v n := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨hreg, R, hR, hfam⟩ := hK
  obtain ⟨M, hM⟩ := exists_multiplicity_le Δ hk m hij hjl hil hanti b
  have hA := hasPositiveIndexOn_of_isLowRegular hp hp' hij hJij.path h₁
    (isLowRegular_of_isRegularPath hJij G₁)
  have hB := hasPositiveIndexOn_of_isLowRegular hp hp' hjl hJjl.path h₂
    (isLowRegular_of_isRegularPath hJjl G₂)
  have hC := hasPositiveIndexOn_of_isLowRegular hp hp' hil hJil.path h₃
    (isLowRegular_of_isRegularPath hJil G₃)
  have h0 : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u) :=
    fun x _ y _ v _ ψ _ u hu μ hμ => ⟨Δ.index_nonneg_of_mem (J := ⟨K, hfam⟩) hij hjl hil hJij.path
      hJjl.path hJil.path (Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp
        hp' R) hμ hreg hu, fun _ => hreg x.1 y.1 v.1 ψ u hu⟩
  obtain ⟨T, hT, hRT⟩ := ((eventually_moveEnds_rigid Δ hJij.path hJjl.path hJil.path hfam hR hij hjl
    hil m hA hB hC hp hp' h0).and (eventually_gt_atTop R)).exists
  exact exists_generic_turned Δ hij hjl hil hJij.path hJjl.path hJil.path m hp hp' hA hB hC hfam hR
    hRT h0 (fun x hx y hy v hv ψ hψ => (hT x hx y hy v hv ψ hψ).imp_right fun h hμ => (h hμ).2)
    (Λ := Iic (b : ℤ)) hM hQ

end FurtherProofs.FloerNaturality

end
