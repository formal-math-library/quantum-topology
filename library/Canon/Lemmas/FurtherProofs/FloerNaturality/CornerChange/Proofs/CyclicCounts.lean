/-
Counts of triangles with the vertices permuted.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleSplice
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.Proofs.CyclicCount
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.Proofs.TurnedCount

/-!
# Turned counts of triangles

Coefficients that are, up to each multiplicity, counts of the triangles of regular families for
three families of circles are such counts for the families in the cyclic order, with the reversed
paths at two of the vertices.

## Main definitions

* `FurtherProofs.FloerNaturality.swapGenerator`: a generator of the pair in the other order.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleCount.turn`: the turned counts.
-/

open Set Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- A generator of two families as one of the families in the other order. -/
abbrev swapGenerator (x : D.Generator i j) : D.Generator j i := ⟨x.1, x.2.2, x.2.1⟩

variable {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : Fin D.k}
  {J J' : Fin N → Fin N → D.PathOn} {G₁ : Set (D.Generator i j)} {G₂ : Set (D.Generator j l)}
  {G₃ : Set (D.Generator i l)}
  {c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}

/-- The domains of triangles with the vertices permuted. -/
theorem hasTriangleAntichain_turn (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (h : HasTriangleAntichain ∅ x y v) :
    HasTriangleAntichain ∅ (swapGenerator v) x (swapGenerator y) := by
  have hμ := fun (ψ : D.TriClass x y v) (μ : ℤ) => isTriangleIndex_rotateClass_iff
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.transverse i j hij) (D.transverse i l hil) (D.transverse j l hjl) (ψ := ψ) (μ := μ)
  intro φ φ' μ h₁ h₂ h₃ h₄ q hq k hk
  obtain ⟨ψ, rfl⟩ := bijective_rotateClass.2 φ
  obtain ⟨ψ', rfl⟩ := bijective_rotateClass.2 φ'
  exact isTriangleMultiplicity_rotateClass_iff.2 (h ψ ψ' μ ((hμ ψ μ).1 h₁) ((hμ ψ' μ).1 h₂)
    (fun m k hk => isTriangleMultiplicity_rotateClass_iff.1
      (h₃ m k (isTriangleMultiplicity_rotateClass_iff.2 hk)))
    (fun q hq hE k k' hk hk' => h₄ q hq hE k k' (isTriangleMultiplicity_rotateClass_iff.2 hk)
      (isTriangleMultiplicity_rotateClass_iff.2 hk')) q hq k
    (isTriangleMultiplicity_rotateClass_iff.1 hk))

/-- The paths at the vertices of a triangle are paths of the data whose discs have positive index on
the given sets of generators, and the domains of triangles are antichains. -/
structure IsTriangleSetting (Δ : MultiAnalyticData D) (J : Fin N → Fin N → D.PathOn)
    (G₁ : Set (D.Generator i j)) (G₂ : Set (D.Generator j l)) (G₃ : Set (D.Generator i l)) :
    Prop where
  /-- The families are different. -/
  ne : i ≠ j ∧ j ≠ l ∧ i ≠ l
  /-- There is one basepoint. -/
  one : D.k = 1
  /-- The path at the first vertex. -/
  path₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j)
  /-- The path at the second vertex. -/
  path₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l)
  /-- The path at the top vertex. -/
  path₃ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i l)
  /-- The discs at the first vertex. -/
  positive₁ : HasPositiveIndexOn D (J i j) G₁
  /-- The discs at the second vertex. -/
  positive₂ : HasPositiveIndexOn D (J j l) G₂
  /-- The discs at the top vertex. -/
  positive₃ : HasPositiveIndexOn D (J i l) G₃
  /-- The domains of triangles. -/
  triangles : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v

/-- The paths with those of the pairs that begin with `l` replaced by the reversed paths of the
pairs that end with it. -/
def turnPaths (J : Fin N → Fin N → D.PathOn) (l : Fin N) : Fin N → Fin N → D.PathOn :=
  fun a b => if a = l then fun s => J b a (1 - s) else J a b

@[simp]
theorem turnPaths_self (J : Fin N → Fin N → D.PathOn) (l b : Fin N) :
    turnPaths J l l b = fun s => J b l (1 - s) :=
  if_pos rfl

theorem turnPaths_of_ne (J : Fin N → Fin N → D.PathOn) {l a : Fin N} (h : a ≠ l) (b : Fin N) :
    turnPaths J l a b = J a b :=
  if_neg h

namespace IsTriangleSetting

variable (H : IsTriangleSetting Δ J G₁ G₂ G₃)
include H

/-- The setting in the cyclic order. -/
theorem turn : IsTriangleSetting Δ (turnPaths J l) (swapGenerator ⁻¹' G₃) G₁
    (swapGenerator ⁻¹' G₂) where
  ne := ⟨H.ne.2.2.symm, H.ne.1, H.ne.2.1.symm⟩
  one := H.one
  path₁ := by
    rw [turnPaths_self]
    exact isNearlySymmetricPathFor_reverse Δ H.path₃
  path₂ := by
    rw [turnPaths_of_ne J H.ne.2.2]
    exact H.path₁
  path₃ := by
    rw [turnPaths_self]
    exact isNearlySymmetricPathFor_reverse Δ H.path₂
  positive₁ := by
    rw [turnPaths_self]
    exact hasPositiveIndexOn_reverse H.ne.2.2 H.positive₃
  positive₂ := by
    rw [turnPaths_of_ne J H.ne.2.2]
    exact H.positive₁
  positive₃ := by
    rw [turnPaths_self]
    exact hasPositiveIndexOn_reverse H.ne.2.1 H.positive₂
  triangles v hv x hx y hy :=
    hasTriangleAntichain_turn H.ne.1 H.ne.2.1 H.ne.2.2 (H.triangles x hx _ hy _ hv)

end IsTriangleSetting

/-- Only the paths at the vertices matter. -/
theorem IsTriangleCount.congr_paths (h : IsTriangleCount Δ p m J G₁ G₂ G₃ c)
    (eij : J' i j = J i j) (ejl : J' j l = J j l) (eil : J' i l = J i l) :
    IsTriangleCount Δ p m J' G₁ G₂ G₃ c := fun b => by
  obtain ⟨K, hK, hc⟩ := h b
  refine ⟨K, ?_, hc⟩
  rwa [MultiAnalyticData.IsRegularFamily, eij, ejl, eil]

/-- **Counts of triangles in the cyclic order.** -/
theorem IsTriangleCount.turn (h : IsTriangleCount Δ p m J G₁ G₂ G₃ c)
    (H : IsTriangleSetting Δ J G₁ G₂ G₃) (hp : 2 < p) (hp' : p ≠ ⊤) :
    IsTriangleCount Δ p m (turnPaths J l) (swapGenerator ⁻¹' G₃) G₁ (swapGenerator ⁻¹' G₂)
      fun v x y => c x (swapGenerator y) (swapGenerator v) := by
  obtain ⟨hij, hjl, hil⟩ := H.ne
  have : Subsingleton (Fin D.k) := by rw [H.one]; infer_instance
  intro b
  obtain ⟨K, ⟨hreg, R, hR, hfam⟩, hKc⟩ := h b
  obtain ⟨M, hM⟩ := exists_bound_of_hasTriangleAntichain Δ H.one m hij hjl hil H.triangles b
  have h0 : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u) :=
    fun x _ y _ v _ ψ _ u hu μ hμ => ⟨Δ.index_nonneg_of_mem (J := ⟨K, hfam⟩) hij hjl hil H.path₁
      H.path₂ H.path₃ (Δ.hasTriangleFredholmIndex hij hjl hil H.path₁ H.path₂ H.path₃ hp hp' R) hμ
        hreg hu, fun _ => hreg x.1 y.1 v.1 ψ u hu⟩
  obtain ⟨T, hT, hRT⟩ := ((eventually_moveEnds_rigid Δ H.path₁ H.path₂ H.path₃ hfam hR hij hjl hil m
    H.positive₁ H.positive₂ H.positive₃ hp hp' h0).and (eventually_gt_atTop R)).exists
  have hgen := holdsForGenericTriangleFamily_isRegularFamily (Δ := Δ) hil.symm hij hjl.symm
    hp hp' H.turn.path₁ H.turn.path₂ H.turn.path₃
  rw [turnPaths_self, turnPaths_self, turnPaths_of_ne J hil] at hgen
  obtain ⟨L, hL, hcount⟩ := exists_generic_turned Δ hij hjl hil H.path₁ H.path₂ H.path₃ m hp hp'
    H.positive₁ H.positive₂ H.positive₃ hfam hR hRT h0 (fun x hx y hy v hv ψ hψ =>
      ⟨(hT x hx y hy v hv ψ hψ).1, fun hμ => ((hT x hx y hy v hv ψ hψ).2 hμ).2⟩) hM hgen
  exact ⟨L, hL, fun v hv x hx y hy n hn => (hcount x hx _ hy _ hv n hn).trans
    (hKc x hx _ hy _ hv n hn)⟩

end FurtherProofs.FloerNaturality
