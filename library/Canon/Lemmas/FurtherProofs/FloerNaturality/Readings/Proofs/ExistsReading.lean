/-
Every vertex on the embedded surface of a diagram has a reading there.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.GenericNeck
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.CarriedClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.AgreeingPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Marking

/-!
# Existence of readings

The circles of every diagram on the embedded surface of `B` are families of circles on the surface
of `B`.  A vertex with these circles is read over its own surface, which becomes a marked surface by
the identity of the embedded surface.

## Main results

* `FurtherProofs.FloerNaturality.exists_isPair`: the circles of a diagram on the surface of `B`.
* `FurtherProofs.FloerNaturality.IsPair.exists_isReading`: the reading of a vertex.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness (torus_eq_of_perm)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {B E : AnalyticDiagram X.orientation}

/-- **The circles of a diagram on the embedded surface of `B`** are two families on the surface of
`B`. -/
theorem exists_isPair (hd : 0 < B.genus + 1 - 1) (h₁ : E.lowerBody = B.lowerBody)
    (h₂ : E.upperBody = B.upperBody) (hz : E.inclusion E.basepoint = B.inclusion B.basepoint) :
    ∃ a b, IsPair hd a b ∧
      (range fun i => range (B.inclusion ∘ a i)) =
        range (fun i => range (E.inclusion ∘ E.lower i)) ∧
      (range fun i => range (B.inclusion ∘ b i)) =
        range (fun i => range (E.inclusion ∘ E.upper i)) := by
  obtain ⟨φ, hφ, he⟩ := exists_marking hd h₁ h₂
  have hg := FloerTheory.TriangleEdges.genus_eq_of_homeomorph φ.toHomeomorph
  have hw : φ.symm E.basepoint = B.basepoint := by
    rw [← E.isDiagram.complexStructure.isEmbedding.injective ((congrFun he _).trans hz.symm)]
    exact φ.symm_apply_apply _
  have he' : ∀ c : Circle → E.Surface, B.inclusion ∘ φ.symm ∘ c = E.inclusion ∘ c := fun c => by
    rw [← he]
    exact funext fun t => congrArg E.inclusion (φ.apply_symm_apply (c t))
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = B.genus := hg
  let P := (AnalyticBridge.pointed (⟨B.genus, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex,
    mr, bm, dc⟩ : AnalyticDiagram X.orientation) hd).pushforward φ.symm
      (MOV.isOrientationPreservingOn_symm hφ)
  have hPw : P.w = (AnalyticBridge.pointed B hd).w := funext fun _ => hw
  have key : ∀ {c}, IsDiagramFamily P c → IsDiagramFamily (AnalyticBridge.pointed B hd) c :=
    fun h => ⟨h.1, h.2, hPw ▸ h.3, hPw ▸ h.4⟩
  exact ⟨P.lower, P.upper, ⟨key (isDiagramFamily_lower P), key (isDiagramFamily_upper P),
    P.transverse⟩, congrArg range (funext fun i => congrArg range (he' (lo i))),
    congrArg range (funext fun i => congrArg range (he' (up i)))⟩

/-- A path is carried to itself, read with another name for the number of points. -/
theorem intertwinesPaths_castPath_self {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {n n' : ℕ} (e : n' = n)
    (K : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) (SymmetricProductSpace S n')) :
    IntertwinesPaths (id : S → S) (castPath e K) K := by
  subst e
  exact intertwinesPaths_id K

variable {hd : 0 < B.genus + 1 - 1} {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface}
  [Fact (1 ≤ (3 : ℝ≥0∞))] (h : IsPair hd a b)

namespace IsPair

/-- A generic path of a diagram with the circles `a` and `b` is regular over its own surface, marked
by that of `B`. -/
theorem isLowRegular_castPath {K : E.StructurePath} (hK : K ∈ GenericPaths E)
    (hg : E.genus = B.genus) {φ : B.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
    (hφ : IsOrientationPreservingOn φ univ)
    (hl : (range fun i => range (φ ∘ a i)) = range (range ∘ E.lower))
    (hu : (range fun i => range (φ ∘ b i)) = range (range ∘ E.upper))
    (S : Set h.diagram.Generator) :
    IsLowRegular (D := markedDiagram h.diagram ⟨E.Surface, φ, hφ⟩) 3
      (markedGenerator h.diagram ⟨E.Surface, φ, hφ⟩ '' S)
      (castPath (congrArg (· + 1 - 1) hg) K) := by
  have hd' : 0 < E.genus + 1 - 1 := by rwa [hg]
  have hlow := Placement.isLowRegular_of_mem_genericPaths hd' hK univ
  have hlo := (AnalyticBridge.pointed E hd').lower_disjoint
  have hup := (AnalyticBridge.pointed E hd').upper_disjoint
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = B.genus := hg
  obtain ⟨τ, hτ⟩ := Transport.exists_perm_of_range_eq φ.injective h.lower.disjoint hlo hl
  obtain ⟨ρ, hρ⟩ := Transport.exists_perm_of_range_eq φ.injective h.upper.disjoint hup hu
  have ha : ∀ i, range (lo i) = range (φ ∘ a (τ i)) := fun i => (hτ i).trans (range_comp _ _).symm
  have hb : ∀ i, range (up i) = range (φ ∘ b (ρ i)) := fun i => (hρ i).trans (range_comp _ _).symm
  have hmem : ∀ x : (markedDiagram h.diagram ⟨S', φ, hφ⟩).Generator,
      x.1 ∈ torus (range ∘ lo) ∩ torus (range ∘ up) := fun x =>
    ⟨(torus_eq_of_perm ha).ge x.2.1, (torus_eq_of_perm hb).ge x.2.2⟩
  have hid : ∀ x : SymmetricProductSpace S' (B.genus + 1 - 1), Carries id x x := fun x =>
    (carries_id_iff x x).2 rfl
  rintro x - y - ψ μ hμ hμ1 u hu ⟨z, z', hz⟩
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_isCarriedClass (a := range ∘ lo) (b := range ∘ up)
    (a' := range ∘ fun i => φ ∘ a i) (b' := range ∘ fun i => φ ∘ b i) (τ := τ.symm) (ρ := ρ.symm)
    rfl (h := Homeomorph.refl S') mdifferentiable_id mdifferentiable_id (intertwinesPaths_id K)
    (fun i => by simp [ha]) (fun i => by simp [hb]) (hid x.1) (hid y.1) (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top
  obtain ⟨ψ, rfl⟩ := Ψ.surjective ψ
  obtain ⟨u', hu', hconst, hreg⟩ := (hΨ ψ).exists_disc u hu
  exact hreg (hlow ⟨x.1, hmem x⟩ trivial ⟨y.1, hmem y⟩ trivial ψ μ
    (((hΨ ψ).isMaslovIndex_iff μ).1 hμ) hμ1 u' hu' ⟨z, z', fun e => hz (hconst z z' e)⟩)

/-- **Every vertex on the embedded surface of `B` has a reading**, over one marked surface for all
its paths. -/
theorem exists_isReading {f : Flavour} {s : X.SpinClass} (n : FloerVertex X f s)
    (hB : B.inclusion B.basepoint = X.basepoint) (h₁ : n.diagram.lowerBody = B.lowerBody)
    (h₂ : n.diagram.upperBody = B.upperBody)
    (ha : (range fun i => range (B.inclusion ∘ a i)) =
      range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i))
    (hb : (range fun i => range (B.inclusion ∘ b i)) =
      range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) :
    ∃ (Z : MarkedSurface B.Surface) (k : Z.Carrier ≃ₜ n.diagram.Surface),
      ∀ J (hJ : J ∈ GenericPaths n.diagram), ∃ r : PathDatum (h.generators s) Z,
        IsReading s h { n with path := J, mem_generic := hJ } Z r k := by
  obtain ⟨φ, hφ, he⟩ := exists_marking hd h₁ h₂
  have hg := FloerTheory.TriangleEdges.genus_eq_of_homeomorph φ.toHomeomorph
  have hinj := n.diagram.isDiagram.complexStructure.isEmbedding.injective
  let Z : MarkedSurface B.Surface := ⟨n.diagram.Surface, φ, hφ⟩
  let k : Z.Carrier ≃ₜ n.diagram.Surface := Homeomorph.refl _
  have hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm :=
    ⟨mdifferentiable_id, mdifferentiable_id⟩
  have hz : k (Z.map B.basepoint) = n.diagram.basepoint :=
    hinj ((congrFun he _).trans (hB.trans n.inclusion_basepoint.symm))
  have hc : ∀ {c : Fin (B.genus + 1 - 1) → Circle → B.Surface}
      {c' : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface},
      (range fun i => range (B.inclusion ∘ c i)) =
        (range fun i => range (n.diagram.inclusion ∘ c' i)) →
      (range fun i => range (k ∘ Z.map ∘ c i)) = range (range ∘ c') := fun {c c'} hcc => by
    refine hinj.image_injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine (congrArg range (funext fun i => ?_)).trans
      (hcc.trans (congrArg range (funext fun i => range_comp _ _)))
    rw [← he]
    exact (range_comp _ _).symm
  have hl := hc ha
  have hu := hc hb
  obtain ⟨A, hA⟩ := h.exists_isPath hk hz hl hu
  refine ⟨Z, k, fun J hJ => ?_⟩
  have hP := intertwinesPaths_castPath_self (congrArg (· + 1 - 1) hg) J
  exact ⟨⟨A, castPath _ J, hA _ _ hP hJ.1, h.isLowRegular_castPath hJ hg hφ hl hu _⟩, hk, ⟨h₁, h₂⟩,
    he, hz, hl, hu, hP⟩

end IsPair

end FurtherProofs.FloerNaturality
