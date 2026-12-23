/-
Disjoint unions of polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.SphereDisc
import Canon.Lemmas.RiemannSurface.InjectiveMaps
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion
import Mathlib.Algebra.BigOperators.Fin

/-!
# Disjoint unions of polar maps

Finitely many polar maps form one polar map on the disjoint union of their curves.

## Main definitions

* `GromovWitten.PolarMap.sum`: the disjoint union.
* `GromovWitten.PolarMap.sumRoots`: the roots of a disjoint union.

## Main results

* `GromovWitten.PolarMap.isRoots_sum`
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten.PolarMap

variable {a N : ℕ} {n : Fin a → ℕ} {μ : ∀ v, Fin (n v) → ℕ} {ν : Fin N → ℕ}
  (P : ∀ v, PolarMap (μ v)) (σ : (Σ v, Fin (n v)) ≃ Fin N)

/-- The branches on a disjoint union are different points. -/
private theorem eq_of_branch_eq {p q : Σ v, Fin (P v).curve.nodes} {b c : Bool}
    (h : (⟨p.1, (P p.1).curve.branch (p.2, b)⟩ : Σ v, (P v).curve.carrier) =
      ⟨q.1, (P q.1).curve.branch (q.2, c)⟩) : p = q ∧ b = c := by
  obtain ⟨v, k⟩ := p
  obtain ⟨w, l⟩ := q
  obtain rfl : v = w := congrArg Sigma.fst h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    ((P v).curve.injective_branch (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  exact ⟨rfl, rfl⟩

/-- The curve of a disjoint union of polar maps, whose poles are numbered by `σ`. -/
def sumCurve : NodalCurve N where
  carrier := Σ v, (P v).curve.carrier
  nodes := ∑ v, (P v).curve.nodes
  node k := (⟨_, ((P _).curve.node (finSigmaFinEquiv.symm k).2).1⟩,
    ⟨_, ((P _).curve.node (finSigmaFinEquiv.symm k).2).2⟩)
  mark k := ⟨_, (P _).curve.mark (σ.symm k).2⟩
  injective_branch := by
    rintro ⟨k, b⟩ ⟨l, c⟩ h
    obtain ⟨h₁, rfl⟩ := eq_of_branch_eq P (p := finSigmaFinEquiv.symm k)
      (q := finSigmaFinEquiv.symm l) (b := b) (c := c) (by cases b <;> cases c <;> exact h)
    rw [finSigmaFinEquiv.symm.injective h₁]
  injective_mark := fun k l h => σ.symm.injective <| by
    have h' : (⟨_, (P _).curve.mark (σ.symm k).2⟩ : Σ v, (P v).curve.carrier) =
        ⟨_, (P _).curve.mark (σ.symm l).2⟩ := h
    generalize σ.symm k = p at h'
    generalize σ.symm l = q at h'
    obtain ⟨v, k⟩ := p
    obtain ⟨w, l⟩ := q
    obtain rfl : v = w := congrArg Sigma.fst h'
    exact congrArg _ ((P v).curve.injective_mark (eq_of_heq (Sigma.mk.inj_iff.1 h').2))
  mark_ne_branch := by
    rintro i ⟨k, b⟩ h
    have h' : (⟨_, (P _).curve.mark (σ.symm i).2⟩ : Σ v, (P v).curve.carrier) =
        ⟨_, (P _).curve.branch ((finSigmaFinEquiv.symm k).2, b)⟩ := by
      cases b <;> exact h
    generalize σ.symm i = p at h'
    generalize finSigmaFinEquiv.symm k = q at h'
    obtain ⟨v, i⟩ := p
    obtain ⟨w, k⟩ := q
    obtain rfl : v = w := congrArg Sigma.fst h'
    exact (P v).curve.mark_ne_branch i (k, b) (eq_of_heq (Sigma.mk.inj_iff.1 h').2)

/-- A part of a disjoint union. -/
def inSum (v : Fin a) (x : (P v).curve.carrier) : (sumCurve P σ).carrier :=
  ⟨v, x⟩

theorem injective_inSum (v : Fin a) : Injective (inSum P σ v) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2

theorem mark_sumCurve (v : Fin a) (i : Fin (n v)) :
    (sumCurve P σ).mark (σ ⟨v, i⟩) = inSum P σ v ((P v).curve.mark i) := by
  simp only [sumCurve]
  rw [Equiv.symm_apply_apply]
  rfl

/-- The nodes of a disjoint union are those of its parts. -/
theorem nodePairs_sumCurve :
    (sumCurve P σ).nodePairs = ⋃ v, Sym2.map (inSum P σ v) '' (P v).curve.nodePairs := by
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, _, ⟨(finSigmaFinEquiv.symm k).2, rfl⟩, rfl⟩
  · rintro ⟨v, _, ⟨k, rfl⟩, rfl⟩
    refine ⟨finSigmaFinEquiv ⟨v, k⟩, ?_⟩
    simp only [sumCurve]
    rw [Equiv.symm_apply_apply]
    rfl

/-- The inclusion of a part is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inSum (v : Fin a) (x : (P v).curve.carrier) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (inSum P σ v) x :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ
    (mdifferentiable_sigmaMk (X := fun v => (P v).curve.carrier) v).mdifferentiableOn
    (injective_inSum P σ v).injOn (mem_univ x)

/-- The **disjoint union** of polar maps, whose poles are numbered by `σ`. -/
abbrev sum (hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i) : PolarMap ν where
  curve := sumCurve P σ
  toFun p := (P p.1).toFun p.2
  mdifferentiable := mdifferentiable_of_comp_sigmaMk fun v => (P v).mdifferentiable
  toFun_node k := (P _).toFun_node _
  toFun_eq_infty_iff := by
    rintro ⟨v, x⟩
    rw [(P v).toFun_eq_infty_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, mark_sumCurve P σ v i⟩
    · rintro ⟨k, hk⟩
      obtain ⟨⟨w, i⟩, rfl⟩ := σ.surjective k
      rw [mark_sumCurve] at hk
      obtain rfl : w = v := congrArg Sigma.fst hk
      exact ⟨i, injective_inSum P σ w hk⟩
  order_mark k := by
    obtain ⟨⟨v, i⟩, rfl⟩ := σ.surjective k
    rw [hσ, ← (P v).order_mark i, mark_sumCurve]
    exact (order_comp_isLocalDiffeomorphAt (isLocalDiffeomorphAt_inSum P σ v _) _).symm

/-- The roots of a disjoint union. -/
def sumRoots (D : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier) (k : Fin N) (u : ℂ) :
    (sumCurve P σ).carrier :=
  inSum P σ _ (D _ (σ.symm k).2 u)

variable {P σ}

theorem sumRoots_apply (D : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier) (v : Fin a) (i : Fin (n v)) :
    sumRoots P σ D (σ ⟨v, i⟩) = fun u => inSum P σ v (D v i u) := by
  ext1 u
  rw [sumRoots, Equiv.symm_apply_apply]

/-- The roots of the parts are roots of the disjoint union. -/
theorem isRoots_sum (hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i) {R : ℝ}
    {D : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier} (hD : ∀ v, (P v).IsRoots R (D v)) :
    (sum P σ hσ).IsRoots R (sumRoots P σ D) where
  isLocalDiffeomorphAt k u hu := by
    obtain ⟨⟨v, i⟩, rfl⟩ := σ.surjective k
    rw [hσ] at hu
    rw [sumRoots_apply]
    exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) _ ((hD v).isLocalDiffeomorphAt i u hu)
      (isLocalDiffeomorphAt_inSum P σ v _)
  injOn k := by
    obtain ⟨⟨v, i⟩, rfl⟩ := σ.surjective k
    rw [hσ, sumRoots_apply]
    exact (injective_inSum P σ v).comp_injOn ((hD v).injOn i)
  disjoint k l hkl := by
    obtain ⟨⟨v, i⟩, rfl⟩ := σ.surjective k
    obtain ⟨⟨w, j⟩, rfl⟩ := σ.surjective l
    refine disjoint_left.2 ?_
    rintro x ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
    rw [hσ] at hu hu'
    rw [sumRoots_apply, sumRoots_apply] at h
    obtain rfl : w = v := congrArg Sigma.fst h
    refine disjoint_left.1 ((hD w).disjoint fun hij => hkl ?_) ⟨u, hu, rfl⟩
      ⟨u', hu', injective_inSum P σ w h⟩
    rw [hij]
  apply_zero k := by
    obtain ⟨⟨v, i⟩, rfl⟩ := σ.surjective k
    rw [sumRoots_apply]
    exact (congrArg _ ((hD v).apply_zero i)).trans (mark_sumCurve P σ v i).symm
  toFun_apply k u hu := by
    obtain ⟨⟨v, i⟩, rfl⟩ := σ.surjective k
    rw [hσ] at hu ⊢
    rw [sumRoots_apply]
    exact (hD v).toFun_apply i u hu
  exists_apply_eq := by
    rintro ⟨v, x⟩ hx
    obtain ⟨i, u, hu, rfl⟩ := (hD v).exists_apply_eq x hx
    refine ⟨σ ⟨v, i⟩, u, ?_, ?_⟩
    · rwa [hσ]
    · rw [sumRoots_apply]
      rfl
  toFun_branch p := by
    obtain ⟨k, b⟩ := p
    have := (hD _).toFun_branch ((finSigmaFinEquiv.symm k).2, b)
    cases b <;> exact this

end GromovWitten.PolarMap
