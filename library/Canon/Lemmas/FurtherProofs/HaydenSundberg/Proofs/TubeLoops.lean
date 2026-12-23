/-
The closed curves on a tube of a link and their linking numbers.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Knot.ComponentLinking
import Canon.Lemmas.Knot.CurveLoop

/-!
# Closed curves on a tube

The parallels of two components of a link of space have symmetric linking numbers, read as values of
the linking homomorphisms on the group of the link.

## Main definitions

* `FurtherProofs.HaydenSundberg.meridianLoop`, `FurtherProofs.HaydenSundberg.parallelLoop`: the
  curves about and along a component.

## Main results

* `FurtherProofs.HaydenSundberg.componentLinkingHom_meridianLoop_self`: linking with a meridian.
* `FurtherProofs.HaydenSundberg.componentLinkingHom_parallelLoop_comm`: parallels.
-/

noncomputable section

open Set FundamentalGroup Knot
open scoped Manifold unitInterval

namespace FurtherProofs.HaydenSundberg

section Loops

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {L : Link (𝓡 3) N n} (U : Tube L) (i : Fin n)

/-- The points of a tube off its core lie off the link. -/
theorem circleTube_mem_complement (a : Circle) {w : ℂ} (hw : w ≠ 0) :
    U.circleTube i (a, w) ∈ L.carrierᶜ := by
  have := L.t2Space
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  rw [U.circleTube_exp]
  exact U.mem_complement i t hw

/-- The tube of a component, read on the circle, is continuous. -/
theorem continuous_circleTube : Continuous (U.circleTube i) := by
  have := L.t2Space
  have := L.isManifold
  exact (U.isOpenEmbedding_circleTube i).continuous

variable [T2Space N]

/-- The meridian of a component, on the boundary of the tube. -/
def meridianLoop : C(Circle, L.complement) where
  toFun z := ⟨U.circleTube i (1, z), circleTube_mem_complement U i 1 z.coe_ne_zero⟩
  continuous_toFun := ((continuous_circleTube U i).comp (by fun_prop)).subtype_mk _

/-- The parallel of a component, on the boundary of the tube. -/
def parallelLoop : C(Circle, L.complement) where
  toFun z := ⟨U.circleTube i (z, 1), circleTube_mem_complement U i z one_ne_zero⟩
  continuous_toFun := ((continuous_circleTube U i).comp (by fun_prop)).subtype_mk _

/-- The points of the meridian. -/
@[simp] theorem coe_meridianLoop (z : Circle) :
    (meridianLoop U i z : N) = U.circleTube i (1, z) := rfl

/-- The points of the parallel. -/
@[simp] theorem coe_parallelLoop (z : Circle) :
    (parallelLoop U i z : N) = U.circleTube i (z, 1) := rfl

end Loops

/-! ### Linking numbers in space -/

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (U : Tube L) {y : L.complement}

/-- The linking homomorphism on a class is the linking number with a closed curve of the class. -/
theorem componentLinkingHom_eq_linkingWith (i : Fin n) {g : FundamentalGroup L.complement y}
    {γ : C(Circle, L.complement)} (hg : RepresentsLoop g γ)
    (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range (L i))
    (hℓγ : ∀ z, ℓ z = γ z) :
    L.componentLinkingHom i y g = .ofAdd (linkingWith ((L.contDiff i).of_le ENat.LEInfty.out)
      (L.periodic i) ℓ hℓ) :=
  linkingHom_eq_linkingWith _ _ (L.complementInclusion i) hg ℓ hℓ hℓγ

/-- The tube of a component does not meet the others. -/
theorem circleTube_notMem_range {i j : Fin n} (hij : i ≠ j) (a : Circle) (w : ℂ) :
    U.circleTube j (a, w) ∉ range (L i) := fun ⟨t, ht⟩ => by
  obtain ⟨u, rfl⟩ := Circle.exp_surjective a
  rw [U.circleTube_exp, ← U.core i t] at ht
  exact hij (U.injective ht).1

/-- **Linking with a parallel** is linking with the component. -/
theorem componentLinkingHom_parallelLoop {i j : Fin n} (hij : i ≠ j)
    {g : FundamentalGroup L.complement y} (hg : RepresentsLoop g (parallelLoop U j))
    (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range (L i))
    (hℓL : ∀ t, ℓ (Circle.exp t) = L j t) :
    L.componentLinkingHom i y g = .ofAdd (linkingWith ((L.contDiff i).of_le ENat.LEInfty.out)
      (L.periodic i) ℓ hℓ) := by
  have hmem := circleTube_notMem_range U hij
  have hc := continuous_circleTube U j
  rw [componentLinkingHom_eq_linkingWith i hg ⟨fun z => U.circleTube j (z, 1), by fun_prop⟩
    (fun z => hmem z 1) fun _ => rfl]
  refine congrArg _ (linkingWith_eq_of_homotopy _ _ _ hℓ
    ⟨fun p : I × Circle => U.circleTube j (p.2, ((1 - p.1 : ℝ) : ℂ)), by fun_prop⟩
    (fun p => hmem _ _) (fun z => by simp) fun z => ?_)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [hℓL, ← U.core j t]
  simp

/-- **Linking numbers are symmetric.** -/
theorem componentLinkingHom_parallelLoop_comm {i j : Fin n} (hij : i ≠ j)
    {g g' : FundamentalGroup L.complement y} (hg : RepresentsLoop g (parallelLoop U j))
    (hg' : RepresentsLoop g' (parallelLoop U i)) :
    L.componentLinkingHom i y g = L.componentLinkingHom j y g' := by
  have hne : ∀ {i j : Fin n}, i ≠ j → ∀ z, curveLoop (L j) (L.contDiff j).continuous
      (L.periodic j) z ∉ range (L i) := fun {i j} hij z ⟨t, ht⟩ => by
    obtain ⟨u, hu⟩ := curveLoop_mem_range (L j) (L.contDiff j).continuous (L.periodic j) z
    exact hij (L.injective (ht.trans hu.symm)).1
  rw [componentLinkingHom_parallelLoop U hij hg _ (hne hij) (curveLoop_exp _ _ _),
    componentLinkingHom_parallelLoop U hij.symm hg' _ (hne hij.symm) (curveLoop_exp _ _ _)]
  exact congrArg _ (linkingWith_symm _ _ _ _ _ _ _ _ (curveLoop_exp _ _ _) (curveLoop_exp _ _ _))

/-- The meridians of the other components do not link a component. -/
theorem componentLinkingHom_meridianLoop_of_ne {i j : Fin n} (hij : i ≠ j)
    {g : FundamentalGroup L.complement y} (hg : RepresentsLoop g (meridianLoop U j)) :
    L.componentLinkingHom i y g = 1 := by
  have hmem : ∀ w, U.circleTube j (1, w) ∉ range (L i) := circleTube_notMem_range U hij 1
  have hc := continuous_circleTube U j
  rw [componentLinkingHom_eq_linkingWith i hg ⟨fun z => U.circleTube j (1, z), by fun_prop⟩
    (fun z => hmem z) fun _ => rfl, linkingWith_eq_of_homotopy _ _ _
    (ℓ' := ⟨fun _ => U.circleTube j (1, 0), by fun_prop⟩) (fun _ => hmem 0)
    ⟨fun p : I × Circle => U.circleTube j (1, ((1 - p.1 : ℝ) : ℂ) * p.2), by fun_prop⟩
    (fun p => hmem _) (fun z => by simp) (fun z => by simp),
    linkingWith_const _ _ _ (x := U.circleTube j (1, 0)) fun _ => rfl]
  rfl

/-- The meridian of a component links it once, in the direction that the frame of the tube
decides. -/
theorem componentLinkingHom_meridianLoop_self {i : Fin n} {g : FundamentalGroup L.complement y}
    (hg : RepresentsLoop g (meridianLoop U i)) (hU : U.coreFrameDet i < 0) :
    L.componentLinkingHom i y g = .ofAdd (-1) := by
  have hmem : ∀ z : Circle, U.circleTube i (1, z) ∉ range (L i) := fun z ⟨t, ht⟩ => by
    have h1 := U.circleTube_exp i 0 z
    rw [Circle.exp_zero] at h1
    exact z.coe_ne_zero (U.injective ((U.core i t).trans (ht.trans h1))).2.1.symm
  have hc := continuous_circleTube U i
  rw [componentLinkingHom_eq_linkingWith i hg ⟨fun z => U.circleTube i (1, z), by fun_prop⟩
    hmem fun _ => rfl]
  have h1 := linkingWith_mul_eq ((L.contDiff i).of_le ENat.LEInfty.out) (L.periodic i)
    (γ := U.meridian i 0) (((U.meridian i).contDiff 0).of_le ENat.LEInfty.out)
    ⟨fun z => U.circleTube i (1, z), by fun_prop⟩ hmem fun t => by
      have h2 := U.circleTube_exp i 0 (Circle.exp t)
      rw [Circle.exp_zero, Circle.coe_exp] at h2
      exact h2
  rw [U.linkingIntegral_meridian i, Real.sign_of_neg hU] at h1
  refine congrArg _ (Int.cast_injective (α := ℝ) (mul_right_cancel₀
    (by positivity : (4 * Real.pi) ≠ 0) (h1.trans ?_)))
  push_cast
  ring

end FurtherProofs.HaydenSundberg

end
