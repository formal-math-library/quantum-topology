/-
Steps round a polygon between webs of thickness one.
-/
import Canon.Lemmas.FloerLinks.OnePigment.FoamValues
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepTurns
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEuler

/-!
# Thin polygon steps

Between webs of thickness one the foam of a step round a polygon is a surface.  If the first web
leaves a side of the polygon free, every facet reaches the top, so the foam multiplies the
coefficient of a class at a colouring by one pigment by its dots at the variable of the pigment and
a power of the value of a sphere.  Foams into a circle that agree in these are equal as maps.

## Main results

* `Supplements.ThinStep.exists_topSide`: every facet reaches the top.
* `Supplements.ThinStep.eulerChar_eq`: the Euler characteristic.
* `Supplements.ThinStep.exists_hasRoot`: the number by which the foam multiplies.
* `Supplements.ThinStep.HasRoot.ext`: maps into a circle with the same numbers are equal.
-/

open GlFoam GlFoam.Triangulation FoamCat FloerLinks.RootValue

namespace Supplements.ThinStep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}
  (h : IsPolygonStep Γ Γ' 1 P C) (D : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)

/-- The foam has thickness one. -/
theorem thickness_eq (hΓ : ∀ e, Γ.thickness e = 1) (hΓ' : ∀ e, Γ'.thickness e = 1)
    (f : Facet (FoamBetween.polygonStep h D).vertex) :
    (FoamBetween.polygonStep h D).thickness f = 1 := by
  induction f using Quot.inductionOn with
  | h t =>
    show polygonLabel Γ Γ' n 1 t = 1
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
    · rw [polygonLabel_lower]; exact hΓ e
    · rw [polygonLabel_upper]; exact hΓ' e
    · rw [polygonLabel_membrane]

/-- If the first web leaves a side free, every facet reaches the top. -/
theorem exists_topSide (hW : ∀ f, (FoamBetween.polygonStep h D).thickness f = 1) {j : Fin n}
    (hj : Γ.netFlow (P j) (P (j + 1)) = 0) (g : Facet (FoamBetween.polygonStep h D).vertex) :
    ∃ e, (FoamBetween.polygonStep h D).toFoam.facet
      ((FoamBetween.polygonStep h D).topSide e).1 = g := by
  classical
  by_contra! hno
  let c : Colouring 2 (FoamBetween.polygonStep h D).toFoam :=
    ⟨fun f => if f = g then {1} else {0}, fun f => by
      rw [hW]
      show (if f = g then ({1} : Finset (Fin 2)) else {0}).card = 1
      split_ifs <;> rfl, fun s hs => by
      have := (FoamBetween.polygonStep h D).flow s hs
      simp only [hW] at this
      omega⟩
  have ht : (FoamBetween.polygonStep h D).topPigments c = fun _ => {0} :=
    funext fun e => if_neg (hno e)
  have hs := h.isPigmentStep D c
  have hflow : ∀ p q, Γ'.pigmentFlow ((FoamBetween.polygonStep h D).topPigments c) 1 p q = 0 :=
    fun p q => by simp [ht, PlaneWeb.pigmentFlow]
  have h1 : (1 : Fin 2) ∉ c.1 h.membraneFacet := fun hm => by
    have e := hs 1 (P j) (P (j + 1))
    rw [if_pos hm, polygonTurns_side h.toFlowStep.injective h.toFlowStep.three_le, hflow,
      pigmentFlow_eq_zero_of_netFlow
        ((FoamBetween.polygonStep h D).isColouring_bottomPigments c) hj] at e
    omega
  have hb : (FoamBetween.polygonStep h D).bottomPigments c = fun _ => {0} := funext fun e => by
    have e' := hs 1 (Γ.tail e) (Γ.head e)
    rw [if_neg h1, hflow, add_zero, PlaneWeb.pigmentFlow_eq] at e'
    have h1' : (1 : Fin 2) ∉ (FoamBetween.polygonStep h D).bottomPigments c e := fun hm => by
      rw [if_pos hm] at e'
      omega
    have : (FoamBetween.polygonStep h D).bottomPigments c e =
      if (FoamBetween.polygonStep h D).toFoam.facet
        ((FoamBetween.polygonStep h D).bottomSide e).1 = g then {1} else {0} := rfl
    rw [this] at h1' ⊢
    split_ifs at h1' ⊢ with hg
    · exact absurd (Finset.mem_singleton_self _) h1'
    · rfl
  have key : c = singleColouring hW 0 := h.colouring_ext D hb ht
  have := congrFun (congrArg Subtype.val key) g
  simp [c, singleColouring] at this

open Classical in
/-- The Euler characteristic of the foam: one for the membrane, one more for each side and one less
for each corner that is on the first web. -/
theorem eulerChar_eq (hΓ : ∀ e, Γ.thickness e = 1)
    (hW : ∀ f, (FoamBetween.polygonStep h D).thickness f = 1) :
    eulerChar (FoamBetween.polygonStep h D).vertex Finset.univ =
      1 + ((Finset.univ.filter fun j => Γ.netFlow (P j) (P (j + 1)) ≠ 0).card : ℤ) -
        (Finset.univ.filter fun k => ∃ e, Γ.tail e = P k ∨ Γ.head e = P k).card := by
  let c : Colouring 2 (FoamBetween.polygonStep h D).toFoam := singleColouring hW 0
  have hc : c.bichrome 0 1 = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun t => by
      simp [Colouring.bichrome, Colouring.pigments, c, singleColouring]
  have hb : (FoamBetween.polygonStep h D).bottomPigments c = fun _ => {0} := rfl
  have hS : ¬ ((0 : Fin 2) ∈ c.1 h.membraneFacet ↔ (1 : Fin 2) ∈ c.1 h.membraneFacet) := by
    simp [c, singleColouring]
  have h₁ : ∀ p q, Γ.pigmentFlow (fun _ => ({0} : Finset (Fin 2))) 1 p q = 0 := fun p q => by
    simp [PlaneWeb.pigmentFlow]
  have h₀ : ∀ p q, Γ.pigmentFlow (fun _ => ({0} : Finset (Fin 2))) 0 p q = Γ.netFlow p q :=
    fun p q => by
      have := Γ.sum_pigmentFlow (fun _ => ({0} : Finset (Fin 2))) (fun e => by rw [hΓ]; rfl) p q
      rwa [Fin.sum_univ_two, h₁, add_zero] at this
  refine (congrArg (eulerChar _) hc).symm.trans ((h.eulerChar_bichrome D c 0 1).trans ?_)
  rw [if_neg hS, hb]
  congr 3
  · rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, polygonSides, Finset.filter_image,
      Finset.card_image_of_injective]
    · simp only [PlaneWeb.mem_bichromePairs, h₀, h₁]
    · exact fun k j e => h.toFlowStep.side_inj e
  · ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pairEnds, PlaneWeb.bichromePairs,
      Finset.mem_image]
    simp [eq_comm]

/-- The dots of the foam at a colouring by one pigment. -/
theorem numerator_eq (hW : ∀ f, (FoamBetween.polygonStep h D).thickness f = 1) (i : ℕ)
    (hD : D = dotPower i) (a : Fin N) :
    (FoamBetween.polygonStep h D).numerator (singleColouring hW a) = MvPolynomial.X a ^ i := by
  subst hD
  refine (h.numerator_polygonStep _ (singleColouring hW a)).trans ?_
  rw [rename_dotPower]
  congr 2
  exact Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem ((singleColouring hW a).1 h.membraneFacet)
    (h.card_membrane (singleColouring hW a)) 0)

variable {D₀ D₁ D₂ : DrawnDiagram}

/-- The map `f` multiplies by `w` the coefficients at the colouring by `a`, in the factors of the
two webs. -/
def HasRoot (f : StateSpace N ℤ (D₀.resolution (orientedState D₀)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D₁.resolution (orientedState D₁))) (a : Fin N)
    (w : FractionRing (MvPolynomial (Fin N) ℤ)) : Prop :=
  ∀ v, stateVector N D₁ (orientedState D₁) (f v) (monochrome a) *
      (rootGauge (D₁.resolution (orientedState D₁)) a)⁻¹ =
    w * (stateVector N D₀ (orientedState D₀) v (monochrome a) *
      (rootGauge (D₀.resolution (orientedState D₀)) a)⁻¹)

/-- The numbers of maps multiply. -/
theorem HasRoot.comp {f : StateSpace N ℤ (D₀.resolution (orientedState D₀)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D₁.resolution (orientedState D₁))}
    {g : StateSpace N ℤ (D₁.resolution (orientedState D₁)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D₂.resolution (orientedState D₂))} {a : Fin N}
    {w w' : FractionRing (MvPolynomial (Fin N) ℤ)} (hg : HasRoot g a w') (hf : HasRoot f a w) :
    HasRoot (g.comp f) a (w' * w) := fun v => by
  rw [LinearMap.comp_apply, hg, hf, mul_assoc]

/-- **Maps into a circle** are determined by their numbers. -/
theorem HasRoot.ext (h₁ : D₁.IsUncoloured)
    (hc : ∀ γ, (D₁.resolution (orientedState D₁)).IsColouring γ → ∃ a : Fin N, γ = monochrome a)
    {f g : StateSpace N ℤ (D₀.resolution (orientedState D₀)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D₁.resolution (orientedState D₁))}
    {w : Fin N → FractionRing (MvPolynomial (Fin N) ℤ)} (hf : ∀ a, HasRoot f a (w a))
    (hg : ∀ a, HasRoot g a (w a)) : f = g := by
  refine LinearMap.ext fun v => stateVector_injective (funext fun γ => ?_)
  by_cases hγ : (D₁.resolution (orientedState D₁)).IsColouring γ
  · obtain ⟨a, rfl⟩ := hc γ hγ
    exact mul_right_cancel₀ (inv_ne_zero (rootGauge_ne_zero (isFillable_monochrome h₁ a)))
      ((hf a v).trans (hg a v).symm)
  · have key : ∀ x, stateVector N D₁ (orientedState D₁) x γ = 0 := fun x => by
      obtain ⟨x, rfl⟩ := classOfVector_surjective x
      rw [stateVector_classOfVector]
      exact eq_zero_of_mem_colourLattice x.2 hγ
    rw [key, key]

open Classical in
/-- **The number of a thin step**: its dots and a power of the value of a sphere.  Twice the
exponent is the Euler characteristic with the growth of circles. -/
theorem exists_hasRoot (h₀ : D₀.IsUncoloured) (h₁ : D₁.IsUncoloured)
    (h : IsPolygonStep (D₀.resolution (orientedState D₀)) (D₁.resolution (orientedState D₁)) 1 P C)
    {j : Fin n} (hj : (D₀.resolution (orientedState D₀)).netFlow (P j) (P (j + 1)) = 0) (i : ℕ) :
    ∃ p : ℤ, 2 * p =
        1 + ((Finset.univ.filter fun j =>
            (D₀.resolution (orientedState D₀)).netFlow (P j) (P (j + 1)) ≠ 0).card : ℤ) -
          (Finset.univ.filter fun k => ∃ e, (D₀.resolution (orientedState D₀)).tail e = P k ∨
            (D₀.resolution (orientedState D₀)).head e = P k).card +
          (D₁.resolution (orientedState D₁)).circlesOf Finset.univ -
          (D₀.resolution (orientedState D₀)).circlesOf Finset.univ ∧
      ∀ a : Fin N, HasRoot (StateSpace.foamMap N ℤ (FoamBetween.polygonStep h (dotPower i))) a
        (algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X a ^ i) * sphereRoot a ^ p) := by
  have hW := thickness_eq h (dotPower i) (thickness_orientedState h₀) (thickness_orientedState h₁)
  obtain ⟨p, hp⟩ := FloerLinks.OnePigment.even_eulerChar_add _ hW (isFillable_monochrome h₀ 0)
    (isFillable_monochrome h₁ 0)
  rw [← eulerChar_eq h (dotPower i) (thickness_orientedState h₀) hW]
  refine ⟨p, by rw [hp]; ring, fun a v => ?_⟩
  rw [stateVector_foamMap_of_top h₀ h₁ hW (exists_topSide h _ hW hj), foamRoot,
    numerator_eq h _ hW i rfl, hp, ← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]

end Supplements.ThinStep
