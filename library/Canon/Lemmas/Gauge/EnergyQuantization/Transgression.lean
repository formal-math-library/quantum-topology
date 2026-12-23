/-
The transgression of the second Chern form between two connection forms, in coordinates.
-/
import Canon.Lemmas.Gauge.EnergyQuantization.ChernSimons

/-!
# Transgression in coordinates

For two forms `a`, `b` of connections on one bundle and `c = b - a` the three-form
`τ (c ∧ (F a + F b)) - (1/3) τ (c ∧ c ∧ c)` is unchanged by conjugation of `c`, `F a` and `F b`.
It differs from the difference of the Chern–Simons forms of `b` and `a` by `d τ (b ∧ a)`, so
its differential is the difference of the second Chern forms.

## Main definitions

* `Gauge.EnergyQuantization.transTerm`: the transgression before antisymmetrisation.

## Main results

* `Gauge.EnergyQuantization.alt4_pd_transTerm`: its differential.
* `Gauge.EnergyQuantization.transTerm_conj`, `Gauge.EnergyQuantization.pontryagin_conj`: both
  forms are unchanged by a change of gauge.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Gauge.EnergyQuantization

open CurvatureEstimates (Space basisVec pd)

variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] (τ : 𝔹 →L[ℝ] ℝ)
  {a b : Fin 4 → Space 4 → 𝔹} {U : Set (Space 4)} {x : Space 4}

/-- The transgression `τ (c ∧ (F a + F b)) - (1/3) τ (c ∧ c ∧ c)`, `c = b - a`, before
antisymmetrisation. -/
def transTerm (a b : Fin 4 → Space 4 → 𝔹) (x : Space 4) (i j k : Fin 4) : ℝ :=
  1 / 2 * τ ((b i x - a i x) * (formCurv a j k x + formCurv b j k x)) -
    1 / 3 * τ ((b i x - a i x) * (b j x - a j x) * (b k x - a k x))

/-- The transgression is the difference of the Chern–Simons forms less an exact form: the identity
at a point. -/
theorem alt3_transgression (hτ : ∀ p q, τ (p * q) = τ (q * p)) (A B : Fin 4 → 𝔹)
    (D E : Fin 4 → Fin 4 → 𝔹) (i j k : Fin 4) :
    alt3 (fun p q r => 1 / 2 * τ ((B p - A p) *
        (D q r - D r q + (A q * A r - A r * A q) + (E q r - E r q + (B q * B r - B r * B q)))) -
        1 / 3 * τ ((B p - A p) * (B q - A q) * (B r - A r))) i j k =
      alt3 (fun p q r => (τ (B p * E q r) + 2 / 3 * τ (B p * B q * B r)) -
        (τ (A p * D q r) + 2 / 3 * τ (A p * A q * A r)) -
        (τ (E p q * A r) + τ (B q * D p r))) i j k := by
  have hAi : ∀ p q, τ (p * (q * A i)) = τ (A i * (p * q)) := fun p q => trace_cycle τ hτ _ _ _
  have hBi : ∀ p q, τ (p * (q * B i)) = τ (B i * (p * q)) := fun p q => trace_cycle τ hτ _ _ _
  have hAi' : ∀ p q, τ (p * (A i * q)) = τ (A i * (q * p)) := fun p q => by
    rw [trace_cycle τ hτ, trace_cycle τ hτ]
  have hBi' : ∀ p q, τ (p * (B i * q)) = τ (B i * (q * p)) := fun p q => by
    rw [trace_cycle τ hτ, trace_cycle τ hτ]
  have hE : ∀ p q r, τ (E p q * A r) = τ (A r * E p q) := fun p q r => hτ _ _
  simp only [alt3, mul_add, mul_sub, sub_mul, map_add, map_sub, mul_assoc, hE, hAi, hBi,
    hAi', hBi']
  ring

/-- The differential of an antisymmetrised three-form. -/
theorem alt4_pd_eq {g : Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ}
    (hg : ∀ j k l, DifferentiableAt ℝ (g j k l) x) :
    alt4 (fun i j k l => pd i (g j k l) x) =
      pd 0 (fun y => alt3 (fun p q r => g p q r y) 1 2 3) x -
        pd 1 (fun y => alt3 (fun p q r => g p q r y) 0 2 3) x +
        pd 2 (fun y => alt3 (fun p q r => g p q r y) 0 1 3) x -
        pd 3 (fun y => alt3 (fun p q r => g p q r y) 0 1 2) x := by
  have h : ∀ i j k l, pd i (fun y => alt3 (fun p q r => g p q r y) j k l) x =
      alt3 (fun p q r => pd i (g p q r) x) j k l := by
    intro i j k l
    simp only [pd, alt3]
    rw [fderiv_fun_sub (((((hg _ _ _).fun_add (hg _ _ _)).fun_add (hg _ _ _)).fun_sub
        (hg _ _ _)).fun_sub (hg _ _ _)) (hg _ _ _),
      fderiv_fun_sub ((((hg _ _ _).fun_add (hg _ _ _)).fun_add (hg _ _ _)).fun_sub (hg _ _ _))
        (hg _ _ _),
      fderiv_fun_sub (((hg _ _ _).fun_add (hg _ _ _)).fun_add (hg _ _ _)) (hg _ _ _),
      fderiv_fun_add ((hg _ _ _).fun_add (hg _ _ _)) (hg _ _ _),
      fderiv_fun_add (hg _ _ _) (hg _ _ _)]
    rfl
  simp only [h, alt4]

section Smooth

variable (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
include hU ha

/-- The curvature of a smooth form is smooth. -/
theorem contDiffOn_formCurv (i j : Fin 4) : ContDiffOn ℝ ∞ (formCurv a i j) U :=
  ((contDiffOn_pd hU ((ha j).of_le (by simp)) i).sub
    (contDiffOn_pd hU ((ha i).of_le (by simp)) j)).add
    (((ha i).mul (ha j)).sub ((ha j).mul (ha i)))

variable (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
include hb

/-- The transgression of smooth forms is smooth. -/
theorem contDiffOn_transTerm (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => transTerm τ a b y i j k) U :=
  (contDiffOn_const.mul (τ.contDiff.comp_contDiffOn (((hb i).sub (ha i)).mul
    ((contDiffOn_formCurv hU ha j k).add (contDiffOn_formCurv hU hb j k))))).sub
    (contDiffOn_const.mul (τ.contDiff.comp_contDiffOn
      ((((hb i).sub (ha i)).mul ((hb j).sub (ha j))).mul ((hb k).sub (ha k)))))

/-- The transgression is the difference of the Chern–Simons forms less `d τ (b ∧ a)`. -/
theorem alt3_transTerm (hτ : ∀ p q, τ (p * q) = τ (q * p)) (hx : x ∈ U) (i j k : Fin 4) :
    alt3 (transTerm τ a b x) i j k =
      alt3 (fun p q r => csTerm τ b x p q r - csTerm τ a x p q r -
        pd p (fun y => τ (b q y * a r y)) x) i j k := by
  have hd : ∀ i, DifferentiableAt ℝ (a i) x := fun i =>
    ((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hd' : ∀ i, DifferentiableAt ℝ (b i) x := fun i =>
    ((hb i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h : ∀ p q r, pd p (fun y => τ (b q y * a r y)) x =
      τ (pd p (b q) x * a r x) + τ (b q x * pd p (a r) x) := fun p q r => by
    rw [pd_clm τ ((hd' q).fun_mul (hd r)), pd_mul (hd' q) (hd r), map_add]
  simp only [h]
  exact alt3_transgression τ hτ (fun i => a i x) (fun i => b i x) (fun i j => pd i (a j) x)
    (fun i j => pd i (b j) x) i j k

/-- **The differential of the transgression** is the difference of the second Chern forms. -/
theorem alt4_pd_transTerm (hτ : ∀ p q, τ (p * q) = τ (q * p)) (hx : x ∈ U) :
    alt4 (fun i j k l => pd i (fun y => transTerm τ a b y j k l) x) =
      pontryagin τ b x - pontryagin τ a x := by
  have hmix : ∀ k l, ContDiffOn ℝ ∞ (fun y => τ (b k y * a l y)) U := fun k l =>
    τ.contDiff.comp_contDiffOn ((hb k).mul (ha l))
  have hdmix : ∀ j k l, ContDiffOn ℝ ∞ (fun y => pd j (fun z => τ (b k z * a l z)) y) U :=
    fun j k l => contDiffOn_pd hU ((hmix k l).of_le (by simp)) j
  have hcb := fun j k l => ((contDiffOn_csTerm τ hU hb j k l).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)
  have hca := fun j k l => ((contDiffOn_csTerm τ hU ha j k l).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdm := fun j k l => ((hdmix j k l).contDiffAt (hU.mem_nhds hx)).differentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  set S : Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ := fun j k l y =>
    csTerm τ b y j k l - csTerm τ a y j k l - pd j (fun z => τ (b k z * a l z)) y
  have hS : ∀ j k l, DifferentiableAt ℝ (S j k l) x := fun j k l =>
    ((hcb j k l).sub (hca j k l)).sub (hdm j k l)
  have hT := fun j k l => ((contDiffOn_transTerm τ hU ha hb j k l).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have heq : ∀ i j k l, pd i (fun y => alt3 (transTerm τ a b y) j k l) x =
      pd i (fun y => alt3 (fun p q r => S p q r y) j k l) x := fun i j k l => by
    have : (fun y => alt3 (transTerm τ a b y) j k l) =ᶠ[𝓝 x]
        fun y => alt3 (fun p q r => S p q r y) j k l :=
      (hU.eventually_mem hx).mono fun y hy => alt3_transTerm τ hU ha hb hτ hy j k l
    simp only [pd, this.fderiv_eq]
  rw [alt4_pd_eq hT, heq, heq, heq, heq, ← alt4_pd_eq hS, pontryagin_eq τ hτ hU hb hx,
    pontryagin_eq τ hτ hU ha hx]
  have hs : ∀ i j k l, pd i (fun y => pd j (fun z => τ (b k z * a l z)) y) x =
      pd j (fun y => pd i (fun z => τ (b k z * a l z)) y) x := fun i j k l =>
    pd_pd_comm (((hmix k l).contDiffAt (hU.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.2 le_top)) i j
  have hsub : ∀ i j k l, pd i (S j k l) x = pd i (fun y => csTerm τ b y j k l) x -
      pd i (fun y => csTerm τ a y j k l) x -
      pd i (fun y => pd j (fun z => τ (b k z * a l z)) y) x := fun i j k l => by
    show fderiv ℝ (fun y => csTerm τ b y j k l - csTerm τ a y j k l -
      pd j (fun z => τ (b k z * a l z)) y) x (basisVec i) = _
    rw [fderiv_fun_sub ((hcb j k l).fun_sub (hca j k l)) (hdm j k l),
      fderiv_fun_sub (hcb j k l) (hca j k l)]
    rfl
  simp only [hsub, alt4, alt3, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  ring

end Smooth

section Conjugation

variable {a' b' : Fin 4 → Space 4 → 𝔹} {u w : 𝔹}

/-- A trace of a product of conjugates is the trace of the product. -/
theorem trace_mul_conj (hτ : ∀ p q, τ (p * q) = τ (q * p)) (hwu : u * w = 1) (p q : 𝔹) :
    τ (w * p * u * (w * q * u)) = τ (p * q) := by
  rw [show w * p * u * (w * q * u) = w * (p * (u * w) * q * u) by simp only [mul_assoc], hwu,
    mul_one, hτ, mul_assoc (p * q), hwu, mul_one]

/-- The second Chern density is unchanged when the curvature is conjugated. -/
theorem pontryagin_conj (hτ : ∀ p q, τ (p * q) = τ (q * p)) (hwu : u * w = 1)
    (hF : ∀ i j, formCurv a' i j x = w * formCurv a i j x * u) :
    pontryagin τ a' x = pontryagin τ a x := by
  simp only [pontryagin, hF, trace_mul_conj τ hτ hwu]

/-- The transgression is unchanged when the difference and the curvatures are conjugated. -/
theorem transTerm_conj (hτ : ∀ p q, τ (p * q) = τ (q * p)) (hwu : u * w = 1)
    (hc : ∀ i, b' i x - a' i x = w * (b i x - a i x) * u)
    (hF : ∀ i j, formCurv a' i j x = w * formCurv a i j x * u)
    (hF' : ∀ i j, formCurv b' i j x = w * formCurv b i j x * u) (i j k : Fin 4) :
    transTerm τ a' b' x i j k = transTerm τ a b x i j k := by
  have h3 : ∀ p q : 𝔹, w * p * u * (w * q * u) = w * (p * q) * u := fun p q => by
    rw [show w * p * u * (w * q * u) = w * (p * (u * w) * q) * u by simp only [mul_assoc], hwu,
      mul_one]
  have h1 : ∀ p : 𝔹, τ (w * p * u) = τ p := fun p => by
    rw [hτ, ← mul_assoc, hwu, one_mul]
  simp only [transTerm, hc, hF, hF', ← add_mul, ← mul_add, h3, h1]

end Conjugation

end Gauge.EnergyQuantization

end
