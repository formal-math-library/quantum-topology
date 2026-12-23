/-
The classes of the zeros of sections.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.ConeClass
import Canon.Lemmas.GromovWitten.BehrendFantechi.Localisation
import Canon.Lemmas.GromovWitten.Orbibundle.ChartStabilizer
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Degree
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.BranchedPoint
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral

/-!
# The classes of the zeros of sections

An equivariant section of an orbibundle `O` over the total space of an orbibundle `E` gives a chart
of an obstruction theory for the space of its zeros.  The image of the cycle of the normal cone is
here the class that one expects.

## Main definitions

* `GromovWitten.IsEquivariantSection`: an equivariant section.
* `GromovWitten.IsEquivariantSection.obstructionChart`: the chart of its zeros.

## Main results

* `GromovWitten.hasConeClass_totalChart_iff`: without obstructions it is the fundamental class.
* `GromovWitten.hasConeClass_zeroSection_iff`: for a smooth space with the obstructions `O` it is
  the Euler class of `O`, capped with the fundamental class.
* `GromovWitten.hasConeClass_id_iff`: for non-degenerate zeros it is the fundamental class.
* `GromovWitten.hasConeClass_powChart_iff`: for the zero of `z ^ n` it is `n` times the point.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- The value of a class of a space with the trivial action at all its points. -/
theorem fixedPullback_toStill {B : Type} [TopologicalSpace B] (h)
    (x : ComplexCohomology (HomotopyQuotient Unit (Still B))) :
    fixedPullback (P := Still B) (toStill (.id B)) h x = toPolynomial B x := by
  rw [fixedPullback_apply, show borelInclusion (P := Still B) (toStill (.id B)) h = .id _ from
    homotopyQuotient_ext fun _ => rfl]
  exact congrArg (toPolynomial B) (DFunLike.congr_fun (singularCohomologyRingMap_id (R := ℂ)) x)

variable {B : Type} [TopologicalSpace B] {D r r' : ℕ} {chart : B → OrbifoldChart D B}
  {weight : B → ℕ} {w : Fin r → ℕ} {w' : Fin r' → ℕ}

/-- The **orbibundle of rank zero** over an orbifold. -/
def Orbibundle.ofBase (hB : IsOrbifoldAtlas weight chart) :
    Orbibundle chart (Fin.elim0 : Fin 0 → ℕ) where
  Total := B
  proj := .id B
  zero := .id B
  scale _ := id
  chartAt b :=
    { source := (chart b).source
      isOpen_source := (chart b).isOpen_source
      convex_source := (chart b).convex_source
      zero_mem := (chart b).zero_mem
      source_subset := subset_rfl
      act_mem := (chart b).act_mem
      rep := 1
      toFun := fun q => (chart b).toFun q.1
      continuousOn := (chart b).continuousOn.comp continuousOn_fst fun _ hq => hq.1
      isOpen_image := fun U hU hU' => by
        rw [← Function.comp_def, image_comp]
        exact (chart b).isOpen_image _ (image_subset_iff.2 fun q hq => (hU hq).1)
          (isOpenMap_fst _ hU')
      eq_iff := fun u hu u' hu' y y' => ((chart b).eq_iff u hu u' hu').trans
        (exists_congr fun γ => (and_iff_left (Subsingleton.elim _ _)).symm)
      proj_apply := fun _ _ _ => rfl }
  apply_zero := hB.apply_zero
  exists_eq b := ⟨0, hB.apply_zero b⟩
  zero_apply _ _ _ := rfl
  scale_apply _ _ _ _ _ := rfl
  exists_linear _ _ _ _ _ _ h := ⟨.refl ℂ _, fun _ => h⟩
  weight_pos i := i.elim0

variable {E : Orbibundle chart w} {O : Orbibundle chart w'} {ρ : E.LinearAction}
  {σ : O.LinearAction} {s : C(E.Total, O.Total)} {M : Type} [TopologicalSpace M]
  [MulAction (Unit → ℂˣ) M] {aut : M → ℕ} {i : C(B, M)}

/-- An **equivariant section** of an orbibundle `O` over the total space of an orbibundle `E`, which
vanishes at the zero vectors. -/
structure IsEquivariantSection (ρ : E.LinearAction) (σ : O.LinearAction)
    (s : C(E.Total, O.Total)) : Prop where
  proj_apply : ∀ x, O.proj (s x) = E.proj x
  apply_act : ∀ t x, s (ρ.act t x) = σ.act t (s x)
  apply_zero : ∀ b, s (E.zero b) = O.zero b

namespace IsEquivariantSection

/-- The **zeros** of an equivariant section. -/
def zeros (h : IsEquivariantSection ρ σ s) : SubMulAction (Unit → ℂˣ) ρ.Space where
  carrier := s ⁻¹' range O.zero
  smul_mem' t _ := fun ⟨b, hb⟩ => ⟨b, ((σ.act_zero (t ()) b).symm.trans
    (congrArg (σ.act (t ())) hb)).trans (h.apply_act _ _).symm⟩

/-- The zero vectors are zeros. -/
def zero (h : IsEquivariantSection ρ σ s) : C(B, h.zeros) :=
  ⟨fun b => ⟨E.zero b, b, (h.apply_zero b).symm⟩, E.zero.continuous.subtype_mk _⟩

/-- **The chart of the zeros of a section**, for a space `M` which is homeomorphic to them. -/
def obstructionChart (h : IsEquivariantSection ρ σ s)
    (hρ : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero) (e : h.zeros ≃ₜ M)
    (he : ∀ (t : Unit → ℂˣ) x, e (t • x) = t • e x) (hi : ∀ b, e (h.zero b) = i b)
    (ha : ∀ x, aut (e x) = E.stabilizerCard x.1) : ObstructionChart aut chart i where
  rank := r
  weight := w
  deformations := E
  action := ρ
  eq_zero_of_act := hρ
  obstructionRank := r'
  obstructionWeight := w'
  obstructions := O
  obstructionAction := σ
  toFun := s
  proj_toFun := h.proj_apply
  toFun_act := h.apply_act
  domain := h.zeros
  zero_mem b := (h.zero b).2
  exists_isOpen := ⟨univ, isOpen_univ, fun _ => (and_iff_right trivial).symm⟩
  toSpace := e
  isOpenMap_toSpace := e.isOpenMap
  toSpace_zero := hi
  power := 1
  power_pos := one_pos
  toSpace_smul t x := (he t x).trans (by rw [pow_one]; rfl)
  degree := 1
  degree_pos := one_pos
  finsum_div_stabilizerCard x := by
    refine (finsum_mem_congr (t := {x}) (Set.ext fun y => e.injective.eq_iff) fun _ _ => rfl).trans
      ((finsum_mem_singleton ..).trans ?_)
    rw [Nat.cast_one]
    exact (congrArg (fun n : ℕ => (n : ℚ) / _) (ha x)).trans
      (div_self (Nat.cast_ne_zero.2 (E.stabilizerCard_pos x.1).ne'))

/-- If only the zero vectors are zeros of a section, these are the points of the base. -/
def homeomorph (h : IsEquivariantSection ρ σ s)
    (h0 : ∀ x, s x ∈ range O.zero → x ∈ range E.zero) : h.zeros ≃ₜ Still B where
  toFun x := E.proj x.1
  invFun := h.zero
  left_inv x := by
    obtain ⟨b, hb⟩ := h0 _ x.2
    exact Subtype.ext ((congrArg E.zero ((congrArg E.proj hb).symm.trans (E.proj_zero b))).trans hb)
  right_inv := E.proj_zero
  continuous_toFun := E.proj.continuous.comp continuous_subtype_val
  continuous_invFun := h.zero.continuous

/-- **The chart of the base**, for a section whose zeros are the zero vectors. -/
def baseChart (hB : IsOrbifoldAtlas weight chart) (h : IsEquivariantSection ρ σ s)
    (hρ : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero)
    (h0 : ∀ x, s x ∈ range O.zero → x ∈ range E.zero) :
    ObstructionChart (fun b => weight (Orbibundle.ofStill B b)) chart (toStill (.id B)) :=
  h.obstructionChart hρ (h.homeomorph h0) (fun t x => ρ.proj_act (t ()) x.1) E.proj_zero fun x => by
    obtain ⟨b, hb⟩ := h0 _ x.2
    have h1 : E.proj x.1 = b := (congrArg E.proj hb).symm.trans (E.proj_zero b)
    rw [← hb, E.stabilizerCard_zero, hB.natCard_group, ← h1]
    rfl

variable [CompactSpace B] [T2Space B] [Nonempty B] {hB : IsOrbifoldAtlas weight chart}
  {v : EquivariantHomology (Still B)}

/-- **The class of the base** for a section whose zeros are the zero vectors is the quotient `a` of
the Euler classes of `O` and `E`, capped with the fundamental class. -/
theorem hasConeClass_baseChart_iff (h : IsEquivariantSection ρ σ s)
    (hρ : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero)
    (h0 : ∀ x, s x ∈ range O.zero → x ∈ range E.zero) {a : (ComplexCohomology B)[X]}
    (ha : a * ρ.euler = σ.euler) :
    (h.baseChart hB hρ h0).HasConeClass hB v ↔
      ∀ x, v x = (coeffForm hB.integral (toPolynomial B x * a)).toLaurent := by
  have : T2Space (Still B) := inferInstanceAs (T2Space B)
  refine (ObstructionChart.hasConeClass_iff_hasClass ..).trans
    ((ObstructionChart.hasClass_iff_of_mul_euler (K := h.baseChart hB hρ h0) (a := a)
      (h.homeomorph h0).bijective rfl (fun t x hx => ?_) ha).trans (forall_congr' fun x => ?_))
  · exact (E.unweighted.scale_eq_self (h0 x hx) _).symm ▸ hx
  · rw [fixedPullback_toStill, show (h.baseChart hB hρ h0).degree = 1 from rfl, Nat.cast_one,
      inv_one, one_smul]

end IsEquivariantSection

/-- The zero section of `O` is a section over the base. -/
theorem isEquivariantSection_zero (hB : IsOrbifoldAtlas weight chart) (σ : O.LinearAction) :
    IsEquivariantSection (Orbibundle.ofBase hB).scaleAction σ O.zero where
  proj_apply := O.proj_zero
  apply_act t b := (σ.act_zero t b).symm
  apply_zero _ := rfl

/-- The vectors of `E` are a section over `E`. -/
theorem isEquivariantSection_id (ρ : E.LinearAction) : IsEquivariantSection ρ ρ (.id _) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- A space without obstructions consists of the zeros of a section of the bundle of rank zero. -/
theorem isEquivariantSection_proj (hB : IsOrbifoldAtlas weight chart) (ρ : E.LinearAction) :
    IsEquivariantSection ρ (Orbibundle.ofBase hB).scaleAction E.proj where
  proj_apply _ := rfl
  apply_act := ρ.proj_act
  apply_zero := E.proj_zero

variable [CompactSpace B] [T2Space B] [Nonempty B] {v : EquivariantHomology (Still B)}

/-- **The class of a smooth space with the obstructions `O`** is the Euler class of `O`, capped with
the fundamental class. -/
theorem hasConeClass_zeroSection_iff (hB : IsOrbifoldAtlas weight chart) (σ : O.LinearAction) :
    ((isEquivariantSection_zero hB σ).baseChart hB (fun b _ => ⟨b, rfl⟩)
      fun b _ => ⟨b, rfl⟩).HasConeClass hB v ↔
        ∀ x, v x = (coeffForm hB.integral (toPolynomial B x * σ.euler)).toLaurent := by
  refine (isEquivariantSection_zero hB σ).hasConeClass_baseChart_iff _ _ ?_
  rw [Orbibundle.euler_scaleAction]
  exact mul_one _

/-- **The class of non-degenerate zeros** is the fundamental class. -/
theorem hasConeClass_id_iff (hB : IsOrbifoldAtlas weight chart)
    (hρ : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero) :
    ((isEquivariantSection_id ρ).baseChart hB hρ fun _ => id).HasConeClass hB v ↔
      ∀ x, v x = (coeffForm hB.integral (toPolynomial B x)).toLaurent :=
  ((isEquivariantSection_id ρ).hasConeClass_baseChart_iff hρ _ (one_mul _)).trans
    (forall_congr' fun x => by rw [mul_one])

variable (ρ) in
/-- The zero vectors in the total space of an orbibundle with an action. -/
def Orbibundle.LinearAction.zero : C(B, ρ.Space) :=
  E.zero

/-- **The chart of the total space** of an orbibundle, without obstructions. -/
def totalChart (hB : IsOrbifoldAtlas weight chart)
    (hρ : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero) :
    ObstructionChart (M := ρ.Space) E.stabilizerCard chart ρ.zero :=
  (isEquivariantSection_proj hB ρ).obstructionChart hρ
    { toFun := Subtype.val
      invFun x := ⟨x, E.proj x, rfl⟩
      continuous_invFun := continuous_id.subtype_mk _ }
    (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl

/-- **Without obstructions** the class is the fundamental class: the integral over the total space
of `E` is the integral over the base of the quotient by the Euler class of `E`. -/
theorem hasConeClass_totalChart_iff (hB : IsOrbifoldAtlas weight chart)
    (hρ : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero)
    {v : EquivariantHomology ρ.Space} :
    (totalChart hB hρ).HasConeClass hB v ↔ ∀ x b,
      fixedPullback ρ.zero (fun t => ρ.act_zero (t ())) x = b * ρ.euler →
        v x = (coeffForm hB.integral b).toLaurent := by
  have : T2Space ρ.Space := E.t2Space
  refine (ObstructionChart.hasConeClass_iff_hasClass ..).trans
    ((ObstructionChart.hasClass_iff_forall_mul_euler (K := totalChart hB hρ)
      (Homeomorph.bijective _) rfl fun t x hx => ⟨_, rfl⟩).trans (forall₂_congr fun x b => ?_))
  have h1 : (totalChart hB hρ).obstructionAction.euler = 1 := Orbibundle.euler_scaleAction _
  rw [h1, mul_one, show (totalChart hB hρ).degree = 1 from rfl, Nat.cast_one, inv_one, one_smul]
  rfl

/-- The point as an orbifold. -/
theorem isOrbifoldAtlas_pointChart :
    IsOrbifoldAtlas (fun _ : Unit => 1) fun _ : Unit => pointChart where
  apply_zero _ := rfl
  weight_eq _ _ _ := ((Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans
    (Nat.card_unique (α := Unit))).symm
  compatible _ _ U _ hU hU0 _ := ⟨U, subset_rfl, hU, hU0, id, differentiableOn_id, injOn_id _,
    fun _ _ => mem_univ _, fun _ _ => rfl⟩

variable {n : ℕ} (hn : 0 < n)

/-- The function `z ^ n` on the plane is a section of an orbibundle with the weight `n`. -/
theorem isEquivariantSection_pow :
    IsEquivariantSection (pointBundle (fun _ : Fin 1 => 1) fun _ => one_pos).scaleAction
      (pointBundle (fun _ : Fin 1 => n) fun _ => hn).scaleAction
        ⟨fun z i => (z i : ℂ) ^ n, continuous_pi fun i => (continuous_apply i).pow n⟩ where
  proj_apply _ := rfl
  apply_act t x := funext fun i => (mul_pow ((t : ℂ) ^ 1) (x i) n).trans (by rw [pow_one]; rfl)
  apply_zero _ := funext fun _ => zero_pow hn.ne'

/-- **The chart of a point**, as the zero of the function `z ^ n` on the plane. -/
def powChart : ObstructionChart (M := Still Unit) (fun _ => 1) (fun _ => pointChart)
    (toStill (.id Unit)) :=
  (isEquivariantSection_pow hn).baseChart isOrbifoldAtlas_pointChart
    (fun x hx => ⟨(), funext fun i => by
      have h : (-1 : ℂ) ^ 1 * x i = x i := congrFun (hx (-1) (by simp)) i
      rw [pow_one, neg_one_mul] at h
      exact (self_eq_neg.1 h.symm).symm⟩)
    fun _ ⟨_, hx⟩ => ⟨(), funext fun i => (eq_zero_of_pow_eq_zero (congrFun hx i).symm).symm⟩

/-- **The zero of `z ^ n`** has `n` times the class of the point. -/
theorem hasConeClass_powChart_iff {v : EquivariantHomology (Still Unit)} :
    (powChart hn).HasConeClass isOrbifoldAtlas_pointChart v ↔ ∀ x, v x = ((n : ℂ) •
      coeffForm isOrbifoldAtlas_pointChart.integral (toPolynomial Unit x)).toLaurent := by
  have h (k : ℕ) (hk : 0 < k) :
      (pointBundle (fun _ : Fin 1 => k) fun _ => hk).scaleAction.euler = C ((k : ℂ) • 1) * X := by
    rw [Orbibundle.euler_scaleAction, Orbibundle.eulerOfRank_pointBundle, pow_one,
      Finset.univ_unique, Finset.prod_singleton]
  refine ((isEquivariantSection_pow hn).hasConeClass_baseChart_iff _ _
    (a := C ((n : ℂ) • 1)) ?_).trans (forall_congr' fun x => ?_)
  · rw [h, h, Nat.cast_one, one_smul, C_1, one_mul]
  · rw [show toPolynomial Unit x * C ((n : ℂ) • 1) = (n : ℂ) • toPolynomial Unit x from
      Polynomial.ext fun j => by rw [coeff_mul_C, mul_smul_comm, mul_one, coeff_smul],
      map_smul (coeffForm _)]

/-- **The degree** of the zero of `z ^ n` is `n`. -/
theorem degree_powChart {v : EquivariantHomology (Still Unit)}
    (hv : (powChart hn).HasConeClass isOrbifoldAtlas_pointChart v) : v.degree = n := by
  have h : isOrbifoldAtlas_pointChart.integral 1 = 1 :=
    (mul_one _).symm.trans ((congrArg _ Nat.cast_one.symm).trans
      (isOrbifoldAtlas_pointChart.integral_one_mul_weight ()))
  refine ((hasConeClass_powChart_iff hn).1 hv 1).trans ?_
  have h1 : coeffForm isOrbifoldAtlas_pointChart.integral 1 = 1 := Polynomial.ext fun j => by
    rw [coeff_coeffForm, coeff_one, coeff_one, apply_ite isOrbifoldAtlas_pointChart.integral, h,
      map_zero]
  rw [map_one (toPolynomial Unit), h1, Nat.cast_smul_eq_nsmul, map_nsmul, map_one, nsmul_one]

end GromovWitten
