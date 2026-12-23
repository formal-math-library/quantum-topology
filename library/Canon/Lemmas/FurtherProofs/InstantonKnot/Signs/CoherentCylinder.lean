/-
Coherent orientations of the linearised equations over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EqualSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LabelSystems
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoEnds

/-!
# Coherent orientations over a cylinder

The cylinder over a slice is a manifold with two ends, and the cylinders over its ends are this
cylinder again.  Signs in normal form of its operators orient the linearised equations at all
connections.  These orientations are coherent with themselves.

## Main result

* `FurtherProofs.InstantonKnot.SliceDatum.exists_isCoherent`: **coherent orientations** which are
  given by signs in normal form.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Function Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Second

variable {E F E₁ F₁ E₂ F₂ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F}
  {σ₁ : BorderFunction E₁ F₁} {σ₂ σ₂' : BorderFunction E₂ F₂} {χ : ℤ}

/-- The signs over the second piece are replaced by equal ones. -/
private theorem Multiplies.of_second (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hσ₂ : IsMultiple 1 𝒟₂ σ₂ σ₂') : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂' :=
  fun _ _ _ _ S₁ S₂ h₁ h₂ i₁ i₂ => by
    rw [hσ₂ S₂ h₂ i₂, one_mul]
    exact h S₁ S₂ h₁ h₂ i₁ i₂

private theorem Multiplies.congr {𝒟' : Set (E →L[ℝ] F)} {𝒟₁' : Set (E₁ →L[ℝ] F₁)}
    {σ' : BorderFunction E F} {σ₁' : BorderFunction E₁ F₁} {χ' : ℤ}
    (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hχ : χ' = χ) (h𝒟 : 𝒟' = 𝒟) (hσ : σ' = σ)
    (h𝒟₁ : 𝒟₁' = 𝒟₁) (hσ₁ : σ₁' = σ₁) (hσ₂ : σ₂' = σ₂) :
    Multiplies l P χ' 𝒟' σ' 𝒟₁' σ₁' 𝒟₂ σ₂' := by
  subst hχ h𝒟 hσ h𝒟₁ hσ₁ hσ₂
  exact h

end Second

private theorem Orientation.IsGivenBy.congr {E F Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
    {A : Y → E →L[ℝ] F} {o : Orientation A} {𝒟 𝒟' : Y → Set (E →L[ℝ] F)}
    {σ σ' : Y → BorderFunction E F} (h : o.IsGivenBy 𝒟 σ) (h𝒟 : ∀ y, 𝒟 y = 𝒟' y)
    (hσ : ∀ y, σ y = σ' y) : o.IsGivenBy 𝒟' σ' := by
  obtain rfl : 𝒟 = 𝒟' := funext h𝒟
  obtain rfl : σ = σ' := funext hσ
  exact h

section Factor

variable {κ R : Type*} {𝓛 : κ → Type*} [LinearOrder R] {ε : κ → ℝ} {d : ∀ k, 𝓛 k → ZMod 2}

/-- The sign of a change of the limit at the only end on its side. -/
private theorem endSign_const {r : R} {a : (∀ k, 𝓛 k) → ZMod 2} {x : ∀ k, 𝓛 k} {k : κ} {t : 𝓛 k} :
    endSign ε (fun _ => r) d a x k t =
      if ε k = 1 then (-1) ^ ((d k (x k) + d k t) * a x).val else 1 := by
  simp [endSign]

end Factor

namespace SliceDatum

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} {v : N.UnitForm}
  {d : Label v → ZMod 2}

/-- The degrees `d` at both ends of the cylinder. -/
private def degrees (d : Label v → ZMod 2) (k : Fin 1 ⊕ Fin 1) : Label (v.atEnds k) → ZMod 2 :=
  k.rec (fun _ => d) fun _ => d

/-- The signs `σ` at both ends of the cylinder. -/
private def signsAt (σ : Label v → Label v → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) (k : Fin 1 ⊕ Fin 1) :
    Label (v.atEnds k) → Label (v.atEnds k) → BorderFunction
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2
        (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).frame.cylinder.volume) :=
  k.rec (fun _ => σ) fun _ => σ

variable {τ : Label v → Label v → N.frame.cylinder.Metric → BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

/-- Coherent signs for all metrics, which are in normal form for the metric of the cylinder. -/
private theorem exists_areNormalSigns (hN : N.term.IsRegular)
    (hd : ∀ s t : Label v, HasParity (N.lines 1 s.term t.term) (d s + d t))
    (hd' : ∀ C C' : ComplexTerm v, d (.inr C) = d (.inr C')) :
    ∃ τ : Label v → Label v → N.frame.cylinder.Metric → BorderFunction
        N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume),
      AreNormalSigns d (fun s t => τ t s 1) ∧
      (∀ s t, OrientsMoving N.bundle.cylinder.metricOperator (N.cylinder.labelClass (s.atEnds t))
        (τ s t)) ∧
      (∀ s t u G, Multiplies atTop (N.cylinder.pieces (.inl 0)) 1
        (N.cylinder.labelClass (u.atEnds t) G) (τ u t G) (N.cylinder.labelClass (s.atEnds t) G)
        (τ s t G) (N.lines (-1) s.term u.term) (τ u s 1)) ∧
      ∀ s t u G, Multiplies atTop (N.cylinder.pieces (.inr 0))
        ((-1) ^ ((d t + d u) * (d s + d t)).val)
        (N.cylinder.labelClass (s.atEnds u) G) (τ s u G) (N.cylinder.labelClass (s.atEnds t) G)
        (τ s t G) (N.lines 1 t.term u.term) (τ t u 1) := by
  have h : (-1 : ℝ) * -1 = 1 := by norm_num
  obtain ⟨σ, hσ⟩ := exists_isNormalLine_neg hN hd hd' h
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_cylinderSigns hN hσ hd
  refine ⟨τ, ⟨fun h => ?_, fun s t => ?_, hd, hd'⟩, h1, fun s t u G => ?_, fun s t u G => ?_⟩
  · exact hσ.of_isMultiple_one (fun r s t => .of_forall fun a =>
      isGlueing_lines h (Label.isInvertible_line hN) a r s t)
      (fun g s t T hT => Label.conjugate_mem_lines g hT) fun s t =>
        (congrArg (fun D => IsMultiple 1 D (σ s t) (τ t s 1)) lines_neg).mpr (h2 t s)
  · exact (congrArg (fun D => Orients D (τ s t 1)) (labelClass_atEnds hN s t)).mp
      ((h1 s t).orients 1)
  · exact (h3 s t u G).of_second
      ((congrArg (fun D => IsMultiple 1 D (σ s u) (τ u s 1)) lines_neg).mpr (h2 u s))
  · exact (h4 s t u G).of_second (h2 t u)

private theorem eq_atEnds (x : ∀ k, Label (v.atEnds k)) :
    x = Label.atEnds (v := v) (x (.inl 0)) (x (.inr 0)) :=
  funext <| Sum.forall.2 ⟨Fin.forall_fin_one.2 rfl, Fin.forall_fin_one.2 rfl⟩

private theorem update_inl (x : ∀ k, Label (v.atEnds k)) (t : Label v) :
    update x (.inl 0) t = Label.atEnds (v := v) t (x (.inr 0)) :=
  funext <| Sum.forall.2 ⟨Fin.forall_fin_one.2 (update_self ..), Fin.forall_fin_one.2
    (update_of_ne Sum.inr_ne_inl ..)⟩

private theorem update_inr (x : ∀ k, Label (v.atEnds k)) (t : Label v) :
    update x (.inr 0) t = Label.atEnds (v := v) (x (.inl 0)) t :=
  funext <| Sum.forall.2 ⟨Fin.forall_fin_one.2 (update_of_ne Sum.inl_ne_inr ..),
    Fin.forall_fin_one.2 (update_self ..)⟩

private theorem sum_degrees (x : ∀ k, Label (v.atEnds k)) :
    ∑ k, degrees d k (x k) = d (x (.inl 0)) + d (x (.inr 0)) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  rfl

open QuaternionBundle.Ends (labelSign)

private theorem labelSign_inl (x : ∀ k, Label (v.atEnds k)) (t : Label v) :
    labelSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0) (degrees d) 0 x (.inl 0) t = 1 :=
  endSign_const.trans (if_neg (by norm_num))

private theorem labelSign_inr (x : ∀ k, Label (v.atEnds k)) (t : Label v) :
    labelSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0) (degrees d) 0 x (.inr 0) t =
      (-1) ^ ((d (x (.inr 0)) + d t) * (d (x (.inl 0)) + d (x (.inr 0)))).val := by
  refine endSign_const.trans ((if_pos rfl).trans ?_)
  rw [zero_add, sum_degrees]
  rfl

section Signs

variable (hN : N.term.IsRegular) (hσ : AreNormalSigns d fun s t => τ t s 1)
  (h₁ : ∀ s t, OrientsMoving N.bundle.cylinder.metricOperator (N.cylinder.labelClass (s.atEnds t))
    (τ s t))
  (h₂ : ∀ s t u G, Multiplies atTop (N.cylinder.pieces (.inl 0)) 1
    (N.cylinder.labelClass (u.atEnds t) G) (τ u t G) (N.cylinder.labelClass (s.atEnds t) G)
    (τ s t G) (N.lines (-1) s.term u.term) (τ u s 1))
  (h₃ : ∀ s t u G, Multiplies atTop (N.cylinder.pieces (.inr 0))
    ((-1) ^ ((d t + d u) * (d s + d t)).val)
    (N.cylinder.labelClass (s.atEnds u) G) (τ s u G) (N.cylinder.labelClass (s.atEnds t) G)
    (τ s t G) (N.lines 1 t.term u.term) (τ t u 1))

include hN in
private theorem isRegular_atEnds : ∀ k : Fin 1 ⊕ Fin 1,
    (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular :=
  Sum.rec (fun _ => hN) fun _ => hN

include hσ in
private theorem areNormalSigns_atEnds : ∀ k : Fin 1 ⊕ Fin 1,
    AreNormalSigns (degrees d k) (signsAt (fun s t => τ t s 1) k) :=
  Sum.rec (fun _ => hσ) fun _ => hσ

include h₂ h₃ in
private theorem multiplies_atEnds : ∀ (k : Fin 1 ⊕ Fin 1) (x : ∀ k, Label (v.atEnds k))
    (t : Label (v.atEnds k)) (G : N.frame.cylinder.Metric), Multiplies atTop (N.cylinder.pieces k)
      (labelSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0) (degrees d) 0 x k t)
      (N.cylinder.labelClass (update x k t) G)
      (τ (update x k t (.inl 0)) (update x k t (.inr 0)) G)
      (N.cylinder.labelClass x G) (τ (x (.inl 0)) (x (.inr 0)) G)
      ((Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).lines
        (Sum.elim (fun _ => -1) (fun _ => 1) k) (x k).term t.term)
      (endSigns (Sum.elim (fun _ => -1) (fun _ => 1) k) (signsAt (fun s t => τ t s 1) k) (x k) t) :=
  Sum.forall.2 ⟨Fin.forall_fin_one.2 fun x t G => (h₂ (x (.inl 0)) (x (.inr 0)) t G).congr
      (labelSign_inl x t) (congrArg (N.cylinder.labelClass · G) (update_inl x t))
      (congrArg (fun y : ∀ k, Label (v.atEnds k) => τ (y (.inl 0)) (y (.inr 0)) G) (update_inl x t))
      (congrArg (N.cylinder.labelClass · G) (eq_atEnds x)) rfl (endSigns_neg_one _ _),
    Fin.forall_fin_one.2 fun x t G => (h₃ (x (.inl 0)) (x (.inr 0)) t G).congr
      (labelSign_inr x t) (congrArg (N.cylinder.labelClass · G) (update_inr x t))
      (congrArg (fun y : ∀ k, Label (v.atEnds k) => τ (y (.inl 0)) (y (.inr 0)) G) (update_inr x t))
      (congrArg (N.cylinder.labelClass · G) (eq_atEnds x)) rfl (endSigns_one _ _)⟩

private theorem eq_of_sign_eq : ∀ {j k : Fin 1 ⊕ Fin 1},
    (Sum.elim (fun _ => -1) (fun _ => 1) j : ℝ) = Sum.elim (fun _ => -1) (fun _ => 1) k → j = k
  | .inl i, .inl j, _ => congrArg Sum.inl (Subsingleton.elim i j)
  | .inr i, .inr j, _ => congrArg Sum.inr (Subsingleton.elim i j)
  | .inl _, .inr _, h => absurd (h : (-1 : ℝ) = 1) (by norm_num)
  | .inr _, .inl _, h => absurd (h : (1 : ℝ) = -1) (by norm_num)

include hN hσ in
/-- The parities of the operators over the cylinder fix the constant. -/
private theorem eq_zero_of_hasParity {c : ZMod 2}
    (hc : ∀ (x : ∀ k, Label (v.atEnds k)) G, HasParity (N.cylinder.labelClass x G)
      (c + ∑ k, degrees d k (x k))) : c = 0 := by
  obtain ⟨C⟩ := (inferInstance : Nonempty (ComplexTerm v))
  let x := Label.atEnds (v := v) (.inr C) (.inr C)
  have h1 : HasParity (N.lines 1 C.1 C.1) (c + ∑ k, degrees d k (x k)) := fun _ _ _ hS i =>
    hc x 1 ((labelClass_atEnds hN (.inr C) (.inr C)).ge (subset_hull _ hS)) i
  have h2 := h1.unique (hσ.hasParity (.inr C) (.inr C))
    (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) 0 (.inr C) (.inr C) (.inr C)).whole
  rw [sum_degrees] at h2
  exact add_eq_right.1 h2

include hN hσ h₁ h₂ h₃ in
private theorem areLabelSigns_atEnds :
    N.cylinder.AreLabelSigns
      (fun k => endSigns (Sum.elim (fun _ => -1) (fun _ => 1) k) (signsAt (fun s t => τ t s 1) k))
      (labelSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0) (degrees d) 0)
      (fun x => τ (x (.inl 0)) (x (.inr 0))) ∧
    ∀ (x : ∀ k, Label (v.atEnds k)) G, HasParity (N.cylinder.labelClass x G)
      (0 + ∑ k, degrees d k (x k)) := by
  obtain ⟨c, σ, hc, h⟩ := N.cylinder.exists_areLabelSigns (isRegular_atEnds hN)
    (areNormalSigns_atEnds hσ) (r := fun _ => 0) fun _ _ h _ => eq_of_sign_eq h
  obtain rfl := eq_zero_of_hasParity hN hσ hc
  exact ⟨{ h with
    orientsMoving := fun x => (congrArg (fun y => OrientsMoving N.bundle.cylinder.metricOperator
      (N.cylinder.labelClass y) (τ (x (.inl 0)) (x (.inr 0)))) (eq_atEnds x)).mpr (h₁ _ _)
    multiplies := fun x k t G => multiplies_atEnds h₂ h₃ k x t G }, hc⟩

end Signs

/-- The operators whose limits are critical connections. -/
private theorem labelClass_inl (hN : N.term.IsRegular) (x : ∀ j, {B // (Sum.elim
    (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) j).term.IsCritical B}) :
    N.cylinder.labelClass (fun k => (.inl (x k) : Label (v.atEnds k))) 1 =
      hull (N.lines 1 (N.term.limitTerm (x (.inl 0)).2.1) (N.term.limitTerm (x (.inr 0)).2.1)) :=
  (congrArg (fun y : ∀ k, Label (v.atEnds k) => N.cylinder.labelClass y 1)
    (eq_atEnds fun k => .inl (x k))).trans
      (labelClass_atEnds hN (.inl (x (.inl 0))) (.inl (x (.inr 0))))

/-- **Coherent orientations** on the cylinder over a slice, which are given by signs in normal
form. -/
theorem exists_isCoherent (hN : N.term.IsRegular)
    (hd : ∀ s t : Label v, HasParity (N.lines 1 s.term t.term) (d s + d t))
    (hd' : ∀ C C' : ComplexTerm v, d (.inr C) = d (.inr C')) {d₀ : N.CriticalClass → ZMod 2}
    (hd₀ : ∀ B, d (.inl B) = d₀ ⟦B⟧) : ∃ (σ : Label v → Label v → BorderFunction
        N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume))
      (o : N.Signs), AreNormalSigns d σ ∧ (∀ x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N)
        (fun _ : Fin 1 => N) j).term.IsCritical B}, ((N.cylinder.nearSigns o univ x).comap
          (continuous_subtype_val (p := fun y => N.bundle.cylinder.theory.IsField
            y.1.2))).IsGivenBy (fun _ => hull (N.lines 1 (N.term.limitTerm (x (.inl 0)).2.1)
              (N.term.limitTerm (x (.inr 0)).2.1)))
                fun _ => σ (.inl (x (.inr 0))) (.inl (x (.inl 0)))) ∧ N.IsCoherent d₀ o := by
  obtain ⟨τ, hσ, h1, h2, h3⟩ := exists_areNormalSigns hN hd hd'
  obtain ⟨h4, hc⟩ := areLabelSigns_atEnds hN hσ h1 h2 h3
  have hP := N.isCylindrical_family Unit
  let o : N.Signs := (N.family Unit).signs N.cylinder (h4.areGaugeSigns (isRegular_atEnds hN))
    hP.continuous_metricAt fun _ _ A hA => hP.operator_mem_labelClass A.2 hA
  have ho (x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N)
      j).term.IsCritical B}) : ((N.cylinder.nearSigns o univ x).comap (continuous_subtype_val
        (p := fun y => N.bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
          (fun _ => hull (N.lines 1 (N.term.limitTerm (x (.inl 0)).2.1)
            (N.term.limitTerm (x (.inr 0)).2.1)))
              fun _ => τ (.inl (x (.inl 0))) (.inl (x (.inr 0))) 1 := by
    have h5 := (N.family Unit).isGivenBy_signs N.cylinder (h4.areGaugeSigns (isRegular_atEnds hN))
      hP.continuous_metricAt (fun _ _ A hA => hP.operator_mem_labelClass A.2 hA) univ x
    have h6 := labelClass_inl (v := v) hN x
    exact h5.congr (fun y => h6) fun y => rfl
  refine ⟨fun s t => τ t s 1, o, hσ, ho, ?_⟩
  exact QuaternionBundle.Ends.isCoherent_signs (isRegular_atEnds hN) (areNormalSigns_atEnds hσ) h4
    (Sum.rec (fun _ => hd₀) fun _ => hd₀) (Sum.rec (fun _ => ho) fun _ => ho) hc hP

end SliceDatum

end FurtherProofs.InstantonKnot
