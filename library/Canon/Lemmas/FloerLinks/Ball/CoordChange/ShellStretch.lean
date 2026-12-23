/-
Families of maps of thick shells, brought to the round shell.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.RadialNormal
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellMap

/-!
# Changing the inner radius of a shell

A change of radius that is affine along each ray identifies the shells `a ≤ ‖x‖ ≤ 1` and
`b ≤ ‖x‖ ≤ 1`.  Between two of them, a smooth family of diffeomorphisms of shells with moving
inner radii becomes a family of maps of the round shell.

## Main definitions and results

* `FloerLinks.Ball.thickShell`, `FloerLinks.Ball.affineStretch`.
* `FloerLinks.Ball.isShellFamily_affineConj`: the family of the round shell.
-/

open Set Function Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The closed shell between the radii `e` and one. -/
def thickShell (e : ℝ) : Set E₄ :=
  {x | e ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

/-- The change of radius, affine along rays, that carries the radius `a` to `b` and keeps `1`. -/
def affineStretch (a b : ℝ) (x : E₄) : E₄ :=
  ((b + (‖x‖ - a) * ((1 - b) / (1 - a))) / ‖x‖) • x

theorem affineStretch_self {a : ℝ} (ha : a ≠ 1) (x : E₄) : affineStretch a a x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [affineStretch]
  · rw [affineStretch, div_self (sub_ne_zero.2 ha.symm), mul_one, add_sub_cancel,
      div_self (norm_ne_zero_iff.2 hx), one_smul]

theorem ne_zero_of_mem_thickShell {a : ℝ} (ha : 0 < a) {x : E₄} (hx : x ∈ thickShell a) : x ≠ 0 :=
  norm_pos_iff.1 (ha.trans_le hx.1)

theorem norm_affineStretch {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) {x : E₄}
    (hx : x ∈ thickShell a) :
    ‖affineStretch a b x‖ = b + (‖x‖ - a) * ((1 - b) / (1 - a)) := by
  have hn : 0 < ‖x‖ := ha.1.trans_le hx.1
  have h : 0 ≤ (‖x‖ - a) * ((1 - b) / (1 - a)) :=
    mul_nonneg (sub_nonneg.2 hx.1) (div_nonneg (sub_nonneg.2 hb.2.le) (sub_nonneg.2 ha.2.le))
  rw [affineStretch, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hb.1]) hn.le),
    div_mul_cancel₀ _ hn.ne']

theorem affineStretch_mem {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) {x : E₄}
    (hx : x ∈ thickShell a) : affineStretch a b x ∈ thickShell b := by
  show b ≤ ‖affineStretch a b x‖ ∧ ‖affineStretch a b x‖ ≤ 1
  rw [norm_affineStretch ha hb hx]
  have h1 : 0 < 1 - a := sub_pos.2 ha.2
  have h2 : (‖x‖ - a) * ((1 - b) / (1 - a)) ≤ 1 - b := by
    rw [← mul_div_assoc, div_le_iff₀ h1, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (sub_nonneg.2 hb.2.le)
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hx.1)
    (div_nonneg (sub_nonneg.2 hb.2.le) h1.le)), by linarith⟩

theorem affineStretch_affineStretch {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) {x : E₄}
    (hx : x ∈ thickShell a) : affineStretch b a (affineStretch a b x) = x := by
  have hn : 0 < ‖x‖ := ha.1.trans_le hx.1
  have h1 : (1 - a) ≠ 0 := (sub_pos.2 ha.2).ne'
  have h2 : (1 - b) ≠ 0 := (sub_pos.2 hb.2).ne'
  have hm : 0 < b + (‖x‖ - a) * ((1 - b) / (1 - a)) :=
    hb.1.trans_le ((norm_affineStretch ha hb hx) ▸ (affineStretch_mem ha hb hx).1)
  conv_lhs => rw [affineStretch, norm_affineStretch ha hb hx, affineStretch, smul_smul]
  convert one_smul ℝ x using 2
  generalize hw : (1 - b) / (1 - a) = c at hm ⊢
  have hc : (1 - a) / (1 - b) * c = 1 := by rw [← hw]; field_simp
  rw [add_sub_cancel_left, mul_assoc, mul_comm c, hc, mul_one, add_sub_cancel]
  field_simp

theorem bijOn_affineStretch {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    BijOn (affineStretch a b) (thickShell a) (thickShell b) :=
  InvOn.bijOn (f' := affineStretch b a)
    ⟨fun _ hx => affineStretch_affineStretch ha hb hx,
      fun _ hx => affineStretch_affineStretch hb ha hx⟩
    (fun _ hx => affineStretch_mem ha hb hx) fun _ hx => affineStretch_mem hb ha hx

theorem norm_affineStretch_eq_one_iff {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) {x : E₄}
    (hx : x ∈ thickShell a) : ‖affineStretch a b x‖ = 1 ↔ ‖x‖ = 1 := by
  have h1 : 0 < 1 - a := sub_pos.2 ha.2
  have h2 : 0 < 1 - b := sub_pos.2 hb.2
  rw [norm_affineStretch ha hb hx]
  constructor <;> intro h
  · field_simp at h
    nlinarith
  · rw [h]
    field_simp
    ring

theorem norm_affineStretch_eq_iff {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) {x : E₄}
    (hx : x ∈ thickShell a) : ‖affineStretch a b x‖ = b ↔ ‖x‖ = a := by
  have h1 : (1 - b) / (1 - a) ≠ 0 := div_ne_zero (sub_pos.2 hb.2).ne' (sub_pos.2 ha.2).ne'
  rw [norm_affineStretch ha hb hx, add_eq_left, mul_eq_zero, or_iff_left h1, sub_eq_zero]

/-- It is smooth jointly in the radii and the point. -/
theorem contDiffAt_affineStretch {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {h : X → E₄} {p : X} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (hh : ContDiffAt ℝ ∞ h p) (ha : f p ≠ 1) (hx : h p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => affineStretch (f q) (g q) (h q)) p :=
  ((hg.add (((hh.norm ℝ hx).sub hf).mul ((contDiffAt_const.sub hg).div
    (contDiffAt_const.sub hf) (sub_ne_zero.2 ha.symm)))).div (hh.norm ℝ hx)
      (norm_ne_zero_iff.2 hx)).smul hh

/-- It keeps the orientation. -/
theorem det_fderiv_affineStretch_pos {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) {x : E₄}
    (hx : x ∈ thickShell a) : 0 < (fderiv ℝ (affineStretch a b) x).det := by
  have hx0 := ne_zero_of_mem_thickShell ha.1 hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hd : DifferentiableAt ℝ (fun y : E₄ => (b + (‖y‖ - a) * ((1 - b) / (1 - a))) / ‖y‖) x :=
    ((((differentiableAt_id.norm ℝ hx0).sub_const _).mul_const _).const_add _).fun_mul
      ((differentiableAt_id.norm ℝ hx0).inv hn.ne') |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y => div_eq_mul_inv _ _)
  refine det_fderiv_smul_pos hd (div_pos (hb.1.trans_le
    ((norm_affineStretch ha hb hx) ▸ (affineStretch_mem ha hb hx).1)) hn) ?_
  have h : HasDerivAt (fun t : ℝ => (b + (t * ‖x‖ - a) * ((1 - b) / (1 - a))) / ‖x‖)
      (1 * ‖x‖ * ((1 - b) / (1 - a)) / ‖x‖) 1 :=
    ((((hasDerivAt_id (1 : ℝ)).mul_const _).sub_const _).mul_const _ |>.const_add _).div_const _
  rw [(hasDerivAt_radius hd).unique (h.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have : t ≠ 0 := (mem_Ioi.1 ht).ne'
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    field_simp)), one_mul, mul_div_cancel_left₀ _ hn.ne']
  exact div_pos (sub_pos.2 hb.2) (sub_pos.2 ha.2)

/-- **A family of maps of shells gives a family of maps of the round shell.** -/
theorem isShellFamily_affineConj {Γ : ℝ → E₄ → E₄} {e e' : ℝ → ℝ} (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e') (heI : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Ioo 0 1)
    (he'I : ∀ u ∈ Icc (0 : ℝ) 1, e' u ∈ Ioo 0 1) {W : Set (ℝ × E₄)} (hW : IsOpen W)
    (hsub : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ thickShell (e u), (u, x) ∈ W)
    (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) W)
    (hbij : ∀ u ∈ Icc (0 : ℝ) 1, BijOn (Γ u) (thickShell (e u)) (thickShell (e' u)))
    (hone : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ thickShell (e u), ‖Γ u x‖ = 1 ↔ ‖x‖ = 1)
    (hinner : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ thickShell (e u), ‖Γ u x‖ = e' u ↔ ‖x‖ = e u)
    (hdet : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ thickShell (e u), 0 < (fderiv ℝ (Γ u) x).det) :
    IsShellFamily fun u => affineStretch (e' u) (1 / 2) ∘ Γ u ∘ affineStretch (1 / 2) (e u) := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set T : ℝ × E₄ → ℝ × E₄ := fun p => (p.1, affineStretch (1 / 2) (e p.1) p.2)
  have hT : ContDiffOn ℝ ∞ T {p | p.2 ≠ 0} := fun p hp => by
    refine (contDiffAt_fst.prodMk ?_).contDiffWithinAt
    exact contDiffAt_affineStretch contDiffAt_const (he.contDiffAt.comp p contDiffAt_fst)
      contDiffAt_snd (by norm_num) hp
  set O : Set (ℝ × E₄) := W ∩ (fun p : ℝ × E₄ => (e' p.1, Γ p.1 p.2)) ⁻¹' {q | q.1 ≠ 1 ∧ q.2 ≠ 0}
  have hO : IsOpen O := ((he'.continuous.comp continuous_fst).continuousOn.prodMk
    hΓ.continuousOn).isOpen_inter_preimage hW
      ((isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd))
  set V : Set (ℝ × E₄) := {p | p.2 ≠ 0} ∩ T ⁻¹' O
  have hV : IsOpen V :=
    hT.continuousOn.isOpen_inter_preimage (isOpen_ne.preimage continuous_snd) hO
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ roundShell, (u, x) ∈ V := fun u hu x hx => by
    have h1 := affineStretch_mem hh (heI u hu) (x := x) hx
    exact ⟨ne_zero_of_mem_thickShell (a := 1 / 2) (by norm_num) hx, hsub u hu _ h1,
      (he'I u hu).2.ne, ne_zero_of_mem_thickShell (he'I u hu).1 ((hbij u hu).mapsTo h1)⟩
  have hsm : ∀ p ∈ V, ContDiffAt ℝ ∞
      (uncurry fun u => affineStretch (e' u) (1 / 2) ∘ Γ u ∘ affineStretch (1 / 2) (e u)) p := by
    intro p hp
    have h1 := hT.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds hp.1)
    have h2 := (hΓ.contDiffAt (hW.mem_nhds hp.2.1)).comp p h1
    exact contDiffAt_affineStretch (he'.contDiffAt.comp p contDiffAt_fst) contDiffAt_const h2
      hp.2.2.1 hp.2.2.2
  refine ⟨⟨V, hV, fun p hp => hmem p.1 hp.1 p.2 hp.2, fun p hp => (hsm p hp).contDiffWithinAt⟩,
    fun u hu => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨(fun x => (u, x)) ⁻¹' V, hV.preimage (by fun_prop), fun x hx => hmem u hu x hx,
      fun x hx => ((hsm _ hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt⟩
  · exact (bijOn_affineStretch (he'I u hu) hh).comp
      ((hbij u hu).comp (bijOn_affineStretch hh (heI u hu)))
  · intro x hx
    have h1 := affineStretch_mem hh (heI u hu) (x := x) hx
    exact (norm_affineStretch_eq_one_iff (he'I u hu) hh ((hbij u hu).mapsTo h1)).trans
      ((hone u hu _ h1).trans (norm_affineStretch_eq_one_iff hh (heI u hu) hx))
  · intro x hx
    have h1 := affineStretch_mem hh (heI u hu) (x := x) hx
    exact (norm_affineStretch_eq_iff (he'I u hu) hh ((hbij u hu).mapsTo h1)).trans
      ((hinner u hu _ h1).trans (norm_affineStretch_eq_iff hh (heI u hu) hx))
  · intro x hx
    have h1 := affineStretch_mem hh (heI u hu) (x := x) hx
    have h2 := (hbij u hu).mapsTo h1
    have d1 : DifferentiableAt ℝ (affineStretch (1 / 2) (e u)) x :=
      (contDiffAt_affineStretch contDiffAt_const contDiffAt_const contDiffAt_id (by norm_num)
        (ne_zero_of_mem_thickShell (a := 1 / 2) (by norm_num) hx)).differentiableAt (by simp)
    have d2 : DifferentiableAt ℝ (Γ u) (affineStretch (1 / 2) (e u) x) :=
      ((hΓ.contDiffAt (hW.mem_nhds (hsub u hu _ h1))).comp _
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have d3 : DifferentiableAt ℝ (affineStretch (e' u) (1 / 2))
        (Γ u (affineStretch (1 / 2) (e u) x)) :=
      (contDiffAt_affineStretch contDiffAt_const contDiffAt_const contDiffAt_id
        (he'I u hu).2.ne (ne_zero_of_mem_thickShell (he'I u hu).1 h2)).differentiableAt (by simp)
    have hd := fderiv_comp x d3 (d2.comp x d1)
    rw [fderiv_comp x d2 d1] at hd
    rw [hd]
    show 0 < LinearMap.det (((fderiv ℝ _ _ : E₄ →L[ℝ] E₄) : E₄ →ₗ[ℝ] E₄) ∘ₗ
      (((fderiv ℝ _ _ : E₄ →L[ℝ] E₄) : E₄ →ₗ[ℝ] E₄) ∘ₗ
        ((fderiv ℝ _ _ : E₄ →L[ℝ] E₄) : E₄ →ₗ[ℝ] E₄)))
    rw [LinearMap.det_comp, LinearMap.det_comp]
    exact mul_pos (det_fderiv_affineStretch_pos (he'I u hu) hh h2)
      (mul_pos (hdet u hu _ h1) (det_fderiv_affineStretch_pos hh (heI u hu) hx))

end FloerLinks.Ball

end
