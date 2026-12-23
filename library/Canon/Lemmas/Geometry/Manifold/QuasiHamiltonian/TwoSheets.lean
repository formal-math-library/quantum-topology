/-
Two sheets exchanged by `±1`, with a two-form that differs from sheet to sheet.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Geometry.Orbifold.SymplecticAtlas
import Canon.Lemmas.Manifold.DifferentialForm.ConstantSymplectic
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Two sheets with a form that is not basic

The plane without a line has two sheets, exchanged by `v ↦ -v`.  The form that is the area on
the right sheet and twice the area on the left one is not invariant, but along the lift to the
right sheet of the only chart of the quotient its pullback is a symplectic form.

## Main results

* `LieGroup.TwoSheets.sheets`: the plane without the line `v 0 = 0`.
* `LieGroup.TwoSheets.exists_atlas_pullback_some_lift`: the atlas.
-/

open TopologicalSpace TopologicalOrbifold
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup.TwoSheets

/-- The plane without the line `v 0 = 0`. -/
def sheets : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{v | v 0 ≠ 0},
    isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const⟩

/-- The sheet `0 < v 0`. -/
def rightSheet : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{v | 0 < v 0}, isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous⟩

/-- A smooth map to an open part of the plane has the derivative of the same map read in the
plane. -/
theorem mfderiv_into_opens {U V : Opens (EuclideanSpace ℝ (Fin 2))} {f : U → V}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (w : U) :
    mfderiv (𝓡 2) (𝓡 2) f w = mfderiv (𝓡 2) (𝓡 2) (Subtype.val ∘ f) w := by
  rw [mfderiv_comp w ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
  exact (ContinuousLinearMap.id_comp _).symm

/-- Let `±1` exchange the two sheets. For the form that is the area on the right and twice the area
on the left the quotient has an atlas of one chart, to which the sheets project smoothly and whose
form is the pullback along one lift. -/
theorem exists_atlas_pullback_some_lift :
    ∃ (_ : MulAction ℤˣ sheets) (ν : (p : sheets) → TangentSpace (𝓡 2) p [⋀^Fin 2]→L[ℝ] ℝ)
      (A : SymplecticOrbifoldAtlas 2 (reducedSpace (fun _ : sheets => (1 : ℤˣ)) 1)),
      (∀ (g : ℤˣ) (v : sheets), (g • v).1 = ((g : ℤ) : ℝ) • v.1) ∧
      (∀ (p : sheets) (z : Fin 2 → EuclideanSpace ℝ (Fin 2)),
        ν p z = (if 0 < p.1 0 then 1 else 2) * (z 0 0 * z 1 1 - z 1 0 * z 0 1)) ∧
      ∀ c (hc : c ∈ A.charts), (∃ s : sheets → c.cover, ContMDiff (𝓡 2) (𝓡 2) ∞ s ∧
          ∀ p : {_p : sheets // (1 : ℤˣ) = 1}, Quotient.mk _ p = c.proj (s p)) ∧
        ∃ f : c.cover → {_p : sheets // (1 : ℤˣ) = 1},
          ContMDiff (𝓡 2) (𝓡 2) ∞ (fun w => (f w).1) ∧ (∀ w, Quotient.mk _ (f w) = c.proj w) ∧
            (∃ ρ : c.Γ →* Subgroup.centralizer ({1} : Set ℤˣ), Function.Injective ρ ∧
              ∀ w w' g, g • (f w).1 = (f w').1 ↔ ∃ γ, ρ γ = g ∧ γ • w = w') ∧
            (A.form c hc).toFun = Manifold.pullback (𝓡 2) (𝓡 2) (fun w => (f w).1) ν := by
  let act : MulAction ℤˣ sheets :=
    { smul := fun g v => ⟨((g : ℤ) : ℝ) • v.1, by
        show (((g : ℤ) : ℝ) • v.1) 0 ≠ 0
        have h : v.1 0 ≠ 0 := v.2
        rcases Int.units_eq_one_or g with e | e <;> simpa [e] using h⟩
      one_smul := fun v => Subtype.ext (show (((1 : ℤˣ) : ℤ) : ℝ) • v.1 = v.1 by simp)
      mul_smul := fun g h v => Subtype.ext (show (((g * h : ℤˣ) : ℤ) : ℝ) • v.1 = _ by
        rw [Units.val_mul, Int.cast_mul, mul_smul]; rfl) }
  have hact : ∀ (g : ℤˣ) (v : sheets), (g • v).1 = ((g : ℤ) : ℝ) • v.1 := fun _ _ => rfl
  obtain ⟨area, harea⟩ : ∃ φ : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ z, φ z = z 0 0 * z 1 1 - z 1 0 * z 0 1 := by
    refine ⟨ContinuousAlternatingMap.alternatizeUncurryFin
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ
        (EuclideanSpace ℝ (Fin 2)) ℝ (0 : Fin 1) (EuclideanSpace.proj 1))), fun z => ?_⟩
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
      Fin.removeNth_apply]
    ring
  let ν : (p : sheets) → TangentSpace (𝓡 2) p [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    (((if 0 < p.1 0 then 1 else 2) : ℝ) • area :)
  have hν : ∀ (p : sheets) (z : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      ν p z = (if 0 < p.1 0 then 1 else 2) * (z 0 0 * z 1 1 - z 1 0 * z 0 1) := fun p z =>
    congrArg (((if 0 < p.1 0 then 1 else 2) : ℝ) * ·) (harea z)
  have hne : ∀ w : rightSheet, w.1 ∈ sheets := fun w => ne_of_gt w.2
  let up : rightSheet → {p : sheets // (1 : ℤˣ) = 1} := fun w => ⟨⟨w.1, hne w⟩, rfl⟩
  have hmem : ∀ v : sheets, (|v.1 0| / v.1 0) • v.1 ∈ rightSheet := fun v => by
    have h0 : v.1 0 ≠ 0 := v.2
    show (0 : ℝ) < ((|v.1 0| / v.1 0) • v.1) 0
    simp [h0]
  let fold : {p : sheets // (1 : ℤˣ) = 1} → rightSheet := fun v => ⟨_, hmem v.1⟩
  have hfold : Continuous fold := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun v : {p : sheets // (1 : ℤˣ) = 1} => v.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have hc0 : Continuous fun v : {p : sheets // (1 : ℤˣ) = 1} => v.1.1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hc
    exact ((hc0.abs).div hc0 fun v => v.1.2).smul hc
  let h : reducedSpace (fun _ : sheets => (1 : ℤˣ)) 1 ≃ₜ rightSheet :=
    { toFun := Quotient.lift fold fun v w hvw => by
        obtain ⟨g, hg⟩ := hvw
        refine Subtype.ext ?_
        show (|v.1.1 0| / v.1.1 0) • v.1.1 = (|w.1.1 0| / w.1.1 0) • w.1.1
        have : v.1.1 = ((g.1 : ℤ) : ℝ) • w.1.1 := (congrArg Subtype.val hg).symm.trans (hact g.1 _)
        rw [this]
        rcases Int.units_eq_one_or g.1 with e | e <;> simp [e, div_neg]
      invFun := fun w => Quotient.mk _ (up w)
      left_inv := fun q => Quotient.inductionOn q fun v => Quotient.sound <| by
        refine ⟨⟨if 0 < v.1.1 0 then 1 else -1,
          Subgroup.mem_centralizer_singleton_iff.2 (by simp)⟩, Subtype.ext ((hact _ _).trans ?_)⟩
        show (((if 0 < v.1.1 0 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) • v.1.1 =
          (|v.1.1 0| / v.1.1 0) • v.1.1
        have h0 : v.1.1 0 ≠ 0 := v.1.2
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · rw [if_neg (not_lt.2 hlt.le), abs_of_neg hlt, neg_div, div_self h0]; simp
        · rw [if_pos hgt, abs_of_pos hgt, div_self h0]; simp
      right_inv := fun w => Subtype.ext <| by
        show (|w.1 0| / w.1 0) • w.1 = w.1
        rw [abs_of_pos (show (0 : ℝ) < w.1 0 from w.2), div_self (ne_of_gt w.2), one_smul]
      continuous_toFun := continuous_quot_lift _ hfold
      continuous_invFun := continuous_quotient_mk'.comp
        (((continuous_subtype_val).subtype_mk _).subtype_mk _) }
  let act' : MulAction PUnit.{1} rightSheet :=
    { smul := fun _ v => v, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let c : Chart 2 (reducedSpace (fun _ : sheets => (1 : ℤˣ)) 1) :=
    { domain := ⊤
      Γ := PUnit.{1}
      cover := rightSheet
      mulAction := act'
      continuousConstSMul := @ContinuousConstSMul.mk _ _ _ act'.toSMul fun _ => continuous_id
      φ :=
        { toFun := fun y => Quotient.mk _ (h y.1)
          invFun := Quotient.lift (fun w => (⟨h.symm w, trivial⟩ : (⊤ : Opens _)))
            fun a b hab => by
              obtain ⟨γ, hγ⟩ := hab
              have hab' : b = a := hγ
              subst hab'
              rfl
          left_inv := fun y => Subtype.ext (h.symm_apply_apply y.1)
          right_inv := fun q => Quotient.inductionOn q fun w => congrArg _ (h.apply_symm_apply w)
          continuous_toFun :=
            continuous_quotient_mk'.comp (h.continuous.comp continuous_subtype_val)
          continuous_invFun := continuous_quot_lift _ (h.symm.continuous.subtype_mk _) } }
  obtain ⟨σ, hσ⟩ := Manifold.exists_symplecticForm_const_opens rightSheet area fun v hv => by
    have h0 := (harea ![v, EuclideanSpace.single 1 1]).symm.trans (hv _)
    have h1 := (harea ![v, EuclideanSpace.single 0 1]).symm.trans (hv _)
    simp at h0 h1
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [h0, h1]
  have hid : ∀ v : rightSheet, mfderiv (𝓡 2) (𝓡 2) (fun w : rightSheet => w) v =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun v =>
    mfderiv_id (I := 𝓡 2)
  let t : c.Transition c := ⟨MonoidHom.id _, Function.injective_id, id, .id, fun _ _ => rfl,
    fun _ => rfl⟩
  have ht : Manifold.pullback (𝓡 2) (𝓡 2) (fun w : rightSheet => w) σ.toFun = σ.toFun := by
    funext v; ext z
    rw [Manifold.pullback_apply]
    exact congrArg (σ.toFun v) (funext fun i => DFunLike.congr_fun (hid v) (z i))
  have hb : ∀ v, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) t.lift v) := fun v => by
    rw [show t.lift = fun w => w from rfl, hid]
    exact Function.bijective_id
  refine ⟨act, ν,
    { t2Space := h.symm.t2Space
      charts := {c}
      exists_mem_domain := fun _ => ⟨c, rfl, trivial⟩
      form := fun d hd => (show d = c from hd) ▸ (σ : SymplecticForm (𝓡 2) c.cover)
      contMDiff_smul := by rintro d rfl γ; exact contMDiff_id
      pullback_smul := by rintro d rfl γ; exact ht
      compatible := by
        rintro d rfl d' rfl y hy -
        exact ⟨c, rfl, hy, t, t, ⟨contMDiff_id, hb, ht⟩, contMDiff_id, hb, ht⟩ },
    hact, hν, ?_⟩
  rintro d (rfl : d = c)
  have hup : ContMDiff (𝓡 2) (𝓡 2) ∞ fun w : rightSheet => (up w).1 := fun w =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ w).1 (contMDiff_subtype_val w)
  have hd : ∀ (w : rightSheet) (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv (𝓡 2) (𝓡 2) (fun w : rightSheet => (up w).1) w v = v := fun w v => by
    rw [mfderiv_into_opens hup, show Subtype.val ∘ (fun w : rightSheet => (up w).1) = Subtype.val
      from rfl, Manifold.mfderiv_opens_subtype_val]
    rfl
  refine ⟨⟨fun v => fold ⟨v, rfl⟩, fun v => ?_, fun p => (h.symm_apply_apply _).symm⟩, up, hup,
    fun w => rfl, ⟨1, fun _ _ _ => rfl, fun w w' g => ⟨fun hg => ?_, ?_⟩⟩, ?_⟩
  · have h0 : v.1 0 ≠ 0 := v.2
    have hp : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 0) v.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
    have hs : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => (|x 0| / x 0) • x) v.1 :=
      ((hp.norm ℝ h0).div hp h0).smul contDiffAt_id
    exact (ContMDiffAt.subtypeVal_comp_iff _ _ v).1
      (hs.contMDiffAt.comp v (contMDiff_subtype_val v))
  · have hv : ((g.1 : ℤ) : ℝ) • w.1 = w'.1 := (hact g.1 _).symm.trans (congrArg Subtype.val hg)
    have h0 : (0 : ℝ) < w.1 0 := w.2
    have h0' : (0 : ℝ) < w'.1 0 := w'.2
    rcases Int.units_eq_one_or g.1 with e | e
    · exact ⟨PUnit.unit, Subtype.ext e.symm, show w = w' from Subtype.ext (by simpa [e] using hv)⟩
    · rw [← hv, e] at h0'
      simp at h0'
      linarith
  · rintro ⟨γ, rfl, hγ⟩
    rw [← show w = w' from hγ]
    exact one_smul _ _
  show σ.toFun = _
  rw [hσ]
  funext w; ext z
  refine Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm
  have hz : (fun i => mfderiv (𝓡 2) (𝓡 2) (fun w : rightSheet => (up w).1) w (z i)) = z :=
    funext fun i => hd w (z i)
  refine Eq.trans ?_ (congrArg (ν (up w).1) hz).symm
  rw [hν, if_pos (show 0 < (up w).1.1 0 from w.2), one_mul]
  exact harea z

end LieGroup.TwoSheets

end
