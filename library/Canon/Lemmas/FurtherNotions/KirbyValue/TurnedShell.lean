/-
The tangles in a shell round the two feet of a 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellTangle
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedValue

/-!
# The tangle in a shell, seen from the other foot

A shell round one foot of a 1-handle is identified with a shell round the other foot.  The cores in
it are drawn twice, and the two diagrams differ by a half turn.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.figure_eq_map_halfTurn`: the two diagrams.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB CategoryTheory
open MonoidalCategory FurtherNotions.KirbyValue
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

namespace KirbyValue

/-- The half turn of the cube is smooth. -/
theorem contDiff_halfTurn : ContDiff ℝ ∞ halfTurn :=
  contDiff_fst.prodMk ((contDiff_const.sub contDiff_snd.fst).prodMk
    (contDiff_const.sub contDiff_snd.snd))

/-- The half turn of the cube is its own inverse. -/
theorem halfTurn_halfTurn (q : ℝ × ℝ × ℝ) : halfTurn (halfTurn q) = q := by
  simp [halfTurn]

variable {M : Type*} {n : ℕ} {Φ Φ' : ℝ × ℝ × ℝ → M} {g : Fin n → ℝ × ℝ → M} {q τ ν : ℝ × ℝ × ℝ}

/-- The cores in other coordinates. -/
theorem IsCubeFrame.map (h : IsCubeFrame Φ g q τ ν) {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hσ : ContDiffAt ℝ ∞ σ q) (hΦ : ∀ᶠ x in 𝓝 q, Φ' (σ x) = Φ x) :
    IsCubeFrame Φ' g (σ q) (fderiv ℝ σ q τ) (fderiv ℝ σ q ν) := by
  obtain ⟨i, x, k, hk, hkg, rfl, rfl, rfl⟩ := h
  have hd : fderiv ℝ (σ ∘ k) (x, 0) = (fderiv ℝ σ (k (x, 0))).comp (fderiv ℝ k (x, 0)) :=
    fderiv_comp _ (hσ.differentiableAt (by simp)) (hk.differentiableAt (by simp))
  refine ⟨i, x, σ ∘ k, hσ.comp _ hk, ?_, rfl, by rw [hd]; rfl, by rw [hd]; rfl⟩
  filter_upwards [hkg, hk.continuousAt.eventually hΦ] with z h1 h2
  exact h2.trans h1

end KirbyValue

namespace RelativeHandlebody.OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {φ : AttachingMap} {e top : Bool} {a b : ℝ}

/-- **The half turn.**  The diagrams of the cores in a shell that is drawn round both feet of a
1-handle differ by a half turn. -/
theorem figure_eq_map_halfTurn {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {X : C} (hφ : φ ∈ V.region.feet) (ha : 1 / 2 < a) (hab : a < b) (hb : b < 2)
    (hcar : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, footShell φ e top a b q ∈ V.region.carrier)
    (hcar' : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, footShell φ (!e) top b⁻¹ a⁻¹ q ∈ V.region.carrier)
    {P Q P' Q' : Boundary C} {T : Diagram P Q} {T' : Diagram P' Q'}
    (hT : T.figure.map (toCube V.height ∘ footShell φ e top a b) = (frameFigure V.height X
      fun p τ ν => V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e top a b '' Icc 0 1, ∅))
    (hT' : T'.figure.map (toCube V.height ∘ footShell φ (!e) top b⁻¹ a⁻¹) = (frameFigure V.height X
      fun p τ ν => V.region.IsFrame id g p τ ν ∧
        p ∈ footShell φ (!e) top b⁻¹ a⁻¹ '' Icc 0 1, ∅)) :
    T'.figure = T.figure.map halfTurn := by
  obtain ⟨x₀⟩ : Nonempty V.region.Front := inferInstance
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hI : ∀ {P Q : Boundary C} (T : Diagram P Q), ∀ z ∈ T.figure.1, z.1 ∈ Icc 0 1 := by
    rintro P Q T _ ⟨r, x, hx, α, -, β, -, k, rfl⟩
    obtain ⟨h1, h2⟩ := T.mem_openSquare_and_mem_Icc_of_mem_support
      (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hx⟩))
    exact ⟨⟨h1.1.1.le, h1.2.1.le, h2.1⟩, h1.1.2.le, h1.2.2.le, h2.2⟩
  have ha' : b⁻¹ < a⁻¹ := (inv_lt_inv₀ hb0 ha0).2 hab
  have hb' : 1 / 2 < b⁻¹ := by
    rw [one_div]
    exact (inv_lt_inv₀ two_pos hb0).2 hb
  have h2 : a⁻¹ < 2 := by
    rw [inv_lt_comm₀ ha0 two_pos, ← one_div]
    exact ha
  have hI' : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, halfTurn q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun q hq =>
    ⟨⟨hq.1.1, sub_nonneg.2 hq.2.2.1, sub_nonneg.2 hq.2.2.2⟩, hq.2.1, sub_le_self _ hq.1.2.1,
      sub_le_self _ hq.1.2.2⟩
  have hc : ∀ {e a b}, 1 / 2 < a → 0 < a → a < b → b < 2 →
      (∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, footShell φ e top a b q ∈ V.region.carrier) →
        ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ x in 𝓝 q, mirror e (shellBox top a b x) ∈ shell ∧
          footShell φ e top a b x ∈ V.region.outside := fun {e a b} ha ha0 hab hb hcar q hq => by
    have hB := contDiff_mirror_shellBox e top a b
    have h := (norm_shellBox_mem_Icc_iff (top := top) ha0 hab).2 ⟨hq.1.2.2, hq.2.2.2⟩
    rw [← norm_mirror e] at h
    filter_upwards [hB.continuous.continuousAt.eventually_mem
      (isOpen_shell.mem_nhds ⟨ha.trans_le h.1, h.2.trans_lt hb⟩),
      ((V.region.isFeet.contDiff φ hφ e).continuous.comp hB.continuous).continuousAt.eventually_mem
        (V.region.carrier.isOpen.mem_nhds (hcar q hq))] with x h1 h2
    exact ⟨h1, Region.apply_mem_outside hφ h1 h2⟩
  have hturn : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ x in 𝓝 q,
      (V.region.point x₀ ∘ footShell φ (!e) top b⁻¹ a⁻¹) (halfTurn x) =
        (V.region.point x₀ ∘ footShell φ e top a b) x := fun q hq => by
    filter_upwards [hc ha ha0 hab hb hcar q hq, contDiff_halfTurn.continuous.continuousAt.eventually
      (hc hb' (inv_pos.2 hb0) ha' h2 hcar' _ (hI' q hq))] with x h3 h4
    exact ((Region.point_eq_point_iff h3.2 h4.2).2 (Or.inr
      ⟨φ, hφ, e, _, h3.1, rfl, footShell_not φ e top a b x⟩)).symm
  have hD : ∀ q q' v, fderiv ℝ halfTurn q (fderiv ℝ halfTurn q' v) = v := fun q q' v => by
    simp [fderiv_halfTurn]
  rw [(eq_cubeRibbons_footShell_iff (x₀ := x₀) hφ ha hab hb hcar (hI T)).2 hT,
    (eq_cubeRibbons_footShell_iff (x₀ := x₀) hφ hb' ha' h2 hcar' (hI T')).2 hT']
  refine Prod.ext (Subset.antisymm ?_ ?_) (image_empty _).symm
  · rintro _ ⟨q, hq, τ, ν, hf, α, hα, β, hβ, k, rfl⟩
    have h3 := contDiff_halfTurn.continuous.continuousAt.eventually (hturn _ (hI' q hq))
    refine ⟨_, ⟨_, hI' q hq, _, _, hf.map contDiff_halfTurn.contDiffAt (h3.mono fun x hx => ?_),
      α, hα, β, hβ, k, rfl⟩, ?_⟩
    · rw [← hx, halfTurn_halfTurn]
    · simp only [map_add, map_smul, hD, halfTurn_halfTurn]
  · rintro _ ⟨_, ⟨q, hq, τ, ν, hf, α, hα, β, hβ, k, rfl⟩, rfl⟩
    refine ⟨_, hI' q hq, _, _, hf.map contDiff_halfTurn.contDiffAt (hturn q hq), α, hα, β, hβ, k,
      ?_⟩
    simp only [map_add, map_smul]

end RelativeHandlebody.OneHandlebody

end FurtherNotions

end
