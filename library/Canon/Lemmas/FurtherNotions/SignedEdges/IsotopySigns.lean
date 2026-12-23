/-
Signs of coherent orientations along an isotopy of the target.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FurtherNotions.SignedEdges.IsotopyFamily
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.CarriedSigns
import Canon.Lemmas.StatementNotions.SignedPerturbation.CarriedSystems

/-!
# Signs along an isotopy

Let an isotopy of the target start at the identity, keep the two submanifolds and fix the ends of a
class of discs.  Moving a representative by the end of the isotopy, or pulling the path of almost
complex structures back by it, gives the same operator, and both lie on one path of operators that
starts at that of the representative.  So a coherent system gives both the same sign.

## Main results

* `FurtherNotions.SignedEdges.continuousOn_carriedPath_isotopy`: the paths pulled back depend
  continuously on time.
* `FurtherNotions.SignedEdges.sign_pushRep_isotopy`: the signs agree.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Orientation
open FarFloer.Sutured (pushRep operator_pushRep)
open FurtherProofs.ContactClass (carriedPath intertwines_carriedPath carriedPath_eq)

noncomputable section

namespace FurtherNotions.SignedEdges

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Ψ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X}
  (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ fun p : ℝ × X => Ψ p.1 p.2)
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The derivative of a diffeomorphism between charts is invertible. -/
theorem isUnit_fderiv_chartMap (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X) {x₀ x₁ : X}
    {y : Fin d → ℂ} (hy : y ∈ chartMapDomain (E := Fin d → ℂ) Φ x₀ x₁) :
    IsUnit (fderiv ℝ (chartMap (E := Fin d → ℂ) Φ x₀ x₁) y) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 := coefficients_of_intertwines (J := fun _ _ => ContinuousLinearMap.id ℝ _)
    (J' := fun _ _ => ContinuousLinearMap.id ℝ _) (Φ := Φ) (fun _ _ _ => rfl) hy 0
  have h2 : coefficients (X := X) (E := Fin d → ℂ) (fun _ _ => ContinuousLinearMap.id ℝ _) x₀
      (0, y) = ContinuousLinearMap.id ℝ _ := by
    have h3 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) hy.1
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h3
    exact h3
  have hinj : Function.Injective (fderiv ℝ (chartMap (E := Fin d → ℂ) Φ x₀ x₁) y) :=
    fun v w h => by
      have hv := DFunLike.congr_fun (h2.symm.trans h1) v
      have hw := DFunLike.congr_fun (h2.symm.trans h1) w
      refine hv.trans (Eq.trans ?_ hw.symm)
      simp only [ContinuousLinearMap.comp_apply, h]
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (chartMap (E := Fin d → ℂ) Φ x₀ x₁)
      y).toLinearMap)).1 hinj⟩

/-- The coefficients of a path pulled back by a diffeomorphism. -/
theorem coefficients_carriedPath (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X) {x₀ x₁ : X}
    {y : Fin d → ℂ} (hy : y ∈ chartMapDomain (E := Fin d → ℂ) Φ x₀ x₁) (s : ℝ) :
    coefficients (carriedPath Φ.symm J') x₀ (s, y) =
      (Ring.inverse (fderiv ℝ (chartMap (E := Fin d → ℂ) Φ x₀ x₁) y)).comp
        ((coefficients J' x₁ (s, chartMap (E := Fin d → ℂ) Φ x₀ x₁ y)).comp
          (fderiv ℝ (chartMap (E := Fin d → ℂ) Φ x₀ x₁) y)) := by
  have h : Intertwines Φ (carriedPath Φ.symm J') J' := (intertwines_carriedPath Φ.symm J').symm
  have h1 : (coefficients J' x₁ (s, chartMap (E := Fin d → ℂ) Φ x₀ x₁ y)).comp
      (fderiv ℝ (chartMap (E := Fin d → ℂ) Φ x₀ x₁) y) =
        (fderiv ℝ (chartMap (E := Fin d → ℂ) Φ x₀ x₁) y) *
          coefficients (carriedPath Φ.symm J') x₀ (s, y) :=
    ContinuousLinearMap.ext fun v => (coefficients_intertwine h hy s v).symm
  rw [h1]
  exact (Ring.inverse_mul_cancel_left _ _ (isUnit_fderiv_chartMap Φ hy)).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The identity carries a path to itself. -/
theorem carriedPath_refl (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    carriedPath (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞).symm J = J :=
  carriedPath_eq fun s w v => by
    erw [mfderiv_id]
    rfl

include hΨ in
/-- The paths pulled back along an isotopy have coefficients that are smooth in all variables. -/
theorem contDiffOn_carriedPath_isotopy (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J') (x₀ : X) :
    ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (carriedPath (Ψ a.1).symm J') x₀
      a.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  rintro ⟨τ₀, s₀, y₀⟩ ⟨-, hs₀, hy₀⟩
  set x₁ := Ψ τ₀ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y₀)
  have hmem : y₀ ∈ chartMapDomain (E := Fin d → ℂ) (Ψ τ₀) x₀ x₁ := ⟨hy₀, mem_chart_source _ _⟩
  obtain ⟨u, hu⟩ := isUnit_fderiv_chartMap (Ψ τ₀) hmem
  have hproj : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × (Fin d → ℂ) => (a.1, a.2.2)) (τ₀, s₀, y₀) := by
    fun_prop
  have hL := (contDiffAt_fderiv_isotopy hΨ hmem).comp (τ₀, s₀, y₀) hproj
  have hG := (contDiffAt_chartMap_isotopy hΨ hmem).comp (τ₀, s₀, y₀) hproj
  have hLi : ContDiffAt ℝ ∞ Ring.inverse (fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ₀) x₀ x₁) y₀) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  have hC := contDiffOn_coefficients hJ.2 x₁
  set S : Set (ℝ × ℝ × (Fin d → ℂ)) :=
    univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
  have hev : ∀ᶠ a in 𝓝 ((τ₀, s₀, y₀) : ℝ × ℝ × (Fin d → ℂ)),
      a.2.2 ∈ chartMapDomain (E := Fin d → ℂ) (Ψ a.1) x₀ x₁ :=
    hproj.continuousAt.tendsto.eventually (eventually_mem_chartMapDomain hΨ hmem)
  set S' : Set (ℝ × ℝ × (Fin d → ℂ)) :=
    S ∩ {a | a.2.2 ∈ chartMapDomain (E := Fin d → ℂ) (Ψ a.1) x₀ x₁}
  have ha₀ : ((τ₀, s₀, y₀) : ℝ × ℝ × (Fin d → ℂ)) ∈ S' := ⟨⟨mem_univ _, hs₀, hy₀⟩, hmem⟩
  have hmap : MapsTo (fun a : ℝ × ℝ × (Fin d → ℂ) =>
      (a.2.1, chartMap (E := Fin d → ℂ) (Ψ a.1) x₀ x₁ a.2.2)) S'
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target) := fun a ha =>
    ⟨ha.1.2.1, (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).map_source (by
      rw [extChartAt_source]
      exact ha.2.2)⟩
  have hs : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × (Fin d → ℂ) => a.2.1) (τ₀, s₀, y₀) := by fun_prop
  have hmC := (hC _ (hmap ha₀)).comp (τ₀, s₀, y₀) (hs.prodMk hG).contDiffWithinAt hmap
  have hfin := (hLi.comp (τ₀, s₀, y₀) hL).contDiffWithinAt.clm_comp
    (hmC.clm_comp hL.contDiffWithinAt)
  refine (hfin.congr (f₁ := fun a : ℝ × ℝ × (Fin d → ℂ) =>
    coefficients (carriedPath (Ψ a.1).symm J') x₀ a.2) (fun a ha => ?_) ?_).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ hev)
  · exact coefficients_carriedPath (Ψ a.1) ha.2 a.2.1
  · exact coefficients_carriedPath (Ψ τ₀) hmem s₀

include hΨ in
/-- **The paths pulled back along an isotopy** depend continuously on time. -/
theorem continuousOn_carriedPath_isotopy (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J') :
    ContinuousOn (fun τ => carriedPath (Ψ τ).symm J') univ :=
  continuousOn_smoothFamily isOpen_univ (contDiffOn_carriedPath_isotopy hΨ hJ)

include hΨ in
/-- The structures of a path pulled back along an isotopy form a smooth family over the strip. -/
theorem isAlmostComplexFamily_carriedPath_isotopy (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J') :
    IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) fun s t => carriedPath (Ψ t).symm J' s := by
  have h1 := contMDiffOn_of_coefficients (J := fun t => carriedPath (Ψ t).symm J')
    (contDiffOn_carriedPath_isotopy hΨ hJ)
  have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent)) ∞
      fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) X => (a.1.2, (a.1.1, a.2)) :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  exact ⟨fun s hs t => (isAlmostComplexPath_of_intertwines
    (intertwines_carriedPath (Ψ t).symm J') hJ).1 s hs,
      h1.comp h2.contMDiffOn fun a ha => ⟨mem_univ _, ha.1.1, mem_univ _⟩⟩

section Signs

variable {Tα Tβ : Set X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {p q : ↥(Tα ∩ Tβ)}
  {ψ : WhitneyClass Tα Tβ (p : X) q} {r : StripRep d X}

include hΨ in
/-- **The signs along an isotopy.**  A representative moved by the end of an isotopy from the
identity that keeps the submanifolds and the ends has the sign that the representative has for the
path pulled back. -/
theorem sign_pushRep_isotopy (o : CoherentOrientation 𝒥 Tα Tβ) (ht : HasTransports 𝒥 Tα Tβ)
    (h0 : Ψ 0 = Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞)
    (hα : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ '' Tα = Tα) (hβ : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ '' Tβ = Tβ)
    (hp : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ p = p) (hq : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ q = q)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hJ' : ∀ τ ∈ Icc (0 : ℝ) 1, carriedPath (Ψ τ).symm J' ∈ 𝒥) (hr : r.IsOver ψ)
    {b : StripBorder d} (hb : b.IsFraming (r.operator (carriedPath (Ψ 1).symm J'))
      (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign ψ J' (pushRep (Ψ 1) r) b = o.sign ψ (carriedPath (Ψ 1).symm J') r b := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hop : ∀ τ, (pushRep (Ψ τ) r).operator J' = r.operator (carriedPath (Ψ τ).symm J') := fun τ =>
    operator_pushRep (intertwines_carriedPath (Ψ τ).symm J').symm r
  have hc0 : carriedPath (Ψ 0).symm J' = J' := by
    rw [h0]
    exact carriedPath_refl J'
  have hp0 : pushRep (Ψ 0) r = r := by
    rw [h0]
    exact StatementNotions.pushRep_refl r
  have hover : ∀ τ ∈ Icc (0 : ℝ) 1, (pushRep (Ψ τ) r).IsOver ψ := fun τ hτ =>
    isOver_pushRep_isotopy hΨ (fun w => by rw [h0]; rfl) hα hβ hp hq hr hτ
  have hJ𝒥 : J' ∈ 𝒥 := hc0 ▸ hJ' 0 h01
  have hc := isContinuousFamily_pushRep_isotopy hΨ hr hp hq
  obtain ⟨b₀, b₁, σ, hb₀, hb₁, hσ⟩ := ht ψ (fun _ => J') (fun τ => pushRep (Ψ τ) r)
    (fun τ hτ => ⟨hJ𝒥, hover τ hτ⟩) continuousOn_const hc
  have h1 := o.sign_transport ψ (fun _ => J') (fun τ => pushRep (Ψ τ) r) b₀ b₁ σ
    (fun τ hτ => ⟨hJ𝒥, hover τ hτ⟩) continuousOn_const hc hb₀ hb₁ hσ
  simp only [hop] at hb₀ hb₁ hσ
  have h2 := o.sign_transport ψ (fun τ => carriedPath (Ψ τ).symm J') (fun _ => r) b₀ b₁ σ
    (fun τ hτ => ⟨hJ' τ hτ, hr⟩) ((continuousOn_carriedPath_isotopy hΨ hJ).mono (subset_univ _))
    (isContinuousFamily_const hr) hb₀ hb₁ hσ
  simp only [hp0, hc0] at h1 h2
  rw [o.sign_mul_relSign ψ _ r b₁ b (hJ' 1 h11) hr hb₁ hb, h2, ← h1, ← hop]
  rw [← hop] at hb₁ hb
  exact o.sign_mul_relSign ψ J' _ b₁ b hJ𝒥 (hover 1 h11) hb₁ hb

end Signs

end FurtherNotions.SignedEdges

end
