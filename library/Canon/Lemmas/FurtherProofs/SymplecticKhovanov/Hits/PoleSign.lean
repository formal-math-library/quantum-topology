/-
The sign of a holomorphic disc with a small pole.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleSphere
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.LocalSign

/-!
# The sign of a disc with a pole

Let a holomorphic disc be given by adding a pole to a map of the strip whose linearised equation is
framed by values at points.  The kernel of its own linearised equation then has two dimensions more,
the residue of the pole.  Since a pole adds a sphere, the sign of the disc is that of the map
without the pole, with the residue as last coordinate.

## Main results

* `SeidelSmith.BlowDown.IsPoleChange.exists_kernel`: the kernel at a disc with a pole.
* `SeidelSmith.BlowDown.IsPoleChange.hasFieldSign`: the sign of the disc.
-/

open Filter Set HeegaardFloer SymplecticKhovanov FloerAnalysis SingularInstanton
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- Equations with all values on the kernel frame a map that is framed by as many equations. -/
theorem isFraming_of_forall_exists {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) {n : ℕ} {ψ ψ' : Fin 0 → T} {Q Q' : U → Fin n → ℝ}
    {M M' : Matrix (Fin n) (Fin 0) ℝ}
    (hf : Border.IsFraming (⟨0, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hQ : ∀ i, (fun u => Q' u i) ∈ Q0) (hadd : ∀ u v, Q' (u + v) = Q' u + Q' v)
    (hsmul : ∀ (c : ℝ) u, Q' (c • u) = c • Q' u)
    (hex : ∀ y, ∃ k ∈ U0, D k = 0 ∧ Q' k = y) :
    Border.IsFraming (⟨0, n, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0 := by
  obtain ⟨-, -, fadd, fsmul, fsol⟩ := (Border.isFraming_mk_iff ψ Q M).1 hf
  let K : Submodule ℝ U0 := LinearMap.ker (IsLinearMap.mk' _ hD)
  let q : K →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun k => Q k.1, map_add' := fun u v => fadd _ u.1.2 _ v.1.2,
      map_smul' := fun c u => fsmul c _ u.1.2 }
  let q' : K →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun k => Q' k.1, map_add' := fun u v => hadd _ _, map_smul' := fun c u => hsmul _ _ }
  have hD0 : D 0 = 0 := hD.map_zero
  have hQ0 : Q 0 = 0 := q.map_zero
  have hq : Function.Bijective q := by
    refine ⟨(injective_iff_map_eq_zero q).2 fun k hk => ?_, fun y => ?_⟩
    · have h1 := (fsol 0 T0.zero_mem 0).unique (y₁ := ((k.1 : U), 0)) (y₂ := (0, 0))
        ⟨k.1.2, by simpa [Border.extend] using ⟨k.2, hk⟩⟩
        ⟨U0.zero_mem, by simp [Border.extend, hD0, hQ0]⟩
      exact Subtype.ext (Subtype.ext (congrArg Prod.fst h1))
    · obtain ⟨⟨k, z⟩, hk, he⟩ := (fsol 0 T0.zero_mem y).exists
      simp only [Border.extend, Prod.mk.injEq] at he
      exact ⟨⟨⟨k, hk⟩, show D k = 0 by simpa using he.1⟩, show Q k = y by simpa using he.2⟩
  have hq' : Function.Injective q' := by
    have : FiniteDimensional ℝ K := FiniteDimensional.of_injective q hq.1
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearEquiv.ofBijective q hq).finrank_eq).2 fun y => ?_
    obtain ⟨k, hk, hk0, hky⟩ := hex y
    exact ⟨⟨⟨k, hk⟩, hk0⟩, hky⟩
  let E : U0 →ₗ[ℝ] T × (Fin n → ℝ) := (IsLinearMap.mk' _ hD).prod
    { toFun := fun k => Q' k, map_add' := fun u v => hadd _ _, map_smul' := fun c u => hsmul _ _ }
  have hE : Function.Injective E := (injective_iff_map_eq_zero E).2 fun u hu =>
    congrArg Subtype.val (hq' (a₁ := ⟨u, congrArg Prod.fst hu⟩) (a₂ := 0)
      ((congrArg Prod.snd hu).trans q'.map_zero.symm))
  refine (Border.isFraming_mk_iff ψ' Q' M').2 ⟨fun j => j.elim0, hQ, fun u _ v _ => hadd u v,
    fun c u _ => hsmul c u, fun f hf y => ?_⟩
  have key : ∀ (u : U0) (z : Fin 0 → ℝ), Border.extend D ψ' Q' M' ((u : U), z) = E u := fun u z =>
    Prod.ext (by simp [Border.extend, E]) (by simp [Border.extend, E])
  obtain ⟨⟨u, z⟩, hu, he⟩ := (fsol f hf 0).exists
  obtain ⟨k, hk, hk0, hky⟩ := hex (y - Q' u)
  have h1 : E (⟨u, hu⟩ + ⟨k, hk⟩) = (f, y) := by
    have hDu : D u = f := by simpa [Border.extend] using congrArg Prod.fst he
    rw [map_add]
    exact Prod.ext (show D u + D k = f by rw [hDu, hk0, add_zero])
      (show Q' u + Q' k = y by rw [hky, add_sub_cancel])
  refine ⟨(u + k, 0), ⟨U0.add_mem hu hk, (key (⟨u, hu⟩ + ⟨k, hk⟩) 0).trans h1⟩, ?_⟩
  rintro ⟨u', z'⟩ ⟨hu', he'⟩
  exact Prod.ext (congrArg Subtype.val (hE (((key ⟨u', hu'⟩ z').symm.trans he').trans h1.symm)))
    (Subsingleton.elim _ _)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The border of the sum with one sphere of a border by values at points. -/
theorem sphereSumBorder_pointBorder {n : ℕ} {p : Fin n → ℝ × ℝ} {ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ}
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ) (a : ℝ × ℝ)
    (v : (Fin d → ℂ) →L[ℝ] ℂ) :
    StripRep.sphereSumBorder (n := 1) (pointBorder p ℓ) M Q (fun _ => a) (fun _ => v) =
      ⟨0, n + 2, Fin.elim0, fun ξ => Fin.append (Q ξ) ![(v (ξ a)).re, (v (ξ a)).im], 0⟩ := by
  refine FarFloer.Signs.border_ext (n := n + 2) (funext fun ξ => ?_)
  refine congrArg (Fin.append (Q ξ)) (funext fun i => ?_)
  fin_cases i <;> rfl

namespace BlowDown

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {a c : ℝ × ℝ} {r : ℝ} {κ : ℝ × ℝ → ℝ} {s m : ℂ}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)} {Tα Tβ : Set X}

/-- Adding a pole changes only the values on the strip. -/
theorem IsPoleChange.congr {w w' u u' : ℝ × ℝ → X} (h : B.IsPoleChange Θ c r κ s w u)
    (hw : ∀ q ∈ HeegaardFloer.strip, w' q = w q) (hu : ∀ q ∈ HeegaardFloer.strip, u' q = u q) :
    B.IsPoleChange Θ c r κ s w' u' := by
  have h1 : ∀ q, StripRep.distFrom c q ≤ 3 * r → w' q = w q ∧ u' q = u q := fun q hq =>
    ⟨hw q ⟨Ioo_subset_Icc_self (h.interior q hq), mem_univ _⟩,
      hu q ⟨Ioo_subset_Icc_self (h.interior q hq), mem_univ _⟩⟩
  exact ⟨h.isChart, h.radius_pos, h.interior, h.mem_times, h.contDiff, h.eq_one, h.eq_zero,
    fun q hq h2 => by rw [hu q hq, hw q hq, h.eq_outside q hq h2],
    fun q hq => (h1 q hq).1 ▸ h.mem_chart q hq, fun q hq => (h1 q hq).2 ▸ h.mem_source q hq,
    fun q hq => by rw [(h1 q hq).1, (h1 q hq).2, h.toFun_eq q hq],
    fun q h2 hq => (h1 q hq).1 ▸ h.fst_ne_zero q h2 hq, h.ne_zero⟩

/-- The cut-off is constant outside the annulus. -/
theorem IsPoleChange.fderiv_cutoff_eq_zero {w u : ℝ × ℝ → X} (h : B.IsPoleChange Θ c r κ s w u)
    {q : ℝ × ℝ} (hq : StripRep.distFrom c q < r ∨ 2 * r < StripRep.distFrom c q) :
    fderiv ℝ κ q = 0 := by
  rcases hq with hq | hq
  · rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) (by
      filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hq] with p hp
        using h.eq_one p (le_of_lt hp)), fderiv_const_apply]
  · rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) (by
      filter_upwards [(isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds hq] with p hp
        using h.eq_zero p (le_of_lt hp)), fderiv_const_apply]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The kernel at a disc with a pole.** -/
theorem IsPoleChange.exists_kernel {x y : X} {φ φ' : WhitneyClass Tα Tβ x y} {ρ ρ' : StripRep d X}
    (h : B.IsPoleChange Θ c r κ s ρ.map ρ'.map)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hρ : ρ.IsOver φ) (hρ' : ρ'.IsOver φ')
    (hmap : ∀ q ∈ HeegaardFloer.strip, ρ'.map q = stripForm u q) (hlin' : ρ'.IsLinearization J)
    (hlin : ∀ ξ ∈ stripSections d, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      2 * r < StripRep.distFrom c q → Orientation.IsLinearizedAt ρ J ξ q)
    (hop : ∀ ξ ∈ stripSections d, ∀ q, StripRep.distFrom c q < 3 * r →
      fderiv ℝ (variation B.toFun ρ ξ) q (1, 0) +
        Complex.I • fderiv ℝ (variation B.toFun ρ ξ) q (0, 1) =
          variation B.toFun ρ (ρ.operator J ξ) q)
    (ha : StripRep.distFrom c a < r)
    (ha0 : ∀ q, StripRep.distFrom c q < r → (B.fst (B.toFun (ρ.map q)) = 0 ↔ q = a))
    {n : ℕ} {p : Fin n → ℝ × ℝ} {ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : (pointBorder p ℓ).IsFraming (ρ.operator J) (stripSections d) (stripTargets d)
      (stripForms d)) (b : Fin n → ℝ) (t : ℂ) :
    ∃ ζ ∈ stripSections d, ∃ η ∈ stripSections d, ρ'.operator J η = 0 ∧
      (∀ i, ℓ i (ζ (p i)) = b i) ∧
      (∀ q ∈ HeegaardFloer.strip, 2 * r < StripRep.distFrom c q →
        ρ.operator J ζ q = 0 ∧ ρ'.frame q (η q) = ρ.frame q (ζ q)) ∧
      ∀ q, StripRep.distFrom c q < 3 * r →
        variation B.toFun ρ (ρ.operator J ζ) q =
          -((t * (fderiv ℝ κ q (1, 0) + Complex.I * fderiv ℝ κ q (0, 1))) • B.vector) ∧
        frameDeriv B.toFun ρ' q (η q) = variation B.toFun ρ ζ q + (κ q * t) • B.vector := by
  set g : ℝ × ℝ → F := fun q =>
    -((t * (fderiv ℝ κ q (1, 0) + Complex.I * fderiv ℝ κ q (0, 1))) • B.vector) with hg
  have hgs : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ κ) := h.contDiff.fderiv_right (m := ∞) le_rfl
    have h2 : ∀ v, ContDiff ℝ ∞ fun q => (fderiv ℝ κ q v : ℂ) := fun v =>
      Complex.ofRealCLM.contDiff.comp (h1.clm_apply contDiff_const)
    exact (((contDiff_const.mul ((h2 _).add (contDiff_const.mul (h2 _)))).smul
      contDiff_const).neg)
  have hg0 : ∀ q, StripRep.distFrom c q < r ∨ 2 * r < StripRep.distFrom c q → g q = 0 :=
    fun q hq => by simp [hg, h.fderiv_cutoff_eq_zero hq]
  have hK : ∀ q, StripRep.distFrom c q ≤ 2 * r → StripRep.distFrom c q ≤ 3 * r := fun q hq => by
    linarith [h.radius_pos]
  have hinv : ∀ q, r ≤ StripRep.distFrom c q → StripRep.distFrom c q ≤ 2 * r →
      (frameDeriv B.toFun ρ q).IsInvertible := fun q hq hq' =>
    BlowDown.isInvertible_frameDeriv (hρ.2.1 q (h.mem_strip (hK q hq')))
      (h.mem_source_left (hK q hq')) (Or.inl (h.fst_ne_zero q hq (hK q hq')))
  have hl := inverse_frameDeriv_mem_stripSections hρ B.isOpen_source B.contMDiffOn_toFun hgs
    ((isCompact_distFrom_le c (2 * r)).inter_left (isClosed_le continuous_const
      (continuous_distFrom c) : IsClosed {q | r ≤ StripRep.distFrom c q}))
    (fun q hq => ⟨h.interior q (hK q hq.2), mem_univ _⟩)
    (fun q hq => hg0 q (by
      by_contra hn
      push Not at hn
      exact hq hn)) fun q hq => ⟨h.mem_source_left (hK q hq.2), hinv q hq.1 hq.2⟩
  obtain ⟨-, -, -, -, hsol⟩ := (Border.isFraming_mk_iff _ _ _).1 hb
  obtain ⟨⟨ζ, z⟩, hζ, he⟩ := (hsol _ hl.1 b).exists
  have hζ₁ : ρ.operator J ζ = fun q => (frameDeriv B.toFun ρ q).inverse (g q) := by
    simpa [Border.extend] using congrArg Prod.fst he
  have hζ₂ : (fun i => ℓ i (ζ (p i))) = b := by simpa [Border.extend] using congrArg Prod.snd he
  have hm := inverse_frameDeriv_mem_stripSections hρ' B.isOpen_source B.contMDiffOn_toFun
    (g := fun q => (κ q * t) • B.vector) (((Complex.ofRealCLM.contDiff.comp h.contDiff).mul
      contDiff_const).smul contDiff_const) (isCompact_distFrom_le c (2 * r))
    (fun q hq => ⟨h.interior q (hK q hq), mem_univ _⟩)
    (fun q hq => by simp [h.eq_zero q (not_le.1 hq).le])
    fun q hq => ⟨h.mem_source q (hK q hq), h.isInvertible_frameDeriv ha ha0 hρ' (hK q hq)⟩
  set μ : ℝ × ℝ → Fin d → ℂ := fun q => (frameDeriv B.toFun ρ' q).inverse ((κ q * t) • B.vector)
    with hμ
  have hMζ := h.poleMap_mem_stripSections ha ha0 hρ' hρ hζ
  have hin : ∀ q, StripRep.distFrom c q < 3 * r → frameDeriv B.toFun ρ q (ρ.operator J ζ q) = g q :=
    fun q hq => by
    rw [hζ₁]
    by_cases h1 : StripRep.distFrom c q < r ∨ 2 * r < StripRep.distFrom c q
    · simp [hg0 q h1]
    · push Not at h1
      exact (hinv q h1.1 h1.2).self_apply_inverse _
  have hin' : ∀ q, StripRep.distFrom c q < 3 * r →
      frameDeriv B.toFun ρ' q (μ q) = (κ q * t) • B.vector := fun q hq =>
    (h.isInvertible_frameDeriv ha ha0 hρ' hq.le).self_apply_inverse _
  have hout : ∀ q, 2 * r < StripRep.distFrom c q → ρ.operator J ζ q = 0 ∧ μ q = 0 := fun q hq =>
    ⟨by simp [hζ₁, hg0 q (Or.inr hq)], by simp [hμ, h.eq_zero q hq.le]⟩
  refine ⟨ζ, hζ, (fun q => B.poleMap c r ρ ρ' q (ζ q)) + μ,
    (Orientation.sectionSubmodule d).add_mem hMζ hm, funext fun q => ?_, fun i => congrFun hζ₂ i,
    fun q hq h2 => ⟨(hout q h2).1, ?_⟩, fun q hq => ⟨hin q hq, ?_⟩⟩
  · have hadd : ρ'.operator J ((fun q => B.poleMap c r ρ ρ' q (ζ q)) + μ) =
        ρ'.operator J (fun q => B.poleMap c r ρ ρ' q (ζ q)) + ρ'.operator J μ :=
      (Orientation.isLinearMap_operator ρ' J).map_add ⟨_, hMζ⟩ ⟨_, hm⟩
    rw [hadd, h.operator_poleMap ha ha0 hρ' hρ hJ hu hmap hlin' hζ (hlin ζ hζ) (hop ζ hζ)]
    by_cases hq : q ∈ HeegaardFloer.strip
    · rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with h1 | h1
      · refine (h.isInvertible_frameDeriv ha ha0 hρ' h1.le).injective ?_
        rw [Pi.add_apply, map_add, h.frameDeriv_poleMap ha ha0 hρ' h1, hin q h1]
        have h2 := B.variation_operator hJ hu hρ' hmap hlin' ⟨h.interior q h1.le, mem_univ _⟩
          (h.mem_times q h1.le) (h.mem_source q h1.le) hm
        have h3 : variation B.toFun ρ' μ =ᶠ[𝓝 q] fun q => (κ q * t) • B.vector := by
          filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds h1]
            with p hp using hin' p hp
        have h4 : ∀ v : ℝ × ℝ, fderiv ℝ (fun q => (κ q * t) • B.vector) q v =
            (t * fderiv ℝ κ q v) • B.vector := fun v => DFunLike.congr_fun
          (((Complex.ofRealCLM.hasFDerivAt.comp q (h.contDiff.differentiable (by simp)
            q).hasFDerivAt).mul_const t).smul_const B.vector).fderiv v
        rw [h3.fderiv_eq, h4, h4, smul_smul, ← add_smul] at h2
        refine (congrArg (g q + ·) h2.symm).trans ?_
        rw [Pi.zero_apply, map_zero, hg, neg_add_eq_zero]
        ring_nf
      · have h2 : 2 * r < StripRep.distFrom c q := by linarith [h.radius_pos]
        have h3 : μ =ᶠ[𝓝 q] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds h2]
            with p hp using (hout p hp).2
        have h4 : fderivWithin ℝ μ HeegaardFloer.strip q = 0 := by
          rw [(h3.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h3.self_of_nhds]
          simp
        have h5 : J q.1 (ρ'.map q) 0 = 0 := map_zero _
        have h6 : ρ'.operator J μ q = 0 := by
          simp only [StripRep.operator, if_pos hq, h4, (hout q h2).2, zero_apply, map_zero,
            zero_add, add_zero]
          exact (congrArg _ h5).trans (map_zero _)
        rw [Pi.add_apply, (hout q h2).1, map_zero, zero_add, h6]
        rfl
    · simp [StripRep.operator, hq]
  · rw [Pi.add_apply, (hout q h2).2, add_zero]
    exact h.frame_poleMap ha ha0 hρ' hq h2.le _
  · rw [Pi.add_apply, map_add, hin' q hq, h.frameDeriv_poleMap ha ha0 hρ' hq]
    rfl

/-- **The sign of a disc with a pole.** -/
theorem IsPoleChange.hasFieldSign {w : ℝ × ℝ → X} {ρ : StripRep d X}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ φ' : WhitneyClass Tα Tβ (x : X) y}
    (h𝒥 : J ∈ 𝒥) (h : B.IsPoleChange Θ c r κ s w (stripForm u))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hρ : ρ.IsOver φ) (hmap : ∀ q ∈ HeegaardFloer.strip, ρ.map q = w q)
    (hlin : ∀ ξ ∈ stripSections d, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      2 * r < StripRep.distFrom c q → Orientation.IsLinearizedAt ρ J ξ q)
    (hop : ∀ ξ ∈ stripSections d, ∀ q, StripRep.distFrom c q < 3 * r →
      fderiv ℝ (variation B.toFun ρ ξ) q (1, 0) +
        Complex.I • fderiv ℝ (variation B.toFun ρ ξ) q (0, 1) =
          variation B.toFun ρ (ρ.operator J ξ) q)
    (ha : StripRep.distFrom c a < r)
    (ha0 : ∀ q, StripRep.distFrom c q < r → (B.fst (B.toFun (w q)) = 0 ↔ q = a)) (hm : m ≠ 0)
    (hder : HasDerivAt (planeForm (B.fst ∘ B.toFun) w) m (Complex.equivRealProdCLM.symm a))
    {n : ℕ} (hcut : EmbeddedKahler.IsCutOutWithIndex J φ' u (n + 2)) {p : Fin n → ℝ × ℝ}
    {ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hp : ∀ i, p i ∈ HeegaardFloer.strip ∧ 2 * r < StripRep.distFrom c (p i))
    (hb : (pointBorder p ℓ).IsFraming (ρ.operator J) (stripSections d) (stripTargets d)
      (stripForms d)) {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin (n + 2) → ℝ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hΛ : ∀ ζ ∈ stripSections d, ∀ (t : ℂ) (η : ℝ × ℝ → Fin d → ℂ),
      (∀ q ∈ HeegaardFloer.strip, 2 * r < StripRep.distFrom c q →
        ρ.operator J ζ q = 0 ∧ η q = ρ.frame q (ζ q)) →
      (∀ q, StripRep.distFrom c q < 3 * r →
        variation B.toFun ρ (ρ.operator J ζ) q =
          -((t * (fderiv ℝ κ q (1, 0) + Complex.I * fderiv ℝ κ q (0, 1))) • B.vector) ∧
        derivAt (E := Fin d → ℂ) B.toFun (stripForm u q) (η q) =
          variation B.toFun ρ ζ q + (κ q * t) • B.vector) →
      Λ η = A.mulVec (Fin.append (fun i => ℓ i (ζ (p i))) ![t.re, t.im])) :
    HasFieldSign o J φ' u Λ
      (o.sign φ J ρ (pointBorder p ℓ) * (SignType.sign A.det : ℤ)) := by
  obtain ⟨ρ', ⟨m', n', ψ₀, Q₀, M₀⟩, hρ', hmap₀, hlin', rfl, rfl, hb'⟩ := hcut
  have hmap' : ∀ q ∈ HeegaardFloer.strip, ρ'.map q = stripForm u q := fun q hq => by
    rw [hmap₀ q hq, Transverse.diskExtension_stripPoint]
  have h' := h.congr hmap hmap'
  have h3 : StripRep.distFrom c a < 3 * r := by linarith [h.radius_pos]
  have ha' : ∀ q, StripRep.distFrom c q < r → (B.fst (B.toFun (ρ.map q)) = 0 ↔ q = a) :=
    fun q hq => by rw [hmap q (h'.mem_strip (by linarith [h.radius_pos])), ha0 q hq]
  have hder' : HasDerivAt (planeForm (B.fst ∘ B.toFun) ρ.map) m
      (Complex.equivRealProdCLM.symm a) := by
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [Complex.equivRealProdCLM.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds (by simpa using h3))]
      with z hz
    simp only [planeForm, Function.comp_apply, hmap _ (h'.mem_strip (le_of_lt hz))]
  have hS := h'.isSphereSum hJ hu hρ hρ' hmap' hlin' hlin hop ha ha' hm hder'
  set v := B.poleCoordinate a ρ ρ' with hv
  set Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ := fun η i =>
    ℓ i (ρ.coframe (p i) (ρ'.frame (p i) (η (p i)))) with hQ
  have key : ∀ z : Fin (n + 2) → ℝ, ∃ η ∈ stripSections d, ρ'.operator J η = 0 ∧
      Fin.append (Q η) ![(v (η a)).re, (v (η a)).im] = z ∧
        Λ (fun q => ρ'.frame q (η q)) = A.mulVec z := by
    intro z
    obtain ⟨ζ, hζ, η, hη, h1, h2, h4, h5⟩ := h'.exists_kernel hJ hu hρ hρ' hmap' hlin' hlin hop ha
      ha' hb (fun i => z (Fin.castAdd 2 i)) ⟨z (Fin.natAdd n 0), z (Fin.natAdd n 1)⟩
    have hz : Fin.append (fun i => ℓ i (ζ (p i)))
        ![z (Fin.natAdd n 0), z (Fin.natAdd n 1)] = z := by
      rw [funext h2, show ![z (Fin.natAdd n 0), z (Fin.natAdd n 1)] =
        fun i => z (Fin.natAdd n i) from funext fun i => by fin_cases i <;> rfl]
      exact Fin.append_castAdd_natAdd
    have hva : v (η a) = ⟨z (Fin.natAdd n 0), z (Fin.natAdd n 1)⟩ := by
      have h6 := (h'.poleCoordinate_eq_zero_iff ha ha' hρ' hρ).2 ⟨ζ a, rfl⟩
      rw [poleCoordinate_apply, h'.frameDeriv_poleMap ha ha' hρ' h3] at h6
      change B.snd (variation B.toFun ρ ζ a) - B.slope (ρ.map a) *
        B.fst (variation B.toFun ρ ζ a) = 0 at h6
      rw [hv, poleCoordinate_apply, (h5 a h3).2, h'.eq_one a ha.le]
      simp only [map_add, map_smul, B.fst_vector, B.snd_vector, smul_eq_mul, Complex.ofReal_one]
      linear_combination h6
    refine ⟨η, hη, h1, ?_, ?_⟩
    · rw [hva]
      refine (congrArg (Fin.append · ![z (Fin.natAdd n 0), z (Fin.natAdd n 1)])
        (funext fun i => congrArg (ℓ i) ?_)).trans hz
      rw [(h4 (p i) (hp i).1 (hp i).2).2]
      exact DFunLike.congr_fun (hρ.2.1 (p i) (hp i).1).2 _
    · refine (hΛ ζ hζ _ _ h4 fun q hq => ⟨(h5 q hq).1, ?_⟩).trans (by rw [hz])
      rw [← hmap' q (h'.mem_strip hq.le)]
      exact (h5 q hq).2
  have hf : Border.IsFraming (⟨0, n + 2, Fin.elim0, fun ξ => Fin.append (Q ξ)
      ![(v (ξ a)).re, (v (ξ a)).im], 0⟩ : StripBorder d) (ρ'.operator J) (stripSections d)
        (stripTargets d) (stripForms d) := by
    refine isFraming_of_forall_exists (U0 := Orientation.sectionSubmodule d)
      (T0 := Orientation.targetSubmodule d) (Orientation.isLinearMap_operator ρ' J) hb'
      (fun i => ?_) (fun η η' => ?_) (fun b η => ?_) fun z => ?_
    · refine Fin.addCases (fun i => ⟨p i, (ℓ i).comp ((ρ.coframe (p i)).comp (ρ'.frame (p i))),
        (hp i).1, by simp [hQ]⟩) (fun i => ?_) i
      fin_cases i
      · exact ⟨a, Complex.reCLM.comp v, h'.mem_strip h3.le, by simp⟩
      · exact ⟨a, Complex.imCLM.comp v, h'.mem_strip h3.le, by simp⟩
    · refine funext fun i => Fin.addCases (fun i => by simp [hQ]) (fun i => ?_) i
      fin_cases i <;> simp
    · refine funext fun i => Fin.addCases (fun i => by simp [hQ]) (fun i => ?_) i
      fin_cases i <;> simp
    · obtain ⟨η, hη, h1, h2, -⟩ := key z
      exact ⟨η, hη, h1, h2⟩
  refine ⟨h𝒥, ρ', _, A, Orientation.isSmoothlyOver_of_isOver hρ', hmap', hlin', hf,
    fun η hη h0 => ?_, ?_⟩
  · obtain ⟨η', hη', h1, h2, h4⟩ := key (Fin.append (Q η) ![(v (η a)).re, (v (η a)).im])
    obtain ⟨-, -, -, -, hsol⟩ := (Border.isFraming_mk_iff _ _ _).1 hf
    obtain rfl : η' = η := congrArg Prod.fst ((hsol 0 (Orientation.targetSubmodule d).zero_mem
      (Fin.append (Q η) ![(v (η a)).re, (v (η a)).im])).unique (y₁ := (η', 0)) (y₂ := (η, 0))
        ⟨hη', by simp [Border.extend, h1, h2]⟩ ⟨hη, by simp [Border.extend, h0]⟩)
    exact h4
  · have h1 := o.sign_sphereSum φ φ' J ρ ρ' (pointBorder p ℓ) 1 (B.poleMap c r ρ ρ') _ _ Q h𝒥 hρ
      hρ' hS (fun ξ hξ => funext fun i => congrArg (ℓ i) (by
        rw [h'.frame_poleMap ha ha' hρ' (hp i).1 (hp i).2.le]
        exact DFunLike.congr_fun (hρ.2.1 (p i) (hp i).1).2 _)) hb
      (by rwa [sphereSumBorder_pointBorder])
    rw [sphereSumBorder_pointBorder] at h1
    rw [← h1]

end BlowDown

end SeidelSmith
