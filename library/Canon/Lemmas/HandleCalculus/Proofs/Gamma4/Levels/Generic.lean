/-
A small push makes a path of balls generic, and generic balls have levels separating their
tangencies.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.GenericFamily
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Tangency

/-!
# Generic paths of balls

Followed by one compactly supported push, a path of markings gives balls with finitely many
tangencies at every time, at most two on a level, two only at finitely many times, and these
non-degenerate. Finitely many levels separate finitely many tangencies at different heights.

## Main results

* `HandleCalculus.Gamma4.exists_generic_path`
* `HandleCalculus.Gamma4.exists_separating_levels`
* `HandleCalculus.Gamma4.exists_isValid_of_finite`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm)

/-- Three-space as the plane times the height, linearly and isometrically. -/
theorem exists_spaceEquiv : ∃ L : Space ≃L[ℝ] ℂ × ℝ,
    (∀ p, (L p).2 = p 2) ∧ ∀ p, sqNorm (L p) = ‖p‖ ^ 2 := by
  let e : Space ≃ₗ[ℝ] ℂ × ℝ :=
    { toFun := fun p => (⟨p 0, p 1⟩, p 2)
      invFun := fun q => !₂[q.1.re, q.1.im, q.2]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun q => by simp
      map_add' := fun p q => by simp [Prod.ext_iff, Complex.ext_iff]
      map_smul' := fun c p => by simp [Prod.ext_iff, Complex.ext_iff] }
  refine ⟨e.toContinuousLinearEquiv, fun p => rfl, fun p => ?_⟩
  show ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 + p 2 ^ 2 = ‖p‖ ^ 2
  rw [norm_sq_space, Complex.sq_norm, Complex.normSq_mk]
  ring

/-- A diffeomorphism of space which is the identity off a compact set preserves orientation. -/
theorem isPositive_of_compactSupport (Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) {C : Set (ℂ × ℝ)}
    (hC : IsCompact C) (h : ∀ p ∉ C, Θ p = p) : IsPositive Θ := by
  have hΘ : ContDiff ℝ ∞ Θ := Θ.contDiff
  have hΘi : ContDiff ℝ ∞ Θ.symm := Θ.symm.contDiff
  set d : ℂ × ℝ → ℝ := fun x =>
    LinearMap.det ((fderiv ℝ Θ x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ)
  have hd : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (hΘ.continuous_fderiv (by simp))
  have hne : ∀ x, d x ≠ 0 := fun x h0 => by
    have hinj : Injective (fderiv ℝ Θ x) :=
      injective_fderiv_of_leftInv (hΘi.differentiable (by simp) _)
        (hΘ.differentiable (by simp) x) Θ.symm_apply_apply
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨p, hp⟩ : ∃ p, p ∉ C := by
    by_contra! hall
    exact (noncompact_univ (ℂ × ℝ)) (hC.of_isClosed_subset isClosed_univ fun x _ => hall x)
  have hp1 : d p = 1 := by
    have he : ⇑Θ =ᶠ[𝓝 p] id :=
      eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hp) fun x hx => h x hx
    simp [d, he.fderiv_eq, fderiv_id]
  intro x
  by_contra! hx
  obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ p)
    hd.continuousOn ⟨hx, by rw [hp1]; exact zero_le_one⟩
  exact hne y hy

/-- The tangencies of a marked ball as zeros of the horizontal differential. -/
theorem exists_isTangency_iff (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (x : ℂ × ℝ) :
    (∃ τ, IsTangency (φ '' unitBall) x τ) ↔ x.1 ∈ tangencies (ballFun φ) x.2 := by
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨h0, hh, -⟩ := isTangency_image_iff.1 hτ
    exact ⟨h0, ContinuousLinearMap.ext fun a => hh a⟩
  · rintro ⟨h0, hh⟩
    refine ⟨fderiv ℝ (ballFun φ) x (0, 1), isTangency_image_iff.2 ⟨h0, fun a => ?_, ?_⟩⟩
    · exact DFunLike.congr_fun hh a
    · refine mul_self_pos.2 fun hv => fderiv_ballFun_ne_zero φ h0 (ContinuousLinearMap.ext fun v =>
        ?_)
      rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hv,
        show fderiv ℝ (ballFun φ) x (v.1, 0) = 0 from DFunLike.congr_fun hh v.1]
      simp

/-- **A small push makes a path of balls generic.** -/
theorem exists_generic_path {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ) :
    ∃ Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPositive Θ ∧ (∃ C, IsCompact C ∧ ∀ p ∉ C, Θ p = p) ∧
      {t ∈ Icc (0 : ℝ) 1 | ∃ x τ y υ, IsTangency ((Φ t).trans Θ '' unitBall) x τ ∧
        IsTangency ((Φ t).trans Θ '' unitBall) y υ ∧ x.2 = y.2 ∧ x ≠ y}.Finite ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        {x | ∃ τ, IsTangency ((Φ t).trans Θ '' unitBall) x τ}.Finite ∧
        (∀ x τ y υ z ρ, IsTangency ((Φ t).trans Θ '' unitBall) x τ →
          IsTangency ((Φ t).trans Θ '' unitBall) y υ → IsTangency ((Φ t).trans Θ '' unitBall) z ρ →
          x.2 = y.2 → x.2 = z.2 → x = y ∨ x = z ∨ y = z) ∧
        ∀ x τ y υ, IsTangency ((Φ t).trans Θ '' unitBall) x τ →
          IsTangency ((Φ t).trans Θ '' unitBall) y υ → x.2 = y.2 → x ≠ y → ∀ w : ℂ × ℝ,
          fderiv ℝ (ballFun ((Φ t).trans Θ)) x w = 0 →
            (∀ v : ℂ, fderiv ℝ (fderiv ℝ (ballFun ((Φ t).trans Θ))) x w (v, 0) = 0) → w = 0 := by
  obtain ⟨L, hL, hLn⟩ := exists_spaceEquiv
  obtain ⟨Θ₀, Θi, hΘ, hΘi, hl, hr, ⟨K, hK, hKid⟩, hpairs, hfin, hlev⟩ := exists_generic_family
    (h := fun t p => L.symm (Φ t (L p))) (hi := fun t p => L.symm ((Φ t).symm (L p)))
    (L.symm.contDiff.comp (hΦ.contDiff.comp (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd))))
    (L.symm.contDiff.comp
      (hΦ.contDiff_symm.comp (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd))))
    (fun t p => by simp) (fun t p => by simp) L hL
  let Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toEquiv := ⟨fun q => L (Θ₀ (L.symm q)), fun q => L (Θi (L.symm q)),
        fun q => by simp [hl], fun q => by simp [hr]⟩
      contMDiff_toFun := (L.contDiff.comp (hΘ.comp L.symm.contDiff)).contMDiff
      contMDiff_invFun := (L.contDiff.comp (hΘi.comp L.symm.contDiff)).contMDiff }
  have hsupp : ∀ p ∉ L '' K, Θ p = p := fun p hp => by
    show L (Θ₀ (L.symm p)) = p
    rw [hKid _ fun h => hp ⟨_, h, L.apply_symm_apply p⟩, L.apply_symm_apply]
  have hF : ∀ t, ballFun ((Φ t).trans Θ) =
      sphereFun fun q => (fun t p => L.symm ((Φ t).symm (L p))) t (Θi (L.symm q)) := fun t =>
    funext fun q => by
      show sqNorm ((Φ t).symm (L (Θi (L.symm q)))) - 1 = _
      rw [sphereFun, ← hLn]
      simp
  have htan : ∀ t x, (∃ τ, IsTangency ((Φ t).trans Θ '' unitBall) x τ) ↔
      x.1 ∈ tangencies (sphereFun fun q =>
        (fun t p => L.symm ((Φ t).symm (L p))) t (Θi (L.symm q))) x.2 := fun t x => by
    rw [← hF]; exact exists_isTangency_iff _ x
  refine ⟨Θ, isPositive_of_compactSupport Θ (hK.image L.continuous) hsupp,
    ⟨_, hK.image L.continuous, hsupp⟩, hpairs.subset ?_, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rintro t ⟨ht, x, τ, y, υ, hx, hy, hxy, hne⟩
    exact ⟨ht, x.2, x.1, (htan t x).1 ⟨τ, hx⟩, y.1, hxy ▸ (htan t y).1 ⟨υ, hy⟩,
      fun e => hne (Prod.ext e hxy)⟩
  · exact (hfin t ht).subset fun x hx => (htan t x).1 hx
  · intro x τ y υ z ρ hx hy hz hxy hxz
    rcases (hlev t ht x.2).2.1 x.1 ((htan t x).1 ⟨τ, hx⟩) y.1 (hxy ▸ (htan t y).1 ⟨υ, hy⟩) z.1
      (hxz ▸ (htan t z).1 ⟨ρ, hz⟩) with e | e | e
    exacts [.inl (Prod.ext e hxy), .inr (.inl (Prod.ext e hxz)),
      .inr (.inr (Prod.ext e (hxy.symm.trans hxz)))]
  · intro x τ y υ hx hy hxy hne w hw hH
    rw [hF] at hw hH
    exact (hlev t ht x.2).2.2.2 x.1 ((htan t x).1 ⟨τ, hx⟩) y.1 (hxy ▸ (htan t y).1 ⟨υ, hy⟩)
      (fun e => hne (Prod.ext e hxy)) w hw hH

/-- **Finitely many levels separate finitely many tangencies.** The levels are regular, they
separate tangencies at different heights and lie both below and above every tangency. -/
theorem exists_separating_levels {B : Set (ℂ × ℝ)} (hfin : {x | ∃ τ, IsTangency B x τ}.Finite) :
    ∃ A : Finset ℝ, (∀ a ∈ A, IsRegularLevel B a) ∧
      (∀ x τ y υ, IsTangency B x τ → IsTangency B y υ → x.2 < y.2 →
        ∃ a ∈ A, x.2 < a ∧ a < y.2) ∧
      ∀ x τ, IsTangency B x τ → (∃ a ∈ A, a < x.2) ∧ ∃ a ∈ A, x.2 < a := by
  classical
  set V := (hfin.image Prod.snd).toFinset
  have hV : ∀ x τ, IsTangency B x τ → x.2 ∈ V := fun x τ h => by
    simp only [V, Set.Finite.mem_toFinset]
    exact ⟨x, ⟨τ, h⟩, rfl⟩
  have hgap : ∀ p : ℝ × ℝ, ∃ c, c ∉ V ∧ (p.1 < p.2 → p.1 < c ∧ c < p.2) := fun p => by
    by_cases hp : p.1 < p.2
    · obtain ⟨c, hc⟩ := ((Ioo_infinite hp).sdiff V.finite_toSet).nonempty
      exact ⟨c, hc.2, fun _ => hc.1⟩
    · obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset V
      exact ⟨c, hc, fun h => absurd h hp⟩
  choose g hg hg' using hgap
  let P : Finset (ℝ × ℝ) := V ×ˢ V ∪ V.image (fun v => (v - 1, v)) ∪ V.image fun v => (v, v + 1)
  have hP : ∀ p ∈ P, g p ∈ P.image g := fun p hp => Finset.mem_image_of_mem g hp
  refine ⟨P.image g, fun a ha x τ hx hxa => ?_, fun x τ y υ hx hy hxy => ?_, fun x τ hx => ⟨?_, ?_⟩⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ha
    exact hg p (hxa ▸ hV x τ hx)
  · exact ⟨_, hP (x.2, y.2) (by simp [P, hV x τ hx, hV y υ hy]), hg' (x.2, y.2) hxy⟩
  · exact ⟨_, hP (x.2 - 1, x.2) (by simp [P, hV x τ hx]), (hg' (x.2 - 1, x.2) (by simp)).2⟩
  · exact ⟨_, hP (x.2, x.2 + 1) (by simp [P, hV x τ hx]), (hg' (x.2, x.2 + 1) (by simp)).1⟩

/-- Valid levels exist if no two tangencies of opposite signs share a height. -/
theorem exists_isValid_of_finite {B : Set (ℂ × ℝ)} (hfin : {x | ∃ τ, IsTangency B x τ}.Finite)
    (hsign : ∀ x τ y υ, IsTangency B x τ → IsTangency B y υ → x.2 = y.2 → 0 < τ * υ) :
    ∃ A : Finset ℝ, IsValid A B := by
  obtain ⟨A, hreg, hsep, -⟩ := exists_separating_levels hfin
  refine ⟨A, isValid_of_separated hreg fun x τ y υ hx hy hneg => ?_⟩
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · obtain ⟨a, ha, h1, h2⟩ := hsep x τ y υ hx hy h
    exact ⟨a, ha, mem_uIcc_of_le h1.le h2.le⟩
  · exact absurd (hsign x τ y υ hx hy h) hneg.not_gt
  · obtain ⟨a, ha, h1, h2⟩ := hsep y υ x τ hy hx h
    exact ⟨a, ha, mem_uIcc_of_ge h1.le h2.le⟩

end HandleCalculus.Gamma4

end
