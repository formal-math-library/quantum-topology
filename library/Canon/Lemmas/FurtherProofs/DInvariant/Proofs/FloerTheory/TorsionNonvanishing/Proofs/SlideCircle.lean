import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.CutPlane
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ExchangeModel
import Canon.Lemmas.Manifold3.PantsDegree

/-!
# A slide of one attaching circle over another, in homology

In the plane of a surface cut along a system let the round circle of radius `3` enclose one side
of `b m` and one side of `b o` and nothing else, not the basepoint either.  It is the result of a
handleslide of `b m` over `b o`, and its winding functional is the sum of those of the two sides.
As the two sides of `b o` run round their punctures in opposite senses, either relative sign can
be had.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.CutPlane.degree_comp_end`: the winding
  functional of a small loop about a puncture.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_slide`: the slide with either
  sign. -/

open Set Function Filter Topology Metric

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open FloerAnalysis HeegaardFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g N : ℕ}

/-- A parametrisation of the image of an injective loop has up to one sign its winding
functional. -/
theorem exists_sign_degree_comp {γ δ : C(Circle, S)} (hγ : Injective γ) (hδ : Injective δ)
    (h : range δ = range γ) : ∃ s : ℤ, s * s = 1 ∧ ∀ u : C(S, Circle),
      Circle.degree (u.comp δ) = s * Circle.degree (u.comp γ) := by
  have hk : ∀ z, ∃ w, γ w = δ z := fun z => h.subset (mem_range_self z)
  choose k hk using hk
  have hkc : Continuous k := by
    rw [(γ.continuous.isClosedEmbedding hγ).isInducing.continuous_iff,
      show γ ∘ k = δ from funext hk]
    exact δ.continuous
  have hki : Injective k := fun a b e => hδ (by rw [← hk a, ← hk b, e])
  let K : C(Circle, Circle) := ⟨k, hkc⟩
  refine ⟨Circle.degree K, ?_, fun u => ?_⟩
  · rcases Circle.degree_eq_one_or_neg_one_of_injective K hki with h | h <;> simp [h]
  · rw [show u.comp δ = (u.comp γ).comp K from ContinuousMap.ext fun z => congrArg u (hk z).symm,
      Circle.degree_comp, mul_comm]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A periodic continuous family of curves descends to a continuous family of loops. -/
theorem continuous_descent_family {A : Type*} [TopologicalSpace A] {e : A × ℝ → S}
    (he : Continuous e) (hper : ∀ a, Periodic (fun θ => e (a, θ)) (2 * π)) :
    Continuous fun p : A × Circle => e (p.1, Complex.arg p.2) := by
  have hq : IsOpenQuotientMap (Prod.map (id : A → A) (Circle.exp : ℝ → Circle)) :=
    IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  refine hq.isQuotientMap.continuous_iff.2 (he.congr fun p => ?_)
  exact (Manifold.circleDescent_exp (hper p.1) p.2).symm

/-- The core of a band as a loop. -/
def CutPlane.core {γ : Fin g → Circle → S} {E : Fin g × Bool ≃ Option (Fin N)}
    (M : CutPlane γ E) (i : Fin g) : C(Circle, S) :=
  ⟨fun u => M.band i (Complex.arg u, 0), (continuous_descent_family (A := Unit)
    (e := fun p => M.band i (p.2, 0))
    ((M.continuous_band i).comp (continuous_snd.prodMk continuous_const))
    (fun _ => M.periodic_band i 0)).comp
      (Continuous.prodMk (continuous_const (y := ())) continuous_id)⟩

namespace CutPlane

variable {γ : Fin g → Circle → S} {E : Fin g × Bool ≃ Option (Fin N)} (M : CutPlane γ E)

omit [RiemannSurface S] in
/-- The core runs once along its circle. -/
theorem injective_core_loop (i : Fin g) : Injective (M.core i) := by
  intro u v h
  obtain ⟨m, hm⟩ := M.injective_core i _ _ h
  rw [← Circle.exp_arg u, ← Circle.exp_arg v, hm, Circle.exp_add, Circle.exp_int_mul_two_pi,
    mul_one]

omit [RiemannSurface S] in
/-- The core is its circle. -/
theorem range_core_loop (i : Fin g) : range (M.core i) = range (γ i) := by
  rw [← M.range_core i]
  exact Manifold.range_circleDescent (M.periodic_band i 0)

omit [RiemannSurface S] in
/-- A small loop about a puncture has the winding functional of the core of its side, with the
sign of the side. -/
theorem degree_comp_end {k : Fin g × Bool} {l : Fin N} (hk : E k = some l) {r : ℝ} (hr : 0 < r)
    (hr' : r < M.radius) {A : C(Circle, S)}
    (hA : ∀ z : Circle, A z = M.toFun (((l : ℕ) : ℂ) + r * (z : ℂ))) (u : C(S, Circle)) :
    Circle.degree (u.comp A) = (M.sign k : ℤ) * Circle.degree (u.comp (M.core k.1)) := by
  set sg : ℤ := (M.sign k : ℤ)
  let W : C(Circle, Circle) := ⟨fun z => z ^ sg, continuous_zpow sg⟩
  have hH : Continuous fun p : unitInterval × Circle =>
      u (M.band k.1 (Complex.arg p.2, (p.1 : ℝ) * (sideSign k.2 * r))) :=
    u.continuous.comp (continuous_descent_family
      (e := fun p : unitInterval × ℝ => M.band k.1 (p.2, (p.1 : ℝ) * (sideSign k.2 * r)))
      ((M.continuous_band _).comp (continuous_snd.prodMk
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
      fun a θ => M.periodic_band k.1 ((a : ℝ) * (sideSign k.2 * r)) θ)
  have hcomp : (u.comp A).comp W = ⟨fun z => u (M.band k.1 (Complex.arg z, sideSign k.2 * r)),
      by simpa [comp_def] using
      hH.comp (Continuous.prodMk (continuous_const (y := (1 : unitInterval))) continuous_id)⟩ := by
    refine ContinuousMap.ext fun z => congrArg u ?_
    change A (z ^ sg) = _
    rw [hA]
    conv_lhs => rw [← Circle.exp_arg z, ← Circle.exp_intCast_mul, Circle.coe_exp]
    exact M.toFun_end k l hk (Complex.arg z) r hr hr'
  have hhom : ContinuousMap.Homotopic (u.comp (M.core k.1)) ((u.comp A).comp W) := by
    rw [hcomp]
    exact ⟨⟨⟨_, hH⟩, fun z => by simp [core], fun z => by simp⟩⟩
  have h := Circle.degree_eq_of_homotopic hhom
  rw [Circle.degree_comp, Circle.degree_zpow] at h
  rcases Int.units_eq_one_or (M.sign k) with hs | hs <;>
    simp only [sg, hs, Units.val_one, Units.val_neg] at h ⊢ <;> linarith

end CutPlane

/-- The two sides of the slid circle and one of the circle it slides over are put at `0`,
infinity and `1`, and the other side of the latter at a further puncture. -/
theorem exists_arrangement {m o : Fin g} (hmo : m ≠ o) :
    ∃ (E : Fin g × Bool ≃ Option (Fin (2 * g - 1))) (l₀ : Fin (2 * g - 1))
      (l : Bool → Fin (2 * g - 1)),
      E (m, true) = some l₀ ∧ E (m, false) = none ∧ ∀ b, E (o, b) = some (l b) := by
  have hg : 0 < g := m.pos
  obtain ⟨E₀⟩ : Nonempty (Fin g × Bool ≃ Option (Fin (2 * g - 1))) :=
    ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  let E := E₀.trans (Equiv.swap (E₀ (m, false)) none)
  have hnone : E (m, false) = none := by simp [E]
  have hne : ∀ k, k ≠ (m, false) → ∃ l, E k = some l := fun k hk =>
    Option.ne_none_iff_exists'.1 fun h => hk (E.injective (h.trans hnone.symm))
  obtain ⟨l₀, hl₀⟩ := hne (m, true) (by simp)
  choose l hl using fun b => hne (o, b) (by simp [hmo.symm])
  exact ⟨E, l₀, l, hl₀, hnone, hl⟩

/-- A motion of the plane with compact support that carries, by translations, two punctures to
`0` and `1` and the other given points beyond the radius `3`. -/
theorem exists_planeMotion {N : ℕ} {l₀ l₁ : Fin N} (hne : l₀ ≠ l₁) {z₀ : ℂ}
    (hz₀ : z₀ ∉ range fun l : Fin N => ((l : ℕ) : ℂ)) :
    ∃ (Φ Ψ : ℂ → ℂ) (R η : ℝ), ContDiff ℝ ∞ Ψ ∧ (∀ w, Injective (fderiv ℝ Ψ w)) ∧
      (∀ w, Φ (Ψ w) = w) ∧ (∀ w, Ψ (Φ w) = w) ∧ 0 < η ∧
      (∀ v, ‖v‖ < η → Ψ v = ((l₀ : ℕ) : ℂ) + v ∧ Ψ (1 + v) = ((l₁ : ℕ) : ℂ) + v) ∧
      (∀ w, R < ‖w‖ → Ψ w = w) ∧
      (∀ l : Fin N, l ≠ l₀ → l ≠ l₁ → 3 < ‖Φ ((l : ℕ) : ℂ)‖) ∧ 3 < ‖Φ z₀‖ := by
  classical
  let p : Option (Fin N) → ℂ := fun o => o.elim z₀ fun l => ((l : ℕ) : ℂ)
  let a : Option (Fin N) → ℂ := fun o => o.elim (((5 + N : ℕ) : ℂ)) fun l =>
    if l = l₀ then 0 else if l = l₁ then 1 else ((5 + (l : ℕ) : ℕ) : ℂ)
  have hp : Injective p := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact absurd ⟨y, h.symm⟩ hz₀
    · exact absurd ⟨x, h⟩ hz₀
    · exact congrArg some (Fin.ext (Nat.cast_injective (R := ℂ) h))
  let a' : Option (Fin N) → ℕ := fun o => o.elim (5 + N) fun l =>
    if l = l₀ then 0 else if l = l₁ then 1 else 5 + (l : ℕ)
  have haa : ∀ x, a x = ((a' x : ℕ) : ℂ) := by
    rintro (_ | x)
    · rfl
    · simp only [a, a', Option.elim_some]
      split_ifs <;> simp
  have ha : Injective a := fun x y h => by
    rw [haa, haa] at h
    have h' : a' x = a' y := Nat.cast_injective (R := ℂ) h
    rcases x with _ | x <;> rcases y with _ | y <;>
      simp only [a', Option.elim_none, Option.elim_some] at h'
    · rfl
    · have := y.2
      split_ifs at h' <;> omega
    · have := x.2
      split_ifs at h' <;> omega
    · congr 1
      split_ifs at h' <;> (apply Fin.ext; omega)
  obtain ⟨Θ, hΘ, hΘe⟩ := MOV.exists_supportedFamily_translationGerms isOpen_univ isPreconnected_univ
    (ψ := fun x v => p x + v) (a := a)
    (fun x => Eventually.of_forall fun v => (contDiff_const.add contDiff_id).contDiffAt)
    (fun x => by
      have : fderiv ℝ (fun v : ℂ => p x + v) 0 = ContinuousLinearMap.id ℝ ℂ :=
        ((hasFDerivAt_id (0 : ℂ)).const_add _).fderiv
      rw [this]
      simp [ContinuousLinearMap.det])
    (by simpa using hp) ha (fun _ => mem_univ _) (fun _ => mem_univ _)
  obtain ⟨hΘd, -, ⟨Θ', hΘ'd, hinv⟩, K, hK, -, hfix⟩ := hΘ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hΨd : ContDiff ℝ ∞ (Θ' 1) := hΘ'd.comp (contDiff_const.prodMk contDiff_id)
  have hΦd : ContDiff ℝ ∞ (Θ 1) := hΘd.comp (contDiff_const.prodMk contDiff_id)
  have hgerm : ∀ x, ∀ᶠ v in 𝓝 (0 : ℂ), Θ' 1 (a x + v) = p x + v := fun x =>
    (hΘe x).mono fun v hv => by rw [← hv, (hinv 1 _).1]
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 ((hgerm (some l₀)).and (hgerm (some l₁)))
  refine ⟨Θ 1, Θ' 1, R, η, hΨd, fun w => ?_, fun w => (hinv 1 w).2, fun w => (hinv 1 w).1, hη,
    fun v hv => ?_, fun w hw => ?_, fun l h₀ h₁ => ?_, ?_⟩
  · have h : Θ 1 ∘ Θ' 1 = id := funext fun x => (hinv 1 x).2
    have h' := congrArg (fderiv ℝ · w) h
    simp only [fderiv_id] at h'
    rw [fderiv_comp w (hΦd.differentiable (by simp) _) (hΨd.differentiable (by simp) _)] at h'
    intro u v huv
    exact (DFunLike.congr_fun h' u).symm.trans
      ((congrArg (fderiv ℝ (Θ 1) (Θ' 1 w)) huv).trans (DFunLike.congr_fun h' v))
  · obtain ⟨e₀, e₁⟩ := hball (y := v) (by simpa using hv)
    exact ⟨by simpa [a, p] using e₀, by simpa [a, p, hne.symm] using e₁⟩
  · have hwK : w ∉ K := fun h => absurd (mem_closedBall_zero_iff.1 (hR h)) (not_le.2 hw)
    have h1 := (hinv 1 w).1
    rwa [hfix 1 w hwK] at h1
  · have h := (hΘe (some l)).self_of_nhds
    simp only [add_zero, p, a, Option.elim_some, if_neg h₀, if_neg h₁] at h
    rw [h, Complex.norm_natCast]
    exact_mod_cast (by omega : 3 < 5 + (l : ℕ))
  · have h := (hΘe none).self_of_nhds
    simp only [add_zero, p, a, Option.elim_none] at h
    rw [h, Complex.norm_natCast]
    exact_mod_cast (by omega : 3 < 5 + N)

/-- A circle about the puncture of one side of `b m` and that of one side of `b o`. -/
theorem exists_slideCircle [CompactSpace S] {b : Fin g → Circle → S} {z : S}
    (hb : IsAttachingFamily b z) {m o : Fin g} (hmo : m ≠ o)
    {E : Fin g × Bool ≃ Option (Fin N)} (M : CutPlane b E) {k : Bool} {l₀ l₁ : Fin N}
    (hl₀ : E (m, true) = some l₀) (hinf : E (m, false) = none) (hl₁ : E (o, k) = some l₁) :
    ∃ (c : Circle → S) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      IsAttachingFamily (update b m c) z ∧ MOV.IsSystemStep {z} b (update b m c) ∧
      ∀ u : C(S, Circle), Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) =
        (M.sign (m, true) : ℤ) * Circle.degree (u.comp (M.core m)) +
          (M.sign (o, k) : ℤ) * Circle.degree (u.comp (M.core o)) := by
  classical
  set P : Set ℂ := range fun l : Fin N => ((l : ℕ) : ℂ) with hPdef
  have hzc : z ∈ (⋃ i, range (b i))ᶜ := hb.2.2.2
  obtain ⟨z₀, hz₀, hfz₀⟩ := M.image_compl.symm.subset hzc
  have hl : l₀ ≠ l₁ := fun h => by
    have := E.injective (hl₀.trans ((congrArg some h).trans hl₁.symm))
    exact hmo (congrArg Prod.fst this)
  obtain ⟨Φ, Ψ, R, η, hΨd, hΨi, hΦΨ, hΨΦ, hη, hgerm, hfix, hfar, hfar₀⟩ :=
    exists_planeMotion hl hz₀
  set f' : ℂ → S := M.toFun ∘ Ψ with hf'def
  set V : Set ℂ := Ψ ⁻¹' Pᶜ with hVdef
  have hPf : P.Finite := finite_range _
  have hV : IsOpen V := hPf.isClosed.isOpen_compl.preimage hΨd.continuous
  have hPat : ∀ z, Ψ z ∈ P → z = 0 ∨ z = 1 ∨ 3 < ‖z‖ := by
    rintro z ⟨l, hlz⟩
    have hz : z = Φ ((l : ℕ) : ℂ) := by rw [← hΦΨ z, ← hlz]
    by_cases h0 : l = l₀
    · refine Or.inl ?_
      rw [hz, h0, show ((l₀ : ℕ) : ℂ) = Ψ 0 by simpa using ((hgerm 0 (by simpa using hη)).1).symm,
        hΦΨ]
    by_cases h1 : l = l₁
    · refine Or.inr (Or.inl ?_)
      rw [hz, h1, show ((l₁ : ℕ) : ℂ) = Ψ 1 by simpa using ((hgerm 0 (by simpa using hη)).2).symm,
        hΦΨ]
    exact Or.inr (Or.inr (hz ▸ hfar l h0 h1))
  have hroundV : roundPants 0 0 ⊆ V := fun x hx hxP => by
    rcases hPat x hxP with h | h | h
    · rw [h] at hx; simp [roundPants] at hx
    · rw [h] at hx; simp [roundPants] at hx
    · linarith [hx.1]
  have hsph : ∀ x : ℂ, ‖x‖ = 3 → x ∈ roundPants 0 0 := fun x hx =>
    ⟨hx.le, by rw [hx]; norm_num, by
      have := norm_sub_norm_le x 1
      rw [hx, norm_one] at this
      linarith⟩
  have hf'd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f' V :=
    M.contMDiffOn.comp hΨd.contMDiff.contMDiffOn fun _ h => h
  have hf'i : ∀ x ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' x) := fun x hx =>
    injective_mfderiv_comp_plane hΨd.contDiffAt (hΨi x)
      (M.contMDiffOn.contMDiffAt (hPf.isClosed.isOpen_compl.mem_nhds hx))
      (M.injective_mfderiv _ hx)
  have hf'inj : InjOn f' V := fun x hx y hy h => by
    rw [← hΦΨ x, ← hΦΨ y, M.injOn hx hy h]
  have himg : f' '' V = (⋃ i, range (b i))ᶜ := by
    rw [← M.image_compl, hf'def, image_comp]
    exact congrArg (M.toFun '' ·) (image_preimage_eq _ fun w => ⟨Φ w, hΨΦ w⟩)
  have hfz : ∀ x ∈ V, ‖x‖ ≤ 3 → f' x ≠ z := fun x hx h3 h => by
    have h1 : Ψ x = z₀ := M.injOn hx hz₀ (h.trans hfz₀.symm)
    rw [← h1, hΦΨ] at hfar₀
    linarith
  -- the ends
  have hends : ∀ (w : ℂ) (l : Fin N) (k' : Fin g × Bool), E k' = some l →
      (∀ v, ‖v‖ < η → Ψ (w + v) = ((l : ℕ) : ℂ) + v) →
      ∃ A ε, IsSmoothEnd 𝓘(ℝ, ℂ) f' w 0 A ε ∧ A '' sphere 0 1 = range (b k'.1) := by
    intro w l k' hk' hw
    obtain ⟨A, hA, hAr⟩ := M.exists_isSmoothEnd k' l hk'
    have hsub : unitAnnulus (min M.radius η) ⊆ unitAnnulus M.radius := fun ζ hζ =>
      lt_of_lt_of_le (show |‖ζ‖ - 1| < _ from hζ) (min_le_left _ _)
    refine ⟨A, min M.radius η, ⟨lt_min hA.pos hη, (min_le_left _ _).trans hA.le_one,
      hA.contMDiffOn.mono hsub, fun ζ hζ => hA.injective_mfderiv ζ (hsub hζ), hA.injOn,
      fun ζ hζ h1 => ?_⟩, hAr⟩
    rw [hA.eq ζ (hsub hζ) h1, hf'def, comp_apply, hw]
    rw [radialMap, norm_smul, Real.norm_of_nonneg (by positivity), add_zero,
      div_mul_cancel₀ _ (by linarith : ‖ζ‖ ≠ 0)]
    exact lt_of_lt_of_le ((le_abs_self _).trans_lt (show |‖ζ‖ - 1| < _ from hζ)) (min_le_right _ _)
  obtain ⟨A₀, ε₀, hA₀, hA₀r⟩ := hends 0 l₀ (m, true) hl₀ fun v hv => by
    rw [zero_add]; exact (hgerm v hv).1
  obtain ⟨A₁, ε₁, hA₁, hA₁r⟩ := hends 1 l₁ (o, k) hl₁ fun v hv => (hgerm v hv).2
  have hoff : ∀ i, Disjoint (range (b i)) (f' '' roundPants 0 0) := fun i =>
    disjoint_left.2 fun x hx hx' =>
      himg.subset (image_mono hroundV hx') (mem_iUnion.2 ⟨i, hx⟩)
  have hdisj : Pairwise fun i l => Disjoint (range (b i)) (range (b l)) := hb.2.1
  obtain ⟨U, Q, hU, hKU, hQi, hQc, hQ', h3, h0, h1, hQr⟩ := exists_planePants hV le_rfl
    (by norm_num) le_rfl (by norm_num) hroundV hf'd hf'i (hf'inj.mono hroundV) hA₀ hA₁
    (by rw [hA₀r]; exact hoff m) (by rw [hA₁r]; exact hoff o)
    (by rw [hA₀r, hA₁r]; exact hdisj hmo)
  -- the circle
  set c : Circle → S := fun u => f' ((3 : ℝ) * (u : ℂ)) with hcdef
  have hnorm3 : ∀ u : Circle, ‖((3 : ℝ) : ℂ) * (u : ℂ)‖ = 3 := fun u => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]; norm_num
  have hcV : ∀ u : Circle, ((3 : ℝ) : ℂ) * (u : ℂ) ∈ V := fun u => hroundV (hsph _ (hnorm3 u))
  have hrange : range c = f' '' sphere 0 3 := range_comp_mul_circle f' (by norm_num)
  have hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
    set L : ℝ → ℂ := fun θ => ((3 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hL
    have hLd : ∀ θ : ℝ,
        HasDerivAt L (((3 : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ :=
      fun θ => ((((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp).const_mul
        ((3 : ℝ) : ℂ)).congr_deriv (by simp)
    have hLs : ContDiff ℝ ∞ L :=
      contDiff_const.mul (((Complex.ofRealCLM.contDiff).mul contDiff_const).cexp)
    have hLV : ∀ θ, L θ ∈ V := fun θ => hroundV (hsph _ (by simp [L]))
    have hLexp : ∀ θ, f' (L θ) = c (Circle.exp θ) := fun θ => by simp [c, L, Circle.coe_exp]
    have hγs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (f' ∘ L) := fun θ =>
      (hf'd.contMDiffAt (hV.mem_nhds (hLV θ))).comp θ hLs.contMDiff.contMDiffAt
    have hper : Periodic (f' ∘ L) (2 * π) := fun θ => by
      simp only [comp_apply, hLexp, Circle.exp_add, Circle.exp_two_pi, mul_one]
    have hd : ∀ θ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (f' ∘ L) θ ≠ 0 := fun θ hz => by
      rw [mfderiv_comp θ ((hf'd.contMDiffAt (hV.mem_nhds (hLV θ))).mdifferentiableAt (by simp))
        (hLs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hz
      have h := DFunLike.congr_fun hz (1 : ℝ)
      have h' := hf'i _ (hLV θ) (h.trans (map_zero _).symm)
      have h'' : (fderiv ℝ L θ) (1 : ℝ) = 0 := h'
      rw [fderiv_apply_one_eq_deriv, (hLd θ).deriv] at h''
      simp at h''
    have heq : c = Manifold.circleDescent (f' ∘ L) := funext fun u => by
      rw [Manifold.circleDescent, comp_apply, hLexp, Circle.exp_arg]
    rw [heq]
    refine Manifold.isSmoothEmbedding_circleDescent (by simp) hγs hper hd fun s t h => ?_
    have h' := hf'inj (hLV s) (hLV t) h
    have h'' : Circle.exp s = Circle.exp t := Circle.ext
      (mul_left_cancel₀ (by norm_num : ((3 : ℝ) : ℂ) ≠ 0) (by simpa [L, Circle.coe_exp] using h'))
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h''
    exact ⟨n, by linarith⟩
  have hnew : ∀ l, range (update b m c l) = if l = m then f' '' sphere 0 3 else range (b l) := by
    intro l
    rcases eq_or_ne l m with rfl | hl'
    · rw [update_self, if_pos rfl, hrange]
    · rw [update_of_ne hl', if_neg hl']
  have hcoff : ∀ i, Disjoint (range (b i)) (range c) := fun i => by
    rw [hrange]
    exact (hoff i).mono_right (image_mono fun x hx => hsph x (mem_sphere_zero_iff_norm.1 hx))
  have hcz : z ∉ range c := by
    rintro ⟨u, hu⟩
    exact hfz _ (hcV u) (hnorm3 u).le hu
  -- the complement of the new circles is connected
  set P' : Set ℂ := Ψ ⁻¹' P with hP'def
  have hP'f : P'.Finite := hPf.preimage (LeftInverse.injective hΦΨ).injOn
  have hinner : IsPreconnected (f' '' (ball 0 3 \ P')) :=
    (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
        Complex.finrank_real_complex.symm)) isOpen_ball (convex_ball _ _).isPreconnected
      (fun x _ => BoundarylessManifold.isInteriorPoint) hP'f).image _
      (hf'd.continuousOn.mono fun x hx => hx.2)
  have houter : IsPreconnected (f' '' ((closedBall 0 3)ᶜ \ P')) :=
    (MOV.isPreconnected_compl_closedBall_diff (by norm_num) hP'f).image _
      (hf'd.continuousOn.mono fun x hx => hx.2)
  have hclos : range (b m) ⊆ closure (f' '' (ball 0 3 \ P')) ∧
      range (b m) ⊆ closure (f' '' ((closedBall 0 3)ᶜ \ P')) := by
    have hP0 : ∀ v : ℂ, ‖v‖ < η → v ≠ 0 → ‖v‖ < 1 → v ∉ P' := fun v hv h0 h1' hvP => by
      rcases hPat v hvP with h | h | h
      · exact h0 h
      · rw [h, norm_one] at h1'; exact lt_irrefl _ h1'
      · linarith
    constructor <;> intro x hx <;> rw [← M.range_core m] at hx <;> obtain ⟨θ, rfl⟩ := hx
    · have ht : Tendsto (fun r : ℝ => M.band m (θ, sideSign true * r)) (𝓝[>] 0)
          (𝓝 (M.band m (θ, 0))) := by
        have := ((M.continuous_band m).comp
          (continuous_const.prodMk (continuous_const.mul continuous_id)) :
            Continuous fun r : ℝ => M.band m (θ, sideSign true * r)).tendsto 0
        simpa [comp_def] using this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (min M.radius η) 1 from
        lt_min (lt_min M.radius_pos hη) one_pos)] with r hr
      obtain ⟨hr0, hr1⟩ := hr
      set v : ℂ := r * Complex.exp ((((M.sign (m, true) : ℤ) : ℝ) * θ : ℝ) * Complex.I)
      have hv : ‖v‖ = r := by
        simp only [v]
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg hr0.le]
      have hvη : ‖v‖ < η := by
        rw [hv]; exact hr1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hv1 : ‖v‖ < 1 := by rw [hv]; exact hr1.trans_le (min_le_right _ _)
      refine ⟨v, ⟨mem_ball_zero_iff.2 (by linarith), hP0 v hvη
        (norm_pos_iff.1 (hv.symm ▸ hr0)) hv1⟩, ?_⟩
      rw [hf'def, comp_apply, (hgerm v hvη).1]
      exact M.toFun_end (m, true) l₀ hl₀ θ r hr0
        (hr1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    · have ht : Tendsto (fun r : ℝ => M.band m (θ, sideSign false * r)) (𝓝[>] 0)
          (𝓝 (M.band m (θ, 0))) := by
        have := ((M.continuous_band m).comp
          (continuous_const.prodMk (continuous_const.mul continuous_id)) :
            Continuous fun r : ℝ => M.band m (θ, sideSign false * r)).tendsto 0
        simpa [comp_def] using this.mono_left nhdsWithin_le_nhds
      obtain ⟨R', hR'⟩ : ∃ R', ∀ x ∈ P', ‖x‖ ≤ R' := by
        obtain ⟨R', hR'⟩ := hP'f.isCompact.isBounded.subset_closedBall (0 : ℂ)
        exact ⟨R', fun x hx => mem_closedBall_zero_iff.1 (hR' hx)⟩
      set B : ℝ := max (max R R') 3 + 1
      have hB : 0 < B := by
        have : (3 : ℝ) ≤ max (max R R') 3 := le_max_right _ _
        positivity
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min M.radius B⁻¹ from
        lt_min M.radius_pos (inv_pos.2 hB))] with r hr
      obtain ⟨hr0, hr1⟩ := hr
      obtain ⟨x, hx, hfx⟩ := M.exists_toFun_infty (m, false) hinf θ r hr0
        (hr1.trans_le (min_le_left _ _))
      have hxB : B < ‖x‖ := by
        rw [hx, lt_inv_comm₀ hB hr0]; exact hr1.trans_le (min_le_right _ _)
      have h3' : max (max R R') 3 < ‖x‖ := lt_trans (lt_add_one _) hxB
      refine ⟨x, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
      · have := mem_closedBall_zero_iff.1 h
        linarith [le_max_right (max R R') 3]
      · linarith [hR' x h, le_max_left (max R R') 3, le_max_right R R']
      · rw [hf'def, comp_apply, hfix x (((le_max_left R R').trans (le_max_left _ _)).trans_lt h3'),
          hfx]
  have hconn : IsPreconnected (Manifold3.circleSet (update b m c))ᶜ := by
    have hin := hinner.subset_closure subset_union_left
      (union_subset subset_closure hclos.1)
    have hout := houter.subset_closure subset_union_left
      (union_subset subset_closure hclos.2)
    obtain ⟨x, hx⟩ : (range (b m)).Nonempty := range_nonempty _
    have hu := hin.union x (Or.inr hx) (Or.inr hx) hout
    convert hu using 1
    ext x
    simp only [Manifold3.circleSet, mem_compl_iff, mem_iUnion, mem_union]
    constructor
    · intro hx
      by_cases hxb : x ∈ ⋃ i, range (b i)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hxb
        obtain rfl : i = m := by_contra fun hne => hx ⟨i, by rw [update_of_ne hne]; exact hi⟩
        exact Or.inl (Or.inr hi)
      · obtain ⟨w, hw, rfl⟩ := himg.symm.subset hxb
        rcases lt_trichotomy ‖w‖ 3 with h | h | h
        · exact Or.inl (Or.inl ⟨w, ⟨mem_ball_zero_iff.2 h, hw⟩, rfl⟩)
        · refine absurd ⟨m, ?_⟩ hx
          rw [update_self, hrange]
          exact ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩
        · exact Or.inr (Or.inl ⟨w, ⟨fun h' => by
            linarith [mem_closedBall_zero_iff.1 h'], hw⟩, rfl⟩)
    · rintro hx ⟨i, hi⟩
      rcases eq_or_ne i m with rfl | hne
      · rw [update_self] at hi
        rcases hx with (hx | hx) | (hx | hx)
        · obtain ⟨w, hw, rfl⟩ := hx
          rw [hrange] at hi
          obtain ⟨v, hv, hvw⟩ := hi
          have := hf'inj (hroundV (hsph v (mem_sphere_zero_iff_norm.1 hv))) hw.2 hvw
          rw [this] at hv
          exact (mem_ball_zero_iff.1 hw.1).ne (mem_sphere_zero_iff_norm.1 hv)
        · exact disjoint_left.1 (hcoff i) hx hi
        · obtain ⟨w, hw, rfl⟩ := hx
          rw [hrange] at hi
          obtain ⟨v, hv, hvw⟩ := hi
          have := hf'inj (hroundV (hsph v (mem_sphere_zero_iff_norm.1 hv))) hw.2 hvw
          rw [this] at hv
          exact hw.1 (mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 hv).le)
        · exact disjoint_left.1 (hcoff i) hx hi
      · rw [update_of_ne hne] at hi
        rcases hx with (hx | hx) | (hx | hx)
        · exact himg.subset (image_mono (fun w hw => hw.2) hx) (mem_iUnion.2 ⟨i, hi⟩)
        · exact disjoint_left.1 (hdisj hne) hi hx
        · exact himg.subset (image_mono (fun w hw => hw.2) hx) (mem_iUnion.2 ⟨i, hi⟩)
        · exact disjoint_left.1 (hdisj hne) hi hx
  have hpair : Pairwise fun i l => Disjoint (range (update b m c i)) (range (update b m c l)) := by
    intro i l hil
    rcases eq_or_ne i m with rfl | hi
    · rw [update_self, update_of_ne hil.symm]; exact (hcoff l).symm
    · rcases eq_or_ne l m with rfl | hl'
      · rw [update_self, update_of_ne hi]; exact hcoff i
      · rw [update_of_ne hi, update_of_ne hl']; exact hdisj hil
  have hsm : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (update b m c i) := fun i => by
    rcases eq_or_ne i m with rfl | hi
    · rw [update_self]; exact hc
    · rw [update_of_ne hi]; exact hb.1 i
  have hznew : z ∉ Manifold3.circleSet (update b m c) := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases eq_or_ne i m with rfl | hne
    · rw [update_self] at hi; exact hcz hi
    · rw [update_of_ne hne] at hi; exact hzc (mem_iUnion.2 ⟨i, hi⟩)
  have hsys : ∀ {e : Fin g → Circle → S}, IsAttachingFamily e z → MOV.IsSystem {z} e :=
    fun he => ⟨he.1, he.2.1, fun i => disjoint_singleton_right.2 fun hi =>
      he.2.2.2 (mem_iUnion.2 ⟨i, hi⟩), he.2.2.1⟩
  have hattach : IsAttachingFamily (update b m c) z := ⟨hsm, hpair, hconn, hznew⟩
  refine ⟨c, hc, hattach, ⟨hsys hb, hsys hattach, Or.inr ?_⟩, fun u => ?_⟩
  · refine ⟨Equiv.refl _, o, m, hmo.symm, fun l hl' => ?_, U, Q, hU, hKU, hQi, hQc, hQ', ?_, ?_, ?_⟩
    · rw [Equiv.refl_apply, update_of_ne hl']
    · refine disjoint_left.2 fun x hx hxz => ?_
      rw [mem_singleton_iff] at hxz
      rcases hQr hx with (⟨w, hw, rfl⟩ | hx) | hx
      · exact hfz w (hroundV hw) hw.1 hxz
      · rw [hA₀r] at hx; exact hzc (mem_iUnion.2 ⟨m, hxz ▸ hx⟩)
      · rw [hA₁r] at hx; exact hzc (mem_iUnion.2 ⟨o, hxz ▸ hx⟩)
    · intro l hlo hlm
      refine disjoint_left.2 fun x hx hxl => ?_
      rcases hQr hx with (hx | hx) | hx
      · exact disjoint_left.1 (hoff l) hxl hx
      · rw [hA₀r] at hx; exact disjoint_left.1 (hdisj hlm) hxl hx
      · rw [hA₁r] at hx; exact disjoint_left.1 (hdisj hlo) hxl hx
    · rw [h3, h0, h1, hA₀r, hA₁r, Equiv.refl_apply, update_self, hrange]
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
  · -- the pants
    have hdV : ∀ x : Manifold3.discWithHoles 2, (x : ℂ) ∈ V := fun x => hroundV (by
      obtain ⟨a, b', c'⟩ := mem_discWithHoles_two.1 x.2
      exact ⟨a, by linarith, by linarith⟩)
    let F : C(Manifold3.discWithHoles 2, Circle) := ⟨fun x => u (f' x),
      u.continuous.comp (hf'd.continuousOn.comp_continuous continuous_subtype_val hdV)⟩
    have hout : u.comp ⟨c, hc.isEmbedding.continuous⟩ = F.comp Manifold3.pantsOuter := rfl
    rw [hout, Manifold3.degree_comp_pantsOuter]
    obtain ⟨r, hr0, hr1⟩ := exists_between (show (0 : ℝ) < min (min M.radius η) (1 / 4) from
      lt_min (lt_min M.radius_pos hη) (by norm_num))
    have hrη : r < η := hr1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hrR : r < M.radius := hr1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hr4 : r < 1 / 4 := hr1.trans_le (min_le_right _ _)
    have key : ∀ (w : ℂ) (i : C(Circle, Manifold3.discWithHoles 2)) (l : Fin N)
        (k' : Fin g × Bool), (w = 0 ∨ w = 1) →
        (∀ z : Circle, (i z : ℂ) = w + ((1 / 4 : ℝ) : ℂ) * (z : ℂ)) → E k' = some l →
        (∀ v, ‖v‖ < η → Ψ (w + v) = ((l : ℕ) : ℂ) + v) →
        Circle.degree (F.comp i) =
          (M.sign k' : ℤ) * Circle.degree (u.comp (M.core k'.1)) := by
      intro w i l k' hw hi hk' hgw
      let ρ : unitInterval → ℝ := fun t => (1 - (t : ℝ)) / 4 + (t : ℝ) * r
      have hmem : ∀ p : unitInterval × Circle, w + ((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ) ∈ V := fun p => by
        have hρ : 0 < ρ p.1 ∧ ρ p.1 ≤ 1 / 4 := by
          have h0 := p.1.2.1
          have h1 := p.1.2.2
          constructor <;> simp only [ρ] <;> nlinarith
        have hn : ‖((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)‖ = ρ p.1 := by
          rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ.1.le]
        refine hroundV ⟨?_, ?_, ?_⟩ <;> rcases hw with rfl | rfl
        · rw [zero_add, hn]; linarith
        · linarith [norm_add_le (1 : ℂ) (((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)), norm_one (α := ℂ)]
        · rw [zero_add, hn]; exact hρ.1
        · have := norm_sub_norm_le (1 : ℂ) (-(((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)))
          rw [sub_neg_eq_add, norm_neg, norm_one] at this
          linarith
        · rw [zero_add]
          have := norm_sub_norm_le (1 : ℂ) (((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ))
          rw [norm_one, norm_sub_rev] at this
          linarith
        · rw [add_sub_cancel_left, hn]; exact hρ.1
      have hcont : Continuous fun p : unitInterval × Circle =>
          f' (w + ((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)) :=
        hf'd.continuousOn.comp_continuous (by fun_prop) hmem
      let A : C(Circle, S) := ⟨fun v => f' (w + ((r : ℝ) : ℂ) * (v : ℂ)), by
        simpa [ρ, comp_def] using
          hcont.comp (Continuous.prodMk (continuous_const (y := (1 : unitInterval))) continuous_id)⟩
      have hhom : ContinuousMap.Homotopic (F.comp i) (u.comp A) :=
        ⟨⟨⟨fun p => u (f' (w + ((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ))), u.continuous.comp hcont⟩,
          fun v => by simp [F, hi, ρ], fun v => by simp [A, ρ]⟩⟩
      rw [Circle.degree_eq_of_homotopic hhom]
      refine M.degree_comp_end hk' hr0 hrR (fun v => ?_) u
      simp only [A, ContinuousMap.coe_mk, hf'def, comp_apply]
      rw [hgw _ (by simpa [norm_mul, abs_of_pos hr0, Circle.norm_coe] using hrη)]
    rw [key 0 Manifold3.pantsInner₀ l₀ (m, true) (Or.inl rfl) (fun v => (zero_add _).symm) hl₀
        (fun v hv => by rw [zero_add]; exact (hgerm v hv).1),
      key 1 Manifold3.pantsInner₁ l₁ (o, k) (Or.inr rfl) (fun v => rfl) hl₁
        (fun v hv => (hgerm v hv).2)]

/-- **A slide with either sign.** -/
theorem exists_slide [CompactSpace S] (hS : _root_.Surface.IsOfType S g 0 0)
    {b : Fin g → Circle → S} {z : S} (hb : IsAttachingFamily b z) {m o : Fin g} (hmo : m ≠ o)
    {s : ℤ} (hs : s * s = 1) :
    ∃ (c : Circle → S) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (t : ℤ),
      t * t = 1 ∧ IsAttachingFamily (update b m c) z ∧
      MOV.IsSystemStep {z} b (update b m c) ∧
      ∀ u : C(S, Circle), Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) =
        t * (Circle.degree (u.comp ⟨b m, (hb.1 m).isEmbedding.continuous⟩) +
          s * Circle.degree (u.comp ⟨b o, (hb.1 o).isEmbedding.continuous⟩)) := by
  obtain ⟨E, l₀, l, hl₀, hinf, hl⟩ := exists_arrangement hmo
  have hsys : MOV.IsSystem {z} b := ⟨hb.1, hb.2.1, fun i => disjoint_singleton_right.2 fun hi =>
    hb.2.2.2 (mem_iUnion.2 ⟨i, hi⟩), hb.2.2.1⟩
  obtain ⟨M⟩ := exists_cutPlane hS hsys E
  have hτ : ∀ i, ∃ τ : ℤ, τ * τ = 1 ∧ ∀ u : C(S, Circle), Circle.degree (u.comp (M.core i)) =
      τ * Circle.degree (u.comp ⟨b i, (hb.1 i).isEmbedding.continuous⟩) := fun i =>
    exists_sign_degree_comp (hb.1 i).isEmbedding.injective (M.injective_core_loop i)
      (M.range_core_loop i)
  choose τ hτ₁ hτ using hτ
  set t : ℤ := (M.sign (m, true) : ℤ) * τ m with htdef
  have hu1 : ∀ x : ℤˣ, (x : ℤ) * (x : ℤ) = 1 := fun x => by
    rcases Int.units_eq_one_or x with h | h <;> simp [h]
  have ht : t * t = 1 := by
    calc t * t = ((M.sign (m, true) : ℤ) * (M.sign (m, true) : ℤ)) * (τ m * τ m) := by ring
      _ = 1 := by rw [hu1, hτ₁, mul_one]
  obtain ⟨k, hk⟩ : ∃ k, (M.sign (o, k) : ℤ) * τ o = t * s := by
    have hflip : (M.sign (o, false) : ℤ) = -(M.sign (o, true) : ℤ) := by
      rw [M.sign_false o _ _ (hl true) (hl false), Units.val_neg]
    have hX : ((M.sign (o, true) : ℤ) * τ o) * ((M.sign (o, true) : ℤ) * τ o) =
        (t * s) * (t * s) := by
      calc _ = ((M.sign (o, true) : ℤ) * (M.sign (o, true) : ℤ)) * (τ o * τ o) := by ring
        _ = (t * t) * (s * s) := by rw [hu1, hτ₁, ht, hs]
        _ = _ := by ring
    rcases mul_self_eq_mul_self_iff.1 hX with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, by rw [hflip, neg_mul, h, neg_neg]⟩
  obtain ⟨c, hc, hatt, hstep, hdeg⟩ := exists_slideCircle hb hmo M hl₀ hinf (hl k)
  refine ⟨c, hc, t, ht, hatt, hstep, fun u => ?_⟩
  rw [hdeg, hτ, hτ, ← mul_assoc, ← mul_assoc, hk, htdef]
  ring

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing
