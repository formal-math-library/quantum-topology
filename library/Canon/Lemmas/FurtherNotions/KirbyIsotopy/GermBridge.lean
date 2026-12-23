/-
Isotopic framed links have bands that are joined by families of band germs.
-/
import Canon.Lemmas.Skein.Fibred.JoinBands
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# From isotopies of framed links to families of band germs

An isotopy of framed links is a chain of smooth families of bands, and two consecutive families
need not fit together: where one ends and the next begins the same subset of the manifold is
parametrised in two ways.  This file joins the two parametrisations, up to a change of the
parameter of each core and a reflection of each band, by smooth families of band germs
(`FurtherNotions.KirbyIsotopy.exists_germs_reparam`).  The change of parameter can then be carried out
in the whole next family, so an isotopy of framed links becomes a chain of smooth families of band
germs in which each family begins where the one before ends
(`FurtherNotions.KirbyIsotopy.exists_germs_of_isotopicB`).  A function of band germs that is constant
in smooth families is therefore an invariant of framed links.
-/

open Set Filter Topology Skein Skein.Fibred

open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ}

/-! ### One band in the parameters of another -/

/-- The derivative of a map of the plane along the lines parallel to the first axis. -/
theorem hasDerivAt_fst_line {F : ℝ × ℝ → ℝ × ℝ} (hF : Differentiable ℝ F) (s t : ℝ) :
    HasDerivAt (fun x => F (x, t)) (fderiv ℝ F (s, t) (1, 0)) s :=
  (hF (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

/-- The derivative of a map of the plane along the lines parallel to the second axis. -/
theorem hasDerivAt_snd_line {F : ℝ × ℝ → ℝ × ℝ} (hF : Differentiable ℝ F) (s t : ℝ) :
    HasDerivAt (fun y => F (s, y)) (fderiv ℝ F (s, t) (0, 1)) t :=
  (hF (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

/-- A linear map of the plane which keeps the first axis is injective exactly when its two diagonal
entries do not vanish. -/
theorem injective_iff_of_snd_eq_zero {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} (h : (D (1, 0)).2 = 0) :
    Function.Injective D ↔ (D (1, 0)).1 ≠ 0 ∧ (D (0, 1)).2 ≠ 0 := by
  have hD : ∀ x y : ℝ, D (x, y) = x • D (1, 0) + y • D (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  constructor
  · intro hinj
    have h1 : (D (1, 0)).1 ≠ 0 := fun h1 => by
      have h2 : D (1, 0) = D 0 := by
        rw [map_zero]
        exact Prod.ext h1 h
      exact one_ne_zero (congrArg Prod.fst (hinj h2) : (1 : ℝ) = 0)
    refine ⟨h1, fun h2 => ?_⟩
    have h3 : D (-(D (0, 1)).1 / (D (1, 0)).1, 1) = D 0 := by
      rw [map_zero, hD]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        field_simp
        ring
      · simp [h, h2]
    exact one_ne_zero (congrArg Prod.snd (hinj h3) : (1 : ℝ) = 0)
  · rintro ⟨h1, h2⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    rw [hD] at hxy
    have h3 := congrArg Prod.snd hxy
    have h4 := congrArg Prod.fst hxy
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h, mul_zero, zero_add, Prod.snd_zero,
      mul_eq_zero, h2, or_false] at h3
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, h3, zero_mul, add_zero, Prod.fst_zero,
      mul_eq_zero, h1, or_false] at h4
    rw [h3, h4]
    rfl

section level

variable [IsManifold I ∞ M] [T2Space M] {b b' : Fin n → ℝ × ℝ → M} {ψ : Fin n → ℝ × ℝ → ℝ}
  {lam : Fin n → ℝ → ℝ}

/-- If the curves `s ↦ b i (s, ψ i (s, t))` are the circles of constant height `lam i t` of a
second band, then the first band, read at these curves, is the second one after a smooth change of
parameters of the whole plane. -/
theorem exists_lift_of_level (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hsub : ∀ i, band b i ⊆ band b' i) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (habs : ∀ i s t, |ψ i (s, t)| ≤ 1) (hder : ∀ i s t, 0 < fderiv ℝ (ψ i) (s, t) (0, 1))
    (hlam : ∀ i t, |lam i t| ≤ 1)
    (hlevel : ∀ i t, (range fun s => b i (s, ψ i (s, t))) = range fun s => b' i (s, lam i t))
    (i : Fin n) :
    ∃ A : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ A ∧ (∀ q, Function.Injective (fderiv ℝ A q)) ∧
      ∀ q, (A q).2 = lam i q.2 ∧ b' i (A q) = b i (q.1, ψ i q) := by
  have hloc := hb.exists_local_of_level hb' hsub hψ habs hder hlam hlevel i
  have hx : ∀ q : ℝ × ℝ, ∃ x, b' i (x, lam i q.2) = b i (q.1, ψ i q) := fun q => by
    have h1 : b i (q.1, ψ i (q.1, q.2)) ∈ range fun s => b' i (s, lam i q.2) := by
      rw [← hlevel i q.2]
      exact mem_range_self q.1
    exact h1
  choose x hx using hx
  -- two parameters of the same point at the same height differ by an integer
  have hint : ∀ (q : ℝ × ℝ) (y : ℝ), b' i (y, lam i q.2) = b i (q.1, ψ i q) →
      ((x q : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
    intro q y hy
    obtain ⟨-, -, k, hk⟩ := hb'.2.2.2.1 i i _ _ _ _ (hlam i q.2) (hlam i q.2)
      ((hx q).trans hy.symm)
    rw [hk]
    simp
  have hf : Continuous fun q : ℝ × ℝ => ((x q : ℝ) : AddCircle (1 : ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro q₀
    obtain ⟨F, hF, -, hFev⟩ := hloc q₀.1 q₀.2
    have h1 : ContinuousAt (fun q : ℝ × ℝ => (((F q).1 : ℝ) : AddCircle (1 : ℝ))) q₀ :=
      (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hF.continuousAt.fst
    refine h1.congr ?_
    filter_upwards [hFev] with q hq
    refine (hint q _ ?_).symm
    rw [← hq.2, ← hq.1]
  obtain ⟨G, ⟨-, hG⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨_, hf⟩ (0, 0) (x (0, 0)) rfl
  have hGx : ∀ q, ((G q : ℝ) : AddCircle (1 : ℝ)) = (x q : AddCircle (1 : ℝ)) := fun q =>
    congrFun hG q
  have hGint : ∀ (q : ℝ × ℝ) (y : ℝ), b' i (y, lam i q.2) = b i (q.1, ψ i q) →
      ∃ k : ℤ, G q = y + k := by
    intro q y hy
    have h1 : ((G q - y : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hGx, hint q y hy, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
    refine ⟨k, ?_⟩
    rw [zsmul_one] at hk
    linarith
  -- near each point the lift is the local change of parameters, moved by an integer
  have hlocal : ∀ q₀ : ℝ × ℝ, ∃ F : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ F q₀ ∧
      Function.Injective (fderiv ℝ F q₀) ∧ ∃ c : ℝ × ℝ,
        (fun q : ℝ × ℝ => (G q, lam i q.2)) =ᶠ[𝓝 q₀] fun q => F q + c := by
    intro q₀
    obtain ⟨F, hF, hFinj, hFev⟩ := hloc q₀.1 q₀.2
    have hFG : ∀ᶠ q in 𝓝 q₀, ∃ k : ℤ, G q = (F q).1 + k := by
      filter_upwards [hFev] with q hq
      refine hGint q _ ?_
      rw [← hq.2, ← hq.1]
    have hcont : ContinuousAt (fun q => G q - (F q).1) q₀ :=
      G.continuous.continuousAt.sub hF.continuousAt.fst
    have hnear : ∀ᶠ q in 𝓝 q₀, |(G q - (F q).1) - (G q₀ - (F q₀).1)| < 1 := by
      have h1 := hcont.eventually (Metric.ball_mem_nhds _ one_pos)
      filter_upwards [h1] with q hq
      rwa [Real.dist_eq] at hq
    refine ⟨F, hF, hFinj, (G q₀ - (F q₀).1, 0), ?_⟩
    obtain ⟨k₀, hk₀⟩ := hFG.self_of_nhds
    filter_upwards [hFG, hnear, hFev] with q ⟨k, hk⟩ hq hq2
    have h1 : |((k - k₀ : ℤ) : ℝ)| < 1 := by
      have h2 : (G q - (F q).1) - (G q₀ - (F q₀).1) = ((k - k₀ : ℤ) : ℝ) := by
        push_cast
        linarith
      rwa [h2] at hq
    have h3 : k = k₀ := by
      have h4 : |k - k₀| < 1 := by exact_mod_cast h1
      have h5 := Int.abs_lt_one_iff.1 h4
      omega
    refine Prod.ext ?_ ?_
    · change G q = (F q).1 + (G q₀ - (F q₀).1)
      rw [hk, hk₀, h3]
      ring
    · change lam i q.2 = (F q).2 + 0
      rw [add_zero, hq2.1]
  refine ⟨fun q => (G q, lam i q.2), contDiff_iff_contDiffAt.2 fun q₀ => ?_, fun q₀ => ?_,
    fun q => ⟨rfl, ?_⟩⟩
  · obtain ⟨F, hF, -, c, hc⟩ := hlocal q₀
    exact (hF.add contDiffAt_const).congr_of_eventuallyEq hc
  · obtain ⟨F, -, hFinj, c, hc⟩ := hlocal q₀
    rw [hc.fderiv_eq, fderiv_add_const]
    exact hFinj
  · obtain ⟨k, hk⟩ := hGint q (x q) (hx q)
    change b' i (G q, lam i q.2) = _
    rw [hk, hb'.apply_add_int, hx q]

/-- The slid germ is joined to the second family of bands, read in new parameters along the cores,
by a smooth family of band germs inside the bands. -/
theorem exists_isGermFamily_of_level (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hsub : ∀ i, band b i ⊆ band b' i) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hper : ∀ i s t, ψ i (s + 1, t) = ψ i (s, t))
    (habs : ∀ i s t, |ψ i (s, t)| ≤ 1) (hder : ∀ i s t, 0 < fderiv ℝ (ψ i) (s, t) (0, 1))
    (hlamm : ∀ i, StrictMono (lam i)) (hlam : ∀ i t, |lam i t| ≤ 1)
    (hlevel : ∀ i t, (range fun s => b i (s, ψ i (s, t))) = range fun s => b' i (s, lam i t)) :
    ∃ ρ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i s, deriv (ρ i) s ≠ 0) ∧
      (∀ i, (∀ s, ρ i (s + 1) = ρ i s + 1) ∨ ∀ s, ρ i (s + 1) = ρ i s - 1) ∧
      ∃ G : ℝ → Fin n → ℝ × ℝ → M, IsGermFamily I G ∧ G 0 = slideFamily b b' ψ lam 1 ∧
        G 1 = fun i p => b' i (ρ i p.1, p.2) := by
  have hA := exists_lift_of_level hb hb' hsub hψ habs hder hlam hlevel
  choose A hA hAinj hA' using hA
  have hlams : ∀ i, ContDiff ℝ ∞ (lam i) := fun i => by
    have h1 : lam i = fun t => (A i (0, t)).2 := funext fun t => (hA' i (0, t)).1.symm
    rw [h1]
    exact contDiff_snd.comp ((hA i).comp (contDiff_const.prodMk contDiff_id))
  have hAd : ∀ i, Differentiable ℝ (A i) := fun i => (hA i).differentiable (by simp)
  have hlamd : ∀ i, Differentiable ℝ (lam i) := fun i => (hlams i).differentiable (by simp)
  have hentries : ∀ i s t, (fderiv ℝ (A i) (s, t) (1, 0)).1 ≠ 0 ∧ 0 < deriv (lam i) t := by
    intro i s t
    have h1 : (fderiv ℝ (A i) (s, t) (1, 0)).2 = 0 := by
      have h2 : HasDerivAt (fun x => (A i (x, t)).2) (fderiv ℝ (A i) (s, t) (1, 0)).2 s :=
        (hasDerivAt_fst_line (hAd i) s t).snd
      have h3 : (fun x : ℝ => (A i (x, t)).2) = fun _ => lam i t :=
        funext fun x => (hA' i (x, t)).1
      rw [h3] at h2
      exact h2.unique (hasDerivAt_const s _)
    have h4 : (fderiv ℝ (A i) (s, t) (0, 1)).2 = deriv (lam i) t := by
      have h2 : HasDerivAt (fun y => (A i (s, y)).2) (fderiv ℝ (A i) (s, t) (0, 1)).2 t :=
        (hasDerivAt_snd_line (hAd i) s t).snd
      have h3 : (fun y : ℝ => (A i (s, y)).2) = lam i := funext fun y => (hA' i (s, y)).1
      rw [h3] at h2
      exact h2.deriv.symm
    obtain ⟨h5, h6⟩ := (injective_iff_of_snd_eq_zero h1).1 (hAinj i (s, t))
    rw [h4] at h6
    exact ⟨h5, lt_of_le_of_ne (hlamm i).monotone.deriv_nonneg h6.symm⟩
  have hρ : ∀ i s, HasDerivAt (fun x => (A i (x, 0)).1) (fderiv ℝ (A i) (s, 0) (1, 0)).1 s :=
    fun i s => (hasDerivAt_fst_line (hAd i) s 0).fst
  have hρs : ∀ i, ContDiff ℝ ∞ fun x : ℝ => (A i (x, 0)).1 := fun i =>
    contDiff_fst.comp ((hA i).comp (contDiff_id.prodMk contDiff_const))
  have hρ0 : ∀ i s, deriv (fun x => (A i (x, 0)).1) s ≠ 0 := fun i s => by
    rw [(hρ i s).deriv]
    exact (hentries i s 0).1
  have hcore : ∀ i s, b' i ((A i (s, 0)).1, lam i 0) = b i (s, ψ i (s, 0)) := fun i s => by
    rw [← (hA' i (s, 0)).2, ← (hA' i (s, 0)).1]
  have hcoreinj : ∀ i s s', b i (s, ψ i (s, 0)) = b i (s', ψ i (s', 0)) → ∃ k : ℤ, s' = s + k :=
    fun i s s' h => (hb.2.2.2.1 i i s _ s' _ (habs i s 0) (habs i s' 0) h).2.2
  have hdeg : ∀ i, (∀ s, (A i (s + 1, 0)).1 = (A i (s, 0)).1 + 1) ∨
      ∀ s, (A i (s + 1, 0)).1 = (A i (s, 0)).1 - 1 := fun i =>
    add_one_or_sub_one_of_lift (f := fun x => b' i (x, lam i 0)) (c := fun s => b i (s, ψ i (s, 0)))
      (fun x y h => (hb'.2.2.2.1 i i x _ y _ (hlam i 0) (hlam i 0) h).2.2)
      (fun x k => hb'.apply_add_int i x _ k)
      (fun s => by rw [hper, hb.2.1]) (hcoreinj i) ((hρs i).differentiable (by simp)) (hρ0 i)
      (hcore i)
  -- the lift has the same degree on every circle of constant height
  have hdegA : ∀ i, ∃ k : ℤ, ∀ s t, (A i (s + 1, t)).1 = (A i (s, t)).1 + k := by
    intro i
    have h1 : ∀ q : ℝ × ℝ, ∃ k : ℤ, (A i (q.1 + 1, q.2)).1 = (A i q).1 + k := fun q => by
      have h2 : b' i ((A i q).1, lam i q.2) = b' i ((A i (q.1 + 1, q.2)).1, lam i q.2) := by
        have h3 := hA' i (q.1 + 1, q.2)
        have h4 := hA' i q
        rw [← h4.1, h4.2, h4.1, ← h3.1, h3.2]
        change b i (q.1, ψ i (q.1, q.2)) = b i (q.1 + 1, ψ i (q.1 + 1, q.2))
        rw [hper, hb.2.1]
      exact (hb'.2.2.2.1 i i _ _ _ _ (hlam i q.2) (hlam i q.2) h2).2.2
    choose k hk using h1
    have hkc : Continuous k := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
      have h2 : (Int.cast ∘ k : ℝ × ℝ → ℝ) = fun q => (A i (q.1 + 1, q.2)).1 - (A i q).1 :=
        funext fun q => by
          change (k q : ℝ) = _
          rw [hk q]
          ring
      rw [h2]
      have h3 := (hA i).continuous
      fun_prop
    refine ⟨k (0, 0), fun s t => ?_⟩
    rw [hk (s, t), PreconnectedSpace.constant inferInstance hkc (x := (s, t)) (y := (0, 0))]
  -- the straight family in the parameters of the second bands
  set Θ : ℝ → Fin n → ℝ × ℝ → ℝ × ℝ := fun v i p =>
    ((1 - v) * (A i p).1 + v * (A i (p.1, 0)).1, (1 - v) * (lam i p.2 - lam i 0) + v * p.2) with hΘ
  have hΘs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Θ q.1 i q.2 := fun i => by
    have h1 := hA i
    have h2 := hlams i
    fun_prop
  have hΘv : ∀ v i, ContDiff ℝ ∞ (Θ v i) := fun v i =>
    (hΘs i).comp (contDiff_const.prodMk contDiff_id)
  have hΘ0 : ∀ v i s, Θ v i (s, 0) = ((A i (s, 0)).1, 0) := fun v i s => by
    refine Prod.ext ?_ ?_
    · change (1 - v) * (A i (s, 0)).1 + v * (A i (s, 0)).1 = (A i (s, 0)).1
      ring
    · change (1 - v) * (lam i 0 - lam i 0) + v * 0 = 0
      ring
  refine ⟨fun i s => (A i (s, 0)).1, hρs, hρ0, hdeg, fun v i p => b' i (Θ v i p),
    ⟨fun i => (hb'.1 i).comp (hΘs i).contMDiff, fun v hv => ⟨fun i =>
      (hb'.1 i).comp (hΘv v i).contMDiff, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_,
      fun i s => ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hdegA i
    have h1 : Θ v i (s + 1, t) = ((Θ v i (s, t)).1 + k, (Θ v i (s, t)).2) := by
      refine Prod.ext ?_ rfl
      change (1 - v) * (A i (s + 1, t)).1 + v * (A i (s + 1, 0)).1
        = (1 - v) * (A i (s, t)).1 + v * (A i (s, 0)).1 + k
      rw [hk, hk]
      ring
    change b' i (Θ v i (s + 1, t)) = b' i (Θ v i (s, t))
    rw [h1, hb'.apply_add_int]
  · have hd := (hΘv v i).differentiable (by simp)
    refine injective_mfderiv_comp_of_injective (hb'.1 i) (s, 0) (hd _) ?_ ?_
    · rw [hΘ0]
      exact hb'.2.2.1 i _ _ (by simp)
    · have h1 : fderiv ℝ (Θ v i) (s, 0) (1, 0) = ((fderiv ℝ (A i) (s, 0) (1, 0)).1, 0) := by
        have h2 := hasDerivAt_fst_line hd s 0
        have h3 : (fun x => Θ v i (x, 0)) = fun x => ((A i (x, 0)).1, 0) := funext (hΘ0 v i)
        rw [h3] at h2
        exact h2.unique ((hρ i s).prodMk (hasDerivAt_const s _))
      have h4 : (fderiv ℝ (Θ v i) (s, 0) (0, 1)).2 = (1 - v) * deriv (lam i) 0 + v := by
        have h2 : HasDerivAt (fun y => (Θ v i (s, y)).2) (fderiv ℝ (Θ v i) (s, 0) (0, 1)).2 0 :=
          (hasDerivAt_snd_line hd s 0).snd
        have h5 : HasDerivAt (fun y => (1 - v) * (lam i y - lam i 0) + v * y)
            ((1 - v) * deriv (lam i) 0 + v * 1) 0 :=
          (((hlamd i 0).hasDerivAt.sub_const _).const_mul _).add ((hasDerivAt_id 0).const_mul _)
        rw [mul_one] at h5
        exact h2.unique h5
      have h6 := (hentries i s 0).2
      rw [injective_iff_of_snd_eq_zero (by rw [h1]), h1, h4]
      refine ⟨(hentries i s 0).1, ?_⟩
      rcases hv.1.eq_or_lt with h7 | h7
      · rw [← h7]
        simpa using h6.ne'
      · have h8 := mul_nonneg (sub_nonneg.2 hv.2) h6.le
        linarith
  · change b' i (Θ v i (s, 0)) = b' j (Θ v j (s', 0)) at h
    rw [hΘ0, hΘ0] at h
    obtain ⟨rfl, -, k, hk⟩ := hb'.2.2.2.1 i j _ _ _ _ (by simp) (by simp) h
    refine ⟨rfl, hcoreinj i s s' ?_⟩
    rw [← hcore, ← hcore, hk, hb'.apply_add_int]
  · change I.IsInteriorPoint (b' i (Θ v i (s, 0)))
    rw [hΘ0]
    exact hb'.2.2.2.2 i _ _ (by simp)
  · funext i p
    have h1 : Θ 0 i p = ((A i p).1, (A i p).2 - lam i 0) := by
      refine Prod.ext ?_ ?_
      · change (1 - 0) * (A i p).1 + 0 * (A i (p.1, 0)).1 = (A i p).1
        ring
      · change (1 - 0) * (lam i p.2 - lam i 0) + 0 * p.2 = (A i p).2 - lam i 0
        rw [(hA' i p).1]
        ring
    simp only [slideFamily]
    rw [slideStepFst_of_le (by norm_num), slideStepSnd_one, sub_self, zero_mul, zero_add, one_mul,
      one_mul, ← (hA' i p).2, hb'.bandSlide_apply i _ (by rw [(hA' i p).1]; exact hlam i _), h1]
  · funext i p
    change b' i ((1 - 1) * (A i p).1 + 1 * (A i (p.1, 0)).1,
      (1 - 1) * (lam i p.2 - lam i 0) + 1 * p.2) = b' i ((A i (p.1, 0)).1, p.2)
    congr 2 <;> ring

end level

/-! ### Changes of the parameter of a closed curve -/

/-- A change of parameter which goes once round, in one of the two directions, descends to a
bijection of the circle. -/
theorem bijective_mod_int {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, deriv θ s ≠ 0)
    (h1 : (∀ s, θ (s + 1) = θ s + 1) ∨ ∀ s, θ (s + 1) = θ s - 1) :
    (∀ s, ∃ k : ℤ, θ (s + 1) = θ s + k) ∧
      (∀ s s', (∃ k : ℤ, θ s' = θ s + k) → ∃ k : ℤ, s' = s + k) ∧
      ∀ u, ∃ s, ∃ k : ℤ, θ s = u + k := by
  obtain ⟨σ, hσ, h⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ ∀ s, θ (s + 1) = θ s + σ := by
    rcases h1 with h1 | h1
    · exact ⟨1, by norm_num, fun s => by rw [h1, Int.cast_one]⟩
    · exact ⟨-1, by norm_num, fun s => by rw [h1]; push_cast; ring⟩
  have hσ' : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  have hm : ∀ (s : ℝ) (m : ℤ), θ (s + m) = θ s + σ * m := fun s m => by
    have h2 : Function.Periodic (fun s => θ s - σ * s) 1 := fun s => by
      change θ (s + 1) - σ * (s + 1) = θ s - σ * s
      rw [h]
      ring
    have h3 := h2.int_mul m s
    change θ (s + m * 1) - σ * (s + m * 1) = θ s - σ * s at h3
    rw [mul_one] at h3
    linarith
  have hinj : Function.Injective θ := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (s := univ) convex_univ
      (fun x _ => (hθ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
      (fun x _ => h0 x) with hneg | hpos
    · exact (strictAnti_of_deriv_neg fun x => hneg x (mem_univ x)).injective
    · exact (strictMono_of_deriv_pos fun x => hpos x (mem_univ x)).injective
  refine ⟨fun s => ⟨σ, h s⟩, ?_, fun u => ?_⟩
  · rintro s s' ⟨k, hk⟩
    refine ⟨σ * k, hinj ?_⟩
    rw [hm, hk]
    push_cast
    rw [← mul_assoc, hσ', one_mul]
  · have h2 : θ (0 + σ) = θ 0 + 1 := by rw [hm, hσ']
    have h3 : u + ⌈θ 0 - u⌉ ∈ uIcc (θ 0) (θ (0 + σ)) := by
      rw [h2, uIcc_of_le (by linarith)]
      have h4 := Int.le_ceil (θ 0 - u)
      have h5 := Int.ceil_lt_add_one (θ 0 - u)
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hθ.continuous.continuousOn h3
    exact ⟨s, _, hs⟩

/-! ### Two parametrisations of the same bands -/

variable [IsManifold I ∞ M]

/-- **Two parametrisations of the same bands are joined by band germs.**  Two families of bands
which sweep out the same set are joined by smooth families of band germs, once the second family
has been read in other parameters along the cores and some of its bands have been reflected in
their cores. -/
theorem exists_germs_reparam [T2Space M] {n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    ∃ (e : Fin n ≃ Fin n') (ε : Fin n → ℝ) (ρ : Fin n → ℝ → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i s, deriv (ρ i) s ≠ 0) ∧
      (∀ i, (∀ s, ρ i (s + 1) = ρ i s + 1) ∨ ∀ s, ρ i (s + 1) = ρ i s - 1) ∧
      ∃ G G' : ℝ → Fin n → ℝ × ℝ → M, IsGermFamily I G ∧ IsGermFamily I G' ∧ G 0 = b ∧
        G' 0 = G 1 ∧ G' 1 = fun i p => b' (e i) (ρ i p.1, ε i * p.2) := by
  -- match the bands of the two families
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n', ∀ i, band b i = band b' (e i) := by
    rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at h
    exact FinitePieces.exists_equiv hb.isConnected_band
      (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band hb'.isConnected_band
      (fun i => (hb'.isCompact_band i).isClosed) hb'.pairwise_disjoint_band h
  have hb₁ : IsBandFamily I fun i => b' (e i) := hb'.reindex e.injective
  -- reflect the bands of the second family whose lower edge is the upper edge of the first
  have hε : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s, bandHeight (fun i => b' (e i)) i (b i (s, -1)) = -ε := by
    intro i
    rcases hb.bandHeight_edges hb₁ (he i) with h1 | h1
    · exact ⟨1, Or.inl rfl, fun s => (h1 s).1⟩
    · exact ⟨-1, Or.inr rfl, fun s => by rw [(h1 s).1, neg_neg]⟩
  choose ε hε1 hε2 using hε
  have hb₂ : IsBandFamily I fun i p => b' (e i) (p.1, ε i * p.2) := hb₁.comp_sign hε1
  have hband : ∀ i, band b i = band (fun i p => b' (e i) (p.1, ε i * p.2)) i := fun i =>
    (he i).trans (band_comp_sign (fun i => b' (e i)) hε1 i).symm
  have hbot : ∀ i s,
      bandHeight (fun i p => b' (e i) (p.1, ε i * p.2)) i (b i (s, -1)) = -1 := by
    intro i s
    have hx : b i (s, -1) ∈ band (fun i => b' (e i)) i :=
      he i ▸ ⟨(s, -1), ⟨mem_univ _, by simp⟩, rfl⟩
    obtain ⟨-, s', hs'⟩ := exists_apply_bandHeight hx
    rw [hε2 i s] at hs'
    have h1 : (fun i p => b' (e i) (p.1, ε i * p.2)) i (s', -1) = b i (s, -1) := by
      change b' (e i) (s', ε i * -1) = b i (s, -1)
      rw [mul_neg_one]
      exact hs'
    rw [← h1]
    exact hb₂.bandHeight_apply i (p := (s', -1)) (by simp)
  have hex := fun i => hb.exists_fibre_reparam hb₂ (hband i) (hbot i)
  choose ψ lam hψ hψper hψabs hψder _ hlamm hlamabs hlevel using hex
  have hsub : ∀ i, band b i ⊆ band (fun i p => b' (e i) (p.1, ε i * p.2)) i := fun i =>
    (hband i).subset
  obtain ⟨ρ, hρs, hρ0, hdeg, G, hG, hG0, hG1⟩ :=
    exists_isGermFamily_of_level hb hb₂ hsub hψ hψper hψabs hψder hlamm hlamabs hlevel
  exact ⟨e, ε, ρ, hε1, hρs, hρ0, hdeg, slideFamily b _ ψ lam, G,
    ⟨fun i => hb.contMDiff_slideFamily hb₂ hsub hψ hψabs hψder hlamabs hlevel i,
      fun u _ => hb.isBandGerm_slideFamily hb₂ hsub hψ hψper hψabs hψder hlamabs hlevel u⟩,
    hG, slideFamily_zero _ _ _ _, hG0, hG1⟩

/-! ### Isotopies -/

omit [IsManifold I ∞ M] in
/-- An isotopy of bands run through backwards. -/
theorem bandIsotopic_symm {L L' : FramedLink I M} (h : L.BandIsotopic L') : L'.BandIsotopic L := by
  obtain ⟨n, F, hF, hFb, h0, h1⟩ := h
  refine ⟨n, fun u => F (1 - u), fun i => ?_, fun u hu => hFb _ ?_, ?_, ?_⟩
  · have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (1 - q.1, q.2) := by fun_prop
    exact (hF i).comp h2.contMDiff
  · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · simp only [h1, sub_zero]
  · simp only [h0, sub_self]

omit [IsManifold I ∞ M] in
/-- An isotopy of bands carries every family of bands which sweeps out the first link to one which
sweeps out the second link, through smooth families of band germs. -/
theorem exists_germs_of_bandIsotopic {L L' : FramedLink I M} (h : L.BandIsotopic L')
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧
      Relation.EqvGen (fun g g' => ∃ G, IsGermFamily I G ∧ G 0 = g ∧ G 1 = g') b b' := by
  have := L.isManifold
  have := L.t2Space
  obtain ⟨n', F, hF, hFb, h0, h1⟩ := h
  obtain ⟨e, ε, ρ, hε, hρs, hρ0, hdeg, G, G', hG, hG', hG0, hG'0, hG'1⟩ :=
    exists_germs_reparam hb (hFb 0 (by simp)) (hL.symm.trans h0)
  have hρ := fun i => bijective_mod_int (hρs i) (hρ0 i) (hdeg i)
  -- the whole isotopy in the new parameters
  have hK : ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandFamily I fun i (p : ℝ × ℝ) => F u (e i) (ρ i p.1, ε i * p.2) := fun u hu =>
    (isBandFamily_reparam (hFb u hu) e hρs hρ0 (fun i => (hρ i).1) fun i => (hρ i).2.1).comp_sign hε
  refine ⟨_, hK 1 (by simp), ?_, ?_⟩
  · rw [h1, bandSet_eq_iUnion fun i (p : ℝ × ℝ) => F 1 (e i) (ρ i p.1, ε i * p.2),
      ← bandSet_reparam (hFb 1 (by simp)).2.1 e fun i => (hρ i).2.2, bandSet_eq_iUnion]
    exact iUnion_congr fun i => (band_comp_sign _ hε i).symm
  · refine .trans _ _ _ (.rel _ _ ⟨G, hG, hG0, rfl⟩) (.trans _ _ _ (.rel _ _ ⟨G', hG', hG'0, hG'1⟩)
      (.rel _ _ ⟨fun u i p => F u (e i) (ρ i p.1, ε i * p.2), ⟨fun i => ?_, fun u hu =>
        (hK u hu).isBandGerm⟩, rfl, rfl⟩))
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, ρ i q.2.1, ε i * q.2.2) := by
      have h3 := hρs i
      fun_prop
    exact (hF (e i)).comp h2.contMDiff

omit [IsManifold I ∞ M] in
/-- **Isotopies of framed links as families of band germs.**  Let `L` and `L'` be isotopic framed
links and let `b` be a family of bands which sweeps out `L`.  Then `L'` is swept out by a family of
bands `b'` which is joined to `b` by a chain of smooth families of band germs, each of which begins
where the one before ends. -/
theorem exists_germs_of_isotopicB {L L' : FramedLink I M} (h : L.IsotopicB L')
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧
      Relation.EqvGen (fun g g' => ∃ G, IsGermFamily I G ∧ G 0 = g ∧ G 1 = g') b b' := by
  -- the statement in both directions
  suffices key : (∀ b : Fin n → ℝ × ℝ → M, IsBandFamily I b → (L : Set M) = bandSet b →
      ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧
        Relation.EqvGen (fun g g' => ∃ G, IsGermFamily I G ∧ G 0 = g ∧ G 1 = g') b b') ∧
      ∀ b : Fin n → ℝ × ℝ → M, IsBandFamily I b → (L' : Set M) = bandSet b →
      ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ (L : Set M) = bandSet b' ∧
        Relation.EqvGen (fun g g' => ∃ G, IsGermFamily I G ∧ G 0 = g ∧ G 1 = g') b b' from
    key.1 b hb hL
  clear hb hL b
  induction h with
  | rel L L' h =>
    exact ⟨fun b hb hL => exists_germs_of_bandIsotopic h hb hL,
      fun b hb hL => exists_germs_of_bandIsotopic (bandIsotopic_symm h) hb hL⟩
  | refl L => exact ⟨fun b hb hL => ⟨b, hb, hL, .refl b⟩, fun b hb hL => ⟨b, hb, hL, .refl b⟩⟩
  | symm L L' _ ih => exact ⟨ih.2, ih.1⟩
  | trans L L' L'' _ _ ih ih' =>
    refine ⟨fun b hb hL => ?_, fun b hb hL => ?_⟩
    · obtain ⟨b', hb', hL', h1⟩ := ih.1 b hb hL
      obtain ⟨b'', hb'', hL'', h2⟩ := ih'.1 b' hb' hL'
      exact ⟨b'', hb'', hL'', h1.trans _ _ _ h2⟩
    · obtain ⟨b', hb', hL', h1⟩ := ih'.2 b hb hL
      obtain ⟨b'', hb'', hL'', h2⟩ := ih.2 b' hb' hL'
      exact ⟨b'', hb'', hL'', h1.trans _ _ _ h2⟩

end FurtherNotions.KirbyIsotopy
