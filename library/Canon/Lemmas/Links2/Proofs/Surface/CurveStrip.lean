import Canon.Bridge.Proofs.Kuperberg.CurveStrips
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Published2.CurveStrip

/-!
# Strips along curves

The strips about closed curves that the proofs use are the official ones, without the condition that
the parametrisation is a local homeomorphism.  On a surface this condition costs nothing: every
strip of the proofs becomes an official strip along the same curve when it is made thinner.

## Main results

* `Published2.Links.CurveStrip.stripEquiv`: the strips that are local homeomorphisms are the
  official strips, with the same core curves (`Published2.Links.CurveStrip.core_stripEquiv`).
* `Published2.Links.CurveStrip.exists_thinner`: the thinner strips on a surface.
-/

noncomputable section

open Set Topology

namespace Published2.Links.CurveStrip

variable {X : Type*} [TopologicalSpace X]

/-- The powers of a sign act on real numbers by multiplication. -/
theorem zpow_smul (ε : ℤˣ) (k : ℤ) (y : ℝ) : ε ^ k • y = ((ε : ℤ) : ℝ) ^ k * y := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · rcases Int.even_or_odd k with hk | hk <;> simp [hk.neg_one_zpow]

theorem smul_eq (ε : ℤˣ) (y : ℝ) : ε • y = ((ε : ℤ) : ℝ) * y := by
  simpa using zpow_smul ε 1 y

/-- The sign of a strip, as a unit of the integers. -/
def sign (Θ : Canon.CurveStrip X) : ℤˣ :=
  if Θ.twist = 1 then 1 else -1

theorem coe_sign (Θ : Canon.CurveStrip X) : ((sign Θ : ℤ) : ℝ) = Θ.twist := by
  rcases Θ.twist_eq with h | h
  · simp [sign, h]
  · rw [sign, if_neg (by rw [h]; norm_num), h]
    simp

theorem twist_mul_self (Θ : Canon.CurveStrip X) : Θ.twist * Θ.twist = 1 := by
  rcases Θ.twist_eq with e | e <;> simp [e]

theorem ext {Θ Θ' : CurveStrip X} (h : Θ.toFun = Θ'.toFun)
    (h' : ((Θ.sign : ℤ) : ℝ) = ((Θ'.sign : ℤ) : ℝ)) : Θ = Θ' := by
  obtain ⟨ε, f, h₁, h₂, h₃⟩ := Θ
  obtain ⟨ε', f', h₁', h₂', h₃'⟩ := Θ'
  obtain rfl : f = f' := h
  obtain rfl : ε = ε' := Units.ext (Int.cast_injective h')
  rfl

/-- **The strips of the proofs that are local homeomorphisms are the official strips**, with the
same parametrisation, on every space. -/
def stripEquiv : {Θ : Canon.CurveStrip X // IsLocalHomeomorph Θ.toFun} ≃ CurveStrip X where
  toFun Θ :=
    { sign := sign Θ.1
      toFun := Θ.1.toFun
      isLocalHomeomorph := Θ.2
      map_deck := fun x y => by
        rw [Θ.1.map_add_one, smul_eq, coe_sign, ← mul_assoc, twist_mul_self, one_mul]
      exists_eq_deck := fun x y x' y' hy hy' h => by
        obtain ⟨n, hn⟩ := Θ.1.injective_mod (x, y) (x', y') hy hy' h
        refine ⟨n, congrArg Prod.fst hn, (congrArg Prod.snd hn).trans ?_⟩
        rw [zpow_smul, coe_sign] }
  invFun Θ :=
    ⟨{  toFun := Θ.toFun
        twist := ((Θ.sign : ℤ) : ℝ)
        twist_eq := by rcases Int.units_eq_one_or Θ.sign with h | h <;> simp [h]
        continuous_toFun := Θ.isLocalHomeomorph.continuous
        map_add_one := fun x y => by
          rw [← Θ.map_deck x]
          rcases Int.units_eq_one_or Θ.sign with h | h <;> simp [h]
        injective_mod := fun p q hp hq h => by
          obtain ⟨k, h₁, h₂⟩ := Θ.exists_eq_deck p.1 p.2 q.1 q.2 hp hq h
          exact ⟨k, Prod.ext h₁ (h₂.trans (zpow_smul _ _ _))⟩ },
      Θ.isLocalHomeomorph⟩
  left_inv Θ := by
    have h : ∀ {ε ε' : ℝ} {f : ℝ × ℝ → X} {h₁ h₁' h₂ h₃ h₃' h₄ h₄'}, ε = ε' →
        (⟨f, ε, h₁, h₂, h₃, h₄⟩ : Canon.CurveStrip X) = ⟨f, ε', h₁', h₂, h₃', h₄'⟩ := by
      rintro _ _ _ _ _ _ _ _ _ _ rfl
      rfl
    exact Subtype.ext (h (coe_sign Θ.1))
  right_inv Θ := ext rfl (coe_sign _)

/-- The core curves are the same. -/
theorem core_stripEquiv (Θ : {Θ : Canon.CurveStrip X // IsLocalHomeomorph Θ.toFun}) :
    (stripEquiv Θ).core = Θ.1.core :=
  rfl

/-- On a surface a continuous map of the plane that is locally injective is a local homeomorphism,
by invariance of domain. -/
theorem isLocalHomeomorph_of_injOn (hX : Canon.HasPlaneCharts X) {f : ℝ × ℝ → X}
    (hf : Continuous f) (h : ∀ p, ∃ U ∈ 𝓝 p, InjOn f U) : IsLocalHomeomorph f := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro p
  obtain ⟨U, hU, hi⟩ := h p
  obtain ⟨e, he⟩ := hX (f p)
  obtain ⟨W, hWs, hWo, hpW⟩ := mem_nhds_iff.1
    (Filter.inter_mem hU (hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)))
  refine ⟨W, hWo.mem_nhds hpW, .of_continuous_injective_isOpenMap
    (hf.comp continuous_subtype_val) (fun a b hab => Subtype.ext
      (hi (hWs a.2).1 (hWs b.2).1 hab)) fun V hV => ?_⟩
  have hV' : IsOpen (Subtype.val '' V) := hWo.isOpenMap_subtype_val V hV
  have hVW : Subtype.val '' V ⊆ W := Subtype.coe_image_subset W V
  have hVe : f '' (Subtype.val '' V) ⊆ e.source :=
    image_subset_iff.2 fun x hx => (hWs (hVW hx)).2
  have h₁ := Brouwer.isOpen_image_of_injOn_of_finrank_eq (f := e ∘ f)
    (by rw [Complex.finrank_real_complex, Module.finrank_prod]; simp) hV'
    (e.continuousOn.comp hf.continuousOn fun x hx => (hWs (hVW hx)).2)
    fun x hx y hy hxy => hi (hWs (hVW hx)).1 (hWs (hVW hy)).1
      (e.injOn (hWs (hVW hx)).2 (hWs (hVW hy)).2 hxy)
  rw [image_comp] at h₁
  have h₂ := (e.isOpen_image_iff_of_subset_source hVe).1 h₁
  rwa [image_image] at h₂

/-- The plane made thinner: the second coordinate is moved into the open interval from `-1` to
`1`. -/
def thin (y : ℝ) : ℝ := y / (1 + |y|)

theorem abs_thin_le (y : ℝ) : |thin y| ≤ 1 := by
  rw [thin, abs_div, abs_of_pos (a := 1 + |y|) (by positivity), div_le_one (by positivity)]
  linarith [abs_nonneg y]

theorem thin_injective : Function.Injective thin := by
  intro y z h
  have hy : (0 : ℝ) < 1 + |y| := by positivity
  have hz : (0 : ℝ) < 1 + |z| := by positivity
  have h' := congrArg abs h
  simp only [thin, abs_div, abs_of_pos hy, abs_of_pos hz] at h'
  rw [div_eq_div_iff hy.ne' hz.ne'] at h'
  have e : |y| = |z| := by linarith
  rw [thin, thin, e, div_left_inj' hz.ne'] at h
  exact h

theorem thin_mul {ε : ℝ} (hε : |ε| = 1) (y : ℝ) : thin (ε * y) = ε * thin y := by
  rw [thin, thin, abs_mul, hε, one_mul, mul_div_assoc]

/-- **On a surface every strip of the proofs is an official strip after it is made thinner**, which
does not change its core curve and its sign. -/
theorem exists_thinner (hX : Canon.HasPlaneCharts X) (Θ : Canon.CurveStrip X) :
    ∃ Θ' : CurveStrip X, (∀ x y, Θ'.toFun (x, y) = Θ.toFun (x, y / (1 + |y|))) ∧
      Θ'.core = Θ.core ∧ ((Θ'.sign : ℤ) : ℝ) = Θ.twist := by
  have hε : |Θ.twist| = 1 := by rcases Θ.twist_eq with e | e <;> simp [e]
  have key (p q : ℝ × ℝ) (h : Θ.toFun (p.1, thin p.2) = Θ.toFun (q.1, thin q.2)) :
      ∃ n : ℤ, q.1 = p.1 + n ∧ q.2 = Θ.twist ^ n * p.2 := by
    obtain ⟨n, hn⟩ := Θ.injective_mod _ _ (abs_thin_le _) (abs_thin_le _) h
    refine ⟨n, congrArg Prod.fst hn, thin_injective ?_⟩
    rw [thin_mul (by rw [abs_zpow, hε, one_zpow])]
    exact congrArg Prod.snd hn
  refine ⟨{ sign := sign Θ
            toFun := fun p => Θ.toFun (p.1, thin p.2)
            isLocalHomeomorph := isLocalHomeomorph_of_injOn hX (Θ.continuous_toFun.comp ?_)
              fun p => ⟨Metric.ball p.1 (1 / 2) ×ˢ univ, ?_, fun a ha b hb hab => ?_⟩
            map_deck := fun x y => ?_
            exists_eq_deck := fun x y x' y' _ _ h => ?_ }, fun _ _ => rfl, ?_, coe_sign Θ⟩
  · unfold thin
    exact continuous_fst.prodMk (continuous_snd.div (by fun_prop) fun p => by positivity)
  · exact prod_mem_nhds (Metric.ball_mem_nhds _ (by norm_num)) Filter.univ_mem
  · obtain ⟨n, h₁, h₂⟩ := key a b hab
    have h₃ : |(n : ℝ)| < 1 := by
      rw [show (n : ℝ) = (b.1 - p.1) - (a.1 - p.1) by rw [h₁]; ring]
      have := abs_sub (b.1 - p.1) (a.1 - p.1)
      have ha' : |a.1 - p.1| < 1 / 2 := ha.1
      have hb' : |b.1 - p.1| < 1 / 2 := hb.1
      linarith
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)
    exact Prod.ext (by simpa using h₁.symm) (by simpa using h₂.symm)
  · change Θ.toFun (x + 1, thin (sign Θ • y)) = Θ.toFun (x, thin y)
    rw [Θ.map_add_one, smul_eq, coe_sign, thin_mul hε, ← mul_assoc, twist_mul_self, one_mul]
  · obtain ⟨n, h₁, h₂⟩ := key (x, y) (x', y') h
    exact ⟨n, h₁, by rw [zpow_smul, coe_sign]; exact h₂⟩
  · funext x
    change Θ.toFun (x, thin 0) = Θ.toFun (x, 0)
    rw [thin, zero_div]

end Published2.Links.CurveStrip
