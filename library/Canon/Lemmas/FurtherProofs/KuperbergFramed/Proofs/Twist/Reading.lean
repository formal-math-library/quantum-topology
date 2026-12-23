/-
The framed diagram after a twist along a lower circle.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Twist
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Lists
import Canon.Lemmas.FurtherProofs.KuperbergFramed.JumpSum
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseElement
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ZeroChart

/-!
# Twists along a lower circle

On a Heegaard surface let a framing be turned about the normal by an amount which jumps by one full
turn across a lower circle.  The rotations and the twists along the upper circles change by the
amount, made continuous.  So the endomorphism of the framed diagram is multiplied by a power of the
unit `q`, whose exponent is the total rotation of the lower circle.

## Main results

* `FurtherProofs.KuperbergFramed.IsCombed.exists_twist`: the framed diagram after the twist.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold Manifold3.KKT
open AdditionalLemmas.Hennings (contraction contraction_ofFn_lower qUnit unit_comm)
open scoped Manifold ContDiff Topology Quaternion Real

universe v u

namespace FurtherProofs.KuperbergFramed

/-- Between an even integer and the next one the sine of half turns is positive. -/
theorem sin_pos_of_even {n : ℤ} {y : ℝ} (hn : Even n) (h₁ : (n : ℝ) < 2 * y)
    (h₂ : 2 * y < n + 1) : 0 < Real.sin (2 * π * y) := by
  have h := Real.sin_add_int_mul_pi (π * (2 * y - n)) n
  rw [hn.neg_one_zpow, one_mul, show π * (2 * y - n) + n * π = 2 * π * y by ring] at h
  rw [h]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
    (by nlinarith [Real.pi_pos])

/-- Between an odd integer and the next one it is negative. -/
theorem sin_neg_of_odd {n : ℤ} {y : ℝ} (hn : Odd n) (h₁ : (n : ℝ) < 2 * y)
    (h₂ : 2 * y < n + 1) : Real.sin (2 * π * y) < 0 := by
  have h := Real.sin_add_int_mul_pi (π * (2 * y - n)) n
  rw [hn.neg_one_zpow, neg_one_mul, show π * (2 * y - n) + n * π = 2 * π * y by ring] at h
  rw [h, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
    (by nlinarith [Real.pi_pos])

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C}
  [HopfObj H] {P : TypedIntegrals H L} {w : End (𝟙_ C)}

/-- **The framed diagram after a twist along a lower circle.** -/
theorem IsCombed.exists_twist
    (hC : IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu)
    (hw : IsReadingElement P α β θl ϑl ψl θu ϑu ψu w) {i₀ : Fin g} {m : ℤ}
    (hm : (m : ℝ) - 1 / 2 = θl i₀) {c : M → ℝ} (hc : ContinuousOn c ({p | h p = 0} \ range (α i₀)))
    (hcα : ∀ i z, c (α i z) = 0) (hcβ : ∀ j, ∀ᶠ p in 𝓝[{p | h p = 0}] (β j 1), c p = 0)
    (hcα' : ∀ i, ∀ᶠ p in 𝓝[{p | h p = 0}] (α i 1), c p = 0 ∨ c p = 1)
    (hside : ∀ j, ∀ τ ∈ Ioo 0 (2 * π), ∀ u ∈ Ioo 0 (2 * π),
      α i₀ (Circle.exp τ) = β j (Circle.exp u) →
        (0 < Real.sin (2 * π * (ϑl i₀ τ - ϑu j u)) → (∀ᶠ s in 𝓝[<] u, c (β j (Circle.exp s)) = 1) ∧
          ∀ᶠ s in 𝓝[>] u, c (β j (Circle.exp s)) = 0) ∧
        (Real.sin (2 * π * (ϑl i₀ τ - ϑu j u)) < 0 → (∀ᶠ s in 𝓝[<] u, c (β j (Circle.exp s)) = 0) ∧
          ∀ᶠ s in 𝓝[>] u, c (β j (Circle.exp s)) = 1))
    {σ : ℤ} (hGf : IsFraming o G)
    (hG : ∀ p, h p = 0 → ∀ v, G p v = F p (rotor (screw (π * (σ * c p)) (unitNormal F h p)) v)) :
    ∃ θu' ϑu' ψu', IsCombed o G {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu' ϑu' ψu' ∧
      IsReadingElement P α β θl ϑl ψl θu' ϑu' ψu'
        (((qUnit P ^ (σ * m) : (End (𝟙_ C))ˣ) : End (𝟙_ C)) * w) := by
  classical
  obtain ⟨N, lower, upper, n, t, ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩, el, mu, hel, hmu, rfl⟩ :=
    hw
  have hD := hC.isHeegaardDiagram
  have hh := hC.contMDiff
  have hα0 : ∀ i z, h (α i z) = 0 := fun i z =>
    have h1 := hD.lower_subset i ⟨z, rfl⟩
    le_antisymm h1.1 h1.2
  have hβ0 : ∀ j z, h (β j z) = 0 := fun j z =>
    have h1 := hD.upper_subset j ⟨z, rfl⟩
    le_antisymm h1.1 h1.2
  -- where nothing is turned
  have hGF : ∀ p, h p = 0 → c p = 0 ∨ c p = 1 → G p = F p := fun p hp hcp =>
    LinearEquiv.ext fun v => by
      have h1 : Real.sin (π * (σ * c p)) = 0 := by
        rcases hcp with e | e <;> rw [e]
        · simp
        · rw [mul_one, mul_comm]
          exact Real.sin_int_mul_pi σ
      rw [hG p hp, screw_of_sin_eq_zero h1, rotor_one]
      rfl
  -- the jumps
  let S : Fin g → ℤ := Pi.single i₀ (-σ)
  let d : Fin N → ℤ := fun x => crossingSign (n x + 1) * S (i x)
  let e : Fin N → ℤ := fun x => -(if Odd (n x + 1) then S (i x) else 0)
  let a : Fin g → ℝ → ℝ := fun j₀ τ =>
    σ * c (β j₀ (Circle.exp τ)) + jumpSum u d e (upper j₀) τ
  let k : Fin g → ℤ := fun j₀ => ((upper j₀).map d).sum
  have hcross : ∀ i₁ j₀ z, ∀ τ ∈ Ioo 0 (2 * π), α i₁ z = β j₀ (Circle.exp τ) →
      ∃ x ∈ upper j₀, u x = τ := by
    intro i₁ j₀ z τ hτ hz
    obtain ⟨x, hxz⟩ := hall i₁ j₀ z _ hz
    obtain ⟨-, hux, hxx, -⟩ := hx x
    have h1 : β (j x) (Circle.exp (u x)) = β j₀ (Circle.exp τ) := hxx.symm.trans (hxz.trans hz)
    have h2 : j x = j₀ := by
      by_contra h3
      exact (hD.upper_disjoint h3).ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩ h1
    subst h2
    exact ⟨x, ((hupp _).2 x).2 rfl, Circle.exp_injOn_Ico (by linarith) (Ioo_subset_Ico_self hux)
      (Ioo_subset_Ico_self hτ) ((hD.upper_isEmbedding _).injective h1)⟩
  have hβc : ∀ j₀, Continuous fun τ : ℝ => β j₀ (Circle.exp τ) := fun j₀ =>
    (hD.upper_isEmbedding j₀).continuous.comp Circle.exp.continuous
  have hcont : ∀ j₀ τ, β j₀ (Circle.exp τ) ∉ range (α i₀) →
      ContinuousAt (fun τ => σ * c (β j₀ (Circle.exp τ))) τ := by
    intro j₀ τ hτ
    have h1 := (isCompact_range (hD.lower_isEmbedding i₀).continuous).isClosed.isOpen_compl.mem_nhds
      hτ
    exact ((hc _ ⟨hβ0 _ _, hτ⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hβc j₀).tendsto τ,
      (((hβc j₀).tendsto τ).eventually_mem h1).mono fun s hs => ⟨hβ0 _ _, hs⟩⟩)).const_mul (σ : ℝ)
  have ha : ∀ j₀, ContinuousOn (a j₀) (Ioo 0 (2 * π)) := by
    refine fun j₀ τ hτ => (continuousAt_add_jumpSum (hupp j₀).1 (fun h1 => hcont j₀ τ ?_)
      fun x hxj hxτ => ?_).continuousWithinAt
    · rintro ⟨z, hz⟩
      obtain ⟨x, hxj, hxτ⟩ := hcross i₀ j₀ z τ hτ hz
      exact h1 x hxj hxτ
    · obtain rfl := ((hupp j₀).2 x).1 hxj
      subst hxτ
      obtain ⟨hsx, hux, hxx, hn1, hn2, -⟩ := hx x
      have h0 : c (β (j x) (Circle.exp (u x))) = 0 := hxx ▸ hcα _ _
      rw [h0, mul_zero, zero_add]
      by_cases hi : i x = i₀
      · have hS : S (i x) = -σ := by rw [hi]; exact Pi.single_eq_same _ _
        have h1 := hside (j x) (s x) hsx (u x) hux (hi ▸ hxx)
        rw [← hi] at h1
        have key : ∀ {l : Filter ℝ} {b : ℤ} {y : ℝ}, (∀ᶠ τ in l, c (β (j x) (Circle.exp τ)) = y) →
            σ * y = b → Tendsto (fun τ => σ * c (β (j x) (Circle.exp τ))) l (𝓝 b) :=
          fun h2 h3 => tendsto_const_nhds.congr' (h2.mono fun τ hτ => by simp only [hτ, h3])
        rcases Int.even_or_odd (n x) with hn | hn
        · obtain ⟨h2, h3⟩ := h1.1 (sin_pos_of_even hn hn1 hn2)
          have he : e x = σ := by simp only [e, if_pos hn.add_one, hS, neg_neg]
          have hd : d x = σ := by
            simp only [d, crossingSign, if_neg (Int.not_even_iff_odd.2 hn.add_one), hS]
            ring
          rw [he, hd, sub_self]
          exact ⟨key h2 (mul_one _), by simpa using key (b := 0) h3 (by simp)⟩
        · obtain ⟨h2, h3⟩ := h1.2 (sin_neg_of_odd hn hn1 hn2)
          have he : e x = 0 := by
            simp only [e, if_neg (Int.not_odd_iff_even.2 hn.add_one), neg_zero]
          have hd : d x = -σ := by simp only [d, crossingSign, if_pos hn.add_one, hS, one_mul]
          rw [he, hd, Int.cast_zero, Int.cast_neg, zero_sub, neg_neg]
          exact ⟨by simpa using key (b := 0) h2 (by simp), key h3 (mul_one _)⟩
      · have hS : S (i x) = 0 := Pi.single_eq_of_ne hi _
        have h1 := (hcont (j x) (u x) (by
          rintro ⟨z, hz⟩
          exact (hD.lower_disjoint hi).ne_of_mem ⟨_, rfl⟩ ⟨z, rfl⟩ (hxx.trans hz.symm))).tendsto
        rw [h0, mul_zero] at h1
        simp only [d, e, hS, mul_zero, ite_self, neg_zero, Int.cast_zero, sub_zero]
        exact ⟨h1.mono_left nhdsWithin_le_nhds, h1.mono_left nhdsWithin_le_nhds⟩
  have ha0 : ∀ j₀, Tendsto (a j₀) (𝓝[>] 0) (𝓝 0) := by
    intro j₀
    have h1 : Tendsto (fun τ : ℝ => β j₀ (Circle.exp τ)) (𝓝 0) (𝓝[{p | h p = 0}] (β j₀ 1)) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using (hβc j₀).tendsto 0, .of_forall fun s => hβ0 _ _⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (h1.eventually (hcβ j₀)), nhdsWithin_le_nhds
      (eventually_all.2 fun x => Iio_mem_nhds (hx x).2.1.1)] with τ h2 h3
    simp only [a, h2, mul_zero, jumpSum_of_lt fun x _ => h3 x, Int.cast_zero, add_zero]
  have ha2 : ∀ j₀, Tendsto (a j₀) (𝓝[<] (2 * π)) (𝓝 (k j₀)) := by
    intro j₀
    have h1 : Tendsto (fun τ : ℝ => β j₀ (Circle.exp τ)) (𝓝 (2 * π)) (𝓝[{p | h p = 0}] (β j₀ 1)) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using (hβc j₀).tendsto (2 * π),
        .of_forall fun s => hβ0 _ _⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (h1.eventually (hcβ j₀)), nhdsWithin_le_nhds
      (eventually_all.2 fun x => Ioi_mem_nhds (hx x).2.1.2)] with τ h2 h3
    simp only [a, h2, mul_zero, jumpSum_of_gt fun x _ => h3 x, zero_add, k]
  refine ⟨fun j₀ => θu j₀ - k j₀, fun j₀ τ => ϑu j₀ τ - a j₀ τ, fun j₀ τ => ψu j₀ τ - a j₀ τ,
    ⟨hGf, hD, hh, rfl, rfl, fun p hp => ?_, fun i₁ => ?_, fun j₁ => ?_⟩, ?_⟩
  · have hreg : gradVec F h p ≠ 0 := fun h0 => by
      obtain ⟨i, hi⟩ := hC.regular p hp
      exact hi (by rw [← gradVec_apply, h0]; rfl)
    by_contra! h0
    have h1 := sum_frameGradient_sq_of_screw hreg (hG p hp)
    simp only [h0] at h1
    refine hreg (norm_eq_zero.1 ?_)
    rw [norm_gradVec, ← h1]
    simp
  · obtain ⟨ψ₀, hψ₀, hr, hθ, χ, hχ, hχ0⟩ := hC.lower i₁
    obtain ⟨χ', hχ', e'⟩ := exists_isZeroChart_of_eventually (G := G) hC.isFraming hh hχ (by
      rw [hχ0]
      filter_upwards [hcα' i₁, self_mem_nhdsWithin] with p hp hp0 using hGF p hp0 hp)
    exact ⟨ψ₀, hψ₀, isCircleRotation_congr hr fun z => hGF _ (hα0 _ _) (.inl (hcα _ _)), hθ, χ',
      hχ', e'.trans hχ0⟩
  · obtain ⟨ψ₀, hψ₀, hr, ⟨q, hq⟩, χ, hχ, hχ0⟩ := hC.upper j₁
    obtain ⟨χ', hχ', e'⟩ := exists_isZeroChart_of_eventually (G := G) hC.isFraming hh hχ (by
      rw [hχ0]
      filter_upwards [hcβ j₁, self_mem_nhdsWithin] with p hp hp0 using hGF p hp0 (.inl hp))
    refine ⟨ψ₀, hψ₀, isCircleRotation_of_screw_along hr (fun z => hh.mdifferentiableAt (by simp))
      (hβ0 j₁) (hGF _ (hβ0 _ _) (.inl ((hcβ j₁).self_of_nhdsWithin (hβ0 _ _)))) (fun τ v => ?_)
      (ha j₁) (ha0 j₁) (ha2 j₁) (one_mul _), ⟨q - k j₁, ?_⟩, χ', hχ', e'.trans hχ0⟩
    · rw [hG _ (hβ0 _ _), mul_add, mul_comm π (jumpSum _ _ _ _ _ : ℝ), screw_add_int_mul_pi]
    · rw [hq]
      push_cast
      ring
  -- the lists and the labels
  let b : Fin N → ℤ := fun x => jumpSum u d e (upper (j x)) (u x)
  have hab : ∀ x, a (j x) (u x) = b x := fun x => by
    obtain ⟨-, -, hxx, -⟩ := hx x
    simp only [a, b, ← hxx, hcα, mul_zero, zero_add]
  have hL : ((List.ofFn fun p => (el p, lower p)).flatMap Prod.snd).Nodup := by
    rw [List.nodup_flatMap, List.pairwise_ofFn]
    refine ⟨fun E hE => ?_, fun p p' hp x hx hx' =>
      hp.ne ((((hlow p).2 x).1 hx).symm.trans (((hlow p').2 x).1 hx'))⟩
    obtain ⟨p, rfl⟩ := (List.mem_ofFn' _ _).1 hE
    exact (hlow p).1.imp fun {x y} hxy e => hxy.ne (congrArg s e)
  have key := contraction_ofFn_lower P el lower
    (List.ofFn fun j₀ => (mu j₀, upper j₀)) (fun x => n x + 1) t b i S 0 0 hL
    (fun p x => ((hlow p).2 x).1) fun E hE u₁ x u₂ hu => by
      obtain ⟨j₀, rfl⟩ := (List.mem_ofFn' _ _).1 hE
      have hu : upper j₀ = u₁ ++ x :: u₂ := hu
      have hxj : j x = j₀ := ((hupp j₀).2 x).1 (hu ▸ List.mem_append_right _ List.mem_cons_self)
      have h1 := jumpSum_append (d := d) (e := e) (hu ▸ (hupp j₀).1)
      rw [← hu, ← hxj] at h1
      exact h1
  refine ⟨N, lower, upper, fun x => n x + 2 * b x, fun x => t x - b x,
    ⟨i, j, s, u, fun x => ?_, hinj, hall, hlow, hupp⟩, el, fun j₀ => mu j₀ + k j₀, hel,
    fun j₀ => ?_, ?_⟩
  · obtain ⟨hsx, hux, hxx, hn1, hn2, ht⟩ := hx x
    have h1 := hab x
    refine ⟨hsx, hux, hxx, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  · have := hmu j₀
    push_cast
    linarith
  · have hm' : el i₀ = m := by
      have h1 := (hel i₀).trans hm.symm
      exact_mod_cast sub_left_injective h1
    have h1 : ∑ p, ((0 : Fin g → ℤ) p - S p * el p) = σ * m := by
      rw [Finset.sum_eq_single i₀ (fun p _ hp => by simp [S, hp]) (by simp)]
      simp [S, hm']
    rw [h1, List.map_ofFn] at key
    rw [End.mul_def, unit_comm, ← key]
    congr 1
    · funext x
      simp only [Pi.zero_apply]
      ring
    · funext x
      simp

end FurtherProofs.KuperbergFramed
