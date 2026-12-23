/-
The loose scalar of a diagram whose upper circles move near one position.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Diagram
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.MovingValue

/-!
# Loose scalars along moving circles

The upper circles of a diagram which loosely presents a framing move by an isotopy of the manifold
that keeps the two sides, the base points and the ball around the singular point of the combing. The
framing stays. If the common points with the lower circles stay in stable blocks, the new diagram
loosely presents the same framing with the same scalar.

## Main results

* `IsLooselyPresented.mem_of_isCombingZero`: the zeros of the combing.
* `IsLooseElement.of_stableBlocks`: the scalar stays.
-/

open Set Function Module Filter Canon Canon.CodeValue Kuperberg Manifold CategoryTheory
open MonoidalCategory AdditionalLemmas.Hennings
open scoped Manifold ContDiff Topology Real

universe v' u'

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The zeros of the combing of a loosely presented framing** are the base points and points of
the unit ball of the chart. -/
theorem IsLooselyPresented.mem_of_isCombingZero {α β : Fin g → Circle → M}
    (hF : IsLooselyPresented o F h α β χ) {x : M} (hx : h x = 0)
    (hreg : ∃ i, frameGradient F h x i ≠ 0) (hz : IsCombingZero F h x) :
    (∃ j, x = α j 1) ∨ (∃ i, x = β i 1) ∨ ∃ v, ‖v‖ ≤ 1 ∧ χ v = x := by
  have key : ∀ {σ : ℝ} {γ : Fin g → Circle → M}, σ = 1 ∨ σ = -1 → HasLooseFan o h σ γ χ F →
      0 < σ * frameGradient F h x 0 → (∃ j, x = γ j 1) ∨ ∃ v, ‖v‖ ≤ 1 ∧ χ v = x := by
    rintro σ γ hσ ⟨G, Θ, ⟨δ, -, K, -, hK, -, hp⟩, -⟩ hpos
    have h1 := (hp 0).2
    rw [hK] at h1
    rcases h1.mem x hx hz hpos with ⟨j, hj⟩ | ⟨v, hv, hvx⟩
    · exact .inl ⟨j, hj.symm⟩
    · exact .inr ⟨v, norm_le_one_of_mem_startBall hσ hv, hvx⟩
  have h0 : frameGradient F h x 0 ≠ 0 := by
    obtain ⟨i, hi⟩ := hreg
    fin_cases i
    exacts [hi, absurd hz.1 hi, absurd hz.2 hi]
  rcases h0.lt_or_gt with h1 | h1
  · exact (key (.inr rfl) hF.lower (by linarith)).imp_right .inr
  · exact .inr (key (.inl rfl) hF.upper (by linarith))

variable [T2Space M] {T : Type*} [TopologicalSpace T] [T2Space T]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] [IsManifold (𝓡 2) ∞ T] {ι : T → M}
  {f : Fin g → ℝ × ℝ → T} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : E → Fin g → SimpleClosedCurve (𝓡 2) T} {U : Set E} {c u : Fin g → ℝ} {K : Type}
  {α : Fin g → Circle → M} {β : E → Fin g → Circle → M}
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [T2Space T] [IsManifold (𝓡 2) ∞ T] in
/-- A circle on the surface has no stops. -/
theorem frameVelocity_ne_zero_of_curve {a : Circle → M} {γ : SimpleClosedCurve (𝓡 2) T} {e : ℝ}
    (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) (hιi : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) ι x))
    (ha : ∀ τ : ℝ, a (Circle.exp τ) = ι (γ (e + τ / (2 * π)))) (τ : ℝ) :
    frameVelocity F a τ ≠ 0 := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => ι (γ s) := hι.comp γ.contMDiff_toFun
  have h1 : HasDerivAt (fun s : ℝ => e + s / (2 * π)) ((2 * π)⁻¹ • 1) τ := by
    simpa using ((hasDerivAt_id τ).div_const (2 * π)).const_add e
  rw [frameVelocity_eq_frameImage_of_eventuallyEq hγ h1 (.of_forall fun s => ha s), frameImage_smul]
  refine smul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') fun h2 => γ.immersion (e + τ / (2 * π)) ?_
  have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => ι (γ s)) (e + τ / (2 * π)) (1 : ℝ) = 0 :=
    (F _).symm.map_eq_zero_iff.1 h2
  rw [show (fun s => ι (γ s)) = ι ∘ γ.toFun from rfl, mfderiv_comp _
    (hι.mdifferentiableAt (by simp)) (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h3
  exact hιi _ (h3.trans (map_zero _).symm)

/-- **The loose scalar stays when the upper circles move in stable blocks.** The diagram `(α, β p)`
loosely presents the framing `F`, and its upper circles are carried to those of `β p'` by an isotopy
of the manifold which keeps the two sides of the surface and does not move the base points and the
ball of the chart. The family `β` is constant near the base points, and its members for `q` in the
open convex set `U` avoid the ball and have stable blocks of common points with the lower circles,
which are the cores of disjoint bands. If `p` and `p'` are members whose circles cross the lower
ones transversally, `(α, β p')` loosely presents `F` with the same scalar. -/
theorem IsLooseElement.of_stableBlocks [Finite K] {L : C} {Q : TypedIntegrals H L} {p p' : E}
    {z : End (𝟙_ C)} (hz : IsLooseElement Q o F h α (β p) χ z)
    (S : StableBlocks f b U c u K) (oT : ManifoldOrientation (𝓡 2) T)
    (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) (hιj : Injective ι)
    (hιi : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) ι x)) (h0 : ∀ x, h (ι x) = 0)
    (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    (hfd : Pairwise fun j j' => Disjoint (range (f j)) (range (f j')))
    (hb : ∀ i, ContMDiff 𝓘(ℝ, E × ℝ) (𝓡 2) ∞ fun z : E × ℝ => b z.1 i z.2) (hU : Convex ℝ U)
    (hUo : IsOpen U) (hα : ∀ j (τ : ℝ), α j (Circle.exp τ) = ι (f j (c j + τ / (2 * π), 0)))
    (hβ : ∀ p i (τ : ℝ), β p i (Circle.exp τ) = ι (b p i (u i + τ / (2 * π))))
    (hd : ∀ q ∈ U, Pairwise fun i j => Disjoint (b q i).range (b q j).range) (hp : p ∈ U)
    (hp' : p' ∈ U) (hfu : ∀ i j, b p i (u i) ∉ range (f j))
    (hχf : ∀ v, ‖v‖ ≤ 1 → ∀ j x, χ v ≠ ι (f j x))
    (hχb : ∀ v, ‖v‖ ≤ 1 → ∀ q ∈ U, ∀ i t, χ v ≠ ι (b q i t)) {ε : ℝ} (hε : 0 < ε)
    (hfix : ∀ q ∈ U, ∀ i τ, |τ| < ε → b q i (u i + τ) = b p i (u i + τ))
    (htr : ∀ i j, ((hf j).parallel 0).IsTransverse (b p i))
    (htr' : ∀ i j, ((hf j).parallel 0).IsTransverse (b p' i)) {Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hside : ∀ t x, (h (Φ t x) ≤ 0 ↔ h x ≤ 0) ∧ (0 ≤ h (Φ t x) ↔ 0 ≤ h x))
    (hΦfix : ∀ᶠ x in 𝓝ˢ (sideZeros (β p) χ 1), ∀ t, Φ t x = x)
    (hΦ1 : ∀ i w, Φ 1 (β p i w) = β p' i w) :
    IsLooseElement Q o F h α (β p') χ z := by
  obtain ⟨hF, θl, ϑl, ψl, θu, ϑu, ψu, hc, hv⟩ := hz
  have h2π := Real.two_pi_pos
  have hα1 : ∀ j, α j 1 = ι (f j (c j, 0)) := fun j => by simpa using hα j 0
  have hβ1 : ∀ q i, β q i 1 = ι (b q i (u i)) := fun q i => by simpa using hβ q i 0
  have hstart : ∀ q ∈ U, ∀ i, b q i (u i) = b p i (u i) := fun q hq i => by
    simpa using hfix q hq i 0 (by simpa using hε)
  have hzero : ∀ x, IsCombingZero F h (ι x) → (∃ j, x = f j (c j, 0)) ∨ (∃ i, x = b p i (u i)) ∨
      ∃ v, ‖v‖ ≤ 1 ∧ χ v = ι x := fun x hx => by
    rcases hF.mem_of_isCombingZero (h0 x) (hc.regular _ (h0 x)) hx with ⟨j, hj⟩ | ⟨i, hi⟩ | h1
    · exact .inl ⟨j, hιj (hj.trans (hα1 j))⟩
    · exact .inr (.inl ⟨i, hιj (hi.trans (hβ1 p i))⟩)
    · exact .inr (.inr h1)
  -- no zeros in the bands and on the moving circles
  have hzf : ∀ j, ∀ x ∈ Ioo (c j) (c j + 1) ×ˢ (univ : Set ℝ), ¬IsCombingZero F h (ι (f j x)) := by
    intro j x hx hzx
    rcases hzero _ hzx with ⟨j', h1⟩ | ⟨i, h1⟩ | ⟨v, hv, h1⟩
    · obtain rfl : j = j' := by_contra fun hne =>
        disjoint_left.1 (hfd hne) ⟨x, rfl⟩ ⟨_, h1.symm⟩
      obtain ⟨-, m, hm⟩ := (hf j).injective_mod _ _ h1.symm
      have h2 : (0 : ℝ) < m := by linarith [hx.1.1]
      have h3 : (m : ℝ) < 1 := by linarith [hx.1.2]
      have h4 : 0 < m := by exact_mod_cast h2
      have h5 : m < 1 := by exact_mod_cast h3
      omega
    · exact hfu i j ⟨x, h1⟩
    · exact hχf v hv j x h1
  have hzb : ∀ i, ∀ q ∈ U, ∀ τ ∈ Ioo 0 (2 * π),
      ¬IsCombingZero F h (ι (b q i (u i + τ / (2 * π)))) := by
    intro i q hq τ hτ hzx
    rcases hzero _ hzx with ⟨j, h1⟩ | ⟨i', h1⟩ | ⟨v, hv, h1⟩
    · exact S.ne_cut hf hq i j _ h1
    · rw [← hstart q hq] at h1
      obtain rfl : i = i' := by_contra fun hne =>
        disjoint_left.1 (hd q hq hne) ⟨_, rfl⟩ ⟨_, h1.symm⟩
      obtain ⟨m, hm⟩ := (b q i).injective_mod _ _ h1.symm
      have h2 : (0 : ℝ) < m := by linarith [div_pos hτ.1 h2π]
      have h3 : (m : ℝ) < 1 := by linarith [(div_lt_one h2π).2 hτ.2]
      have h4 : 0 < m := by exact_mod_cast h2
      have h5 : m < 1 := by exact_mod_cast h3
      omega
    · exact hχb v hv q hq i _ h1
  -- the rotations of the moving circles
  choose ψu₀ hψu₀ hup using hc.upper
  choose ψl₀ hψl₀ hlo using hc.lower
  have hG : ∀ i, ContMDiff 𝓘(ℝ, E × ℝ) (𝓡 3) ∞
      fun x : E × ℝ => ι (b x.1 i (u i + x.2 / (2 * π))) := fun i =>
    hι.comp ((hb i).comp (contDiff_fst.prodMk
      (contDiff_const.add (contDiff_snd.div_const (2 * π)))).contMDiff)
  choose Ω Ψ hΩ hΨ hΩp hrot using fun i => exists_moving_rotation (c := fun q => β q i)
    hc.isFraming hc.contMDiff (hG i) (fun q τ => hβ q i τ) (fun x => h0 _) hU hUo
    (fun q _ τ _ => frameVelocity_ne_zero_of_curve hι hιi (hβ q i) τ) (hzb i)
    (ε := 2 * π * ε) (by positivity) hp (fun q hq τ hτ => congrArg ι (hfix q hq i _ (by
      rwa [abs_div, abs_of_pos h2π, div_lt_iff₀' h2π]))) (hup i).1
  have hβc : ∀ i, Continuous (β p i) := fun i =>
    (hc.isHeegaardDiagram.upper_isEmbedding i).continuous
  have hs : pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α (β p) =
      pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α (β p') := by
    have h1 := pairSign_isotopy (o := o) (H₁ := {p | h p ≤ 0}) (H₂ := {p | 0 ≤ h p}) (α := α)
      (Φ := fun t => Φ t) hΦ.continuous hΦ0 (fun t x hx =>
        ⟨(hside t x).1.2 hx.1, (hside t x).2.2 hx.2⟩) hβc (fun i w =>
          hc.isHeegaardDiagram.upper_subset i (mem_range_self w)) 1 zero_le_one
    simpa only [hΦ1] using h1.symm
  rw [hs] at hv
  have hread : IsReadingElement Q α (β p) θl ϑl ψl θu (fun i τ => Ω i (p, τ))
      (fun i τ => Ψ i (p, τ))
      (signScalar L (pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α (β p')) * z) := by
    obtain ⟨N, lower, upper, n, t, ⟨i, j, s, v, hx, hrest⟩, hval⟩ := hv
    exact ⟨N, lower, upper, n, t, ⟨i, j, s, v, fun x => by
      simpa only [(hΩp (j x) _ (hx x).2.1).1, (hΩp (j x) _ (hx x).2.1).2] using hx x,
      hrest⟩, hval⟩
  have hvalue := isReadingElement_of_stableBlocks Q S oT hc.isFraming hc.contMDiff hι hιj hιi h0 hf
    hfd hb hU.isPreconnected hα hβ hzf (fun j => (hlo j).1) hΩ hΨ hrot hp hp' (hd p hp) (hd p' hp')
    htr htr' hread
  refine ⟨⟨hF.chart, fun v hv i w => ⟨(hF.off v hv i w).1, ?_⟩, hF.lower, ?_⟩, θl, ϑl, ψl, θu,
    fun i τ => Ω i (p', τ), fun i τ => Ψ i (p', τ), ⟨hc.isFraming, ?_, hc.contMDiff, hc.eq_lower,
      hc.eq_upper, hc.regular, hc.lower, fun i => ⟨ψu₀ i, hψu₀ i, hrot i p' hp', (hup i).2.1, ?_⟩⟩,
    hvalue⟩
  · obtain ⟨τ, rfl⟩ := Circle.exp_surjective w
    rw [hβ]
    exact hχb v hv p' hp' i _
  · have h1 := hF.upper.isotopy (.inl rfl) hβc hc.contMDiff (fun x hx h2 => by
      obtain ⟨i, hi⟩ := hc.regular x hx
      exact hi (by rw [frameGradient, h2]; rfl)) hΦ hΦ0 hside hΦfix
    simpa only [hΦ1] using h1
  · have h1 : ∀ x, (h (Φ 1 x) ≤ 0 ↔ h x ≤ 0) ∧ (0 ≤ h (Φ 1 x) ↔ 0 ≤ h x) := hside 1
    have h2 : ∀ {A : Set M}, (∀ x, Φ 1 x ∈ A ↔ x ∈ A) → (Φ 1).toHomeomorph '' A = A :=
      fun {A} hA => subset_antisymm (image_subset_iff.2 fun x hx => (hA x).2 hx) fun x hx => by
        obtain ⟨y, rfl⟩ := (Φ 1).surjective x
        exact ⟨y, (hA y).1 hx, rfl⟩
    have h3 := (hc.isHeegaardDiagram.symm.map_lower (Φ 1).toHomeomorph (h2 fun x => (h1 x).2)
      (h2 fun x => (h1 x).1)).symm
    have h4 : (fun i w => (Φ 1).toHomeomorph (β p i w)) = β p' := funext fun i => funext (hΦ1 i)
    rwa [h4] at h3
  · obtain ⟨κ, hκ, hκ0⟩ := (hup i).2.2
    exact ⟨κ, hκ, by rw [hκ0, hβ1, hβ1, hstart p' hp']⟩

end FurtherProofs.KuperbergFramed
