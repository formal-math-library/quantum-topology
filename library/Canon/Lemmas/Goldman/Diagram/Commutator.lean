/-
The commutator of the lifts of two closed curves in the skein algebra.
-/
import Canon.Lemmas.Goldman.Diagram.Angle
import Canon.Lemmas.Goldman.Diagram.Exchange
import Canon.Lemmas.Goldman.Loops.GenericFamily
import Canon.Lemmas.Skein.CurveLink

/-!
# The commutator of two curves

A diagram has heights that are translates of one cosine on each curve.  The lifts of the two
curves of a diagram are knots whose products in the two orders are the two links in which one
curve is above the other, so their commutator is `A - A⁻¹` times a sum over the crossings.

## Main results

* `Goldman.IsDiagram.comp`: some of the curves of a diagram form a diagram.
* `Goldman.IsDiagram.exists_angle`: a cosine separates the self-crossings.
* `Goldman.IsDiagram.exists_commutator`: the commutator of the lifts.
-/

open scoped Manifold ContDiff
open Set Function Module Real

noncomputable section

namespace Goldman

open FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- **The commutator of the lifts of two curves.**  The lifts of the two curves of a diagram are
knots over them; their commutator in the skein algebra is `A - A⁻¹` times a sum of differences
of smoothings, on which a function given by the products of the values `-G` on the shadows of
components takes the sum of the values of the common points of the curves. -/
theorem IsDiagram.exists_commutator {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    {F : Type*} [TopologicalSpace F] [T2Space F] [PathConnectedSpace F] [ChartedSpace H F]
    [IsManifold J ∞ F] {c : Fin 2 → C^∞⟮𝓡 1, Circle; J, F⟯}
    (h : IsDiagram J fun i => circleCurve (c i)) (o : Manifold.Orientation J F) {x : F}
    {S : Type*} [CommRing S] {G : FundamentalGroup F x → S}
    (hconj : ∀ a g, G (a * g * a⁻¹) = G g) (hinv : ∀ g, G g⁻¹ = G g)
    (Ψ : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) → S)
    (hΨ : ∀ (k : ℕ) (L : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (c : Fin k → C(Circle, F × ℝ)), L.HasCores c → ∀ δ : Fin k → FundamentalGroup F x,
      (∀ i, RepresentsLoop (δ i) (ContinuousMap.fst.comp (c i))) → Ψ L = ∏ i, -G (δ i)) :
    ∃ (K : Fin 2 → Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (κ : Fin 2 → C(Circle, F × ℝ)),
      (∀ i, (K i).HasCores fun _ : Fin 1 => κ i) ∧ (∀ i z, (κ i z).1 = c i z) ∧
      ∀ (R : Type*) [CommRing R] (A : Rˣ),
        ∃ P : List (Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) ×
            Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
          Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (K 0) *
              Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (K 1) -
            Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (K 1) *
              Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (K 0) =
            ((A : R) - ((A⁻¹ : Rˣ) : R)) •
              (P.map fun q => Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A q.1 -
                Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A q.2).sum ∧
          (P.map fun q => Ψ q.1 - Ψ q.2).sum = ∑ p ∈ h.mixedPoints, h.crossValue o G p := by
  classical
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨θ, hθ⟩ := h.exists_angle
  -- heights with the first curve above the second, and the opposite
  let f : ℝ → ℝ := fun t => cos (2 * π * (t - θ))
  have hfs : ContDiff ℝ ∞ f :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hfp : Periodic f 1 := fun t => by
    show cos (2 * π * (t + 1 - θ)) = cos (2 * π * (t - θ))
    rw [show 2 * π * (t + 1 - θ) = 2 * π * (t - θ) + 2 * π by ring, cos_add_two_pi]
  have hf1 : ∀ t, |f t| ≤ 1 := fun t => abs_cos_le_one _
  let g : (Fin 2 → ℝ) → Fin 2 → ℝ → ℝ := fun K i t => K i + f t
  have hg : ∀ K : Fin 2 → ℝ, (∀ i j, i ≠ j → 3 ≤ |K i - K j|) →
      IsHeights (fun i => circleCurve (c i)) (g K) := fun K hK =>
    ⟨fun i => contDiff_const.add hfs, fun i t => congrArg (K i + ·) (hfp t),
      fun i t j t' heq hne he => by
        rcases eq_or_ne i j with rfl | hij
        · exact hθ i t t' heq hne (add_left_cancel he)
        · have h1 := hK i j hij
          rw [show K i - K j = f t' - f t by linarith [show K i + f t = K j + f t' from he]] at h1
          have := abs_sub (f t') (f t)
          linarith [hf1 t, hf1 t']⟩
  have hK01 : ∀ i j : Fin 2, i ≠ j → 3 ≤ |(![3, 0] : Fin 2 → ℝ) i - ![3, 0] j| := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hK10 : ∀ i j : Fin 2, i ≠ j → 3 ≤ |(![0, 3] : Fin 2 → ℝ) i - ![0, 3] j| := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  obtain ⟨r₀, hr₀⟩ := (hg _ hK01).exists_isGap h
  obtain ⟨r₁, hr₁⟩ := (hg _ hK10).exists_isGap h
  set r := min (min r₀ r₁) (1 / 4)
  have hr : 0 < r := lt_min (lt_min hr₀.1 hr₁.1) (by norm_num)
  have hgap₀ := hr₀.mono hr ((min_le_left _ _).trans (min_le_left _ _))
  have hgap₁ := hr₁.mono hr ((min_le_left _ _).trans (min_le_right _ _))
  -- the single curves
  have hd : ∀ i, IsDiagram J fun _ : Fin 1 => circleCurve (c i) := fun i =>
    h.comp (e := fun _ : Fin 1 => i) (injective_of_subsingleton _)
  have hsame : ∀ {i : Fin 2} {a b : Fin 1} {t t' : ℝ}, SameParam i t i t' → SameParam a t b t' :=
    fun {i a b t t'} hs => ⟨Subsingleton.elim _ _, hs.2⟩
  have hh₁ : ∀ i (k : ℝ), IsHeights (fun _ : Fin 1 => circleCurve (c i)) fun _ t => k + f t :=
    fun i k => ⟨fun _ => contDiff_const.add hfs, fun _ t => congrArg (k + ·) (hfp t),
      fun _ t _ t' heq hne he => hθ i t t' heq (fun hs => hne (hsame hs)) (add_left_cancel he)⟩
  have hg₁ : ∀ i (k : ℝ), IsGap (fun _ : Fin 1 => circleCurve (c i)) (fun _ t => k + f t) r :=
    fun i k => ⟨hr, fun a t b t' heq hne => by
      have := hgap₀.2 i t i t' heq (fun hs => hne (hsame hs))
      simp only [g, add_sub_add_left_eq_sub] at this ⊢
      exact this⟩
  let M : Fin 2 → ℝ → Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) := fun i k =>
    ⟨_, 1, _, isBandFamily_liftBands (hd i) (hh₁ i k).contDiff (hh₁ i k).periodic (hg₁ i k), rfl⟩
  let L : ∀ (K : Fin 2 → ℝ), IsHeights (fun i => circleCurve (c i)) (g K) →
      IsGap (fun i => circleCurve (c i)) (g K) r → Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    fun K hK hr => ⟨_, 2, _, isBandFamily_liftBands h hK.contDiff hK.periodic hr, rfl⟩
  have hunion : ∀ (K : Fin 2 → ℝ) hK hr (i j : Fin 2), i ≠ j →
      (L K hK hr : Set (F × ℝ)) = (M i (K i) : Set (F × ℝ)) ∪ (M j (K j) : Set (F × ℝ)) := by
    intro K hK hr i j hij
    show Skein.bandSet _ = Skein.bandSet _ ∪ Skein.bandSet _
    ext p
    constructor
    · rintro ⟨l, s, t, ht, rfl⟩
      rcases eq_or_ne l i with rfl | hl
      · exact Or.inl ⟨0, s, t, ht, rfl⟩
      · obtain rfl : l = j := by
          fin_cases l <;> fin_cases i <;> fin_cases j <;> simp at hij hl ⊢
        exact Or.inr ⟨0, s, t, ht, rfl⟩
    · rintro (⟨-, s, t, ht, rfl⟩ | ⟨-, s, t, ht, rfl⟩)
      · exact ⟨i, s, t, ht, rfl⟩
      · exact ⟨j, s, t, ht, rfl⟩
  have habove : ∀ (i j : Fin 2), ∀ p ∈ (M i 3 : Set (F × ℝ)), ∀ q ∈ (M j 0 : Set (F × ℝ)),
      p.1 = q.1 → q.2 < p.2 := by
    rintro i j _ ⟨-, s, t, ht, rfl⟩ _ ⟨-, s', t', ht', rfl⟩ -
    simp only [liftBands_apply]
    have h1 := abs_le.1 (hf1 s)
    have h2 := abs_le.1 (hf1 s')
    have h3 : r ≤ 1 / 4 := min_le_right _ _
    have h4 := abs_le.1 ht
    have h5 := abs_le.1 ht'
    nlinarith
  let κ : Fin 2 → C(Circle, F × ℝ) := fun i =>
    ⟨fun z => (c i z, (![3, 0] : Fin 2 → ℝ) i + ((Circle.exp (-(2 * π * θ)) * z : Circle) : ℂ).re),
      (c i).contMDiff.continuous.prodMk (by fun_prop)⟩
  refine ⟨fun i => M i ((![3, 0] : Fin 2 → ℝ) i), κ, fun i => ⟨_, isBandFamily_liftBands (hd i)
    (hh₁ i _).contDiff (hh₁ i _).periodic (hg₁ i _), rfl, fun _ s => ?_⟩, fun i z => rfl,
    fun R _ A => ?_⟩
  · refine Prod.ext rfl ?_
    show (![3, 0] : Fin 2 → ℝ) i + ((Circle.exp (-(2 * π * θ)) * Circle.exp (2 * π * s) : Circle) : ℂ).re =
      (![3, 0] : Fin 2 → ℝ) i + f s + r * 0
    rw [← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, mul_zero, add_zero]
    show _ + cos _ = _ + cos _
    ring_nf
  have hiso : ∀ i (a b : ℝ), Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (M i a) =
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (M i b) := fun i a b =>
    Skein.SkeinModule.mk_eq_of_isotopic _ R A (bandIsotopic_of_sameOrder (hd i) (hh₁ i a)
      (hh₁ i b) (hg₁ i a) (hg₁ i b)
      (fun _ t _ t' _ _ hlt => (add_lt_add_iff_left b).2 ((add_lt_add_iff_left a).1 hlt))
      rfl rfl).isotopic
  have hmul₀ : Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (M 0 3) *
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (M 1 0) =
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A
        (L _ (hg _ hK01) hgap₀) :=
    Skein.SkeinAlgebra.mk_mul_mk_of_above o R A (habove 0 1)
      (hunion _ (hg _ hK01) hgap₀ 0 1 Fin.zero_ne_one)
  have hmul₁ : Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (M 1 3) *
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A (M 0 0) =
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A
        (L _ (hg _ hK10) hgap₁) :=
    Skein.SkeinAlgebra.mk_mul_mk_of_above o R A (habove 1 0)
      (hunion _ (hg _ hK10) hgap₁ 1 0 Fin.zero_ne_one.symm)
  obtain ⟨P, hP, hPv⟩ := h.exists_exchange hE o (hg _ hK01) (hg _ hK10)
    (fun t t' _ => by
      have h1 := abs_le.1 (hf1 t); have h2 := abs_le.1 (hf1 t')
      show (0 : ℝ) + f t' < 3 + f t
      linarith)
    (fun t t' _ => by
      have h1 := abs_le.1 (hf1 t); have h2 := abs_le.1 (hf1 t')
      show (0 : ℝ) + f t < 3 + f t'
      linarith)
    (fun i t t' _ _ hlt => (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).1 hlt))
    hgap₀ hgap₁ (L := L _ (hg _ hK01) hgap₀) (L' := L _ (hg _ hK10) hgap₁) rfl rfl hconj hinv Ψ hΨ
    R A
  refine ⟨P, ?_, hPv⟩
  refine (congrArg₂ (· - ·) hmul₀ ?_).trans hP
  exact (congrArg₂ (· * ·) (hiso 1 0 3) (hiso 0 3 0)).trans hmul₁

end Goldman
