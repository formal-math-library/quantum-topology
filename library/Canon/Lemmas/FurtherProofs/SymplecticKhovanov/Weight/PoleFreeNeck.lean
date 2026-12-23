/-
Generic phases and angles have no pole in the middle of a long neck.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckBounds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckPoles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterEnergy
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleNeck

/-!
# Long necks without a pole

Near a pole in the middle of a neck, where the flow of the Hamiltonian field makes the term of the
equation disappear, the solution is a strip with one pole between the submanifold and its push.  On
a long neck such a strip comes from a common point at which the Hamiltonian is not larger than on
the first segment.  For almost all phases and angles this is not the lowest point, and the values at
all other points are too large.

## Main results

* `SymplecticKhovanov.exists_forall_isPoleStrip`: solutions on a neck are strips with a pole.
* `SymplecticKhovanov.exists_forall_le_of_pole`: a bound at the point from which the pole comes.
* `SymplecticKhovanov.IsPoleTarget.exists_forall_ne_pole`: **no pole in the middle of a long neck**.
-/

open Set Filter Function HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith MeasureTheory Metric
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

/-- At the other times the path on the submanifold is multiplication by `i`. -/
theorem _root_.SeidelSmith.IsNeckPath.derivAt_restrictPath {d : ℕ} {Z X : Type*}
    [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z]
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : Z → X}
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] {ψ : Z → P} {Tα Tβ C : Set Z}
    {T : Set ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : ℝ} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hK : IsNeckPath (d := d) p c T C Tα Tβ j ψ K) (hψ : IsKahlerEmbedding (d := d) ψ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (htT : t ∉ T) (x : Z) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    derivAt ψ x (restrictPath j K t x a) = Complex.I • derivAt ψ x a := by
  have h : restrictPath j K t x = complexStructurePath (d := d) Z t x :=
    congrFun (hK.eq_of_notMem_times t ht htT) (j x)
  rw [h]
  exact hψ.2.2 x a

section Strip

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {V B : Set X} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W}
  {Y : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {F : ℝ → X → X} {χ : ℝ → ℝ} {σ : ℝ}
  {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ}

/-- **Solutions on a neck with a pole** are strips with one pole between the submanifold and its
push, if the flow stands still and the structure is complex near the pole. -/
theorem exists_forall_isPoleStrip [FiniteDimensional ℝ W]
    (hconf : IsConfinedPair (F (-σ) '' V) V K e θ gα gβ B)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
      0 < taming e θ (K s x) a)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F))
    (hF0 : ∀ x, F 0 x = x) (hχ : ContinuousOn χ (Icc 0 1)) {b₀ b₁ : ℝ} (hb : b₁ < b₀)
    (hχ0 : ∀ t ∈ Icc 0 b₀, χ t = 0) (hK : ∀ t ∈ Ioo 0 b₀, t < 1 → ∀ x
      (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), derivAt e x (K t x a) = Complex.I • derivAt e x a)
    (c R S : ℝ) (hS : 0 ≤ S) :
    ∃ R' A : ℝ, ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {ℓ : W →L[ℂ] G}
      {ρ a T T' p : ℝ} {v : ℝ × ℝ → X} {r : W} {b : G}, 0 < a → a ≤ b₁ → ρ ≤ b₀ - b₁ → ρ ≤ p →
      IsNeckSolution V K e Y F χ c σ R S T' (a, T) v → S + (p + 1) < T → T + (p + 1) < T' →
      HasSimplePole ℓ (planeForm e fun z => v (z.1, z.2 + T)) a r b →
      IsPoleStrip (F (-σ) '' V) V K e ℓ ρ R' A (Ioo (-p) p) a r b
        fun z => F (-(σ * χ z.1)) (v (z.1, z.2 + T)) := by
  have he := hconf.contMDiff
  have hd₀ : 0 < min 1 (b₀ - b₁) := lt_min one_pos (sub_pos.2 hb)
  have hC : IsCompact (e ⁻¹' closedBall 0 (R / min 1 (b₀ - b₁))) :=
    hconf.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨R₂, hR₂⟩ := (((isCompact_Icc.image_of_continuousOn (f := fun t => -(σ * χ t))
    (hχ.const_mul σ).neg).prod hC).image
      (he.continuous.comp hF.continuous)).isBounded.exists_norm_le
  obtain ⟨A, hA⟩ := hconf.exists_pole_energy_le htame (max R R₂)
  refine ⟨max R R₂, A, fun {G _ _ ℓ ρ a T T' p v r b} ha0 ha hρ hρp hv hST hTT' hr => ?_⟩
  have hadd : ∀ z : ℝ × ℝ, z + (0, T) = (z.1, z.2 + T) := fun z => Prod.ext (add_zero _) rfl
  have hstill : ∀ z : ℝ × ℝ, 0 ≤ z.1 → z.1 ≤ b₀ →
      F (-(σ * χ z.1)) (v (z.1, z.2 + T)) = v (z.1, z.2 + T) := fun z h0 h1 => by
    rw [hχ0 _ ⟨h0, h1⟩, mul_zero, neg_zero, hF0]
  have hdist : ∀ z : ℝ × ℝ, dist (z.1, z.2 + T) (a, T) = dist z (a, 0) := fun z => by
    simp [Prod.dist_eq, Real.dist_eq]
  have hsub : ∀ {I : Set ℝ}, I ⊆ Ioo (-(p + 1)) (p + 1) → ∀ s ∈ I, s + T ∈ Ioo S T' :=
    fun hI s hs => ⟨by linarith [(hI hs).1], by linarith [(hI hs).2]⟩
  -- the solution in the coordinates of the pole
  have hsol : ∀ I : Set ℝ, IsOpen I → (∀ s ∈ I, s + T ∈ Ioo S T') →
      IsStripSolution V (F (-σ) '' V) (fun z => K z.1) (univ ×ˢ I \ {(a, 0)})
        fun z => F (-(σ * χ z.1)) (v (z.1, z.2 + T)) := fun I hI hIT => by
    have h1 := hv.isStripSolution.translate_preimage T
    simp only [hadd] at h1
    refine h1.mono ((isOpen_univ.prod hI).sdiff isClosed_singleton) fun z hz => ?_
    refine ⟨⟨mem_univ _, hIT _ hz.1.2⟩, fun h2 => hz.2 ?_⟩
    have h3 := Prod.ext_iff.1 (mem_singleton_iff.1 h2)
    exact Prod.ext h3.1 (by simpa using h3.2)
  have hnorm : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ {s | s + T ∈ Ioo S T'},
      min 1 (dist z (a, 0)) * ‖e (F (-(σ * χ z.1)) (v (z.1, z.2 + T)))‖ ≤ max R R₂ := by
    intro z hz
    have h1 := hv.norm_le (z.1, z.2 + T) ⟨hz.1, hS.trans hz.2.1.le, hz.2.2.le⟩
    rw [hdist] at h1
    rcases le_or_gt z.1 b₀ with h2 | h2
    · rw [hstill z hz.1.1 h2]
      exact h1.trans (le_max_left _ _)
    · have h3 : min 1 (b₀ - b₁) ≤ min 1 (dist z (a, 0)) := by
        refine min_le_min_left _ (le_trans ?_ (le_max_left _ _))
        rw [Real.dist_eq]
        exact le_trans (by linarith) (le_abs_self _)
      have h4 : ‖e (v (z.1, z.2 + T))‖ ≤ R / min 1 (b₀ - b₁) := by
        rw [le_div_iff₀ hd₀, mul_comm]
        exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h1
      have h5 := hR₂ _ (mem_image_of_mem _ (mk_mem_prod (mem_image_of_mem _ hz.1)
        (show v (z.1, z.2 + T) ∈ _ from mem_closedBall_zero_iff.2 h4)))
      exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans
        (h5.trans (le_max_right _ _))
  have hp : ∀ s ∈ Ioo (-p) p, s + T ∈ Ioo S T' :=
    hsub (Ioo_subset_Ioo (by linarith) (by linarith))
  refine ⟨hsol _ isOpen_Ioo hp, fun z hz => hnorm z ⟨hz.1, hp _ hz.2⟩, ?_, ?_, ?_⟩
  · refine hA {s | s + T ∈ Ioo S T'} a _ (hsol _ (isOpen_Ioo.preimage (continuous_add_const T))
      fun s hs => hs) hnorm (-p) p fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro z hz
    have h1 : ‖z - a‖ < ρ := mem_ball_iff_norm.1 hz.1.1
    have h2 := abs_le.1 (Complex.abs_re_le_norm (z - a))
    have h3 := abs_le.1 (Complex.abs_im_le_norm (z - a))
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
    refine (differentiableAt_planeForm he (hsol _ isOpen_Ioo hp) (z := z) ⟨⟨⟨mem_univ _, ?_⟩, ?_⟩,
      hz.1.2, mem_univ _⟩ fun b => hK _ ⟨hz.1.2.1, ?_⟩ hz.1.2.2 _ b).differentiableWithinAt
    · exact ⟨by simpa using (by linarith : -p < z.im), by simpa using (by linarith : z.im < p)⟩
    · intro h4
      have h5 := Prod.ext_iff.1 (mem_singleton_iff.1 h4)
      exact hz.2 (Complex.ext (by simpa using h5.1) (by simpa using h5.2))
    · simpa using (by linarith : z.re < b₀)
  · have h1 : ∀ᶠ z : ℂ in 𝓝[≠] (a : ℂ), planeForm e (fun z => v (z.1, z.2 + T)) z =
        planeForm e (fun z => F (-(σ * χ z.1)) (v (z.1, z.2 + T))) z := by
      refine nhdsWithin_le_nhds (Filter.mem_of_superset ((isOpen_Ioo.preimage
        Complex.continuous_re).mem_nhds (show (a : ℂ).re ∈ Ioo 0 b₀ from ?_)) fun z hz => ?_)
      · rw [Complex.ofReal_re]
        exact ⟨ha0, ha.trans_lt hb⟩
      · exact congrArg e (hstill (Complex.equivRealProdCLM z) hz.1.le hz.2.le).symm
    exact ⟨hr.residue.congr' (h1.mono fun z hz => by rw [hz]),
      hr.regular.congr' (h1.mono fun z hz => by rw [hz])⟩


/-- **A pole in the middle of a long neck** bounds the Hamiltonian at one of the points from which
the strips with a pole come. -/
theorem exists_forall_le_of_pole [FiniteDimensional ℂ W] {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {H : X → ℝ} (he : IsKahlerEmbedding (d := d) e)
    (hV : IsExactSubset (d := d) e V) (hVf : GLUB.IsFlattened (d := d) V) (hVc : IsClosed V)
    (hH : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ H) (hF : IsSymplecticFlow (d := d) e F)
    (hFY : ∀ t p, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => F t p) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Y (F t p))))
    (hYH : ∀ p (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) p),
      symplecticForm (derivAt e p (Y p)) (derivAt e p a) = derivAt H p a)
    (hχ : ContDiff ℝ ∞ χ) (hχ' : MonotoneOn χ (Icc 0 1)) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hχ0 : ∀ t ∈ Icc 0 b₀, χ t = 0) (hχ1 : χ 1 = 1) (R c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ₀ > 0, ∀ σ ∈ Ioc 0 κ₀, ∀ S, 0 ≤ S → S * σ ≤ κ₀ →
      ∀ {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {B : Set X},
      IsConfinedPair (F (-σ) '' V) V K e θ gα gβ B →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
        0 < taming e θ (K s x) a) →
      (∀ t ∈ Ioo 0 b₀, t < 1 → ∀ x (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
        derivAt e x (K t x a) = Complex.I • derivAt e x a) →
      ∀ {ℓ : W →L[ℂ] G} {a : ℝ × ℝ}, a.2 ∈ Ioo 0 b₀ → a.2 < 1 →
      ∀ {D : Set ((ℝ × ℝ) × W × G)} {Q : Set X}, IsClosed D → (∀ q ∈ Q, Y q = 0) →
      (∀ ρ R' A r b w, 0 < ρ → IsPoleStrip (F (-σ) '' V) V K e ℓ ρ R' A univ a.2 r b w →
        (a, r, b) ∈ D → ∀ q ∈ F (-σ) '' V ∩ V, (∀ ε > 0, ∃ T, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-T),
          dist (e (w z)) (e q) < ε) → q ∈ Q) →
      ∃ T₀ > 0, ∀ᶠ a' in 𝓝 a, ∀ {v m T T' r b},
        IsNeckSolution V K e Y F χ c σ R S T' (a'.2, T) v → S + T₀ ≤ T → T + T₀ ≤ T' →
        (∀ t ∈ Icc (0 : ℝ) 1, H (v (t, 0)) ≤ m ∧
          ‖fderivWithin ℝ (fun z => e (v z)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (1, 0)‖ ^ 2 ≤ κ₀) →
        (a', r, b) ∈ D → HasSimplePole ℓ (planeForm e fun z => v (z.1, z.2 + T)) a'.2 r b →
        ∃ q ∈ Q, H q ≤ m + δ := by
  have hfin : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have hχ00 : χ 0 = 0 := hχ0 0 ⟨le_rfl, hb₀.le⟩
  obtain ⟨c₁, hc₁, hc, ⟨k, hk⟩, hχc, hHc⟩ := exists_neck_constant he hV hVf hVc hH hYH hχ c R
  obtain ⟨κ₀, hκ₀, hneck⟩ := exists_forall_pole_neck (G := G) he.1.contMDiff hH hYH hF.contMDiff
    hF.zero hF.add (fun a x => (congrArg (fun L : ℝ →L[ℝ] (Fin d → ℂ) => L 1)
      (hFY a x).mfderiv).trans (one_smul ℝ (Y (F a x) : Fin d → ℂ))) hχ hχ00 hχ1 hk hc₁ hδ
  refine ⟨κ₀, hκ₀, fun σ hσ S hS hSσ K θ gα gβ B hconf htame hK ℓ a ha ha1 D Q hD hQY hQ => ?_⟩
  set b₁ := (a.2 + b₀) / 2 with hb₁
  have hb : b₁ < b₀ := by linarith [ha.2]
  have hab : a.2 < b₁ := by linarith [ha.2]
  obtain ⟨R', A, hstrip⟩ := exists_forall_isPoleStrip (Y := Y) hconf htame hF.contMDiff hF.zero
    hχ.continuous.continuousOn hb hχ0 hK c R S hS
  obtain ⟨T₀, hT₀, hev⟩ := hneck σ hσ S hS hSσ hconf htame (ℓ := ℓ) (ρ := b₀ - b₁)
    (R := R') (A := A) (a := a) (sub_pos.2 hb) ⟨ha.1, ha1⟩ hD hQY fun r b v hv hrb q hq hlim =>
      hQ _ _ _ r b v (sub_pos.2 hb) hv hrb q hq hlim
  refine ⟨T₀ + b₀ + 3, by positivity, ?_⟩
  filter_upwards [hev, continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds
    (show a.2 ∈ Ioo 0 b₁ from ⟨ha.1, hab⟩))] with a' h1 h2 v m T T' r b hv hST hTT' hm hrb hpole
  have hb1 : 0 < b₁ := ha.1.trans hab
  have hT1 : 0 < T - 1 := by linarith
  have hd : ∀ z ∈ timeRect 0 (T - 1), 1 ≤ dist z (a'.2, T) := fun z hz => by
    refine le_trans ?_ (le_max_right _ _ : |z.2 - T| ≤ dist z (a'.2, T))
    rw [abs_sub_comm]
    exact le_trans (by linarith [hz.2.2]) (le_abs_self _)
  obtain ⟨J, κ, U, hU, hTU, hvB, hbd, hκ⟩ := hv.exists_bounds hσ.1 (by linarith) hd hc hχc hHc
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ U := fun t ht => hTU ⟨ht, le_rfl, hT1.le⟩
  obtain ⟨q, hq, hle⟩ := h1 hU (by linarith) hTU hvB hbd hκ (I := Ioo (-(T₀ + b₀ + 1))
    (T₀ + b₀ + 1)) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hrb
    (hstrip h2.1 h2.2.le le_rfl (by linarith) hv (by linarith) (by linarith) hpole)
    (hU.integral_rectDeriv_le h0 he.1.contMDiff (by linarith) fun t ht => (hm t ht).2)
  exact ⟨q, hq, hle.trans (add_le_add_left (hU.integral_mul_le h0 hH.continuous hχ hχ' hχ00 hχ1
    fun t ht => (hm t ht).1) δ)⟩

end Strip

variable {n N : ℕ} {M Z X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X]
  {ι : M → Slice n} {κ : Z → Slice n} {j : M → X} {i : Z → X} {s : ℝ}
  {μ : Fin (2 * n) → ℂ} {V : Set (M × (Fin N → ℂ))} {H : M × (Fin N → ℂ) → ℝ}
  {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)}
  {Y : ∀ p : M × (Fin N → ℂ), TangentSpace 𝓘(ℝ, Fin (2 * n + N) → ℂ) p}
  {χ : ℝ → ℝ} {deg : M × (Fin N → ℂ) → ℤ} {q₀ : M × (Fin N → ℂ)}

/-- **No pole in the middle of a long neck**, for a generic phase and angle. -/
theorem IsPoleTarget.exists_forall_ne_pole [T2Space X] [SecondCountableTopology X]
    (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) (hμ : Injective μ)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ)) (hs : 0 < s)
    (hV : IsExactSubset (d := 2 * n + N) (planesEmbedding s N ι) V)
    (hVf : GLUB.IsFlattened (d := 2 * n + N) V) (hVc : IsClosed V)
    (hH : ContMDiff 𝓘(ℝ, Fin (2 * n + N) → ℂ) 𝓘(ℝ, ℝ) ∞ H)
    (hF : IsSymplecticFlow (d := 2 * n + N) (planesEmbedding s N ι) F)
    (hFY : ∀ t p, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (2 * n + N) → ℂ) (fun t => F t p) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Y (F t p))))
    (hYH : ∀ p (a : TangentSpace 𝓘(ℝ, Fin (2 * n + N) → ℂ) p), symplecticForm
      (derivAt (planesEmbedding s N ι) p (Y p)) (derivAt (planesEmbedding s N ι) p a) =
        derivAt H p a)
    (hχ : ContDiff ℝ ∞ χ) (hχ' : MonotoneOn χ (Icc 0 1)) (hχ0 : ∀ t ∈ Icc (0 : ℝ) (3 / 5), χ t = 0)
    (hχ1 : χ 1 = 1)
    (hE : ∀ k, rootValue μ (ι q₀.1) k 0 ≠ 0) (R c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ₀ > 0, ∀ σ ∈ Ioc 0 κ₀, ∀ S, 0 ≤ S → S * σ ≤ κ₀ → ∀ {c' K},
      IsRegularPush hs hι j c' V F σ deg K → (∀ q ∈ F (-σ) '' V ∩ V, Y q = 0 ∧ deg q₀ ≤ deg q) →
      q₀ ∈ F (-σ) '' V ∩ V → ∀ {w : ℝ → ℂ}, ContDiff ℝ ∞ w → (∀ t ∈ Ioo (0 : ℝ) 1, w t ≠ 0) →
      ∀ᵐ a : ℝ × ℝ, a.2 ∈ Ioo (2 / 5 : ℝ) (3 / 5) → ∃ T₀ > 0, ∀ᶠ a' in 𝓝 a, ∀ v m T T',
        IsNeckSolution V (restrictPath (Prod.map j id) K) (planesEmbedding s N ι) Y F χ c σ R S T'
          (a'.2, T) v → S + T₀ ≤ T → T + T₀ ≤ T' →
        (∀ t ∈ Icc (0 : ℝ) 1, H (v (t, 0)) ≤ m ∧ ‖fderivWithin ℝ (fun z =>
          planesEmbedding s N ι (v z)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (1, 0)‖ ^ 2 ≤ κ₀) →
        (∀ q ∈ F (-σ) '' V ∩ V, q ≠ q₀ → m + δ < H q) →
        ∀ (u : ℂ → X × (Fin N → ℂ)) (r : ℂ) (x : ℝ), ContinuousAt u ⟨a'.2, T⟩ →
          (u ⟨a'.2, T⟩).1 ∉ range j →
          (∀ᶠ z in 𝓝[≠] (⟨a'.2, T⟩ : ℂ), u z = Prod.map j id (v (Complex.equivRealProdCLM z))) →
          HasDerivAt (fun z => extend i (fun z => poleFunction n (κ z)) 0 (u z).1) r⁻¹ ⟨a'.2, T⟩ →
          0 < x → r * w a'.2 ≠ x * (1 + a'.1 * Complex.I) := by
  have he := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  obtain ⟨κ₀, hκ₀, hneck⟩ := exists_forall_le_of_pole (G := (Fin (2 * n) → Fin 2 → ℂ) ×
    EuclideanSpace ℂ (Fin N)) he hV hVf hVc hH hF hFY hYH hχ hχ' (by norm_num) hχ0 hχ1 R c hδ
  refine ⟨κ₀, hκ₀, fun σ hσ S hS hSσ c' K hK hdeg hq₀ w hw hw0 => ?_⟩
  obtain ⟨gα, gβ, hν, hd⟩ := hK.exists_hasDegrees
  obtain ⟨C, hC⟩ := hK.exists_isNeckPath
  obtain ⟨ϑ, kα, kβ, B, hconf, htame⟩ := hK.exists_isConfinedPair
  filter_upwards [h.ae_forall_ne_of_isPoleStrip hn hμ hι hκ hY hZ hs (p := 4) (by norm_num)
    (by norm_num) hK.isStraightPair hC hν hd hq₀ (fun q hq => (hdeg q hq).2) hE hconf htame hw hw0]
    with a ha ha2
  have ha0 : 0 < a.2 := by linarith [ha2.1]
  have ha1 : a.2 < 1 := by linarith [ha2.2]
  obtain ⟨T₀, hT₀, hev⟩ := hneck σ hσ S hS hSσ hconf htame (fun t ht ht1 =>
      hC.derivAt_restrictPath he ⟨ht.1.le, ht1.le⟩ fun h2 => by linarith [ht.2, h2.1])
    (ℓ := firstRow μ N) ⟨ha0, ha2.2⟩ ha1 (isClosed_poleRays hn hμ hw.continuous)
    (Q := {q | q ∈ F (-σ) '' V ∩ V ∧ q ≠ q₀}) (fun q hq => (hdeg q hq.1).1)
    fun ρ R' A r b v hρ hv hrb q hq hlim => ⟨hq, ha ⟨ha0, ha1⟩ ρ R' A r b v hρ hv hrb q hlim⟩
  refine ⟨T₀, hT₀, hev.mono fun a' h1 v m T T' hv hST hTT' hm hlow u r x hu huj huv hur hx hrw =>
    ?_⟩
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, mul_eq_zero] at hrw
    refine hrw.elim (fun h3 => hx.ne' (by exact_mod_cast h3)) fun h3 => ?_
    simpa using congrArg Complex.re h3
  rw [Complex.mk_eq_add_mul_I] at hu huj huv hur
  have h2 : Tendsto (fun z : ℂ => z + T * Complex.I) (𝓝[≠] (a'.2 : ℂ))
      (𝓝[≠] (a'.2 + T * Complex.I)) :=
    (continuous_add_const _).continuousWithinAt.tendsto_nhdsWithin fun z hz => by simpa using hz
  obtain ⟨r₁, b₁, hpole, hdata⟩ := h.exists_isPoleData (c := s) (N := N)
    (v := fun z => v (z.re, z.im + T)) hn hY hκ hZ
    (ContinuousAt.comp (f := fun z : ℂ => z + T * Complex.I) hu (by fun_prop)) huj
    ((h2.eventually huv).mono fun z hz => by simpa using hz) (hur.comp_add_const _ _) hr
  obtain ⟨q, hq, hle⟩ := h1 hv hST hTT' hm ⟨r, x, hx.le, hrw, hdata⟩ hpole
  exact (hlow q hq.1 hq.2).not_ge hle

end SymplecticKhovanov
