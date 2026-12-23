/-
A stack of holes is inserted into a cylinder of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.InsertedHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PolarNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SumExchange
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.DisjointParts

/-!
# Inserted stacks of holes

A twisted space contains a cylinder with holes over the product of a surface and a circle.  Another
one is such a cylinder which is closed up by a neck.  The first space is cut in a slice of its
cylinder, the second one in its neck, and they are joined crosswise.  The result is connected and
contains a cylinder with the holes of both.

## Main results

* `FurtherProofs.PropertyP.IsStack.exists_insertion`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {K : SurfaceNeck} {J : K × ℝ → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]} {a b : N → ℂ}
  {L₁ L₀ : List (ℝ × (N → ℂ))} {s ε c : ℝ}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
  {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)}

/-- The new cylinder without its two slices is a part of a piece which contains both old ones. -/
theorem IsStack.exists_insertedMap (H : IsStack a b (L₁ ++ insertedHoles L₀ s (ε / c)))
    (H₁ : IsStack a b L₁) (H₀ : IsStack a b L₀)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1)
    (hL₁ : IsSquareTimes univ (fun _ => 1) fun y => (L₁.map fun h => h.2 y).prod)
    (hL₀ : IsSquareTimes univ (fun _ => 1) fun y => (L₀.map fun h => h.2 y).prod)
    (hs : 0 ≤ s) (hε : 0 < ε) (hc : 0 < c) (hc1 : c ≤ 1)
    (hs₁ : ∀ h ∈ L₁, h.1 ≤ s)
    (hs₀ : ∀ h ∈ insertedHoles L₀ s (ε / c), s ≤ h.1 ∧ h.1 ≤ s + 2 * (ε / c))
    {Z : Piece (Fin 2 → ℤˣ) pairTwist} {w : Z → ℍ[ℝ]}
    {f₁ : (H₁.cylinder hf).piece.relabel σ → Z} {f₀ : (H₀.cylinder hf).piece.relabel σ → Z}
    (hf₁ : Piece.IsPart f₁) (hf₀ : Piece.IsPart f₀)
    (hf₁w : Piece.CarriesField f₁ (fun x => v ((H₁.cylinder hf).base x).2) w)
    (hf₀w : Piece.CarriesField f₀ (fun x => v ((H₀.cylinder hf).base x).2) w)
    (hff : ∀ x y, f₁ x ≠ f₀ y) {k₁ k₀ : K.piece → Z} (hk₁ : Piece.IsPart k₁) (hk₀ : Piece.IsPart k₀)
    (hk₁p : K.IsPolar J (H₁.cylinder hf).base f₁ k₁ univ s ε)
    (hk₀p : K.IsPolar J (H₀.cylinder hf).base f₀ k₀ (Iio 1) 1 c)
    (hk₀p' : K.IsPolar J (H₀.cylinder hf).base f₀ k₀ (Ioi 1) (-1) c)
    {n₀ n₁ : K.piece → (H.cylinder hf).piece.relabel σ} (hn₀ : Piece.IsPart n₀)
    (hn₁ : Piece.IsPart n₁)
    (hn₀b : ∀ x, (H.cylinder hf).base (n₀ x) = annulusMap J s ε (K.base x))
    (hn₁b : ∀ x, (H.cylinder hf).base (n₁ x) = annulusMap J (s + 2 * (ε / c)) ε (K.base x))
    {U : Opens ((H.cylinder hf).piece.relabel σ)} (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U)
    (hUt : ∀ x, x ∈ U ↔
      ((H.cylinder hf).base x).1 ≠ s ∧ ((H.cylinder hf).base x).1 ≠ s + 2 * (ε / c)) :
    ∃ (g : Fin 2 → ℤˣ) (m : ((H.cylinder hf).piece.relabel σ).restrict U hU → Z),
      Piece.IsPart m ∧ Piece.CarriesField m (fun x : U => v ((H.cylinder hf).base x.1).2) w ∧
      (∀ x (h : n₀ x ∈ U), (‖K.plane x‖ < 1 → m ⟨n₀ x, h⟩ = k₁ x) ∧
        (1 < ‖K.plane x‖ → m ⟨n₀ x, h⟩ = k₀ x)) ∧
      (∀ x (h : g • n₁ x ∈ U), (‖K.plane x‖ < 1 → m ⟨g • n₁ x, h⟩ = k₀ x) ∧
        (1 < ‖K.plane x‖ → m ⟨g • n₁ x, h⟩ = k₁ x)) ∧
      (∀ x, ((H.cylinder hf).base x.1).1 < s →
        ∃ y, f₁ y = m x ∧ (H₁.cylinder hf).base y = (H.cylinder hf).base x.1) ∧
      ∀ x, (∃ y, f₁ y = m x ∧ ((H₁.cylinder hf).base y).1 ≠ s) ∨ ∃ y, f₀ y = m x := by
  have hr : 0 < ε / c := div_pos hε hc
  have hεr : ε ≤ ε / c := (le_div_iff₀ hc).2 (mul_le_of_le_one_right hε.le hc1)
  -- the parts
  have ht : Continuous fun x : (H.cylinder hf).piece.relabel σ => ((H.cylinder hf).base x).1 :=
    continuous_fst.comp HoledCylinder.contMDiff_base.continuous
  have htG : ∀ (g : Fin 2 → ℤˣ) (x : (H.cylinder hf).piece.relabel σ),
      (H.cylinder hf).base (g • x) = (H.cylinder hf).base x := fun g x =>
    HoledCylinder.base_smul (σ g) (show (H.cylinder hf).piece from x)
  obtain ⟨O, hOt⟩ : ∃ O : Fin 3 → Opens ((H.cylinder hf).piece.relabel σ), ∀ i x, x ∈ O i ↔
      ((H.cylinder hf).base x).1 ∈ (![Iio s, Ioo s (s + 2 * (ε / c)), Ioi (s + 2 * (ε / c))] :
        Fin 3 → Set ℝ) i :=
    ⟨fun i => ⟨{x | ((H.cylinder hf).base x).1 ∈ _}, IsOpen.preimage ht (by
      fin_cases i
      exacts [isOpen_Iio, isOpen_Ioo, isOpen_Ioi])⟩, fun i x => Iff.rfl⟩
  have hO : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ O i, g • x ∈ O i := fun i g x hx => by
    rw [hOt] at hx ⊢
    rwa [htG]
  obtain ⟨μ₀, hμ₀, hμ₀v, hμ₀b⟩ := H.exists_map_before H₁ hv hv1 (fun h hh => (hs₀ h hh).1) (hO 0)
    fun x hx => (hOt 0 x).1 hx
  obtain ⟨μ₁, hμ₁, hμ₁v, hμ₁b⟩ := H.exists_map_between H₀ hv hv1 hL₁ hr hs₁ (hO 1)
    fun x hx => (hOt 1 x).1 hx
  obtain ⟨μ₂, hμ₂, hμ₂v, hμ₂b⟩ := H.exists_map_after H₁ hv hv1 hL₁
    (by simpa [insertedHoles, Function.comp_def] using hL₀)
    (by linarith : 0 ≤ 2 * (ε / c)) (by linarith) hs₁ (fun h hh => (hs₀ h hh).2) (hO 2)
    fun x hx => (hOt 2 x).1 hx
  -- the halves of the slices
  have hpos : ∀ x : K.piece, 0 < ‖K.plane x‖ := fun x =>
    norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)
  have hlt : ∀ x : K.piece, ‖K.plane x‖ ∈ Iio 1 → -ε < ε * Real.log ‖K.plane x‖ ∧
      ε * Real.log ‖K.plane x‖ < 0 := fun x hx =>
    ⟨by nlinarith [(SurfaceNeck.log_norm_plane_mem x).1], mul_neg_of_pos_of_neg hε
      (Real.log_neg (hpos x) hx)⟩
  have hgt : ∀ x : K.piece, ‖K.plane x‖ ∈ Ioi 1 → 0 < ε * Real.log ‖K.plane x‖ ∧
      ε * Real.log ‖K.plane x‖ < ε := fun x hx =>
    ⟨mul_pos hε (Real.log_pos hx), by nlinarith [(SurfaceNeck.log_norm_plane_mem x).2]⟩
  have h00 : ∀ x, ‖K.plane x‖ ∈ Iio 1 → n₀ x ∈ O 0 := fun x hx => by
    rw [hOt, hn₀b]
    show s + ε * Real.log ‖K.plane x‖ < s
    linarith [hlt x hx]
  have h01 : ∀ x, ‖K.plane x‖ ∈ Ioi 1 → n₀ x ∈ O 1 := fun x hx => by
    rw [hOt, hn₀b]
    show s + ε * Real.log ‖K.plane x‖ ∈ Ioo s (s + 2 * (ε / c))
    constructor <;> linarith [hgt x hx]
  have h11 : ∀ x, ‖K.plane x‖ ∈ Iio 1 → n₁ x ∈ O 1 := fun x hx => by
    rw [hOt, hn₁b]
    show s + 2 * (ε / c) + ε * Real.log ‖K.plane x‖ ∈ Ioo s (s + 2 * (ε / c))
    constructor <;> linarith [hlt x hx]
  have h12 : ∀ x, ‖K.plane x‖ ∈ Ioi 1 → n₁ x ∈ O 2 := fun x hx => by
    rw [hOt, hn₁b]
    show s + 2 * (ε / c) < s + 2 * (ε / c) + ε * Real.log ‖K.plane x‖
    linarith [hgt x hx]
  have hb₁ := HoledCylinder.exists_smul_eq_of_base_eq hf₁
  have hb₀ := HoledCylinder.exists_smul_eq_of_base_eq hf₀
  obtain ⟨g₀, hg₀⟩ := SurfaceNeck.IsPolar.exists_smul_eq (S := Iio 1)
    (P := (H₁.cylinder hf).piece.relabel σ)
    (fun x _ => hk₁p x trivial) hb₁ hf₁ hk₁ ordConnected_Iio isOpen_Iio hn₀ hμ₀ h00
    fun x hx => (hμ₀b _).trans (hn₀b x)
  obtain ⟨g₁, hg₁⟩ := SurfaceNeck.IsPolar.exists_smul_eq
    (P := (H₀.cylinder hf).piece.relabel σ) hk₀p' hb₀ hf₀ hk₀ ordConnected_Ioi isOpen_Ioi hn₀ hμ₁
    h01
    fun x hx => (hμ₁b _).trans (by
      rw [hn₀b]
      refine Prod.ext ?_ rfl
      show (ε / c)⁻¹ * (s + ε * Real.log ‖K.plane x‖ - s) - 1 = -1 + c * Real.log ‖K.plane x‖
      field_simp
      ring)
  obtain ⟨g₂, hg₂⟩ := SurfaceNeck.IsPolar.exists_smul_eq
    (P := (H₀.cylinder hf).piece.relabel σ) hk₀p hb₀ hf₀ hk₀ ordConnected_Iio isOpen_Iio hn₁ hμ₁ h11
    fun x hx => (hμ₁b _).trans (by
      rw [hn₁b]
      refine Prod.ext ?_ rfl
      show (ε / c)⁻¹ * (s + 2 * (ε / c) + ε * Real.log ‖K.plane x‖ - s) - 1 =
        1 + c * Real.log ‖K.plane x‖
      field_simp
      ring)
  obtain ⟨g₃, hg₃⟩ := SurfaceNeck.IsPolar.exists_smul_eq (S := Ioi 1)
    (P := (H₁.cylinder hf).piece.relabel σ)
    (fun x _ => hk₁p x trivial) hb₁ hf₁ hk₁ ordConnected_Ioi isOpen_Ioi hn₁ hμ₂ h12
    fun x hx => (hμ₂b _).trans (by
      rw [hn₁b]
      refine Prod.ext ?_ rfl
      show s + 2 * (ε / c) + ε * Real.log ‖K.plane x‖ - 2 * (ε / c) = s + ε * Real.log ‖K.plane x‖
      ring)
  -- the three parts are put together
  have hs₁' : ∀ g : Fin 2 → ℤˣ, Piece.IsPart fun x : (H₁.cylinder hf).piece.relabel σ => g • x :=
    fun g => (Piece.isEmbedding_smul _ g).isPart
  have hs₀' : ∀ g : Fin 2 → ℤˣ, Piece.IsPart fun x : (H₀.cylinder hf).piece.relabel σ => g • x :=
    fun g => (Piece.isEmbedding_smul _ g).isPart
  have hv₁ : ∀ g : Fin 2 → ℤˣ, Piece.CarriesField
      (fun x : (H₁.cylinder hf).piece.relabel σ => g • x)
      (fun x => v ((H₁.cylinder hf).base x).2) (fun x => v ((H₁.cylinder hf).base x).2) := fun g =>
    (Piece.isEmbedding_smul _ g).carriesField fun x =>
      congrArg (fun q => v q.2) (HoledCylinder.base_smul (σ g) (show (H₁.cylinder hf).piece from x))
  have hv₀ : ∀ g : Fin 2 → ℤˣ, Piece.CarriesField
      (fun x : (H₀.cylinder hf).piece.relabel σ => g • x)
      (fun x => v ((H₀.cylinder hf).base x).2) (fun x => v ((H₀.cylinder hf).base x).2) := fun g =>
    (Piece.isEmbedding_smul _ g).carriesField fun x =>
      congrArg (fun q => v q.2) (HoledCylinder.base_smul (σ g) (show (H₀.cylinder hf).piece from x))
  have hb₁' : ∀ (g : Fin 2 → ℤˣ) (x : (H₁.cylinder hf).piece.relabel σ),
      (H₁.cylinder hf).base (g • x) = (H₁.cylinder hf).base x := fun g x =>
    HoledCylinder.base_smul (σ g) (show (H₁.cylinder hf).piece from x)
  let h := g₁⁻¹ * g₂
  have p₀ := (hs₁' g₀).comp hμ₀
  have p₁ := (hs₀' g₁).comp hμ₁
  have p₂ := (hs₁' (g₃ * h⁻¹)).comp hμ₂
  have ht₀ : ∀ x, (H₁.cylinder hf).base (g₀ • μ₀ x) = (H.cylinder hf).base x.1 := fun x =>
    (hb₁' _ _).trans (hμ₀b x)
  have ht₂ : ∀ x, s < ((H₁.cylinder hf).base ((g₃ * h⁻¹) • μ₂ x)).1 := fun x => by
    have h1 : s + 2 * (ε / c) < ((H.cylinder hf).base x.1).1 := (hOt 2 _).1 x.2
    refine lt_of_lt_of_eq ?_ (congrArg Prod.fst ((hb₁' _ _).trans (hμ₂b x))).symm
    exact lt_sub_iff_add_lt.2 h1
  have h02 : ∀ x y, f₁ (g₀ • μ₀ x) ≠ f₁ ((g₃ * h⁻¹) • μ₂ y) := fun x y hxy => by
    have h1 : ((H.cylinder hf).base x.1).1 < s := (hOt 0 _).1 x.2
    refine lt_asymm h1 ((ht₂ y).trans_eq ?_)
    exact congrArg Prod.fst
      ((congrArg (H₁.cylinder hf).base (hf₁.injective hxy)).symm.trans (ht₀ x))
  obtain ⟨m, hm, hmw, hm0, hm1, hm2⟩ := Piece.exists_map_of_levels
    (W := (H.cylinder hf).piece.relabel σ)
    (t := fun x : (H.cylinder hf).piece.relabel σ => ((H.cylinder hf).base x).1)
    (s := fun x => v ((H.cylinder hf).base x).2) (s' := w) hU (by linarith : s < s + 2 * (ε / c))
    (hOt 0) (hOt 1) (hOt 2) hUt (hf₁.comp p₀) (hf₀.comp p₁) (hf₁.comp p₂)
    (fun x y => hff _ _) h02 (fun x y hxy => hff _ _ hxy.symm)
    (hf₁w.comp ((hv₁ g₀).comp hμ₀v (hs₁' g₀) hμ₀) hf₁ p₀)
    (hf₀w.comp ((hv₀ g₁).comp hμ₁v (hs₀' g₁) hμ₁) hf₀ p₁)
    (hf₁w.comp ((hv₁ (g₃ * h⁻¹)).comp hμ₂v (hs₁' _) hμ₂) hf₁ p₂)
  have hsm : ∀ (g : Fin 2 → ℤˣ) x, f₁ (g • x) = g • f₁ x := hf₁.map_smul
  have hsm' : ∀ (g : Fin 2 → ℤˣ) x, f₀ (g • x) = g • f₀ x := hf₀.map_smul
  refine ⟨h, m, hm, hmw, fun x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    fun x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    fun ⟨x, hx⟩ h1 => ⟨_, (hm0 x ((hOt 0 x).2 h1) hx).symm, ht₀ _⟩, fun x => ?_⟩
  · exact (hm0 _ (h00 x h1) hx).trans ((hsm _ _).trans (hg₀ x h1).symm)
  · exact (hm1 _ (h01 x h1) hx).trans ((hsm' _ _).trans (hg₁ x h1).symm)
  · refine (hm1 _ (hO 1 h _ (h11 x h1)) hx).trans ((hsm' _ _).trans ?_)
    rw [hg₂ x h1]
    have h2 : μ₁ ⟨h • n₁ x, hO 1 h _ (h11 x h1)⟩ = h • μ₁ ⟨n₁ x, h11 x h1⟩ :=
      hμ₁.map_smul h ⟨n₁ x, h11 x h1⟩
    rw [h2, hsm', smul_smul, mul_inv_cancel_left]
  · refine (hm2 _ (hO 2 h _ (h12 x h1)) hx).trans ((hsm _ _).trans ?_)
    rw [hg₃ x h1]
    have h2 : μ₂ ⟨h • n₁ x, hO 2 h _ (h12 x h1)⟩ = h • μ₂ ⟨n₁ x, h12 x h1⟩ :=
      hμ₂.map_smul h ⟨n₁ x, h12 x h1⟩
    rw [h2, hsm, smul_smul, inv_mul_cancel_right]
  · obtain ⟨x, hx⟩ := x
    obtain ⟨h1, h2⟩ := (hUt x).1 hx
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · have h4 := (hOt 0 x).2 h3
      exact .inl ⟨_, (hm0 x h4 hx).symm, (congrArg Prod.fst (ht₀ _)).trans_ne h1⟩
    rcases lt_or_gt_of_ne h2 with h4 | h4
    · have h5 := (hOt 1 x).2 ⟨h3, h4⟩
      exact .inr ⟨_, (hm1 x h5 hx).symm⟩
    · have h5 := (hOt 2 x).2 h4
      exact .inl ⟨_, (hm2 x h5 hx).symm, (ht₂ _).ne'⟩

/-- **A stack of holes is inserted**: the first space is cut at the slice of its cylinder at the
time `s`, the second one at the neck which closes its cylinder up, and they are joined crosswise.
The result contains a cylinder with the holes of both, and the two new necks are slices of it. -/
theorem IsStack.exists_insertion (H₁ : IsStack a b L₁) (H₀ : IsStack a b L₀)
    -- the three-manifold and the labels
    (hJ : IsCircleProduct J) (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1)
    {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I))
    (ha : IsSquareTimes univ (fun y => K.right (p y)) a)
    (hb : IsSquareTimes univ (fun y => K.left (p y) * z y) b)
    (hL₁ : IsSquareTimes univ (fun _ => 1) fun y => (L₁.map fun h => h.2 y).prod)
    (hL₀ : IsSquareTimes univ (fun _ => 1) fun y => (L₀.map fun h => h.2 y).prod)
    -- the two spaces, their union and the necks
    {X : Bool → TwistedSpace} {Z : TwistedSpace}
    {e : ∀ i, ((X i).relabel swapSigns).toPiece → Z.toPiece}
    (hZ : Z.IsSum (fun i => (X i).relabel swapSigns) e) (hX : ∀ i, (X i).IsConnected)
    {k : ∀ i, K.piece → ((X i).relabel swapSigns).toPiece}
    (hk : ∀ i, K.IsIn ((X i).relabel swapSigns) (k i))
    (hkc : ∀ i, (K.cut (hk i).isPart).IsConnected)
    -- the slice after the holes of the first space
    {j₁ : (H₁.cylinder hf).piece → (X false).toPiece}
    (h₁ : (H₁.cylinder hf).IsIn v (X false) j₁) (hs : 0 ≤ s) (hε : 0 < ε)
    (hs₁ : ∀ h ∈ L₁, h.1 ≤ s - ε)
    (hk₁ : K.IsPolar J (H₁.cylinder hf).base j₁ (k false) univ s ε)
    -- the second space is closed up by its neck
    {j₀ : (H₀.cylinder hf).piece → (X true).toPiece}
    (h₀ : (H₀.cylinder hf).IsIn v (X true) j₀) (hc : c ∈ Ioc 0 1)
    (hs₀ : ∀ h ∈ L₀, h.1 ≤ 1 - c)
    (hk₀ : K.IsPolar J (H₀.cylinder hf).base j₀ (k true) (Iio 1) 1 c)
    (hk₀' : K.IsPolar J (H₀.cylinder hf).base j₀ (k true) (Ioi 1) (-1) c)
    (hkj : ∀ x, ‖K.plane x‖ = 1 → k true x ∉ range j₀)
    (hsc : s + 2 * (ε / c) + ε ≤ 1) :
    ∃ (Y : TwistedSpace) (V : Opens Z.toPiece) (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V)
      (ι : Z.toPiece.restrict V hV → Y.toPiece) (d : Bool → K.piece → Y.toPiece)
      (H : IsStack a b (L₁ ++ insertedHoles L₀ s (ε / c)))
      (j : (H.cylinder hf).piece → (Y.relabel swapSigns).toPiece),
      Y.IsConnected ∧ K.IsExchange (fun i => e i ∘ k i) (fun i => e (!i) ∘ k (!i)) d ι ∧
      (∀ i x, e i x ∈ V ↔ x ∈ K.outside (hk i).isPart) ∧
      (∀ i (hd : Piece.IsPart (d i)), (K.cut hd).IsConnected) ∧
      (H.cylinder hf).IsIn v (Y.relabel swapSigns) j ∧
      K.IsPolar J (H.cylinder hf).base j (d false) univ s ε ∧
      K.IsPolar J (H.cylinder hf).base j (d true) univ (s + 2 * (ε / c)) ε ∧
      (∀ x, ((H₁.cylinder hf).base x).1 < s → ∃ (h : e false (j₁ x) ∈ V) (y : _),
        j y = ι ⟨e false (j₁ x), h⟩ ∧ (H.cylinder hf).base y = (H₁.cylinder hf).base x) ∧
      ∀ x : V, ι x ∈ range j → (∃ y, e false (j₁ y) = x) ∨ ∃ y, e true (j₀ y) = x := by
  obtain ⟨hc, hc1⟩ := hc
  have hr : 0 < ε / c := div_pos hε hc
  have hεr : ε ≤ ε / c := (le_div_iff₀ hc).2 (mul_le_of_le_one_right hε.le hc1)
  have hL : ∀ h ∈ insertedHoles L₀ s (ε / c), s + ε ≤ h.1 ∧ h.1 ≤ s + 2 * (ε / c) - ε ∧
      IsCircleMap h.2 := fun h => H₀.mem_insertedHoles hr hεr fun h hh => by
    rw [mul_div_left_comm]
    exact le_mul_of_one_le_right hε.le ((one_le_div₀ hc).2 (by linarith [hs₀ h hh]))
  have H : IsStack a b (L₁ ++ insertedHoles L₀ s (ε / c)) := by
    refine ⟨H₁.left, H₁.right, fun h hh => ?_⟩
    rcases List.mem_append.1 hh with hh | hh
    · exact H₁.hole h hh
    · obtain ⟨h1, h2, h3⟩ := hL h hh
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  -- the two slices
  obtain ⟨n₀, hn₀, hn₀v, hn₀b⟩ := H.exists_sliceNeck hf hJ hF hp hz rfl hε (t := s) (by linarith)
    (by linarith) hs₁ (fun h hh => (hL h hh).1) (by simpa using ha.mul hL₁) hb
  obtain ⟨n₁, hn₁, hn₁v, hn₁b⟩ := H.exists_sliceNeck (L₁ := L₁ ++ insertedHoles L₀ s (ε / c))
    (L₂ := []) hf hJ hF hp hz (List.append_nil _).symm hε (t := s + 2 * (ε / c)) (by linarith)
    (by linarith) (fun h hh => by
      rcases List.mem_append.1 hh with hh | hh
      · linarith [hs₁ h hh]
      · exact (hL h hh).2.1) (by simp)
    (by simpa [List.map_append, List.prod_append, mul_assoc, insertedHoles, Function.comp_def] using
      (ha.mul hL₁).mul hL₀) hb
  -- the two spaces are cut
  obtain ⟨V, hV, hcut, hE, hVe⟩ := SurfaceNeck.exists_isCut_of_isSum hZ (fun i => (hk i).isPart) hkc
    fun i => ((hX i).relabel _).1
  have he := fun i => (hZ.isEmbedding i).isPart
  have hev := fun i => (hZ.isEmbedding i).carriesField (hZ.complexField_eq i)
  have hj₁ := (he false).comp (h₁.isPart.relabel swapSigns)
  have hj₀ := (he true).comp (h₀.isPart.relabel swapSigns)
  have hee : ∀ x y, e false x ≠ e true y := fun x y hxy => by
    have h1 := congrArg Sigma.fst (hZ.bijective.1 (a₁ := ⟨false, x⟩) (a₂ := ⟨true, y⟩) hxy)
    exact absurd h1 (by simp)
  -- the new cylinder without the two slices
  have ht : Continuous fun x : (H.cylinder hf).piece.relabel swapSigns =>
      ((H.cylinder hf).base x).1 :=
    continuous_fst.comp HoledCylinder.contMDiff_base.continuous
  have htG : ∀ (g : Fin 2 → ℤˣ) (x : (H.cylinder hf).piece.relabel swapSigns),
      (H.cylinder hf).base (g • x) = (H.cylinder hf).base x := fun g x =>
    HoledCylinder.base_smul (swapSigns g) (show (H.cylinder hf).piece from x)
  obtain ⟨U, hUt⟩ : ∃ U : Opens ((H.cylinder hf).piece.relabel swapSigns), ∀ x, x ∈ U ↔
      ((H.cylinder hf).base x).1 ≠ s ∧ ((H.cylinder hf).base x).1 ≠ s + 2 * (ε / c) :=
    ⟨⟨_, (isOpen_ne_fun ht continuous_const).inter (isOpen_ne_fun ht continuous_const)⟩,
      fun _ => Iff.rfl⟩
  have hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U := fun g x hx => by
    rw [hUt] at hx ⊢
    rwa [htG]
  obtain ⟨g, m, hm, hmv, hm₀, hm₁, hms, hmr⟩ := H.exists_insertedMap H₁ H₀ (hF.contMDiff hJ)
    (hF.mul_self hJ) hL₁ hL₀ hs hε hc hc1 (fun h hh => by linarith [hs₁ h hh])
    (fun h hh => ⟨by linarith [hL h hh], by linarith [hL h hh]⟩) hj₁ hj₀
    ((hev false).comp (h₁.carriesField.relabel swapSigns) (he false)
      (h₁.isPart.relabel swapSigns))
    ((hev true).comp (h₀.carriesField.relabel swapSigns) (he true)
      (h₀.isPart.relabel swapSigns)) (fun x y => hee _ _) (hcut.isPart_left false)
    (hcut.isPart_left true)
    (fun x hx => (hk₁ x hx).imp fun y hy => ⟨congrArg (e false) hy.1, hy.2⟩)
    (fun x hx => (hk₀ x hx).imp fun y hy => ⟨congrArg (e true) hy.1, hy.2⟩)
    (fun x hx => (hk₀' x hx).imp fun y hy => ⟨congrArg (e true) hy.1, hy.2⟩) hn₀ hn₁ hn₀b hn₁b hU
    hUt
  -- the times on the two slices
  have hlog : ∀ x : K.piece, ε * Real.log ‖K.plane x‖ ∈ Ioo (-ε) ε ∧
      (ε * Real.log ‖K.plane x‖ = 0 ↔ ‖K.plane x‖ = 1) := fun x => by
    have h0 : 0 < ‖K.plane x‖ := norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)
    have h1 := SurfaceNeck.log_norm_plane_mem x
    refine ⟨⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩, ?_⟩
    rw [mul_eq_zero_iff_left hε.ne']
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero h0, fun h => by rw [h, Real.log_one]⟩
  let d : Bool → K.piece → (H.cylinder hf).piece.relabel swapSigns
    | false => n₀
    | true => fun x => g • n₁ x
  have hdb : ∀ i x, (H.cylinder hf).base (d i x) =
      annulusMap J (cond i (s + 2 * (ε / c)) s) ε (K.base x)
    | false, x => hn₀b x
    | true, x => (htG g _).trans (hn₁b x)
  have hdt : ∀ i x, ((H.cylinder hf).base (d i x)).1 =
      cond i (s + 2 * (ε / c)) s + ε * Real.log ‖K.plane x‖ := fun i x =>
    congrArg Prod.fst (hdb i x)
  have hsg : Piece.IsPart fun x : (H.cylinder hf).piece.relabel swapSigns => g • x :=
    (Piece.isEmbedding_smul _ g).isPart
  have hd : ∀ i, Piece.IsPart (d i)
    | false => hn₀
    | true => hsg.comp hn₁
  have hdv : ∀ i, Piece.CarriesField (d i) (fun x => normalField K.normal (K.base x).2)
      fun x => v ((H.cylinder hf).base x).2
    | false => hn₀v
    | true => ((Piece.isEmbedding_smul _ g).carriesField fun x => congrArg (fun q => v q.2)
        (htG g x)).comp hn₁v hsg hn₁
  have hdU : ∀ i x, d i x ∈ U ↔ ‖K.plane x‖ ≠ 1 := fun i x => by
    obtain ⟨h1, h2⟩ := hlog x
    rw [hUt, hdt, ← h2.ne]
    cases i
    · show (s + _ ≠ s ∧ s + _ ≠ s + 2 * (ε / c)) ↔ _
      exact ⟨fun h h' => h.1 (by rw [h', add_zero]), fun h =>
        ⟨fun h' => h (by linarith), fun h' => by linarith [h1.2]⟩⟩
    · show (s + 2 * (ε / c) + _ ≠ s ∧ s + 2 * (ε / c) + _ ≠ s + 2 * (ε / c)) ↔ _
      exact ⟨fun h h' => h.2 (by rw [h', add_zero]), fun h =>
        ⟨fun h' => by linarith [h1.1], fun h' => h (by linarith)⟩⟩
  have hUd : ∀ y ∉ U, ∃ i x, ‖K.plane x‖ = 1 ∧ d i x = y := fun y hy => by
    have h1 : ∃ i, ((H.cylinder hf).base y).1 = cond i (s + 2 * (ε / c)) s := by
      rcases not_and_or.1 (mt (hUt y).2 hy) with h1 | h1
      exacts [⟨false, not_not.1 h1⟩, ⟨true, not_not.1 h1⟩]
    obtain ⟨i, hi⟩ := h1
    obtain ⟨x, hx, hxy⟩ := hJ.exists_annulusMap_eq (K := K) (cond i (s + 2 * (ε / c)) s) ε
      ((H.cylinder hf).base y).2
    have h2 : (H.cylinder hf).base y = (cond i (s + 2 * (ε / c)) s, ((H.cylinder hf).base y).2) :=
      Prod.ext hi rfl
    obtain ⟨g', hg'⟩ := HoledCylinder.exists_smul_eq_of_base_eq (σ := swapSigns) .id y (d i x)
      (h2.trans (hxy.symm.trans (hdb i x).symm))
    refine ⟨i, g' • x, ?_, ((hd i).map_smul g' x).trans hg'.symm⟩
    rwa [SurfaceNeck.plane, SurfaceNeck.base_smul]
  have hdd : ∀ i i', i ≠ i' → Disjoint (range (d i)) (range (d i')) := by
    have h1 : Disjoint (range (d false)) (range (d true)) := disjoint_range_iff.2 fun x y hxy => by
      have h1 := (hdt false x).symm.trans
        ((congrArg (fun x => ((H.cylinder hf).base x).1) hxy).trans (hdt true y))
      have h2 : s + ε * Real.log ‖K.plane x‖ = s + 2 * (ε / c) + ε * Real.log ‖K.plane y‖ := h1
      linarith [(hlog x).1.2, (hlog y).1.1]
    intro i i' hi
    cases i <;> cases i'
    exacts [absurd rfl hi, h1, h1.symm, absurd rfl hi]
  have hmd : ∀ i x (h : d i x ∈ U), (‖K.plane x‖ < 1 → m ⟨d i x, h⟩ = e i (k i x)) ∧
      (1 < ‖K.plane x‖ → m ⟨d i x, h⟩ = e (!i) (k (!i) x))
    | false => hm₀
    | true => hm₁
  have hmV : ∀ x, m x ∈ V := fun x => by
    rcases hmr x with ⟨y, hy, hys⟩ | ⟨y, hy⟩
    · rw [← hy]
      refine (hVe false _).2 fun ⟨x', hx', hxy⟩ => hys ?_
      obtain ⟨y', hy', hyb⟩ := hk₁ x' trivial
      obtain rfl := h₁.isPart.injective (hy'.trans hxy)
      have h2 : ((H₁.cylinder hf).base y').1 = s + ε * Real.log ‖K.plane x'‖ :=
        congrArg Prod.fst hyb
      rwa [hx', Real.log_one, mul_zero, add_zero] at h2
    · rw [← hy]
      exact (hVe true _).2 fun ⟨x', hx', hxy⟩ => hkj x' hx' ⟨y, hxy.symm⟩
  -- the necks are joined crosswise
  obtain ⟨Y, ι, q, hι, hq, hqv, hιq, hιq'⟩ := hcut.exists_isExchange hE hd hdU hUd hdd
    (w := fun x => v ((H.cylinder hf).base x).2)
    ((hF.contMDiff hJ).comp (contMDiff_snd.comp HoledCylinder.contMDiff_base))
    (fun x => hF.mul_self hJ _) (fun g x => congrArg (fun q => v q.2) (htG g x)) hdv hm hmV hmv hmd
  obtain ⟨hY, hYc⟩ := hι.isConnected_of_isSum hZ (fun i => (hk i).isPart) hkc hE hVe
  refine ⟨Y, V, hV, ι, _, H, q, hY, hι, hVe, hYc, ⟨hq.swap, hqv.swap⟩,
    fun x _ => ⟨n₀ x, rfl, hn₀b x⟩, fun x _ => ⟨g • n₁ x, rfl, hdb true x⟩, fun x hx => ?_,
      fun x ⟨y, hy⟩ => ?_⟩
  · obtain ⟨r, -, hr⟩ := isSquareTimes_stackHole_append_left (L₁ := L₁) (U := {p | p.1 < s})
      (fun h hh => (hL h hh).2.2) fun p hp h hh => by
        linarith [hL h hh, show p.1 < s from hp]
    have h1 : (H₁.cylinder hf).base x ∈ (H₁.cylinder hf).part := HoledCylinder.base_mem x
    obtain ⟨y, hy⟩ : ∃ y : (H.cylinder hf).piece.relabel swapSigns,
        (H.cylinder hf).base y = (H₁.cylinder hf).base x :=
      HoledCylinder.range_base.symm.subset
        ⟨h1.1, fun h2 => h1.2 ((hr _ hx).2.trans (mul_eq_zero_of_right _ h2))⟩
    have hys : ((H.cylinder hf).base y).1 < s := (congrArg Prod.fst hy).trans_lt hx
    have hyU : y ∈ U := (hUt y).2 ⟨hys.ne, by linarith⟩
    obtain ⟨y', hy', hyb⟩ := hms ⟨y, hyU⟩ hys
    obtain ⟨g', hg'⟩ := HoledCylinder.exists_smul_eq_of_base_eq hj₁ x y' (hy.symm.trans hyb.symm)
    have h2 : e false (j₁ x) = m ⟨g' • y, hU g' y hyU⟩ :=
      hg'.trans ((congrArg (g' • ·) hy').trans (hm.map_smul g' ⟨y, hyU⟩).symm)
    exact ⟨h2 ▸ hmV _, _, (hιq ⟨_, hU g' y hyU⟩).symm.trans (congrArg ι (Subtype.ext h2.symm)),
      (htG g' y).trans hy⟩
  · obtain ⟨hyU, hyx⟩ := hιq' x y hy.symm
    rcases hmr ⟨y, hyU⟩ with ⟨y', hy', -⟩ | ⟨y', hy'⟩
    exacts [.inl ⟨y', hy'.trans hyx⟩, .inr ⟨y', hy'.trans hyx⟩]

end FurtherProofs.PropertyP
