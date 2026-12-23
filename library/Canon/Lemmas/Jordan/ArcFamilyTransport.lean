/-
Two families of disjoint arcs of the plane or of the sphere differ by a homeomorphism.
-/
import Canon.Lemmas.Jordan.ArcFamilyStraightening
import Canon.Lemmas.Topology.ChordRescaling
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Carrying one family of disjoint arcs onto another

Two families of pairwise disjoint arcs of the plane, numbered alike, are carried onto each other,
end points to end points, by a homeomorphism of the plane which moves no point outside a disc:
both are straightened onto the real axis, where their ends are moved by a shear.  So the same
holds on the two-sphere for families which both miss a point.

## Main statements

* `Jordan.exists_homeomorph_move_real`: increasing points of the axis move to any others.
* `Jordan.exists_homeomorph_image_arcs`: the homeomorphism of the plane.
* `Jordan.exists_homeomorph_sphere_image_arcs`: the homeomorphism of the sphere.
-/

open Set Metric Filter Topology

noncomputable section

namespace Jordan

/-- A map of the plane which is continuous and is on each horizontal line an increasing map that
moves no point outside a bounded interval is bijective. -/
theorem bijective_shear {F : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hmono : ∀ y, StrictMono fun x => F x y) {R : ℝ} (hfix : ∀ x y, R ≤ |x| → F x y = x) :
    Function.Bijective fun z : ℂ => (⟨F z.re z.im, z.im⟩ : ℂ) := by
  refine ⟨fun z w h => ?_, fun w => ?_⟩
  · obtain ⟨h1, h2⟩ : F z.re z.im = F w.re w.im ∧ z.im = w.im := by simpa [Complex.ext_iff] using h
    exact Complex.ext ((hmono z.im).injective (by simpa [h2] using h1)) h2
  · set B := |w.re| + |R|
    have hB : |w.re| ≤ B := le_add_of_nonneg_right (abs_nonneg R)
    have hB' : R ≤ |B| := le_abs.2 (Or.inl ((le_abs_self R).trans (le_add_of_nonneg_left
      (abs_nonneg _))))
    have hcont : Continuous fun x => F x w.im := hF.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -B ≤ B by
        have := abs_nonneg w.re; linarith) hcont.continuousOn
      (show w.re ∈ Icc (F (-B) w.im) (F B w.im) by
        rw [hfix _ _ (by rwa [abs_neg]), hfix _ _ hB']
        exact abs_le.1 hB)
    exact ⟨⟨x, w.im⟩, Complex.ext hx rfl⟩

/-- Increasing points of the real axis are moved to any others by a homeomorphism of the plane
which moves no point outside a disc and keeps the order on the axis. -/
theorem exists_homeomorph_move_real {d : ℕ} {p q : Fin d → ℝ} (hp : StrictMono p)
    (hq : StrictMono q) :
    ∃ (M : ℂ ≃ₜ ℂ) (R : ℝ), (∀ z : ℂ, R ≤ ‖z‖ → M z = z) ∧ (∀ j, M (p j) = q j) ∧
      ∀ i j, i ≤ j → M '' (((↑) : ℝ → ℂ) '' Icc (p i) (p j)) =
        ((↑) : ℝ → ℂ) '' Icc (q i) (q j) := by
  obtain ⟨r, hr0, hr⟩ := ((finite_range p).union (finite_range q)).isBounded.subset_ball_lt 0 0
  have hmem : ∀ {f : Fin d → ℝ}, range f ⊆ range p ∪ range q → ∀ j, f j / r ∈ Ioo (-1 : ℝ) 1 := by
    intro f hf j
    have h := mem_ball_zero_iff.1 (hr (hf ⟨j, rfl⟩))
    rw [Real.norm_eq_abs, abs_lt] at h
    rw [mem_Ioo, lt_div_iff₀ hr0, div_lt_iff₀ hr0]
    constructor <;> linarith
  obtain ⟨hl, hu, hmono, hpts⟩ := Knots.interpolate_withEnds
    (p := fun j => p j / r) (q := fun j => q j / r)
    (fun i j h => div_lt_div_of_pos_right (hp h) hr0)
    (fun i j h => div_lt_div_of_pos_right (hq h) hr0)
    (hmem subset_union_left) (hmem subset_union_right)
  set f := Knots.interpolate (Knots.withEnds fun j => p j / r) (Knots.withEnds fun j => q j / r)
  -- `f` on `[-1, 1]`, the identity elsewhere, in the scale `r`
  set g : ℝ → ℝ := fun x => if |x| ≤ r then r * f (x / r) else x
  have hgc : Continuous g := by
    refine Continuous.if_le (continuous_const.mul ((Knots.continuous_interpolate _ _).comp
      (continuous_id.div_const r))) continuous_id continuous_abs continuous_const fun x hx => ?_
    rcases (abs_eq hr0.le).1 hx with rfl | rfl
    · simp [f, hu, hr0.ne']
    · simp [f, hl, hr0.ne']
  have hgfix : ∀ x, r ≤ |x| → g x = x := fun x hx => by
    simp only [g]
    split_ifs with h
    · rcases (abs_eq hr0.le).1 (le_antisymm h hx) with rfl | rfl
      · simp [hu, hr0.ne']
      · simp [hl, hr0.ne']
    · rfl
  have hgmono : StrictMono g := by
    have hin : StrictMonoOn g (Icc (-r) r) := fun x hx y hy hxy => by
      have hdiv : ∀ z ∈ Icc (-r) r, z / r ∈ Icc (-1 : ℝ) 1 := fun z hz => by
        rw [mem_Icc, le_div_iff₀ hr0, div_le_iff₀ hr0]
        constructor <;> linarith [hz.1, hz.2]
      simp only [g, if_pos (abs_le.2 hx), if_pos (abs_le.2 hy)]
      exact mul_lt_mul_of_pos_left
        (hmono (hdiv x hx) (hdiv y hy) (div_lt_div_of_pos_right hxy hr0)) hr0
    have hle : StrictMonoOn g (Iic r) := by
      intro x hx y hy hxy
      rcases le_or_gt (-r) y with h | h
      · rcases le_or_gt (-r) x with h' | h'
        · exact hin ⟨h', hx⟩ ⟨h, hy⟩ hxy
        · rw [hgfix x (le_abs.2 (Or.inr (by linarith)))]
          calc x < -r := h'
            _ = g (-r) := (hgfix _ (by rw [abs_neg, abs_of_pos hr0])).symm
            _ ≤ g y := (hin.monotoneOn) ⟨le_rfl, by linarith⟩ ⟨h, hy⟩ h
      · rw [hgfix x (le_abs.2 (Or.inr (by linarith))), hgfix y (le_abs.2 (Or.inr (by linarith)))]
        exact hxy
    intro x y hxy
    rcases le_or_gt y r with h | h
    · exact hle (hxy.le.trans h) h hxy
    · rw [hgfix y (le_abs.2 (Or.inl h.le))]
      rcases le_or_gt x r with h' | h'
      · calc g x ≤ g r := hle.monotoneOn h' self_mem_Iic h'
          _ = r := hgfix r (le_abs_self r)
          _ < y := h
      · rwa [hgfix x (le_abs.2 (Or.inl h'.le))]
  set φ : ℝ → ℝ := fun y => max 0 (1 - |y|)
  have hφ : ∀ y, φ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (abs_nonneg y))⟩
  set F : ℝ → ℝ → ℝ := fun x y => x + φ y * (g x - x)
  have hFc : Continuous fun z : ℝ × ℝ => F z.1 z.2 := by
    simp only [F, φ]
    fun_prop
  have hFmono : ∀ y, StrictMono fun x => F x y := fun y x x' h => by
    have := hgmono h
    have h1 := hφ y
    simp only [F]
    rcases h1.1.eq_or_lt with h0 | h0
    · simp [← h0, h]
    · nlinarith [h1.2]
  obtain ⟨M, hM⟩ := exists_homeomorph_of_bijective
    (k := fun z : ℂ => (⟨F z.re z.im, z.im⟩ : ℂ))
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((hFc.comp (Complex.continuous_re.prodMk Complex.continuous_im)).prodMk
        Complex.continuous_im))
    (bijective_shear hFc hFmono (R := r) fun x y hx => by simp [F, hgfix x hx])
  have hreal : ∀ x : ℝ, M x = g x := fun x => by
    rw [hM]
    exact Complex.ext (by simp [F, φ]) (by simp)
  have hgp : ∀ j, g (p j) = q j := fun j => by
    have h := hmem (f := p) subset_union_left j
    rw [mem_Ioo, lt_div_iff₀ hr0, div_lt_iff₀ hr0] at h
    simp only [g, if_pos (abs_le.2 (show -r ≤ p j ∧ p j ≤ r by constructor <;> linarith))]
    rw [show f (p j / r) = q j / r from hpts j, mul_div_cancel₀ _ hr0.ne']
  refine ⟨M, 2 * (r + 1), fun z hz => ?_, fun j => by rw [hreal, hgp], fun i j hij => ?_⟩
  · rw [hM]
    refine Complex.ext ?_ rfl
    have h := z.norm_le_abs_re_add_abs_im
    rcases le_or_gt r |z.re| with h' | h'
    · simp [F, hgfix z.re h']
    · simp [F, φ, show 1 - |z.im| ≤ 0 by linarith]
  · rw [image_image, show (fun x : ℝ => M x) = fun x : ℝ => ((g x : ℝ) : ℂ) from funext hreal,
      ← image_image Complex.ofReal g]
    have himg := hgc.continuousOn.image_Icc_of_monotoneOn (hp.monotone hij)
      (hgmono.monotone.monotoneOn _)
    rw [himg, hgp, hgp]

/-- The ends of ordered intervals, listed from left to right. -/
def intervalEnds {k : ℕ} (u v : Fin k → ℝ) (j : Fin (2 * k)) : ℝ :=
  if (j : ℕ) % 2 = 0 then u ⟨j / 2, by omega⟩ else v ⟨j / 2, by omega⟩

/-- The listed ends of ordered intervals increase. -/
theorem strictMono_intervalEnds {k : ℕ} {u v : Fin k → ℝ} (huv : ∀ i, u i < v i)
    (hvu : ∀ i j, i < j → v i < u j) : StrictMono (intervalEnds u v) := fun i j hij => by
  have hij' : (i : ℕ) < j := hij
  rcases Nat.lt_or_ge ((i : ℕ) / 2) ((j : ℕ) / 2) with h | h
  · have := hvu ⟨i / 2, by omega⟩ ⟨j / 2, by omega⟩ h
    have := huv ⟨i / 2, by omega⟩
    have := huv ⟨j / 2, by omega⟩
    unfold intervalEnds
    split_ifs <;> linarith
  · have e : (i : ℕ) / 2 = j / 2 := by omega
    simp only [intervalEnds, if_pos (show (i : ℕ) % 2 = 0 by omega),
      if_neg (show ¬(j : ℕ) % 2 = 0 by omega), e]
    exact huv _

/-- **Arcs onto arcs in the plane.**  A homeomorphism which moves no point outside a disc carries
pairwise disjoint arcs onto any others with the same numbering, end points to end points. -/
theorem exists_homeomorph_image_arcs {k : ℕ} (α β : Fin k → Set ℂ) (a b c d : Fin k → ℂ)
    (hα : ∀ i, IsArc (α i) (a i) (b i)) (hβ : ∀ i, IsArc (β i) (c i) (d i))
    (hαd : Pairwise fun i j => Disjoint (α i) (α j))
    (hβd : Pairwise fun i j => Disjoint (β i) (β j)) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (R : ℝ), (∀ z : ℂ, R ≤ ‖z‖ → Φ z = z) ∧ (∀ i, Φ '' α i = β i) ∧
      (∀ i, Φ (a i) = c i) ∧ ∀ i, Φ (b i) = d i := by
  obtain ⟨P, R₁, u, v, hP, huv, hvu, hPa, hPb, hPα⟩ :=
    exists_homeomorph_straighten_arcs α a b hα hαd
  obtain ⟨Q, R₂, u', v', hQ, huv', hvu', hQc, hQd, hQβ⟩ :=
    exists_homeomorph_straighten_arcs β c d hβ hβd
  obtain ⟨M, R₃, hM, hMp, hMI⟩ := exists_homeomorph_move_real
    (strictMono_intervalEnds huv hvu) (strictMono_intervalEnds huv' hvu')
  let l : Fin k → Fin (2 * k) := fun i => ⟨2 * i, by omega⟩
  let h : Fin k → Fin (2 * k) := fun i => ⟨2 * i + 1, by omega⟩
  have hl : ∀ (f g : Fin k → ℝ) i, intervalEnds f g (l i) = f i := fun f g i => by
    simp [intervalEnds, l]
  have hh : ∀ (f g : Fin k → ℝ) i, intervalEnds f g (h i) = g i := fun f g i => by
    simp only [intervalEnds, h, if_neg (show ¬(2 * (i : ℕ) + 1) % 2 = 0 by omega)]
    exact congrArg g (Fin.ext (show (2 * (i : ℕ) + 1) / 2 = i by omega))
  refine ⟨(P.trans M).trans Q.symm, max R₁ (max R₂ R₃), fun z hz => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · simp only [max_le_iff] at hz
    simp only [Homeomorph.trans_apply, hP z hz.1, hM z hz.2.2]
    exact (Homeomorph.symm_apply_eq _).2 (hQ z hz.2.1).symm
  · have := hMI (l i) (h i) (Nat.le_succ _)
    rw [hl, hh, hl, hh, ← hPα, ← hQβ] at this
    rw [show ((P.trans M).trans Q.symm) '' α i = Q.symm '' (M '' (P '' α i)) by
      simp only [image_image]; rfl, this, image_image]
    simp
  · simp only [Homeomorph.trans_apply, hPa]
    rw [← hl u v i, hMp, hl, ← hQc, Homeomorph.symm_apply_apply]
  · simp only [Homeomorph.trans_apply, hPb]
    rw [← hh u v i, hMp, hh, ← hQd, Homeomorph.symm_apply_apply]

/-- The sphere is the plane with one point added, at any of its points. -/
theorem exists_homeomorph_onePoint_sphere (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ e : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, e OnePoint.infty = p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  set σ := stereographic' 2 p
  set L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hemb : IsEmbedding fun z : ℂ => σ.symm (L z) := by
    have h1 : IsOpenEmbedding fun z : EuclideanSpace ℝ (Fin 2) => σ.symm z :=
      σ.symm.isOpenEmbedding (by simp [σ])
    exact (h1.comp L.isOpenEmbedding).isEmbedding
  have hrange : range (fun z : ℂ => σ.symm (L z)) = {p}ᶜ := by
    rw [range_comp' σ.symm L, L.surjective.range_eq, ← stereographic'_target p (n := 2),
      σ.symm_image_target_eq_source, stereographic'_source]
  exact ⟨OnePoint.equivOfIsEmbeddingOfRangeEq p _ hemb hrange, rfl⟩

/-- **Arcs onto arcs on the sphere.**  A homeomorphism of the two-sphere carries pairwise disjoint
arcs onto any others with the same numbering, end points to end points, when both families miss a
point. -/
theorem exists_homeomorph_sphere_image_arcs {k : ℕ}
    (α β : Fin k → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (a b c d : Fin k → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hα : ∀ i, IsArc (α i) (a i) (b i))
    (hβ : ∀ i, IsArc (β i) (c i) (d i)) (hαd : Pairwise fun i j => Disjoint (α i) (α j))
    (hβd : Pairwise fun i j => Disjoint (β i) (β j))
    {p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : ∀ i, p ∉ α i) (hq : ∀ i, q ∉ β i) :
    ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ψ p = q ∧ (∀ i, ψ '' α i = β i) ∧ (∀ i, ψ (a i) = c i) ∧
      ∀ i, ψ (b i) = d i := by
  obtain ⟨e, he⟩ := exists_homeomorph_onePoint_sphere p
  obtain ⟨e', he'⟩ := exists_homeomorph_onePoint_sphere q
  -- an arc off the added point is an arc of the plane
  have hflat : ∀ (e : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {A : Set _} {x y},
      IsArc A x y →
      e OnePoint.infty ∉ A → ∃ x' y' : ℂ, e x' = x ∧ e y' = y ∧
        IsArc ((fun z : ℂ => e z) ⁻¹' A) x' y' ∧
        (fun z : ℂ => e z) '' ((fun z : ℂ => e z) ⁻¹' A) = A := by
    intro e A x y hA hinf
    have hsur : ∀ w ∈ A, ∃ z : ℂ, e z = w := fun w hw => by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1
        (fun h : e.symm w = OnePoint.infty => hinf (by rw [← h, e.apply_symm_apply]; exact hw))
      exact ⟨z, by rw [hz, e.apply_symm_apply]⟩
    have hemb : IsEmbedding fun z : ℂ => e z :=
      e.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
    obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hA
    choose γ' hγ' using fun t : Icc (0 : ℝ) 1 => hsur (γ t) (mem_image_of_mem γ t.2)
    set δ : ℝ → ℂ := IccExtend zero_le_one γ'
    have hδ : ∀ t ∈ Icc (0 : ℝ) 1, e (δ t) = γ t := fun t ht => by
      simp only [δ, IccExtend_of_mem zero_le_one γ' ht, hγ']
    have hδc : ContinuousOn δ (Icc 0 1) := by
      rw [hemb.isInducing.continuousOn_iff]
      exact hγ.congr hδ
    refine ⟨δ 0, δ 1, hδ 0 ⟨le_rfl, zero_le_one⟩, hδ 1 ⟨zero_le_one, le_rfl⟩,
      ⟨δ, hδc, fun s hs t ht h => hinj hs ht (by rw [← hδ s hs, ← hδ t ht, h]), ?_, rfl, rfl⟩,
      image_preimage_eq_of_subset hsur⟩
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (hδ t ht).symm⟩
    · obtain ⟨t, ht, htz⟩ := hz
      exact ⟨t, ht, OnePoint.coe_injective (e.injective ((hδ t ht).trans htz))⟩
  choose a' b' ha' hb' hα' himgα using fun i => hflat e (hα i) (by rw [he]; exact hp i)
  choose c' d' hc' hd' hβ' himgβ using fun i => hflat e' (hβ i) (by rw [he']; exact hq i)
  obtain ⟨Φ, -, -, hΦα, hΦa, hΦb⟩ := exists_homeomorph_image_arcs _ _ a' b' c' d' hα' hβ'
    (fun i j hij => (hαd hij).preimage _) (fun i j hij => (hβd hij).preimage _)
  set ψ := (e.symm.trans Φ.onePointCongr).trans e'
  have hψ : ∀ z : ℂ, ψ (e z) = e' (Φ z) := fun z => by simp [ψ]
  refine ⟨ψ, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← he, ← he']
    simp [ψ]
  · rw [← himgα i, image_image]
    simp only [hψ]
    rw [← image_image (fun z : ℂ => e' z) Φ, hΦα, himgβ]
  · rw [← ha', hψ, hΦa, hc']
  · rw [← hb', hψ, hΦb, hd']

end Jordan
