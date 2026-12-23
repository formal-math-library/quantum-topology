/-
Framed links with the same core points and the same tangent planes there are isotopic.
-/
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.OrientedFraming

/-!
# The sides of the bands decide the framed link

A framed link in an oriented three-manifold is determined up to isotopy by the core points of its
bands and by the tangent planes of the bands at these points.

## Main results

* `FurtherNotions.KirbyIsotopy.isotopicB_of_core_eq`: bands with the same parametrised cores.
* `FurtherNotions.KirbyIsotopy.isotopicB_of_sides`: bands with the same set of core points.
-/

open Set Function Skein Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyIsotopy

/-! ### Strips about an axis of space -/

section Space

variable {F F' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A continuous function without zeros has one sign. -/
theorem exists_sign {m : ℝ → ℝ} (hm : Continuous m) (h0 : ∀ s, m s ≠ 0) :
    ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∀ s, 0 < η * m s := by
  by_cases h : ∃ s, m s ≤ 0
  · refine ⟨-1, Or.inr rfl, fun s => ?_⟩
    by_contra hs
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hm h ⟨s, by linarith⟩
    exact h0 r hr
  · push Not at h
    exact ⟨1, Or.inl rfl, fun s => by rw [one_mul]; exact h s⟩

/-- The transversal of an immersed strip along the axis is not along the axis. -/
theorem sq_add_sq_pos (hF : ContDiff ℝ ∞ F) (hF0 : ∀ s, F (s, 0) = !₂[s, 0, 0]) {s : ℝ}
    (hd : Injective (fderiv ℝ F (s, 0))) :
    0 < fderiv ℝ F (s, 0) (0, 1) 1 ^ 2 + fderiv ℝ F (s, 0) (0, 1) 2 ^ 2 := by
  by_contra h
  have h1 := sq_nonneg (fderiv ℝ F (s, 0) (0, 1) 1)
  have h2 := sq_nonneg (fderiv ℝ F (s, 0) (0, 1) 2)
  have e1 : ((fderiv ℝ F (s, 0) (0, 1) 0, 0) : ℝ × ℝ) =
      fderiv ℝ F (s, 0) (0, 1) 0 • ((1 : ℝ), (0 : ℝ)) := by simp
  have e : fderiv ℝ F (s, 0) (0, 1) = fderiv ℝ F (s, 0) (fderiv ℝ F (s, 0) (0, 1) 0, 0) := by
    rw [e1, map_smul, fderiv_axis_apply hF hF0]
    ext j
    fin_cases j
    · simp
    · simpa using pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    · simpa using pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  exact one_ne_zero (congrArg Prod.snd (hd e))

/-- Two immersed strips along the axis with the same tangent planes there are joined by immersed
strips, once one of them is turned over if necessary. -/
theorem exists_injective_fderiv_segment (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F')
    (hF0 : ∀ s, F (s, 0) = !₂[s, 0, 0]) (hF0' : ∀ s, F' (s, 0) = !₂[s, 0, 0])
    (hd : ∀ s, Injective (fderiv ℝ F (s, 0))) (hd' : ∀ s, Injective (fderiv ℝ F' (s, 0)))
    (hside : ∀ s, ∃ v, fderiv ℝ F' (s, 0) (0, 1) = fderiv ℝ F (s, 0) v) :
    ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, Injective
      (fderiv ℝ (fun q : ℝ × ℝ => (1 - u) • F q + u • F' (q.1, η * q.2)) (s, 0)) := by
  have hc : ∀ {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ F → ∀ j,
      Continuous fun s : ℝ => fderiv ℝ F (s, 0) (0, 1) j := fun hF j => by
    have h1 := (hF.continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ)))
    have h2 := h1.clm_apply (continuous_const (y := ((0 : ℝ), (1 : ℝ))))
    fun_prop
  have hn := fun s => sq_add_sq_pos hF hF0 (hd s)
  obtain ⟨η, hη, hm⟩ := exists_sign (m := fun s =>
    fderiv ℝ F (s, 0) (0, 1) 1 * fderiv ℝ F' (s, 0) (0, 1) 1 +
      fderiv ℝ F (s, 0) (0, 1) 2 * fderiv ℝ F' (s, 0) (0, 1) 2)
    (((hc hF 1).mul (hc hF' 1)).add ((hc hF 2).mul (hc hF' 2))) fun s h => by
      obtain ⟨⟨x, y⟩, hv⟩ := hside s
      have e : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [e, map_add, map_smul, map_smul, fderiv_axis_apply hF hF0] at hv
      have h1 : fderiv ℝ F' (s, 0) (0, 1) 1 = y * fderiv ℝ F (s, 0) (0, 1) 1 := by simp [hv]
      have h2 : fderiv ℝ F' (s, 0) (0, 1) 2 = y * fderiv ℝ F (s, 0) (0, 1) 2 := by simp [hv]
      rw [h1, h2] at h
      have h3 : y * (fderiv ℝ F (s, 0) (0, 1) 1 ^ 2 + fderiv ℝ F (s, 0) (0, 1) 2 ^ 2) = 0 := by
        linarith
      have h4 := sq_add_sq_pos hF' hF0' (hd' s)
      rw [h1, h2, (mul_eq_zero.1 h3).resolve_right (hn s).ne'] at h4
      simp at h4
  refine ⟨η, hη, fun u hu s => ?_⟩
  have hη' : HasFDerivAt (fun q : ℝ × ℝ => (q.1, η * q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (η • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul η)
  have e0 : ((s, η * 0) : ℝ × ℝ) = (s, 0) := by rw [mul_zero]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => F' (q.1, η * q.2)) ((fderiv ℝ F' (s, 0)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (η • ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, 0) := by
    have h2 := (hF'.differentiable (by simp) (s, η * 0)).hasFDerivAt
    exact e0 ▸ HasFDerivAt.comp ((s, 0) : ℝ × ℝ) h2 hη'
  have h2 := ((hF.differentiable (by simp) (s, 0)).hasFDerivAt.const_smul (1 - u)).add
    (h1.const_smul u)
  have h3 : fderiv ℝ (fun q : ℝ × ℝ => (1 - u) • F q + u • F' (q.1, η * q.2)) (s, 0) (0, 1) =
      (1 - u) • fderiv ℝ F (s, 0) (0, 1) + (u * η) • fderiv ℝ F' (s, 0) (0, 1) := by
    have e1 : (((0 : ℝ), η * 1) : ℝ × ℝ) = η • ((0 : ℝ), (1 : ℝ)) := by simp
    have e2 : fderiv ℝ F' (s, 0) (0, η * 1) = η • fderiv ℝ F' (s, 0) (0, 1) := by
      rw [e1, map_smul]
    rw [mul_smul, ← e2]
    exact DFunLike.congr_fun (HasFDerivAt.fderiv h2) (0, 1)
  refine injective_fderiv_of_axis (by fun_prop) (fun s => ?_) ?_
  · simp only [mul_zero, hF0, hF0']
    module
  · rw [h3]
    by_contra h
    push Not at h
    obtain ⟨h4, h5⟩ := h
    have h6 := hm s
    have h7 := hn s
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h4 h5
    have h8 : (1 - u) * (fderiv ℝ F (s, 0) (0, 1) 1 ^ 2 + fderiv ℝ F (s, 0) (0, 1) 2 ^ 2) +
        u * (η * (fderiv ℝ F (s, 0) (0, 1) 1 * fderiv ℝ F' (s, 0) (0, 1) 1 +
          fderiv ℝ F (s, 0) (0, 1) 2 * fderiv ℝ F' (s, 0) (0, 1) 2)) = 0 := by
      linear_combination fderiv ℝ F (s, 0) (0, 1) 1 * h4 + fderiv ℝ F (s, 0) (0, 1) 2 * h5
    rcases hu.1.eq_or_lt with rfl | h9
    · linarith
    · have := mul_nonneg (sub_nonneg.2 hu.2) h7.le
      have := mul_pos h9 h6
      linarith

end Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}

/-- The differential of a thin band is read from its lift through a map of space. -/
theorem mfderiv_lift {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : ContMDiff (𝓡 3) I ∞ π)
    {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {w : ℝ}
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ F)
    (h : ∀ s t, |t| ≤ 1 → π (F (s, t)) = f (s, w * t)) (s : ℝ) (v : ℝ × ℝ) :
    mfderiv (𝓡 3) I π (F (s, 0)) (fderiv ℝ F (s, 0) v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) (v.1, w * v.2) := by
  have hw : HasFDerivAt (fun p : ℝ × ℝ => (p.1, w * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul w)
  have hw' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, w * p.2) := by fun_prop
  have h1 := mfderiv_eq_of_eqOn_strip (I := I) (f := fun p => π (F p))
    (g := fun p => f (p.1, w * p.2)) ((hπ.comp hF.contMDiff).mdifferentiable (by simp))
    ((hf.comp hw'.contMDiff).mdifferentiable (by simp)) h (s := s) (t := 0) (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun p => π (F p)) (s, 0)
      ((mfderiv (𝓡 3) I π (F (s, 0))).comp (fderiv ℝ F (s, 0))) :=
    ((hπ.mdifferentiable (by simp) (F (s, 0))).hasMFDerivAt).comp (s, 0)
      (hF.differentiable (by simp) (s, 0)).hasFDerivAt.hasMFDerivAt
  have e : ((s, w * 0) : ℝ × ℝ) = (s, 0) := by rw [mul_zero]
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => f (p.1, w * p.2)) (s, 0)
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, w * 0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
    ((hf.mdifferentiable (by simp) (s, w * 0)).hasMFDerivAt).comp (s, 0) hw.hasMFDerivAt
  rw [h2.mfderiv, h3.mfderiv, e] at h1
  exact DFunLike.congr_fun h1 v

/-- Two thin bands with the same core and the same tangent planes there are joined by bands with
this core, once one of them is turned over if necessary. -/
theorem exists_family_of_core_eq [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b)
    (hb' : IsBandGerm I b') (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hside : ∀ i s, ∃ x y : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' i) (s, 0) (0, 1) =
      x • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (1, 0) +
        y • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (0, 1)) (i : Fin n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → ∃ (Φ : ℝ × ℝ × ℝ → M) (η : ℝ), (η = 1 ∨ η = -1) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ ∧ (∀ u s t, Φ (u, s + 1, t) = Φ (u, s, t)) ∧
      (∀ u s, Φ (u, s, 0) = b i (s, 0)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Φ (u, q)) (s, 0))) ∧
      (∀ s t, |t| ≤ 1 → Φ (0, s, t) = b i (s, w * t)) ∧
      ∀ s t, |t| ≤ 1 → Φ (1, s, t) = b' i (s, w * (η * t)) := by
  obtain ⟨π, hπ, ho, hax, -⟩ := CoreTube.exists_isLatticeCover_tube o hE (hb.1 i) (hb.2.1 i)
    (hb.2.2.1 i) (fun s s' h => (hb.2.2.2.1 i i s s' h).2) (hb.2.2.2.2 i) isOpen_univ
    fun _ => mem_univ _
  obtain ⟨ε, hε, hl⟩ := CoreTube.exists_lift hπ ho (hb.1 i) (hb.2.1 i) fun s => (hax s).symm
  obtain ⟨ε', hε', hl'⟩ := CoreTube.exists_lift hπ ho (hb'.1 i) (hb'.2.1 i)
    fun s => (hcore i s).trans (hax s).symm
  refine ⟨min ε ε', lt_min hε hε', fun w hw hwε => ?_⟩
  obtain ⟨F, hF, hFp, hF0, hFπ⟩ := hl w (by
    rw [abs_of_pos hw]
    exact hwε.trans (min_le_left _ _))
  obtain ⟨F', hF', hFp', hF0', hFπ'⟩ := hl' w (by
    rw [abs_of_pos hw]
    exact hwε.trans (min_le_right _ _))
  -- the lifts are immersed along the axis
  have hd : ∀ {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ × ℝ → M}, ContDiff ℝ ∞ F →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f → (∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0))) →
      (∀ s t, |t| ≤ 1 → π (F (s, t)) = f (s, w * t)) →
      ∀ s, Injective (fderiv ℝ F (s, 0)) := fun hF hf hd h s v v' e => by
    have e1 := hd s ((mfderiv_lift hπ.1 hf hF h s v).symm.trans
      ((congrArg _ e).trans (mfderiv_lift hπ.1 hf hF h s v')))
    exact Prod.ext (Prod.mk.inj e1).1 (mul_left_cancel₀ hw.ne' (Prod.mk.inj e1).2)
  obtain ⟨η, hη, hseg⟩ := exists_injective_fderiv_segment hF hF' hF0 hF0'
    (hd hF (hb.1 i) (hb.2.2.1 i) hFπ) (hd hF' (hb'.1 i) (hb'.2.2.1 i) hFπ') fun s => by
      obtain ⟨x, y, h⟩ := hside i s
      have e0 : F' (s, 0) = F (s, 0) := (hF0' s).trans (hF0 s).symm
      have e1 := mfderiv_lift hπ.1 (hb'.1 i) hF' hFπ' s (0, 1)
      have e2 : ∀ D D' : ℝ × ℝ →L[ℝ] E, D' (0, 1) = x • D (1, 0) + y • D (0, 1) →
          D' (0, w * 1) = D (w * x, w * y) := fun D D' h => by
        have e3 : (((0 : ℝ), w * 1) : ℝ × ℝ) = w • ((0 : ℝ), (1 : ℝ)) := by simp
        have e4 : ((w * x, w * y) : ℝ × ℝ) =
            w • (x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ))) := by simp
        rw [e3, e4, map_smul, map_smul, map_add, map_smul, map_smul, h]
      rw [e0] at e1
      exact ⟨(w * x, y), hπ.2.1 (F (s, 0)) (e1.trans ((e2 _ _ h).trans
        (mfderiv_lift hπ.1 (hb.1 i) hF hFπ s (w * x, y)).symm))⟩
  let G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    (1 - q.1) • F q.2 + q.1 • F' (q.2.1, η * q.2.2)
  have hG : ContDiff ℝ ∞ G := by fun_prop
  have hG0 : ∀ u s, G (u, s, 0) = !₂[s, 0, 0] := fun u s => by
    simp only [G, mul_zero, hF0, hF0']
    module
  refine ⟨fun q => π (G q), η, hη, hπ.1.comp hG.contMDiff, fun u s t => ?_,
    fun u s => (congrArg π (hG0 u s)).trans (hax s), fun u hu s => ?_, fun s t ht => ?_,
    fun s t ht => ?_⟩
  · refine (hπ.2.2.2 _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨1, ?_⟩)
    simp only [G, hFp, hFp']
    module
  · have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => G (u, q) := by fun_prop
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun q => π (G (u, q))) (s, 0)
        ((mfderiv (𝓡 3) I π (G (u, s, 0))).comp (fderiv ℝ (fun q : ℝ × ℝ => G (u, q)) (s, 0))) :=
      ((hπ.1.mdifferentiable (by simp) (G (u, s, 0))).hasMFDerivAt).comp (s, 0)
        (hg.differentiable (by simp) (s, 0)).hasFDerivAt.hasMFDerivAt
    rw [h1.mfderiv]
    exact (hπ.2.1 _).comp (hseg u hu s)
  · simp only [G, sub_zero, one_smul, zero_smul, add_zero]
    exact hFπ s t ht
  · simp only [G, sub_self, one_smul, zero_smul, zero_add]
    refine hFπ' s (η * t) ?_
    rcases hη with rfl | rfl <;> simpa using ht

/-- **Bands with the same cores and the same tangent planes there** sweep out isotopic framed
links, in an oriented three-manifold. -/
theorem isotopicB_of_core_eq [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hside : ∀ i s, ∃ x y : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' i) (s, 0) (0, 1) =
      x • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (1, 0) +
        y • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (0, 1))
    {L L' : FramedLink I M} (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet b') :
    L.IsotopicB L' := by
  choose ε hε h using exists_family_of_core_eq o hE hb.isBandGerm hb'.isBandGerm hcore hside
  obtain ⟨δ, hδ, hδε⟩ := NormalBand.exists_pos_forall_le ε hε
  have hw : 0 < min δ 1 := lt_min hδ one_pos
  have hw1 : min δ 1 ≤ 1 := min_le_right _ _
  choose Φ η hη hΦ hp hc hd h0 h1 using fun i => h i (min δ 1) hw ((min_le_left _ _).trans (hδε i))
  have hset : ∀ {c c' : Fin n → ℝ × ℝ → M}, (∀ i s t, |t| ≤ 1 → c' i (s, t) = c i (s, t)) →
      bandSet c = bandSet c' := fun h => by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, h i s t ht⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (h i s t ht).symm⟩
  have hs : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => Φ i (u, q) := fun u i =>
    (hΦ i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have e0 : ∀ i s t, |t| ≤ 1 → Φ i (0, s, t) = thinBand (min δ 1) b i (s, t) := fun i s t ht => by
    rw [h0 i s t ht, thinBand_apply]
  let d : Fin n → ℝ × ℝ → M := fun i p => thinBand (min δ 1) b' i (p.1, η i * p.2)
  have e1 : ∀ i s t, |t| ≤ 1 → Φ i (1, s, t) = d i (s, t) := fun i s t ht =>
    (h1 i s t ht).trans (thinBand_apply _ b' i s _).symm
  have hiso := FramedLink.isotopic_of_isBandGerm_family (Φ := fun u i q => Φ i (u, q)) hΦ
    (fun u hu => ⟨hs u, fun i => hp i u, fun i => hd i u hu, fun i j s s' h =>
      hb.isBandGerm.2.2.2.1 i j s s' ((hc i u s).symm.trans (h.trans (hc j u s'))),
      fun i s => Eq.mpr (congrArg _ (hc i u s)) (hb.isBandGerm.2.2.2.2 i s)⟩)
    ((hb.thinBand hw hw1).of_eqOn_strip (hs 0) (fun i => hp i 0) e0)
    (((hb'.thinBand hw hw1).comp_sign hη).of_eqOn_strip (hs 1) (fun i => hp i 1) e1)
    (L := ⟨_, n, _, hb.thinBand hw hw1, rfl⟩) (L' := ⟨_, n, _, hb'.thinBand hw hw1, rfl⟩)
    (hset e0) (by
      refine Eq.trans ?_ (hset e1)
      rw [bandSet_eq_iUnion d]
      exact (bandSet_eq_iUnion _).trans (iUnion_congr fun i => (band_comp_sign _ hη i).symm))
  exact ((FramedLink.bandIsotopic_thinBand hb hw hw1 hL rfl).isotopic.trans _ _ _ hiso).trans _ _ _
    (FramedLink.bandIsotopic_thinBand hb' hw hw1 hL' rfl).isotopic.symm

/-- **The sides of the bands decide the framed link**: bands with the same core points and the same
tangent planes there sweep out isotopic framed links, in an oriented three-manifold. -/
theorem isotopicB_of_sides [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore : (⋃ i, range fun s => b i (s, 0)) = ⋃ j, range fun s => b' j (s, 0))
    (hside : ∀ i j s s', b i (s, 0) = b' j (s', 0) → ∃ x y : ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' j) (s', 0) (0, 1) =
        x • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (1, 0) +
          y • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (0, 1))
    {L L' : FramedLink I M} (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet b') :
    L.IsotopicB L' := by
  have hc := isCoreSystem_of_isBandFamily hb
  have hc' := isCoreSystem_of_isBandFamily hb'
  obtain ⟨τ, θ, hθ, hθ', hcomp, hsub⟩ := hc.exists_reparam hc' hcore
  have hcP : ∀ i (k : ℤ) s, b i (s + k, 0) = b i (s, 0) := fun i k s =>
    apply_add_int_of_periodic (hb.2.1 i) k s 0
  have hper : ∀ j s, ∃ k : ℤ, θ j (s + 1) = θ j s + k := fun j s =>
    (hc.2.2.2.1 (τ j) (τ j) (θ j s) (θ j (s + 1))
      ((hcomp j s).symm.trans ((hc'.2.1 j s).symm.trans (hcomp j (s + 1))))).2
  have hinj : ∀ j s s', (∃ k : ℤ, θ j s' = θ j s + k) → ∃ k : ℤ, s' = s + k := by
    rintro j s s' ⟨k, hk⟩
    refine (hc'.2.2.2.1 j j s s' ((hcomp j s).trans (Eq.trans ?_ (hcomp j s').symm))).2
    rw [hk, hcP]
  have hsurj : ∀ j u, ∃ s, ∃ k : ℤ, θ j s = u + k := fun j u => by
    obtain ⟨s, hs⟩ := hsub j (mem_range_self u)
    exact ⟨s, (hc.2.2.2.1 (τ j) (τ j) u (θ j s) (hs.symm.trans (hcomp j s))).2⟩
  refine isotopicB_of_core_eq o hE (isBandFamily_reparam hb τ hθ hθ' hper hinj) hb'
    (fun j s => hcomp j s) (fun j s => ?_)
    (hL.trans (bandSet_reparam hb.2.1 τ hsurj).symm) hL'
  -- the differential in the new parameters
  obtain ⟨x, y, h⟩ := hside (τ j) j (θ j s) s (hcomp j s).symm
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (θ j p.1, p.2))
      ((deriv (θ j) s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (s, 0) :=
    ((((hθ j).differentiable (by simp) s).hasDerivAt).comp_hasFDerivAt ((s, 0) : ℝ × ℝ)
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => b (τ j) (θ j p.1, p.2)) (s, 0)
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b (τ j)) (θ j s, 0)).comp
        ((deriv (θ j) s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
    (((hb.1 (τ j)).mdifferentiable (by simp) (θ j s, 0)).hasMFDerivAt).comp (s, 0) h1.hasMFDerivAt
  have h3 : ∀ D : ℝ × ℝ →L[ℝ] E, x • D (1, 0) + y • D (0, 1) =
      (x / deriv (θ j) s) • D (deriv (θ j) s * 1, 0) + y • D (deriv (θ j) s * 0, 1) := fun D => by
    have e : ((deriv (θ j) s * 1, 0) : ℝ × ℝ) = deriv (θ j) s • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [e, map_smul, smul_smul, div_mul_cancel₀ _ (hθ' j s), mul_zero]
  refine ⟨x / deriv (θ j) s, y, ?_⟩
  rw [h2.mfderiv]
  exact h.trans (h3 _)

end FurtherNotions.KirbyIsotopy

end
