import Canon.Knot.SatelliteLink
import Canon.Lemmas.Knot.SatelliteLinkUnique
import Canon.Lemmas.Knot.TubePoints
import Canon.Lemmas.Links2.Proofs.Knot.FramedTube
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Other.Proofs.Lemmas.Knot.Framing.Parallels

/-!
# Parallels of framed links

In the proofs the parallels of a framed link of `ℝ³` are its push-offs along the field, at the
distances `0, ε, 2ε, …` from each component.  For small `ε` they are the official parallels: up to
isotopy in the 3-sphere they are the satellites of the framed link by copies of the cores.

## Main results

* `Published2.Links.ParallelLink.isSatelliteLink_iff`: the parallels of a framed link are the
  official satellites by copies of the cores.
* `Published2.Links.ParallelLink.isParallelLink_iff`: the parallels of a framed knot are the
  official parallels `Knot.IsParallelLink`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Canon Metric Filter

namespace Published2.Links.ParallelLink

section Points

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n m : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (c : Fin m → Fin n)

/-- Points of the discs of a tube, different ones in the disc of the same component, are carried
along the components to the curves of a link. -/
theorem exists_link_of_points {a : Fin m → ℂ} (ha : ∀ i j, c i = c j → a i = a j → i = j) :
    ∃ D : Knot.Link (𝓡 3) M m, ∀ j t, D j t = T (c j) (t, a j) :=
  ⟨{ isManifold := L.isManifold
     t2Space := L.t2Space
     toFun := fun j t => T (c j) (t, a j)
     contMDiff' := fun j => Knot.Tube.contMDiff_comp_curve (T.contMDiff (c j)) contDiff_id
       contDiff_const
     periodic' := fun j t => T.periodic (c j) t _
     mfderiv_ne_zero' := fun j t =>
       Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff (c j)) (hasDerivAt_id t)
         (hasDerivAt_const t (a j)) (Or.inl one_ne_zero) (T.mfderiv_injective (c j) _)
     injective' := fun _ _ _ _ h => ⟨ha _ _ (T.injective h).1 (T.injective h).2.1,
       (T.injective h).2.2⟩ }, fun _ _ => rfl⟩

variable {a b : Fin m → ℂ} {D D' : Knot.Link (𝓡 3) M m}

/-- Links along a tube at two families of points whose segments keep the points apart are
isotopic. -/
private theorem isotopicB_of_segments (hD : ∀ j t, D j t = T (c j) (t, a j))
    (hD' : ∀ j t, D' j t = T (c j) (t, b j))
    (hab : ∀ u : ℝ, ∀ i j, c i = c j → (1 - u) • a i + u • b i = (1 - u) • a j + u • b j → i = j) :
    D.IsotopicB D' := by
  choose F hF using fun u => exists_link_of_points T c (hab (smoothTransition u))
  have hFs : Knot.Link.IsSmoothFamily F := fun i => by
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - smoothTransition p.1) • a i + smoothTransition p.1 • b i :=
      ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul contDiff_const).add
        ((smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
    exact ((T.contMDiff (c i)).comp ((Knot.Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Knot.Link.contMDiff_prod_iff_contDiff.2 hc))).congr fun p => hF p.1 i p.2
  have h0 : F 0 = D := Knot.Link.ext fun i t => by
    rw [hF, hD]
    simp [smoothTransition.zero]
  have h1 : F 1 = D' := Knot.Link.ext fun i t => by
    rw [hF, hD']
    simp [smoothTransition.one]
  exact h0 ▸ h1 ▸ Knot.Link.isotopic_of_isSmoothFamily hFs 0 1

/-- Links along a tube at two families of points, different ones in the disc of the same
component, are isotopic. -/
theorem isotopicB_of_points (ha : ∀ i j, c i = c j → a i = a j → i = j)
    (hb : ∀ i j, c i = c j → b i = b j → i = j) (hD : ∀ j t, D j t = T (c j) (t, a j))
    (hD' : ∀ j t, D' j t = T (c j) (t, b j)) : D.IsotopicB D' := by
  obtain ⟨s, hs⟩ := Complex.exists_direction fun p : Option ((Fin m × Fin m) ⊕ (Fin m × Fin m)) =>
    p.elim 1 (Sum.elim (fun q => a q.1 - a q.2) fun q => b q.1 - b q.2)
  have hs0 : s ≠ 0 := fun h => by simpa using (hs none one_ne_zero 0 1 (by simp [h])).2
  let e : Fin m → ℂ := fun j => ((j : ℕ) : ℝ) • s
  have he : Function.Injective e := fun i j h =>
    Fin.ext (Nat.cast_injective (R := ℝ) (smul_left_injective ℝ hs0 h))
  obtain ⟨E, hE⟩ := exists_link_of_points T c (a := e) fun i j _ h => he h
  have key : ∀ d : Fin m → ℂ, (∀ i j, c i = c j → i ≠ j → ∀ x y : ℝ,
      x • (d i - d j) + y • s = 0 → x = 0 ∧ y = 0) →
      ∀ (u : ℝ) (i j : Fin m), c i = c j → (1 - u) • d i + u • e i = (1 - u) • d j + u • e j →
        i = j := by
    intro d hd u i j hc h
    by_contra hij
    have h0 : (1 - u) • (d i - d j) + (u * (((i : ℕ) : ℝ) - (j : ℕ))) • s = 0 := by
      rw [← sub_eq_zero.2 h]
      simp only [e, smul_sub, sub_smul, mul_smul]
      abel
    obtain ⟨h1, h2⟩ := hd i j hc hij _ _ h0
    rw [show u = 1 by linarith, one_mul] at h2
    exact hij (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h2)))
  exact (isotopicB_of_segments T c hD hE (key a fun i j hc hij =>
      hs (some (Sum.inl (i, j))) (sub_ne_zero.2 fun h => hij (ha i j hc h)))).trans
    (isotopicB_of_segments T c hD' hE (key b fun i j hc hij =>
      hs (some (Sum.inr (i, j))) (sub_ne_zero.2 fun h => hij (hb i j hc h)))).symm

end Points

section Satellite

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The satellites of a framed link by constant points of the discs are the links isotopic to one
along a tube with these framings at any other points. -/
theorem isSatelliteLink_points_iff {T : Knot.Tube L} {f : Fin n → ℤ}
    (hf : ∀ j, T.HasFraming j (f j)) (ho : T.PreservesOrientation o) {c : Fin m → Fin n}
    {a b : Fin m → ℂ} (ha : ∀ i j, c i = c j → a i = a j → i = j)
    (hb : ∀ i j, c i = c j → b i = b j → i = j) (ha1 : ∀ i, ‖a i‖ < 1)
    {D S : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hD : ∀ j t, D j t = T (c j) (t, b j)) :
    Knot.IsSatelliteLink o L f c (fun i t => (t, a i)) S ↔ S.IsotopicB D := by
  have hc (i : Fin m) : ContDiff ℝ ∞ fun t : ℝ => (t, a i) := contDiff_id.prodMk contDiff_const
  obtain ⟨E, hE⟩ := exists_link_of_points T c ha
  have hED : E.IsotopicB D := isotopicB_of_points T c ha hb hE hD
  refine ⟨fun ⟨_, _, A, hA, hoA, S', hS', hS⟩ => ?_, fun h =>
    ⟨hc, fun i _ => ha1 i, T, hf, ho, E, hE, h.trans hED.symm⟩⟩
  exact (hS.trans (T.isotopicB_of_families A c f (fun j => hf _) (fun j => hA _) ho hoA hc hS' hE)
    ).trans hED

/-- The official parallels of a knot with framing `f` are the satellites of the `f`-framed knot by
copies of the core. -/
theorem isParallelLink_iff_isSatelliteLink
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {f : ℤ}
    {S : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} :
    Knot.IsParallelLink (Manifold.sphereOrientation 3) f K S ↔
      Knot.IsSatelliteLink (Manifold.sphereOrientation 3) K (fun _ => f) (fun _ => 0)
        (fun i t => (t, ((i : ℕ) : ℂ) / m)) S := by
  have h1 (i : Fin m) : ‖((i : ℕ) : ℂ) / m‖ < 1 := by
    simpa [Knot.parallelPattern] using Knot.norm_parallelPattern_lt_one m 0 i 0
  refine ⟨fun ⟨_, _, T, hT, ho, S', hS', hS⟩ => ⟨fun i => contDiff_id.prodMk contDiff_const,
    fun i _ => h1 i, T.twist fun _ => f, fun j => ?_, T.preservesOrientation_twist_sphere ho _, S',
    fun i s => (hS' i s).trans (T.apply_parallelPattern f i s), hS⟩,
    fun ⟨_, _, T, hT, ho, S', hS', hS⟩ => ⟨Knot.contDiff_parallelPattern m f,
      Knot.norm_parallelPattern_lt_one m f, T.twist fun _ => -f, fun j => ?_,
      T.preservesOrientation_twist_sphere ho _, S', fun i s => ?_, hS⟩⟩
  · simpa using (T.hasFraming_twist_iff (fun _ => f) j 0).2 (hT j)
  · simpa using (T.hasFraming_twist_iff (fun _ => -f) j f).2 (hT j)
  · rw [Knot.Tube.apply_parallelPattern, Knot.Tube.twist_apply, Knot.Tube.twist_apply, hS' i s]
    simp [← mul_assoc, ← Complex.exp_add]

end Satellite

section Main

/-- Parallels of the same component with the same number are equal. -/
private theorem sigma_ext {n : ℕ} {j : Fin n → ℕ} {p q : Σ i, Fin (j i)} (h1 : p.1 = q.1)
    (h2 : (p.2 : ℕ) = q.2) : p = q := by
  obtain ⟨i, k⟩ := p
  obtain ⟨l, k'⟩ := q
  obtain rfl : i = l := h1
  exact congrArg (Sigma.mk i) (Fin.ext h2)

variable (F : SpatialFramedLink) (j : Fin F.numComponents → ℕ)

/-- A framed link has a tube with its framing numbers that carries constant points of the discs to
its parallels at every small distance. -/
private theorem exists_tube_parallels :
    ∃ T : Knot.Tube (SpatialFramedLink.sphereLink F).toLink,
      (∀ i, T.HasFraming i (F.framingNumber i)) ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ b : (Σ i, Fin (j i)) → ℂ, (∀ p q, p.1 = q.1 → b p = b q → p = q) ∧
        ∀ p t, Knot.stereoInv (parallelCurve F.curve F.framing ε p ((2 * π)⁻¹ * t)) =
          T p.1 (t, b p) := by
  obtain ⟨R, T, hR, -, hT, ho, hf⟩ :=
    FramedTube.exists_tube_along (SpatialFramedLink.framedLinkEquiv F).2 one_pos
  refine ⟨T.toSphere, fun i => ?_, ho, ?_⟩
  · rw [(SpatialFramedLink.framingNumber_eq_iff F i).2
      ((Knot.FramedLink.isSelfLinkingNumber_iff_framingNumber _).2 rfl)]
    exact hf i
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (j i : ℝ) * ε < R := eventually_all.2 fun i =>
    (Continuous.tendsto' (continuous_const.mul continuous_id) 0 0 (mul_zero _)).eventually_lt_const
      hR |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hs] with ε (hε : 0 < ε) hε'
  have hb (p : Σ i, Fin (j i)) : ((-((p.2 : ℕ) : ℝ) * ε : ℝ) : ℂ) ∈
      (OpenPartialHomeomorph.univBall (0 : ℂ) R).target := by
    rw [OpenPartialHomeomorph.univBall_target _ hR, mem_ball_zero_iff, Complex.norm_real,
      norm_eq_abs, abs_mul, abs_neg, Nat.abs_cast, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 p.2.isLt.le) hε.le).trans_lt (hε' p.1)
  have hb' (p : Σ i, Fin (j i)) := (OpenPartialHomeomorph.univBall (0 : ℂ) R).right_inv (hb p)
  refine ⟨fun p => (OpenPartialHomeomorph.univBall (0 : ℂ) R).symm
    ((-((p.2 : ℕ) : ℝ) * ε : ℝ) : ℂ), fun p q h1 h2 => sigma_ext h1 ?_, fun p t => ?_⟩
  · have h3 := (hb' _).symm.trans ((congrArg (OpenPartialHomeomorph.univBall (0 : ℂ) R) h2).trans
      (hb' _))
    exact_mod_cast neg_injective (mul_right_cancel₀ hε.ne' (Complex.ofReal_injective h3))
  · refine congrArg Knot.stereoInv (Eq.trans ?_ (hT _ _ _).symm)
    rw [hb', Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rfl

/-- **Parallels of framed links.**  For small distances the parallels of a framed link of `ℝ³` in
the proofs, `j i` of them for the component `i`, are up to isotopy in the 3-sphere the official
satellites `Knot.IsSatelliteLink` of the link with its framing numbers by `j i` copies of the core
of the component `i`. -/
theorem isSatelliteLink_iff :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ M, F.IsParallelLink j ε M →
      ∃ e : (Σ i, Fin (j i)) ≃ Fin M.numComponents,
      ∀ S : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M.numComponents,
        Knot.IsSatelliteLink (Manifold.sphereOrientation 3) (SpatialFramedLink.sphereLink F).toLink
          (SpatialFramedLink.sphereLink F).framing (fun a => (e.symm a).1)
          (fun a t => (t, (((e.symm a).2 : ℕ) : ℂ) / j (e.symm a).1)) S ↔
        S.IsotopicB (Knot.Link.ofPeriodOne M (Equiv.refl _)).toSphere := by
  obtain ⟨T, hf, ho, h⟩ := exists_tube_parallels F j
  filter_upwards [h] with ε ⟨b, hb, hbT⟩ M ⟨e, he⟩
  refine ⟨e, fun S => isSatelliteLink_points_iff hf ho (b := fun a => b (e.symm a))
    (fun a c h1 h2 => e.symm.injective (sigma_ext h1 ?_))
    (fun a c h1 h2 => e.symm.injective (hb _ _ h1 h2)) (fun a => ?_) fun a t => ?_⟩
  · have h3 : (j (e.symm a).1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (e.symm a).2.pos.ne'
    exact_mod_cast (div_left_inj' h3).1 (h2.trans
      (congrArg (fun i => (((e.symm c).2 : ℕ) : ℂ) / j i) h1.symm))
  · rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_lt_one
      (Nat.cast_pos.2 (e.symm a).2.pos)]
    exact Nat.cast_lt.2 (e.symm a).2.isLt
  · rw [← hbT, ← he, e.apply_symm_apply]
    rfl

/-- **Parallels of framed knots.**  For small distances `ε` the `k` parallels of a framed knot of
`ℝ³` in the proofs are up to isotopy in the 3-sphere the official `k`-parallels
`Knot.IsParallelLink` of the knot, the framing being the self-linking number. -/
theorem isParallelLink_iff (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) {f : ℤ}
    (hf : K.IsSelfLinkingNumber f) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ S : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k,
      Knot.IsParallelLink (Manifold.sphereOrientation 3) f K.toLink.toSphere S ↔
        ∃ (M : Link) (e : Fin k ≃ Fin M.numComponents),
          (SpatialFramedLink.framedLinkEquiv.symm ⟨1, K⟩).IsParallelLink (fun _ => k) ε M ∧
            S.IsotopicB (Knot.Link.ofPeriodOne M e).toSphere := by
  set F := SpatialFramedLink.framedLinkEquiv.symm ⟨1, K⟩
  have hK : (SpatialFramedLink.sphereLink F).toLink = K.toLink.toSphere :=
    congrArg (fun K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 => K.toLink.toSphere)
      K.ofPeriodOneFramed_toPeriodOneFramed
  obtain ⟨T, hT, ho, h⟩ := exists_tube_parallels F fun _ => k
  filter_upwards [h, F.eventually_exists_isParallelLink fun _ => k] with ε ⟨b, hb, hbT⟩ hM S
  have key (M : Link) (e : Fin k ≃ Fin M.numComponents)
      (h : F.IsParallelLink (fun _ => k) ε M) :
      Knot.IsParallelLink (Manifold.sphereOrientation 3) f K.toLink.toSphere S ↔
        S.IsotopicB (Knot.Link.ofPeriodOne M e).toSphere := by
    obtain ⟨e₀, he₀⟩ := h
    rw [isParallelLink_iff_isSatelliteLink, ← hK]
    refine isSatelliteLink_points_iff (fun i => ?_) ho (b := fun a => b (e₀.symm (e a)))
      (fun a c _ h => Knot.parallelRadius_injective k h)
      (fun a c _ h =>
        e.injective (e₀.symm.injective (hb _ _ (Subsingleton.elim (α := Fin 1) _ _) h)))
      (fun a => ?_) fun a t => ?_
    · rw [Fin.fin_one_eq_zero i, ← (Knot.FramedLink.isSelfLinkingNumber_iff_framingNumber K).1 hf]
      exact hT (0 : Fin 1)
    · simpa [Knot.parallelPattern] using Knot.norm_parallelPattern_lt_one k 0 a 0
    · rw [show (0 : Fin 1) = (e₀.symm (e a)).1 from Subsingleton.elim _ _]
      refine Eq.trans ?_ (hbT _ t)
      rw [← he₀, e₀.apply_symm_apply]
      rfl
  refine ⟨fun h => ?_, fun ⟨M, e, hM, h⟩ => (key M e hM).2 h⟩
  obtain ⟨M, e₀, he₀⟩ := hM
  exact ⟨M, ((Equiv.uniqueSigma fun _ : Fin 1 => Fin k).symm.trans e₀), ⟨e₀, he₀⟩,
    (key M _ ⟨e₀, he₀⟩).1 h⟩

end Main

end Published2.Links.ParallelLink
