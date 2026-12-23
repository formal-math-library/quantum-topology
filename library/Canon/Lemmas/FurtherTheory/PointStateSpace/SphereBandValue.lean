/-
The value of a framed link of the 3-sphere from a diagram of the cores of its bands.
-/
import Canon.Lemmas.WRT.SphereLinkPairValue
import Canon.Lemmas.WRT.PairTransport
import Canon.Lemmas.WRT.PointStateSpace.TorusPairs

/-!
# Values of bands with a drawn core

A family of bands of the 3-sphere becomes, made thin, the family of real strips of tubes whose
cores are the cores of the bands.  So if a diagram draws the cores, the framed link has the value
`η` times the bracket of the diagram with some twists on the components.

## Main results

* `FurtherTheory.exists_isPairValue_of_core`: this statement.
-/

open scoped Manifold ContDiff
open Set Metric Skein WRT

noncomputable section

namespace FurtherTheory

/-- The point `(s, w)` of the parameters of a thin tube in the coordinates of an axis. -/
def thinCoords (a : ℝ) (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  CoreTube.squeeze a (tubeCoords q)

/-- The three coordinates of a point of a thin tube. -/
theorem thinCoords_apply (a : ℝ) (q : ℝ × ℂ) :
    thinCoords a q 0 = q.1 / (2 * Real.pi) ∧ thinCoords a q 1 = a * Real.arctan q.2.re ∧
      thinCoords a q 2 = a * Real.arctan q.2.im := by
  simp [thinCoords, CoreTube.squeeze_apply, tubeCoords_apply]

/-- **A thin tube along a band.**  Inside a neighbourhood of its core a band is, made thin, the
family of real segments of an embedded tube. -/
theorem exists_thinTube {b : ℝ × ℝ → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hb : IsBandFamily (𝓡 3) fun _ : Fin 1 => b)
    {V : Set ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hV : IsOpen V)
    (hbV : ∀ s, b (s, 0) ∈ V) :
    ∃ (a : ℝ) (τ : ℝ × ℂ → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      0 < a ∧ a ≤ 1 ∧ ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ ∧
      (∀ s w, τ (s + 2 * Real.pi, w) = τ (s, w)) ∧
      (∀ q, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ q)) ∧
      (∀ q, τ q ∈ V) ∧
      (∀ s t w w', τ (s, w) = τ (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ s t : ℝ, τ (s, (t : ℂ)) = b (s / (2 * Real.pi), a * Real.arctan t) := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := hb
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  obtain ⟨Ψ, hΨ, hΨper, hΨb, hax⟩ := CoreTube.exists_preservesAt_axis (Manifold.sphereOrientation 3)
    finrank_euclideanSpace_fin (hsm 0) (hper 0) (fun s => himm 0 s 0 h0) fun s => hint 0 s 0 h0
  obtain ⟨r, hr, hnear, hone⟩ := CoreTube.exists_pos_forall_preservesAt_box hΨ hΨper
    (b := b) (fun s => by rw [hΨb _ (by simp)]; simp) hax
    (fun s s' h => (hinj 0 0 s 0 s' 0 h0 h0 h).2.2) hV hbV
  let a : ℝ := min (r / 2) 1
  have ha : 0 < a := lt_min (half_pos hr) one_pos
  have hsmall : ∀ x : ℝ, |a * Real.arctan x| ≤ r := fun x => by
    have := CoreTube.abs_mul_arctan_lt ha x
    linarith [min_le_left (r / 2) (1 : ℝ)]
  have hbox : ∀ q, |thinCoords a q 1| ≤ r ∧ |thinCoords a q 2| ≤ r := fun q => by
    obtain ⟨-, h1, h2⟩ := thinCoords_apply a q
    rw [h1, h2]
    exact ⟨hsmall _, hsmall _⟩
  have hlin : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tubeCoords := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact tubeCoords.contDiff.contMDiff
  have hsq : ContMDiff (𝓡 3) (𝓡 3) ∞ (Ψ ∘ CoreTube.squeeze a) :=
    hΨ.comp (CoreTube.contDiff_squeeze a).contMDiff
  refine ⟨a, Ψ ∘ thinCoords a, ha, min_le_right _ _, hsq.comp hlin,
    fun s w => apply_squeeze_add_two_pi hΨper a s w, fun q => ?_,
    fun q => (hnear _ (hbox q).1 (hbox q).2).2, fun s t w w' h => ?_, fun s t => ?_⟩
  · have hd := mfderiv_comp (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (I' := 𝓡 3) (I'' := 𝓡 3) q
      (hsq.mdifferentiableAt (x := tubeCoords q) (by simp)) (hlin.mdifferentiableAt (by simp))
    have hl : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) tubeCoords q = tubeCoords := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact tubeCoords.fderiv
    have hp : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
        (Ψ ∘ CoreTube.squeeze a) (tubeCoords q) :=
      Manifold.Orientation.PreservesAt.comp (hnear _ (hbox q).1 (hbox q).2).1
        (CoreTube.preservesAt_squeeze ha _) (hΨ.mdifferentiableAt (by simp))
        ((CoreTube.contDiff_squeeze a).differentiable (by simp) _).mdifferentiableAt
    rw [show Ψ ∘ thinCoords a = (Ψ ∘ CoreTube.squeeze a) ∘ tubeCoords from rfl, hd, hl]
    exact (Skein.injective_mfderiv_of_preservesAt hp).comp injective_tubeCoords
  · obtain ⟨k, hk⟩ := hone _ _ (hbox _).1 (hbox _).2 (hbox _).1 (hbox _).2 h
    obtain ⟨e0, e1, e2⟩ := thinCoords_apply a (s, w)
    obtain ⟨f0, f1, f2⟩ := thinCoords_apply a (t, w')
    have k0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have k1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have k2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp only [CoreTube.add_zsmul_single_apply, e0, e1, e2, f0, f1, f2, if_true, Fin.reduceEq,
      if_false, add_zero] at k0 k1 k2
    refine ⟨Complex.ext (Real.arctan_injective (mul_left_cancel₀ ha.ne' k1)).symm
      (Real.arctan_injective (mul_left_cancel₀ ha.ne' k2)).symm, -k, ?_⟩
    field_simp at k0
    push_cast
    linarith
  · obtain ⟨e0, e1, e2⟩ := thinCoords_apply a (s, (t : ℂ))
    rw [Function.comp_apply, hΨb _ (by simp [e2]), e0, e1]
    simp

/-- A tube along every band of a family, with the cores of the bands. -/
theorem exists_tubes {m : ℕ} {b : Fin m → ℝ × ℝ → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hb : IsBandFamily (𝓡 3) b) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L)
      (δ : Fin m → ℝ),
      (∀ i t, L i t = b i (t / (2 * Real.pi), 0)) ∧ (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧
      bandSet (fun i (q : ℝ × ℝ) => T i (q.1, (q.2 : ℂ))) =
        bandSet (fun i (q : ℝ × ℝ) => b i (q.1, δ i * q.2)) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  obtain ⟨V, hVo, hCV, hVd⟩ := exists_disjoint_isOpen (C := fun i => range fun s => b i (s, 0))
    (fun i => Function.Periodic.compact_of_continuous (c := (1 : ℝ)) (fun s => hb.2.1 i s 0)
      one_ne_zero
      ((hb.1 i).continuous.comp (continuous_id.prodMk continuous_const)))
    fun i j hij => by
      rw [Set.disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact hij (hb.2.2.2.1 j i t 0 s 0 h0 h0 ht).1.symm
  choose a τ ha ha1 hs hp hd hV hi hreal using fun i => exists_thinTube (b := b i)
    ⟨fun _ => hb.1 i, fun _ => hb.2.1 i, fun _ => hb.2.2.1 i,
      fun k l s t s' t' ht ht' h => ⟨Subsingleton.elim k l, (hb.2.2.2.1 i i s t s' t' ht ht' h).2⟩,
      fun _ => hb.2.2.2.2 i⟩ (hVo i) fun s => hCV i ⟨s, rfl⟩
  have hsep : ∀ i j s t w w', τ i (s, w) = τ j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i j s t w w' h => by
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hVd i j hij) (hV i _) (h ▸ hV j _)
    exact ⟨rfl, hi i s t w w' h⟩
  have hcore : ∀ i (t : ℝ), τ i (t, 0) = b i (t / (2 * Real.pi), 0) := fun i t => by
    have h := hreal i t 0
    rwa [Complex.ofReal_zero, Real.arctan_zero, mul_zero] at h
  let L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m :=
    { toFun := fun i t => τ i (t, 0)
      contMDiff' := fun i => Knot.Tube.contMDiff_comp_curve (hs i) contDiff_id contDiff_const
      periodic' := fun i t => hp i t 0
      mfderiv_ne_zero' := fun i t => Knot.Tube.mfderiv_comp_ne_zero (hs i) (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hd i _)
      injective' := fun i j s t h =>
        ⟨(hsep i j s t 0 0 h).1, (hsep i j s t 0 0 h).2.2⟩ }
  let T : Knot.Tube L :=
    { toFun := τ
      contMDiff' := hs
      periodic' := hp
      mfderiv_injective' := hd
      injective' := hsep
      core' := fun i t => rfl }
  refine ⟨L, T, fun i => a i * (Real.pi / 4), hcore,
    fun i => ⟨mul_pos (ha i) (div_pos Real.pi_pos four_pos), ?_⟩, ?_⟩
  · exact mul_le_one₀ (ha1 i) (by positivity) (by linarith [Real.pi_lt_four])
  · refine Set.ext fun x => exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨s, t, ht, rfl⟩
      refine ⟨s / (2 * Real.pi), Real.arctan t / (Real.pi / 4), ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := abs_le.1 ht
        have l1 := Real.arctan_strictMono.monotone h1
        have l2 := Real.arctan_strictMono.monotone h2
        rw [Real.arctan_neg, Real.arctan_one] at l1
        rw [Real.arctan_one] at l2
        rw [abs_div, abs_of_pos (by positivity : 0 < Real.pi / 4), div_le_one (by positivity)]
        exact abs_le.2 ⟨l1, l2⟩
      · show _ = τ i (s, (t : ℂ))
        rw [hreal]
        show b i (_, a i * (Real.pi / 4) * _) = _
        rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]
    · rintro ⟨s, t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      have hmem : Real.pi / 4 * t ∈ Icc (Real.arctan (-1)) (Real.arctan 1) := by
        rw [Real.arctan_neg, Real.arctan_one]
        constructor <;> nlinarith [Real.pi_pos]
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        Real.continuous_arctan.continuousOn hmem
      refine ⟨2 * Real.pi * s, u, abs_le.2 hu, ?_⟩
      show τ i (2 * Real.pi * s, (u : ℂ)) = _
      rw [hreal, hue, mul_div_cancel_left₀ _ (by positivity), ← mul_assoc]

/-- **The value of bands with a drawn core.**  If a diagram draws the cores of a family of bands
of the 3-sphere, then the framed link they make has the value `η` times the bracket of the
diagram, each component with some power of the twist factor. -/
theorem exists_isPairValue_of_core (p : ℕ) (A : ℂˣ) {m : ℕ}
    {b : Fin (0 + m) → ℝ × ℝ → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hb : IsBandFamily (𝓡 3) b)
    {Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hΛ : (Λ : Set ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = bandSet b)
    (D : Diagram.PD) (o : D.Orientation) (e : D.Component → Fin (0 + m))
    (he : ∀ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + m),
      (∀ i t, L i t = b i (t / (2 * Real.pi), 0)) →
      ∀ fr : Fin (0 + m) → ℤ, IsFramedDiagramVia D o (fun a => fr (e a)) e ⟨L, fr⟩) :
    ∃ a : D.Component → ℤ, IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) Λ (eta p A * LinkPoly.multiBracketAt A D fun c =>
        Polynomial.C (((twistFactor A 1 ^ a c : ℂˣ) : ℂ)) * Polynomial.X) := by
  obtain ⟨L, T, δ, hL, hδ, hT⟩ := exists_tubes hb
  obtain ⟨B, B', hB, hB', hiso⟩ := exists_bandIsotopic_thin hb hδ
  obtain ⟨ψ, hψ, hψ0, -, hψ1⟩ :=
    (hiso.ambientIsotopic finrank_euclideanSpace_fin).exists_diffeomorph_family
  have hψo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
  refine ⟨_, IsPairValue.of_homeomorph (TorusCores.isPairValue_band p A T D o e (he L hL))
    (ψ 1).toHomeomorph (ψ 1).contMDiff hψo ?_⟩
  have hall : (T.band (Fin.natAddEmb 0 (m := m)) : Set ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      bandSet fun i (q : ℝ × ℝ) => T i (q.1, (q.2 : ℂ)) := by
    show bandSet (fun (j : Fin m) (q : ℝ × ℝ) => T (Fin.natAdd 0 j) (q.1, (q.2 : ℂ))) = _
    refine Set.ext fun x => ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩,
      fun ⟨i, hi⟩ => ⟨Fin.cast (Nat.zero_add m) i, ?_⟩⟩
    show ∃ s t, |t| ≤ 1 ∧ T (Fin.natAdd 0 (Fin.cast (Nat.zero_add m) i)) (s, ((t : ℝ) : ℂ)) = x
    rwa [show Fin.natAdd 0 (Fin.cast (Nat.zero_add m) i) = i from Fin.ext (by simp)]
  rw [hall, hT, ← hB', hΛ, ← hB]
  exact hψ1.symm

end FurtherTheory
