/-
Families of self-embeddings of the open solid torus that fix the core, and the knots they move
inside a tube.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.FundamentalGroup.TorusLoop

/-!
# Moving curves inside a tube

The open solid torus is parametrized by `ℝ × ℂ`, the first coordinate being taken modulo `2π`.
A *core family* is a smooth family `Γ u`, `u ∈ ℝ`, of maps of `ℝ × ℂ` to itself that descend to
embeddings of the open solid torus fixing every point of the core `w = 0`
(`Knot.IsCoreFamily`).  If a tube carries the curve `Γ u₀ ∘ c` to a knot for one parameter `u₀`,
it carries `Γ u ∘ c` to a knot for every `u`, and these knots form a smooth family: they are all
isotopic, through knots that meet the core of the tube only where `c` does
(`Knot.Tube.exists_isSmoothFamily_of_isCoreFamily`).

Two sources of core families are treated here: maps that are linear on every disc,
`(t, w) ↦ (t, re w · a t + im w · b t)` for a smooth periodic frame `(a, b)` of the plane
(`Knot.isCoreFamily_of_frame`), and reparametrizations of a family.

The last part shows that the homology class of the parallel of a tube does not change along a
smooth family of knots that avoid the component
(`Knot.Tube.parallelHomology_eq_one_iff_of_isSmoothFamily`).
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Knot

/-- A smooth family `Γ u` of maps of `ℝ × ℂ` to itself that descend to embeddings of the open
solid torus `S¹ × ℂ` fixing the core: the family is jointly smooth; each member commutes with the
shift of the circle coordinate by `2π`, fixes the points `(t, 0)`, has injective differential,
and sends two points to the same point of the solid torus only if they are the same point of the
solid torus. -/
structure IsCoreFamily (Γ : ℝ → ℝ × ℂ → ℝ × ℂ) : Prop where
  /-- The family is jointly smooth. -/
  contDiff : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => Γ x.1 x.2
  /-- Each member commutes with the shift of the circle coordinate by one period. -/
  map_add : ∀ u t w, Γ u (t + 2 * π, w) = ((Γ u (t, w)).1 + 2 * π, (Γ u (t, w)).2)
  /-- Each member fixes the points of the core. -/
  core : ∀ u t, Γ u (t, 0) = (t, 0)
  /-- Each member is injective on the solid torus. -/
  inj : ∀ u p q, (Γ u p).2 = (Γ u q).2 → (∃ k : ℤ, (Γ u p).1 - (Γ u q).1 = k * (2 * π)) →
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π)
  /-- The differential of each member is injective. -/
  fderiv_inj : ∀ u p, Function.Injective (fderiv ℝ (Γ u) p)

namespace IsCoreFamily

variable {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}

/-- Each member of a core family commutes with the shifts of the circle coordinate by whole
periods. -/
theorem map_add_int (hΓ : IsCoreFamily Γ) (u t : ℝ) (k : ℤ) (w : ℂ) :
    Γ u (t + k * (2 * π), w) = ((Γ u (t, w)).1 + k * (2 * π), (Γ u (t, w)).2) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have h : t + ((k : ℝ) + 1) * (2 * π) = t + (k : ℝ) * (2 * π) + 2 * π := by ring
    rw [h, hΓ.map_add, ih]
    refine Prod.ext ?_ rfl
    simp only
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h : t + (-(k : ℝ)) * (2 * π) = t + (-(k : ℝ) - 1) * (2 * π) + 2 * π := by ring
    rw [h, hΓ.map_add] at ih
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp only at h1 h2
    refine Prod.ext ?_ h2
    simp only
    linarith

/-- Two points of `ℝ × ℂ` over the same point of the solid torus have images over the same point
of the solid torus. -/
theorem apply_congr (hΓ : IsCoreFamily Γ) (u : ℝ) {p q : ℝ × ℂ} (h₂ : p.2 = q.2)
    (h₁ : ∃ k : ℤ, p.1 - q.1 = k * (2 * π)) :
    (Γ u p).2 = (Γ u q).2 ∧ ∃ k : ℤ, (Γ u p).1 - (Γ u q).1 = k * (2 * π) := by
  obtain ⟨k, hk⟩ := h₁
  have hp : p = (q.1 + k * (2 * π), q.2) := Prod.ext (by simp only; linarith) h₂
  rw [hp, hΓ.map_add_int]
  exact ⟨rfl, k, by simp⟩

/-- A member of a core family sends the points off the core to points off the core. -/
theorem snd_ne_zero (hΓ : IsCoreFamily Γ) (u : ℝ) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    (Γ u p).2 ≠ 0 := by
  intro h0
  have h := hΓ.inj u p ((Γ u p).1, 0) (by rw [hΓ.core, h0]) ⟨0, by rw [hΓ.core]; simp⟩
  exact hp h.1

/-- A core family run through by a smooth function of the parameter is a core family. -/
theorem reparam (hΓ : IsCoreFamily Γ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsCoreFamily fun u => Γ (φ u) where
  contDiff := hΓ.contDiff.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd)
  map_add u := hΓ.map_add (φ u)
  core u := hΓ.core (φ u)
  inj u := hΓ.inj (φ u)
  fderiv_inj u := hΓ.fderiv_inj (φ u)

end IsCoreFamily

/-- Two complex numbers `a`, `b` with `Im (conj a · b) ≠ 0` are linearly independent over the
real numbers. -/
theorem frame_eq_zero {a b : ℂ} (hab : ((starRingEnd ℂ) a * b).im ≠ 0) {x y : ℝ}
    (h : (x : ℂ) * a + (y : ℂ) * b = 0) : x = 0 ∧ y = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero, Complex.zero_im] at hre him
  have hdet : ((starRingEnd ℂ) a * b).im = a.re * b.im - a.im * b.re := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hdet] at hab
  have hx : x * (a.re * b.im - a.im * b.re) = 0 := by linear_combination b.im * hre - b.re * him
  have hy : y * (a.re * b.im - a.im * b.re) = 0 := by linear_combination a.re * him - a.im * hre
  exact ⟨(mul_eq_zero.1 hx).resolve_right hab, (mul_eq_zero.1 hy).resolve_right hab⟩

/-- **Families that are linear on every disc.**  Let `(a u t, b u t)` be a frame of the plane
depending smoothly on `(u, t)` and periodically on `t`.  The maps
`(t, w) ↦ (t, re w · a u t + im w · b u t)` form a core family. -/
theorem isCoreFamily_of_frame {a b : ℝ → ℝ → ℂ}
    (ha : ContDiff ℝ ∞ fun x : ℝ × ℝ => a x.1 x.2) (hb : ContDiff ℝ ∞ fun x : ℝ × ℝ => b x.1 x.2)
    (hpa : ∀ u t, a u (t + 2 * π) = a u t) (hpb : ∀ u t, b u (t + 2 * π) = b u t)
    (hab : ∀ u t, ((starRingEnd ℂ) (a u t) * b u t).im ≠ 0) :
    IsCoreFamily fun u p => (p.1, (p.2.re : ℂ) * a u p.1 + (p.2.im : ℂ) * b u p.1) := by
  have hsm : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ =>
      (x.2.1, (x.2.2.re : ℂ) * a x.1 x.2.1 + (x.2.2.im : ℂ) * b x.1 x.2.1) := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => (x.1, x.2.1) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => x.2.2 := contDiff_snd.comp contDiff_snd
    have hre : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => ((x.2.2.re : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp h2)
    have him : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => ((x.2.2.im : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp h2)
    exact (contDiff_fst.comp contDiff_snd).prodMk
      ((hre.mul (ha.comp h1)).add (him.mul (hb.comp h1)))
  refine ⟨hsm, fun u t w => ?_, fun u t => ?_, fun u p q h₂ h₁ => ?_, fun u p => ?_⟩
  · simp only [hpa, hpb]
  · simp
  · obtain ⟨k, hk⟩ := h₁
    simp only at hk h₂
    have hp1 : p.1 = q.1 + k * (2 * π) := by linarith
    have hPa : Function.Periodic (a u) (2 * π) := fun t => hpa u t
    have hPb : Function.Periodic (b u) (2 * π) := fun t => hpb u t
    have hA : a u p.1 = a u q.1 := by
      rw [hp1]
      exact (hPa.int_mul k) q.1
    have hB : b u p.1 = b u q.1 := by
      rw [hp1]
      exact (hPb.int_mul k) q.1
    rw [hA, hB] at h₂
    have h0 : (((p.2.re - q.2.re : ℝ) : ℂ)) * a u q.1 + ((p.2.im - q.2.im : ℝ) : ℂ) * b u q.1 = 0 := by
      push_cast
      linear_combination h₂
    obtain ⟨hx, hy⟩ := frame_eq_zero (hab u q.1) h0
    exact ⟨Complex.ext (by linarith) (by linarith), k, hk⟩
  · set f : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, (p.2.re : ℂ) * a u p.1 + (p.2.im : ℂ) * b u p.1)
      with hf
    have hfd : DifferentiableAt ℝ f p :=
      ((hsm.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ f).differentiable
        (by simp)) p
    refine (injective_iff_map_eq_zero (fderiv ℝ f p)).2 fun v hv => ?_
    -- the circle coordinate of the velocity
    have h1 : (fderiv ℝ f p v).1 = v.1 := by
      have e1 : HasFDerivAt (fun q : ℝ × ℂ => (f q).1)
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (fderiv ℝ f p)) p := hfd.hasFDerivAt.fst
      have e2 : HasFDerivAt (fun q : ℝ × ℂ => (f q).1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
        hasFDerivAt_fst
      exact congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ => A v) (e1.unique e2)
    have hv1 : v.1 = 0 := by rw [← h1, hv]; rfl
    -- the disc coordinate of the velocity
    have e3 : HasDerivAt (fun r : ℝ => f (p + r • v)) (fderiv ℝ f p v) 0 := by
      have hline : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      exact hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have e4 : HasDerivAt (fun r : ℝ => f (p + r • v))
        ((0 : ℝ), (v.2.re : ℂ) * a u p.1 + (v.2.im : ℂ) * b u p.1) 0 := by
      have e5 : (fun r : ℝ => f (p + r • v)) = fun r : ℝ =>
          f p + r • ((0 : ℝ), (v.2.re : ℂ) * a u p.1 + (v.2.im : ℂ) * b u p.1) := by
        funext r
        refine Prod.ext ?_ ?_
        · simp [hf, hv1]
        · simp only [hf, Prod.fst_add, Prod.smul_fst, hv1, Prod.snd_add,
            Prod.smul_snd, Complex.add_re, Complex.add_im, smul_eq_mul, Complex.real_smul,
            Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_zero, add_zero]
          push_cast
          ring
      rw [e5]
      have e6 := ((hasDerivAt_id (0 : ℝ)).smul_const
        ((0 : ℝ), (v.2.re : ℂ) * a u p.1 + (v.2.im : ℂ) * b u p.1)).const_add (f p)
      simpa using e6
    have e7 := e3.unique e4
    rw [hv] at e7
    have e8 : (v.2.re : ℂ) * a u p.1 + (v.2.im : ℂ) * b u p.1 = 0 := (congrArg Prod.snd e7).symm
    obtain ⟨hx, hy⟩ := frame_eq_zero (hab u p.1) e8
    exact Prod.ext hv1 (Complex.ext hx hy)

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A curve in `ℝ × ℂ` is carried by a smooth map to a curve whose differential vanishes where
the velocity of the curve vanishes. -/
theorem mfderiv_comp_eq_zero {f : ℝ × ℂ → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {γ : ℝ → ℝ × ℂ} {t : ℝ}
    (hγ : HasDerivAt γ 0 t) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => f (γ t)) t = 0 := by
  have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f ((γ t).1, (γ t).2) :=
    (hf.mdifferentiable (by simp)) _
  have h₁ : HasDerivAt (fun t => (γ t).1) 0 t := hγ.fst
  have h₂ : HasDerivAt (fun t => (γ t).2) 0 t := hγ.snd
  have hd₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => (γ t).1) t :=
    h₁.differentiableAt.mdifferentiableAt
  have hd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (γ t).2) t :=
    h₂.differentiableAt.mdifferentiableAt
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t => ((γ t).1, (γ t).2)) t :=
    hd₁.prodMk hd₂
  have hcm : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t => ((γ t).1, (γ t).2)) t =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => (γ t).1) t).prod
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (γ t).2) t) :=
    mfderiv_prodMk hd₁ hd₂
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ fun t => ((γ t).1, (γ t).2)) t =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f ((γ t).1, (γ t).2)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t => ((γ t).1, (γ t).2)) t) :=
    mfderiv_comp t hfd hcd
  have e₁ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => (γ t).1) t = 0 := by
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h₁.deriv,
      ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  have e₂ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (γ t).2) t = 0 := by
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h₂.deriv,
      ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ fun t => ((γ t).1, (γ t).2)) t = 0
  rw [h1, hcm, e₁, e₂]
  refine ContinuousLinearMap.ext fun v => ?_
  exact map_zero (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f ((γ t).1, (γ t).2))

/-- **Moving a knot inside a tube.**  Let `Γ` be a core family and `c` a smooth curve in `ℝ × ℂ`.
If the tube `T` carries the curve `Γ u₀ ∘ c` to a knot for one parameter `u₀`, it carries
`Γ u ∘ c` to a knot for every `u`, and these knots form a smooth family. -/
theorem exists_isSmoothFamily_of_isCoreFamily (T : Tube L) (i : Fin n)
    {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsCoreFamily Γ) {c : ℝ → ℝ × ℂ} (hc : ContDiff ℝ ∞ c)
    (u₀ : ℝ) {D : Link (𝓡 3) M 1} (hD : ∀ t, D 0 t = T i (Γ u₀ (c t))) :
    ∃ F : ℝ → Link (𝓡 3) M 1, Link.IsSmoothFamily F ∧ ∀ u t, F u 0 t = T i (Γ u (c t)) := by
  have := D.isManifold
  have := D.t2Space
  have hΓu : ∀ u, ContDiff ℝ ∞ (Γ u) := fun u =>
    hΓ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hγ : ∀ u, ContDiff ℝ ∞ fun t => Γ u (c t) := fun u => (hΓu u).comp hc
  -- the curve closes up in the solid torus
  have hper : ∀ t, (c (t + 2 * π)).2 = (c t).2 ∧
      ∃ k : ℤ, (c (t + 2 * π)).1 - (c t).1 = k * (2 * π) := by
    intro t
    have h := D.periodic 0 t
    rw [hD, hD] at h
    obtain ⟨-, h2, h1⟩ := T.injective (s := (Γ u₀ (c (t + 2 * π))).1)
      (w := (Γ u₀ (c (t + 2 * π))).2) (t := (Γ u₀ (c t)).1) (w' := (Γ u₀ (c t)).2) h
    exact hΓ.inj u₀ _ _ h2 h1
  -- its velocity does not vanish
  have hvel : ∀ t, deriv c t ≠ 0 := by
    intro t h0
    apply D.mfderiv_ne_zero 0 t
    have e : D 0 = fun t => T i (Γ u₀ (c t)) := funext hD
    rw [e]
    refine mfderiv_comp_eq_zero (T.contMDiff i) ?_
    have h1 : HasDerivAt c 0 t := h0 ▸ (hc.differentiable (by simp) t).hasDerivAt
    have h2 := ((hΓu u₀).differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t h1
    rw [map_zero] at h2
    exact h2
  -- it is injective on the circle
  have hinj : ∀ s t, (c s).2 = (c t).2 → (∃ k : ℤ, (c s).1 - (c t).1 = k * (2 * π)) →
      ∃ k : ℤ, s - t = k * (2 * π) := by
    intro s t h2 h1
    obtain ⟨h2', h1'⟩ := hΓ.apply_congr u₀ h2 h1
    have h : D 0 s = D 0 t := by
      rw [hD, hD]
      exact (T.apply_eq_iff (s := (Γ u₀ (c s)).1) (w := (Γ u₀ (c s)).2)
        (t := (Γ u₀ (c t)).1) (w' := (Γ u₀ (c t)).2)).2 ⟨rfl, h2', h1'⟩
    exact (D.injective h).2
  let F : ℝ → Link (𝓡 3) M 1 := fun u =>
    { toFun := fun _ t => T i (Γ u (c t))
      contMDiff' := fun _ => contMDiff_comp_curve (T.contMDiff i)
        (c₁ := fun t => (Γ u (c t)).1) (c₂ := fun t => (Γ u (c t)).2)
        (contDiff_fst.comp (hγ u)) (contDiff_snd.comp (hγ u))
      periodic' := fun _ t => by
        obtain ⟨h2, h1⟩ := hper t
        obtain ⟨h2', h1'⟩ := hΓ.apply_congr u h2 h1
        exact (T.apply_eq_iff (s := (Γ u (c (t + 2 * π))).1) (w := (Γ u (c (t + 2 * π))).2)
          (t := (Γ u (c t)).1) (w' := (Γ u (c t)).2)).2 ⟨rfl, h2', h1'⟩
      mfderiv_ne_zero' := fun _ t => by
        have h1 : HasDerivAt c (deriv c t) t := (hc.differentiable (by simp) t).hasDerivAt
        have h2 : HasDerivAt (fun t => Γ u (c t)) (fderiv ℝ (Γ u) (c t) (deriv c t)) t :=
          ((hΓu u).differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t h1
        have hne : fderiv ℝ (Γ u) (c t) (deriv c t) ≠ 0 := fun h0 =>
          hvel t (hΓ.fderiv_inj u (c t) (h0.trans (map_zero _).symm))
        refine mfderiv_comp_ne_zero (T.contMDiff i) (c₁ := fun t => (Γ u (c t)).1)
          (c₂ := fun t => (Γ u (c t)).2) h2.fst h2.snd ?_ (T.mfderiv_injective i _)
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        exact hne (Prod.ext hcon.1 hcon.2)
      injective' := fun _ _ s t h => by
        refine ⟨Subsingleton.elim _ _, ?_⟩
        obtain ⟨-, h2, h1⟩ := T.injective (s := (Γ u (c s)).1) (w := (Γ u (c s)).2)
          (t := (Γ u (c t)).1) (w' := (Γ u (c t)).2) h
        obtain ⟨h2', h1'⟩ := hΓ.inj u _ _ h2 h1
        exact hinj s t h2' h1' }
  refine ⟨F, ?_, fun u t => rfl⟩
  have hjoint : ContDiff ℝ ∞ fun x : ℝ × ℝ => Γ x.1 (c x.2) :=
    hΓ.contDiff.comp (contDiff_fst.prodMk (hc.comp contDiff_snd))
  exact T.isSmoothFamily_of_curves i F (fun u t => (Γ u (c t)).1) (fun u t => (Γ u (c t)).2)
    (contDiff_fst.comp hjoint) (contDiff_snd.comp hjoint) (fun u t => rfl)

/-- A knot carried by a tube from a curve that is moved by a member of a core family meets the
component inside the tube only at the parameters where the curve is on the core. -/
theorem apply_isCoreFamily_notMem_range (T : Tube L) (i : Fin n) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : IsCoreFamily Γ) (u : ℝ) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    T i (Γ u p) ∉ Set.range (L i) :=
  T.apply_notMem_range i (Γ u p).1 (hΓ.snd_ne_zero u hp)

/-- Carrying a class of the fundamental group along a path does not change whether it is trivial
in the abelianised group. -/
theorem abelianization_mulEquivOfPath_eq_one_iff {X : Type*} [TopologicalSpace X] {x y : X}
    (δ : Path x y) (g : FundamentalGroup X x) :
    Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) = 1 ↔
      Abelianization.of g = 1 := by
  have h := abelianizationCongr_of (FundamentalGroup.fundamentalGroupMulEquivOfPath δ) g
  rw [← h]
  exact map_eq_one_iff _ (MulEquiv.injective _)

/-- **The framing along a family.**  Let `T` and `T'` be tubes of the same link whose parallels
on the `i`-th component are joined by a smooth family of knots that do not meet that component.
Then the parallel of `T` is null-homologous in the complement of the component exactly when the
parallel of `T'` is. -/
theorem parallelHomology_eq_one_iff_of_isSmoothFamily (T T' : Tube L) (i : Fin n)
    (F : ℝ → Link (𝓡 3) M 1) (hF : Link.IsSmoothFamily F)
    (hoff : ∀ u t, F u 0 t ∉ Set.range (L i)) (h0 : ∀ t, F 0 0 t = T i (t, 1))
    (h1 : ∀ t, F 1 0 t = T' i (t, 1)) :
    T.parallelHomology i = 1 ↔ T'.parallelHomology i = 1 := by
  have hFc : Continuous fun p : ℝ × ℝ => F p.1 0 p.2 := (hF 0).continuous
  let K : C(unitInterval × unitInterval, ↥(Set.range (L i))ᶜ) :=
    ⟨fun p => ⟨F p.1 0 (2 * π * p.2), hoff _ _⟩,
      Continuous.subtype_mk (hFc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))) _⟩
  have hK : ∀ r, K (r, 0) = K (r, 1) := fun r => Subtype.ext (by
    show F r 0 (2 * π * ((0 : unitInterval) : ℝ)) = F r 0 (2 * π * ((1 : unitInterval) : ℝ))
    have h := (F r).periodic 0 0
    simpa using h.symm)
  let δ : Path (T.framingBase i) (T'.framingBase i) :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
      source' := Subtype.ext (by
        show F ((0 : unitInterval) : ℝ) 0 (2 * π * ((0 : unitInterval) : ℝ)) = T i (0, 1)
        simp [h0])
      target' := Subtype.ext (by
        show F ((1 : unitInterval) : ℝ) 0 (2 * π * ((0 : unitInterval) : ℝ)) = T' i (0, 1)
        simp [h1]) }
  have key := FundamentalGroup.transport_of_freeHomotopy K hK (T.parallelLoop i)
    (T'.parallelLoop i) δ
    (fun s => Subtype.ext (by
      show T i (2 * π * s, 1) = F ((0 : unitInterval) : ℝ) 0 (2 * π * s)
      simp [h0]))
    (fun s => Subtype.ext (by
      show T' i (2 * π * s, 1) = F ((1 : unitInterval) : ℝ) 0 (2 * π * s)
      simp [h1]))
    (fun r => rfl)
  show Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (T.parallelLoop i))) = 1 ↔
    Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (T'.parallelLoop i))) = 1
  rw [← key, abelianization_mulEquivOfPath_eq_one_iff]

end Tube

end Knot
