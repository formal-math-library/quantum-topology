import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.SphereBundle
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Stage

/-!
# Paths of bundles of small spheres

Spheres of matrices that are self-adjoint for a Hermitian metric, up to a common phase, form bundles
over exact Lagrangian submanifolds that are exact for the potential of the metric.

## Main definitions

* `SeidelSmith.IsMetricSphere`: families of spheres of matrices that are self-adjoint up to a phase.
* `SeidelSmith.IsSpherePath`: smooth paths of such families.

## Main results

* `SeidelSmith.exists_isPotentialPath_sphere`: the bundles of these spheres over a path of exact
  Lagrangian submanifolds.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Matrix Metric Set
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius

namespace SeidelSmith

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}

/-- The matrices `μ (Q, v)`, for `Q` in `F` and unit vectors `v`, are up to a common phase equal to
their adjoints for the Hermitian metrics `h`, and they determine `v` in a smooth way. -/
structure IsMetricSphere (F : Set V) (h : V × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (μ : V × EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  adjoint : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ z ∈ F ×ˢ sphere 0 1,
    μ z = ζ • ((h (z.1, μ z))⁻¹ * (μ z)ᴴ * h (z.1, μ z))
  left_inverse : ∃ l : V × Matrix (Fin 2) (Fin 2) ℂ → EuclideanSpace ℝ (Fin 3),
    ∀ z ∈ F ×ˢ sphere 0 1, DifferentiableAt ℝ l (z.1, μ z) ∧ l (z.1, μ z) = z.2

/-- A smooth path of families of such spheres. -/
structure IsSpherePath (F : ℝ → Set V)
    (h : ℝ × (V × Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (m : ℝ × (V × EuclideanSpace ℝ (Fin 3)) → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ m
  isMetricSphere : ∀ s ∈ Icc (0 : ℝ) 1,
    IsMetricSphere (F s) (fun z => h (s, z)) fun z => m (s, z)

/-- The square of the norm of a matrix for a Hermitian metric is real. -/
theorem trace_mul_adjoint_im {h m : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.PosDef) :
    (m * (h⁻¹ * mᴴ * h)).trace.im = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h1 : star (m * (h⁻¹ * mᴴ * h)).trace = (m * (h⁻¹ * mᴴ * h)).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh.isHermitian.eq,
      Matrix.conjTranspose_nonsing_inv]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  exact Complex.conj_eq_iff_im.1 h1

/-- **Bundles of spheres over a path of exact Lagrangian submanifolds** form a path of submanifolds
that are exact for the potentials.  Only the directions along the sets `F₀ s` matter. -/
theorem exists_isPotentialPath_sphere_of_tangent {F₀ : ℝ → Set V} {A : Set V} {f : ℝ → V → V}
    (hf : IsExactPath d F₀ A f)
    {h : ℝ × (V × Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ} (hh : IsMetricFamily h)
    {m : ℝ × (V × EuclideanSpace ℝ (Fin 3)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hm : IsSpherePath F₀ h m) {Ψ : ℝ × (V × Matrix (Fin 2) (Fin 2) ℂ) → E}
    (hΨ : IsHolomorphicFamily Ψ) {T : ℝ → Set (V × Matrix (Fin 2) (Fin 2) ℂ)}
    (hT : IsChartOn (Icc 0 1) T Ψ) {Φ : ℝ → E → ℝ} {F : ℝ → Set E}
    (hΦ : ∃ N : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ T s, Ψ (s, z) ∈ F s → ∀ w,
      w.1 ∈ tangent (F₀ s) z.1 → potentialForm (Φ s) (Ψ (s, z)) (fderiv ℂ (fun z => Ψ (s, z)) z w) =
        N * potentialForm (matrixPotential fun z => h (s, z)) z w)
    (hmT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ A ×ˢ sphere 0 1,
      (f s z.1, m (s, (f s z.1, z.2))) ∈ T s ∧ Ψ (s, (f s z.1, m (s, (f s z.1, z.2)))) ∈ F s) :
    ∃ e, IsPotentialPath (d + 2) F Φ ((fun z => Ψ (0, (z.1, m (0, z)))) '' A ×ˢ sphere 0 1) e ∧
      ∀ s, ∀ z ∈ A ×ˢ sphere 0 1,
        e s (Ψ (0, (z.1, m (0, z)))) = Ψ (s, (f s z.1, m (s, (f s z.1, z.2)))) := by
  obtain ⟨hm, hms⟩ := hm
  obtain ⟨hΨ, hΨd⟩ := hΨ
  let L := hermitianProd A realSphere
  let G : ℝ → WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) → V × Matrix (Fin 2) (Fin 2) ℂ := fun s x =>
    (f s x.fst, m (s, (f s x.fst, realPart x.snd)))
  have hG : ContDiff ℝ ∞ (uncurry G) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) => f p.1 p.2.fst :=
      hf.contDiff.comp (contDiff_fst.prodMk (contDiff_withLp_fst.comp contDiff_snd))
    exact h1.prodMk (hm.comp (contDiff_fst.prodMk (h1.prodMk
      (realPart.contDiff.comp (contDiff_withLp_snd.comp contDiff_snd)))))
  have hΞ : ContDiff ℝ ∞ (uncurry fun s x => Ψ (s, G s x)) := hΨ.comp (contDiff_fst.prodMk hG)
  have hL : ∀ x ∈ L, (x.fst, realPart x.snd) ∈ A ×ˢ sphere 0 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  have hGd := differentiable_of_uncurry hG
  have hd : ∀ s x v, fderiv ℝ (fun x => Ψ (s, G s x)) x v =
      fderiv ℂ (fun z => Ψ (s, z)) (G s x) (fderiv ℝ (G s) x v) := fun s x v =>
    DFunLike.congr_fun (HasFDerivAt.comp x ((hΨd s (G s x)).hasFDerivAt.restrictScalars ℝ)
      (hGd s x).hasFDerivAt).fderiv v
  have hG1 : ∀ s x v, (fderiv ℝ (G s) x v).1 = fderiv ℝ (f s) x.fst v.fst := fun s x v => by
    have h1 : HasFDerivAt (fun x => (G s x).1) _ x :=
      hasFDerivAt_fst.comp x (hGd s x).hasFDerivAt
    have h2 : HasFDerivAt (fun x : WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) => f s x.fst) _ x :=
      (differentiable_of_uncurry hf.contDiff s x.fst).hasFDerivAt.comp x
        (WithLp.fstL 2 ℝ V (EuclideanSpace ℂ (Fin 3))).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique h2) v
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, (f s x.fst, realPart x.snd) ∈ F₀ s ×ˢ sphere 0 1 :=
    fun s hs x hx => ⟨hf.mapsTo s hs hx.1, hx.2.1⟩
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => Ψ (s, G s x)) L := fun s hs x hx y hy hxy => by
    have h1 : G s x = G s y := hT.injOn s hs (hmT s hs _ (hL x hx)).1 (hmT s hs _ (hL y hy)).1 hxy
    obtain ⟨l, hl⟩ := (hms s hs).left_inverse
    have h2 : realPart x.snd = realPart y.snd := (hl _ (hmem s hs x hx)).2.symm.trans
      ((congrArg l h1).trans (hl _ (hmem s hs y hy)).2)
    have h3 := hf.injOn s hs hx.1 hy.1 (congrArg Prod.fst h1)
    rw [← ofRealCoord_realCoord hx, ← ofRealCoord_realCoord hy, realCoord, realCoord, h2, h3]
  have himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ v ∈ tangent L x,
      fderiv ℝ (fun x => Ψ (s, G s x)) x v = 0 → v = 0 := fun s hs x hx v hv h0 => by
    rw [hd] at h0
    have h1 : fderiv ℝ (G s) x v = 0 :=
      hT.injective_fderiv s hs _ (hmT s hs _ (hL x hx)).1 (h0.trans (map_zero _).symm)
    obtain ⟨l, hl⟩ := (hms s hs).left_inverse
    have h2 : HasFDerivAt (fun x => l (G s x)) _ x :=
      (hl _ (hmem s hs x hx)).1.hasFDerivAt.comp x (hGd s x).hasFDerivAt
    have h3 : HasFDerivAt (fun x : WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) => realPart x.snd) _ x :=
      realPart.hasFDerivAt.comp x (WithLp.sndL 2 ℝ V (EuclideanSpace ℂ (Fin 3))).hasFDerivAt
    have h4 := fderiv_apply_eq_of_eqOn h2.differentiableAt h3.differentiableAt
      (fun x hx => (hl _ (hmem s hs x hx)).2) hx hv
    exact eq_zero_of_realCoord hx hv ⟨hf.injective_fderiv s hs _ hx.1 _
      (tangent_hermitianProd hv).1 ((hG1 s x v).symm.trans (congrArg Prod.fst h1)),
      (DFunLike.congr_fun h3.fderiv v).symm.trans (h4.symm.trans ((DFunLike.congr_fun h2.fderiv
        v).trans ((congrArg (fderiv ℝ l (G s x)) h1).trans (map_zero _))))⟩
  obtain ⟨k, hk, hk'⟩ := hf.exact
  obtain ⟨N, hN⟩ := hΦ
  have hexact : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ v ∈ tangent L x,
      potentialForm (Φ s) (Ψ (s, G s x)) (fderiv ℝ (fun x => Ψ (s, G s x)) x v) =
        fderiv ℝ (fun x : WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) => N * k s x.fst) x v :=
    fun s hs x hx v hv => by
      obtain ⟨ζ, hζ, hadj⟩ := (hms s hs).adjoint
      have hadj' := fun x hx => hadj _ (hmem s hs x hx)
      -- the trace of the square has a constant phase
      have h1 : ∀ x ∈ L, (conj ζ * ((G s x).2 * (G s x).2).trace).im = 0 := fun x hx => by
        have h2 : conj ζ * ζ = 1 := by
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζ]
          simp
        have h3 := trace_mul_adjoint_im (m := (G s x).2) (hh.posDef (s, G s x))
        nth_rewrite 2 [show (G s x).2 = _ from hadj' x hx]
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, h2, one_mul]
        exact h3
      let B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ := (Complex.imLm.comp ((LinearMap.mulLeft ℝ
        (conj ζ)).comp (Matrix.traceLinearMap (Fin 2) ℝ ℂ))).toContinuousLinearMap
      have h2 : HasFDerivAt (fun x => (G s x).2) _ x :=
        hasFDerivAt_snd.comp x (hGd s x).hasFDerivAt
      have h3 : HasDerivAt (fun t : ℝ => (G s (x + t • v)).2) (fderiv ℝ (G s) x v).2 0 :=
        h2.hasLineDerivAt v
      have h4 : HasDerivAt (fun t : ℝ => B ((G s (x + t • v)).2 * (G s (x + t • v)).2))
          (B ((fderiv ℝ (G s) x v).2 * (G s x).2 + (G s x).2 * (fderiv ℝ (G s) x v).2)) 0 := by
        have h4 := B.hasFDerivAt.comp_hasDerivAt 0 (h3.mul h3)
        simp only [zero_smul, add_zero] at h4
        exact h4
      have h5 : DifferentiableAt ℝ (fun x => B ((G s x).2 * (G s x).2)) x :=
        B.differentiableAt.comp x (h2.differentiableAt.mul h2.differentiableAt)
      have h6 := h4.unique (h5.hasFDerivAt.hasLineDerivAt v)
      rw [fderiv_apply_eq_of_eqOn h5 (differentiableAt_const (0 : ℝ)) h1 hx hv, map_add] at h6
      have h7 : (conj ζ * ((G s x).2 * (fderiv ℝ (G s) x v).2).trace).im = 0 := by
        have h7 : B ((fderiv ℝ (G s) x v).2 * (G s x).2) =
            B ((G s x).2 * (fderiv ℝ (G s) x v).2) := by
          change (conj ζ * Matrix.trace _).im = (conj ζ * Matrix.trace _).im
          rw [Matrix.trace_mul_comm]
        have h8 : fderiv ℝ (fun _ : WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) => (0 : ℝ)) x v = 0 :=
          by simp
        have h9 : B ((G s x).2 * (fderiv ℝ (G s) x v).2) = 0 := by
          rw [h7, h8] at h6
          linarith
        exact h9
      have h8 := neg_fderiv_matrixPotential (h := fun z => h (s, z)) (w := fderiv ℝ (G s) x v)
        ((hh.contDiff.comp (contDiff_prodMk_right s)).differentiable (n := ∞) (by simp) (G s x))
        (hh.posDef _) hζ
        (hadj' x hx) h7
      have h9 : HasFDerivAt (fun x : WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) => N * k s x.fst) _
          x := ((differentiable_of_uncurry hk s x.fst).hasFDerivAt.comp x
          (WithLp.fstL 2 ℝ V (EuclideanSpace ℂ (Fin 3))).hasFDerivAt).const_mul N
      obtain ⟨h10, h11⟩ := hmT s hs _ (hL x hx)
      rw [hd, h9.fderiv]
      have h12 : (fderiv ℝ (G s) x v).1 ∈ tangent (F₀ s) (f s x.fst) := by
        rw [hG1]
        exact fderiv_mem_tangent (differentiable_of_uncurry hf.contDiff s x.fst) (hf.mapsTo s hs)
          (tangent_hermitianProd hv).1
      refine (hN s hs _ h10 h11 _ h12).trans (congrArg (N * ·) (h8.trans ?_))
      rw [hG1]
      exact hk' s hs _ hx.1 _ (tangent_hermitianProd hv).1
  obtain ⟨e, he, he'⟩ := exists_isPotentialPath (F := F) (Φ := Φ)
    (isCompact_hermitianProd hf.isCompact isCompact_realSphere)
    (isSubmanifold_hermitianProd hf.isSubmanifold isSubmanifold_realSphere) hΞ
    (fun s hs x hx => (hmT s hs _ (hL x hx)).2) hinj himm
    (contDiff_const.mul (hk.comp (contDiff_fst.prodMk (contDiff_withLp_fst.comp contDiff_snd))))
    hexact
  have h0 : ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ofRealCoord z ∈ L ∧
      ∀ s, Ψ (s, G s (ofRealCoord z)) = Ψ (s, (f s z.1, m (s, (f s z.1, z.2)))) := fun z hz =>
    ⟨⟨hz.1, complexify_mem_realSphere hz.2⟩, fun s => by
      change Ψ (s, (f s z.1, m (s, (f s z.1, realPart (complexify z.2))))) = _
      rw [realPart_complexify]⟩
  have h1 : ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Ψ (0, (z.1, m (0, z))) = Ψ (0, G 0 (ofRealCoord z)) := fun z hz => by
    rw [(h0 z hz).2, hf.zero _ hz.1]
  have h2 : (fun z => Ψ (0, (z.1, m (0, z)))) '' A ×ˢ sphere 0 1 =
      (fun x => Ψ (0, G 0 x)) '' L := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (h0 z hz).1, (h1 z hz).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, hL x hx, (h1 _ (hL x hx)).trans ?_⟩
      exact congrArg (fun x => Ψ (0, G 0 x)) (ofRealCoord_realCoord hx)
  rw [h2]
  refine ⟨e, he, fun s z hz => ?_⟩
  rw [h1 z hz, ← (h0 z hz).2]
  exact he' s _ (h0 z hz).1

/-- The same for potentials that are a multiple of those of the metrics in all directions. -/
theorem exists_isPotentialPath_sphere {F₀ : ℝ → Set V} {A : Set V} {f : ℝ → V → V}
    (hf : IsExactPath d F₀ A f)
    {h : ℝ × (V × Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ} (hh : IsMetricFamily h)
    {m : ℝ × (V × EuclideanSpace ℝ (Fin 3)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hm : IsSpherePath F₀ h m) {Ψ : ℝ × (V × Matrix (Fin 2) (Fin 2) ℂ) → E}
    (hΨ : IsHolomorphicFamily Ψ) {T : ℝ → Set (V × Matrix (Fin 2) (Fin 2) ℂ)}
    (hT : IsChartOn (Icc 0 1) T Ψ) {Φ : ℝ → E → ℝ} {F : ℝ → Set E}
    (hΦ : IsMultipleOn (Icc 0 1) T Ψ F Φ fun s => matrixPotential fun z => h (s, z))
    (hmT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ A ×ˢ sphere 0 1,
      (f s z.1, m (s, (f s z.1, z.2))) ∈ T s ∧ Ψ (s, (f s z.1, m (s, (f s z.1, z.2)))) ∈ F s) :
    ∃ e, IsPotentialPath (d + 2) F Φ ((fun z => Ψ (0, (z.1, m (0, z)))) '' A ×ˢ sphere 0 1) e ∧
      ∀ s, ∀ z ∈ A ×ˢ sphere 0 1,
        e s (Ψ (0, (z.1, m (0, z)))) = Ψ (s, (f s z.1, m (s, (f s z.1, z.2)))) := by
  obtain ⟨N, -, hN⟩ := hΦ
  exact exists_isPotentialPath_sphere_of_tangent hf hh hm hΨ hT
    ⟨N, fun s hs z hz hz' w _ => hN s hs z hz hz' w⟩ hmT

end SeidelSmith
