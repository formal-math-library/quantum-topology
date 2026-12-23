/-
The orbits at an end where a field is the collar direction times the height.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.EndCollar
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# The orbits of a field from a collar

A field on the interior which is, in a collar, the collar direction times the height moves the
collar point at time `exp t` along the line of the time.  So its orbits from this end, timed by
the exponential of the time, extend the collar.

## Main results

* `FloerTheory.NegativeDefinite.Trace.exists_orbitCollar`: the orbits and the collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology Manifold
open Canon (differential IsFlowOf)
open HandleCalculus (orbitMap)

noncomputable section

namespace FloerTheory.NegativeDefinite.Trace

/-- **The orbits from a collar.** -/
theorem exists_orbitCollar {A : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 4) A] [IsManifold (𝓡∂ 4) ∞ A] {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L] [Nonempty L]
    {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
    [IsManifold (𝓡 4) ∞ U] [Nonempty U] {ι : U → A}
    {c : EuclideanHalfSpace 1 × L → A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c)
    (hbd : ∀ y, (𝓡∂ 4).IsBoundaryPoint (c (halfLineMk 0, y))) (hi : Injective c)
    (hι : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ ι) (he : IsOpenEmbedding ι)
    (hr : range ι = (𝓡∂ 4).interior A)
    {oL : Manifold.Orientation (𝓡 3) L} {oA : Manifold.Orientation (𝓡∂ 4) A}
    {oU : Manifold.Orientation (𝓡 4) U} (hoc : (BordismB.halfLine.prod oL).Preserves oA c)
    (hoU : oU.Preserves oA ι) {δ : ℝ} (hδ : 0 < δ) {G : A → ℝ}
    (hpos : ∀ u, 0 < G (ι u))
    (hGc : ∀ p : EuclideanHalfSpace 1 × L, p.1.1 0 < δ → G (c p) = p.1.1 0)
    (hGr : ∀ x, G x < δ → ∃ p : EuclideanHalfSpace 1 × L, p.1.1 0 < δ ∧ c p = x)
    {X : U → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → U → U}
    (hXs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun u => (⟨u, X u⟩ : TangentBundle (𝓡 4) U))
    (hφ : IsFlowOf φ X)
    (hX : ∀ (u : U) (p : EuclideanHalfSpace 1 × L), p.1.1 0 < δ → c p = ι u →
      differential (𝓡 4) (𝓡∂ 4) ι u (X u) = p.1.1 0 •
        differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p (EuclideanSpace.single 0 1, 0)) :
    ∃ (j : L → U) (C : EuclideanHalfSpace 1 × L → A),
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ j) ∧
      Injective (orbitMap φ j) ∧
      (Manifold.lineOrientation.prod oL).Preserves oU (orbitMap φ j) ∧
      (∀ t y, t < Real.log δ → ι (orbitMap φ j (t, y)) = c (halfLineMk (Real.exp t), y)) ∧
      (∀ u, u ∈ range (orbitMap φ j) ↔ ∃ t, G (ι (φ t u)) < δ) ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ C ∧ Injective C ∧
      (∀ y, C (halfLineMk 0, y) = c (halfLineMk 0, y)) ∧
      ∀ q : EuclideanHalfSpace 1 × L, 0 < halfLineCoord q.1 →
        C q = ι (orbitMap φ j (Real.log (halfLineCoord q.1), q.2)) := by
  set θ := Real.log δ
  have hθ : ∀ {t : ℝ}, t < θ ↔ Real.exp t < δ := fun {t} => Real.lt_log_iff_exp_lt hδ
  set P : ℝ × L → U := fun q => invFun ι (c (halfLineMk (Real.exp q.1), q.2))
  set ρ : U → ℝ × L := fun u => (Real.log (G (ι u)), (invFun c (ι u)).2)
  have hco : ∀ t : ℝ, halfLineCoord (halfLineMk (Real.exp t)) = Real.exp t := fun t =>
    halfLineCoord_mk_of_nonneg (Real.exp_pos t).le
  have hιP : ∀ q, ι (P q) = c (halfLineMk (Real.exp q.1), q.2) := fun q => invFun_eq (by
    show c (halfLineMk (Real.exp q.1), q.2) ∈ range ι
    rw [hr]
    exact ((hc _).isInteriorPoint_iff (by simp)).1
      (Manifold.isInteriorPoint_of_halfLineCoord_pos (by
        show 0 < halfLineCoord (halfLineMk (Real.exp q.1))
        rw [hco]
        exact Real.exp_pos _)))
  have hρP : ∀ q : ℝ × L, q.1 < θ → ρ (P q) = q := fun q hq => by
    show (Real.log (G (ι (P q))), (invFun c (ι (P q))).2) = q
    have h' : (halfLineMk (Real.exp q.1)).1 0 = Real.exp q.1 := hco q.1
    rw [hιP, hGc _ (h'.trans_lt (hθ.1 hq)), h', Real.log_exp, leftInverse_invFun hi]
  have hPρ : ∀ u, (ρ u).1 < θ → P (ρ u) = u := fun u hu => by
    obtain ⟨p, hp, hpu⟩ := hGr (ι u) ((Real.log_lt_log_iff (hpos u) hδ).1 hu)
    refine he.injective ((hιP _).trans ?_)
    show c (halfLineMk (Real.exp (Real.log (G (ι u)))), (invFun c (ι u)).2) = ι u
    rw [Real.exp_log (hpos u), ← hpu, hGc p hp, leftInverse_invFun hi]
    exact congrArg (fun s => c (s, p.2)) (halfLineMk_coord p.1)
  -- the coordinates are smooth
  have hexp : ∀ q : ℝ × L, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞
      (fun r : ℝ × L => (halfLineMk (Real.exp (id r.1)), r.2)) q := fun q =>
    isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 3) (N := L) isRealCoord_halfLine
      (U := univ) (V := Ioi 0) isOpen_univ isOpen_Ioi
      (φ := Real.exp) (ψ := Real.log)
      Real.contDiff_exp.contDiffOn
      (Real.contDiffOn_log.mono fun t ht => (ne_of_gt (mem_Ioi.1 ht) :))
      (fun t _ _ => ⟨Real.exp_pos t, (Real.exp_pos t).le⟩)
      (fun t _ _ => ⟨mem_univ _, mem_univ _⟩)
      (fun t _ _ => Real.log_exp t) (fun t ht _ => Real.exp_log ht) (mem_univ _)
  have hPd : ∀ q, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ P q := fun q => by
    have hd : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞
        (c ∘ fun r : ℝ × L => (halfLineMk (Real.exp (id r.1)), r.2)) q :=
      (hexp q).comp (g := c) _ _ (hc _)
    have hli := (hι (P q)).localInverse_isLocalDiffeomorphAt
    have hsrc := (hι (P q)).localInverse_mem_source
    rw [hιP] at hli hsrc
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hd.comp (g := (hι (P q)).localInverse) _ _ hli) ?_
    filter_upwards [hd.contMDiffAt.continuousAt.eventually
      ((hι (P q)).localInverse.open_source.mem_nhds hsrc)] with r hr'
    refine he.injective (((hι (P q)).localInverse_right_inv hr').trans (hιP r).symm)
  have hρd : ∀ u, (ρ u).1 < θ →
      IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ∞ ρ u := fun u hu => by
    set hd := hPd (ρ u)
    have hli := hd.localInverse_isLocalDiffeomorphAt
    have hsrc := hd.localInverse_mem_source
    have hleft := hd.localInverse_left_inv hd.localInverse_mem_target
    rw [hPρ u hu] at hli hsrc hleft
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hli ?_
    have hcts : ∀ᶠ v in 𝓝 u, (hd.localInverse v).1 < θ :=
      (hli.contMDiffAt.continuousAt.fst).eventually_lt continuousAt_const (by rw [hleft]; exact hu)
    filter_upwards [hcts, hd.localInverse.open_source.mem_nhds hsrc] with v hv hvs
    conv_rhs => rw [← hd.localInverse_right_inv hvs]
    exact (hρP _ hv).symm
  -- the field is the time field
  have hfield : ∀ q : ℝ × L, q.1 < θ →
      differential (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) P q ((1 : ℝ), 0) = X (P q) := fun q hq => by
    apply ((hι (P q)).mfderivToContinuousLinearEquiv (by simp)).injective
    have hp : (halfLineMk (Real.exp q.1)).1 0 = Real.exp q.1 := hco q.1
    refine Eq.trans ?_ (hX (P q) (halfLineMk (Real.exp q.1), q.2) (hp.trans_lt (hθ.1 hq))
      (hιP q).symm).symm
    have hin : HasMFDerivAt (𝓘(ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3))
        (fun r : ℝ × L => (halfLineMk (Real.exp r.1), r.2)) q _ :=
      (((hasMFDerivAt_halfLineMk (Real.exp_pos q.1)).comp q.1
        (Real.hasDerivAt_exp q.1).hasFDerivAt.hasMFDerivAt).comp q (hasMFDerivAt_fst q)).prodMk
          (hasMFDerivAt_snd q)
    have hl := ((hι (P q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hPd q).mdifferentiableAt (by simp)).hasMFDerivAt
    have hr' := ((hc (halfLineMk (Real.exp q.1), q.2)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp q hin
    rw [show ι ∘ P = c ∘ fun r : ℝ × L => (halfLineMk (Real.exp r.1), r.2) from funext hιP] at hl
    refine (DFunLike.congr_fun (hasMFDerivAt_unique hl hr') ((1 : ℝ), 0)).trans ?_
    rw [hp, ← map_smul]
    show differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c (halfLineMk (Real.exp q.1), q.2) _ = _
    refine congrArg _ (Prod.ext ?_ ?_)
    swap
    · show (0 : EuclideanSpace ℝ (Fin 3)) = Real.exp q.1 • (0 : EuclideanSpace ℝ (Fin 3))
      rw [smul_zero]
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    show (1 : ℝ) • Real.exp q.1 =
      (Real.exp q.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0
    simp
  have hQ : ∀ y, ∃ Q : EuclideanHalfSpace 1 × L → A,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ Q (halfLineMk 0, y) ∧
      ∀ᶠ q in 𝓝 (halfLineMk 0, y),
        (halfLineCoord q.1 = 0 → Q q = c (halfLineMk 0, q.2)) ∧
        (0 < halfLineCoord q.1 → Q q = ι (P (Real.log (halfLineCoord q.1), q.2))) := fun y =>
    ⟨c, hc _, Eventually.of_forall fun q => ⟨fun h0 => by rw [← h0, halfLineMk_coord],
      fun h0 => by rw [hιP, Real.exp_log h0, halfLineMk_coord]⟩⟩
  obtain ⟨j, C, hd, hinj, ho, hlow, hrange, hCd, hCi, hC0, hCp⟩ := exists_endCollar (m := 3)
    (θ := θ) hc hbd hi hι he hr hoc hoU (fun u hu => ⟨hρd u hu, hPρ u hu⟩)
    (fun q hq => ⟨hρP q hq, hPd q⟩) hQ hXs hφ fun u hu => by
      have hd := hPd (ρ u)
      have hev : ρ ∘ P =ᶠ[𝓝 (ρ u)] id :=
        eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hu) hρP
      have h1 := hasMFDerivAt_unique ((hasMFDerivAt_id (ρ u)).congr_of_eventuallyEq hev)
        (HasMFDerivAt.comp (ρ u) ((hρd (P (ρ u)) (by rw [hPρ u hu]; exact hu)).mdifferentiableAt
          (by simp)).hasMFDerivAt (hd.mdifferentiableAt (by simp)).hasMFDerivAt)
      rw [← hPρ u hu, ← hfield (ρ u) hu]
      exact (DFunLike.congr_fun h1 ((1 : ℝ), 0)).symm
  refine ⟨j, C, hd, hinj, ho, fun t y ht => ?_, fun u => (hrange u).trans
    (exists_congr fun t => Real.log_lt_log_iff (hpos _) hδ), hCd, hCi, hC0, hCp⟩
  have hPt : (ρ (orbitMap φ j (t, y))).1 < θ := by rw [hlow t y ht]; exact ht
  rw [← hPρ _ hPt, hlow t y ht, hιP]

end FloerTheory.NegativeDefinite.Trace

end
