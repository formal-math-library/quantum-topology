/-
Strips about arcs of a page.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ArcField

/-!
# Strips about arcs of a page

An arc of the page of angle `π` that runs straight into the binding at both ends is the middle of a
strip: a field that is tangent to the pages, crosses the arc to its positive side and runs along the
core of the binding near the ends carries the arc along, and for a short time the arc sweeps out a
strip.

## Main results

* `FurtherProofs.ContactClass.exists_stripField`: the field across the arc.
* `FurtherProofs.ContactClass.exists_isStripSystem_of_arc`: the strip.
-/

open Set Function Filter Topology Module FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- The part of a tube over an interval about `t`. -/
def tubePiece (T : Knot.Tube L) (i : Fin n) (t : ℝ) : Set M :=
  T i '' (Ioo (t - 1) (t + 1) ×ˢ univ)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tube is smooth over the product of the line and the plane. -/
theorem contMDiff_tube (T : Knot.Tube L) (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
  have h := T.contMDiff i
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tube is injective over short intervals. -/
theorem eq_of_tube_eq {i j : Fin n} {a b : ℝ} {w z : ℂ} (h : T i (a, w) = T j (b, z))
    (hab : |a - b| < 2) : a = b ∧ w = z := by
  obtain ⟨-, hw, k, hk⟩ := T.injective h
  obtain rfl : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hab
    nlinarith [Real.two_le_pi]
  exact ⟨by simpa [sub_eq_zero] using hk, hw⟩

/-- Over a short interval the direction of the core is a smooth field in a tube. -/
private theorem exists_coreField (T : Knot.Tube L) (i : Fin n) (t : ℝ) :
    ∃ W : (x : M) → TangentSpace (𝓡 3) x, ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) (tubePiece T i t) ∧
      ∀ p ∈ Ioo (t - 1) (t + 1) ×ˢ (univ : Set ℂ),
        W (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)) := by
  have hloc : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) p := fun p => by
    have h := isLocalDiffeomorphAt_tube T i p
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hinj : InjOn (T i) (Ioo (t - 1) (t + 1) ×ˢ univ) := by
    rintro ⟨a, w⟩ ha ⟨b, z⟩ hb h
    obtain ⟨h1, h2⟩ := eq_of_tube_eq h
      (abs_lt.2 ⟨by linarith [ha.1.1, hb.1.2], by linarith [ha.1.2, hb.1.1]⟩)
    exact Prod.ext h1 h2
  obtain ⟨Φ, hs, ht, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (fun p _ => hloc p) hinj (isOpen_Ioo.prod isOpen_univ)
  refine ⟨fun x => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (Φ.symm x) ((1 : ℝ), (0 : ℂ)), ?_,
    fun p hp => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent ∞
        fun q : ℝ × ℂ => (⟨q, ((1 : ℝ), (0 : ℂ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ × ℂ => ((1 : ℝ), (0 : ℂ)))).2
        contDiff_const
    have h2 := ((contMDiff_tube T i).contMDiff_tangentMap (m := ∞) (by simp)).comp h1
    have h3 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ.symm (tubePiece T i t) :=
      Φ.contMDiffOn_invFun.mono ht.ge
    refine (h2.comp_contMDiffOn h3).congr fun x hx => ?_
    have hx' : T i (Φ.symm x) = x := by
      rw [← hΦ]
      exact Φ.right_inv' (ht.ge hx)
    exact Bundle.TotalSpace.ext hx'.symm (heq_of_eq rfl)
  · have hp' : Φ.symm (T i p) = p := by
      rw [← hΦ]
      exact Φ.left_inv' (hs.ge hp)
    have key : ∀ q, q = p → (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q ((1 : ℝ), (0 : ℂ)) :
        EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)) := by
      rintro _ rfl
      rfl
    exact key _ hp'

/-- Where a curve runs straight towards or away from the core of a positive tube, the direction of
the core, with a sign, lies on its positive side. -/
theorem isPositiveTriple_end {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    {i : Fin n} {t l m s σ a b : ℝ} {c : ℝ → M} (hab : a < b) (hs : s ∈ Icc a b)
    (hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c s)
    (hc : ∀ r ∈ Icc a b, c r = T i (t, ((l + m * r : ℝ) : ℂ))) (hσ : (l + m * s) * (m * σ) < 0)
    {u w : TangentSpace (𝓡 3) (c s)}
    (hu : u = turningVelocity T i (t, ((l + m * s : ℝ) : ℂ)))
    (hw : w = σ • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, ((l + m * s : ℝ) : ℂ)) ((1 : ℝ), (0 : ℂ))) :
    IsPositiveTriple o (c s) u (arcVelocity c s) w := by
  set z : ℂ := ((l + m * s : ℝ) : ℂ) with hz
  let d : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, z)
  have hu' : u = d (0, Complex.I * z) := by
    have h := turningVelocity_eq T i (t, z)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact hu.trans h
  have hv' : arcVelocity c s = d (0, (m : ℂ)) := by
    have h1 : HasDerivAt (fun r : ℝ => (t, ((l + m * r : ℝ) : ℂ))) ((0 : ℝ), (m : ℂ)) s :=
      (hasDerivAt_const s t).prodMk (by
        simpa using (((hasDerivAt_id s).const_mul m).const_add l).ofReal_comp)
    have hTd := (contMDiff_tube T i (t, z)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_apply s hTd h1.differentiableAt.mdifferentiableAt (1 : ℝ)
    have h3 := (uniqueDiffOn_Icc hab s hs).uniqueMDiffWithinAt
    rw [mfderiv_eq_fderiv] at h2
    refine Eq.trans ?_ (h2.trans (congrArg d h1.deriv))
    refine congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) ?_
    have h4 := mfderivWithin_eq_mfderiv h3 hcd
    have h5 := mfderivWithin_eq_mfderiv h3 (hTd.comp s h1.differentiableAt.mdifferentiableAt)
    exact h4.symm.trans ((mfderivWithin_congr hc (hc s hs)).trans h5)
  have hw' : w = d (σ, 0) := hw.trans ((d.map_smul σ (1, 0)).symm.trans (by simp))
  have hpos : IsPositiveTriple o (T i (t, z)) (d (0, Complex.I * z)) (d (0, (m : ℂ)))
      (d (σ, 0)) := by
    refine isPositiveTriple_of_preservesAt (hT i (t, z)) ?_
    have h1 : Manifold3.realComplexBasis.det ![(0, Complex.I * z), (0, (m : ℂ)), (σ, 0)] =
        -((l + m * s) * (m * σ)) := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
        Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, hz]
      ring
    rw [h1]
    exact neg_pos.2 hσ
  have key : ∀ x, x = T i (t, z) → ∀ u v w : EuclideanSpace ℝ (Fin 3),
      IsPositiveTriple o (T i (t, z)) u v w → IsPositiveTriple o x u v w := by
    rintro _ rfl _ _ _ h
    exact h
  rw [hu', hv', hw']
  exact key _ (hc s hs) _ _ _ hpos

omit [IsManifold (𝓡 3) ∞ M] in
/-- A flow that crosses a curve sweeps out an immersed strip. -/
theorem injective_mfderiv_sweep {v : (x : M) → TangentSpace (𝓡 3) x} {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hv : ∀ x, IsMIntegralCurve (fun t => Θ t x) v) {c : ℝ → M} {s : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c s)
    (h : ∀ a b : ℝ, a • arcVelocity c s + b • (show EuclideanSpace ℝ (Fin 3) from v (c s)) = 0 →
      a = 0 ∧ b = 0) {e : ℝ} (he : e ≠ 0) (u : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p : ℝ × ℝ => Θ (e * p.2) (c p.1)) (s, u)) := by
  let G : ℝ × ℝ → M := fun p => Θ p.2 (c p.1)
  have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) G (s, 0) :=
    ((hΘ _).comp (f := fun p : ℝ × ℝ => (p.2, c p.1)) (s, (0 : ℝ))
      (contDiff_snd.contMDiff.contMDiffAt.prodMk
        (hc.comp (s, (0 : ℝ)) contDiff_fst.contMDiff.contMDiffAt))).mdifferentiableAt (by simp)
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) G (s, 0)
  have hD1 : D (1, 0) = arcVelocity c s := by
    have h1 : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
    have h2 := mfderiv_comp_apply s hG h1.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv,
      show G ∘ (fun r : ℝ => (r, (0 : ℝ))) = c from funext fun r => h0 _] at h2
    exact ((h2.trans (congrArg D h1.deriv))).symm
  have hD2 : D (0, 1) = v (c s) := by
    have h1 : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)
    have h2 := mfderiv_comp_apply (0 : ℝ) hG h1.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h2
    refine (h2.trans (congrArg D h1.deriv)).symm.trans ?_
    refine (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1)
      (hv (c s) 0).mfderiv).trans ?_
    refine (one_smul ℝ (show EuclideanSpace ℝ (Fin 3) from v (Θ 0 (c s)))).trans ?_
    exact congrArg (fun x => (show EuclideanSpace ℝ (Fin 3) from v x)) (h0 _)
  have hDi : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun p hp => ?_
    have h1 : D p = p.1 • D (1, 0) + p.2 • D (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [h1, hD1, hD2] at hp
    exact Prod.ext (h _ _ hp).1 (h _ _ hp).2
  -- the flow carries the middle of the strip to the other points
  have hΘt : ∀ t x, MDifferentiableAt (𝓡 3) (𝓡 3) (Θ t) x := fun t x =>
    ((hΘ.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp)
  have hflow : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) (Θ (e * u)) y) := by
    have h1 : Θ (-(e * u)) ∘ Θ (e * u) = id := funext fun x => by
      rw [comp_apply, ← hadd, neg_add_cancel, h0, id]
    intro y a b hab
    have h2 := fun a => mfderiv_comp_apply y (hΘt (-(e * u)) _) (hΘt (e * u) y) a
    rw [h1, mfderiv_id] at h2
    exact (h2 a).trans ((congrArg _ hab).trans (h2 b).symm)
  let A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, e * (p.2 - u))
  have hA : HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, u) :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.sub_const u).const_mul e)
  have hAd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A (s, u) :=
    hA.differentiableAt.mdifferentiableAt
  have hF : (fun p : ℝ × ℝ => Θ (e * p.2) (c p.1)) = Θ (e * u) ∘ G ∘ A := funext fun p => by
    simp only [comp_apply, G, A]
    rw [← hadd, mul_sub, add_sub_cancel]
  have hAs : A (s, u) = (s, 0) := by simp [A]
  have hGA : ∀ q, q = (s, 0) → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) G q ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) G q) := by
    rintro _ rfl
    exact ⟨hG, hDi⟩
  rw [hF, mfderiv_comp (s, u) (hΘt _ _) ((hGA _ hAs).1.comp (s, u) hAd),
    mfderiv_comp (s, u) (hGA _ hAs).1 hAd]
  refine (hflow _).comp ((hGA _ hAs).2.comp ?_)
  rw [mfderiv_eq_fderiv, hA.fderiv]
  intro a b hab
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
  exact Prod.ext h1 (mul_left_cancel₀ he h2)

/-- **A field across an end of an arc.**  About an end at which an arc runs straight into the
binding there is a smooth field along the core that is tangent to the pages and crosses the arc to
the positive side. -/
theorem exists_endField [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ j, range (L j), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {τ : (x : M) → TangentSpace (𝓡 3) x}
    (hτ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, τ x⟩ : TangentBundle (𝓡 3) M))
    (hτT : ∀ i p, ‖p.2‖ ≤ 1 → τ (T i p) = turningVelocity T i p)
    {c : ℝ → M} (hcc : ContinuousOn c (Icc 0 1)) (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (Ioo 0 1))
    (hinj : InjOn c (Icc 0 1)) {i : Fin n} {t l m σ a b : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ Icc 0 1) (hnb : ∀ s ∈ Icc a b, s ∉ Ioo (0 : ℝ) 1 →
      ∀ᶠ r in 𝓝 s, r ∈ Ioo (0 : ℝ) 1 → r ∈ Icc a b)
    (hcT : ∀ r ∈ Icc a b, c r = T i (t, ((l + m * r : ℝ) : ℂ)))
    (hlm : ∀ r ∈ Icc a b, |l + m * r| ≤ 1)
    (hσ : ∀ r ∈ Icc a b, r ∈ Ioo (0 : ℝ) 1 → (l + m * r) * (m * σ) < 0)
    {G : Set M} (hG : IsOpen G) (hcG : c '' Icc a b ⊆ G) :
    ∃ (O : Set M) (W : (x : M) → TangentSpace (𝓡 3) x), IsOpen O ∧ c '' Icc a b ⊆ O ∧ O ⊆ G ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) O ∧
      (∀ x ∈ O, x ∉ ⋃ j, range (L j) →
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (W x)) = 0) ∧
      (∀ p ∈ Ioo (t - 1) (t + 1) ×ˢ (univ : Set ℂ),
        W (T i p) = σ • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ O →
        IsPositiveTriple o (c s) (τ (c s)) (arcVelocity c s) (W (c s)) := by
  obtain ⟨W, hW, hWT⟩ := exists_coreField T i t
  have hTo : IsOpen (tubePiece T i t) := (T.isOpenMap i) _ (isOpen_Ioo.prod isOpen_univ)
  have hcP : ∀ s ∈ Icc a b, c s ∈ tubePiece T i t := fun s hs =>
    ⟨_, ⟨⟨by simp, by simp⟩, mem_univ _⟩, (hcT s hs).symm⟩
  have hσW : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, σ • W x⟩ : TangentBundle (𝓡 3) M)) (tubePiece T i t) :=
    contMDiffOn_const.smul_section hW
  -- the times near which the field is on the positive side
  let S : Set ℝ := {s | ∀ᶠ r in 𝓝 s, r ∈ Ioo (0 : ℝ) 1 →
    IsPositiveTriple o (c r) (τ (c r)) (arcVelocity c r) (σ • W (c r))}
  have hS : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hpos : ∀ s ∈ Icc a b, s ∈ Ioo (0 : ℝ) 1 →
      IsPositiveTriple o (c s) (τ (c s)) (arcVelocity c s) (σ • W (c s)) := by
    intro s hs hs'
    have key : ∀ x, x = T i (t, ((l + m * s : ℝ) : ℂ)) →
        τ x = turningVelocity T i (t, ((l + m * s : ℝ) : ℂ)) ∧
        σ • W x = σ • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, ((l + m * s : ℝ) : ℂ))
          ((1 : ℝ), (0 : ℂ)) := by
      rintro _ rfl
      refine ⟨hτT _ _ ?_, congrArg (σ • ·) (hWT _ ⟨⟨by simp, by simp⟩, mem_univ _⟩)⟩
      rw [Complex.norm_real]
      exact hlm s hs
    exact isPositiveTriple_end hT hab hs
      ((hc.contMDiffAt (isOpen_Ioo.mem_nhds hs')).mdifferentiableAt (by simp)) hcT (hσ s hs hs')
      (key _ (hcT s hs)).1 (key _ (hcT s hs)).2
  have hIS : Icc a b ⊆ S := by
    intro s hs
    by_cases hs' : s ∈ Ioo (0 : ℝ) 1
    · have hcs := (hc.contMDiffAt (isOpen_Ioo.mem_nhds hs')).continuousAt
      exact (IsPositiveTriple.eventually (hτ.continuous.continuousAt.comp hcs)
        (continuousAt_arcVelocity isOpen_Ioo hc hs')
        ((hσW.continuousOn.continuousAt (hTo.mem_nhds (hcP s hs))).comp hcs)
        (hpos s hs hs')).mono fun r hr _ => hr
    · filter_upwards [hnb s hs hs'] with r hr hr' using hpos r (hr hr') hr'
  have hK : IsCompact (c '' (Icc 0 1 \ S)) :=
    (isCompact_Icc.diff hS).image_of_continuousOn (hcc.mono sdiff_subset)
  refine ⟨G ∩ (tubePiece T i t ∩ (c '' (Icc 0 1 \ S))ᶜ), fun x => σ • W x,
    hG.inter (hTo.inter hK.isClosed.isOpen_compl), ?_, inter_subset_left,
    hσW.mono fun x hx => hx.2.1, ?_, fun p hp => congrArg (σ • ·) (hWT p hp), ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨hcG ⟨s, hs, rfl⟩, hcP s hs, ?_⟩
    rintro ⟨r, ⟨hr, hrS⟩, he⟩
    exact hrS (hinj hr (hI hs) he ▸ hIS hs)
  · rintro _ ⟨-, ⟨⟨q, w⟩, hp, rfl⟩, -⟩ hx
    have hw : w ≠ 0 := by
      rintro rfl
      exact hx (mem_iUnion.2 ⟨i, q, (T.core i q).symm⟩)
    have h1 : HasDerivAt (fun r : ℝ => (r, w)) ((1 : ℝ), (0 : ℂ)) q :=
      (hasDerivAt_id q).prodMk (hasDerivAt_const q w)
    have hTd := (contMDiff_tube T i (q, w)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_apply q hTd h1.differentiableAt.mdifferentiableAt (1 : ℝ)
    have h3 := mfderiv_comp_apply q ((hsm _ hx).mdifferentiableAt (by simp))
      (hTd.comp q h1.differentiableAt.mdifferentiableAt) (1 : ℝ)
    have h4 : π ∘ (T i ∘ fun r : ℝ => (r, w)) = fun _ => w / (‖w‖ : ℂ) :=
      funext fun r => hπ i r w hw
    rw [h4, mfderiv_const, h2, mfderiv_eq_fderiv] at h3
    have h5 : W (T i (q, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (q, w)
        (fderiv ℝ (fun r : ℝ => (r, w)) q 1) :=
      (hWT _ hp).trans (congrArg _ h1.deriv.symm)
    refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (T i (q, w))) σ _).trans ?_
    rw [h5]
    exact (congrArg (fun z : ℂ => σ • z) h3.symm).trans (smul_zero σ)
  · intro s hs hcs
    by_contra h
    exact hcs.2.2 ⟨s, ⟨Ioo_subset_Icc_self hs, fun hsS => h (hsS.self_of_nhds hs)⟩, rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The flow of a field that runs along the core near a compact part of a disc of a tube carries
that part along the core for a short time. -/
theorem eventually_flow_tube {v : (x : M) → TangentSpace (𝓡 3) x} {Θ : ℝ → M → M}
    (huniq : ∀ (γ : ℝ → M) (a b : ℝ), 0 ∈ Ioo a b → IsMIntegralCurveOn γ v (Ioo a b) →
      ∀ t ∈ Ioo a b, γ t = Θ t (γ 0)) {i : Fin n} {t σ : ℝ} {A : Set M}
    (hA : ∀ p ∈ Ioo (t - 1) (t + 1) ×ˢ (univ : Set ℂ), T i p ∈ A →
      v (T i p) = σ • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)))
    {K : Set ℂ} (hK : IsCompact K) (hKA : ∀ w ∈ K, A ∈ 𝓝 (T i (t, w))) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ w ∈ K, Θ u (T i (t, w)) = T i (t + σ * u, w) := by
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ w ∈ K,
      T i (t + σ * u, w) ∈ A ∧ t + σ * u ∈ Ioo (t - 1) (t + 1) := by
    refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
    have hc : Continuous fun z : ℝ × ℂ => t + σ * z.1 := by fun_prop
    refine Eventually.and ?_ ?_
    · refine (((T.contMDiff i).continuous.comp (hc.prodMk continuous_snd)).tendsto
        ((0 : ℝ), w)).eventually_mem ?_
      simpa using hKA w hw
    · refine (hc.tendsto ((0 : ℝ), w)).eventually_mem (isOpen_Ioo.mem_nhds ?_)
      simp
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Metric.ball_mem_nhds 0 hε] with u hu w hw
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hu
  have h2 := huniq (fun r => T i (t + σ * r, w)) (-ε) ε ⟨neg_neg_of_pos hε, hε⟩ (fun r hr => ?_)
    u hu
  · simpa using h2.symm
  · obtain ⟨hr1, hr2⟩ := h (y := r) (by rwa [Real.dist_0_eq_abs, abs_lt]) w hw
    have h3 : HasDerivAt (fun r : ℝ => (t + σ * r, w)) (σ, (0 : ℂ)) r :=
      (by simpa using ((hasDerivAt_id r).const_mul σ).const_add t : HasDerivAt _ σ r).prodMk
        (hasDerivAt_const r w)
    have h4 := ((contMDiff_tube T i (t + σ * r, w)).mdifferentiableAt (by simp)).hasMFDerivAt.comp r
      h3.hasFDerivAt.hasMFDerivAt
    refine (h4.hasMFDerivWithinAt (s := Ioo (-ε) ε)).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun x : ℝ => ?_
    rw [hA _ ⟨hr2, mem_univ _⟩ hr1]
    let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t + σ * r, w)
    change D (x • (σ, (0 : ℂ))) = x • σ • D (1, 0)
    rw [← map_smul, ← map_smul]
    simp

/-- A continuous strip of which the middle is injective and that is injective near each point of
the middle is injective when it is thin. -/
theorem exists_injOn_thin {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℝ × ℝ → X}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ univ)) (hinj : InjOn (fun s => G (s, 0)) (Icc 0 1))
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 (s, (0 : ℝ)), InjOn G (U ∩ Icc 0 1 ×ˢ univ)) :
    ∃ ε > 0, InjOn G (Icc 0 1 ×ˢ Icc (-ε) ε) := by
  let g : Icc (0 : ℝ) 1 × ℝ → X := fun p => G (p.1, p.2)
  have hg : Continuous g := hG.comp_continuous (by fun_prop) fun p => ⟨p.1.2, mem_univ _⟩
  obtain ⟨t, ht, hti⟩ := Set.InjOn.exists_mem_nhdsSet (f := g) (s := univ ×ˢ {0})
    (fun p hp q hq h => by
      obtain ⟨⟨s, hs⟩, u⟩ := p
      obtain ⟨⟨r, hr⟩, w⟩ := q
      obtain rfl : u = 0 := hp.2
      obtain rfl : w = 0 := hq.2
      exact Prod.ext (Subtype.ext (hinj hs hr h)) rfl)
    (isCompact_univ.prod isCompact_singleton) (fun p _ => hg.continuousAt) (fun p hp => by
      obtain ⟨⟨s, hs⟩, u⟩ := p
      obtain rfl : u = 0 := hp.2
      obtain ⟨U, hU, hUi⟩ := hloc s hs
      have hcont : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => ((p.1 : ℝ), p.2) := by fun_prop
      refine ⟨_, hcont.continuousAt.preimage_mem_nhds hU, fun p hp q hq h => ?_⟩
      have := hUi ⟨hp, p.1.2, mem_univ _⟩ ⟨hq, q.1.2, mem_univ _⟩ h
      exact Prod.ext (Subtype.ext (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2)
  obtain ⟨t', ht'o, ht', ht't⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨u, w, -, hw, hu, hw0, huw⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    ht'o ht'
  obtain ⟨ε, hε, hεw⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hw.mem_nhds (hw0 rfl))
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hεw
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-ε) ε, ∀ hp : p.1 ∈ Icc (0 : ℝ) 1,
      ((⟨p.1, hp⟩, p.2) : Icc (0 : ℝ) 1 × ℝ) ∈ t :=
    fun p hp _ => ht't (huw ⟨hu (mem_univ _), hεw hp.2⟩)
  refine ⟨ε, hε, fun p hp q hq h => ?_⟩
  have := hti (hmem p hp hp.1) (hmem q hq hq.1) h
  exact Prod.ext (congrArg (fun z => (z.1 : ℝ)) this) (Prod.ext_iff.1 this).2

section Arc

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {c : ℝ → M} {δ : ℝ}
  {j₁ j₀ : Fin n} {t₁ t₀ k₁ k₀ : ℝ}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- An arc that is smooth inside and straight at its ends is continuous. -/
theorem continuousOn_arc (hδ : 0 < δ) (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (Ioo 0 1))
    (hone : ∀ s ∈ Icc (1 - δ) 1, c s = T j₁ (t₁, ((-(k₁ * (1 - s)) : ℝ) : ℂ)))
    (hzero : ∀ s ∈ Icc 0 δ, c s = T j₀ (t₀, ((-(k₀ * s) : ℝ) : ℂ))) :
    ContinuousOn c (Icc 0 1) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · have h1 : ContinuousAt (fun s : ℝ => T j₀ (t₀, ((-(k₀ * s) : ℝ) : ℂ))) 0 :=
      ((T.contMDiff j₀).continuous.comp (by fun_prop)).continuousAt
    refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (hzero 0 ⟨le_rfl, hδ.le⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr hr'
      using hzero r ⟨hr.1, hr'.le⟩
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · have h1 : ContinuousAt (fun s : ℝ => T j₁ (t₁, ((-(k₁ * (1 - s)) : ℝ) : ℂ))) 1 :=
      ((T.contMDiff j₁).continuous.comp (by fun_prop)).continuousAt
    refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (hone 1 ⟨sub_le_self _ hδ.le, le_rfl⟩)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self _ hδ : 1 - δ < 1))] with r hr hr'
      using hone r ⟨hr'.le, hr.2⟩
  · exact (hc.contMDiffAt (isOpen_Ioo.mem_nhds ⟨h0, h1⟩)).continuousAt.continuousWithinAt

/-- **The field of a strip.**  Across an arc of a page there is a smooth field tangent to the pages
that runs along the core at the ends. -/
theorem exists_stripField (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (Ioo 0 1)) (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, arcVelocity c s ≠ 0)
    (hinj : InjOn c (Icc 0 1))
    (hpage : ∀ s ∈ Ioo (0 : ℝ) 1, π (c s) = -1 ∧ c s ∉ ⋃ j, range (L j))
    (hk₁ : k₁ ∈ Ioc (0 : ℝ) 1) (hk₀ : k₀ ∈ Ioc (0 : ℝ) 1)
    (hone : ∀ s ∈ Icc (1 - δ) 1, c s = T j₁ (t₁, ((-(k₁ * (1 - s)) : ℝ) : ℂ)))
    (hzero : ∀ s ∈ Icc 0 δ, c s = T j₀ (t₀, ((-(k₀ * s) : ℝ) : ℂ))) :
    ∃ (v : (x : M) → TangentSpace (𝓡 3) x) (A₁ A₀ : Set M),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x ∉ ⋃ j, range (L j), (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (v x)) = 0) ∧
      (∀ s ∈ Icc (1 - δ) 1, A₁ ∈ 𝓝 (c s)) ∧ (∀ s ∈ Icc 0 δ, A₀ ∈ 𝓝 (c s)) ∧
      (∀ p ∈ Ioo (t₁ - 1) (t₁ + 1) ×ˢ (univ : Set ℂ), T j₁ p ∈ A₁ →
        v (T j₁ p) = (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j₁) p ((1 : ℝ), (0 : ℂ))) ∧
      (∀ p ∈ Ioo (t₀ - 1) (t₀ + 1) ×ˢ (univ : Set ℂ), T j₀ p ∈ A₀ →
        v (T j₀ p) = (-1 : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j₀) p ((1 : ℝ), (0 : ℂ))) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ a b : ℝ,
        a • arcVelocity c s + b • (show EuclideanSpace ℝ (Fin 3) from v (c s)) = 0 →
          a = 0 ∧ b = 0 := by
  classical
  have hcc := continuousOn_arc hδ hc hone hzero
  have hI₁ : Icc (1 - δ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (sub_nonneg.2 (hδ'.trans (by norm_num)))
      le_rfl
  have hI₀ : Icc 0 δ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (hδ'.trans (by norm_num))
  have hK₁ := isCompact_Icc.image_of_continuousOn (hcc.mono hI₁)
  have hK₀ := isCompact_Icc.image_of_continuousOn (hcc.mono hI₀)
  by_contra hgoal
  obtain ⟨G₁, G₀, hG₁, hG₀, hcG₁, hcG₀, hG⟩ := SeparatedNhds.of_isCompact_isCompact hK₁ hK₀ (by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨r, hr, he⟩
    have := hinj (hI₀ hr) (hI₁ hs) he
    linarith [hs.1, hr.2])
  obtain ⟨τ, hτ, hτT, hτπ⟩ := exists_turningField hsm hπ
  obtain ⟨O₁, W₁, hO₁, hcO₁, hOG₁, hW₁, hWπ₁, hWT₁, hWc₁⟩ := exists_endField hT
    (fun x hx => (hsm x hx).1) hπ hτ hτT hcc hc hinj (i := j₁) (t := t₁) (l := -k₁) (m := k₁)
    (σ := 1) (sub_lt_self _ hδ : 1 - δ < 1) hI₁ (fun s hs hs' => by
      obtain rfl : s = 1 := by
        by_contra h
        exact hs' ⟨(sub_pos.2 (hδ'.trans_lt (by norm_num))).trans_le hs.1, lt_of_le_of_ne hs.2 h⟩
      filter_upwards [Ioi_mem_nhds (sub_lt_self _ hδ : 1 - δ < 1)] with r hr hr' using
          ⟨hr.le, hr'.2.le⟩)
    (fun r hr => by rw [hone r hr]; congr 3; ring)
    (fun r hr => by
      rw [abs_le]
      constructor <;> nlinarith [hr.1, hr.2, hk₁.1, hk₁.2])
    (fun r _ hr' => by nlinarith [hr'.2, hk₁.1, mul_pos hk₁.1 hk₁.1]) hG₁ hcG₁
  obtain ⟨O₀, W₀, hO₀, hcO₀, hOG₀, hW₀, hWπ₀, hWT₀, hWc₀⟩ := exists_endField hT
    (fun x hx => (hsm x hx).1) hπ hτ hτT hcc hc hinj (i := j₀) (t := t₀) (l := 0) (m := -k₀)
    (σ := -1) hδ hI₀ (fun s hs hs' => by
      obtain rfl : s = 0 := by
        by_contra h
        exact hs' ⟨lt_of_le_of_ne hs.1 (Ne.symm h), hs.2.trans_lt (hδ'.trans_lt (by norm_num))⟩
      filter_upwards [Iio_mem_nhds hδ] with r hr hr' using ⟨hr'.1.le, hr.le⟩)
    (fun r hr => by rw [hzero r hr]; congr 3; ring)
    (fun r hr => by
      rw [abs_le]
      constructor <;> nlinarith [hr.1, hr.2, hk₀.1, hk₀.2])
    (fun r _ hr' => by nlinarith [hr'.1, hk₀.1, mul_pos hk₀.1 hk₀.1]) hG₀ hcG₀
  let W : (x : M) → TangentSpace (𝓡 3) x := fun x => if x ∈ O₁ then W₁ x else W₀ x
  have hO : ∀ x ∈ O₀, x ∉ O₁ := fun x h0 h1 => disjoint_left.1 hG (hOG₁ h1) (hOG₀ h0)
  have hWe₁ : ∀ x ∈ O₁, W x = W₁ x := fun x hx => if_pos hx
  have hWe₀ : ∀ x ∈ O₀, W x = W₀ x := fun x hx => if_neg (hO x hx)
  obtain ⟨A, hA, hKA, hAO⟩ := exists_compact_between (hK₁.union hK₀) (hO₁.union hO₀)
    (union_subset_union hcO₁ hcO₀)
  obtain ⟨v, hv, hvπ, hvA, hvc⟩ := exists_arcField (o := o) (W := W) L.isClosed_carrier
    (fun x hx => ⟨(hsm x hx).1, (hsm x hx).2.1⟩) hτ hτπ hcc hc hc' hinj hpage (hO₁.union hO₀)
    hA.isClosed hAO (Or.inr (hcO₀ ⟨0, ⟨le_rfl, hδ.le⟩, rfl⟩))
    (Or.inl (hcO₁ ⟨1, ⟨sub_le_self _ hδ.le, le_rfl⟩, rfl⟩))
    ((hW₁.congr fun x hx => by rw [hWe₁ x hx]).union_of_isOpen
      (hW₀.congr fun x hx => by rw [hWe₀ x hx]) hO₁ hO₀)
    (fun x hx hxB => hx.elim (fun h => hWe₁ x h ▸ hWπ₁ x h hxB) fun h => hWe₀ x h ▸ hWπ₀ x h hxB)
    (fun s hs hx => hx.elim (fun h => hWe₁ _ h ▸ hWc₁ s hs h) fun h => hWe₀ _ h ▸ hWc₀ s hs h)
  refine hgoal ⟨v, A ∩ O₁, A ∩ O₀, hv, hvπ, fun s hs => ?_, fun s hs => ?_, fun p hp hpA => ?_,
    fun p hp hpA => ?_, fun s hs a b hab => ?_⟩
  · exact inter_mem (mem_interior_iff_mem_nhds.1 (hKA (Or.inl ⟨s, hs, rfl⟩)))
      (hO₁.mem_nhds (hcO₁ ⟨s, hs, rfl⟩))
  · exact inter_mem (mem_interior_iff_mem_nhds.1 (hKA (Or.inr ⟨s, hs, rfl⟩)))
      (hO₀.mem_nhds (hcO₀ ⟨s, hs, rfl⟩))
  · rw [hvA _ hpA.1, hWe₁ _ hpA.2, hWT₁ p hp]
  · rw [hvA _ hpA.1, hWe₀ _ hpA.2, hWT₀ p hp]
  · obtain ⟨l, hl, -, hlc, -⟩ := exists_isPositiveTriple_iff o (τ (c s)) (arcVelocity c s)
    have h1 : 0 < l (v (c s)) := (hl _).1 (hvc s hs)
    let l' : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := l
    have h2 := congrArg l' hab
    rw [map_add, map_smul, map_smul, map_zero, show l' (arcVelocity c s) = 0 from hlc, smul_zero,
      zero_add, smul_eq_mul] at h2
    obtain rfl : b = 0 := (mul_eq_zero.1 h2).resolve_right h1.ne'
    rw [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right (hc' s hs), rfl⟩

/-- **Strips about arcs.**  A smooth arc of the page of angle `π` that is embedded and runs
straight into the binding at both ends is the middle of a thin strip. -/
theorem exists_isStripSystem_of_arc (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (Ioo 0 1))
    (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s))
    (hinj : InjOn c (Icc 0 1))
    (hpage : ∀ s ∈ Ioo (0 : ℝ) 1, π (c s) = -1 ∧ c s ∉ ⋃ j, range (L j))
    (hk₁ : k₁ ∈ Ioc (0 : ℝ) 1) (hk₀ : k₀ ∈ Ioc (0 : ℝ) 1)
    (hone : ∀ s ∈ Icc (1 - δ) 1, c s = T j₁ (t₁, ((-(k₁ * (1 - s)) : ℝ) : ℂ)))
    (hzero : ∀ s ∈ Icc 0 δ, c s = T j₀ (t₀, ((-(k₀ * s) : ℝ) : ℂ)))
    {W : Set M} (hW : IsOpen W) (hcW : c '' Icc 0 1 ⊆ W) :
    ∃ F : ℝ × ℝ → M, IsStripSystem π T δ (fun _ : Unit => F) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, F (s, 0) = c s) ∧ F '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ W := by
  have hcc := continuousOn_arc hδ hc hone hzero
  have hca : ∀ s ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c s := fun s hs =>
    hc.contMDiffAt (isOpen_Ioo.mem_nhds hs)
  obtain ⟨v, A₁, A₀, hv, hvπ, hA₁, hA₀, hv₁, hv₀, hli⟩ := exists_stripField hT hsm hπ hδ hδ' hc
    (fun s hs h => one_ne_zero (α := ℝ)
      (hc' s hs (h.trans (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s)).symm)))
    hinj hpage hk₁ hk₀ hone hzero
  obtain ⟨Θ, hΘ, hΘ0, hΘv, hΘadd, -, -, huniq⟩ := Manifold.exists_contMDiff_flow hv isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (fun x hx => absurd (mem_univ x) hx)
  -- what holds for short times
  have hopen : ∀ {K U : Set M}, IsCompact K → IsOpen U → K ⊆ U →
      ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ K, Θ u x ∈ U := fun {K U} hK hU hKU =>
    hK.eventually_forall_of_forall_eventually fun x hx =>
      (hΘ.continuous.tendsto ((0 : ℝ), x)).eventually_mem (by
        simpa [hΘ0] using hU.mem_nhds (hKU hx))
  have hend₁ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ s ∈ Icc (1 - δ) 1,
      Θ u (c s) = T j₁ (t₁ + u, ((-(k₁ * (1 - s)) : ℝ) : ℂ)) := by
    filter_upwards [eventually_flow_tube huniq hv₁ (isCompact_Icc.image (f := fun s : ℝ =>
      ((-(k₁ * (1 - s)) : ℝ) : ℂ)) (s := Icc (1 - δ) 1) (by fun_prop)) (by
        rintro _ ⟨s, hs, rfl⟩
        exact hone s hs ▸ hA₁ s hs)] with u hu s hs
    rw [hone s hs, hu _ ⟨s, hs, rfl⟩, one_mul]
  have hend₀ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ s ∈ Icc 0 δ,
      Θ u (c s) = T j₀ (t₀ - u, ((-(k₀ * s) : ℝ) : ℂ)) := by
    filter_upwards [eventually_flow_tube huniq hv₀ (isCompact_Icc.image (f := fun s : ℝ =>
      ((-(k₀ * s) : ℝ) : ℂ)) (s := Icc 0 δ) (by fun_prop)) (by
        rintro _ ⟨s, hs, rfl⟩
        exact hzero s hs ▸ hA₀ s hs)] with u hu s hs
    rw [hzero s hs, hu _ ⟨s, hs, rfl⟩, neg_one_mul, sub_eq_add_neg]
  have hsub : Icc δ (1 - δ) ⊆ Ioo 0 1 := fun s hs =>
    ⟨hδ.trans_le hs.1, hs.2.trans_lt (sub_lt_self _ hδ)⟩
  have hmid : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ c '' Icc δ (1 - δ), Θ u x ∈ (⋃ j, range (L j))ᶜ :=
    hopen (isCompact_Icc.image_of_continuousOn (hcc.mono (hsub.trans Ioo_subset_Icc_self)))
      L.isClosed_carrier.isOpen_compl (by
        rintro _ ⟨s, hs, rfl⟩
        exact (hpage s (hsub hs)).2)
  obtain ⟨ε, hε, hE⟩ := Metric.eventually_nhds_iff.1 (hend₁.and (hend₀.and (hmid.and
    (hopen (isCompact_Icc.image_of_continuousOn hcc) hW hcW))))
  simp only [Real.dist_0_eq_abs] at hE
  -- the strip stays in the page
  have hoff : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u, |u| < ε → Θ u (c s) ∉ ⋃ j, range (L j) := by
    intro s hs u hu
    obtain ⟨h1, h0, h2, -⟩ := hE hu
    by_cases hs1 : 1 - δ ≤ s
    · rw [h1 s ⟨hs1, hs.2.le⟩]
      refine notMem_iUnion_range_of_ne_zero T _ _ (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 ?_))
      exact (mul_pos hk₁.1 (sub_pos.2 hs.2)).ne'
    by_cases hs0 : s ≤ δ
    · rw [h0 s ⟨hs.1.le, hs0⟩]
      refine notMem_iUnion_range_of_ne_zero T _ _ (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 ?_))
      exact (mul_pos hk₀.1 hs.1).ne'
    · exact h2 _ ⟨s, ⟨(not_le.1 hs0).le, (not_le.1 hs1).le⟩, rfl⟩
  have hval : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u, |u| < ε → π (Θ u (c s)) = -1 := by
    intro s hs u hu
    have hd : ∀ r ∈ Ioo (-ε) ε, HasDerivAt (fun r => π (Θ r (c s))) 0 r := by
      intro r hr
      have h1 := ((hsm _ (hoff s hs r (abs_lt.2 hr))).1.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp r (hΘv (c s) r)
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (Θ r (c s))
      let u : EuclideanSpace ℝ (Fin 3) := v (Θ r (c s))
      have h2 : HasFDerivAt (fun r => π (Θ r (c s)))
        (D ∘L (1 : ℝ →L[ℝ] ℝ).smulRight u) r := h1.hasFDerivAt
      refine h2.hasDerivAt.congr_deriv ?_
      exact (congrArg D (one_smul ℝ u)).trans (hvπ _ (hoff s hs r (abs_lt.2 hr)))
    have h1 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hd r hr).deriv)
      (abs_lt.1 hu) (⟨neg_neg_of_pos hε, hε⟩ : (0 : ℝ) ∈ Ioo (-ε) ε)
    exact h1.trans ((congrArg π (hΘ0 _)).trans (hpage s hs).1)
  -- it is embedded when it is thin
  have hG : ContinuousOn (fun p : ℝ × ℝ => Θ p.2 (c p.1)) (Icc 0 1 ×ˢ univ) :=
    hΘ.continuous.comp_continuousOn (continuousOn_snd.prodMk
      (hcc.comp continuousOn_fst fun p hp => hp.1))
  have himm : ∀ {e : ℝ}, e ≠ 0 → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p : ℝ × ℝ => Θ (e * p.2) (c p.1)) (s, u)) :=
    fun he s hs u => injective_mfderiv_sweep hΘ hΘ0 hΘadd hΘv (hca s hs) (hli s hs) he u
  have hsmooth : ∀ (e : ℝ), ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
      (fun p : ℝ × ℝ => Θ (e * p.2) (c p.1)) (s, u) := fun e s hs u =>
    (hΘ _).comp (f := fun p : ℝ × ℝ => (e * p.2, c p.1)) (s, u)
      ((contDiff_const.mul contDiff_snd).contMDiff.contMDiffAt.prodMk
        ((hca s hs).comp (s, u) contDiff_fst.contMDiff.contMDiffAt))
  obtain ⟨ε', hε', hthin⟩ := exists_injOn_thin hG (hinj.congr fun s _ => (hΘ0 _).symm) (by
    intro s hs
    have hU : Ioo (-min ε 1) (min ε 1) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by simp [hε]) (by simp [hε])
    have hu : ∀ u ∈ Ioo (-min ε 1) (min ε 1), |u| < ε ∧ |u| < 1 := fun u hu =>
      lt_min_iff.1 (abs_lt.2 hu)
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · refine ⟨Iio δ ×ˢ Ioo (-min ε 1) (min ε 1), prod_mem_nhds (Iio_mem_nhds hδ) hU, ?_⟩
      rintro ⟨r, u⟩ ⟨hp, hr, -⟩ ⟨r', u'⟩ ⟨hp', hr', -⟩ h
      obtain ⟨h1, h2⟩ := hu u hp.2
      obtain ⟨h1', h2'⟩ := hu u' hp'.2
      simp only [(hE h1).2.1 r ⟨hr.1, hp.1.le⟩, (hE h1').2.1 r' ⟨hr'.1, hp'.1.le⟩] at h
      obtain ⟨h3, h4⟩ := eq_of_tube_eq h (by
        rw [abs_lt] at *
        constructor <;> linarith [h2.1, h2.2, h2'.1, h2'.2])
      exact Prod.ext (mul_left_cancel₀ hk₀.1.ne' (neg_injective (Complex.ofReal_injective h4)))
        (sub_right_injective h3)
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · refine ⟨Ioi (1 - δ) ×ˢ Ioo (-min ε 1) (min ε 1), prod_mem_nhds
        (Ioi_mem_nhds (sub_lt_self _ hδ)) hU, ?_⟩
      rintro ⟨r, u⟩ ⟨hp, hr, -⟩ ⟨r', u'⟩ ⟨hp', hr', -⟩ h
      obtain ⟨h1, h2⟩ := hu u hp.2
      obtain ⟨h1', h2'⟩ := hu u' hp'.2
      simp only [(hE h1).1 r ⟨hp.1.le, hr.2⟩, (hE h1').1 r' ⟨hp'.1.le, hr'.2⟩] at h
      obtain ⟨h3, h4⟩ := eq_of_tube_eq h (by
        rw [abs_lt] at *
        constructor <;> linarith [h2.1, h2.2, h2'.1, h2'.2])
      exact Prod.ext (sub_right_injective (mul_left_cancel₀ hk₁.1.ne'
        (neg_injective (Complex.ofReal_injective h4)))) (add_left_cancel h3)
    · obtain ⟨U, hU, hUi⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
        ((hsmooth 1 s ⟨h0, h1⟩ 0).of_le (by simp)) (himm one_ne_zero s ⟨h0, h1⟩ 0)
      simp only [one_mul] at hUi
      exact ⟨U, hU, hUi.mono inter_subset_left⟩)
  have he : 0 < min (ε / 2) ε' := lt_min (half_pos hε) hε'
  set e := min (ε / 2) ε' with he'
  have hu : ∀ u ∈ Icc (-1 : ℝ) 1, |e * u| < ε ∧ e * u ∈ Icc (-ε') ε' := by
    intro u hu
    have h1 : |e * u| ≤ e := by
      rw [abs_mul, abs_of_pos he]
      exact mul_le_of_le_one_right he.le (abs_le.2 hu)
    exact ⟨h1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)),
      abs_le.1 (h1.trans (min_le_right _ _))⟩
  refine ⟨fun p => Θ (e * p.2) (c p.1), ⟨hδ, hδ', fun _ => ?_, fun _ => ?_, fun i j hij =>
    absurd (Subsingleton.elim i j) hij, fun _ p hp => ?_, fun _ p hp => ?_, fun _ p hp => ?_,
    fun _ => ?_, fun _ => ?_⟩, fun s _ => ?_, ?_⟩
  · exact hG.comp (f := fun p : ℝ × ℝ => (p.1, e * p.2)) (by fun_prop) fun p hp =>
      ⟨hp.1, mem_univ _⟩
  · intro p hp q hq h
    have h1 := hthin (x₁ := (p.1, e * p.2)) (x₂ := (q.1, e * q.2)) ⟨hp.1, (hu _ hp.2).2⟩
      ⟨hq.1, (hu _ hq.2).2⟩ h
    exact Prod.ext (Prod.ext_iff.1 h1).1 (mul_left_cancel₀ he.ne' (Prod.ext_iff.1 h1).2)
  · exact ⟨hval _ hp.1 _ (hu _ hp.2).1, hoff _ hp.1 _ (hu _ hp.2).1⟩
  · exact (hsmooth e p.1 hp.1 p.2).contMDiffWithinAt
  · exact himm he.ne' p.1 hp.1 p.2
  · exact ⟨j₁, t₁, e, k₁, he, hk₁.1, hk₁.2, fun s hs u hu' => (hE (hu u hu').1).1 s hs⟩
  · exact ⟨j₀, t₀, e, k₀, he, hk₀.1, hk₀.2, fun s hs u hu' => (hE (hu u hu').1).2.1 s hs⟩
  · simp only [mul_zero, hΘ0]
  · rintro _ ⟨p, hp, rfl⟩
    exact (hE (hu _ hp.2).1).2.2.2 _ ⟨p.1, hp.1, rfl⟩

end Arc

end FurtherProofs.ContactClass
