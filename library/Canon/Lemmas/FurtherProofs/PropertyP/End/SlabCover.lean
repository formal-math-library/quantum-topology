/-
The part of a cylinder with holes before the holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Visible
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RootSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap

/-!
# Cylinders before the holes

The covering of a cylinder with holes is, before the holes, the product of an interval and the
covering of the three-manifold.

## Main results

* `FurtherProofs.PropertyP.IsStack.exists_isCylinderMap`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace Function
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {R : RootData (Fin 2) N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The function of the hole has a root before the hole. -/
theorem re_stackHole_pos (hE : IsCircleMap E) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) (y : N) :
    0 < (stackHole [(0, E)] (t, y)).re := by
  have h1 : stackHole [(0, E)] (t, y) = ((1 - t : ℝ) : ℂ) - ((1 + t : ℝ) : ℂ) * E y := by
    simp [stackHole]
  have h2 := (Complex.re_le_norm (E y)).trans_eq (hE.norm_eq_one y)
  rw [h1, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  nlinarith [ht.1, ht.2]

variable (H : IsStack a b [(0, E)])
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)

/-- **The covering before the hole** is the product of an interval and the covering of the
three-manifold. -/
theorem IsStack.exists_isCylinderMap (h0 : R.toFun 0 = a) (h1 : R.toFun 1 = b) :
    ∃ Θ : ℝ × R.Cover → (H.cylinder hf).piece,
      IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo (-1) 0) Θ ∧
      (∀ p : ℝ × R.Cover, p.1 ∈ Ioo (-1 : ℝ) 0 →
        (H.cylinder hf).base (Θ p) = (p.1, R.proj p.2) ∧
        ∀ i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Θ p (cylinderFrame (R.liftFrame f) i p) =
          (H.cylinder hf).piece.frame i (Θ p)) ∧
      ∀ x, ((H.cylinder hf).base x).1 ∈ Ioo (-1 : ℝ) 0 → ∃ p : ℝ × R.Cover,
        p.1 ∈ Ioo (-1 : ℝ) 0 ∧ Θ p = x := by
  have hE : IsCircleMap E := (H.hole _ List.mem_cons_self).2
  let C := H.cylinder hf
  have := IsLabelling.sigmaCompactSpace_opens (𝓘(ℝ).prod (𝓡 3)) C.part
  let A := C.isLabelling.rootData
  have he := IsLabelling.isLocalFrameOn_restrict (isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
    C.part
  -- the map to the covering
  let s : Fin 2 → ℝ × N → ℂ := ![fun p => stackHole [(0, E)] p ^ (2⁻¹ : ℂ), fun _ => 1]
  have hs : ∀ i, ∀ p : ℝ × N, R.toFun i p.2 * s i p ^ 2 = C.label i p :=
    Fin.forall_fin_two.2 ⟨fun p => by
      show R.toFun 0 p.2 * (stackHole [(0, E)] p ^ (2⁻¹ : ℂ)) ^ 2 = a p.2 * stackHole [(0, E)] p
      rw [h0, Complex.cpow_ofNat_inv_pow], fun p => by
      show R.toFun 1 p.2 * 1 ^ 2 = b p.2
      rw [h1, one_pow, mul_one]⟩
  let Θ₀ : Ioo (-1 : ℝ) 0 × R.Cover → A.Cover := fun p =>
    ⟨(⟨(p.1, R.proj p.2), H.mem_part hf p.1.2 _⟩, fun i => R.root i p.2 * s i (p.1, R.proj p.2)),
      fun i => by
        rw [mul_pow, RootData.root_sq]
        exact hs i (p.1, R.proj p.2)⟩
  have hΘ₀ : Continuous Θ₀ := by
    have h2 : Continuous fun p : Ioo (-1 : ℝ) 0 × R.Cover => ((p.1 : ℝ), R.proj p.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (RootData.continuous_proj.comp continuous_snd)
    refine RootData.isClosedEmbedding_val.isInducing.continuous_iff.2 ((h2.subtype_mk _).prodMk
      (continuous_pi fun i => ((RootData.continuous_root i).comp continuous_snd).mul ?_))
    revert i
    refine Fin.forall_fin_two.2 ⟨continuous_iff_continuousAt.2 fun p => ?_, continuous_const⟩
    exact ContinuousAt.comp (f := fun p : Ioo (-1 : ℝ) 0 × R.Cover =>
      stackHole [(0, E)] ((p.1 : ℝ), R.proj p.2))
      (continuousAt_cpow_const (.inl (re_stackHole_pos hE p.1.2 _)))
      ((contMDiff_stackHole (L := [(0, E)]) (by simpa using hE)).continuous.comp h2).continuousAt
  let Θ₁ : ℝ × R.Cover → A.Cover := fun p =>
    Θ₀ (if h : p.1 ∈ Ioo (-1 : ℝ) 0 then ⟨p.1, h⟩ else ⟨-1 / 2, by norm_num⟩, p.2)
  have hΘ₁ : ∀ p : ℝ × R.Cover, ∀ h : p.1 ∈ Ioo (-1 : ℝ) 0, Θ₁ p = Θ₀ (⟨p.1, h⟩, p.2) :=
    fun p h => by simp only [Θ₁, dif_pos h]
  let S : Set (ℝ × R.Cover) := {p | p.1 ∈ Ioo (-1 : ℝ) 0}
  have hS : IsOpen S := isOpen_Ioo.preimage continuous_fst
  have hΘ₁c : ContinuousOn Θ₁ S := by
    refine continuousOn_iff_continuous_domRestrict.2 ((hΘ₀.comp (f := fun p : S =>
      ((⟨p.1.1, p.2⟩ : Ioo (-1 : ℝ) 0), p.1.2)) ?_).congr fun p => (hΘ₁ p.1 p.2).symm)
    fun_prop
  let Θ : ℝ × R.Cover → C.piece := fun p => A.toPiece HoledCylinder.finrank_cylinder he (Θ₁ p)
  have hbase : ∀ p ∈ S, C.base (Θ p) = (p.1, R.proj p.2) := fun p hp => by
    refine (congrArg Subtype.val (RootData.base_toPiece (a := A) (Θ₁ p))).trans ?_
    rw [hΘ₁ p hp]
    rfl
  have hc : ∀ p ∈ S, ContinuousAt Θ p := fun p hp =>
    (A.toPiece HoledCylinder.finrank_cylinder he).contMDiff.continuous.continuousAt.comp
      (hΘ₁c.continuousAt (hS.mem_nhds hp))
  have hid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id R.proj : ℝ × R.Cover → ℝ × N) := contMDiff_id.prodMap RootData.contMDiff_proj
  have heq : ∀ p ∈ S, C.base ∘ Θ =ᶠ[𝓝 p] Prod.map id R.proj := fun p hp => by
    filter_upwards [hS.mem_nhds hp] with r hr using hbase r hr
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ C.base :=
    HoledCylinder.isLocalDiffeomorph_base
  have hsm : ∀ p ∈ S, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ Θ p := fun p hp =>
    (hl (Θ p)).contMDiffAt_lift (hc p hp) ((hid p).congr_of_eventuallyEq (heq p hp))
  have hΘg : ∀ (g : Fin 2 → ℤˣ) (t : ℝ) (y : R.Cover), Θ (t, g • y) = g • Θ (t, y) :=
    fun g t y => by
      refine (congrArg _ (?_ : Θ₁ (t, g • y) = g • Θ₁ (t, y))).trans (A.toPiece_smul _ he g _)
      exact RootData.Cover.ext rfl fun i => mul_assoc _ _ _
  -- the derivative
  have hd : ∀ p ∈ S, ∀ v : ℝ × EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) C.base (Θ p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Θ p v) =
          ((v.1, mfderiv (𝓡 3) (𝓡 3) R.proj p.2 v.2) : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    fun p hp v => by
      have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
          (Prod.map id R.proj : ℝ × R.Cover → ℝ × N) p _ := (hasMFDerivAt_id p.1).prodMap
        ((RootData.contMDiff_proj (I := 𝓡 3) (n := ∞) p.2).mdifferentiableAt
          (by simp)).hasMFDerivAt
      have h3 := ((hl.contMDiff (Θ p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        ((hsm p hp).mdifferentiableAt (by simp)).hasMFDerivAt
      have h4 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq (heq p hp).symm) h2
      have h5 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id p.1 : ℝ →L[ℝ] ℝ) v.1 = v.1 := by
        rw [mfderiv_id]
        rfl
      exact (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin 3) => L v) h4).trans (Prod.ext h5 rfl)
  have hb : ∀ x, Bijective (mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) C.base x) := fun x =>
    ((hl x).mfderivToContinuousLinearEquiv (by simp)).bijective
  refine ⟨Θ, ⟨fun p hp => (hsm p hp).contMDiffWithinAt, fun p hp => ?_, fun p hp p' hp' hpp' => ?_,
    fun g t y _ => hΘg g t y⟩, fun p hp => ⟨hbase p hp, fun i => (hb _).1 ?_⟩, fun x hx => ?_⟩
  · refine (Bijective.of_comp_iff' (hb (Θ p)) _).1 ((congrArg Bijective (funext (hd p hp))).mpr ?_)
    exact bijective_id.prodMap (RootData.isInvertible_mfderiv_proj p.2).bijective
  · have h2 : ((p.1, R.proj p.2) : ℝ × N) = (p'.1, R.proj p'.2) :=
      (hbase p hp).symm.trans ((congrArg C.base hpp').trans (hbase p' hp'))
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    obtain ⟨g, hg⟩ := RootData.proj_eq_iff.1 h4
    have h5 : p' = (p.1, g • p.2) := Prod.ext h3.symm hg.symm
    rw [h5, hΘg] at hpp'
    rw [h5, C.piece.isTwist.eq_one_of_smul_eq g _ hpp'.symm, one_smul]
  · have h2 : ∀ q q' : ℝ × N, q = q' → (cylinderFrame f i q : ℝ × EuclideanSpace ℝ (Fin 3)) =
        cylinderFrame f i q' := by
      rintro q _ rfl
      rfl
    refine (hd p hp _).trans (Eq.trans ?_
      ((h2 _ _ (hbase p hp).symm).trans (HoledCylinder.mfderiv_base_frame i (Θ p)).symm))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext rfl (map_zero (mfderiv (𝓡 3) (𝓡 3) R.proj p.2))
    · exact Prod.ext rfl (RootData.mfderiv_proj_liftFrame i p.2)
  · obtain ⟨y, hy⟩ := RootData.surjective_proj (b := R) (C.base x).2
    obtain ⟨g, hg⟩ := HoledCylinder.base_eq_iff.1 ((hbase ((C.base x).1, y) hx).trans
      (Prod.ext rfl hy))
    exact ⟨((C.base x).1, g • y), hx, (hΘg _ _ _).trans hg⟩

end FurtherProofs.PropertyP
