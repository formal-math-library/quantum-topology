/-
Closed oriented surfaces in a closed oriented 3-manifold are regular fibres.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SurfaceParametrisation
import Canon.Lemmas.Manifold.CutAlongModel.OrientedBicollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Embedded surfaces as fibres of circle-valued maps

Every closed oriented surface in a closed oriented 3-manifold is a
`InstantonFloer.Admissible.FibreSurface`, and its map to the circle is unique up to homotopy.

## Main results

* `InstantonFloer.Admissible.FibreSurface.isParametrisation_iff_isDual`
* `InstantonFloer.Admissible.FibreSurface.exists_isParametrisation`
* `InstantonFloer.Admissible.FibreSurface.IsParametrisation.sameClassOn`
-/

open Function Manifold Module Set Topology
open scoped ContDiff
open FurtherProofs.InstantonKnot

noncomputable section

namespace InstantonFloer.Admissible.FibreSurface

section Linear

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- Vectors of positive sign are a basis that gives the orientation. -/
private theorem exists_basis_of_frameSign_eq_one {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] {o : _root_.Orientation ℝ V ι} {v : ι → V}
    (h : frameSign o v = 1) : ∃ b : Basis ι ℝ V, ⇑b = v ∧ b.orientation = o := by
  by_contra h'
  rw [frameSign, if_neg h'] at h
  norm_num at h

/-- Let the functional `φ` vanish on a plane in a three-space, and let the plane followed by the
vector `N` be positive. Then `φ N` is not zero, and it is positive exactly when each vector with
`φ u > 0`, followed by the plane, is positive. -/
private theorem frameSign_cons_iff (hE : finrank ℝ E = 3) (hE' : finrank ℝ E' = 2)
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {R : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))}
    {w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))} (h₁ : frameSign w₁ (fun _ => 1) = 1)
    {L : E' →L[ℝ] E} {N : E}
    (h : CarriesOrientation (E := E' × ℝ) (_root_.Orientation.prod R w₁) w (normalExtension L N))
    {φ : E →L[ℝ] ℝ} (hφ : ∀ v, φ (L v) = 0) (hφ0 : φ ≠ 0) :
    φ N ≠ 0 ∧ ((∀ (u : E) (v : Fin 2 → E'), 0 < φ u →
      frameSign w (fun i => (Fin.cons u fun l => L (v l) : Fin 3 → E) (Fin.cast hE i)) =
        frameSign R fun i => v (Fin.cast hE' i)) ↔ 0 < φ N) := by
  have h₁' : frameSign w₁ (fun _ => 1) = Equiv.Perm.sign (finRotate (2 + 1)) := by
    rw [h₁, show Equiv.Perm.sign (finRotate (2 + 1)) = 1 by decide]
    simp
  have hb : Bijective (normalExtension L N) := by
    obtain ⟨A, hA, -⟩ := h
    exact (funext hA : ⇑A = _) ▸ A.bijective
  have hN0 : φ N ≠ 0 := fun h0 => hφ0 (ContinuousLinearMap.ext fun u => by
    obtain ⟨p, rfl⟩ := hb.2 u
    simp [normalExtension_apply, hφ, h0])
  refine ⟨hN0, fun H => ?_, fun hN u v hu => ?_⟩
  · by_contra! hN
    have hN' : 0 < φ (-N) := by
      rw [map_neg]
      exact neg_pos.2 (hN.lt_of_ne hN0)
    have : Nonempty (Fin (finrank ℝ E')) := ⟨Fin.cast hE'.symm 0⟩
    let b : Basis (Fin (finrank ℝ E')) ℝ E' := R.someBasis (by simp)
    have hb : (fun i => (b ∘ Fin.cast hE'.symm) (Fin.cast hE' i)) = b := rfl
    have h1 := H (-N) (b ∘ Fin.cast hE'.symm) hN'
    have h2 := frameSign_cons_of_carriesOrientation hE hE' h₁' h.normalExtension_neg
      (b ∘ Fin.cast hE'.symm)
    rw [hb, frameSign_basis_of_eq (R.someBasis_orientation _)] at h1 h2
    obtain ⟨c, hc, hcw⟩ := exists_basis_of_frameSign_eq_one h1
    obtain ⟨c', hc', hcw'⟩ := exists_basis_of_frameSign_eq_one h2
    obtain rfl : c = c' := DFunLike.coe_injective (hc.trans hc'.symm)
    exact Module.Ray.ne_neg_self _ (hcw.symm.trans hcw')
  · have hι : Injective L := fun a b hab => by
      have : ((a, (0 : ℝ)) : E' × ℝ) = (b, 0) := hb.1 (by simp [normalExtension_apply, hab])
      exact (Prod.mk.inj this).1
    obtain ⟨R', hR', -⟩ := existsUnique_coorientation hι hφ hφ0 (by rw [hE, hE']) w₁ w
    obtain rfl : R' = R := eq_of_orientation_prod_eq ((hR' N hN).eq_left h)
    exact frameSign_cons_of_carriesOrientation hE hE' h₁' (hR' u hu) v

end Linear

variable {S M : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {oS : Manifold.Orientation (𝓡 2) S}
  {B : S × ℝ → M}

/-- The line of a collar, put behind the surface, gives the orientation if it does so before it. -/
private theorem carriesOrientation_collar (hB : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ B) (q : S)
    (h : (lineOrientation.prod oS).PreservesAt o (fun p : ℝ × S => B (p.2, p.1)) ((0 : ℝ), q)) :
    CarriesOrientation (E := EuclideanSpace ℝ (Fin 2) × ℝ) (E' := EuclideanSpace ℝ (Fin 3))
      (_root_.Orientation.prod (oS.toFun q) (lineOrientation.toFun 0)) (o.toFun (B (q, 0)))
      (normalExtension (mfderiv (𝓡 2) (𝓡 3) (fun q => B (q, 0)) q)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => B (q, t)) 0 (1 : ℝ))) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ fun p : ℝ × S => B (p.2, p.1) :=
    hB.comp (contMDiff_snd.prodMk contMDiff_fst)
  obtain ⟨A, hA, hAo⟩ := Orientation.PreservesAt.comp (x := (q, (0 : ℝ))) (f := Prod.swap) h
    (Orientation.preserves_prod_swap_of_even oS lineOrientation (by simp) (q, (0 : ℝ)))
    (hs.mdifferentiableAt (by simp))
    ((contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp))
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  refine (mfderiv_prod_eq_add_apply (hB.mdifferentiableAt (by simp))).trans (congrArg _ ?_)
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => B (q, t)) 0
  show D v.2 = (v.2 : ℝ) • D 1
  rw [← map_smul, smul_eq_mul, mul_one]

/-- **The parametrisation of a regular fibre** by the middle of a collar of the orientation of `M`:
the map to the circle passes `1` anticlockwise along the lines of the collar. -/
theorem isParametrisation_iff_isDual (hB : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ B)
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ fun q => B (q, 0))
    (ho : ∀ q, (lineOrientation.prod oS).PreservesAt o (fun p : ℝ × S => B (p.2, p.1))
      ((0 : ℝ), q)) (R : FibreSurface (𝓡 3) M) :
    R.IsParametrisation o oS (fun q => B (q, 0)) ↔ IsDual R.map B := by
  have key (h : ∀ q, R.map (B (q, 0)) = 1) (q : S) :
      deriv (fun t => (R.map (B (q, t))).im) 0 ≠ 0 ∧
      ((∀ (u : TangentSpace (𝓡 3) (B (q, 0))) (w : Fin 2 → TangentSpace (𝓡 2) q),
        0 < R.dualForm (B (q, 0)) (fun _ => u) → Manifold.frameSign (o.toFun (B (q, 0))) (fun i =>
          (Fin.cons u fun l => mfderiv (𝓡 2) (𝓡 3) (fun q => B (q, 0)) q (w l) :
            Fin 3 → TangentSpace (𝓡 3) (B (q, 0))) (Fin.cast finrank_euclideanSpace_fin i)) =
          Manifold.frameSign (oS.toFun q) fun i => w (Fin.cast finrank_euclideanSpace_fin i)) ↔
        0 < deriv (fun t => (R.map (B (q, t))).im) 0) := by
    let F : M → ℝ := fun y => (R.map y).im
    have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := Complex.imCLM.contMDiff.comp R.2.2.1
    let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) F (B (q, 0))
    have hu (u : EuclideanSpace ℝ (Fin 3)) :
        R.dualForm (B (q, 0)) (fun _ => u) = (2 * Real.pi)⁻¹ * φ u :=
      angularForm_apply_of_eq_one R.2.2.1 (h q) u
    have hd : deriv (fun t => F (B (q, t))) 0 =
        φ (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => B (q, t)) 0 (1 : ℝ)) := by
      have hl : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => B (q, t) :=
        hB.comp (contMDiff_const.prodMk contMDiff_id)
      have h1 := mvfderiv_comp_apply (0 : ℝ) (hF.mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp)) (1 : ℝ)
      rw [mvfderiv, mfderiv_eq_fderiv] at h1
      exact h1
    have hφ0 : φ ≠ 0 := fun h0 => R.2.2.2.2 _ (h q) <| by
      refine ContinuousAlternatingMap.ext fun v => ?_
      have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim _ _)
      rw [hv]
      exact (hu (v 0)).trans (by rw [h0]; exact mul_zero _)
    have h1 : frameSign (lineOrientation.toFun (0 : ℝ)) (fun _ => (1 : ℝ)) = 1 := by
      have he : (fun _ => (1 : ℝ)) =
        ⇑((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)) :=
        funext fun i => by simp
      rw [he]
      exact frameSign_basis_of_eq rfl
    have h2 := frameSign_cons_iff finrank_euclideanSpace_fin finrank_euclideanSpace_fin h1
      (carriesOrientation_collar hB q (ho q)) (φ := φ)
      (mvfderiv_mfderiv_eq_zero (hf.contMDiff.of_le (by simp)) (hF.of_le (by simp))
        (fun q => by simp [F, h q]) q) hφ0
    have hpos (u : EuclideanSpace ℝ (Fin 3)) :
        0 < R.dualForm (B (q, 0)) (fun _ => u) ↔ 0 < φ u := by
      rw [hu]
      exact mul_pos_iff_of_pos_left (by positivity)
    exact ⟨fun h0 => h2.1 (hd.symm.trans h0),
      fun H => lt_of_lt_of_eq (h2.2.1 fun u v h0 => H u v ((hpos u).2 h0)) hd.symm,
      fun H u w h0 => h2.2.2 (lt_of_lt_of_eq H hd) u w ((hpos u).1 h0)⟩
  have hc : R.carrier = {p | R.map p = 1} := R.2.1
  constructor
  · intro h
    have h1 : ∀ y, R.map y = 1 ↔ y ∈ range fun q => B (q, 0) := fun y => by
      rw [h.range_eq, hc]
      rfl
    have h2 (q : S) := eventually_nhdsWithin_sign_eq_of_deriv_pos
      (((key (fun q => (h1 _).2 ⟨q, rfl⟩) q).2.1 (h.frameSign_eq q)))
      (by rw [(h1 _).2 ⟨q, rfl⟩, Complex.one_im])
    refine ⟨R.2.2.1.continuous, R.2.2.2.1, h1, fun q => ?_, fun q => ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h2 q)] with t (ht : 0 < t) ht'
      rwa [sub_zero, sign_pos ht, sign_eq_one_iff] at ht'
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h2 q)] with t (ht : t < 0) ht'
      rwa [sub_zero, sign_neg ht, sign_eq_neg_one_iff] at ht'
  · intro h
    have h1 : ∀ q, R.map (B (q, 0)) = 1 := fun q => (h.eq_one_iff _).2 ⟨q, rfl⟩
    refine ⟨hf, ?_, fun q => (key h1 q).2.2 ?_⟩
    · rw [hc]
      exact Set.ext fun y => (h.eq_one_iff y).symm
    · by_contra! h2
      have h3 := eventually_nhdsWithin_sign_eq_of_deriv_neg (h2.lt_of_ne (key h1 q).1)
        (by rw [h1 q, Complex.one_im])
      obtain ⟨t, ⟨ht, ht'⟩, ht0 : 0 < t⟩ :=
        (((h.im_pos q).and (nhdsWithin_le_nhds h3)).and self_mem_nhdsWithin).exists
      rw [sign_pos ht, eq_comm, sign_eq_one_iff] at ht'
      linarith

variable [T2Space M] [CompactSpace M] [CompactSpace S]

/-- A closed oriented surface is the middle of a collar of the orientation of `M`. -/
private theorem exists_collar (o : Manifold.Orientation (𝓡 3) M) (oS : Manifold.Orientation (𝓡 2) S)
    {f : S → M} (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ B : S × ℝ → M, (fun q => B (q, 0)) = f ∧ IsOpenEmbedding B ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ B ∧
      ∀ q, (lineOrientation.prod oS).PreservesAt o (fun p : ℝ × S => B (p.2, p.1))
        ((0 : ℝ), q) := by
  obtain ⟨h1, h2, h3⟩ := (isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hf
  obtain ⟨B, hB, hi, hf', ho⟩ := exists_orientedBicollar o oS h1 h2 h3 (by simp)
    fun _ => BoundarylessManifold.isInteriorPoint
  exact ⟨B, funext hf', .of_continuous_injective_isOpenMap hB.contMDiff.continuous hi
    hB.isLocalHomeomorph.isOpenMap, hB, ho⟩

/-- **Every closed oriented surface** in a closed oriented 3-manifold is the fibre over a regular
value of a map to the circle. -/
theorem exists_isParametrisation (o : Manifold.Orientation (𝓡 3) M)
    (oS : Manifold.Orientation (𝓡 2) S) {f : S → M} (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ R : FibreSurface (𝓡 3) M, R.IsParametrisation o oS f := by
  obtain ⟨B, rfl, hBe, hB, ho⟩ := exists_collar o oS hf
  obtain ⟨θ, hθ, hc, hr, -⟩ := exists_isDual hBe hB one_pos
  exact ⟨ofMap hc.contMDiff hc.norm_eq_one hr,
    (isParametrisation_iff_isDual hB.contMDiff hf ho _).2 hθ⟩

/-- **The map to the circle** of a closed oriented surface is unique up to homotopy. -/
theorem IsParametrisation.sameClassOn {f : S → M} {R R' : FibreSurface (𝓡 3) M}
    (h : R.IsParametrisation o oS f) (h' : R'.IsParametrisation o oS f) :
    SameClassOn univ R.map R'.map := by
  obtain ⟨B, rfl, hBe, hB, ho⟩ := exists_collar o oS h.isSmoothEmbedding
  have key {R : FibreSurface (𝓡 3) M} (h : R.IsParametrisation o oS fun q => B (q, 0)) :=
    (isParametrisation_iff_isDual hB.contMDiff h.isSmoothEmbedding ho R).1 h
  exact (key h).sameClassOn hBe (key h')

end InstantonFloer.Admissible.FibreSurface

end
