/-
Diffeomorphisms of the 3-sphere that keep a knot and induce the identity of its group.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.Realized
import Canon.Bridge.Proofs.Knot.ParallelPower
import Canon.Lemmas.Knot.Cable.Group
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NearKnot.HyperbolicGroup
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NearKnot.Straighten
import Canon.Lemmas.Topology.CircleClass

/-!
# Diffeomorphisms of a knot with trivial action on its group

A diffeomorphism of the 3-sphere that keeps a knot and reverses the sphere or the knot, but not
both, would make the meridian conjugate to its inverse, which the first homology forbids.  One that
reverses both gives an element of the group that commutes with the meridian and inverts the
longitude.  The group of a hyperbolic knot has no such element.  So a diffeomorphism with trivial
action on the group of a hyperbolic knot keeps both orientations, and it becomes the identity near
the knot after an isotopy that keeps the knot.

## Main results

* `FurtherProofs.HaydenSundberg.preserves_and_eq_of_isRealizedBy_id`: both orientations are kept.
* `FurtherProofs.HaydenSundberg.exists_pairIsotopy_of_isRealizedBy_id`: the isotopy.
* `FurtherProofs.HaydenSundberg.conj_parallelClass_ne_inv_of_isHyperbolic`: hyperbolic knots.
-/

open scoped Manifold ContDiff Topology
open Set Metric Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A diffeomorphism of the 3-sphere that keeps a knot moves its points along the knot, forwards
or backwards. -/
theorem exists_reparam_of_image_carrier_eq {K : Link (𝓡 3) S3 1} {f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hf : f '' K.carrier = K.carrier) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
      ((∀ t, f (K 0 t) = K 0 (φ t)) ∨ ∀ t, f (K 0 t) = K 0 (-φ t)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set γ := fun (L : Link (𝓡 3) S3 1) (t : ℝ) => (L 0 t : EuclideanSpace ℝ (Fin 4))
  have hsm : ∀ L, ContDiff ℝ ∞ (γ L) := fun L => L.contDiff_coe_sphere 0
  have hper : ∀ L, Function.Periodic (γ L) (2 * Real.pi) := fun L t =>
    congrArg Subtype.val (L.periodic 0 t)
  have hne : ∀ L t, deriv (γ L) t ≠ 0 := fun L t =>
    Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((L.contMDiff 0).mdifferentiable (by simp) t) (L.mfderiv_ne_zero 0 t)
  have hinj : ∀ (L : Link (𝓡 3) S3 1) s t, γ L s = γ L t → ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun L s t he => (L.injective (Subtype.ext he)).2
  have hr : ∀ L : Link (𝓡 3) S3 1, L.carrier = K.carrier →
      range (γ (K.mapDiffeo f)) ⊆ range (γ L) := by
    rintro L hL x ⟨t, rfl⟩
    have h : f (K 0 t) ∈ L.carrier := by
      rw [hL, ← hf]
      exact mem_image_of_mem _ (K.apply_mem_carrier 0 t)
    obtain ⟨i, s, hs⟩ := Link.mem_carrier.1 h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨s, congrArg Subtype.val hs⟩
  obtain ⟨τ, c, hval, hc, hd⟩ := Link.exists_ne_zero_smul_deriv_of_range_subset (hsm K) (hper K)
    (hne K) (hinj K) (hsm (K.mapDiffeo f)) (hr K rfl) (hne (K.mapDiffeo f) 0)
  have key : ∀ L : Link (𝓡 3) S3 1, L.carrier = K.carrier → (∃ s t, γ (K.mapDiffeo f) s = γ L t ∧
      ∃ c : ℝ, 0 < c ∧ deriv (γ (K.mapDiffeo f)) s = c • deriv (γ L) t) →
      ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
        (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
        ∀ t, f (K 0 t) = L 0 (φ t) := fun L hL h => by
    obtain ⟨φ, h1, h2, h3, h4⟩ := Link.exists_reparam_of_range_subset (hsm L) (hper L) (hne L)
      (hinj L) (hsm (K.mapDiffeo f)) (hper _) (hne _) (hinj _) (hr L hL) h
    exact ⟨φ, h1, h2, h3, fun t => Subtype.ext (h4 t)⟩
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨φ, h1, h2, h3, h4⟩ := key K.reverse K.carrier_reverse ⟨0, -τ, by
      simpa [γ] using hval, -c, by linarith, by
      rw [hd, show γ K.reverse = fun t => γ K (-t) from rfl, deriv_comp_neg, neg_neg, smul_neg,
        neg_smul, neg_neg]⟩
    exact ⟨φ, h1, h2, h3, .inr h4⟩
  · obtain ⟨φ, h1, h2, h3, h4⟩ := key K rfl ⟨0, τ, hval, c, hpos, hd⟩
    exact ⟨φ, h1, h2, h3, .inl h4⟩

/-- A diffeomorphism of the 3-sphere that keeps a knot fixes it pointwise or turns it round, after
the end of an isotopy that keeps the knot. -/
theorem exists_pairIsotopy_trans_eq {K : Link (𝓡 3) S3 1} {f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hf : f '' K.carrier = K.carrier) :
    ∃ Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, IsPairIsotopy K.carrier Ψ ∧
      ((∀ t, f (Ψ 1 (K 0 t)) = K 0 t) ∨ ∀ t, f (Ψ 1 (K 0 t)) = K 0 (-t)) := by
  obtain ⟨φ, hφ, hpos, hper, hφK⟩ := exists_reparam_of_image_carrier_eq hf
  have hΓ := isKeepingFamily_slide hφ hpos hper
  obtain ⟨A⟩ := Tube.nonempty_sphere K
  obtain ⟨Ψ, hΨ, hΨ1⟩ := exists_isotopy_keeping A fun _ => hΓ
  have hΨK : ∀ t, Ψ 1 (K 0 t) = K 0 (φ t) := fun t => by
    have h := hΨ1 0 (t, 0) (by simp)
    simpa [A.core] using h
  have hsurj : Function.Surjective φ := fun t => by
    obtain ⟨s, hs⟩ := hΓ.exists_core_eq 1 t
    exact ⟨s, by simpa using congrArg Prod.fst hs⟩
  have hfΨ : ∀ s, f ((Ψ 1).symm (K 0 (φ s))) = f (K 0 s) := fun s => by
    rw [← hΨK, (Ψ 1).symm_apply_apply]
  exact ⟨_, hΨ.symm, hφK.imp (fun H => hsurj.forall.2 fun s => (hfΨ s).trans (H s))
    fun H => hsurj.forall.2 fun s => (hfΨ s).trans (H s)⟩

section BasePoint

open FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x y : X} {h h' : C(X, X)}

/-- A map induces the identity of the fundamental group up to a path when the change of base point
along the path undoes it. -/
theorem isRealizedBy_id_iff : IsRealizedBy (MonoidHom.id (FundamentalGroup X x)) h ↔
    ∃ γ : Path (h x) x, ∀ a, fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map h x a) = a := by
  have key : ∀ (γ : Path (h x) x) (α : Path x x), fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.map h x (fromPath (Path.Homotopic.Quotient.mk α))) =
      fromPath (Path.Homotopic.Quotient.mk ((γ.symm.trans (α.map h.continuous)).trans γ)) :=
    fun γ α => by
      rw [fundamentalGroupMulEquivOfPath_apply, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
      rfl
  refine exists_congr fun γ => ⟨fun H a => ?_, fun H α => ?_⟩
  · obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath a)
    exact (key γ α).trans (H α).symm
  · exact (H _).symm.trans (key γ α)

/-- If a map induces the identity of the fundamental group at one point, up to a path, then so it
does at every point of the path component. -/
theorem isRealizedBy_id_of_path (hx : IsRealizedBy (MonoidHom.id (FundamentalGroup X x)) h)
    (r : Path y x) : IsRealizedBy (MonoidHom.id (FundamentalGroup X y)) h := by
  obtain ⟨γ, hγ⟩ := isRealizedBy_id_iff.1 hx
  refine isRealizedBy_id_iff.2 ⟨(r.map h.continuous).trans (γ.trans r.symm), fun a => ?_⟩
  rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_trans,
    ← map_fundamentalGroupMulEquivOfPath, hγ, fundamentalGroupMulEquivOfPath_symm_apply]

/-- A map that is homotopic to one which induces the identity up to a path does so too. -/
theorem isRealizedBy_id_of_homotopic (hx : IsRealizedBy (MonoidHom.id (FundamentalGroup X x)) h)
    (H : h.Homotopic h') : IsRealizedBy (MonoidHom.id (FundamentalGroup X x)) h' := by
  obtain ⟨F⟩ := H
  obtain ⟨γ, hγ⟩ := isRealizedBy_id_iff.1 hx
  refine isRealizedBy_id_iff.2 ⟨(F.evalAt x).symm.trans γ, fun a => ?_⟩
  rw [fundamentalGroupMulEquivOfPath_trans, map_eq_mulEquivOfPath_of_homotopy F,
    fundamentalGroupMulEquivOfPath_symm_apply, hγ]

end BasePoint

open FundamentalGroup in
/-- **A tube and its image.**  Let `T` and `B` be zero-framed tubes of a knot of the 3-sphere with
the same orientation, and `h` a map of the complement that induces the identity of the group up to
a path.  If `h` carries the loops `p` and `q` to the meridian and the parallel of `B`, then one
element of the group conjugates the meridian and the parallel of `T` to `p` and `q`. -/
theorem exists_conj_eq_of_tubes {K : Link (𝓡 3) S3 1} {T B : Tube K}
    {o : Manifold.Orientation (𝓡 3) S3} (hT : T.PreservesOrientation o)
    (hB : B.PreservesOrientation o) (hT0 : T.IsZeroFramed) (hB0 : B.IsZeroFramed)
    {h : C(K.complement, K.complement)} {x : K.complement}
    (hh : IsRealizedBy (MonoidHom.id (FundamentalGroup K.complement x)) h)
    (p q : Path (T.basePoint 0) (T.basePoint 0))
    (hp : ∀ s, (h (p s) : S3) = B 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hq : ∀ s, (h (q s) : S3) = B 0 (2 * Real.pi * s, 1)) :
    ∃ c : FundamentalGroup K.complement (T.basePoint 0),
      MulAut.conj c (T.meridianClass 0) = fromPath (Path.Homotopic.Quotient.mk p) ∧
      MulAut.conj c (T.parallelClass 0) = fromPath (Path.Homotopic.Quotient.mk q) := by
  have := K.pathConnectedSpace_complement_knot
  obtain ⟨γ, hγ⟩ := isRealizedBy_id_iff.1
    (isRealizedBy_id_of_path hh (PathConnectedSpace.somePath (T.basePoint 0) x))
  obtain ⟨δ, h1, h2⟩ := B.exists_path_meridian_parallel_of_isZeroFramed T hB hT hB0 hT0 0
    (p.map h.continuous) (q.map h.continuous) (T.torusLoop 0 1 0) (T.torusLoop 0 0 1) hp hq
    (T.coe_torusLoop_meridian 0) (T.coe_torusLoop_parallel 0)
  refine ⟨fromPath (Path.Homotopic.Quotient.mk (δ.trans γ)), ?_, ?_⟩
  · rw [← fundamentalGroupMulEquivOfPath_loop, fundamentalGroupMulEquivOfPath_trans]
    exact (congrArg _ h1).trans (hγ (fromPath (Path.Homotopic.Quotient.mk p)))
  · rw [← fundamentalGroupMulEquivOfPath_loop, fundamentalGroupMulEquivOfPath_trans]
    exact (congrArg _ h2).trans (hγ (fromPath (Path.Homotopic.Quotient.mk q)))

/-- A meridian of a knot of the 3-sphere is not conjugate to its inverse. -/
theorem conj_meridianClass_ne_inv {K : Link (𝓡 3) S3 1} {T : Tube K} (hT : T.IsZeroFramed)
    (c : FundamentalGroup K.complement (T.basePoint 0)) :
    MulAut.conj c (T.meridianClass 0) ≠ (T.meridianClass 0)⁻¹ := fun h => by
  obtain ⟨χ, -, -, hχ, -⟩ := hT.exists_monoidHom_meridianClass
  have h1 := congrArg χ h
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, hχ] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simp at h2

open FundamentalGroup in
/-- **Diffeomorphisms with trivial action on the group of a knot.**  Let `g` be a diffeomorphism of
the 3-sphere that fixes a knot pointwise or turns it round at one of its points, and that induces
the identity of the group of the knot up to a path.  If no element of the group commutes with a
meridian and inverts the longitude, then `g` preserves the orientation and fixes the knot. -/
theorem preserves_and_eq_of_isRealizedBy_id {K : Link (𝓡 3) S3 1}
    (hK : ∀ T : Tube K, T.IsZeroFramed → ∀ c,
      MulAut.conj c (T.meridianClass 0) = T.meridianClass 0 →
      MulAut.conj c (T.parallelClass 0) ≠ (T.parallelClass 0)⁻¹)
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg : (∀ t, g (K 0 t) = K 0 t) ∨ ∀ t, g (K 0 t) = K 0 (-t))
    {h : C(K.complement, K.complement)} (hh : ∀ x, (h x : S3) = g x) {x : K.complement}
    (hx : IsRealizedBy (MonoidHom.id (FundamentalGroup K.complement x)) h) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
      ∀ t, g (K 0 t) = K 0 t := by
  obtain ⟨T, hT0, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (subset_univ _)
  set o := Manifold.sphereOrientation 3
  have hTc : o.Reverses o g → (T.conj.mapDiffeo g).PreservesOrientation o := fun h' =>
    Tube.PreservesOrientation.mapDiffeo (o := -o) (fun i => Tube.conj_preserves_neg (hT i))
      (by simpa only [Manifold.Orientation.neg_neg] using
        Manifold.Orientation.preserves_neg_neg_iff.2 (h' : o.Preserves (-o) g))
  have hm : ∀ s, ((T.torusLoop 0 1 0).symm s : S3) =
      T 0 (0, (starRingEnd ℂ) (Complex.exp (2 * Real.pi * s * Complex.I))) := fun s =>
    (T.coe_torusLoop_one_zero 0 (unitInterval.symm s)).trans
      (by simpa using congrArg (fun w => T 0 (0, w)) (Link.conj_exp_meridian s).symm)
  have hl : ∀ s, ((T.torusLoop 0 0 1).symm s : S3) = T 0 (-(2 * Real.pi * s), 1) := fun s => by
    rw [← T.periodic 0 (-(2 * Real.pi * s))]
    refine (T.coe_torusLoop_zero_one 0 (unitInterval.symm s)).trans ?_
    rw [unitInterval.coe_symm_eq]
    congr 2
    ring
  rcases Link.preserves_or_reverses_sphereOrientation g with ho | ho
  · refine ⟨ho, hg.resolve_right fun hg' => ?_⟩
    let B : Tube K := (T.mapDiffeo g).rev.copy K fun i t => by
      obtain rfl := Subsingleton.elim i 0
      exact (neg_neg t ▸ (hg' (-t)).symm :)
    obtain ⟨c, h1, -⟩ := exists_conj_eq_of_tubes (T := T) (B := B) hT
      (fun i => Tube.rev_preserves (hT.mapDiffeo ho i)) hT0
      ((Tube.isZeroFramed_copy_iff _ _ _).2 ((Tube.isZeroFramed_rev_iff _).2
        ((T.isZeroFramed_mapDiffeo_iff g).2 hT0))) hx
      (T.torusLoop 0 1 0).symm (T.torusLoop 0 0 1).symm
      (fun s => (hh _).trans ((congrArg g (hm s)).trans (by
        show _ = g (T 0 (-0, _))
        rw [neg_zero]
        rfl)))
      fun s => (hh _).trans ((congrArg g (hl s)).trans (by
        show _ = g (T 0 (_, (starRingEnd ℂ) 1))
        rw [map_one]
        rfl))
    exact (conj_meridianClass_ne_inv hT0 c h1).elim
  have hTc0 : (T.conj.mapDiffeo g).IsZeroFramed :=
    (Tube.isZeroFramed_mapDiffeo_iff _ g).2 ((Tube.isZeroFramed_conj_iff T).2 hT0)
  rcases hg with hg' | hg'
  · let B : Tube K := (T.conj.mapDiffeo g).copy K fun i t => by
      obtain rfl := Subsingleton.elim i 0
      exact (hg' t).symm
    obtain ⟨c, h1, -⟩ := exists_conj_eq_of_tubes (T := T) (B := B) hT (hTc ho) hT0
      ((Tube.isZeroFramed_copy_iff _ _ _).2 hTc0) hx (T.torusLoop 0 1 0).symm (T.torusLoop 0 0 1)
      (fun s => (hh _).trans (congrArg g (hm s)))
      fun s => (hh _).trans ((congrArg g (T.coe_torusLoop_zero_one 0 s)).trans (by
        show _ = g (T 0 (_, (starRingEnd ℂ) 1))
        rw [map_one]
        rfl))
    exact (conj_meridianClass_ne_inv hT0 c h1).elim
  · let B : Tube K := (T.conj.mapDiffeo g).rev.copy K fun i t => by
      obtain rfl := Subsingleton.elim i 0
      exact (neg_neg t ▸ (hg' (-t)).symm :)
    obtain ⟨c, h1, h2⟩ := exists_conj_eq_of_tubes (T := T) (B := B) hT
      (fun i => Tube.rev_preserves (hTc ho i)) hT0
      ((Tube.isZeroFramed_copy_iff _ _ _).2 ((Tube.isZeroFramed_rev_iff _).2 hTc0)) hx
      (T.torusLoop 0 1 0) (T.torusLoop 0 0 1).symm
      (fun s => (hh _).trans ((congrArg g (T.coe_torusLoop_one_zero 0 s)).trans (by
        show _ = g (T 0 (-0, (starRingEnd ℂ) ((starRingEnd ℂ) _)))
        rw [neg_zero, Complex.conj_conj])))
      fun s => (hh _).trans ((congrArg g (hl s)).trans (by
        show _ = g (T 0 (_, (starRingEnd ℂ) ((starRingEnd ℂ) 1)))
        rw [map_one, map_one]
        rfl))
    exact (hK T hT0 c h1 h2).elim

/-- The end of an isotopy of a pair, off the subset, is homotopic to the identity. -/
theorem IsPairIsotopy.exists_homotopic_id {K : Link (𝓡 3) S3 1} {Φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hΦ : IsPairIsotopy K.carrier Φ) :
    ∃ ψ : C(K.complement, K.complement), (∀ x, (ψ x : S3) = Φ 1 x) ∧
      (ContinuousMap.id K.complement).Homotopic ψ := by
  have hmem : ∀ (t : ℝ) (x : K.complement), Φ t x ∈ K.complement := fun t x hx => by
    have hx' : Φ t x ∈ Φ t '' K.carrier := by
      rw [hΦ.image_eq]
      exact hx
    obtain ⟨y, hy, hyx⟩ := hx'
    exact x.2 ((Φ t).injective hyx ▸ hy)
  let F : C(unitInterval × K.complement, K.complement) :=
    ⟨fun p => ⟨Φ p.1 p.2, hmem p.1 p.2⟩, (hΦ.contMDiff.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  exact ⟨⟨fun x => F (1, x), F.continuous.comp (by fun_prop)⟩, fun x => rfl,
    ⟨{ toContinuousMap := F
       map_zero_left := fun x => Subtype.ext (hΦ.zero x)
       map_one_left := fun x => rfl }⟩⟩

open FundamentalGroup in
/-- **A diffeomorphism with trivial action on the group of a knot, near the knot.**  Let `f` be a
diffeomorphism of the 3-sphere that keeps a knot and induces the identity of its group up to a
path.  If no element of the group commutes with a meridian and inverts the longitude, then `f` is
the end of a smooth isotopy that keeps the knot, after a diffeomorphism `g` that is the identity
near the knot and induces the identity of its group up to a path. -/
theorem exists_pairIsotopy_of_isRealizedBy_id {K : Link (𝓡 3) S3 1}
    (hK : ∀ T : Tube K, T.IsZeroFramed → ∀ c,
      MulAut.conj c (T.meridianClass 0) = T.meridianClass 0 →
      MulAut.conj c (T.parallelClass 0) ≠ (T.parallelClass 0)⁻¹)
    {f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hf : f '' K.carrier = K.carrier)
    {h : C(K.complement, K.complement)} (hh : ∀ x, (h x : S3) = f x) {x : K.complement}
    (hx : IsRealizedBy (MonoidHom.id (FundamentalGroup K.complement x)) h) :
    ∃ (Φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
      (h' : C(K.complement, K.complement)), IsPairIsotopy K.carrier Φ ∧ (∀ y, Φ 1 (g y) = f y) ∧
      (∀ᶠ y in 𝓝ˢ K.carrier, g y = y) ∧ (∀ y, (h' y : S3) = g y) ∧
      IsRealizedBy (MonoidHom.id (FundamentalGroup K.complement x)) h' := by
  obtain ⟨Ψ, hΨ, hΨK⟩ := exists_pairIsotopy_trans_eq hf
  obtain ⟨ψ, hψ, hψ1⟩ := hΨ.exists_homotopic_id
  obtain ⟨ho, hK1⟩ := preserves_and_eq_of_isRealizedBy_id hK (g := (Ψ 1).trans f) hΨK
    (h := h.comp ψ) (fun y => (hh _).trans (congrArg f (hψ y)))
    (isRealizedBy_id_of_homotopic hx ((ContinuousMap.Homotopic.refl h).comp hψ1))
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_pairIsotopy_eq_near K ((Ψ 1).trans f) ho (φ := fun _ => id)
    (fun _ => contDiff_id) (fun _ _ => by simp) (fun _ _ => rfl) fun i t => by
      obtain rfl := Subsingleton.elim i 0
      exact hK1 t
  obtain ⟨χ, hχ, hχ1⟩ := (hΨ.symm.trans hΦ).symm.exists_homotopic_id
  refine ⟨_, f.trans ((Ψ 1).symm.trans (Φ 1)).symm, χ.comp h, hΨ.symm.trans hΦ,
    fun y => ((Ψ 1).symm.trans (Φ 1)).apply_symm_apply _, ?_,
    fun y => (hχ _).trans (congrArg ((Ψ 1).symm.trans (Φ 1)).symm (hh y)),
    isRealizedBy_id_of_homotopic hx (hχ1.comp (ContinuousMap.Homotopic.refl h))⟩
  filter_upwards [((Ψ 1).symm.continuous.tendsto_nhdsSet fun y hy =>
    hΨ.symm.image_eq 1 ▸ mem_image_of_mem _ hy).eventually hΦ1] with y hy
  refine ((Ψ 1).symm.trans (Φ 1)).toEquiv.symm_apply_eq.2 ?_
  exact (hy.trans (congrArg f ((Ψ 1).apply_symm_apply y))).symm

open FundamentalGroup in
/-- In the group of a hyperbolic knot no element commutes with a meridian and inverts the
longitude: it would commute with the longitude, which has infinite order. -/
theorem conj_parallelClass_ne_inv_of_isHyperbolic {K : Link (𝓡 3) S3 1} (hK : K.IsHyperbolic)
    {T : Tube K} (hT : T.IsZeroFramed) {c : FundamentalGroup K.complement (T.basePoint 0)}
    (hc : MulAut.conj c (T.meridianClass 0) = T.meridianClass 0) :
    MulAut.conj c (T.parallelClass 0) ≠ (T.parallelClass 0)⁻¹ := fun hc' => by
  have hμ : T.meridianClass 0 ≠ 1 := fun h => by
    obtain ⟨χ, -, -, hχ, -⟩ := hT.exists_monoidHom_meridianClass
    rw [h, map_one] at hχ
    exact absurd (congrArg Multiplicative.toAdd hχ) (by simp)
  have h1 : Commute c (T.parallelClass 0) := commute_of_isHyperbolic hK hμ
    (mul_inv_eq_iff_eq_mul.1 hc).symm (T.torus_commute 0 (T.torusLoop 0) (fun _ _ _ => rfl) 1 0 0 1)
  have h2 : T.parallelClass 0 ^ (2 : ℤ) = 1 := by
    rw [MulAut.conj_apply, h1.eq, mul_inv_cancel_right] at hc'
    rw [zpow_two]
    nth_rw 1 [hc']
    exact inv_mul_cancel _
  obtain ⟨e, -⟩ := (T.isotopicB_unknot_toSphere_of_parallelClass_zpow_eq_one two_ne_zero
    h2).exists_homeomorph_isPeripheralPair
  have hcomm : ∀ (x : K.complement) (g h : FundamentalGroup K.complement x), Commute g h :=
    e.surjective.forall.2 fun u g h => by
      have : IsCyclic (FundamentalGroup unknot.toSphere.complement u) :=
        isCyclic_fundamentalGroup_compl_unknot_toSphere u
      obtain ⟨a, ha⟩ := isCyclic_of_surjective _ (FundamentalGroup.map_homeomorph_bijective e u).2
      obtain ⟨i, hi⟩ := ha g
      obtain ⟨j, hj⟩ := ha h
      rw [← hi, ← hj]
      exact Commute.zpow_zpow_self a i j
  exact hμ (eq_one_of_isHyperbolic hK fun g => hcomm _ g _)

end FurtherProofs.HaydenSundberg
