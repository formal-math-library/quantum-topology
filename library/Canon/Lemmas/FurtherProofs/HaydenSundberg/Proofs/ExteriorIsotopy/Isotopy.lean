/-
Diffeomorphisms that are the identity near a knot and act trivially on its group.
-/
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Canon.Lemmas.FundamentalGroup.SolidTorusUnion
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ExteriorIsotopy.Centralizer
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ExteriorIsotopy.Rigid
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ExteriorIsotopy.TubeTwist
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NearKnot.Inner
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.ClosedPiece

/-!
# Diffeomorphisms with trivial action on the group of a knot, off the knot

A diffeomorphism that is the identity near a knot and acts trivially on its group, up to a path,
moves the loops at a base point on a tube as a loop on the boundary torus does by conjugation, since
the peripheral subgroup is its own centraliser.  After turns of the tube it acts trivially on the
group at this base point, and then it is isotopic to the identity relative to the tube.

## Main results

* `FurtherProofs.HaydenSundberg.exists_pairIsotopy_isIsotopicToIdRel`
-/

open scoped Manifold ContDiff Topology
open Set Metric Canon FundamentalGroup

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section Loops

variable {X : Type*} [TopologicalSpace X]

/-- A map that fixes the points of a path connected set and the classes of the loops at one of them
fixes the classes of the paths between them. -/
theorem fixesPathClasses_of_isPathConnected {A : Set X} {f : C(X, X)} (hA : IsPathConnected A)
    (hfA : ∀ x ∈ A, f x = x) {x₀ : X} (hx₀ : x₀ ∈ A)
    (h : ∀ a, mapOfEq f (hfA x₀ hx₀) a = a) : FixesPathClasses A f := by
  intro x hx y hy p
  refine ⟨hfA x hx, hfA y hy, ?_⟩
  obtain ⟨α, hα⟩ := hA.joinedIn x₀ hx₀ x hx
  obtain ⟨β, hβ⟩ := hA.joinedIn x₀ hx₀ y hy
  let p' : Path x y := (p.map f.continuous).cast (hfA x hx).symm (hfA y hy).symm
  have key := h (fromPath (.mk (α.trans (p.trans β.symm))))
  rw [mapOfEq_mk] at key
  have e : ((α.trans (p.trans β.symm)).map f.continuous).cast (hfA x₀ hx₀).symm
      (hfA x₀ hx₀).symm = α.trans (p'.trans β.symm) := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · exact hfA _ (hα _)
    · rfl
    · exact hfA _ (hβ _)
  have h1 : Path.Homotopic.Quotient.mk (α.trans (p'.trans β.symm)) =
      .mk (α.trans (p.trans β.symm)) := by
    rw [← e]
    exact key
  have h2 := congrArg (fun q => ((Path.Homotopic.Quotient.mk α).symm.trans q).trans (.mk β)) h1
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_trans_trans, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl] at h2
  exact Path.Homotopic.Quotient.eq.1 h2

/-- The change of base point along a path from the image of a point, when the image is read at an
equal point. -/
theorem mulEquivOfPath_map_eq {f : C(X, X)} {x y z : X} (hy : f x = y) (γ : Path (f x) z)
    (a : FundamentalGroup X x) : fundamentalGroupMulEquivOfPath γ (map f x a) =
      fundamentalGroupMulEquivOfPath (γ.cast hy.symm rfl) (mapOfEq f hy a) := by
  subst hy
  rw [mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- A map homotopic to the identity induces the change of base point along the track of a point. -/
theorem mapOfEq_eq_mulEquivOfPath {f : C(X, X)} (F : (ContinuousMap.id X).Homotopy f) {x y : X}
    (hy : f x = y) (γ : Path x y) (hγ : ∀ t, γ t = F (t, x)) (a : FundamentalGroup X x) :
    mapOfEq f hy a = fundamentalGroupMulEquivOfPath γ a := by
  subst hy
  obtain rfl : γ = F.evalAt x := Path.ext (funext hγ)
  rw [mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  refine (map_eq_mulEquivOfPath_of_homotopy F x a).trans (congrArg _ ?_)
  induction a using Path.Homotopic.Quotient.ind with | mk l => rfl

end Loops

/-- **Off the knot.**  A diffeomorphism of the 3-sphere that is the identity near a knot and induces
the identity of its group, up to a path, is isotopic to the identity relative to a neighbourhood of
the knot, after the end of a smooth isotopy that keeps the knot. -/
theorem exists_pairIsotopy_isIsotopicToIdRel {K : Knot.Link (𝓡 3) S3 1}
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg : ∀ᶠ y in 𝓝ˢ K.carrier, g y = y)
    {h : C(K.complement, K.complement)} (hh : ∀ y, (h y : S3) = g y) {x : K.complement}
    (hx : IsRealizedBy (MonoidHom.id (FundamentalGroup K.complement x)) h) :
    ∃ χ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, IsPairIsotopy K.carrier χ ∧
      ∃ N ∈ 𝓝ˢ K.carrier, IsIsotopicToIdRel N (g.trans (χ 1).symm).toHomeomorph := by
  have := K.pathConnectedSpace_complement_knot
  obtain ⟨U, hU, hKU, hUg⟩ := mem_nhdsSet_iff_exists.1 hg
  obtain ⟨T, hTU⟩ := Knot.Tube.exists_closedTube_subset_sphere K hU hKU
  have hgT : ∀ y ∈ T.closedTube, g y = y := fun y hy => hUg (hTU hy)
  let b := T.basePoint 0
  have hb : h b = b := Subtype.ext ((hh b).trans
    (hgT _ (T.apply_mem_closedTube_iff.2 (by simp))))
  obtain ⟨γ, hγ⟩ := isRealizedBy_id_iff.1
    (isRealizedBy_id_of_path hx (PathConnectedSpace.somePath b x))
  let c : FundamentalGroup K.complement b := fromPath (.mk (γ.cast hb.symm rfl))
  have hc : ∀ a, MulAut.conj c (mapOfEq h hb a) = a := fun a => by
    rw [← fundamentalGroupMulEquivOfPath_loop, ← mulEquivOfPath_map_eq]
    exact hγ a
  have hloop : ∀ p q, mapOfEq h hb (fromPath (.mk (T.torusLoop 0 p q))) =
      fromPath (.mk (T.torusLoop 0 p q)) := fun p q => by
    refine (mapOfEq_mk _ _ _).trans (congrArg (fun r => fromPath (.mk r)) (Path.ext (funext fun s =>
      Subtype.ext ((hh _).trans (hgT _ (T.apply_mem_closedTube_iff.2 ?_))))))
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨p, q, hpq⟩ := exists_torusLoop_eq_of_commute T (c := c⁻¹) fun p q => by
    have := hc (fromPath (.mk (T.torusLoop 0 p q)))
    rw [hloop, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at this
    exact Commute.inv_left this
  obtain ⟨χ, hχ, hχX, hχT⟩ := exists_tubeTwist T 0 q p
  have hχT1 : ∀ y ∈ T.closedTube, χ 1 y = y := by
    rintro y hy
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
    obtain rfl := Subsingleton.elim i 0
    rw [mem_closedBall_zero_iff] at hw
    refine (hχT 1 t w hw).trans ?_
    rw [one_mul, one_mul, T.apply_add_int_mul,
      show (((p : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = p * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  -- the twist on the complement
  have hmem : ∀ (t : ℝ) (x : K.complement), χ t x ∈ K.complement := fun t x hx => by
    have hx' : χ t x ∈ χ t '' K.carrier := by
      rw [hχ.image_eq]
      exact hx
    obtain ⟨y, hy, hyx⟩ := hx'
    exact x.2 ((χ t).injective hyx ▸ hy)
  let F : C(unitInterval × K.complement, K.complement) :=
    ⟨fun p => ⟨χ p.1 p.2, hmem p.1 p.2⟩, (hχ.contMDiff.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let ψ : C(K.complement, K.complement) := ⟨fun x => F (1, x), F.continuous.comp (by fun_prop)⟩
  let H : (ContinuousMap.id K.complement).Homotopy ψ :=
    { toContinuousMap := F
      map_zero_left := fun x => Subtype.ext (hχ.zero x)
      map_one_left := fun x => rfl }
  have hψb : ψ b = b := Subtype.ext (hχT1 _ (T.apply_mem_closedTube_iff.2 (by simp)))
  have hψ : ∀ a, mapOfEq ψ hψb a = mapOfEq h hb a := fun a => by
    rw [mapOfEq_eq_mulEquivOfPath H hψb (T.torusLoop 0 p q) (fun s => Subtype.ext ?_) a,
      fundamentalGroupMulEquivOfPath_loop, ← hpq, map_inv, MulAut.inv_apply,
      MulEquiv.symm_apply_eq, hc]
    refine Eq.trans ?_ (hχT s 0 1 (by simp)).symm
    show T 0 (_, _) = _
    congr 2
    · ring
    · rw [mul_one]
      congr 1
      push_cast
      ring
  -- the exterior
  let e := g.trans (χ 1).symm
  have heT : ∀ y ∈ T.closedTube, e y = y := fun y hy =>
    (congrArg (χ 1).symm ((hgT y hy).trans (hχT1 y hy).symm)).trans ((χ 1).symm_apply_apply y)
  have hopen : T.openTube ⊆ T.closedTube := T.closedTube_eq ▸ subset_union_left
  have heX : ∀ y, y ∈ T.exterior ↔ e y ∈ T.exterior := fun y => by
    refine not_congr ⟨fun hy => (heT y (hopen hy)).symm ▸ hy, fun hy => ?_⟩
    rwa [← e.injective (heT _ (hopen hy))]
  let f : ↥T.exterior ≃ₜ ↥T.exterior := e.toHomeomorph.subtype heX
  refine ⟨χ, hχ, T.closedTube, ?_, ?_⟩
  · refine mem_nhdsSet_iff_exists.2 ⟨T.openTube, T.isOpen_openTube, fun y hy => ?_, hopen⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    rw [← T.core]
    exact T.apply_mem_openTube_iff.2 (by simp)
  have := T.pathConnectedSpace_exterior
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have hirr := T.isIrreducible_exterior_other
  have hbd' := TopManifold.boundary_eq_other_of_other hirr.1
  have hbd : ∀ y : T.exterior, y ∈ manifoldBoundary 3 ↥T.exterior ↔ (y : S3) ∈ T.closedTube :=
    fun y => by
      rw [← hbd', T.boundary_exterior, ← T.exterior_inter_closedTube]
      exact and_iff_right y.2
  let b' : T.exterior := ⟨T 0 (0, 1), T.apply_mem_exterior_iff.2 (by simp)⟩
  have hb' : b' ∈ manifoldBoundary 3 ↥T.exterior :=
    (hbd b').2 (T.apply_mem_closedTube_iff.2 (by simp))
  refine SmoothIsotopy.isIsotopicToIdRel_of_isClosed T.isClosed_exterior T.isClosed_closedTube
    T.exterior_union_closedTube (fun y hy => (hbd y).2 hy) (g := f) ?_ (fun _ => rfl) heT
  have hf : ∀ y ∈ manifoldBoundary 3 ↥T.exterior, f y = y := fun y hy =>
    Subtype.ext (heT y ((hbd y).1 hy))
  refine isIsotopicToIdRel_of_fixesPathClasses hirr T.isOrientableManifold_exterior ⟨b', hb'⟩
    (fixesPathClasses_of_isPathConnected ?_ hf hb' fun a => ?_)
  · have := T.isExterior_exterior.pathConnectedSpace_boundary
    exact hbd' ▸ isPathConnected_iff_pathConnectedSpace.2 this
  have hinj : Function.Injective (mapOfEq ψ hψb) := fun u v huv => by
    rw [hψ, hψ] at huv
    rw [← hc u, huv, hc]
  refine (T.map_exteriorInclusion_bijective b').1 (hinj ((?_ : _ = _).trans (hψ _).symm))
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath a)
  let l' : Path b' b' := (l.map f.continuous).cast (hf b' hb').symm (hf b' hb').symm
  refine (congrArg (fun u => mapOfEq ψ hψb (map T.exteriorInclusion b' u))
    (mapOfEq_mk _ (hf b' hb') l)).trans ?_
  refine (mapOfEq_mk ψ hψb (l'.map T.exteriorInclusion.continuous)).trans (Eq.trans
    (congrArg (fun r => fromPath (.mk r)) (Path.ext (funext fun s => Subtype.ext ?_)))
      (mapOfEq_mk h hb (l.map T.exteriorInclusion.continuous)).symm)
  exact ((χ 1).apply_symm_apply (g (l s))).trans (hh (T.exteriorInclusion (l s))).symm

end FurtherProofs.HaydenSundberg
