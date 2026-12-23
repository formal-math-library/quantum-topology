/-
The group of a link in a closed 3-manifold, read on a closed braid.
-/
import Canon.Bridge.Proofs.Lescop.KnotPresentation
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureGroup
import Canon.Lemmas.Knot.MeridianConj
import Canon.Lemmas.FurtherTheorems.Torres.GeneralPosition
import Canon.Lemmas.FurtherTheorems.Torres.Proofs.SurgeryGroup

/-!
# The group of a link in a closed 3-manifold

Let `L` be a link in a closed connected oriented 3-manifold.  The manifold is surgery on a framed
link of the sphere, and after an isotopy `L` lies off the new solid tori, so the pair is a surgery
along some components of a link of the sphere.  Read on a closed braid with the framings as
writhes, the group of `L` is presented by the Artin relators and the loop words of the components
of the surgery.

## Main results

* `FurtherTheorems.Torres.exists_joint_surgeryMap`: the joint link of the sphere.
* `FurtherTheorems.Torres.exists_closurePresentation`: the presentation.
-/

open Set FundamentalGroup
open scoped Manifold ContDiff
open Knot Metric

noncomputable section

namespace FurtherTheorems.Torres

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {m : ℕ}
  {L : Link (𝓡 3) M.carrier m} {T : Tube L}

/-- **A link in a closed manifold comes from a link of the sphere.**  A surgery map of the sphere
along the first components of a link carries thin tubes of the other components to thin tubes of
the given link. -/
theorem exists_joint_surgeryMap (hT : T.PreservesOrientation M.orientation) :
    ∃ (k : ℕ) (J : Link (𝓡 3) S3 (k + m)) (A : Tube J) (g : S3 → M.carrier) (T' : Tube L),
      A.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      T'.PreservesOrientation M.orientation ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (A.sublink (Fin.castAddEmb m))
        (fun _ => 0) (fun _ => 1) M.orientation g ∧
      ∀ i x, T' i x = g (A (Fin.natAdd k i) x) := by
  obtain ⟨k, K, T₀, g₀, hg₀⟩ := Lescop.exists_isSurgeryMap_sphere M
  -- the cores of the new solid tori are moved off the link
  obtain ⟨-, hT₀, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := id hg₀
  obtain ⟨D, W, hW⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hrange := Manifold3.SurgeryData.range_eq_complement he.isInducing
    (fun i => (hhs i).continuous) hcov hglue (K := D) fun i t => by rw [← W.core, hW]
  obtain ⟨Ψ, hΨ, hoff⟩ := exists_diffeomorph_mem_complement T D M.orientation
  have hg := hg₀.comp_diffeomorph Ψ hΨ
  obtain ⟨J, A, R, ρ, hA, hR, hρ, hA₁, hA₂⟩ := exists_joint_tube hg hT fun i t => by
    have hx : Ψ.symm (L i t) ∈ D.complement := by
      rw [Link.mem_complement]
      intro j s e
      refine (Link.mem_complement L _).1 (hoff j s) i t ?_
      rw [e, Ψ.apply_symm_apply]
    rw [← SetLike.mem_coe, ← hrange] at hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, y.2, ?_⟩
    show Ψ (g₀ y) = _
    rw [show g₀ y = Ψ.symm (L i t) from hy, Ψ.apply_symm_apply]
  obtain ⟨T₀', -, hT₀'⟩ := T₀.exists_univBall hT₀ hR
  obtain ⟨T', hT', hT'e⟩ := T.exists_univBall hT hρ
  exact ⟨k, J, A, _, T', hA, hT', (hg.of_univBall hR hT₀').of_equiv (A.sublink (Fin.castAddEmb m))
    (Equiv.refl _) fun i x => (hA₁ i x).trans (hT₀' i x).symm,
    fun i x => (hT'e i x).trans (hA₂ i x).2.symm⟩

/-- Killing a free loop does not depend on the base point. -/
theorem killsLoop_comp_mulEquivOfPath_iff {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    {G : Type*} [Group G] (φ : FundamentalGroup X y →* G) (γ : C(Circle, X)) :
    KillsLoop (φ.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) γ ↔ KillsLoop φ γ := by
  refine ⟨fun h c hc => ?_, fun h c hc => h _ ((representsLoop_mulEquivOfPath_iff p).2 hc)⟩
  obtain ⟨c, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective c
  exact h c ((representsLoop_mulEquivOfPath_iff p).1 hc)

/-- **The group of a link, read on a closed braid.**  The group of a link in a closed connected
oriented 3-manifold is presented by the Artin relators of a braid word and the loop words of some
slots `f i`, which lie in different cycles.  The other cycles are those of slots `e c`, one for
each component: the inverses of their generators are meridians, and a homomorphism kills the
parallel of a component exactly when it kills the loop word of its slot. -/
theorem exists_closurePresentation (hm : 0 < m) (hT : T.PreservesOrientation M.orientation)
    (b : L.complement) :
    ∃ (N k : ℕ) (w : List (Fin (N + 1 - 1) × Bool)) (f : Fin k → Fin (N + 1))
      (e : Fin m → Fin (N + 1)) (π : FreeGroup (Fin (N + 1)) →* FundamentalGroup L.complement b)
      (T' : Tube L), T'.PreservesOrientation M.orientation ∧
      (∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i') ∧
      (∀ c c', (Braid.strandPerm w).SameCycle (e c) (e c') → c = c') ∧
      (∀ i c, ¬ (Braid.strandPerm w).SameCycle (f i) (e c)) ∧ Function.Surjective π ∧
      π.ker = Subgroup.normalClosure
        (range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))) ∧
      (∀ c, RepresentsLoop (π (FreeGroup.of (e c)))⁻¹ (meridianCurve T' c)) ∧
      ∀ c {G : Type} [Group G] (φ : FundamentalGroup L.complement b →* G),
        KillsLoop φ (parallelCurve T' c) ↔ φ (π (Dichromatic.loopWord w (e c))) = 1 := by
  obtain ⟨k, J, A, g, T', hA, hT', hg, hgT⟩ := exists_joint_surgeryMap hT
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace M.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  have : PathConnectedSpace J.complement := J.pathConnectedSpace_complement_sphere
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  obtain ⟨F, hF, hFg⟩ := exists_map_complement hg hT' hgT
  -- the closed braid
  let K : IntFramedLink (𝓡 3) S3 (k + m) := ⟨J, fun i => (A.corePair i).sphereLinkingNumber 0 1⟩
  obtain ⟨N', w, cmp, hcmp⟩ := K.exists_isFramedClosure
  let b₀ : J.complement := Classical.arbitrary _
  obtain ⟨E, hmer, hpar⟩ := hcmp.exists_mulEquiv_peripheral A (fun _ => rfl) b₀
  obtain ⟨f₀, L₀, hf₀, -, hcmp', -⟩ := id hcmp
  obtain ⟨N, rfl⟩ : ∃ N, N' = N + 1 := ⟨N' - 1, by have := (f₀ ⟨0, by omega⟩).pos; omega⟩
  have hinj : ∀ i i', (Braid.strandPerm w).SameCycle (f₀ i) (f₀ i') → i = i' := fun i i' h =>
    (hf₀.1 (f₀ i')).unique h (Equiv.Perm.SameCycle.refl _ _)
  -- the two projections
  let p : Path (F b₀) b := PathConnectedSpace.somePath _ _
  let ρ : FundamentalGroup J.complement b₀ →* FundamentalGroup L.complement b :=
    (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (FundamentalGroup.map F b₀)
  have hρ : Function.Surjective ρ := (fundamentalGroupMulEquivOfPath p).surjective.comp (hFg b₀).1
  have hρker : ρ.ker = (FundamentalGroup.map F b₀).ker := by
    ext c
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact map_eq_one_iff _ (fundamentalGroupMulEquivOfPath p).injective
  let j : FreeGroup (Fin (N + 1)) →* FundamentalGroup J.complement b₀ :=
    E.toMonoidHom.comp (PresentedGroup.mk (range (Braid.artinRelator w)))
  let q : ∀ i, Path (A.basePoint i) b₀ := fun i => PathConnectedSpace.somePath _ _
  have hpar' : ∀ i {G : Type} [Group G] (Ψ : FundamentalGroup J.complement b₀ →* G),
      KillsLoop Ψ (parallelCurve A i) ↔ Ψ (j (Dichromatic.loopWord w (f₀ i))) = 1 := fun i G _ Ψ =>
    hpar i (parallelCurve A i) (coe_parallelCurve_exp A i) (f₀ i) (hcmp' i) G Ψ
  set r := Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f₀ (Fin.castAdd m i))
  have hker : (ρ.comp j).ker = Subgroup.normalClosure (range r) := by
    refine le_antisymm (fun z hz => ?_) (Subgroup.normalClosure_le_normal ?_)
    · let Q := QuotientGroup.mk' (Subgroup.normalClosure (range r))
      let Ψ₀ : PresentedGroup (range (Braid.artinRelator w)) →*
          FreeGroup (Fin (N + 1)) ⧸ Subgroup.normalClosure (range r) :=
        PresentedGroup.toGroup (f := fun p => Q (FreeGroup.of p)) (by
          rintro _ ⟨p, rfl⟩
          rw [← show Q = FreeGroup.lift (fun p => Q (FreeGroup.of p)) from
            FreeGroup.ext_hom _ _ fun p => by simp]
          exact (QuotientGroup.eq_one_iff _).2
            (Subgroup.subset_normalClosure ⟨Sum.inl p, rfl⟩))
      have hΨ : ∀ y, Ψ₀ (PresentedGroup.mk _ y) = Q y := fun y =>
        DFunLike.congr_fun (FreeGroup.ext_hom (Ψ₀.comp (PresentedGroup.mk _)) Q fun p => by
          show Ψ₀ (PresentedGroup.of p) = Q (FreeGroup.of p)
          exact PresentedGroup.toGroup.of _) y
      let Ψ := Ψ₀.comp E.symm.toMonoidHom
      have hΨj : ∀ y, Ψ (j y) = Q y := fun y => by
        show Ψ₀ (E.symm (E (PresentedGroup.mk _ y))) = Q y
        rw [E.symm_apply_apply, hΨ]
      have hle : ρ.ker ≤ Ψ.ker := by
        rw [hρker, (hFg b₀).2 fun i => q _]
        refine Subgroup.normalClosure_le_normal ?_
        rintro _ ⟨i, rfl⟩
        exact (hpar' (Fin.castAdd m i) Ψ).2 ((hΨj _).trans ((QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure ⟨Sum.inr i, rfl⟩))) _
            ((representsLoop_mulEquivOfPath_iff _).2 (representsLoop_parallelClass A _))
      exact (QuotientGroup.eq_one_iff _).1 ((hΨj z).symm.trans (hle hz))
    · rintro _ ⟨(p | i), rfl⟩
      · show ρ (E (PresentedGroup.mk _ (Braid.artinRelator w p))) = 1
        rw [(PresentedGroup.mk_eq_one_iff).2 (Subgroup.subset_normalClosure (mem_range_self p)),
          map_one, map_one]
      · refine (hpar' (Fin.castAdd m i) ρ).1 (KillsLoop.of_representsLoop
          ((representsLoop_mulEquivOfPath_iff (q _)).2 (representsLoop_parallelClass A _)) ?_)
        rw [← MonoidHom.mem_ker, hρker, (hFg b₀).2 fun i => q _]
        exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  refine ⟨N, k, w, fun i => f₀ (Fin.castAdd m i), fun c => f₀ (Fin.natAdd k c), ρ.comp j, T', hT',
    fun i i' h => Fin.castAdd_injective _ _ (hinj _ _ h),
    fun c c' h => Fin.natAdd_injective _ _ (hinj _ _ h), fun i c h => ?_,
    hρ.comp (Alexander.surjective_comp_presentedGroup_mk _ E), hker, fun c => ?_, fun c G _ φ => ?_⟩
  · have := congrArg Fin.val (hinj _ _ h)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · obtain ⟨A', hA', γ, hγ⟩ := hmer _ _ (hcmp' (Fin.natAdd k c))
    obtain ⟨u, hu⟩ := exists_conj_meridianClass hA' hA γ (q (Fin.natAdd k c))
    have h1 := ((representsLoop_mulEquivOfPath_iff (q (Fin.natAdd k c))).2
      (representsLoop_meridianClass A (Fin.natAdd k c))).conj u⁻¹
    rw [hu, hγ, inv_inv, mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
      mul_one] at h1
    have h2 := (representsLoop_mulEquivOfPath_iff p).2 (h1.map F)
    rw [show F.comp (meridianCurve A (Fin.natAdd k c)) = meridianCurve T' c from
      ContinuousMap.ext fun z => Subtype.ext ((hF _).trans (hgT c (0, z)).symm)] at h2
    rw [map_inv, map_inv] at h2
    exact h2
  · rw [show parallelCurve T' c = F.comp (parallelCurve A (Fin.natAdd k c)) from
      ContinuousMap.ext fun z => Subtype.ext
        ((hgT c _).trans (hF (parallelCurve A (Fin.natAdd k c) z)).symm),
      ← killsLoop_comp_mulEquivOfPath_iff p φ]
    exact Iff.trans ⟨KillsLoop.comp_map F, KillsLoop.of_comp_map F⟩
      (hpar' (Fin.natAdd k c) (φ.comp ρ))

end FurtherTheorems.Torres
