/-
A finitely generated kernel of the total linking homomorphism makes the exterior of a link
irreducible.
-/
import Canon.Lemmas.FundamentalGroup.BasePointCharacter
import Canon.Lemmas.Knot.CrowellMurasugi.MeridianGeneration
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold3.IrreducibleKernel

/-!
# The exterior of a link with finitely generated degree kernel

Let `L` be a link of `ℝ³` whose total linking homomorphism has a finitely generated kernel, and
`T` a tube of `L`.  The exterior of the tube in the 3-sphere is irreducible, since a sphere with
components on both sides would make the kernel infinitely generated
(`Knot.Tube.isIrreducible_exterior_of_fg_ker`), and the kernel is not of order two, since the
abelianised group is free abelian.  `Knot.Tube.exists_exteriorHom` carries the homomorphism over
to the exterior, with its values on the meridians.
-/

open scoped Manifold
open Set Metric Topology FundamentalGroup

noncomputable section

namespace Knot.Tube

section Sphere

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The exterior of a tube of a link of the 3-sphere is irreducible when a homomorphism of the
group of the link to the integers that is nontrivial on every meridian has a finitely generated
kernel. -/
theorem isIrreducible_exterior_of_fg_ker (T : Tube L) [PathConnectedSpace ↥L.complement]
    (x : ↥T.exterior) (ψ : FundamentalGroup ↥L.complement (T.exteriorInclusion x) →*
      Multiplicative ℤ) (hfg : ψ.ker.FG)
    (hmer : ∀ i (δ : Path (T.basePoint i) (T.exteriorInclusion x)),
      ψ (fundamentalGroupMulEquivOfPath δ (T.meridianClass i)) ≠ 1) :
    Manifold3.IsIrreducible ↥T.exterior := by
  have := T.pathConnectedSpace_exterior
  let C : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun i =>
    T i '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hC : ∀ i, IsPreconnected (C i) := fun i =>
    (isPreconnected_univ.prod (convex_closedBall (0 : ℂ) 1).isPreconnected).image _
      (T.continuous i).continuousOn
  have hcover : T.exteriorᶜ ⊆ ⋃ i, C i := by
    rw [exterior, compl_compl]
    exact iUnion_mono fun i => image_mono (prod_mono le_rfl ball_subset_closedBall)
  have hint : ∀ i, Disjoint (C i) (interior T.exterior) := fun i => by
    rw [exterior, interior_compl, disjoint_compl_right_iff_subset]
    refine Subset.trans ?_
      (closure_mono (subset_iUnion (fun j => T j '' (univ ×ˢ ball (0 : ℂ) 1)) i))
    refine Subset.trans ?_ (image_closure_subset_closure_image (T.continuous i))
    rw [closure_prod_eq, closure_univ, closure_ball (0 : ℂ) one_ne_zero]
  let e : FundamentalGroup ↥T.exterior x ≃*
      FundamentalGroup ↥L.complement (T.exteriorInclusion x) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x
  refine Manifold3.isIrreducible_of_fg_ker hC hcover hint (ψ.comp e.toMonoidHom)
    (ψ.fg_ker_comp_mulEquiv e hfg) fun i => ?_
  -- the meridian circle of the tube
  have hz : ∀ z : ℂ, ‖z‖ = 1 → T i (0, z) ∈ T.exterior ∧ T i (0, z) ∈ C i := fun z hz =>
    ⟨T.boundaryTorus_subset_exterior i (T.apply_mem_boundaryTorus_iff.2 ⟨rfl, hz⟩),
      ⟨(0, z), ⟨mem_univ _, mem_closedBall_zero_iff.2 hz.le⟩, rfl⟩⟩
  have hnorm : ∀ s : unitInterval,
      ‖Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)‖ = 1 := fun s => by
    rw [show ((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I =
      ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let y : ↥((Subtype.val : T.exterior → _) ⁻¹' C i) :=
    ⟨⟨T i (0, 1), (hz 1 norm_one).1⟩, (hz 1 norm_one).2⟩
  let γ : Path y y :=
    { toFun := fun s => ⟨⟨T i (0, Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)),
        (hz _ (hnorm s)).1⟩, (hz _ (hnorm s)).2⟩
      continuous_toFun :=
        (((T.continuous i).comp (by fun_prop)).subtype_mk _).subtype_mk _
      source' := by
        refine Subtype.ext (Subtype.ext ?_)
        simp [y]
      target' := by
        refine Subtype.ext (Subtype.ext ?_)
        simp [y, Complex.exp_two_pi_mul_I] }
  refine ⟨y, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), fun δ => ?_⟩
  have hmap : e (fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      fundamentalGroupMulEquivOfPath (δ.map T.exteriorInclusion.continuous)
        (T.meridianClass i) := by
    refine (map_fundamentalGroupMulEquivOfPath T.exteriorInclusion δ (FundamentalGroup.map
      ⟨Subtype.val, continuous_subtype_val⟩ y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).trans
      (congrArg (fundamentalGroupMulEquivOfPath _) ?_)
    refine congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun s => Subtype.ext ?_))
    show T i (0, _) = T i (((0 : ℤ) : ℝ) * (2 * Real.pi * s), _)
    simp
  rw [MonoidHom.comp_apply]
  exact fun h => hmer i _ ((congrArg ψ hmap).symm.trans h)

end Sphere

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The degree homomorphism on the exterior.**  If the total linking homomorphism of a link of
`ℝ³` with at least one component has a finitely generated kernel then, for every tube `T`, the
exterior in the 3-sphere of the image tube is irreducible, and its group has a homomorphism onto
the integers with finitely generated kernel, not of order two, that takes on the meridian circle
of each component the sign of the frame of the tube, the linking number with that component. -/
theorem exists_exteriorHom (hn : 0 < n) (T : Tube L) (u : L.complement)
    (hfg : (∏ i, L.componentLinkingHom i u).ker.FG) :
    Manifold3.IsIrreducible ↥T.toSphere.exterior ∧
      ∃ (x : ↥T.toSphere.exterior)
        (φ : FundamentalGroup ↥T.toSphere.exterior x →* Multiplicative ℤ),
        Function.Surjective φ ∧ φ.ker.FG ∧ ¬ Nonempty (φ.ker ≃* Multiplicative (ZMod 2)) ∧
        ∀ (i : Fin n) (y : ↥T.toSphere.exterior) (γ : Path y y),
          (∀ s : unitInterval, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
            T.toSphere i (0, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I))) →
          ∀ δ : Path y x, ((Multiplicative.toAdd (φ (fundamentalGroupMulEquivOfPath δ
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) : ℤ) : ℝ) =
            Real.sign (T.coreFrameDet i) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hcar : L.toSphere.carrier = stereoInv '' L.carrier := L.carrier_toSphere
  have hC : IsCompact L.carrier := isCompact_iUnion fun i =>
    (L.periodic i).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff i).continuous
  have hpc : IsPathConnected (L.toSphere.carrier)ᶜ := by
    rw [hcar]
    exact isPathConnected_compl_image_stereoInv hC L.isPathConnected_carrier_compl
  have : PathConnectedSpace ↥L.toSphere.complement :=
    isPathConnected_iff_pathConnectedSpace.1 hpc
  have : PathConnectedSpace ↥L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_carrier_compl
  have : PathConnectedSpace ↥(L.toSphere.carrier)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hpc
  have hA : ∀ z, stereoInv z ∈ L.toSphere.carrier ↔ z ∈ L.carrier := fun z => by
    rw [hcar, stereoInv_injective.mem_set_image]
  let ι : C(↥L.complement, ↥L.toSphere.complement) :=
    ⟨fun z => ⟨stereoInv z, fun hz => z.2 ((hA z).1 hz)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  let v : L.complement := T.basePoint i₀
  have hbij : Function.Bijective (FundamentalGroup.map ι v) := by
    refine map_bijective_of_coe_eq_stereoInv L.toSphere.isClosed_carrier ?_ hA ι (fun _ => rfl) v
    rw [hcar]
    rintro ⟨z, -, hz⟩
    have h1 : stereoInv z ∈ range stereoInv := mem_range_self z
    rw [range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  let x : ↥T.toSphere.exterior := ⟨T.toSphere i₀ (0, 1),
    T.toSphere.boundaryTorus_subset_exterior i₀
      (T.toSphere.apply_mem_boundaryTorus_iff.2 ⟨rfl, norm_one⟩)⟩
  -- the total linking number at `v`
  set Φ : FundamentalGroup L.complement v →* Multiplicative ℤ :=
    ∏ i, L.componentLinkingHom i v with hΦ
  have hΦfg : Φ.ker.FG := by
    let p : Path u v := PathConnectedSpace.somePath u v
    let e := fundamentalGroupMulEquivOfPath p
    have h : Φ.comp e.toMonoidHom = ∏ i, L.componentLinkingHom i u := by
      ext a
      simp [hΦ, MonoidHom.finsetProd_apply, e, Link.componentLinkingHom_mulEquivOfPath]
    have h2 := MonoidHom.fg_ker_comp_mulEquiv (Φ.comp e.toMonoidHom) e.symm (h ▸ hfg)
    have h3 : (Φ.comp e.toMonoidHom).comp e.symm.toMonoidHom = Φ :=
      MonoidHom.ext fun a => congrArg Φ (e.apply_symm_apply a)
    rwa [h3] at h2
  let ι' : FundamentalGroup L.complement v ≃*
      FundamentalGroup L.toSphere.complement (T.toSphere.exteriorInclusion x) :=
    MulEquiv.ofBijective (FundamentalGroup.map ι v) hbij
  let ψ := Φ.comp ι'.symm.toMonoidHom
  let e : FundamentalGroup ↥T.toSphere.exterior x ≃*
      FundamentalGroup ↥L.toSphere.complement (T.toSphere.exteriorInclusion x) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv T.toSphere.exteriorHomotopyEquiv x
  have hmer : ∀ i (δ : Path (T.toSphere.basePoint i) (T.toSphere.exteriorInclusion x)),
      ((Multiplicative.toAdd (ψ (fundamentalGroupMulEquivOfPath δ (T.toSphere.meridianClass i))) :
        ℤ) : ℝ) = Real.sign (T.coreFrameDet i) := by
    intro i δ
    let δ' : Path (T.basePoint i) v := PathConnectedSpace.somePath _ _
    have h1 : ψ (fundamentalGroupMulEquivOfPath δ (T.toSphere.meridianClass i)) =
        ψ (ι' (fundamentalGroupMulEquivOfPath δ' (T.meridianClass i))) := by
      rw [apply_mulEquivOfPath_eq ψ δ (δ'.map ι.continuous)]
      exact congrArg ψ (map_fundamentalGroupMulEquivOfPath ι δ' (T.meridianClass i)).symm
    rw [h1, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, hΦ,
      MonoidHom.finsetProd_apply, Finset.prod_eq_single i
        (fun k _ hk => Link.componentLinkingHom_meridianClass_of_ne T (Ne.symm hk) δ')
        (fun h => absurd (Finset.mem_univ i) h),
      Link.componentLinkingHom_mulEquivOfPath, Link.toAdd_componentLinkingHom_meridianClass]
  have hψfg : ψ.ker.FG := Φ.fg_ker_comp_mulEquiv ι'.symm hΦfg
  have hsign : ∀ i, Real.sign (T.coreFrameDet i) ≠ 0 := fun i =>
    fun h => T.coreFrameDet_ne_zero i (Real.sign_eq_zero_iff.1 h)
  refine ⟨T.toSphere.isIrreducible_exterior_of_fg_ker x ψ hψfg fun i δ h => hsign i ?_, x,
    ψ.comp e.toMonoidHom, ?_, ψ.fg_ker_comp_mulEquiv e hψfg, ?_, ?_⟩
  · rw [← hmer i δ, h]
    simp
  · intro m
    let δ : Path (T.toSphere.basePoint i₀) (T.toSphere.exteriorInclusion x) :=
      PathConnectedSpace.somePath _ _
    set g := fundamentalGroupMulEquivOfPath δ (T.toSphere.meridianClass i₀)
    set k := Multiplicative.toAdd (ψ g) with hk
    have hk1 : k * k = 1 := by
      have h := hmer i₀ δ
      rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero i₀) with h' | h' <;>
        rw [h'] at h <;> [rw [show k = -1 by exact_mod_cast h]; rw [show k = 1 by exact_mod_cast h]]
        <;> rfl
    refine ⟨e.symm (g ^ (Multiplicative.toAdd m * k)), Multiplicative.toAdd.injective ?_⟩
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, map_zpow,
      toAdd_zpow, ← hk, smul_eq_mul, mul_assoc, hk1, mul_one]
  · obtain ⟨f⟩ := L.nonempty_abelianization_fundamentalGroup_complement_addEquiv v
    exact MonoidHom.not_nonempty_mulEquiv_ker_zmod_two
      ((MulEquiv.toAdditive ((e.trans ι'.symm).abelianizationCongr)).trans f) _
  · intro i y γ hγ δ
    have hy : T.toSphere.exteriorInclusion y = T.toSphere.basePoint i := by
      refine Subtype.ext ((congrArg Subtype.val γ.source).symm.trans ((hγ 0).trans ?_))
      simp [basePoint]
    have key : ψ (e (fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
        ψ (fundamentalGroupMulEquivOfPath
          ((δ.map T.toSphere.exteriorInclusion.continuous).cast hy.symm rfl)
          (T.toSphere.meridianClass i)) := by
      refine congrArg ψ ((map_fundamentalGroupMulEquivOfPath T.toSphere.exteriorInclusion δ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).trans ?_)
      have hloop : ∀ (a b : ↥L.toSphere.complement) (p : Path a a) (q : Path b b) (h : a = b)
          (d : Path a (T.toSphere.exteriorInclusion x)), (∀ s, p s = q s) →
          fundamentalGroupMulEquivOfPath d (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk p)) = fundamentalGroupMulEquivOfPath (d.cast h.symm rfl)
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
        rintro a b p q rfl d hpq
        rw [Path.ext (funext hpq)]
        rfl
      refine hloop _ _ _ _ hy _ fun s => Subtype.ext ?_
      show (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
      rw [hγ]
      show _ = T.toSphere i (((0 : ℤ) : ℝ) * (2 * Real.pi * s), _)
      simp
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, key]
    exact hmer i _

end Knot.Tube
