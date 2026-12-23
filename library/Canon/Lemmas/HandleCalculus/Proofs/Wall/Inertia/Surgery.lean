/-
The counts across an exchange.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Betti
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.CoreSquare
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Counts
import Canon.Lemmas.SingularCohomology.SphereClass
import Canon.Lemmas.SingularCohomology.SphereFactor

/-!
# The counts across a surgery on a circle

Across an exchange the classes off the sphere map onto the classes of the source with their
intersection numbers, since a class of the source has a dual cocycle which vanishes near the
circle.  When every class is off the sphere the forms have the same squares and the Betti number
drops; otherwise the forms differ by one square of each sign and the Betti numbers agree.

## Main results

* `HandleCalculus.Wall.IsExchange.form_correspondence`: the forms on the common complement.
* `HandleCalculus.Wall.IsExchange.hasCounts_iff`: both counts go up by one.
-/

open Set Function Topology Metric CategoryTheory AlgebraicTopology SingularHomology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- A circle tube has no second cohomology. -/
private theorem IsCircleTube.subsingleton_cohomology (hT : IsCircleTube Z T) :
    Subsingleton (singularCohomologyB ℤ ↥(range T) ℤ 2) := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere (R := ℤ) 1
  have := hx.subsingleton (j := 2) two_ne_zero (by norm_num)
  obtain ⟨k⟩ := ContractibleSpace.hequiv_unit (EuclideanSpace ℝ (Fin 3))
  let g : ContinuousMap.HomotopyEquiv ↥(range T) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hT.isOpenEmbedding.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.trans
      ((k.prodCongr (ContinuousMap.HomotopyEquiv.refl Circle)).trans
        ((Homeomorph.punitProd Circle).trans Circle.homeomorphSphere).toHomotopyEquiv)
  exact (singularCohomologyB.equivOfHomotopyEquiv ℤ ℤ 2 g).symm.toEquiv.subsingleton

/-- **The forms on the common complement.**  Across an exchange the classes off the sphere map
onto those of the source, keeping the intersection numbers. -/
theorem IsExchange.form_correspondence (e : IsExchange Z M T F h)
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} {R : LinearMap.BilinForm ℤ (H₂ Z.carrier)}
    (hQ : IsHomologyIntersectionForm M.orientation Q)
    (hR : IsHomologyIntersectionForm Z.orientation R) :
    ∃ g : H₂ ↥(sphereCore F)ᶜ →ₗ[ℤ] H₂ Z.carrier, Surjective g ∧ ∀ u w,
      Q (push₂ (inclOf (sphereCore F)ᶜ) u) (push₂ (inclOf (sphereCore F)ᶜ) w) = R (g u) (g w) := by
  obtain ⟨r, hsurj, hr, v, hv, hker⟩ := e.exists_homology
  obtain ⟨ρ, hρ⟩ := e.exists_complementHomeomorph
  let i := push₂ (inclOf (sphereCore F)ᶜ)
  let V : TopologicalSpace.Opens Z.carrier :=
    ⟨(circleCore T)ᶜ, e.circleTube.isClosed_core.isOpen_compl⟩
  let f : C(V, M.carrier) := (inclOf (sphereCore F)ᶜ).comp
    (ρ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ))
  have hf : IsOpenEmbedding f :=
    e.sphereTube.isClosed_core.isOpen_compl.isOpenEmbedding_subtypeVal.comp ρ.isOpenEmbedding
  have hfh : (f : V → M.carrier) = h ∘ (Subtype.val : V → Z.carrier) := funext hρ
  have hval : ∀ p : V, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : V → Z.carrier) p := fun p =>
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hd : ∀ p : V, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f p := fun p => hfh ▸
    ((e.isLocalDiffeomorphAt p p.2).contMDiffAt.mdifferentiableAt (by simp)).comp p (hval p)
  have ho : ∀ p : V, (Z.orientation.restrictOpens V).PreservesAt M.orientation f p := fun p =>
    hfh ▸ Orientation.PreservesAt.comp (e.preservesAt p p.2)
      (Z.orientation.restrictOpens_preserves V p)
      ((e.isLocalDiffeomorphAt p p.2).contMDiffAt.mdifferentiableAt (by simp)) (hval p)
  obtain ⟨μ, hμ⟩ := exists_fundamentalCycle Z.orientation
  let K : Set V := Subtype.val ⁻¹' (range T)ᶜ
  have hsub : (range T)ᶜ ⊆ range (Subtype.val : V → Z.carrier) := by
    rw [Subtype.range_coe_subtype]
    exact fun y hy hc => hy (image_subset_range _ _ hc)
  have hK : IsCompact K := IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    e.circleTube.isOpenEmbedding.isOpen_range.isClosed_compl.isCompact hsub
  have hKc : ((Subtype.val : V → Z.carrier) '' K)ᶜ = range T := by
    rw [image_preimage_eq_of_subset hsub, compl_compl]
  have key : ∀ x, ∃ u, push₂ r u = x ∧ ∀ w, Q (i u) (i w) = R x (push₂ r w) := by
    intro x
    obtain ⟨α₀, hα₀⟩ := exists_isCapClass hμ x
    obtain ⟨α, hαD, hα⟩ := exists_isVanishingOn_isCapClass hμ (α := ⟨α₀.1, α₀.2.2⟩) hα₀ (range T)
      e.circleTube.subsingleton_cohomology
    obtain ⟨u₀, hu₀, hP⟩ := exists_transfer hf hd ho hK hR hQ hμ (hKc.symm ▸ hαD) hα
    let P := push₂ (ρ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ))
    have hrρ : ∀ w, push₂ r (P w) =
        push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(V, Z.carrier)) w := fun w => by
      rw [push₂_comp]
      refine LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun z => ?_)) w
      have hz : (z : Z.carrier) ∉ circleCore T := z.2
      exact (congrArg r (Subtype.ext (hρ z) : ρ z = ⟨h z, e.apply_notMem hz⟩)).trans (hr z _ hz)
    refine ⟨P u₀, (hrρ u₀).trans hu₀, fun w => ?_⟩
    obtain ⟨w₀, rfl⟩ := (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      ρ).surjective w
    have := hP w₀
    rw [show push₂ f u₀ = i (P u₀) from (push₂_comp _ _ u₀).symm,
      show push₂ f w₀ = i (P w₀) from (push₂_comp _ _ w₀).symm, ← hrρ] at this
    exact this
  have hcore : ∀ k, push₂ r k = 0 → i k ∈ LinearMap.range (push₂ e.sphereTube.coreMap) := by
    intro k hk
    obtain ⟨s, rfl⟩ := hker.le hk
    refine ⟨s, (LinearMap.congr_fun (push₂_congr ⟨⟨⟨fun q : unitInterval × _ =>
      F (q.2, (q.1 : ℝ) • v), e.sphereTube.isOpenEmbedding.continuous.comp (by fun_prop)⟩,
      fun s => ?_, fun s => ?_⟩⟩) s).trans (push₂_comp _ _ s).symm⟩
    · simp [IsSphereTube.coreMap]
    · simp [IsSphereTube.parallel, inclOf]
  refine ⟨push₂ r, hsurj, fun u w => ?_⟩
  obtain ⟨u₁, hu₁, hu⟩ := key (push₂ r u)
  obtain ⟨w₁, hw₁, hw⟩ := key (push₂ r w)
  have hku : push₂ r (u - u₁) = 0 := by rw [map_sub, hu₁, sub_self]
  obtain ⟨γ, hγ⟩ := hcore _ hku
  obtain ⟨γ', hγ'⟩ := hcore _ (show push₂ r (w - w₁) = 0 by rw [map_sub, hw₁, sub_self])
  have h1 : Q (i (u - u₁)) (i w₁) = 0 := by
    rw [form_symm hQ, hw, hku, map_zero]
  have h2 : Q (i (u - u₁)) (i (w - w₁)) = 0 := by
    rw [← hγ, ← hγ']
    exact e.sphereTube.form_core_eq_zero hQ γ γ'
  rw [map_sub i w w₁, map_sub (Q _), h1, sub_zero, map_sub i u u₁, map_sub Q,
    LinearMap.sub_apply, hu, sub_eq_zero] at h2
  exact h2

/-- **Both counts go up by one across a surgery on a circle.** -/
theorem IsExchange.hasCounts_iff (e : IsExchange Z M T F h) {P N : ℤ} :
    HasCounts M (P + 1) (N + 1) ↔ HasCounts Z P N := by
  obtain ⟨Q, hQ, hQu⟩ := existsUnique_form M.orientation
  obtain ⟨R, hR, hRu⟩ := existsUnique_form Z.orientation
  obtain ⟨g, hg, hform⟩ := e.form_correspondence hQ hR
  obtain ⟨a, -, haa, hoff, -⟩ := e.sphereTube.exists_dualClass hQ
  obtain ⟨hfin, hrank⟩ := e.finrank_homologyOne
  by_cases htop : classesOff (sphereCore F) = ⊤
  · have hsq : ∀ p q, HasSquares R p q ↔ HasSquares Q p q := fun p q =>
      hasSquares_iff_of_correspondence hg (LinearMap.range_eq_top.1 htop) fun u => hform u u
    constructor
    · rintro ⟨hM, Q', p, q, hQ', hs, hP, hN⟩
      obtain rfl := hQu Q' hQ'
      have := (hrank hM).1 htop
      exact ⟨hfin.2 hM, R, p, q, hR, (hsq p q).2 hs, by omega, by omega⟩
    · rintro ⟨hZ, R', p, q, hR', hs, rfl, rfl⟩
      obtain rfl := hRu R' hR'
      have := (hrank (hfin.1 hZ)).1 htop
      exact ⟨hfin.1 hZ, Q, p, q, hQ, (hsq p q).1 hs, by omega, by omega⟩
  · obtain ⟨u, hu⟩ : ∃ u, Q a u ≠ 0 := by
      by_contra! hall
      exact htop (Submodule.eq_top_iff'.2 fun x => (hoff x).2 (hall x))
    have hsq : ∀ p q, HasSquares Q (p + 1) (q + 1) ↔ HasSquares R p q := fun p q =>
      hasSquares_succ_iff (form_symm hQ) hg (fun u => hform u u) haa hu
        (Submodule.ext fun x => (hoff x).trans LinearMap.mem_ker.symm)
    constructor
    · rintro ⟨hM, Q', p, q, hQ', hs, hP, hN⟩
      obtain rfl := hQu Q' hQ'
      obtain ⟨hp, hq⟩ := hs.pos (form_symm hQ) haa hu
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne'
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq.ne'
      have := (hrank hM).2 htop
      exact ⟨hfin.2 hM, R, p, q, hR, (hsq p q).1 hs, by omega, by omega⟩
    · rintro ⟨hZ, R', p, q, hR', hs, rfl, rfl⟩
      obtain rfl := hRu R' hR'
      have := (hrank (hfin.1 hZ)).2 htop
      exact ⟨hfin.1 hZ, Q, p + 1, q + 1, hQ, (hsq p q).2 hs, by omega, by omega⟩

end HandleCalculus.Wall
