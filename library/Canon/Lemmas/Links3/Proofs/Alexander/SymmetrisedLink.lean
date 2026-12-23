import Canon.Lemmas.Alexander.SymmetrizedRoots
import Canon.Lemmas.SharedLemmasB.Proofs.MultivariableAlexander
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.PositiveTube
import Canon.Lemmas.Knot.CrowellMurasugi.MeridianGeneration
import Canon.Lemmas.Links3.Proofs.Knot.LinkingHomPredicate

/-!
# Symmetrised multivariable Alexander polynomials of links

The symmetrised multivariable Alexander polynomials of a link of `ℝ³` of period one are defined by
the group of the link and the linking numbers with its components.  Officially those of a link of
the 3-sphere are defined by the homomorphism of its group onto `ℤⁿ` that counts meridians.  Both
homomorphisms restrict to the same one on the complement in `ℝ³`, so the polynomials agree.

## Main results

* `Published3.Links.SymmetrisedAlexander.comp_eq_linkingHom`: counting meridians is the linking
  homomorphism.
* `Published3.Links.SymmetrisedAlexander.isSymmetrisedAlexanderPolynomial_iff`
-/

noncomputable section

open AddMonoidAlgebra FundamentalGroup
open scoped Manifold ContDiff

namespace Published3.Links.SymmetrisedAlexander

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The complement of a link of `ℝ³` inside that of its image in the 3-sphere. -/
def toSphereComplement : C(L.complement, L.toSphere.complement) where
  toFun z := ⟨Knot.stereoInv z, (L.toSphere.mem_complement _).2 fun i t h =>
    (L.mem_complement _).1 z.2 i t (Knot.stereoInv_injective h)⟩
  continuous_toFun := (Knot.continuous_stereoInv.comp continuous_subtype_val).subtype_mk _

/-- The two complements have the same fundamental group. -/
theorem bijective_map_toSphereComplement (y : L.complement) :
    Function.Bijective (FundamentalGroup.map (toSphereComplement L) y) := by
  have hcar : L.toSphere.carrier = Knot.stereoInv '' L.carrier := Knot.Link.carrier_toSphere L
  have : PathConnectedSpace ↥(L.toSphere.carrier)ᶜ :=
    L.toSphere.pathConnectedSpace_complement_sphere
  refine Knot.map_bijective_of_coe_eq_stereoInv (C := L.carrier) L.toSphere.isClosed_carrier ?_ ?_
    (toSphereComplement L) (fun _ => rfl) y
  · rw [hcar]
    rintro ⟨z, -, hz⟩
    have h1 : Knot.stereoInv z ∈ Set.range Knot.stereoInv := Set.mem_range_self z
    rw [Knot.range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  · intro z
    rw [hcar]
    exact Knot.stereoInv_injective.mem_set_image

/-- The coordinates of the linking homomorphism are the linking homomorphisms of the
components. -/
theorem toAdd_linkingHom (y : L.complement) (g : FundamentalGroup L.complement y) (i : Fin n) :
    (linkingHom L y g).toAdd i = (L.componentLinkingHom i y g).toAdd := by
  obtain ⟨γ, ℓ, hγ, hp, hℓ, rfl⟩ := LinkingVector.exists_closedCurve L.complement y g
  rw [LinkingVector.toAdd_componentLinkingHom L y i (hγ.of_le (by exact_mod_cast le_top)) hp hℓ,
    linkingHom, (existsUnique_isLinkingHom L y).choose_spec.1 γ ℓ hγ hp hℓ]
  rfl

/-- **Counting meridians is the linking homomorphism.** A homomorphism of the group of a link that
sends the meridians of each component to the basis vector of the component is the linking
homomorphism. -/
theorem comp_eq_linkingHom (y : L.complement)
    {ψ : FundamentalGroup L.toSphere.complement (toSphereComplement L y) →*
      Multiplicative (Fin n → ℤ)}
    (hψ : ∀ i g, L.toSphere.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1)) :
    ψ.comp (FundamentalGroup.map (toSphereComplement L) y) = linkingHom L y := by
  obtain ⟨T, hT⟩ := Knot.Tube.exists_forall_coreFrameDet_pos L
  have hTo : T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) :=
    (Knot.Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun i =>
      ⟨(0, 0), T.frameDet_toSphere_pos (hT i)⟩
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_carrier_compl
  let γ (k : Fin n) : Path (T.basePoint k) y := PathConnectedSpace.somePath _ _
  let μ (k : Fin n) := fundamentalGroupMulEquivOfPath (γ k) (T.meridianClass k)
  have hself (k : Fin n) : L.componentLinkingHom k y (μ k) = Multiplicative.ofAdd 1 := by
    have h := Knot.Link.toAdd_componentLinkingHom_meridianClass T k
    rw [Real.sign_of_pos (hT k)] at h
    rw [Knot.Link.componentLinkingHom_mulEquivOfPath]
    exact Multiplicative.toAdd.injective (by exact_mod_cast h)
  have hother (i k : Fin n) (hik : i ≠ k) : L.componentLinkingHom k y (μ i) = 1 :=
    Knot.Link.componentLinkingHom_meridianClass_of_ne T hik _
  have hgen := L.closure_range_abelianization_eq_top y μ (fun k => .inl (hself k)) hother
  have hag : ∀ k, ψ (FundamentalGroup.map (toSphereComplement L) y (μ k)) =
      linkingHom L y (μ k) := fun k => by
    have hm : L.toSphere.IsMeridian k (FundamentalGroup.map (toSphereComplement L) y (μ k)) := by
      refine ⟨T.toSphere, hTo, (γ k).map (toSphereComplement L).continuous, ?_⟩
      rw [map_fundamentalGroupMulEquivOfPath]
      rfl
    rw [hψ k _ hm]
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    rw [toAdd_linkingHom]
    rcases eq_or_ne k i with rfl | h
    · rw [hself]
      simp
    · rw [hother k i h]
      simp [h.symm]
  have hlift : Abelianization.lift (ψ.comp (FundamentalGroup.map (toSphereComplement L) y)) =
      Abelianization.lift (linkingHom L y) := by
    refine MonoidHom.eq_of_eqOn_dense hgen ?_
    rintro _ ⟨k, rfl⟩
    exact hag k
  exact Abelianization.lift.injective hlift

/-- The linking homomorphism is onto. -/
theorem surjective_linkingHom (y : L.complement) : Function.Surjective (linkingHom L y) := by
  obtain ⟨ψ, hψ, -, hmer⟩ := L.toSphere.exists_monoidHom_meridian (toSphereComplement L y)
  rw [← comp_eq_linkingHom L y hmer]
  exact hψ.comp (bijective_map_toSphereComplement L y).2

/-- Isomorphic groups have the same multivariable Alexander polynomials. -/
theorem isMultivariableAlexanderPolynomial_congr {π π' : Type} [Group π] [Group π'] (e : π ≃* π')
    {φ : π →* Multiplicative (Fin n → ℤ)} {ψ : π' →* Multiplicative (Fin n → ℤ)}
    (hφ : Function.Surjective φ) (h : ∀ g, ψ (e g) = φ g) (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    Canon.IsMultivariableAlexanderPolynomial φ Δ ↔
      Canon.IsMultivariableAlexanderPolynomial ψ Δ := by
  have hΔ : mapDomain (AddEquiv.refl (Fin n → ℤ)) Δ = Δ := by
    ext : 1
    exact Finsupp.mapDomain_id
  have hψ : Function.Surjective ψ := fun v => by
    obtain ⟨g, rfl⟩ := hφ v
    exact ⟨e g, h g⟩
  constructor <;> intro hp
  · have h1 := hp.map_exponents (ψ := ψ) e (AddEquiv.refl _) hφ fun g => by rw [h]; rfl
    rwa [hΔ] at h1
  · have h1 := hp.map_exponents (ψ := φ) e.symm (AddEquiv.refl _) hψ fun g => by
      rw [← h, e.apply_symm_apply]
      rfl
    rwa [hΔ] at h1

/-- The official multivariable Alexander polynomials of a link are those of its group in `ℝ³` for
the linking homomorphism, with all variables inverted. -/
theorem isMultivariableAlexanderPolynomial_iff (y : L.complement)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.toSphere.IsMultivariableAlexanderPolynomial (mapDomain (fun v => -v) Δ) ↔
      Canon.IsMultivariableAlexanderPolynomial (linkingHom L y) Δ := by
  have : PathConnectedSpace L.toSphere.complement := L.toSphere.pathConnectedSpace_complement_sphere
  let e₀ := MulEquiv.ofBijective _ (bijective_map_toSphereComplement L y)
  rw [SharedLemmasB.MultivariableAlexander.isMultivariableAlexanderPolynomial_link_iff]
  constructor
  · rintro ⟨x, φ, hφ, -, hmer, h⟩
    let δ : Path (toSphereComplement L y) x := PathConnectedSpace.somePath _ _
    have hc := comp_eq_linkingHom L y (ψ := φ.comp (fundamentalGroupMulEquivOfPath δ).toMonoidHom)
      fun i g hg => hmer i _ (hg.map_path δ)
    exact (isMultivariableAlexanderPolynomial_congr (e₀.trans (fundamentalGroupMulEquivOfPath δ))
      (surjective_linkingHom L y) (fun g => DFunLike.congr_fun hc g) Δ).2 h
  · intro h
    obtain ⟨ψ, hψ, hker, hmer⟩ := L.toSphere.exists_monoidHom_meridian (toSphereComplement L y)
    exact ⟨_, ψ, hψ, hker, hmer, (isMultivariableAlexanderPolynomial_congr e₀
      (surjective_linkingHom L y)
      (fun g => DFunLike.congr_fun (comp_eq_linkingHom L y hmer) g) Δ).1 h⟩

/-- The multivariable Alexander polynomials of the group of a link of period one, for a linking
homomorphism, are the official ones of the link with all variables inverted. -/
theorem isMultivariableAlexanderPolynomial_periodOne_iff {x : L.toPeriodOne.complement}
    {φ : Canon.knotGroup L.toPeriodOne.sphereImage (L.toPeriodOne.complementMap x) →*
      Multiplicative (Fin n → ℤ)} (hφ : L.toPeriodOne.IsLinkingHom x φ)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    Canon.IsMultivariableAlexanderPolynomial φ Δ ↔
      L.toSphere.IsMultivariableAlexanderPolynomial (mapDomain (fun v => -v) Δ) := by
  obtain ⟨y, rfl⟩ := L.complementPeriodOne.symm.surjective x
  have h1 := (existsUnique_isLinkingHom L y).unique
    (LinkingHomPredicate.isLinkingHom_comp L y hφ) (existsUnique_isLinkingHom L y).choose_spec.1
  rw [isMultivariableAlexanderPolynomial_iff L y]
  exact (isMultivariableAlexanderPolynomial_congr
    (MulEquiv.ofBijective _ (LinkingHomPredicate.bijective_groupMap L y))
    (surjective_linkingHom L y) (fun g => DFunLike.congr_fun h1 g) Δ).symm

/-- The mirror form of a polynomial that is symmetric up to sign. -/
theorem exists_inverted {p : AddMonoidAlgebra ℤ (Fin n → ℚ)} {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    {k : Fin n → ℤ} (hp : p = single (fun i => (k i : ℚ) / 2) 1 * Canon.rationalExponents Δ)
    (hs : mapDomain Neg.neg p = p ∨ mapDomain Neg.neg p = -p) :
    ∃ u : ℤˣ, p = single (fun i => ((-k) i : ℚ) / 2) 1 *
      Canon.rationalExponents ((u : ℤ) • mapDomain (fun v => -v) Δ) := by
  have h1 : mapDomain Neg.neg p = single (fun i => ((-k) i : ℚ) / 2) 1 *
      Canon.rationalExponents (mapDomain (fun v => -v) Δ) := by
    have h2 : mapDomain Neg.neg (Canon.rationalExponents Δ) =
        Canon.rationalExponents (mapDomain (fun v => -v) Δ) := by
      rw [Canon.rationalExponents, Canon.rationalExponents, mapDomain_mapDomain',
        mapDomain_mapDomain']
      exact congrArg (fun f => mapDomain f Δ)
        (funext fun v => funext fun i => (Int.cast_neg _).symm)
    rw [hp]
    change mapDomainRingHom ℤ (negAddMonoidHom : (Fin n → ℚ) →+ _) _ = _
    rw [map_mul]
    refine congrArg₂ _ (mapDomain_single.trans ?_) h2
    congr 1
    funext i
    simp [neg_div]
  rcases hs with h | h
  · refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul, ← h1, h]
  · refine ⟨-1, ?_⟩
    have h3 : Canon.rationalExponents (-mapDomain (fun v => -v) Δ) =
        -Canon.rationalExponents (mapDomain (fun v => -v) Δ) := mapDomain_neg' _ _
    rw [Units.val_neg, Units.val_one, neg_one_smul, h3, mul_neg, ← h1, h, neg_neg]

/-- The two polynomials of a sign and its inverse are both multivariable Alexander polynomials. -/
theorem IsMultivariableAlexanderPolynomial.units_smul
    {M : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : M.IsMultivariableAlexanderPolynomial Δ) (u : ℤˣ) :
    M.IsMultivariableAlexanderPolynomial ((u : ℤ) • Δ) := by
  refine h.of_associated ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [Units.val_one, one_smul]
  · rw [Units.val_neg, Units.val_one, neg_one_smul]
    exact (Associated.refl Δ).neg_right

/-- **Symmetrised Alexander polynomials of links.** The symmetrised multivariable Alexander
polynomials of a link of period one are the official ones of its image in the 3-sphere. -/
theorem isSymmetrisedAlexanderPolynomial_iff (p : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    L.toPeriodOne.IsSymmetrisedAlexanderPolynomial p ↔
      L.toSphere.IsSymmetrizedAlexanderPolynomial p := by
  have hneg (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) (u : ℤˣ) :
      mapDomain (fun v : Fin n → ℤ => -v) ((u : ℤ) • mapDomain (fun v => -v) Δ) = (u : ℤ) • Δ := by
    refine (map_zsmul (mapDomainRingHom ℤ (negAddMonoidHom : (Fin n → ℤ) →+ _)) _ _).trans ?_
    refine congrArg _ ((mapDomain_mapDomain' _ _ Δ).trans ?_)
    exact (congrArg (fun f => mapDomain f Δ) (funext neg_neg)).trans (mapDomain_id' Δ)
  constructor
  · rintro ⟨x, φ, hφ, ⟨Δ, k, hΔ, hp⟩, hs⟩
    obtain ⟨u, hu⟩ := exists_inverted hp hs
    exact ⟨_, _, IsMultivariableAlexanderPolynomial.units_smul
      ((isMultivariableAlexanderPolynomial_periodOne_iff L hφ Δ).1 hΔ) u, hu, hs⟩
  · intro h
    obtain ⟨Δ, k, hΔ, hp⟩ := h.exists_int
    obtain ⟨-, -, -, -, hs⟩ := h
    obtain ⟨u, hu⟩ := exists_inverted hp hs
    have : PathConnectedSpace L.complement :=
      isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_carrier_compl
    obtain ⟨y⟩ : Nonempty L.complement := inferInstance
    have hφ := L.toPeriodOne.isLinkingHom_angleHom (L.complementPeriodOne.symm y)
    refine ⟨_, _, hφ,
      ⟨_, _, (isMultivariableAlexanderPolynomial_periodOne_iff L hφ _).2 ?_, hu⟩, hs⟩
    rw [hneg]
    exact IsMultivariableAlexanderPolynomial.units_smul hΔ u

end Published3.Links.SymmetrisedAlexander
