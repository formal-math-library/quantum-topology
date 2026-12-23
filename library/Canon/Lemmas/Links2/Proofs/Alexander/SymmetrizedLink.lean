import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Knot.WirtingerLabels
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.PositiveTube
import Canon.Lemmas.Knot.MeridianConj
import Canon.Lemmas.Links2.Proofs.Alexander.SymmetrizedGroup

/-!
# Symmetrised Alexander polynomials of a link

`Canon.Link.IsSymmetrisedAlexanderPolynomial` takes the homomorphism of the group of a link to `ℤⁿ`
that is given by the linking numbers with the components, and the first homology of the group with
coefficients in the Laurent polynomials. The official `Knot.Link.IsSymmetrizedAlexanderPolynomial`
takes the abelianisation of the group that sends the meridians to the basis vectors, and the
commutator subgroup made abelian. The two agree for every link.

## Main results

* `Published2.Links.Alexander.angleHom_of_isMeridian`: the linking numbers of a meridian with the
  components.
* `Published2.Links.Alexander.isSymmetrisedAlexanderPolynomial_toPeriodOne_iff`,
  `Published2.Links.Alexander.isSymmetrisedAlexanderPolynomial_ofPeriodOne_iff`: the two notions of
  a symmetrised Alexander polynomial agree, for every link of period `2π` and of period one.
-/

open scoped Manifold
open Metric Set FundamentalGroup

noncomputable section

namespace Published2.Links.Alexander

variable {n : ℕ}

/-- A function of the loops at all points takes the same value on two loops that run through the
same points. -/
theorem apply_fromPath_congr {X : Type*} [TopologicalSpace X] {G : Type*}
    (A : ∀ x : X, FundamentalGroup X x → G) {x x' : X} (p : Path x x) (p' : Path x' x')
    (h : ∀ t, p t = p' t) :
    A x (fromPath (Path.Homotopic.Quotient.mk p)) =
      A x' (fromPath (Path.Homotopic.Quotient.mk p')) := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : p = p' := Path.ext (funext h)
  rfl

section Carrier

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The complement of a link is that of its image. -/
def complementOfEq (hS : S = L.carrier) : L.complement ≃ₜ ↥Sᶜ :=
  Homeomorph.setCongr (congrArg compl hS.symm)

/-- The symmetrised Alexander polynomials of the group of the image of a link, with homomorphisms to
`ℤⁿ` at all base points that send the meridians of the `i`-th component to the `i`-th basis vector,
are those of the link. -/
theorem isSymmetrisedAlexanderPolynomial_iff_of_eq (hS : S = L.carrier)
    (φ : ∀ x : ↥Sᶜ, FundamentalGroup ↥Sᶜ x →* Multiplicative (Fin n → ℤ))
    (hφ : ∀ {i : Fin n} {y : L.complement} {g : FundamentalGroup L.complement y},
      L.IsMeridian i g → φ (complementOfEq hS y)
        (FundamentalGroup.map (complementOfEq hS : C(L.complement, ↥Sᶜ)) y g) =
          Multiplicative.ofAdd (Pi.single i 1))
    (x : ↥Sᶜ) (p : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    Canon.IsSymmetrisedAlexanderPolynomial (φ x) p ↔ L.IsSymmetrizedAlexanderPolynomial p := by
  subst hS
  refine isSymmetrisedAlexanderPolynomial_iff (fun i g hg => Eq.trans ?_ (hφ hg)) p
  induction g using Quotient.inductionOn with
  | _ q => rfl

end Carrier

variable (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- A meridian of the `i`-th component of a link has linking number one with this component and
zero with the others. -/
theorem angleHom_of_isMeridian {i : Fin n} {y : K.toSphere.complement}
    {g : FundamentalGroup K.toSphere.complement y} (hg : K.toSphere.IsMeridian i g) :
    K.toPeriodOne.angleHom (complementOfEq K.sphereImage_toPeriodOne y)
        (FundamentalGroup.map (complementOfEq K.sphereImage_toPeriodOne :
          C(K.toSphere.complement, ↥K.toPeriodOne.sphereImageᶜ)) y g) =
      Multiplicative.ofAdd (Pi.single i 1 : Fin n → ℤ) := by
  obtain ⟨T, hT⟩ := Knot.Tube.exists_forall_coreFrameDet_pos K
  have := K.toSphere.pathConnectedSpace_complement_sphere
  let δ := PathConnectedSpace.somePath (T.toSphere.basePoint i) y
  have hm : K.toSphere.IsMeridian i
      (fundamentalGroupMulEquivOfPath δ (T.toSphere.meridianClass i)) :=
    ⟨T.toSphere, (Knot.Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun j =>
      ⟨(0, 0), T.frameDet_toSphere_pos (hT j)⟩, δ, rfl⟩
  obtain ⟨u, rfl⟩ := hm.exists_conj hg
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  refine (K.toPeriodOne.angleHom_conj _ _).trans ?_
  -- the meridian of the tube in space
  let l : Path (K.complementPeriodOne.symm (T.basePoint i))
      (K.complementPeriodOne.symm (T.basePoint i)) :=
    (T.torusLoop i 1 0).map K.complementPeriodOne.symm.continuous
  refine (apply_fromPath_congr (fun x g => K.toPeriodOne.angleHom x g)
    ((T.toSphere.torusLoop i 1 0).map (complementOfEq K.sphereImage_toPeriodOne).continuous)
    (l.map K.toPeriodOne.complementMap.continuous) fun t => Subtype.ext
      (congrFun Knot.toSphereThree_eq_stereoInv _).symm).trans ?_
  refine Multiplicative.toAdd.injective (funext fun j : Fin n => ?_)
  refine (K.componentLinkingHom_eq_angleHom _ (fromPath (Path.Homotopic.Quotient.mk l))
    j).symm.trans ((congrArg Multiplicative.toAdd (apply_fromPath_congr
      (fun x g => K.componentLinkingHom j x g) (l.map K.complementPeriodOne.continuous)
      (T.torusLoop i 1 0) fun t => rfl)).trans ?_)
  show (K.componentLinkingHom j (T.basePoint i) (T.meridianClass i)).toAdd =
    (Pi.single i 1 : Fin n → ℤ) j
  by_cases hij : i = j
  · subst hij
    have h := Knot.Link.toAdd_componentLinkingHom_meridianClass T i
    rw [Real.sign_of_pos (hT i)] at h
    rw [Pi.single_eq_same]
    exact_mod_cast h
  · have h := Knot.Link.componentLinkingHom_meridianClass_of_ne T hij (Path.refl _)
    rw [fundamentalGroupMulEquivOfPath_refl] at h
    rw [Pi.single_eq_of_ne (Ne.symm hij)]
    exact congrArg Multiplicative.toAdd h

/-- **The two notions of a symmetrised Alexander polynomial of a link agree**, for every link of
period `2π` in `ℝ³`: the one is taken of the link read in period one, the official one of the link
seen in the 3-sphere. -/
theorem isSymmetrisedAlexanderPolynomial_toPeriodOne_iff (p : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    K.toPeriodOne.IsSymmetrisedAlexanderPolynomial p ↔
      K.toSphere.IsSymmetrizedAlexanderPolynomial p := by
  have key := fun x => isSymmetrisedAlexanderPolynomial_iff_of_eq K.sphereImage_toPeriodOne
    K.toPeriodOne.angleHom (angleHom_of_isMeridian K) (K.toPeriodOne.complementMap x) p
  constructor
  · rintro ⟨x, φ, hφ, h⟩
    obtain rfl := hφ.unique _ (K.toPeriodOne.isLinkingHom_angleHom x)
    exact (key x).1 h
  · intro h
    obtain ⟨x⟩ := K.toPeriodOne.isPathConnected_complement.nonempty.to_subtype
    exact ⟨x, _, K.toPeriodOne.isLinkingHom_angleHom x, (key x).2 h⟩

/-- **The two notions of a symmetrised Alexander polynomial of a link agree**, for every link of
period one: the official notion is that of the same link read in period `2π`, in the 3-sphere. -/
theorem isSymmetrisedAlexanderPolynomial_ofPeriodOne_iff (M : Canon.Link)
    (p : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)) :
    M.IsSymmetrisedAlexanderPolynomial p ↔
      (Knot.Link.ofPeriodOne M (Equiv.refl _)).toSphere.IsSymmetrizedAlexanderPolynomial p := by
  have key : ∀ L : Canon.Link, L = M → ∀ q : AddMonoidAlgebra ℤ (Fin L.numComponents → ℚ),
      HEq q p → (L.IsSymmetrisedAlexanderPolynomial q ↔ M.IsSymmetrisedAlexanderPolynomial p) := by
    rintro L rfl q ⟨⟩
    rfl
  exact (key _ (Knot.Link.toPeriodOne_ofPeriodOne M) p HEq.rfl).symm.trans
    (isSymmetrisedAlexanderPolynomial_toPeriodOne_iff _ p)

end Published2.Links.Alexander
