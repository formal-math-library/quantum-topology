import Canon.Lemmas.Knot.ComplementInclusion
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.GreatCircleLinking
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.LinkFilling

/-!
# Linking with the components of a link, on the group of the link

Let `L` be a link of Euclidean 3-space.  Linking with the `i`-th component is a homomorphism from
the group of `L` to the integers: the composite of the inclusion of the complement of `L` into the
complement of the component with the linking homomorphism `Knot.linkingHom` of the component.

* `FurtherProofs.DInvariant.Knot.Link.componentLinkingHom`: the linking homomorphism of the `i`-th
  component on the group of the link.
* `FurtherProofs.DInvariant.Knot.Link.componentLinkingHom_mulEquivOfPath`: it does not depend on
  the base point.
* `FurtherProofs.DInvariant.Knot.Link.toAdd_componentLinkingHom_meridianClass`: on the meridian
  class of a tube around the `i`-th component its value is the sign of the frame of the tube.
* `FurtherProofs.DInvariant.Knot.Link.componentLinkingHom_meridianClass_self`: so it takes the
  value `1` or `-1` on the meridian class of the `i`-th component, carried to any base point.
* `FurtherProofs.DInvariant.Knot.Link.componentLinkingHom_meridianClass_of_ne`: it vanishes on the
  meridian classes of the other components.
* `FurtherProofs.DInvariant.Knot.Link.exists_forall_componentLinkingHom_eq`: at every base point
  the group of the link has elements, one for each component, on which these homomorphisms take such
  values. -/

open scoped Manifold

open Set unitInterval FundamentalGroup

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

namespace Link

open _root_.Knot.Link

variable {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The linking homomorphism of the `i`-th component of a link of Euclidean 3-space on the group
of the link: the class of a loop of the complement of the link is sent to its linking number with
the `i`-th component. -/
def componentLinkingHom (i : Fin n) (u : L.complement) :
    FundamentalGroup L.complement u →* Multiplicative ℤ :=
  (linkingHom ((L.contDiff i).of_le ENat.LEInfty.out) (L.periodic i)
    (L.complementInclusion i u)).comp (FundamentalGroup.map (L.complementInclusion i) u)

/-- The linking homomorphism of a component does not depend on the base point: carrying a class
along a path of the complement of the link does not change its value. -/
theorem componentLinkingHom_mulEquivOfPath (i : Fin n) {u v : L.complement} (δ : Path u v)
    (g : FundamentalGroup L.complement u) :
    L.componentLinkingHom i v (fundamentalGroupMulEquivOfPath δ g) =
      L.componentLinkingHom i u g := by
  show linkingHom _ _ _ (FundamentalGroup.map (L.complementInclusion i) v
    (fundamentalGroupMulEquivOfPath δ g)) = linkingHom _ _ _ _
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, linkingHom_mulEquivOfPath]

variable {L}

/-- **The meridian links its component once.**  On the meridian class of a tube around the `i`-th
component, the linking homomorphism of the `i`-th component takes the value `1` or `-1`, the sign
of the frame of the tube. -/
theorem toAdd_componentLinkingHom_meridianClass (T : Tube L) (i : Fin n) :
    ((Multiplicative.toAdd (L.componentLinkingHom i (T.basePoint i) (T.meridianClass i)) : ℤ) : ℝ)
      = Real.sign (T.coreFrameDet i) := by
  have key := toAdd_linkingHom_mul ((L.contDiff i).of_le ENat.LEInfty.out) (L.periodic i)
    (γ := T.meridian i 0) (((T.meridian i).contDiff 0).of_le ENat.LEInfty.out)
    (fun u t h => T.apply_mem_compl_range i 0 (Complex.exp_ne_zero _) ⟨u, h⟩)
    ((T.torusLoop i 1 0).map (L.complementInclusion i).continuous) (fun s => by
      show T i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) =
        T i (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
      push_cast
      simp)
  rw [T.linkingIntegral_meridian i] at key
  have h4 : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have key' : ((Multiplicative.toAdd (L.componentLinkingHom i (T.basePoint i)
      (T.meridianClass i)) : ℤ) : ℝ) * (4 * Real.pi) =
      4 * Real.pi * Real.sign (T.coreFrameDet i) := key
  field_simp at key'
  linarith

/-- **The meridian of a component links that component once**, in one of the two directions: on
the meridian class of a tube around the `k`-th component, carried along any path to any base
point, the linking homomorphism of the `k`-th component takes the value `1` or `-1`. -/
theorem componentLinkingHom_meridianClass_self (T : Tube L) (k : Fin n) {u : L.complement}
    (γ : Path (T.basePoint k) u) :
    L.componentLinkingHom k u (fundamentalGroupMulEquivOfPath γ (T.meridianClass k)) =
        Multiplicative.ofAdd 1 ∨
      L.componentLinkingHom k u (fundamentalGroupMulEquivOfPath γ (T.meridianClass k)) =
        Multiplicative.ofAdd (-1) := by
  rw [componentLinkingHom_mulEquivOfPath]
  have h := toAdd_componentLinkingHom_meridianClass T k
  rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero k) with h' | h'
  · right
    rw [h'] at h
    apply Multiplicative.toAdd.injective
    exact_mod_cast h
  · left
    rw [h'] at h
    apply Multiplicative.toAdd.injective
    exact_mod_cast h

/-- **The meridian of a component does not link the other components**: the linking homomorphism
of the `k`-th component vanishes on the meridian class of a tube around another component,
carried along any path to any base point. -/
theorem componentLinkingHom_meridianClass_of_ne (T : Tube L) {i k : Fin n} (hik : i ≠ k)
    {u : L.complement} (γ : Path (T.basePoint i) u) :
    L.componentLinkingHom k u (fundamentalGroupMulEquivOfPath γ (T.meridianClass i)) = 1 := by
  rw [componentLinkingHom_mulEquivOfPath]
  show linkingHom _ _ _ (FundamentalGroup.map (L.complementInclusion k) (T.basePoint i)
    (T.meridianClass i)) = 1
  rw [map_complementInclusion_meridianClass_of_ne T hik, map_one]

variable (L)

/-- **Meridians at any base point.**  At every base point of the complement of a link of `ℝ³`
there are elements `μ k` of the group of the link, one for each component, such that the linking
homomorphism of the `k`-th component takes the value `1` or `-1` on `μ k` and is trivial on the
other `μ i`. -/
theorem exists_forall_componentLinkingHom_eq (u : L.complement) :
    ∃ μ : Fin n → FundamentalGroup L.complement u,
      (∀ k, L.componentLinkingHom k u (μ k) = Multiplicative.ofAdd 1 ∨
        L.componentLinkingHom k u (μ k) = Multiplicative.ofAdd (-1)) ∧
      ∀ i k, i ≠ k → L.componentLinkingHom k u (μ i) = 1 := by
  obtain ⟨T⟩ := Tube.nonempty L
  have hpc : IsPathConnected (L.complement : Set (EuclideanSpace ℝ (Fin 3))) := by
    have h := T.isPathConnected_complementOf Finset.univ
    rwa [L.complementOf_univ] at h
  have : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1 hpc
  exact ⟨fun k => fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (T.basePoint k) u) (T.meridianClass k),
    fun k => componentLinkingHom_meridianClass_self T k _,
    fun i k hik => componentLinkingHom_meridianClass_of_ne T hik _⟩

end Link

end FurtherProofs.DInvariant.Knot
