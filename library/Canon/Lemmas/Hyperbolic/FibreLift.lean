/-
Lifts of the fibre of a hyperbolic mapping torus.
-/
import Canon.Hyperbolic.PleatingLocus
import Canon.Topology.MappingTorus
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Topology.MappingTorus.Quotient

/-!
# Lifting the fibre of a mapping torus to hyperbolic space

The loops of the fibre at height `0` of a mapping torus with a complete hyperbolic structure lift
to hyperbolic space; when the group of the structure preserves orientation the deck
transformations of the lifts form a homomorphism to `PSL(2, ℂ)`.  The file also moves a structure
by an isometry.

* `Hyperbolic.pslOfMem`: the element of `PSL(2, ℂ)` of an orientation preserving isometry.
* `Hyperbolic.monodromy_fibre`, `Hyperbolic.exists_fibre_lift`, `Hyperbolic.exists_fibreHom`.
* `Hyperbolic.CompleteStructure.moved`: the structure whose group is conjugate by an isometry.
-/

open Filter Topology

noncomputable section

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] {φ : S ≃ₜ S}

/-- The group `PSL(2, ℂ)` acts faithfully on hyperbolic space. -/
theorem pslIsometry_injective_of_moebius : Function.Injective pslIsometry := by
  refine (injective_iff_map_eq_one pslIsometry).2 fun a ha => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact ((Pleated.coe_eq_coe_iff 1 g).2 ((moebius_eq_one_iff g).1 ha)).symm

/-- An orientation preserving isometry comes from `PSL(2, ℂ)`. -/
theorem exists_pslIsometry_eq {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ orientationPreserving) : ∃ a, pslIsometry a = g := by
  obtain ⟨A, rfl⟩ := hg
  exact ⟨(A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ), rfl⟩

/-- The element of `PSL(2, ℂ)` of an orientation preserving isometry, as a homomorphism. -/
def pslOfMem {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hΓ : Γ ≤ orientationPreserving) :
    Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ where
  toFun g := (exists_pslIsometry_eq (hΓ g.2)).choose
  map_one' := pslIsometry_injective_of_moebius <| by
    rw [(exists_pslIsometry_eq (hΓ (1 : Γ).2)).choose_spec, map_one]
    rfl
  map_mul' g g' := pslIsometry_injective_of_moebius <| by
    rw [(exists_pslIsometry_eq (hΓ (g * g').2)).choose_spec, map_mul,
      (exists_pslIsometry_eq (hΓ g.2)).choose_spec, (exists_pslIsometry_eq (hΓ g'.2)).choose_spec]
    rfl

/-- The isometry of the element of an isometry is that isometry. -/
theorem pslIsometry_pslOfMem {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : Γ ≤ orientationPreserving) (g : Γ) : pslIsometry (pslOfMem hΓ g) = g :=
  (exists_pslIsometry_eq (hΓ g.2)).choose_spec

/-- The inclusion of the surface as the fibre at height `0`. -/
def fibreInclusion (φ : S ≃ₜ S) : C(S, MappingTorusB φ) :=
  ⟨fun x => MappingTorusB.mk φ (x, 0),
    (MappingTorusB.continuous_mk φ).comp (continuous_id.prodMk continuous_const)⟩

/-- The end of the lift of the image of a loop is the monodromy of its class. -/
theorem monodromy_fibre (K : CompleteStructure (MappingTorusB φ)) {x₀ : S} {q₀ : UpperHalfSpace}
    (hq : K.proj q₀ = MappingTorusB.mk φ (x₀, 0)) (γ : Path x₀ x₀)
    (L : C(unitInterval, UpperHalfSpace)) (h0 : L 0 = q₀)
    (hL : ∀ t, K.proj (L t) = MappingTorusB.mk φ (γ t, 0)) :
    (K.proj_isQuotientCoveringMap.isCoveringMap.monodromy
      (FundamentalGroup.map (fibreInclusion φ) x₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
      ⟨q₀, hq⟩).1 = L 1 := by
  have h1 : K.proj (L 1) = MappingTorusB.mk φ (x₀, 0) := by rw [hL, γ.target]
  refine congrArg Subtype.val ((K.proj_isQuotientCoveringMap.isCoveringMap.monodromy_eq_of_map_eq
    (ey := ⟨L 1, h1⟩)
    (Path.Homotopic.Quotient.mk (⟨L, h0, rfl⟩ : Path q₀ (L 1))) ?_))
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hL))

/-- Every loop of the fibre lifts from every point over its base point. -/
theorem exists_fibre_lift (K : CompleteStructure (MappingTorusB φ)) {x₀ : S} {q₀ : UpperHalfSpace}
    (hq : K.proj q₀ = MappingTorusB.mk φ (x₀, 0)) (γ : Path x₀ x₀) :
    ∃ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ ∧
      ∀ t, K.proj (L t) = MappingTorusB.mk φ (γ t, 0) := by
  have hc := K.proj_isQuotientCoveringMap.isCoveringMap
  let c : C(unitInterval, MappingTorusB φ) := (fibreInclusion φ).comp γ.toContinuousMap
  have h0 : c 0 = K.proj q₀ := by
    show MappingTorusB.mk φ (γ 0, 0) = _
    rw [γ.source, hq]
  exact ⟨hc.liftPath c q₀ h0, hc.liftPath_zero c q₀ h0,
    fun t => congrFun (hc.liftPath_lifts c q₀ h0) t⟩

/-- A structure with orientation preserving group gives a homomorphism on the fundamental group of
the fibre whose value at a loop is the deck transformation inverse to the one that moves the base
point to the end of the lift of the loop. -/
theorem exists_fibreHom (K : CompleteStructure (MappingTorusB φ))
    (hK : K.Γ ≤ orientationPreserving) {x₀ : S} {q₀ : UpperHalfSpace}
    (hq : K.proj q₀ = MappingTorusB.mk φ (x₀, 0)) :
    ∃ r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      ∀ γ : Path x₀ x₀,
        pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ K.Γ ∧
        ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ →
          (∀ t, K.proj (L t) = MappingTorusB.mk φ (γ t, 0)) →
          L 1 = (pslIsometry (r (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀ := by
  have hp := K.proj_isQuotientCoveringMap
  let e : K.proj ⁻¹' {MappingTorusB.mk φ (x₀, 0)} := ⟨q₀, hq⟩
  let h : FundamentalGroup S x₀ →* K.Γ :=
    ((MulEquiv.inv' K.Γ).symm.toMonoidHom).comp
      ((hp.fundamentalGroupToMulOpposite e).comp (FundamentalGroup.map (fibreInclusion φ) x₀))
  refine ⟨(pslOfMem hK).comp h, fun γ => ⟨?_, fun L h0 hL => ?_⟩⟩
  · rw [MonoidHom.comp_apply, pslIsometry_pslOfMem]
    exact SetLike.coe_mem _
  · rw [MonoidHom.comp_apply, pslIsometry_pslOfMem, ← monodromy_fibre K hq γ L h0 hL]
    set c := FundamentalGroup.map (fibreInclusion φ) x₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    have h1 := hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := c)
    show _ = ((((MulOpposite.unop (hp.fundamentalGroupToMulOpposite e c))⁻¹ : K.Γ) :
      UpperHalfSpace ≃ᵢ UpperHalfSpace))⁻¹ q₀
    rw [InvMemClass.coe_inv, inv_inv]
    exact h1.symm

/-- The orbit space of a conjugate group is the orbit space of the group, through the conjugating
isometry. -/
def orbitConj (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    MulAction.orbitRel.Quotient Γ UpperHalfSpace ≃ₜ
      MulAction.orbitRel.Quotient (Γ.map (MulAut.conj g).toMonoidHom) UpperHalfSpace where
  toFun := Quotient.map g fun p q h => by
    obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    refine MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
      ⟨⟨_, Subgroup.mem_map_of_mem _ γ.2⟩, ?_⟩)
    show g ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g⁻¹ (g q))) = g ((γ : _ ≃ᵢ _) q)
    rw [IsometryEquiv.inv_apply_self]
  invFun := Quotient.map (g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) fun p q h => by
    obtain ⟨⟨_, γ, hγ, rfl⟩, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    refine MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨⟨γ, hγ⟩, ?_⟩)
    show γ (g⁻¹ q) = g⁻¹ (g (γ (g⁻¹ q)))
    rw [IsometryEquiv.inv_apply_self]
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (IsometryEquiv.inv_apply_self g p)
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (IsometryEquiv.apply_inv_self g p)
  continuous_toFun := Continuous.quotient_map' g.continuous _
  continuous_invFun :=
    Continuous.quotient_map' (g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace).continuous _

/-- The structure on the same space whose group is the conjugate by an isometry. -/
def CompleteStructure.moved {X : Type*} [TopologicalSpace X] (K : CompleteStructure X)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : CompleteStructure X :=
  (K.conjugate g).transport (K.homeomorph.trans (orbitConj K.Γ g))

/-- The moved structure has the same projection at the moved points. -/
theorem proj_moved_apply {X : Type*} [TopologicalSpace X] (K : CompleteStructure X)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    (K.moved g).proj (g p) = K.proj p :=
  congrArg K.homeomorph.symm ((orbitConj K.Γ g).symm_apply_apply (Quotient.mk _ p))

end Hyperbolic

end
