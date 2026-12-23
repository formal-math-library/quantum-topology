/-
Finite coverings of closed hyperbolic 3-manifolds.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Covering.SimplyConnectedCover
import Mathlib.GroupTheory.Index

/-!
# Coverings of hyperbolic manifolds and subgroups of the group

Let `S` be a complete hyperbolic structure on `X`, with group `Γ`.

## Main definitions and results

* `Hyperbolic.CompleteStructure.restrict`: the structure of `H³/Δ` for a subgroup `Δ` of `Γ`.
* `Hyperbolic.CompleteStructure.coverMap`: the projection `H³/Δ → X`.
* `Hyperbolic.CompleteStructure.compactSpace_restrict`,
  `Hyperbolic.CompleteStructure.isCoveringMap_coverMap`,
  `Hyperbolic.CompleteStructure.finite_preimage_coverMap`: for `X` compact and `Δ` of finite
  index the space `H³/Δ` is compact and covers `X` with finitely many sheets.
* `Hyperbolic.CompleteStructure.exists_covering_of_finiteIndex`: a subgroup of finite index of
  `π₁` is the fundamental group of such a covering.
* `Hyperbolic.CompleteStructure.exists_completeStructure_of_isCoveringMap`: a connected covering
  space carries a structure whose group is a subgroup of `Γ`, of finite index when the fibres
  are finite.
-/

open Set Metric Topology

noncomputable section

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
  {Δ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The orbit space of hyperbolic space by a subgroup of the group of a complete structure, with
the structure given by this subgroup. -/
def restrict (hle : Δ ≤ S.Γ) :
    CompleteStructure (MulAction.orbitRel.Quotient Δ UpperHalfSpace) where
  Γ := Δ
  free g hg := S.free g (hle hg)
  properlyDiscontinuous c r :=
    (S.properlyDiscontinuous c r).subset fun _ hg => ⟨hle hg.1, hg.2⟩
  homeomorph := Homeomorph.refl _

/-- The projection from the orbit space of a subgroup onto the space of the structure. -/
def coverMap (hle : Δ ≤ S.Γ) : MulAction.orbitRel.Quotient Δ UpperHalfSpace → X :=
  Quotient.lift S.proj fun a b h => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    exact (congrArg S.proj hg).symm.trans (S.proj_apply_of_mem (hle g.2) b)

/-- The projection of the intermediate orbit space, after that of hyperbolic space, is the
projection of the structure. -/
theorem coverMap_proj (hle : Δ ≤ S.Γ) (p : UpperHalfSpace) :
    S.coverMap hle ((S.restrict hle).proj p) = S.proj p :=
  rfl

/-- The projection of the intermediate orbit space is continuous. -/
theorem continuous_coverMap (hle : Δ ≤ S.Γ) : Continuous (S.coverMap hle) :=
  (S.restrict hle).proj_isQuotientCoveringMap.toIsQuotientMap.continuous_iff.2 S.proj_continuous

/-- The projection of the intermediate orbit space is onto. -/
theorem surjective_coverMap (hle : Δ ≤ S.Γ) : Function.Surjective (S.coverMap hle) := fun x => by
  obtain ⟨p, rfl⟩ := S.proj_surj x
  exact ⟨(S.restrict hle).proj p, rfl⟩

/-- The projection of the intermediate orbit space is a local homeomorphism. -/
theorem isLocalHomeomorph_coverMap (hle : Δ ≤ S.Γ) : IsLocalHomeomorph (S.coverMap hle) := by
  refine IsLocalHomeomorph.mk _ fun y => ?_
  obtain ⟨p, rfl⟩ := (S.restrict hle).proj_surj y
  obtain ⟨e, hp, he⟩ := (S.restrict hle).proj_isCoveringMap.isLocalHomeomorph p
  obtain ⟨e', hp', he'⟩ := S.proj_isCoveringMap.isLocalHomeomorph p
  refine ⟨e.symm.trans e', ?_, fun z hz => ?_⟩
  · rw [he, OpenPartialHomeomorph.trans_source]
    refine ⟨e.map_source hp, ?_⟩
    show e.symm (e p) ∈ e'.source
    rwa [e.left_inv hp]
  · show S.coverMap hle z = e' (e.symm z)
    conv_lhs => rw [← e.right_inv hz.1]
    rw [← he, S.coverMap_proj hle, he']

/-- Finitely many translations bring every element of the group into a subgroup of finite
index. -/
theorem exists_finite_transversal (hfin : (Δ.subgroupOf S.Γ).FiniteIndex) :
    ∃ R : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace), R.Finite ∧ R ⊆ S.Γ ∧
      ∀ g ∈ S.Γ, ∃ r ∈ R, g * r⁻¹ ∈ Δ := by
  let rep : S.Γ ⧸ Δ.subgroupOf S.Γ → (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    fun c => ((c.out : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹
  have : Finite (S.Γ ⧸ Δ.subgroupOf S.Γ) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨range rep, finite_range _, ?_, fun g hg => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact S.Γ.inv_mem (c.out).2
  · set a : S.Γ := ⟨g, hg⟩⁻¹ with ha
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Δ.subgroupOf S.Γ) a
    refine ⟨_, ⟨QuotientGroup.mk a, rfl⟩, ?_⟩
    have : g * (rep (QuotientGroup.mk a))⁻¹ = ((h : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) := by
      show g * (((QuotientGroup.mk a : S.Γ ⧸ Δ.subgroupOf S.Γ).out : S.Γ) :
        UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹⁻¹ = _
      rw [hh, inv_inv, ha]
      simp [← mul_assoc]
    rw [this]
    exact h.2

/-- A subgroup of finite index of a cocompact group is cocompact. -/
theorem compactSpace_restrict [CompactSpace X] (hle : Δ ≤ S.Γ)
    (hfin : (Δ.subgroupOf S.Γ).FiniteIndex) :
    CompactSpace (MulAction.orbitRel.Quotient Δ UpperHalfSpace) := by
  have : ProperSpace UpperHalfSpace := inferInstance
  let o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le o
  obtain ⟨R, hR, -, hRΔ⟩ := S.exists_finite_transversal hfin
  refine ⟨?_⟩
  have hK : IsCompact (⋃ r ∈ R, closedBall (r o) D) :=
    hR.isCompact_biUnion fun r _ => isCompact_closedBall _ _
  convert! hK.image (S.restrict hle).proj_continuous using 1
  refine (eq_univ_of_forall fun y => ?_).symm
  obtain ⟨p, rfl⟩ := (S.restrict hle).proj_surj y
  obtain ⟨g, hg⟩ := hD p
  obtain ⟨r, hr, hgr⟩ := hRΔ g.1 g.2
  refine ⟨(g.1 * r⁻¹)⁻¹ p, mem_iUnion₂.2 ⟨r, hr, ?_⟩,
    (S.restrict hle).proj_apply_of_mem (Δ.inv_mem hgr) p⟩
  rw [mem_closedBall]
  refine le_trans (le_of_eq ?_) hg
  conv_rhs => rw [← (g.1 * r⁻¹)⁻¹.dist_eq]
  congr 1
  show r o = ((g.1 * r⁻¹)⁻¹ * g.1) o
  simp [mul_inv_rev]

/-- The orbit space of a subgroup of finite index covers the space of the structure. -/
theorem isCoveringMap_coverMap [CompactSpace X] (hle : Δ ≤ S.Γ)
    (hfin : (Δ.subgroupOf S.Γ).FiniteIndex) : IsCoveringMap (S.coverMap hle) := by
  have := S.compactSpace_restrict hle hfin
  have := S.t2Space_and_secondCountableTopology.1
  have := (S.restrict hle).t2Space_and_secondCountableTopology.1
  exact isLocalHomeomorph_iff_isCoveringMap.1 (S.isLocalHomeomorph_coverMap hle)

/-- The covering by the orbit space of a subgroup of finite index has finitely many sheets. -/
theorem finite_preimage_coverMap (hle : Δ ≤ S.Γ) (hfin : (Δ.subgroupOf S.Γ).FiniteIndex)
    (x : X) : (S.coverMap hle ⁻¹' {x}).Finite := by
  obtain ⟨R, hR, -, hRΔ⟩ := S.exists_finite_transversal hfin
  obtain ⟨p, rfl⟩ := S.proj_surj x
  refine (hR.image fun r => (S.restrict hle).proj (r p)).subset fun y hy => ?_
  obtain ⟨q, rfl⟩ := (S.restrict hle).proj_surj y
  obtain ⟨g, hg, hgq⟩ := S.proj_eq_iff_exists_mem.1 (hy : S.proj q = S.proj p).symm
  obtain ⟨r, hr, hgr⟩ := hRΔ g hg
  refine ⟨r, hr, ?_⟩
  dsimp only
  rw [← (S.restrict hle).proj_apply_of_mem hgr (r p), ← hgq]
  simp [← IsometryEquiv.mul_apply]

/-- **Finite coverings from subgroups of finite index.** For a closed hyperbolic 3-manifold,
every subgroup of finite index of the fundamental group is isomorphic to the fundamental group
of a connected, compact covering space with finitely many sheets, itself hyperbolic, at a point
over the base point; the group of its structure is a subgroup of finite index of that of the
manifold. -/
theorem exists_covering_of_finiteIndex [CompactSpace X] (x : X)
    (H : Subgroup (FundamentalGroup X x)) [hH : H.FiniteIndex] :
    ∃ (M' : Type) (_ : TopologicalSpace M') (p : M' → X) (S' : CompleteStructure M') (x' : M'),
      ConnectedSpace M' ∧ CompactSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ y, (p ⁻¹' {y}).Finite) ∧ p x' = x ∧ S'.Γ ≤ S.Γ ∧ (S'.Γ.subgroupOf S.Γ).FiniteIndex ∧
          Nonempty (H ≃* FundamentalGroup M' x') := by
  obtain ⟨e⟩ := S.nonempty_mulEquiv_fundamentalGroup x
  set D : Subgroup S.Γ := H.map (e : FundamentalGroup X x →* S.Γ)
  have hle : D.map S.Γ.subtype ≤ S.Γ := Subgroup.map_subtype_le D
  have hD : (D.map S.Γ.subtype).subgroupOf S.Γ = D :=
    Subgroup.comap_map_eq_self_of_injective Subtype.val_injective D
  have hfin : ((D.map S.Γ.subtype).subgroupOf S.Γ).FiniteIndex := by
    rw [hD, Subgroup.finiteIndex_iff, Subgroup.index_map_equiv]
    exact hH.index_ne_zero
  obtain ⟨x', hx'⟩ := S.surjective_coverMap hle x
  refine ⟨_, inferInstance, S.coverMap hle, S.restrict hle, x', (S.restrict hle).connectedSpace,
    S.compactSpace_restrict hle hfin, S.isCoveringMap_coverMap hle hfin,
    S.surjective_coverMap hle, S.finite_preimage_coverMap hle hfin, hx', hle, hfin, ?_⟩
  obtain ⟨e'⟩ := (S.restrict hle).nonempty_mulEquiv_fundamentalGroup x'
  exact ⟨((H.equivMapOfInjective _ e.injective).trans
    (D.equivMapOfInjective _ Subtype.val_injective)).trans e'.symm⟩

/-- **Coverings of hyperbolic manifolds are hyperbolic.** A connected covering space of a space
with a complete hyperbolic structure has one, whose group is a subgroup of the group of the
structure, compatibly with the two projections; the subgroup has finite index when the fibres
are finite. -/
theorem exists_completeStructure_of_isCoveringMap {X' : Type*} [TopologicalSpace X']
    [ConnectedSpace X'] {p : X' → X} (hp : IsCoveringMap p) :
    ∃ S' : CompleteStructure X', S'.Γ ≤ S.Γ ∧ (∀ z, p (S'.proj z) = S.proj z) ∧
      ((∀ x, (p ⁻¹' {x}).Finite) → (S'.Γ.subgroupOf S.Γ).FiniteIndex) := by
  have : LocallyPathConnectedSpace UpperHalfSpace :=
    UpperHalfSpace.isOpenEmbedding_coords.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace X :=
    S.proj_isQuotientCoveringMap.toIsQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace X' := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have : PathConnectedSpace X' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨e₀, he₀⟩ : ∃ e₀, p e₀ = S.proj o := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty X')
    obtain ⟨z₀, hz₀⟩ := S.proj_surj (p y₀)
    let γ := PathConnectedSpace.somePath z₀ o
    obtain ⟨Γ', hΓ⟩ := hp.exists_path_lifts
      ((⟨S.proj, S.proj_continuous⟩ : C(UpperHalfSpace, X)).comp γ.toContinuousMap) y₀
      (by simp [hz₀])
    exact ⟨Γ' 1, by simpa using congrFun hΓ.1 1⟩
  obtain ⟨q, ⟨-, hq⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (⟨S.proj, S.proj_continuous⟩ : C(UpperHalfSpace, X)) o e₀ he₀
  have hpq : ∀ z, p (q z) = S.proj z := congrFun hq
  have hloc : IsLocalHomeomorph q := by
    refine IsLocalHomeomorph.of_comp (g := p) ?_ hp.isLocalHomeomorph q.continuous
    rw [hq]
    exact S.proj_isCoveringMap.isLocalHomeomorph
  have hsurj : Function.Surjective q := fun y => by
    let γ := PathConnectedSpace.somePath (q o) y
    obtain ⟨L, hL, hL0⟩ := S.proj_isCoveringMap.exists_path_lifts
      ((⟨p, hp.continuous⟩ : C(X', X)).comp γ.toContinuousMap) o (by simp [hpq])
    refine ⟨L 1, ?_⟩
    have heq : (q ∘ L : unitInterval → X') = γ := by
      refine hp.eq_of_comp_eq (q.continuous.comp L.continuous) γ.continuous ?_ 0 ?_
      · funext t
        simpa [hpq] using congrFun hL t
      · simp [hL0]
    simpa using congrFun heq 1
  let Δ' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    { carrier := {g | g ∈ S.Γ ∧ ∀ z, q (g z) = q z}
      mul_mem' := fun {a b} ha hb => ⟨S.Γ.mul_mem ha.1 hb.1, fun z =>
        (ha.2 (b z)).trans (hb.2 z)⟩
      one_mem' := ⟨S.Γ.one_mem, fun _ => rfl⟩
      inv_mem' := fun {a} ha => ⟨S.Γ.inv_mem ha.1, fun z => by
        rw [← ha.2 (a⁻¹ z), IsometryEquiv.apply_inv_self]⟩ }
  have hle : Δ' ≤ S.Γ := fun _ hg => hg.1
  -- two points with the same image differ by an element of the subgroup
  have hfib : ∀ a b, q a = q b → ∃ g ∈ Δ', g b = a := fun a b h => by
    obtain ⟨g, hg, hgb⟩ := S.proj_eq_iff_exists_mem.1
      ((hpq b).symm.trans ((congrArg p h.symm).trans (hpq a)))
    refine ⟨g, ⟨hg, fun z => ?_⟩, hgb⟩
    refine congrFun (hp.eq_of_comp_eq (q.continuous.comp g.continuous) q.continuous ?_ b ?_) z
    · funext z
      simp only [Function.comp_apply, hpq]
      exact S.proj_apply_of_mem hg z
    · simp [hgb, h]
  let φ : MulAction.orbitRel.Quotient Δ' UpperHalfSpace → X' :=
    Quotient.lift q fun a b h => by
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
      exact (congrArg q hg).symm.trans (g.2.2 b)
  have hproj : ∀ z, φ ((S.restrict hle).proj z) = q z := fun _ => rfl
  have hφc : Continuous φ :=
    (S.restrict hle).proj_isQuotientCoveringMap.toIsQuotientMap.continuous_iff.2 q.continuous
  have hφi : Function.Injective φ := fun a b h => by
    obtain ⟨a, rfl⟩ := (S.restrict hle).proj_surj a
    obtain ⟨b, rfl⟩ := (S.restrict hle).proj_surj b
    obtain ⟨g, hg, hgb⟩ := hfib a b h
    rw [← hgb]
    exact (S.restrict hle).proj_apply_of_mem hg b
  have hφs : Function.Surjective φ := fun y => (hsurj y).elim fun z hz =>
    ⟨(S.restrict hle).proj z, (hproj z).trans hz⟩
  have hφo : IsOpenMap φ := fun U hU => by
    rw [show φ '' U = q '' ((S.restrict hle).proj ⁻¹' U) by
      conv_lhs => rw [← image_preimage_eq U (S.restrict hle).proj_surj, image_image]
      exact image_congr fun z _ => hproj z]
    exact hloc.isOpenMap _ (hU.preimage (S.restrict hle).proj_continuous)
  let Φ : MulAction.orbitRel.Quotient Δ' UpperHalfSpace ≃ₜ X' :=
    (Equiv.ofBijective φ ⟨hφi, hφs⟩).toHomeomorphOfContinuousOpen hφc hφo
  refine ⟨(S.restrict hle).transport Φ.symm, hle, fun z => ?_, fun hfinite => ?_⟩
  · show p (Φ ((S.restrict hle).homeomorph.symm (Quotient.mk _ z))) = S.proj z
    exact hpq z
  · -- the cosets inject into the fibre over `S.proj o`
    have := (hfinite (S.proj o)).to_subtype
    rw [transport_Γ]
    change (Δ'.subgroupOf S.Γ).FiniteIndex
    let ψ : S.Γ ⧸ Δ'.subgroupOf S.Γ → p ⁻¹' {S.proj o} := Quotient.lift
      (fun g : S.Γ => ⟨q ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ o),
        (hpq _).trans (S.proj_apply_of_mem (S.Γ.inv_mem g.2) o)⟩) fun a b h => by
        have h' : a⁻¹ * b ∈ Δ'.subgroupOf S.Γ := QuotientGroup.leftRel_apply.1 h
        refine Subtype.ext ?_
        show q ((a : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ o) =
          q ((b : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ o)
        refine Eq.trans ?_ (h'.2 _)
        simp [← IsometryEquiv.mul_apply, mul_assoc]
    have hψ : Function.Injective ψ := by
      intro a b
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b =>
          intro h
          obtain ⟨g, hg, hgb⟩ := hfib _ _ (congrArg Subtype.val h)
          refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
          have : (g * (b : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹)⁻¹ * (a : UpperHalfSpace ≃ᵢ
              UpperHalfSpace)⁻¹ = 1 := by
            refine S.free _ (S.Γ.mul_mem (S.Γ.inv_mem (S.Γ.mul_mem hg.1 (S.Γ.inv_mem b.2)))
              (S.Γ.inv_mem a.2)) o ?_
            rw [IsometryEquiv.mul_apply, ← hgb, mul_inv_rev, inv_inv, IsometryEquiv.mul_apply,
              IsometryEquiv.inv_apply_self, IsometryEquiv.apply_inv_self]
          have hg' : g * (b : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ =
              (a : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ := inv_mul_eq_one.1 this
          have : g = ((a⁻¹ * b : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) := by
            rw [eq_mul_of_mul_inv_eq hg']; simp
          rwa [← this]
    have := Finite.of_injective ψ hψ
    exact Subgroup.finiteIndex_of_finite_quotient

end Hyperbolic.CompleteStructure
