/-
The components over a part of a space in a simply connected covering.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FurtherProofs.UniversalPairing.Peripheral
import Canon.Lemmas.TwistedAlexander.LiftedCovering

/-!
# Lifted components and peripheral homomorphisms

Let `p : E → M` be a simply connected covering which is the quotient by a group `G`, so that `G` is
the fundamental group of `M`.  Let `T` be a part of `M`, for example the boundary of a manifold,
and `f` an embedding of a connected space `S` as a component of `T`.  An arc from the base point to
a point of `f S` lifts to `E`, and its end lies in one component of `p ⁻¹' T`.  The elements of `G`
which keep this component are those of the image of the peripheral homomorphism of the arc, and
every point over `f S` lies in a translate of the component.

## Main results

* `UniversalPairing.deckEquiv_eq_peripheral_iff`: peripheral elements and lifts.
* `UniversalPairing.exists_lifted_component`: the component that an arc reaches.
-/

open AlgebraicTopology CategoryTheory Function Set Topology

noncomputable section

namespace UniversalPairing

universe u

variable {E M : Type u} {S : Type*} [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace S]
  [SimplyConnectedSpace E] {G : Type*} [Group G] [MulAction G E] {p : E → M}
  (hq : IsQuotientCoveringMap p G) (e₀ : E)

/-- The element of the group which belongs to a loop, by the lift of the loop. -/
theorem deckEquiv_eq_iff {x : G} {γ : FundamentalGroup M (p e₀)} :
    deckEquiv hq e₀ x = γ ↔ x⁻¹ • e₀ = (hq.isCoveringMap.monodromy γ ⟨e₀, rfl⟩ : E) := by
  refine (MulEquiv.symm_apply_eq (hq.fundamentalGroupEquiv ⟨e₀, rfl⟩)).trans ?_
  exact eq_comm.trans hq.fundamentalGroupToMulOpposite_apply_eq_Iff

/-- **Peripheral elements and lifts.**  An element of the group belongs to the peripheral element
of a loop exactly when its inverse takes the end of the lifted arc to the end of the lifted loop
after it. -/
theorem deckEquiv_eq_peripheral_iff {f : C(S, M)} {s : S} (g : Path (p e₀) (f s)) {x : G}
    (c : FundamentalGroup S s) {e : p ⁻¹' {f s}}
    (he : hq.isCoveringMap.monodromy (.mk g) ⟨e₀, rfl⟩ = e) :
    deckEquiv hq e₀ x = peripheral f g c ↔
      x⁻¹ • (e : E) = (hq.isCoveringMap.monodromy (FundamentalGroup.map f s c) e : E) := by
  have hcov := hq.isCoveringMap
  have h1 : hcov.monodromy (.mk g) (hcov.monodromy (peripheral f g c) ⟨e₀, rfl⟩) =
      hcov.monodromy (FundamentalGroup.map f s c) e := by
    rw [← he, ← hcov.monodromy_trans_apply, ← hcov.monodromy_trans_apply]
    refine congrArg (fun q => hcov.monodromy q ⟨e₀, rfl⟩) ?_
    have h := peripheral_apply f g c
    set v : FundamentalGroupoid.mk (p e₀) ⟶ .mk (f s) := FundamentalGroupoid.fromPath (.mk g)
    change (peripheral f g c).toArrow ≫ v = v ≫ (FundamentalGroup.map f s c).toArrow
    rw [h]
    change (v ≫ _ ≫ inv v) ≫ v = _
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h2 : hcov.monodromy (.mk g) (hq.toPermFiber _ x⁻¹ ⟨e₀, rfl⟩) = hq.toPermFiber _ x⁻¹ e := by
    rw [hq.monodromy_toPermFiber, he]
  rw [deckEquiv_eq_iff, ← h1, ← hq.toPermFiber_apply_apply_coe, ← h2]
  exact ⟨fun h => congrArg _ (congrArg _ (Subtype.ext h)), fun h => congrArg Subtype.val
    ((hcov.monodromy_bijective (.mk g)).1 (Subtype.ext h))⟩

/-- **The component that an arc reaches.**  Let `f` embed a space as a component of `T`.  An arc
from the base point to a point of this component lifts to an arc that reaches a component of the
preimage of `T`.  The elements which keep it are those of the image of the peripheral homomorphism,
and every point over the component of `T` lies in a translate. -/
theorem exists_lifted_component [PathConnectedSpace S] [LocallyPathConnectedSpace S] {f : C(S, M)}
    (hf : IsEmbedding f) {T : Set M} {s : S} (hT : connectedComponentIn T (f s) = range f)
    (g : Path (p e₀) (f s)) :
    ∃ e : E, p e = f s ∧
      (∀ u ∈ connectedComponentIn (p ⁻¹' T) e, ∀ x : G,
        x • u ∈ connectedComponentIn (p ⁻¹' T) e ↔ deckEquiv hq e₀ x ∈ (peripheral f g).range) ∧
      ∀ u, p u ∈ range f → ∃ x : G, x • u ∈ connectedComponentIn (p ⁻¹' T) e := by
  have hcov := hq.isCoveringMap
  have hfT : range f ⊆ T := hT ▸ connectedComponentIn_subset T (f s)
  set e : p ⁻¹' {f s} := hcov.monodromy (.mk g) ⟨e₀, rfl⟩ with he
  have hpe : p e = f s := e.2
  have heT : (e : E) ∈ p ⁻¹' T := hfT ⟨s, hpe.symm⟩
  set C := connectedComponentIn (p ⁻¹' T) (e : E) with hC
  have heC : (e : E) ∈ C := mem_connectedComponentIn heT
  -- the component lies over the image of the embedding
  have hCf : C ⊆ p ⁻¹' range f := by
    rw [← hT, ← image_subset_iff]
    exact (isPreconnected_connectedComponentIn.image p hcov.continuous.continuousOn
      ).subset_connectedComponentIn ⟨e, heC, hpe⟩
      (image_subset_iff.2 (connectedComponentIn_subset _ _))
  have hCeq : C = connectedComponentIn (p ⁻¹' range f) (e : E) :=
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn heC hCf).antisymm
      (connectedComponentIn_mono _ (preimage_mono hfT))
  have hpath : IsPathConnected C := by
    have : LocallyPathConnectedSpace (range f) :=
      hf.toHomeomorph.symm.isOpenEmbedding.locallyPathConnectedSpace
    have := (hcov.restrictPreimage (range f)).locallyPathConnectedSpace
    rw [hCeq, connectedComponentIn_eq_image (hCf heC), ← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent.image continuous_subtype_val
  -- lifts of paths in the space stay in the component
  have hlift : ∀ {t : S} (c : Path s t),
      (hcov.monodromy (.mk (c.map f.continuous)) e : E) ∈ C := fun {t} c => by
    have h0 : (c.map f.continuous) 0 = p e := by simp [hpe]
    refine (isPreconnected_range (hcov.liftPath (c.map f.continuous) e h0).continuous
      ).subset_connectedComponentIn ⟨0, hcov.liftPath_zero ..⟩ (range_subset_iff.2 fun r => ?_)
      ⟨1, rfl⟩
    have h1 : p (hcov.liftPath (c.map f.continuous) e h0 r) = f (c r) :=
      congrFun (hcov.liftPath_lifts _ _ h0) r
    exact hfT ⟨c r, h1.symm⟩
  have hsmul : ∀ (x : G) {u : E}, u ∈ p ⁻¹' T → (x • ·) '' connectedComponentIn (p ⁻¹' T) u =
      connectedComponentIn (p ⁻¹' T) (x • u) := fun x u hu => by
    have := hq.toContinuousConstSMul
    have h := (Homeomorph.smul x : E ≃ₜ E).image_connectedComponentIn hu
    have hpre : (Homeomorph.smul x : E ≃ₜ E) '' (p ⁻¹' T) = p ⁻¹' T := by
      ext v
      rw [Homeomorph.image_eq_preimage_symm]
      change p (x⁻¹ • v) ∈ T ↔ p v ∈ T
      rw [hq.map_smul]
    rwa [hpre] at h
  have hstab : ∀ x : G, x • (e : E) ∈ C ↔ deckEquiv hq e₀ x ∈ (peripheral f g).range := fun x => by
    constructor
    · intro hx
      obtain ⟨Γ, hΓ⟩ := hpath.joinedIn e heC _ hx
      let h := hf.toHomeomorph
      have hcont : Continuous fun r => h.symm ⟨p (Γ r), hCf (hΓ r)⟩ :=
        h.symm.continuous.comp ((hcov.continuous.comp Γ.continuous).subtype_mk _)
      have hc : ∀ (r) (t : S), p (Γ r) = f t → h.symm ⟨p (Γ r), hCf (hΓ r)⟩ = t := fun r t ht =>
        h.symm_apply_eq.2 (Subtype.ext ht)
      let c : Path s s := ⟨⟨_, hcont⟩, hc 0 s (by rw [Γ.source, hpe]),
        hc 1 s (by rw [Γ.target, hq.map_smul, hpe])⟩
      have hm : (hcov.monodromy (.mk (c.map f.continuous)) e : E) = x • (e : E) := by
        refine congrArg Subtype.val (hcov.monodromy_eq_of_map_eq (ex := e)
          (ey := ⟨x • (e : E), (hq.map_smul x).trans hpe⟩) (.mk Γ) ?_)
        refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun r => ?_))
        exact (congrArg Subtype.val (h.apply_symm_apply ⟨p (Γ r), hCf (hΓ r)⟩)).symm
      have h' := (deckEquiv_eq_peripheral_iff hq e₀ g (x := x⁻¹)
        (FundamentalGroup.fromPath (.mk c)) he.symm).2 (by rw [inv_inv]; exact hm.symm)
      rw [map_inv, inv_eq_iff_eq_inv] at h'
      exact h' ▸ inv_mem ⟨_, rfl⟩
    · rintro ⟨c, hc⟩
      have h := (deckEquiv_eq_peripheral_iff hq e₀ g (x := x⁻¹) c⁻¹ he.symm).1 (by
        rw [map_inv, map_inv, hc])
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (c⁻¹).toPath
      rw [inv_inv] at h
      rw [h, ← show FundamentalGroup.fromPath (.mk γ) = c⁻¹ from hγ]
      exact hlift γ
  refine ⟨e, hpe, fun u hu x => ?_, ?_⟩
  · have huT : u ∈ p ⁻¹' T := connectedComponentIn_subset _ _ hu
    have hxu : x • (e : E) ∈ connectedComponentIn (p ⁻¹' T) (x • u) := by
      rw [← hsmul x huT, ← connectedComponentIn_eq hu]
      exact ⟨e, heC, rfl⟩
    rw [← hstab]
    constructor
    · intro h
      rw [hC, connectedComponentIn_eq h]
      exact hxu
    · intro h
      rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hxu]
      exact mem_connectedComponentIn (by rwa [mem_preimage, hq.map_smul])
  · rintro u ⟨t, ht⟩
    let c := PathConnectedSpace.somePath s t
    obtain ⟨x, hx⟩ := hq.apply_eq_iff_mem_orbit.1
      (((hcov.monodromy (.mk (c.map f.continuous)) e).2 : p _ = f t).trans ht)
    exact ⟨x, (show x • u = _ from hx) ▸ hlift c⟩

end UniversalPairing
