/-
The rho invariant under homeomorphisms, changes of the base point and changes of the group.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cocycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.Independence
import Canon.Lemmas.FurtherTheory.RhoInvariant.Subgroup

/-!
# The rho invariant of a covering

The rho invariant is carried along by a homeomorphism that carries fundamental cycles to
fundamental cycles, does not depend on the base point, and is the same for two homomorphisms onto
PTFA groups with the same kernel.  So a homeomorphism that reverses the orientation makes it zero
if the kernel is characteristic.

## Main results

* `FurtherTheory.Rho.isRhoInvariant_of_homeomorph`: homeomorphisms.
* `FurtherTheory.Rho.isRhoInvariant_comp_basePoint`: the base point.
* `FurtherTheory.Rho.isRhoInvariant_of_ker_eq`: the kernel determines the invariant.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour FarTopology.Rho
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Rho

section Paths

variable {M : Type} [TopologicalSpace M] {Γ : Type} [Group Γ]

/-- A cocycle inducing a homomorphism at one end of a path induces at the other end the
homomorphism carried along the path, up to conjugation by the value of the path. -/
theorem inducesHom_basePoint {a : singularCochain M Γ 1} (ha : IsGroupCocycle a) {x y : M}
    (p : Path x y) {φ : FundamentalGroup M x →* Γ} (h : InducesHom a x φ) :
    InducesHom a y ((MulAut.conj (a (ofPath p))⁻¹).toMonoidHom.comp
      (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom)) := fun γ => by
  have hA := InfiniteRank.isCocycle_of_isGroupCocycle ha
  have h1 := h ((p.trans γ).trans p.symm)
  rw [pathSimplex_eq_ofPath, hA.ofPath_trans, hA.ofPath_trans, hA.ofPath_symm] at h1
  rw [pathSimplex_eq_ofPath]
  have h2 : (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
      (FundamentalGroup.fromPath ⟦γ⟧) = FundamentalGroup.fromPath ⟦(p.trans γ).trans p.symm⟧ := by
    refine (MulEquiv.symm_apply_eq _).2 ?_
    let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦p⟧
    let G : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y := ⟦γ⟧
    change G = Groupoid.inv P ≫ ((P ≫ G) ≫ Groupoid.inv P) ≫ P
    simp
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, h2]
  rw [← inv_inj, inv_inv] at h1
  rw [← h1]
  group

end Paths

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {Γ : Type} [Group Γ] {ρ : ℝ}

/-- **Homeomorphisms** that carry the fundamental cycles of one orientation to those of another
carry the rho invariants. -/
theorem isRhoInvariant_of_homeomorph (h : M ≃ₜ N) {o' : Manifold.Orientation (𝓡 3) N}
    (hh : ∀ z : singularChain M 3, Manifold.IsFundamentalCycle o z →
      Manifold.IsFundamentalCycle o' (singularChainPush 3 (h : C(M, N)) z))
    {x : M} {φ : FundamentalGroup N (h x) →* Γ}
    (H : IsRhoInvariant o (φ.comp (FundamentalGroup.map (h : C(M, N)) x)) ρ) :
    IsRhoInvariant o' φ ρ := by
  obtain ⟨hMc, V, _, i, zM, z, b, a, hV, hc, hi, hr, hzM, hz, hb, hd, ha, hx, hs⟩ := H
  have e : (i.comp (h.symm : C(N, M))).comp (h : C(M, N)) = i :=
    ContinuousMap.ext fun y => congrArg i (h.symm_apply_apply y)
  refine ⟨h.surjective.connectedSpace h.continuous, V, inferInstance, i.comp (h.symm : C(N, M)),
    singularChainPush 3 (h : C(M, N)) zM, z, b, a, hV, hc, hi.comp h.symm.isEmbedding, ?_, hh zM hzM,
    hz, hb, ?_, ha, fun γ => ?_, hs⟩
  · rw [← hr]
    exact h.symm.surjective.range_comp i
  · refine hd.trans (congrArg (· + singularChainBoundary V 4 b) ?_)
    change singularChainPush 3 i zM = singularChainPush 3 _ (singularChainPush 3 _ zM)
    rw [← singularChainPush_comp, e]
  · let γ' : Path x x := (γ.map h.symm.continuous).cast (h.symm_apply_apply x).symm
      (h.symm_apply_apply x).symm
    have h1 : γ'.map h.continuous = γ := Path.ext (funext fun t => h.apply_symm_apply (γ t))
    refine (congrArg a ?_).trans ((hx γ').trans (congrArg (fun g => (φ g)⁻¹) ?_))
    · exact ext_toMap fun s => rfl
    · exact congrArg (fun p => FundamentalGroup.fromPath ⟦p⟧) h1

/-- A homeomorphism under which only fundamental cycles of `o` go to fundamental cycles of `o'`
carries the rho invariants back. -/
theorem isRhoInvariant_comp_homeomorph (h : M ≃ₜ N) {o' : Manifold.Orientation (𝓡 3) N}
    (hh : ∀ z : singularChain M 3, Manifold.IsFundamentalCycle o'
      (singularChainPush 3 (h : C(M, N)) z) → Manifold.IsFundamentalCycle o z)
    {x : M} {φ : FundamentalGroup N (h x) →* Γ} (H : IsRhoInvariant o' φ ρ) :
    IsRhoInvariant o (φ.comp (FundamentalGroup.map (h : C(M, N)) x)) ρ := by
  obtain ⟨hNc, V, _, i, zN, z, b, a, hV, hc, hi, hr, hzN, hz, hb, hd, ha, hx, hs⟩ := H
  have e : singularChainPush 3 (h : C(M, N)) (singularChainPush 3 (h.symm : C(N, M)) zN) = zN := by
    rw [← singularChainPush_comp, show (h : C(M, N)).comp (h.symm : C(N, M)) = ContinuousMap.id N
      from ContinuousMap.ext h.apply_symm_apply]
    exact Finsupp.mapDomain_id
  refine ⟨h.symm.surjective.connectedSpace h.symm.continuous, V, inferInstance,
    i.comp (h : C(M, N)), singularChainPush 3 (h.symm : C(N, M)) zN, z, b, a, hV, hc,
    hi.comp h.isEmbedding, ?_, hh _ (e.symm ▸ hzN), hz, hb, ?_, ha, fun γ => ?_, hs⟩
  · rw [← hr]
    exact h.surjective.range_comp i
  · refine hd.trans (congrArg (· + singularChainBoundary V 4 b) ?_)
    change singularChainPush 3 i zN = singularChainPush 3 _ (singularChainPush 3 _ zN)
    rw [singularChainPush_comp, e]
  · exact (congrArg a (ext_toMap fun s => rfl)).trans (hx (γ.map h.continuous))

/-- **The base point.**  The rho invariant is the same for the homomorphism carried along a
path. -/
theorem isRhoInvariant_comp_basePoint {x y : M} (p : Path x y) {φ : FundamentalGroup M x →* Γ}
    (H : IsRhoInvariant o φ ρ) :
    IsRhoInvariant o
      (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom) ρ := by
  obtain ⟨hMc, V, _, i, zM, z, b, a, hV, hc, hi, hr, hzM, hz, hb, hd, ha, hx, s, s₀, hs, h⟩ := H
  have key := isRhoInvariant_comp (j := (MulAut.conj (a ((TopCat.toSSet.map (TopCat.ofHom i)).app
    (op ⦋1⦌) (ofPath p)))).toMonoidHom) (MulAut.conj _).injective hs.1
    (show IsRhoInvariant o _ ρ from ⟨hMc, V, inferInstance, i, zM, z, b, a, hV, hc, hi, hr, hzM, hz,
      hb, hd, ha, inducesHom_basePoint (isGroupCocycle_pullCochain ha i) p hx, s, s₀, hs, h⟩)
  convert key using 1
  refine MonoidHom.ext fun g => ?_
  simp [mul_assoc]

/-- A subgroup of a PTFA group is PTFA, read through an injective homomorphism. -/
theorem isPolyTorsionFreeAbelian_of_injective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Injective f) (h : Group.IsPolyTorsionFreeAbelian H) :
    Group.IsPolyTorsionFreeAbelian G := by
  obtain ⟨m, S, h0, hm, hS⟩ := h
  refine ⟨m, fun i => (S i).comap f, by simp [h0], ?_, fun i hi => ?_⟩
  · simpa [hm, MonoidHom.comap_bot] using (MonoidHom.ker_eq_bot_iff f).2 hf
  · obtain ⟨h1, h2, h3⟩ := hS i hi
    refine ⟨Subgroup.comap_mono h1, fun x hx y hy => ?_, fun x hx n hn hxn => ?_⟩
    · simpa using h2 (f x) hx (f y) hy
    · exact h3 (f x) hx n hn (by simpa using hxn)

/-- **The kernel.**  Two homomorphisms with one kernel, the first onto its group, have the same
rho invariant. -/
theorem isRhoInvariant_of_ker_eq {x : M} {H : Type} [Group H]
    (hH : Group.IsPolyTorsionFreeAbelian H) {φ : FundamentalGroup M x →* Γ}
    {ψ : FundamentalGroup M x →* H} (hφ : Surjective φ) (hker : φ.ker = ψ.ker)
    (h : IsRhoInvariant o φ ρ) : IsRhoInvariant o ψ ρ := by
  let j : Γ →* H := φ.liftOfSurjective hφ ⟨ψ, hker.le⟩
  have hj : j.comp φ = ψ := φ.liftOfRightInverse_comp _ _ _
  rw [← hj]
  refine isRhoInvariant_comp ((injective_iff_map_eq_one j).2 fun g hg => ?_) hH h
  obtain ⟨p, rfl⟩ := hφ g
  have hp : p ∈ ψ.ker := by
    rw [← hj]
    exact hg
  rw [← hker] at hp
  exact hp

/-- A homeomorphism induces an isomorphism of the fundamental groups. -/
theorem bijective_fundamentalGroupMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (x : X) : Bijective (FundamentalGroup.map (h : C(X, Y)) x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h.toHomotopyEquiv
  exact ⟨fun p q hpq => E.functor.map_injective hpq, E.functor.map_surjective⟩

/-- **Amphichiral manifolds.**  If a homeomorphism of the 3-manifold reverses the orientation, a
homomorphism onto a group with characteristic kernel has the same rho invariant for both
orientations. -/
theorem isRhoInvariant_neg_of_reversing (h : M ≃ₜ M)
    (hh : ∀ z : singularChain M 3, Manifold.IsFundamentalCycle o z →
      Manifold.IsFundamentalCycle (-o) (singularChainPush 3 (h : C(M, M)) z))
    {x : M} {φ : FundamentalGroup M x →* Γ} (hφ : Surjective φ) [hker : φ.ker.Characteristic]
    (H : IsRhoInvariant o φ ρ) : IsRhoInvariant (-o) φ ρ := by
  have hΓ : Group.IsPolyTorsionFreeAbelian Γ := by
    obtain ⟨-, V, _, i, zM, z, b, a, -, -, -, -, -, -, -, -, -, -, s, s₀, hs, -⟩ := H
    exact hs.1
  have : ConnectedSpace M := H.1
  have : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  let e := MulEquiv.ofBijective _ (bijective_fundamentalGroupMap h x)
  let p := PathConnectedSpace.somePath (h x) x
  have h1 : IsRhoInvariant (-o) (φ.comp e.symm.toMonoidHom) ρ :=
    isRhoInvariant_of_homeomorph h hh (by
      convert H using 1
      refine MonoidHom.ext fun g => congrArg φ (e.symm_apply_apply g))
  have h2 := isRhoInvariant_comp_basePoint p h1
  let c := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.trans e.symm
  refine isRhoInvariant_of_ker_eq hΓ (φ := φ.comp c.toMonoidHom) (hφ.comp c.surjective) ?_ h2
  rw [← hker.fixed c]
  rfl

end FurtherTheory.Rho

end
