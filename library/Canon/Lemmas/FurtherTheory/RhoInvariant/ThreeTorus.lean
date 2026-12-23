/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.CompactSignature
import Canon.Lemmas.FurtherTheory.RhoInvariant.Homeomorph
import Canon.Lemmas.FurtherTheory.RhoInvariant.ThreeTorusGroup
import Canon.Lemmas.FurtherTheory.RhoInvariant.ThreeTorusSignature
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.TopManifold.ProjectivePlaneCyclicSignature

/-!
# The rho invariant of the 3-torus

Let `φ` be a homomorphism of the fundamental group `ℤ³` of the 3-torus to a PTFA group.  If `φ` is
trivial on the first or on the last circle, it extends over the product of a disc with `T²`, and the
rho invariant is zero.  Otherwise the first generator goes to a commutator in a bigger PTFA group,
and `φ` extends over the product of a torus with a hole with `T²`.  The twisted signature is zero,
as the product turns about its last circle.  The ordinary one is zero, because the homomorphism of
`ℤ³` to `ℤ` by the last winding number extends over both products, with rho invariant minus the
ordinary signature by the one and zero by the other.

## Main results

* `FurtherTheory.RhoInvariant.exists_isRhoInvariant_threeTorus`: every homomorphism to a PTFA group
  has the rho invariant zero in a bigger PTFA group.
* `FurtherTheory.RhoInvariant.isRhoInvariant_threeTorus_eq_zero`: there is no other value.
-/

open Set Topology CategoryTheory Simplicial Opposite AlgebraicTopology
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open Manifold (FlatTorus)
open Manifold.FlatTorus (coordLoop windingEquiv windingEquiv_coordLoop)
open Multiplicative (ofAdd toAdd)
open FurtherTheory.Rho (exists_isEquivariantL2Signature isRhoInvariant_unique)
open FundamentalGroup (puncturedTorus puncturedTorusBoundary fromPath)
open scoped Manifold

noncomputable section

namespace FurtherTheory.RhoInvariant

section Piece

variable {P : Set (Circle × Circle)}

/-- **The rho invariant by a piece**: the 3-torus bounds the piece, and its rho invariant over a
system on the piece is the difference of the two signatures of one fundamental cycle. -/
theorem exists_cycle_torusPiece [PathConnectedSpace P]
    (hf : ∀ x ∈ frontier P, TopManifold.IsFlatSideAt 1 P x)
    (hP : frontier P = range edgeCircle) (hc : IsClosed P)
    (o : Manifold.Orientation (𝓡 3) (FlatTorus 3)) :
    ∃ z : singularChain (P × FlatTorus 2) 4,
      singularChainBoundary (P × FlatTorus 2) 4 z ∈
        singularChainsIn (P × FlatTorus 2) (boundary 4 (P × FlatTorus 2)) 3 ∧
      ∀ {Γ : Type} [Group Γ] {a : singularCochain (P × FlatTorus 2) Γ 1}
        {φ : FundamentalGroup (FlatTorus 3) 0 →* Γ} {s s₀ : ℝ}, IsGroupCocycle a →
        InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom (torusEdge hP hc))).app
          (op ⦋1⦌) σ)) 0 φ →
        IsEquivariantL2Signature a z s → IsEquivariantL2Signature (fun _ => (1 : Unit)) z s₀ →
        IsRhoInvariant o φ (s - s₀) := by
  have := Manifold.FlatTorus.pathConnectedSpace 2
  have := Manifold.FlatTorus.pathConnectedSpace 3
  have : CompactSpace P := isCompact_iff_compactSpace.1 hc.isCompact
  have hV := isTopologicalManifold_torusPiece hf
  obtain ⟨μ⟩ := nonempty_orientation_torusPiece hf
  obtain ⟨zM, hzM⟩ :=
    Manifold.exists_isFundamentalCycle_of_compactSpace o finrank_euclideanSpace_fin
  obtain ⟨z, b, hz, hb, hzb⟩ := FarTopology.Rho.exists_boundingCycle hV μ
    (isEmbedding_torusEdge hP hc) (range_torusEdge hP hc hf) hzM
  exact ⟨z, hz.1, fun ha hφ hs hs₀ => ⟨inferInstance, _, inferInstance, torusEdge hP hc, zM, z, b,
    _, hV, inferInstance, isEmbedding_torusEdge hP hc, range_torusEdge hP hc hf, hzM, hz, hb, hzb,
    ha, hφ, _, _, hs, hs₀, rfl⟩⟩

/-- The winding numbers of the loops of a piece in `T²`. -/
def pieceWinding (hP : frontier P = range edgeCircle) (hc : IsClosed P) :
    FundamentalGroup (P × FlatTorus 2) (torusEdge hP hc 0) →* (Fin 2 → Multiplicative ℤ) :=
  (windingEquiv 2).toMonoidHom.comp (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ _)

/-- On the boundary they are the last two winding numbers. -/
theorem pieceWinding_map (hP : frontier P = range edgeCircle) (hc : IsClosed P)
    (γ : FundamentalGroup (FlatTorus 3) 0) (k : Fin 2) :
    pieceWinding hP hc (FundamentalGroup.map (torusEdge hP hc) 0 γ) k =
      windingEquiv 3 γ k.succ := by
  obtain ⟨γ, rfl⟩ : ∃ p : Path (0 : FlatTorus 3) 0, fromPath (Path.Homotopic.Quotient.mk p) = γ :=
    Quotient.exists_rep (FundamentalGroup.toPath γ)
  rfl

/-- The last winding number comes from a system on each piece. -/
theorem exists_system_last [PathConnectedSpace P] (hP : frontier P = range edgeCircle)
    (hc : IsClosed P) : ∃ a : singularCochain (P × FlatTorus 2) (Multiplicative ℤ) 1,
      IsGroupCocycle a ∧
      InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom (torusEdge hP hc))).app
        (op ⦋1⦌) σ)) 0 ((Pi.evalMonoidHom (fun _ : Fin 3 => Multiplicative ℤ) 2).comp
          (windingEquiv 3).toMonoidHom) := by
  have := Manifold.FlatTorus.pathConnectedSpace 2
  obtain ⟨a, ha, h⟩ := FarTopology.Rho.exists_isGroupCocycle_inducesHom (torusEdge hP hc) 0
    ((Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative ℤ) 1).comp (pieceWinding hP hc))
  refine ⟨a, ha, ?_⟩
  convert h using 1
  exact MonoidHom.ext fun γ => (pieceWinding_map hP hc γ 1).symm

end Piece

/-- The vectors with first coordinate `1`. -/
def lastCoordinates : (Fin 2 → Multiplicative ℤ) →* (Fin 3 → Multiplicative ℤ) where
  toFun n := Fin.cons 1 n
  map_one' := funext fun k => Fin.cases rfl (fun _ => rfl) k
  map_mul' _ _ := funext fun k => Fin.cases rfl (fun _ => rfl) k

/-- The value of a homomorphism by the first coordinate and the others. -/
theorem map_eq_zpow_mul {S : Type*} [Group S] (φ : (Fin 3 → Multiplicative ℤ) →* S)
    (w : Fin 3 → Multiplicative ℤ) :
    φ w = zpowersHom S (φ (Pi.mulSingle 0 (ofAdd 1))) (w 0) *
      φ (lastCoordinates fun k => w k.succ) := by
  have h : φ.comp (MonoidHom.mulSingle (fun _ : Fin 3 => Multiplicative ℤ) 0) =
      zpowersHom S (φ (Pi.mulSingle 0 (ofAdd 1))) :=
    MonoidHom.ext_mint (by simp)
  rw [← h]
  refine (congrArg φ (funext fun k => ?_)).trans (map_mul φ (Pi.mulSingle 0 (w 0)) _)
  exact Fin.cases (by simp [lastCoordinates]) (fun k => by simp [lastCoordinates]) k

variable (o : Manifold.Orientation (𝓡 3) (FlatTorus 3))

/-- **A filled first circle.**  A homomorphism that is trivial on the first circle has the rho
invariant zero. -/
theorem isRhoInvariant_threeTorus_of_first {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {φ : (Fin 3 → Multiplicative ℤ) →* Γ}
    (h0 : φ (Pi.mulSingle 0 (ofAdd 1)) = 1) :
    IsRhoInvariant o (φ.comp (windingEquiv 3).toMonoidHom) 0 := by
  have := pathConnectedSpace_disc
  have := Manifold.FlatTorus.pathConnectedSpace 2
  obtain ⟨z, hz, hρ⟩ := exists_cycle_torusPiece isFlatSideAt_disc frontier_disc isClosed_closure o
  obtain ⟨a, ha, hφ⟩ := FarTopology.Rho.exists_isGroupCocycle_inducesHom
    (torusEdge frontier_disc isClosed_closure) 0
    ((φ.comp lastCoordinates).comp (pieceWinding frontier_disc isClosed_closure))
  have e : ((φ.comp lastCoordinates).comp (pieceWinding frontier_disc isClosed_closure)).comp
      (FundamentalGroup.map (torusEdge frontier_disc isClosed_closure) 0) =
        φ.comp (windingEquiv 3).toMonoidHom := by
    refine MonoidHom.ext fun γ => (congrArg (fun n => φ (lastCoordinates n))
      (funext (pieceWinding_map frontier_disc isClosed_closure γ))).trans ?_
    exact Eq.symm ((map_eq_zpow_mul φ _).trans (by rw [h0]; simp))
  rw [e] at hφ
  have h := hρ ha hφ (isEquivariantL2Signature_discPiece hΓ ha hz)
    (isEquivariantL2Signature_discPiece Kirby.ProjectivePlane.isPolyTorsionFreeAbelian_trivial
      (fun _ => rfl) hz)
  rwa [sub_zero] at h

/-- **A commutator on the first circle.**  A homomorphism that sends the first generator of `ℤ³` to
a commutator, the others to the centre and the last one not to `1` has the rho invariant zero. -/
theorem isRhoInvariant_threeTorus_of_commutator {S : Type} [Group S]
    (hS : Group.IsPolyTorsionFreeAbelian S) {φ : (Fin 3 → Multiplicative ℤ) →* S} {a b : S}
    (h0 : φ (Pi.mulSingle 0 (ofAdd 1)) = a * b * a⁻¹ * b⁻¹)
    (hφ : ∀ n, φ (lastCoordinates n) ∈ Subgroup.center S)
    (h2 : φ (Pi.mulSingle 2 (ofAdd 1)) ≠ 1) :
    IsRhoInvariant o (φ.comp (windingEquiv 3).toMonoidHom) 0 := by
  have := pathConnectedSpace_puncturedTorus
  have := pathConnectedSpace_disc
  have := Manifold.FlatTorus.pathConnectedSpace 2
  have hP := frontier_puncturedTorus
  have hc : IsClosed puncturedTorus := isClosed_le (by fun_prop) continuous_const
  have : CompactSpace puncturedTorus := isCompact_iff_compactSpace.1 hc.isCompact
  have hU : Group.IsPolyTorsionFreeAbelian Unit :=
    Kirby.ProjectivePlane.isPolyTorsionFreeAbelian_trivial
  have hZ := Kirby.ProjectivePlane.isPolyTorsionFreeAbelian_cyclic
  obtain ⟨z, hz, hρ⟩ := exists_cycle_torusPiece isFlatSideAt_puncturedTorus hP hc o
  -- the ordinary signature of the torus with a hole times `T²`
  obtain ⟨s₀, hs₀⟩ := exists_isEquivariantL2Signature
    (isTopologicalManifold_torusPiece isFlatSideAt_puncturedTorus) hU (a := fun _ => 1)
    (fun _ => rfl) hz
  obtain rfl : s₀ = 0 := by
    obtain ⟨a, ha, hφ⟩ := exists_system_last hP hc
    obtain ⟨y, hy, hρ'⟩ :=
      exists_cycle_torusPiece isFlatSideAt_disc frontier_disc isClosed_closure o
    obtain ⟨a', ha', hφ'⟩ := exists_system_last frontier_disc isClosed_closure
    have h1 : (Pi.evalMonoidHom (fun _ : Fin 3 => Multiplicative ℤ) 2).comp
        (windingEquiv 3).toMonoidHom (fromPath (Path.Homotopic.Quotient.mk (coordLoop 2))) ≠ 1 := by
      show windingEquiv 3 _ 2 ≠ 1
      rw [windingEquiv_coordLoop, Pi.mulSingle_eq_same]
      decide
    have h := isRhoInvariant_unique (hρ ha hφ (isEquivariantL2Signature_torusPiece hP hc hZ ha hφ
      (Subgroup.mem_center_iff.2 fun g => mul_comm _ _) h1 hz) hs₀)
      (hρ' ha' hφ' (isEquivariantL2Signature_discPiece hZ ha' hy)
        (isEquivariantL2Signature_discPiece hU (fun _ => rfl) hy))
    linarith
  -- the system over the group
  obtain ⟨ψ, hψ⟩ := exists_hom_commutator a b
    (puncturedTorusBoundary.comp ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩) fun _ => rfl
  let χ : FundamentalGroup (puncturedTorus × FlatTorus 2) (torusEdge hP hc 0) →* S :=
    (ψ.noncommCoprod (φ.comp lastCoordinates) fun g n =>
      Subgroup.mem_center_iff.1 (hφ n) (ψ g)).comp
        ((FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (torusEdge hP hc 0)).prod
          (pieceWinding hP hc))
  obtain ⟨c, hc', hχ⟩ := FarTopology.Rho.exists_isGroupCocycle_inducesHom (torusEdge hP hc) 0 χ
  have e : χ.comp (FundamentalGroup.map (torusEdge hP hc) 0) =
      φ.comp (windingEquiv 3).toMonoidHom := by
    refine MonoidHom.ext fun γ => ?_
    obtain ⟨p, rfl⟩ : ∃ p : Path (0 : FlatTorus 3) 0,
        fromPath (Path.Homotopic.Quotient.mk p) = γ :=
      Quotient.exists_rep (FundamentalGroup.toPath γ)
    have h := hψ (fromPath (Path.Homotopic.Quotient.mk
      (p.map (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 0))))
    rw [← h0] at h
    exact (congrArg₂ (· * ·) h (congrArg (fun n => φ (lastCoordinates n))
      (funext (pieceWinding_map hP hc (fromPath (Path.Homotopic.Quotient.mk p)))))).trans
        (map_eq_zpow_mul φ (windingEquiv 3 (fromPath (Path.Homotopic.Quotient.mk p)))).symm
  rw [e] at hχ
  have hv : φ.comp (windingEquiv 3).toMonoidHom
      (fromPath (Path.Homotopic.Quotient.mk (coordLoop 2))) = φ (Pi.mulSingle 2 (ofAdd 1)) :=
    congrArg φ (windingEquiv_coordLoop 2)
  have e2 : lastCoordinates (Pi.mulSingle 1 (ofAdd 1)) =
      Pi.mulSingle (M := fun _ => Multiplicative ℤ) 2 (ofAdd 1) := by
    funext k
    fin_cases k <;> rfl
  have h := hρ hc' hχ (isEquivariantL2Signature_torusPiece hP hc hS hc' hχ
    (hv ▸ e2 ▸ hφ _) (hv ▸ h2) hz) hs₀
  rwa [sub_zero] at h

/-- The exchange of the first and the last circle. -/
def revHomeomorph : FlatTorus 3 ≃ₜ FlatTorus 3 where
  toFun q k := q k.rev
  invFun q k := q k.rev
  left_inv q := funext fun k => congrArg q k.rev_rev
  right_inv q := funext fun k => congrArg q k.rev_rev
  continuous_toFun := continuous_pi fun k =>
    continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) k.rev
  continuous_invFun := continuous_pi fun k =>
    continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) k.rev

/-- **A filled last circle.**  A homomorphism that is trivial on the last circle has the rho
invariant zero. -/
theorem isRhoInvariant_threeTorus_of_last {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {φ : (Fin 3 → Multiplicative ℤ) →* Γ}
    (h2 : φ (Pi.mulSingle 2 (ofAdd 1)) = 1) :
    IsRhoInvariant o (φ.comp (windingEquiv 3).toMonoidHom) 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  let Φ := Manifold.FlatTorus.involutionDiffeo M (by decide)
  have hΦ : (⟨Φ, Φ.continuous⟩ : C(FlatTorus 3, FlatTorus 3)) = revHomeomorph :=
    ContinuousMap.ext fun q => funext fun k => by
      show ∑ j, M k j • q j = q k.rev
      fin_cases k <;> simp [M, Fin.sum_univ_three]
  refine FurtherTheory.Rho.isRhoInvariant_of_homeomorph revHomeomorph (x := 0)
    (o := o.comap Φ (Φ.contMDiff.of_le (by simp))
      fun x => (Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)) (fun z hz => ?_) ?_
  · rw [← hΦ]
    exact hz.push_diffeomorph Φ (Manifold.Orientation.preserves_comap o Φ _ _)
  · refine isRhoInvariant_threeTorus_of_first _ hΓ
      (φ := φ.comp (MonoidHom.pi fun k => Pi.evalMonoidHom _ k.rev))
      ((congrArg φ (funext fun k => ?_)).trans h2)
    fin_cases k <;> rfl

/-- **The rho invariant of the 3-torus.**  Every homomorphism of its fundamental group to a PTFA
group has the rho invariant zero in a bigger PTFA group. -/
theorem exists_isRhoInvariant_threeTorus {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (φ : FundamentalGroup (FlatTorus 3) 0 →* Γ) :
    ∃ (Γ' : Type) (_ : Group Γ') (j : Γ →* Γ'), Group.IsPolyTorsionFreeAbelian Γ' ∧
      Function.Injective j ∧ IsRhoInvariant o (j.comp φ) 0 := by
  obtain ⟨φ, rfl⟩ : ∃ ψ : (Fin 3 → Multiplicative ℤ) →* Γ,
      ψ.comp (windingEquiv 3).toMonoidHom = φ :=
    ⟨φ.comp (windingEquiv 3).symm.toMonoidHom, MonoidHom.ext fun γ => by simp⟩
  by_cases h0 : φ (Pi.mulSingle 0 (ofAdd 1)) = 1
  · exact ⟨Γ, _, MonoidHom.id Γ, hΓ, Function.injective_id,
      isRhoInvariant_threeTorus_of_first o hΓ h0⟩
  by_cases h2 : φ (Pi.mulSingle 2 (ofAdd 1)) = 1
  · exact ⟨Γ, _, MonoidHom.id Γ, hΓ, Function.injective_id,
      isRhoInvariant_threeTorus_of_last o hΓ h2⟩
  -- the centraliser, in the wreath product, of the values on the last two circles
  obtain ⟨a, b, hab, hcomm⟩ := exists_commutator_wreath (φ (Pi.mulSingle 0 (ofAdd 1)))
  let D := (wreathDiagonal Γ).comp φ
  let S := Subgroup.centralizer (range (D.comp lastCoordinates))
  have hD : ∀ n, D n ∈ S := fun n => Subgroup.mem_centralizer_iff.2 (by
    rintro _ ⟨m, rfl⟩
    exact (Commute.all _ n).map D)
  have hc : ∀ n, Commute (D (lastCoordinates n)) a ∧ Commute (D (lastCoordinates n)) b := fun n =>
    hcomm _ ((Commute.all _ _).map φ)
  have ha : a ∈ S := Subgroup.mem_centralizer_iff.2 (by
    rintro _ ⟨m, rfl⟩
    exact (hc m).1)
  have hb : b ∈ S := Subgroup.mem_centralizer_iff.2 (by
    rintro _ ⟨m, rfl⟩
    exact (hc m).2)
  have hW := isPolyTorsionFreeAbelian_wreath hΓ
  refine ⟨Γ ≀ᵣ Multiplicative ℤ, _, wreathDiagonal Γ, hW, wreathDiagonal_injective,
    FurtherTheory.Rho.isRhoInvariant_comp S.subtype_injective hW
      (isRhoInvariant_threeTorus_of_commutator o
        (FurtherTheory.Rho.isPolyTorsionFreeAbelian_of_injective S.subtype_injective hW)
        (φ := D.codRestrict S hD) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (Subtype.ext hab.symm)
        (fun n => Subgroup.mem_center_iff.2 fun g => Subtype.ext
          (Subgroup.mem_centralizer_iff.1 g.2 _ ⟨n, rfl⟩).symm) fun h => ?_)⟩
  exact h2 (wreathDiagonal_injective ((congrArg Subtype.val h).trans (map_one _).symm))

variable {o}

/-- **No other value**: over every group the rho invariant of the 3-torus is zero if it exists. -/
theorem isRhoInvariant_threeTorus_eq_zero {Γ : Type} [Group Γ]
    {φ : FundamentalGroup (FlatTorus 3) 0 →* Γ} {r : ℝ} (h : IsRhoInvariant o φ r) : r = 0 := by
  have hΓ : Group.IsPolyTorsionFreeAbelian Γ := by
    obtain ⟨-, V, _, i, zM, z, b, a, -, -, -, -, -, -, -, -, -, -, s, s₀, hs, -⟩ := h
    exact hs.1
  obtain ⟨Γ', _, j, hΓ', hj, h'⟩ := exists_isRhoInvariant_threeTorus o hΓ φ
  exact isRhoInvariant_unique (FurtherTheory.Rho.isRhoInvariant_comp hj hΓ' h) h'

end FurtherTheory.RhoInvariant

end
