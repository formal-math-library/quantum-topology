/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Spinors.GradedSymbol
import Canon.Lemmas.FurtherProofs.PushForward.Detected
import Canon.Lemmas.FurtherProofs.PushForward.FixedDirections
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Surface
import Canon.Lemmas.FurtherProofs.PushForward.GroupGenerators
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Outgoing
import Canon.Lemmas.FurtherProofs.PushForward.RegularElement
import Canon.Lemmas.FurtherProofs.PushForward.SurfaceFrames
import Canon.Lemmas.FurtherProofs.PushForward.SurfacePush
import Canon.Lemmas.FurtherProofs.PushForward.TorusEmbedding
import Canon.Lemmas.FurtherProofs.PushForward.TorusRelation
import Canon.Lemmas.FurtherProofs.PushForward.TorusThom
import Canon.Lemmas.FurtherProofs.PushForward.TupleSpinors

/-!
# The characters of the values of a surface

The twisted classes of circles are multiples of push-forwards from the units.  A surface takes one
multiple to another one, and their characters at a regular element of the torus are proportional.

## Main results

* `FurtherProofs.PushForward.det_surfaceDegrees`: the determinant of the degrees.
* `FurtherProofs.PushForward.exists_isCharacterSign`: **the characters.**
-/

noncomputable section

open Topology LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

open KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting LieStrata

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction tubeAction incomingTubeAction tubeSMul circlesSMul
  connectionSMul sourceSMul targetSMul incomingTubeSMul t2Space_connection continuousSMul_thom
  continuousSMul_tube continuousSMul_incomingTube continuousSMul_circles continuousSMul_connection
  continuousSMul_source continuousSMul_target

/-- The determinant of the degrees of frames over the connections in a torus. -/
theorem det_surfaceDegrees {ι : Type*} [Fintype ι] [DecidableEq ι] (g m : ℕ) (B : Matrix ι ι ℤ) :
    (surfaceDegrees g m B).det = ((-1) ^ Fintype.card ι * B.det) ^ (g + m) := by
  have h : surfaceDegrees g m B = (Matrix.blockDiagonal (Sum.elim (fun _ : Fin g => -B)
      fun _ : Fin m => -B.transpose)).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := rfl
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Fintype.prod_sum_type]
  simp [Matrix.det_neg, pow_add]

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {g p m d : ℕ} {ι L : Type} [Fintype ι] [DecidableEq ι] [LieRing L]
  [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}

omit [DecidableEq ι] in
/-- The coordinates of the trivial connection are those of the unit. -/
theorem unitChart_zero (hF : IsCompactFrame (matrixSubmonoid G) φ b θ) {ε : ℝ}
    {c : EquivariantMap hF.torusGroup (TorusPlane hF.torusGroup ((Fin g ⊕ Fin m) × ι))
      (TorusPair hF.torusGroup ((Fin g ⊕ Fin m) × ι))}
    (hc : ∀ v, anglesConnection (g := g) (m := m) hF (c.1 v) =
      ((baseChart ε).1 (hF.torusDirections (Fin g ⊕ Fin m) v)).out) :
    c.1 0 = torusPoint hF.torusGroup ((Fin g ⊕ Fin m) × ι) 0 0 := by
  have h : expGroup (squeeze ε (liePoint (adjointPoint (hF.torusLie fun _ => 0)))) =
      hF.torusElement fun _ => 0 :=
    (congrArg (fun A : lieSubmodule G => expGroup (squeeze ε A)) (map_zero hF.torusLie)).trans
      (expGroup_squeeze_zero.trans hF.torusElement_zero.symm)
  refine (anglesConnection_torusPoint hF).2.1 ((hc 0).trans
    (Eq.trans ?_ ((anglesConnection_torusPoint hF).2.2 0 0).symm))
  refine Prod.ext (funext fun s => ?_) (funext fun k => h)
  rcases s with (i | i) | i | k
  exacts [h, h, i.elim0, h]

/-- **The characters of the values of a surface** at regular elements of the torus, up to the sign
`η`.  If the surface takes the multiple `r E` of a push-forward from the units to `r' E'`, the
characters of `r` and `r'` are proportional. -/
def IsCharacterSign (hF : IsCompactFrame (matrixSubmonoid G) φ b θ) {ε₀ : ℝ}
    (hε : ∀ k, IsOpenEmbedding (circlesTube G d ε₀ k).1)
    (S : SpinorModule (Fin p → G) (Fin p → ThomSpace G d) powerForm)
    (S' : SpinorModule (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d) powerForm)
    (O : NormalSpinors G g p m d) (η : ℤˣ) : Prop :=
  ∀ (K P : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) K P)
    (T : PowerSystem τ d) (B : Matrix ι ι ℤ) (y : ι → ℝ) (x E : T.CirclesK p)
    (x' E' : T.CirclesK (m + 1)) (r : equivariantK0 (1 : (Fin p → G) →* (ℂ →ₐ[ℂ] ℂ)))
    (r' : equivariantK0 (1 : (Fin (m + 1) → G) →* (ℂ →ₐ[ℂ] ℂ))), ¬ FiniteDimensional ℂ K →
    (∀ i, τ.HasLoopMonodromy hF.torusElement
      (fun s => Conjugation.mk (hF.torusElement (Pi.single i s))) fun i' => (B i i' : ℝ)) →
    (∀ α ∈ rootForms b, Complex.exp (2 * Real.pi * Complex.I * α y) ≠ 1) →
    (T.twisting p).IsStablePush (hε p) S.thomClass E.val → x.val = repAct r E.val →
    (T.twisting (m + 1)).IsStablePush (hε (m + 1)) S'.thomClass E'.val →
    x'.val = repAct r' E'.val → IsTubePush T O x x' →
    IsDetected hF T (hε (m + 1)) S' ⟨hF.torusElement y, hF.torusElement_mem y⟩ →
    (∏ α ∈ rootForms b, (1 - Complex.exp (2 * Real.pi * Complex.I * α y))) ^ (g + m) *
        equivariantK0.character (fun _ => hF.torusElement y) r' =
      (η : ℤ) * (B.det : ℂ) ^ (g + m) * equivariantK0.character (fun _ => hF.torusElement y) r

-- The gauge group, the group and its torus act on the spaces of the correspondence.
set_option maxHeartbeats 1000000 in
/-- **The characters of the values of a surface** are known up to a sign. -/
theorem exists_isCharacterSign (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hF : IsCompactFrame (matrixSubmonoid G) φ b θ) {ε₀ : ℝ}
    (hε : ∀ k, IsOpenEmbedding (circlesTube G d ε₀ k).1)
    (S : SpinorModule (Fin p → G) (Fin p → ThomSpace G d) powerForm)
    (S' : SpinorModule (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d) powerForm)
    (O : NormalSpinors G g p m d) : ∃ η : ℤˣ, IsCharacterSign hF hε S S' O η := by
  have := hG.simplyConnectedSpace
  -- the classes of functions
  let ψ : (Fin (m + 1) → G) →ₜ* (Fin p → G) := powerHom G fun _ : Fin p => (0 : Fin (m + 1))
  obtain ⟨u, hu, -⟩ := (trivialPairing (Fin (m + 1) → G) (IncomingTube G p m d)
    (SourceNormal G g p m d)).existsUnique_isProduct IsHomeomorph.id
      (S.along ψ).augmentation_thomClass_eq_zero O.source.augmentation_thomClass_eq_zero
  obtain ⟨u', hu', -⟩ := (trivialPairing (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d)
    (TargetNormal G g p m d)).existsUnique_isProduct IsHomeomorph.id
      S'.augmentation_thomClass_eq_zero O.target.augmentation_thomClass_eq_zero
  obtain ⟨SD⟩ := nonempty_tupleSpinors (G := G) (Fin g ⊕ Fin m) hG.isCompact.isClosed
  let Φ : G →ₜ* (Fin (m + 1) → G) := diagonalHom G (m + 1)
  have hug : IsFreeGenerator (scalarPull (W := Along Φ (IncomingTube G p m d ×
      SourceNormal G g p m d)) (v := Along.out) (map_continuous Φ) isProperMap_id
        (fun _ _ => rfl) u) := isFreeGenerator_along hG (S.along ψ) O.source Φ hu
  have hu'g : IsFreeGenerator (scalarPull (W := Along Φ ((Fin (m + 1) → ThomSpace G d) ×
      TargetNormal G g p m d)) (v := Along.out) (map_continuous Φ) isProperMap_id
        (fun _ _ => rfl) u') := isFreeGenerator_along hG S' O.target Φ hu'
  obtain ⟨u₂, hu₂, -⟩ := (trivialPairing G (Directions G g m) (Along Φ (IncomingTube G p m d ×
    SourceNormal G g p m d))).existsUnique_isProduct IsHomeomorph.id
      SD.augmentation_thomClass_eq_zero hug.1
  have hu₂g : IsFreeGenerator u₂ := hug.thomClass_mul hG hu₂
  obtain ⟨σ, hσ⟩ := exists_surfaceSign hG hε hu₂g.1
    (fun z hz => (hu₂g.2 z hz).exists.imp fun _ => Eq.symm) hu'g.1
    (fun z hz => (hu'g.2 z hz).exists.imp fun _ => Eq.symm)
    fun r hr => (hu'g.2 0 (zero_mem _)).unique hr (DFunLike.congr_fun (map_zero repAct) _)
  -- the directions of the torus
  obtain ⟨c₀, hc₀, hcb⟩ := exists_unitChart (g := g) (m := m) hF (hε 1)
  let κ := (Fin g ⊕ Fin m) × ι
  let e : ((κ → ℝ) × (κ → ℝ)) ≃L[ℝ] (Fin (2 * Fintype.card κ) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_fin_fun, two_mul])
  have := hF.connectedSpace_torusGroup
  have := isCompact_iff_compactSpace.1 hF.isCompact_torusGroup
  obtain ⟨εT, hεT⟩ := exists_isTorusSign (standardSpinors hF.torusGroup e) (fun _ => rfl) hc₀
    (unitChart_zero hF hcb)
  obtain ⟨εa, a, hδ, hδk, ha, hab⟩ := hF.exists_scalarPull_torusDirections SD
    (standardSpinors hF.torusGroup e) fun _ => rfl
  refine ⟨εa * εT * σ * ((-1) ^ Fintype.card ι) ^ (g + m), ?_⟩
  intro K P _ _ _ _ _ _ τ T B y x E x' E' r r' hK hB hy hE hx hE' hx' hxx' hdet
  -- the two descriptions of the class that the surface pushes forward
  have hx₁ : (T.twisting p).IsStablePush (hε p) (repAct r S.thomClass) x.val :=
    (congrArg ((T.twisting p).IsStablePush (hε p) _) hx).mpr (hE.repAct r)
  have hx₂ : (T.twisting (m + 1)).IsStablePush (hε (m + 1)) (repAct r' S'.thomClass) x'.val :=
    (congrArg ((T.twisting (m + 1)).IsStablePush (hε (m + 1)) _) hx').mpr (hE'.repAct r')
  have hur := (congrArg (fun w => (trivialPairing (Fin (m + 1) → G) (IncomingTube G p m d)
    (SourceNormal G g p m d)).IsProduct w O.source.thomClass (repAct (repRestrict
      (map_continuous ψ) r) u)) ((restrictMap_repAct _ _ r S.thomClass).trans
        (congrArg (repAct _) (S.scalarPull_thomClass ψ)))).mpr (hu.repAct _)
  have h := exists_isPush_of_isTubePush hxx' hε
    (repAct_mem_twistedK S.augmentation_thomClass_eq_zero r) hx₁
    (repAct_mem_twistedK S'.augmentation_thomClass_eq_zero r') hx₂ hur (hu'.repAct r')
  obtain ⟨Q₀, _, _, ρ₀, e₀, Q', _, _, τ', ν, π, j, hj, hJ, hJ', D, D', z, he₀, hπ, hz, hz'⟩ := h
  obtain ⟨hJ₀, hJ₁, hσ⟩ := hσ π j hj hπ
  -- the torus of connections that the element of the torus fixes
  let t : hF.torusGroup := ⟨hF.torusElement y, hF.torusElement_mem y⟩
  have ht : ∀ u : G, Commute u t.1 → u ∈ hF.torusGroup := fun _ hu =>
    hF.mem_torusGroup_of_commute hy hu
  obtain ⟨q, ρ, hq⟩ := D.exists_isSplitting
  have hθ := exists_connectionTheta hG hK ν (hπ.connectionFrames hq) hF.continuous_torusElement
    hF.torusElement_add hF.torusElement_intCast hB
  obtain ⟨θ', hθc, hθF, -, hθM⟩ := hθ
  have hT := exists_torusEmbedding hF ht hπ hJ
  obtain ⟨I, ρ', hI, hρ', hρk, hρJ, hcJ, hrange, hfix⟩ := hT
  obtain ⟨v₀, ν₀, hv₀, hν₀, heig⟩ := hF.exists_eigenvector (K := K)
    (π := ρ.comp (Φ.comp hF.torusInclusion).toMonoidHom)
    fun v => (hq.continuous_rep v).comp (map_continuous (Φ.comp hF.torusInclusion))
  have hang := anglesConnection_torusPoint (g := g) (m := m) hF
  have hu₀ := hu.augmentation_product
  have hu'₀ := hu'.augmentation_product
  obtain ⟨z', hz'', -⟩ := D'.existsUnique_isPush hJ' hu'₀
  have : LocallyCompactSpace (CirclePower G d (m + 1)) :=
    inferInstanceAs (LocallyCompactSpace (Fin (m + 1) → G × EuclideanSpace ℝ (Fin d)))
  have key := isZeroAlong_of_torus (Γ := Fin (m + 1) → G) (G := G) (K := hF.torusGroup)
    (Y := SurfaceConnection G g 0 m) (A := Directions G g m)
    (U := IncomingTube G p m d × SourceNormal G g p m d) (X := CirclePower G d (m + 1))
    (V := TargetNormal G g p m d) (H := K) (Q := Q') (κ := κ) (φ := Φ) (χ := hF.torusInclusion)
    (t := t) (τ := τ') (J := surfaceTube p ε₀ j)
  have hzero := key hJ D hq hang.1 hI hcJ hrange hρ' hρk hρJ hfix hθc
    (fun x y => by rw [hang.2.2, hang.2.2]; exact hθF x y) hθM (isOpenEmbedding_baseChart (hε 1))
    hδ hδk (fun _ => hF.mem_range_torusDirections_of_fixed ht) hc₀ hcb hJ₀ hv₀ hν₀ heig hεT hab
    (hJ₂ := hJ₁) hu₀ hu'₀ hu₂g.1 hu₂ (fun D₀ D₂ z z' => hσ K _ _ D₀ D₂ z z') hz hz' hz''
  have hval := hdet E' hE' _ (isZeroAlong_of_isPush_outgoingTube (hε (m + 1))
    (fun χ hχ => QuantisationTheory.SurfaceCorrespondence.monoidHom_circle_eq_one χ hχ)
    S'.augmentation_thomClass_eq_zero hE' ν he₀ O.target hu' hJ' D' hz'' hzero)
  rw [map_sub, map_zsmul, character_repAct, character_repRestrict, character_repRestrict,
    character_repRestrict, ha, det_surfaceDegrees] at hval
  have hsq : ((εa : ℤ) : ℂ) * ((εa : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, zsmul_eq_mul] at hval
  change _ * equivariantK0.character (fun _ => hF.torusElement y) r' -
    _ * equivariantK0.character (fun _ => hF.torusElement y) r = 0 at hval
  push_cast at hval ⊢
  linear_combination ((εa : ℤ) : ℂ) * hval - (∏ α ∈ rootForms b,
    (1 - Complex.exp (2 * Real.pi * Complex.I * α y))) ^ (g + m) *
      equivariantK0.character (fun _ => hF.torusElement y) r' * hsq

end FurtherProofs.PushForward
