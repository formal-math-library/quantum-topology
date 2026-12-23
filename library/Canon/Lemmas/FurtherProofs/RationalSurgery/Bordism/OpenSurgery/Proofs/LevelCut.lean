/-
Cutting along a regular level and filling the two sides.
-/
import Canon.Lemmas.Bordism.SingularBordism
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.OpenSurgery.Proofs.LineEnd
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.OpenSurgery.Squash
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.OpenSurgery.Proofs.Tube

/-!
# Cutting along a level

Let `g` be a function on an open subset of a closed oriented manifold `N`, with regular compact
level `F = g⁻¹(0)`, and let `(ε, φ)` be a pair of maps of `N` with `ε` a function of `g` near
`F`.  If every map of a closed manifold of the dimension of `F` extends over an open manifold
with an end `ℝ × F`, the pair is bordant to one whose first map takes only the values of `ε` off
`F` and of the function of `g` off zero: `N` is cut along `F` and both sides are filled.

## Main results

* `BordismB.exists_levelTube`: the global tube about the level.
* `BordismB.exists_isBordantMap_levelCut`: the cut.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open FurtherProofs.RationalSurgery

/-- A map of a closed manifold extends over an open manifold with the manifold as end. -/
def IsEndExtendable {k : ℕ} {F : ClosedOrientedManifold k} {Y : Type} [TopologicalSpace Y]
    (u : C(F.carrier, Y)) : Prop :=
  ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) Q)
    (_ : IsManifold (𝓡 (k + 1)) ∞ Q) (_ : T2Space Q) (_ : SigmaCompactSpace Q)
    (oQ : Manifold.Orientation (𝓡 (k + 1)) Q) (e : ℝ × F.carrier → Q) (v : C(Q, Y)),
    Injective e ∧
      (∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 k)) (𝓡 (k + 1)) ∞ e p) ∧
      (∀ p, (Manifold.lineOrientation.prod F.orientation).PreservesAt oQ e p) ∧
      (∀ a, IsClosed (e '' {p | a ≤ p.1})) ∧ IsCompact (e '' {p | 0 < p.1})ᶜ ∧
      ∀ p, v (e p) = u p.2

/-- **The tube about a level.**  The fibre coordinate is the function after an increasing
diffeomorphism of the line onto an interval. -/
theorem exists_levelTube {k : ℕ} (N : ClosedOrientedManifold (k + 1))
    (M₀ : TopologicalSpace.Opens N.carrier) (g : M₀ → ℝ)
    (hg : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ g) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact {x | |g x| ≤ δ₀})
    (hreg : ∀ x, g x = 0 → Surjective (mfderiv (𝓡 (k + 1)) 𝓘(ℝ, ℝ) g x))
    (hne : ∃ x, g x = 0)
    (oV : Manifold.Orientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)))
    (hoV : Manifold.lineOrientation.Preserves oV euclideanLine.toDiffeomorph) :
    ∃ (F : ClosedOrientedManifold k) (_ : Nonempty F.carrier)
      (τ : EuclideanSpace ℝ (Fin 1) × F.carrier → N.carrier) (sq : ℝ → ℝ),
      Injective τ ∧ (∀ q, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 k)) (𝓡 (k + 1)) ∞ τ q) ∧
      (∀ q, (oV.prod F.orientation).PreservesAt N.orientation τ q) ∧
      Continuous sq ∧ (∀ t, sq t = 0 ↔ t = 0) ∧
      (∀ q, ∃ x : M₀, τ q = x ∧ |g x| < δ₀ ∧ g x = sq (euclideanLine.symm q.1)) ∧
      ∀ x : M₀, g x = 0 → ∃ y, τ (0, y) = x := by
  let f : Fin 1 → M₀ → ℝ := fun _ => g
  have hreg' : Manifold.IsRegularZeroSet (𝓡 (k + 1)) k f := by
    refine ⟨fun _ => hg, fun x _ => BoundarylessManifold.isInteriorPoint,
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := hreg x (hx 0) (w 0)
    exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩
  have hsets : ∀ t : ℝ, {x | ∀ l, |f l x| ≤ t} = {x | |g x| ≤ t} := fun t => by
    ext x
    exact ⟨fun h => h 0, fun h _ => h⟩
  have : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (k + 1))) N.carrier
  have : LocallyCompactSpace N.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (k + 1))) N.carrier
  have : LocallyCompactSpace M₀ := M₀.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace M₀ := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ := hreg'.chartedSpace
  have := hreg'.isManifold
  obtain ⟨η, T, hη, hηδ₀, -, hT0, hTd, hTi, -, hTg⟩ :=
    hreg'.exists_tube hδ₀ (by rw [hsets]; exact hK)
      fun x _ => BoundarylessManifold.isInteriorPoint
  have hZc : IsCompact (Manifold.zeroSet f) :=
    hK.of_isClosed_subset hreg'.isClosed fun x hx => by
      show |g x| ≤ δ₀
      rw [show g x = 0 from hx 0, abs_zero]
      exact hδ₀.le
  have : CompactSpace (Manifold.zeroSet f) := isCompact_iff_compactSpace.1 hZc
  have hne' : Nonempty (Manifold.zeroSet f) := ⟨⟨hne.choose, fun _ => hne.choose_spec⟩⟩
  have : LocallyConnectedSpace (Manifold.zeroSet f) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin k)) (Manifold.zeroSet f)
  obtain ⟨sq, hsq, hsqi, hsqη, hsq0, hsqd, hsqo⟩ := Manifold.exists_squashLine hη
  let eF : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation eF.toDiffeomorph
  have : IsManifold (𝓡 (k + 1)) 1 N.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hTd' : ∀ q, (∀ l, |q.1 l| < η) → IsLocalDiffeomorphAt
      (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 k)) (𝓡 (k + 1)) ∞ (fun q => (T q : N.carrier)) q := fun q hq =>
    IsLocalDiffeomorphAt.comp (𝓡 (k + 1)) N.carrier (hTd q hq)
      (Manifold.isLocalDiffeomorph_subtype_val M₀ (T q))
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod N.orientation w₁ hη hTd'
  let F : ClosedOrientedManifold k := { carrier := Manifold.zeroSet f, orientation := R }
  have hcube : ∀ (v : EuclideanSpace ℝ (Fin 1)) l, |eF (sq (euclideanLine.symm v)) l| < η :=
    fun v l => hsqη _
  let φ₁ : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) := fun v => eF (sq (euclideanLine.symm v))
  let Φ : EuclideanSpace ℝ (Fin 1) × F.carrier → (Fin 1 → ℝ) × F.carrier :=
    fun q => (φ₁ q.1, q.2)
  have hφ₁d : ∀ v, IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) ∞ φ₁ v := fun v =>
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ)
      (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ) ℝ
        (euclideanLine.symm.toDiffeomorph.isLocalDiffeomorph v) (hsqd _))
      (eF.toDiffeomorph.isLocalDiffeomorph _)
  have hΦd : ∀ q, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 k)) (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 k)) ∞ Φ q :=
    fun q => (hφ₁d q.1).prodMap ((Diffeomorph.refl (𝓡 k) F.carrier ∞).isLocalDiffeomorph q.2)
  have hΦo : ∀ q, (oV.prod R).PreservesAt (w₁.prod R) Φ q := fun q => by
    have hd1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) euclideanLine.symm q.1 :=
      euclideanLine.symm.toDiffeomorph.mdifferentiable (by simp) q.1
    have h2 : oV.PreservesAt Manifold.lineOrientation (fun v => sq (euclideanLine.symm v)) q.1 :=
      (hsqo _).comp (hoV.diffeomorph_symm q.1) ((hsqd _).mdifferentiableAt (by simp)) hd1
    have h3 : oV.PreservesAt w₁ φ₁ q.1 :=
      Manifold.Orientation.PreservesAt.comp (g := eF) (hw₁ _) h2
        (eF.toDiffeomorph.mdifferentiable (by simp) _)
        (((hsqd _).mdifferentiableAt (by simp)).comp q.1 hd1)
    exact h3.prodMap (Manifold.Orientation.preservesAt_id R q.2)
      ((hφ₁d q.1).mdifferentiableAt (by simp)) mdifferentiableAt_id
  refine ⟨F, hne', fun q => (T (Φ q) : N.carrier), sq, fun q q' h => ?_, fun q =>
      IsLocalDiffeomorphAt.comp (𝓡 (k + 1)) N.carrier (hΦd q) (hTd' _ (hcube q.1)),
    fun q => Manifold.Orientation.PreservesAt.comp (g := fun q => (T q : N.carrier))
      (hR _ (hcube q.1)) (hΦo q) ((hTd' _ (hcube q.1)).mdifferentiableAt (by simp))
      ((hΦd q).mdifferentiableAt (by simp)),
    hsq.continuous, hsq0, fun q => ⟨T (Φ q), rfl, ?_, hTg (Φ q) (hcube q.1) 0⟩,
    fun x hx => ⟨⟨x, fun _ => hx⟩, ?_⟩⟩
  · have h1 : Φ q = Φ q' :=
      hTi (show Φ q ∈ {q | ∀ l, |q.1 l| < η} from hcube q.1)
        (show Φ q' ∈ {q | ∀ l, |q.1 l| < η} from hcube q'.1) (Subtype.val_injective h)
    exact Prod.ext (euclideanLine.symm.injective (hsqi (eF.injective (Prod.mk.inj h1).1)))
      (Prod.mk.inj h1).2
  · show |f 0 (T (Φ q))| < δ₀
    rw [hTg (Φ q) (hcube q.1) 0]
    exact (hsqη _).trans hηδ₀
  · show (T (eF (sq (euclideanLine.symm 0)), (⟨x, fun _ => hx⟩ : Manifold.zeroSet f)) : N.carrier)
      = x
    rw [map_zero, (hsq0 0).2 rfl, map_zero]
    exact congrArg Subtype.val (hT0 _)

/-- **Cutting along a level.** -/
theorem exists_isBordantMap_levelCut {k : ℕ} (N : ClosedOrientedManifold (k + 1))
    (M₀ : TopologicalSpace.Opens N.carrier) (g : M₀ → ℝ)
    (hg : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ g) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact {x | |g x| ≤ δ₀})
    (hreg : ∀ x, g x = 0 → Surjective (mfderiv (𝓡 (k + 1)) 𝓘(ℝ, ℝ) g x))
    {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂] (ε : C(N.carrier, Y₁))
    (c : C(ℝ, Y₁)) (hεc : ∀ x : M₀, |g x| < δ₀ → ε x = c (g x)) (φ : C(N.carrier, Y₂))
    (hfill : ∀ (F : ClosedOrientedManifold k) (u : C(F.carrier, Y₂)), IsEndExtendable u) :
    ∃ (L : ClosedOrientedManifold (k + 1)) (f₁ : C(L.carrier, Y₁ × Y₂)),
      IsBordantMap (ε.prodMk φ) f₁ ∧
      ∀ l, (f₁ l).1 ∈ ε '' {x | ∀ h : x ∈ M₀, g ⟨x, h⟩ ≠ 0} ∪ c '' {t | t ≠ 0} := by
  by_cases hne : ∃ x, g x = 0
  swap
  · exact ⟨N, ε.prodMk φ, IsBordantMap.refl _, fun l =>
      Or.inl ⟨l, fun h h0 => hne ⟨⟨l, h⟩, h0⟩, rfl⟩⟩
  obtain ⟨oV, hoV, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation euclideanLine.toDiffeomorph
  obtain ⟨F, _, τ, sq, hτi, hτd, hτo, hsq, hsq0, hτg, hτ0⟩ :=
    exists_levelTube N M₀ g hg hδ₀ hK hreg hne oV hoV
  -- make the second map constant along the fibres in the unit ball, and shrink the tube into it
  obtain ⟨φ', hφφ', hφ'⟩ := φ.exists_homotopic_forall_tube_eq
    (IsLocalHomeomorph.isOpenEmbedding_of_injective (IsLocalDiffeomorph.isLocalHomeomorph hτd) hτi)
  obtain ⟨sh, hsh, hshi, hsh1, hsh0, hshd, hsho⟩ := Manifold.exists_squashLine (one_pos (α := ℝ))
  let sh' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun v => euclideanLine (sh (euclideanLine.symm v))
  have hsh'd : ∀ v, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ sh' v := fun v =>
    IsLocalDiffeomorphAt.comp (𝓡 1) (EuclideanSpace ℝ (Fin 1))
      (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ) ℝ
        (euclideanLine.symm.toDiffeomorph.isLocalDiffeomorph v) (hshd _))
      (euclideanLine.toDiffeomorph.isLocalDiffeomorph _)
  have hsh'o : ∀ v, oV.PreservesAt oV sh' v := fun v => by
    have hd1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) euclideanLine.symm v :=
      euclideanLine.symm.toDiffeomorph.mdifferentiable (by simp) v
    exact Manifold.Orientation.PreservesAt.comp (g := euclideanLine) (hoV _)
      ((hsho _).comp (hoV.diffeomorph_symm v) ((hshd _).mdifferentiableAt (by simp)) hd1)
      (euclideanLine.toDiffeomorph.mdifferentiable (by simp) _)
      (((hshd _).mdifferentiableAt (by simp)).comp v hd1)
  have hsh'n : ∀ v, ‖sh' v‖ ≤ 1 := fun v => by
    rw [show sh' v = euclideanLine (sh (euclideanLine.symm v)) from rfl, norm_euclideanLine]
    exact (hsh1 _).le
  let τ₁ : EuclideanSpace ℝ (Fin 1) × F.carrier → N.carrier := fun q => τ (sh' q.1, q.2)
  -- the filling and the open piece
  obtain ⟨Q, _, _, _, _, _, oQ, e, v, hei, hed, heo, hec, heK, hev⟩ :=
    hfill F (φ'.comp ⟨fun y => τ (0, y), (continuous_iff_continuousAt.2 fun q =>
      (hτd q).contMDiffAt.continuousAt).comp (continuous_const.prodMk continuous_id)⟩)
  let P := Manifold.RealProdOverHalfSpace (k + 1) (ℝ × Q)
  let toP : (ℝ × Q) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 (k + 1)), 𝓡∂ (k + 1 + 1)⟯ P :=
    Manifold.RealProdOverHalfSpace.diffeomorph (k + 1) (ℝ × Q) ∞
  have : IsManifold (𝓡 (k + 1)) 1 Q := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 k) 1 F.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 (k + 1))) 1 (ℝ × Q) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ (k + 1 + 1)) 1 P := IsManifold.of_le (n := ∞) (by simp)
  have : SigmaCompactSpace P := inferInstanceAs (SigmaCompactSpace (ℝ × Q))
  let oP : Manifold.Orientation (𝓡∂ (k + 1 + 1)) P :=
    Manifold.RealProdOverHalfSpace.orientation (k + 1) (Manifold.lineOrientation.prod oQ)
  let π : P → EuclideanSpace ℝ (Fin 1) := fun p => euclideanLine (toP.symm p).1
  let G : C(P, Y₁ × Y₂) :=
    ⟨fun p => (c (sq (sh (toP.symm p).1)), v (toP.symm p).2),
      (c.continuous.comp (hsq.comp (hsh.continuous.comp
        toP.symm.continuous.fst))).prodMk (v.continuous.comp toP.symm.continuous.snd)⟩
  let b : ℝ × (EuclideanSpace ℝ (Fin 1) × F.carrier) → P := fun r => toP (lineEnd e r)
  have hbsets : ∀ S : Set (ℝ × (EuclideanSpace ℝ (Fin 1) × F.carrier)),
      b '' S = toP '' (lineEnd e '' S) := fun S => (image_image _ _ _).symm
  have hπd : ∀ y, Surjective (mfderiv (𝓡∂ (k + 1 + 1)) (𝓡 1) π y) := fun y u => by
    let π₁ : ℝ × Q → EuclideanSpace ℝ (Fin 1) := fun p => euclideanLine p.1
    have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 (k + 1))) (𝓡 1) π₁ (toP.symm y) :=
      (euclideanLine.toDiffeomorph.mdifferentiable (by simp) _).comp _ mdifferentiableAt_fst
    -- a line through the point, at unit speed in the first factor
    have h2 := surjective_mfderiv_pi_line (K := 𝓡 (k + 1)) (toP.symm y) u
    obtain ⟨w₀, hw₀⟩ := h2
    obtain ⟨w, hw⟩ := ((toP.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)).2 w₀
    refine ⟨w, ?_⟩
    rw [show π = π₁ ∘ toP.symm from rfl, mfderiv_comp y h1 (toP.symm.mdifferentiable (by simp) y)]
    exact (congrArg _ hw).trans hw₀
  obtain ⟨L, f₁, hf₁, hr⟩ := exists_isBordantMap_tubeSurgery (j := 1) N oV F.orientation τ₁
    (fun q q' h => by
      have h1 := Prod.mk.inj (hτi h)
      exact Prod.ext (euclideanLine.symm.injective (hshi (euclideanLine.injective h1.1))) h1.2)
    (fun q => IsLocalDiffeomorphAt.comp (𝓡 (k + 1)) N.carrier
      ((hsh'd q.1).prodMap ((Diffeomorph.refl (𝓡 k) F.carrier ∞).isLocalDiffeomorph q.2))
      (hτd _))
    (fun q => Manifold.Orientation.PreservesAt.comp (g := τ) (hτo _)
      ((hsh'o q.1).prodMap (Manifold.Orientation.preservesAt_id F.orientation q.2)
        ((hsh'd q.1).mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((hτd _).mdifferentiableAt (by simp))
      (((hsh'd q.1).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id))
    oP π ((euclideanLine.toDiffeomorph.contMDiff).comp (contMDiff_fst.comp toP.symm.contMDiff))
    hπd b (fun r r' h => injective_lineEnd hei (toP.injective h))
    (fun r => IsLocalDiffeomorphAt.comp (𝓡∂ (k + 1 + 1)) P (isLocalDiffeomorphAt_lineEnd hed r)
      (toP.isLocalDiffeomorph _))
    (fun r => (Manifold.ModelChange.preservesAt_equiv_comp_iff
      (Manifold.contMDiffOn_realProdHalfSpace (k + 1) 1)
      (Manifold.contMDiffOn_realProdHalfSpace_symm (k + 1) 1)
      ((isLocalDiffeomorphAt_lineEnd hed r).mdifferentiableAt (by simp))).2
        (preservesAt_lineEnd hoV hed heo r))
    (fun r => by
      show euclideanLine (toP.symm (toP (lineEnd e r))).1 = r.2.1
      rw [toP.symm_apply_apply]
      exact euclideanLine.apply_symm_apply _)
    (fun s₀ => by
      rw [hbsets]
      exact toP.toHomeomorph.isClosedMap _ (isClosed_lineEnd_image hec s₀))
    (fun s₀ r => by
      have h := ((isCompact_lineEnd_piece
        (IsLocalDiffeomorph.isLocalHomeomorph hed) heK s₀ r).image toP.continuous)
      convert h using 1
      rw [hbsets]
      ext y
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨toP.symm y, ⟨(norm_euclideanLine _).symm.trans_le h1,
          fun h => h2 ⟨_, h, toP.apply_symm_apply y⟩⟩, toP.apply_symm_apply y⟩
      · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        refine ⟨?_, fun ⟨w, hw, he⟩ => h2 (toP.injective he ▸ hw)⟩
        show ‖euclideanLine (toP.symm (toP z)).1‖ ≤ r
        rw [toP.symm_apply_apply, norm_euclideanLine]
        exact h1)
    (ε.prodMk φ') G
    (fun r => by
      refine Prod.ext ?_ ?_
      · obtain ⟨x, hx, hxδ, hxg⟩ := hτg (sh' r.2.1, r.2.2)
        show ε (τ (sh' r.2.1, r.2.2)) = c (sq (sh (toP.symm (toP (lineEnd e r))).1))
        rw [toP.symm_apply_apply, hx, hεc _ hxδ, hxg]
        simp [lineEnd, sh']
      · show φ' (τ (sh' r.2.1, r.2.2)) = v (toP.symm (toP (lineEnd e r))).2
        rw [toP.symm_apply_apply, show (lineEnd e r).2 = e (-r.1, r.2.2) from rfl, hev]
        have hA : φ' (τ (sh' r.2.1, r.2.2)) = φ (τ ((0 : EuclideanSpace ℝ (Fin 1)), r.2.2)) :=
          hφ' (sh' r.2.1, r.2.2) (hsh'n r.2.1)
        have hB : φ' (τ ((0 : EuclideanSpace ℝ (Fin 1)), r.2.2)) =
            φ (τ ((0 : EuclideanSpace ℝ (Fin 1)), r.2.2)) :=
          hφ' ((0 : EuclideanSpace ℝ (Fin 1)), r.2.2) (norm_zero.trans_le zero_le_one)
        exact hA.trans hB.symm)
  refine ⟨L, f₁, (IsBordantMap.of_homotopic
    ((ContinuousMap.Homotopic.refl ε).prodMk hφφ')).trans hf₁, fun l => ?_⟩
  rcases hr (mem_range_self l) with ⟨x, hx, hxl⟩ | ⟨y, hy, hyl⟩
  · refine Or.inl ⟨x, fun h h0 => ?_, congrArg Prod.fst hxl⟩
    obtain ⟨z, hz⟩ := hτ0 ⟨x, h⟩ h0
    refine hx ⟨(0, z), by simp, ?_⟩
    show τ (euclideanLine (sh (euclideanLine.symm 0)), z) = x
    rw [map_zero, (hsh0 0).2 rfl, map_zero, hz]
  · refine Or.inr ⟨_, fun h => ?_, congrArg Prod.fst hyl⟩
    have h1 : ‖π y‖ = 0 := by
      show ‖euclideanLine (toP.symm y).1‖ = 0
      rw [norm_euclideanLine, (hsh0 _).1 ((hsq0 _).1 h), abs_zero]
    change 1 / 4 ≤ ‖π y‖ at hy
    rw [h1] at hy
    norm_num at hy

end FurtherProofs.RationalSurgery.BordismB
