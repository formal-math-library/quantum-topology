/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StableAlong
import Canon.Lemmas.FurtherProofs.PushForward.PowerMap
import Canon.Lemmas.FurtherProofs.PushForward.ThomPower

/-!
# Powers of the unit class are push-forwards of Thom classes

If a twisted class of degree `d` of one circle is the push-forward of the Thom class of the tube
around the unit, its exterior powers are those of the Thom classes of the tubes around the units of
several circles, up to signs that do not depend on the twisting.

## Main results

* `FurtherProofs.PushForward.exists_powerPush`
-/

noncomputable section

open Topology

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

/-- **A map between twistings of points** takes a class of a representation to one. -/
theorem IsSplitRepresentationClass.push_point {G Y Y' H Q Q' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
    [TopologicalSpace Y'] [Unique Y'] [T2Space Y'] [MulAction G Y'] [ContinuousSMul G Y']
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction G Q']
    {σ : CompactOperatorBundle G Y H Q} {σ' : CompactOperatorBundle G Y' H Q'} {k : ℕ}
    {R : G →* Matrix (Fin k) (Fin k) ℂ} {c : equivariantK0 σ.action}
    (h : σ.IsSplitRepresentationClass R c) {f : Y → Y'} {F : Q → Q'} (hF : IsBundleMap σ σ' f F)
    (hf : IsOpenEmbedding f) : σ'.IsSplitRepresentationClass R (hF.push hf c) := by
  obtain ⟨p, π, e, T, hπc, hπ, he, rfl, hT, hr, hR⟩ := h
  refine ⟨F p, π, e.map _ (sectionUnitMap_action _ (hF.extendSection_translate _)), T, hπc,
    fun g => by rw [← hF.map_smul, hπ, hF.map_act], fun i j => ?_, equivariantK0.map_of _ _ _, hT,
    ?_, hR⟩
  · show (sectionUnitMap _ (e.matrix i j)).fst = 0
    simp [sectionUnitMap, Unitization.algebraMap_eq_inl, he i j]
  · refine hr.trans
      (congrArg Set.range (funext fun x => funext fun i => Finset.sum_congr rfl fun l _ => ?_))
    have hv : ∀ u, (sectionUnitMap (hF.extendSection hf) u).snd.1 (F p) =
        u.snd.1 p := fun u => by
      simp [sectionUnitMap, Unitization.algebraMap_eq_inl, hF.extendSection_val,
        (hF.injective hf.injective).extend_apply]
    exact congrArg (fun A : H →L[ℂ] H => A (x l)) (hv _).symm

/-- Over a point of the trivial group the class of the trivial representation is the push-forward of
the unit. -/
theorem isStablePush_unitClass {G W Z H P : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Subsingleton G] [TopologicalSpace W] [Unique W]
    [MulAction G W] [ContinuousSMul G W]
    [TopologicalSpace Z] [Unique Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
    {t : H →ₗ[ℂ] H →ₗ[ℂ] H}
    (ht : ∀ v v' w w', inner ℂ (t v w) (t v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : H × H => t q.1 q.2)).topologicalClosure = ⊤)
    {J : EquivariantMap G W Z} (hJ : IsOpenEmbedding J.1) {z : equivariantK0 τ.action}
    (hz : τ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) z) :
    τ.IsStablePush hJ (trivialTwisting G W ℂ).unitClass z := by
  let T₀ := WithTrivialAction G PUnit.{1}
  let e : EquivariantMap G T₀ Z := ⟨.const _ default, fun _ _ => Subsingleton.elim _ _⟩
  have hfst : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (Z × T₀) Z).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  have : Unique G := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  let _ : Unique (T₀ × W) := ⟨⟨(default, default)⟩, fun _ => Subsingleton.elim _ _⟩
  have hV : Continuous (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) := continuous_const
  have hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1 := fun χ _ =>
    MonoidHom.ext fun g => by rw [Subsingleton.elim g 1, map_one, map_one]
  obtain ⟨c₀, hc₀, -⟩ := (τ.pullback e).existsUnique_isSplitRepresentationClass _ hV
  obtain ⟨R, _, _, τ', ⟨ν⟩⟩ := exists_pairing_of_tensor τ (τ.pullback e) ht hd
    EquivariantMap.fst hfst
  obtain ⟨z', hz', hz₁⟩ := ν.exists_isProduct_one hfst hz hc₀
  obtain ⟨c, hc, -⟩ := (τ'.pullback e).existsUnique_isSplitRepresentationClass _ hV
  let D : τ'.PointFrames J :=
    { Frames := τ'.PullbackFrames e
      twisting := τ'.pullback e
      unit := c
      isSplitRepresentationClass := hc
      frame := fun q => q.1.1.2
      isBundleMap :=
        { continuous_map := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
          proj_map := fun _ => Subsingleton.elim _ _
          map_act := fun _ _ => rfl
          map_smul := fun _ _ => rfl } }
  obtain ⟨w, hw, hw₁⟩ := (D.twisting.prodPairing W).exists_isProduct_one IsHomeomorph.id hc
    (isSplitRepresentationClass_oneClass_of_subsingleton _ (isSection_one _))
  exact ⟨_, _, _, τ.pullback e, c₀, R, _, _, τ', ν, D, z', hc₀, hz', w, hw,
    (hw₁.push_point D.isBundleMap _).unique hchar hz₁⟩

end CompactOperatorBundle

end KTheory

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle LieAlgebra.IsKilling

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- Points of a power and one more are the points of the next power. -/
theorem exists_snoc (G V : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace V]
    [MulAction G V] (k : ℕ) : ∃ s : EquivariantMap (Fin (k + 1) → G)
      (Along (powerHom G (Fin.castSucc (n := k))) (Fin k → V) ×
        Along (factorHom G (Fin.last k)) V) (Fin (k + 1) → V),
      IsHomeomorph s.1 ∧ ∀ q, s.1 q = Fin.snoc (α := fun _ => V) q.1.out q.2.out := by
  let E : Along (powerHom G (Fin.castSucc (n := k))) (Fin k → V) ×
      Along (factorHom G (Fin.last k)) V ≃ₜ (Fin (k + 1) → V) :=
    { toFun := fun q => Fin.snoc (α := fun _ => V) q.1.out q.2.out
      invFun := fun x => (Along.mk _ (Fin.init x), Along.mk _ (x (Fin.last k)))
      left_inv := fun q => Prod.ext (Fin.init_snoc (α := fun _ => V) _ _)
        (Fin.snoc_last (α := fun _ => V) _ _)
      right_inv := fun x => Fin.snoc_init_self x
      continuous_toFun := Continuous.finSnoc continuous_fst continuous_snd
      continuous_invFun := Continuous.prodMk (continuous_pi fun i => continuous_apply i.castSucc)
        (continuous_apply (Fin.last k)) }
  refine ⟨⟨⟨E, E.continuous⟩, fun g q => funext fun i => ?_⟩, E.isHomeomorph, fun _ => rfl⟩
  change Fin.snoc (α := fun _ => V) (g • q).1.out (g • q).2.out i =
    g i • Fin.snoc (α := fun _ => V) q.1.out q.2.out i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.snoc_last]; rfl
  | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  tubeAction tubeSMul circlesSMul continuousSMul_tube continuousSMul_circles

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- The tube around the units of one more circle. -/
theorem circlesTube_snoc {d k : ℕ} {ε : ℝ} {s : EquivariantMap (Fin (k + 1) → G)
      (Along (powerHom G (Fin.castSucc (n := k))) (Fin k → ThomSpace G d) ×
        Along (factorHom G (Fin.last k)) (ThomSpace G d)) (Fin (k + 1) → ThomSpace G d)}
    (hs : ∀ q, s.1 q = Fin.snoc q.1.out q.2.out) (v w) :
    (circlesTube G d ε (k + 1)).1 (s.1 (v, w)) = (snocMap k).1
      (Along.mk _ ((circlesTube G d ε k).1 v.out), Along.mk _ ((unitTube G d ε).1 w.out)) :=
  (congrArg (circlesTube G d ε (k + 1)).1 (hs (v, w))).trans
    (Fin.comp_snoc (unitTube G d ε).1 v.out w.out)

/-- **Powers of the unit class are push-forwards of Thom classes**, up to signs that do not depend
on the twisting. -/
theorem exists_powerPush (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {d : ℕ}
    (S₁ : SpinorModule G (ThomSpace G d) thomForm)
    (S : ∀ k, SpinorModule (Fin k → G) (Fin k → ThomSpace G d) powerForm) {ε : ℝ}
    (hε₁ : IsOpenEmbedding (unitTube G d ε).1) (hε : ∀ k, IsOpenEmbedding (circlesTube G d ε k).1) :
    ∃ η : ℕ → ℤˣ, ∀ {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [Nontrivial K] [TopologicalSpace P] [MulAction G P]
      {τ : CompactOperatorBundle G (Conjugation G) K P} (T : PowerSystem τ d)
      (x₁ : τ.TwistedKDegree d), (τ.suspension d).IsStablePush hε₁ S₁.thomClass x₁.val →
      ∀ k z, T.IsPowerClass k (fun _ => x₁) z →
        (T.twisting k).IsStablePush (hε k) (S k).thomClass ((η k : ℤ) • z.val) := by
  choose s hs hs' using fun k => exists_snoc G (ThomSpace G d) k
  choose σ hσ using fun k => exists_thomClass_snoc hG S₁ (S k) (S (k + 1)) (s k)
    (hs k).isOpenEmbedding (hs' k)
  obtain ⟨η₀, hη₀⟩ := (isFreeGenerator_thomClass hG (S 0)).exists_eq_smul
    (fun _ _ => eq_repOne_or_neg_pi hG) isFreeGenerator_unitClass
  refine ⟨Nat.rec η₀ fun k η => η * σ k, fun {K P} _ _ _ _ _ _ τ T x₁ hx₁ k => ?_⟩
  induction k with
  | zero =>
    intro z hz
    rw [hη₀]
    exact (isStablePush_unitClass (T.pairing 0).inner_tensor (T.pairing 0).dense_tensor (hε 0)
      hz).zsmul η₀
  | succ k ih =>
    rintro z ⟨w, hw, hz⟩
    exact .prod_along (PushPull.isHomeomorph_snocMap d k) (T.pairing k) (hε (k + 1)) (hs k)
      (circlesTube_snoc (hs' k)) (S k).augmentation_thomClass_eq_zero
      S₁.augmentation_thomClass_eq_zero (hσ k) (ih w hw) hx₁ hz

end FurtherProofs.PushForward
