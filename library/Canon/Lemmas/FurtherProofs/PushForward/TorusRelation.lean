/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FixedClass
import Canon.Lemmas.FurtherProofs.PushForward.RepPush
import Canon.Lemmas.FurtherProofs.PushForward.TorusFramesExists
import Canon.Lemmas.FurtherProofs.PushForward.TorusProduct
import Canon.Lemmas.FurtherProofs.PushForward.TorusSign

/-!
# Push-forwards over a torus of fixed points and near one of its points

A twisted class has two descriptions as a push-forward, along frames that come from twistings of a
point.  If the fixed points of an element in the source of the first frames form a torus, then a
multiple of the class is zero at this element, up to the class of the second frames.

## Main results

* `KTheory.CompactOperatorBundle.fixedClass_repAct`: the restriction to fixed points is linear.
* `KTheory.isZeroAlong_of_torus`: **the class that is zero.**
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

section rep

variable {K R : Type*} [Group K] [TopologicalSpace K] [Semiring R] [Algebra ℂ R]
  {σ : K →* (R →ₐ[ℂ] R)}

/-- Two multiples of a class that are proportional. -/
theorem repAct_sub_zsmul_eq_zero {a r r' : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} {n m : ℤ}
    {x : equivariantK0 σ} (h : repAct a (repAct r' x) = n • repAct r (m • x)) :
    repAct (repAct a r' - (n * m) • r) x = 0 := by
  rw [map_sub, AddMonoidHom.sub_apply, ← repAct_repAct, h, map_zsmul, map_zsmul, smul_smul,
    AddMonoidHom.zsmul_apply, sub_self]

/-- Restrictions of classes of representations compose. -/
theorem repRestrict_repRestrict {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup K] [CompactSpace K] (φ : G →ₜ* Γ) (χ : K →ₜ* G)
    (r : equivariantK0 (1 : Γ →* (ℂ →ₐ[ℂ] ℂ))) : repRestrict (map_continuous χ)
      (repRestrict (map_continuous φ) r) = repRestrict (map_continuous (φ.comp χ)) r :=
  equivariantK0.eq_of_character_eq fun k => by
    rw [character_repRestrict, character_repRestrict, character_repRestrict]
    rfl

end rep

section fixed

variable {Γ G K X V H Q : Type} [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]
  [Group K] [IsMulCommutative K] [TopologicalSpace K] [TopologicalSpace X] [T2Space X]
  [MulAction Γ X] [ContinuousSMul Γ X] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [T2Space V] [DistribMulAction Γ V] [SMulCommClass Γ ℝ V] [ContinuousSMul Γ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction Γ Q] (τ : CompactOperatorBundle Γ X H Q)
  (t : K) (φ : G →ₜ* Γ) (χ : K →ₜ* G)

/-- The restriction of classes to the fixed points is linear over the representation ring. -/
theorem CompactOperatorBundle.fixedClass_repAct (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)))
    (z : equivariantK0 ((τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).along φ).action) :
    τ.fixedClass t φ χ (repAct r z) =
      repAct (repRestrict (map_continuous χ) r) (τ.fixedClass t φ χ z) :=
  restrictMap_repAct _ _ r z

end fixed

variable {Γ G K Y A U X V H Q κ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group K]
  [IsMulCommutative K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
  [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
  [T2Space U] [FiniteDimensional ℝ U] [DistribMulAction Γ U] [SMulCommClass Γ ℝ U]
  [ContinuousSMul Γ U]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MulAction Γ X] [ContinuousSMul Γ X]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V] [DistribMulAction Γ V] [SMulCommClass Γ ℝ V]
  [ContinuousSMul Γ V] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction Γ Q] {τ : CompactOperatorBundle Γ X H Q}
  {J : EquivariantMap Γ (Y × U) (X × V)} {φ : G →ₜ* Γ} {χ : K →ₜ* G} {t : K}

-- The fixed points carry their actions through several layers of subtypes.
set_option maxHeartbeats 400000 in
/-- **Push-forwards over a torus of fixed points.**  The fixed points of `t` in the source of the
frames `D` are a torus times the fixed vectors.  If a class is the push-forward of `r u` along `D`
and of `r' u₁` along `D₁`, the push-forward `z'` of `u₁` is killed at `t` by the difference of
`a r'` and a multiple of `r`. -/
theorem isZeroAlong_of_torus (hJ : IsOpenEmbedding J.1)
    (D : (τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).PointFrames J)
    {q : D.Frames} {π : Γ →* unitary (H →L[ℂ] H)} (hq : D.IsSplitting q π)
    -- the torus in the fixed points
    {c : TorusPair K κ → Y} (hc : Continuous c)
    {J' : EquivariantMap K (TorusPair K κ × fixedVectors U (φ.comp χ).toMonoidHom t)
      (fixedPart (Along (φ.comp χ) X) t × fixedVectors V (φ.comp χ).toMonoidHom t)}
    (hJ' : IsOpenEmbedding J'.1)
    (hcJ : ∀ z, (fixedVal (J'.1 z).1, (J'.1 z).2.1) = J.1 (c z.1, z.2.1))
    (hrange : ∀ z : fixedPart (Along (φ.comp χ) X) t × fixedVectors V (φ.comp χ).toMonoidHom t,
      (fixedVal z.1, z.2.1) ∈ Set.range J.1 → z ∈ Set.range J'.1)
    {ρ : (κ → Circle) →* (fixedVectors V (φ.comp χ).toMonoidHom t →L[ℝ]
      fixedVectors V (φ.comp χ).toMonoidHom t)}
    (hρ : Continuous fun z : (κ → Circle) × fixedVectors V (φ.comp χ).toMonoidHom t => ρ z.1 z.2)
    (hρk : ∀ s (k : K) v, ρ s (k • v) = k • ρ s v)
    (hρJ : ∀ s x₁ x₂ w, J'.1 (WithTrivialAction.mk (s * x₁, x₂), w) =
      ((J'.1 (WithTrivialAction.mk (x₁, x₂), w)).1,
        ρ s (J'.1 (WithTrivialAction.mk (x₁, x₂), w)).2))
    (hfix : ∀ (k : K) (x : fixedPart (Along (φ.comp χ) X) t), k • x = x)
    -- the theta functions
    {M : Matrix κ κ ℤ} {θ : (κ → ℝ) → (κ → ℝ) → unitary (H →L[ℂ] H)}
    (hθ : ∀ v, Continuous fun z : (κ → ℝ) × (κ → ℝ) => (θ z.1 z.2 : H →L[ℂ] H) v)
    (hθF : ∀ x y, (D.frame (q, (c (torusPoint K κ x y), 0))).1.2 =
      τ.act (D.frame (q, (c (torusPoint K κ 0 y), 0))).1.2 (θ x y))
    (hθM : ∀ x y (z z' : κ → ℤ),
      (θ (x + fun i => (z i : ℝ)) (y + fun i => (z' i : ℝ)) : H →L[ℂ] H) =
        (Circle.exp (2 * Real.pi * ∑ i, ∑ j, x i * M i j * z' j) : ℂ) • (θ x y : H →L[ℂ] H))
    -- the chart at the unit
    {b : EquivariantMap G A (Along φ Y)} (hb : IsOpenEmbedding b.1)
    {δ : TorusPlane K κ → A} (hδ : IsProperMap δ)
    (hδk : ∀ (k : K) v, δ (k • v) = χ.toMonoidHom k • δ v)
    (hδt : ∀ a : A, χ t • a = a → a ∈ Set.range δ)
    {c₀ : EquivariantMap K (TorusPlane K κ) (TorusPair K κ)} (hc₀ : IsOpenEmbedding c₀.1)
    (hcb : ∀ v, c (c₀.1 v) = (b.1 (δ v)).out)
    (hJb : IsOpenEmbedding (ConjugationTwisting.alongLeft φ J b).1)
    -- an eigenvector
    {v₀ : H} (hv₀ : ‖v₀‖ = 1) {ν : K →* ℂ} (hν : Continuous ν)
    (heig : ∀ k, (π (φ (χ k)) : H →L[ℂ] H) v₀ = ν k • v₀)
    -- the sign and the classes of functions
    {q₀ : TorusPlane K κ → ℝ} {S₀ : SpinorModule K (TorusPlane K κ) q₀} {ε : ℤˣ}
    (hε : IsTorusSign S₀ hc₀ ε) {s : ScalarK G A} {a : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))}
    (hab : scalarPull (ψ := χ.toMonoidHom) (map_continuous χ) hδ hδk s = repAct a S₀.thomClass)
    -- another description of the push-forward, and that near the unit
    {W : Type} [TopologicalSpace W] [MulAction Γ W] [ContinuousSMul Γ W]
    {J₁ : EquivariantMap Γ W (X × V)} {hJ₁ : IsOpenEmbedding J₁.1}
    {hJ₂ : IsOpenEmbedding (ConjugationTwisting.alongMap φ J₁).1}
    {D₁ : (τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).PointFrames J₁}
    {u : ScalarK Γ U} (hu : u ∈ (trivialTwisting Γ U ℂ).twistedK)
    {u₁ : ScalarK Γ W} (hu₁ : u₁ ∈ (trivialTwisting Γ W ℂ).twistedK)
    {u₂ : ScalarK G (A × Along φ U)} (hu₂ : u₂ ∈ (trivialTwisting G _ ℂ).twistedK)
    (hp : (trivialPairing G A (Along φ U)).IsProduct s (scalarPull (ψ := φ.toMonoidHom)
      (W := Along φ U) (v := Along.out) (map_continuous φ) isProperMap_id (fun _ _ => rfl) u) u₂)
    {m : ℤ} (hm : ∀ (D₀ : ((τ.pullback (compFst (V := V)
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).along φ).PointFrames
          (ConjugationTwisting.alongLeft φ J b)) (D₂ : ((τ.pullback (compFst (V := V)
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).along φ).PointFrames
          (ConjugationTwisting.alongMap φ J₁)) (z z' : _),
      D₀.IsPush hJb u₂ z → D₂.IsPush hJ₂ (scalarPull (W := Along φ W) (v := Along.out)
        (map_continuous φ) isProperMap_id (fun _ _ => rfl) u₁) z' → z = m • z')
    {r r' : equivariantK0 (1 : Γ →* (ℂ →ₐ[ℂ] ℂ))} {z z' : _}
    (hz : D.IsPush hJ (scalarPull (ψ := MonoidHom.id Γ) continuous_id (v := Prod.snd)
      isProperMap_snd_of_compactSpace (fun _ _ => rfl) (repAct r u)) z)
    (hz₁ : D₁.IsPush hJ₁ (repAct r' u₁) z) (hz' : D₁.IsPush hJ₁ u₁ z') :
    (τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).IsZeroAlong (φ.comp χ) t
        (repAct a (repRestrict (map_continuous (φ.comp χ)) r') -
          (ε * M.det * m : ℤ) • repRestrict (map_continuous (φ.comp χ)) r) z' := by
  let w : TorusPlane K κ × fixedVectors U (φ.comp χ).toMonoidHom t → A × Along φ U :=
    Prod.map δ fun z => Along.mk φ z.1
  have hf := isProperMap_fixedVectors (V := U) (φ.comp χ).toMonoidHom t
  have hw : IsProperMap w := hδ.prodMap hf
  have hwk : ∀ (k : K) z, w (k • z) = χ.toMonoidHom k • w z := fun k z =>
    Prod.ext (hδk k z.1) rfl
  obtain ⟨E, ψ, hψ, D₀, rfl, hπ, h, h₀⟩ := exists_torusFrames hJ D hq hc hJ' hcJ hrange hρ hρk hρJ
    hθ hθF hθM hb hw hwk (fun _ => rfl) hδt hc₀ hcb hJb hv₀ hν heig
  -- the classes near the unit
  obtain ⟨z₀, hz₀, -⟩ := D₀.existsUnique_isPush hJb hu₂
  obtain ⟨D₂, hD₂⟩ := D₁.exists_along hJ₁ φ hJ₂
  have h₁ := hm D₀ D₂ z₀ _ hz₀ (hD₂ hz')
  have h₂ := (D₁.existsUnique_isPush hJ₁ (repAct_mem_twistedK hu₁ r')).unique hz₁ (hz'.repAct r')
  have hur : scalarPull (ψ := φ.toMonoidHom) (W := Along φ U) (v := Along.out) (map_continuous φ)
      isProperMap_id (fun _ _ => rfl) (repAct r u) =
        repAct (repRestrict (map_continuous φ) r) (scalarPull (ψ := φ.toMonoidHom) (W := Along φ U)
          (v := Along.out) (map_continuous φ) isProperMap_id (fun _ _ => rfl) u) :=
    restrictMap_repAct _ _ r u
  have hpr := hp.repAct_repAct (repOne G) (repRestrict (map_continuous φ) r)
  rw [repAct_repOne, repAct_repOne, ← hur] at hpr
  have hur₀ := repAct_mem_twistedK hu r
  -- the torus
  obtain ⟨y, hy, hay⟩ := exists_isProduct_fixedVectors (t := t)
    S₀.augmentation_thomClass_eq_zero hδ hδk hab hur₀ hpr hw hwk (fun _ => rfl)
      (repClass (invTwistRep (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) ν)
        (continuous_invTwistRep continuous_const hν))
  have hX : LocallyCompactSpace (fixedPart (Along (φ.comp χ) X) t) := by
    have h : IsClosed (fixedPart (Along (φ.comp χ) X) t : Set (Along (φ.comp χ) X)) :=
      isClosed_eq (continuous_const_smul t) continuous_id
    have : LocallyCompactSpace (Along (φ.comp χ) X) := ‹LocallyCompactSpace X›
    exact h.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have h₅ := hε _ _ _ H _ (τ.fixed (φ.comp χ) t) E v₀ ν ψ hψ _ y hfix hv₀
    (fun k => (congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) v₀) (hπ k)).trans (heig k))
    (repAct_mem_twistedK (scalarPull_mem_twistedK _ _ _ hur₀) _) hy
  have h₃ : repAct a (τ.fixedClass t φ χ (alongK0 _ φ z)) = (ε * E.M.det : ℤ) •
      τ.fixedClass t φ χ (repAct (repRestrict (map_continuous φ) r) z₀) :=
    (congrArg (repAct a) ((h (repAct r u) z hur₀ hz).trans h₅)).trans
      ((map_zsmul (repAct a) _ _).trans (congrArg ((ε * E.M.det : ℤ) • ·) (Eq.trans
        ((map_repAct _ _ _ _).symm.trans (congrArg hψ.push ((map_repAct _ _ _ _).symm.trans
          (congrArg (scalarPush _ _) hay.symm))))
        (h₀ _ _ (repAct_mem_twistedK hu₂ _)
          (hz₀.repAct (repRestrict (map_continuous φ) r))).symm)))
  -- the restrictions to the fixed points
  have e₁ := (congrArg (τ.fixedClass t φ χ) ((congrArg (alongK0 _ φ) h₂).trans
    (alongK0_repAct _ φ r' z'))).trans ((τ.fixedClass_repAct t φ χ _ _).trans
      (congrArg (fun s => repAct s (τ.fixedClass t φ χ (alongK0 _ φ z')))
        (repRestrict_repRestrict φ χ r')))
  have e₂ := (τ.fixedClass_repAct t φ χ (repRestrict (map_continuous φ) r) z₀).trans
    (congrArg₂ (fun s y => repAct s y) (repRestrict_repRestrict φ χ r)
      ((congrArg (τ.fixedClass t φ χ) h₁).trans (map_zsmul _ _ _)))
  exact isZeroAlong_comp_iff.2 ((τ.isZeroAlong_iff_fixedClass t φ χ _ _).2 ⟨repOne K,
    (character_repOne t).trans_ne one_ne_zero, (repAct_repOne _).trans (repAct_sub_zsmul_eq_zero
      ((congrArg (repAct a) e₁).symm.trans (h₃.trans (congrArg _ e₂))))⟩)

end KTheory
