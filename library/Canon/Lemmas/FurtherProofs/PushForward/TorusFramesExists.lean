/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusFrames
import Canon.Lemmas.FurtherProofs.PushForward.TorusRestriction

/-!
# Push-forward on a torus of fixed points

A twisted class is pushed forward along frames that come from a twisting of a point, and restricted
to the points that an element of a commutative group fixes.  If the sources of the frames that are
fixed form a torus, the restriction is a push-forward along frames over this torus, and so is that
of a class that is pushed forward near one point of it.

## Main results

* `KTheory.CompactOperatorBundle.IsLineMap.push_scalarPush`: the line map on an open part.
* `KTheory.CompactOperatorBundle.PointFrames.IsSplitting.exists_alongLeft`,
  `KTheory.CompactOperatorBundle.PointFrames.IsSplitting.exists_fixedFrame`: frames near a point and
  over the fixed points.
* `KTheory.exists_torusFrames`: the frames over the torus.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

section scalar

variable {K V W : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace V] [MulAction K V]
  [ContinuousSMul K V] [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W]

/-- The pull-back of functions is linear over the representation ring. -/
theorem scalarPull_repAct {v : W → V} (hv : IsProperMap v)
    (hvk : ∀ (k : K) w, v (k • w) = MonoidHom.id K k • v w)
    (r : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))) (u : ScalarK K V) :
    scalarPull continuous_id hv hvk (repAct r u) =
      repAct r (scalarPull continuous_id hv hvk u) := by
  have h : ∀ u, scalarPull continuous_id hv hvk u = equivariantK0.map
      (sectionUnitMap (scalarsComp (G := K) (K := K) hv))
        (sectionUnitMap_action_along _ (scalarsComp_translate hv hvk)) u :=
    DFunLike.congr_fun (AlgAction.k0_hom_ext fun P => by
      simp only [scalarPull, restrictMap_of, equivariantK0.map_of]
      rfl)
  rw [h, h, map_repAct]

end scalar

namespace CompactOperatorBundle

section line

variable {G Ω Ω' Z H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Ω] [T2Space Ω] [MulAction G Ω] [ContinuousSMul G Ω]
  [TopologicalSpace Ω'] [MulAction G Ω'] [ContinuousSMul G Ω'] [TopologicalSpace Z]
  [MulAction G Z] [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G Z H P} {J : Ω → Z} {F : Ω → P} {v : H}
  {φ : (trivialTwisting G Ω ℂ).sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra}
  {φ' : (trivialTwisting G Ω' ℂ).sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra}
  {k : EquivariantMap G Ω' Ω}

/-- **The line map on an open part** is the extension by zero followed by the line map. -/
theorem IsLineMap.push_scalarPush (hφ : τ.IsLineMap J F v φ) (hJ : Function.Injective J)
    (hF : ∀ w, τ.proj (F w) = J w) (hk : IsOpenEmbedding k.1)
    (hφ' : τ.IsLineMap (fun w => J (k.1 w)) (fun w => F (k.1 w)) v φ') (u : ScalarK G Ω') :
    hφ.push (scalarPush k hk u) = hφ'.push u := by
  have hb := isBundleMap_scalar k
  have h₁ : ∀ b w, (hb.extendSection hk b).1 (unitFrame G (k.1 w)) = b.1 (unitFrame G w) :=
    fun b w => (hb.injective hk.injective).extend_apply b.1 0 (unitFrame G w)
  have h₀ : ∀ b, ∀ w ∉ Set.range k.1, (hb.extendSection hk b).1 (unitFrame G w) = 0 :=
    fun b w hw => Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => hw ⟨r.1, congrArg Prod.fst hr⟩
  have h : ∀ b, φ (hb.extendSection hk b) = φ' b := fun b => Subtype.ext (funext fun p => by
    by_cases hp : τ.proj p ∈ Set.range J
    · obtain ⟨w, hw⟩ := hp
      obtain ⟨u, rfl⟩ := τ.exists_act_eq (F w) p ((hF w).trans hw)
      rw [hφ.apply_act]
      by_cases hw' : w ∈ Set.range k.1
      · obtain ⟨w, rfl⟩ := hw'
        rw [hφ'.apply_act, h₁]
      · rw [h₀ b w hw', map_zero, zero_smul, hφ'.apply_eq_zero]
        exact fun ⟨w', h'⟩ => hw' ⟨w', hJ (h'.trans hw.symm)⟩
    · rw [hφ.apply_eq_zero _ _ hp, hφ'.apply_eq_zero _ _ fun ⟨w, hw⟩ => hp ⟨_, hw⟩])
  exact k0_map_map_eq _ _ _ _ _ _ (fun c => Unitization.ext
    (by simp [sectionUnitMap, Unitization.algebraMap_eq_inl])
    (by simp [sectionUnitMap, Unitization.algebraMap_eq_inl, h])) u

end line

section along

variable {Γ G K X X' H P P' : Type*} [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]
  [Group K] [TopologicalSpace K] [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction Γ P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle Γ X H P} {τ' : CompactOperatorBundle K X' H P'} {φ : G →ₜ* Γ}
  {χ : K →ₜ* G} {f : X' → Along φ X} {E : P' → Along φ P}

/-- The pull-back of a class that is read for another group. -/
theorem IsBundleMapAlong.pullClass_alongK0
    (hb : IsBundleMapAlong χ.toMonoidHom τ' (τ.along φ) f E) (hf : IsProperMap f)
    (hb' : IsBundleMapAlong (φ.comp χ).toMonoidHom τ' τ (fun x => (f x).out) fun p => (E p).out)
    (hf' : IsProperMap fun x => (f x).out) (z : equivariantK0 τ.action) :
    hb.pullClass hf (map_continuous χ) (τ.alongK0 φ z) =
      hb'.pullClass hf' (map_continuous (φ.comp χ)) z := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (hb.pullClass hf (map_continuous χ)).comp (τ.alongK0 φ))
    (ψ := hb'.pullClass hf' (map_continuous (φ.comp χ))) fun P => ?_) z
  simp only [AddMonoidHom.comp_apply, alongK0, IsBundleMapAlong.pullClass, restrictMap_of,
    equivariantK0.restrict_of, equivariantK0.map_of]
  refine congrArg equivariantK0.of ?_
  simp only [EquivariantIdempotent.map, mapIdempotent, equivariantK0.restrictIdempotent]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  generalize P.matrix i j = a
  ext
  · simp [sectionUnitMap, alongUnit, Unitization.algebraMap_eq_inl]
  · simp [sectionUnitMap, alongUnit, Unitization.algebraMap_eq_inl]
    rfl

end along

/-- **Frames of a point near a point of the first factor**, for another group. -/
theorem PointFrames.IsSplitting.exists_alongLeft {Γ G Y A U Z H P : Type} [Group Γ]
    [TopologicalSpace Γ] [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction Γ Y]
    [ContinuousSMul Γ Y] [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A]
    [TopologicalSpace U] [MulAction Γ U] [ContinuousSMul Γ U] [TopologicalSpace Z] [MulAction Γ Z]
    [ContinuousSMul Γ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] [TopologicalSpace P] [MulAction Γ P] {τ : CompactOperatorBundle Γ Z H P}
    {J : EquivariantMap Γ (Y × U) Z} {D : τ.PointFrames J} {q : D.Frames}
    {π : Γ →* unitary (H →L[ℂ] H)} (hq : D.IsSplitting q π) (φ : G →ₜ* Γ)
    (b : EquivariantMap G A (Along φ Y)) :
    ∃ (D₀ : (τ.along φ).PointFrames (ConjugationTwisting.alongLeft φ J b)) (q₀ : D₀.Frames),
      D₀.IsSplitting q₀ (π.comp φ.toMonoidHom) ∧
      ∀ x, D₀.frame (q₀, x) = Along.mk φ (D.frame (q, ((b.1 x.1).out, x.2.out))) := by
  let κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H (Along φ D.Frames) :=
    D.twisting.along φ
  have hκ : IsBundleMapAlong φ.toMonoidHom κ D.twisting
      (id : PUnit → PUnit) (fun p : Along φ D.Frames => p.out) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid : IsProperMap (id : PUnit.{1} → PUnit) := isProperMap_id
  have hE : IsBundleMap (κ.prodSpace (A × Along φ U)) (τ.along φ)
      (fun x => (ConjugationTwisting.alongLeft φ J b).1 x.2)
      fun p : Along φ D.Frames × (A × Along φ U) =>
        Along.mk φ (D.frame (p.1.out, ((b.1 p.2.1).out, p.2.2.out))) :=
    { continuous_map := D.isBundleMap.continuous_map.comp (continuous_fst.prodMk
        ((b.1.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)))
      proj_map := fun p => D.isBundleMap.proj_map (p.1.out, ((b.1 p.2.1).out, p.2.2.out))
      map_act := fun p u => D.isBundleMap.map_act (p.1.out, ((b.1 p.2.1).out, p.2.2.out)) u
      map_smul := fun g p => (congrArg (fun y : Along φ Y =>
          D.frame (φ g • p.1.out, (y.out, φ g • p.2.2.out))) (b.2 g p.2.1)).trans
        (D.isBundleMap.map_smul (φ g) (p.1.out, ((b.1 p.2.1).out, p.2.2.out))) }
  let D₀ : (τ.along φ).PointFrames (ConjugationTwisting.alongLeft φ J b) :=
    { Frames := Along φ D.Frames
      twisting := κ
      unit := hκ.pullClass hid (map_continuous φ) D.unit
      isSplitRepresentationClass := D.isSplitRepresentationClass.pullClass hκ hid (map_continuous φ)
      frame := _
      isBundleMap := hE }
  refine ⟨D₀, Along.mk φ q, ⟨fun v => (hq.continuous_rep v).comp (map_continuous φ),
    fun g => hq.smul_frame (φ g), ?_⟩, fun _ => rfl⟩
  obtain ⟨e, T, he, hD, hT, hr, hR⟩ := hq.exists_idempotent
  obtain ⟨e', T', hee, he', hT', hr', hR'⟩ := exists_restricted_realisation (m := 1)
    (R := (1 : Γ →* Matrix (Fin 1) (Fin 1) ℂ)) (map_continuous φ) hκ hid (p' := Along.mk φ q) rfl
    he hT hr fun g w => (congrArg T (Matrix.one_mulVec w)).trans (hR g w)
  exact ⟨e', T', he', (congrArg _ hD).trans hee, hT', hr', fun g w =>
    (congrArg T' (Matrix.one_mulVec w).symm).trans (hR' g w)⟩

/-- **Frames of a point over fixed points.** -/
theorem PointFrames.IsSplitting.exists_fixedFrame {Γ K W W' X V H P : Type} [Group Γ]
    [TopologicalSpace Γ] [Group K] [IsMulCommutative K] [TopologicalSpace K] [TopologicalSpace W]
    [MulAction Γ W] [ContinuousSMul Γ W] [TopologicalSpace W'] [MulAction K W']
    [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [DistribMulAction Γ V] [SMulCommClass Γ ℝ V] [ContinuousSMul Γ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction Γ P] {τ : CompactOperatorBundle Γ X H P}
    {J : EquivariantMap Γ W (X × V)} {D : (τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).PointFrames J} {q : D.Frames}
    {π : Γ →* unitary (H →L[ℂ] H)} (hq : D.IsSplitting q π) {ω : K →ₜ* Γ} {t : K} {w : W' → W}
    (hw : Continuous w) (hwk : ∀ (k : K) z, w (k • z) = ω k • w z)
    {j : W' → fixedPart (Along ω X) t × fixedVectors V ω.toMonoidHom t}
    (hj : ∀ z, (fixedVal (j z).1, (j z).2.1) = J.1 (w z)) :
    ∃ F : W' → τ.FixedFrames ω t, Continuous F ∧
      (∀ z, (F z).1 = Along.mk ω (D.frame (q, w z)).1.2) ∧
      (∀ k z, k • F z = (τ.fixed ω t).act (F (k • z)) (π (ω k))) ∧
      (∀ z, (τ.fixed ω t).proj (F z) = (j z).1) ∧
      ∀ z, τ.fixedFrame ω t (F z, (j z).2) = D.frame (q, w z) := by
  have hproj : ∀ x, (D.frame (q, x)).1.1 = J.1 x := fun x => D.isBundleMap.proj_map (q, x)
  have hproj' : ∀ z, τ.proj (D.frame (q, w z)).1.2 = fixedVal (j z).1 := fun z =>
    ((D.frame (q, w z)).2.symm.trans (congrArg Prod.fst (hproj (w z)))).trans
      (congrArg Prod.fst (hj z)).symm
  refine ⟨fun z => ⟨Along.mk ω (D.frame (q, w z)).1.2,
      (congrArg (fun x => Along.mk ω x ∈ fixedPart (Along ω X) t) (hproj' z)).mpr (j z).1.2⟩,
    (continuous_snd.comp (continuous_subtype_val.comp
      (D.isBundleMap.continuous_map.comp (continuous_const.prodMk hw)))).subtype_mk _,
    fun _ => rfl, fun k z => Subtype.ext ?_, fun z => Subtype.ext (hproj' z),
    fun z => Subtype.ext (Prod.ext ((congrArg (fun x : X => (x, (j z).2.1)) (hproj' z)).trans
      ((hj z).trans (hproj (w z)).symm)) rfl)⟩
  have h : ω k • D.frame (q, w z) = (τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).act
        (D.frame (q, w (k • z))) (π (ω k)) :=
    (D.isBundleMap.map_smul (ω k) (q, w z)).symm.trans
      ((congrArg D.frame (Prod.ext (hq.smul_frame (ω k)) (hwk k z).symm)).trans
        (D.isBundleMap.map_act (q, w (k • z)) (π (ω k))))
  exact congrArg (fun r => r.1.2) h

end CompactOperatorBundle

section frames

variable {Γ G K Y A U X V H Q κ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group K]
  [IsMulCommutative K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
  [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [T2Space U] [DistribMulAction Γ U]
  [SMulCommClass Γ ℝ U] [ContinuousSMul Γ U]
  [TopologicalSpace X] [T2Space X] [MulAction Γ X] [ContinuousSMul Γ X]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [DistribMulAction Γ V]
  [SMulCommClass Γ ℝ V] [ContinuousSMul Γ V] [Fintype κ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction Γ Q] {τ : CompactOperatorBundle Γ X H Q}
  {J : EquivariantMap Γ (Y × U) (X × V)} {φ : G →ₜ* Γ} {χ : K →ₜ* G} {t : K}

-- The fixed points carry their actions through several layers of subtypes.
set_option maxHeartbeats 400000 in
/-- **The push-forward on a torus of fixed points.**  The fixed points of `t` in the source are the
torus times the fixed vectors.  The push-forward of functions on `U`, and that of functions near one
point of the torus, restrict to push-forwards along frames over it. -/
theorem exists_torusFrames (hJ : IsOpenEmbedding J.1)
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
    {δ : TorusPlane K κ → A}
    {w : TorusPlane K κ × fixedVectors U (φ.comp χ).toMonoidHom t → A × Along φ U}
    (hw : IsProperMap w) (hwk : ∀ (k : K) z, w (k • z) = χ.toMonoidHom k • w z)
    (hwv : ∀ z, w z = (δ z.1, Along.mk φ z.2.1))
    (hδt : ∀ a : A, χ t • a = a → a ∈ Set.range δ)
    {c₀ : EquivariantMap K (TorusPlane K κ) (TorusPair K κ)} (hc₀ : IsOpenEmbedding c₀.1)
    (hcb : ∀ v, c (c₀.1 v) = (b.1 (δ v)).out)
    (hJb : IsOpenEmbedding (ConjugationTwisting.alongLeft φ J b).1)
    -- an eigenvector
    {v₀ : H} (hv₀ : ‖v₀‖ = 1) {ν : K →* ℂ} (hν : Continuous ν)
    (heig : ∀ k, (π (φ (χ k)) : H →L[ℂ] H) v₀ = ν k • v₀) :
    ∃ (E : (τ.fixed (φ.comp χ) t).TorusFrames κ (fixedVectors U (φ.comp χ).toMonoidHom t)
        (fixedVectors V (φ.comp χ).toMonoidHom t))
      (ψ : _) (hψ : ((τ.fixed (φ.comp χ) t).prodSpace
        (fixedVectors V (φ.comp χ).toMonoidHom t)).IsLineMap E.J.1
          (fun q => (E.F q, (E.J.1 q).2)) v₀ ψ)
      (D₀ : ((τ.pullback (compFst (V := V)
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).along φ).PointFrames
          (ConjugationTwisting.alongLeft φ J b)),
      E.M = M ∧ (∀ k, E.π k = π (φ (χ k))) ∧
      (∀ (u : ScalarK Γ U) (z : _), u ∈ (trivialTwisting Γ U ℂ).twistedK →
        D.IsPush hJ (scalarPull (ψ := MonoidHom.id Γ) continuous_id (v := Prod.snd)
          isProperMap_snd_of_compactSpace (fun _ _ => rfl) u) z →
        τ.fixedClass t φ χ ((τ.pullback (compFst (V := V)
          (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X))).alongK0 φ z) =
          hψ.push (scalarPull (ψ := MonoidHom.id K) continuous_id (v := Prod.snd)
            isProperMap_snd_of_compactSpace (fun _ _ => rfl)
              (repAct (repClass (invTwistRep (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) ν)
                (continuous_invTwistRep continuous_const hν))
                (scalarPull (ψ := (φ.comp χ).toMonoidHom) (map_continuous (φ.comp χ))
                  (v := Subtype.val) (isProperMap_fixedVectors _ t) (fun _ _ => rfl) u)))) ∧
      ∀ (u : ScalarK G (A × Along φ U)) (z : _), u ∈ (trivialTwisting G _ ℂ).twistedK →
        D₀.IsPush hJb u z → τ.fixedClass t φ χ z =
          hψ.push (scalarPush (c₀.prodMap ⟨ContinuousMap.id _, fun _ _ => rfl⟩)
            (hc₀.prodMap IsOpenEmbedding.id)
            (repAct (repClass (invTwistRep (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) ν)
              (continuous_invTwistRep continuous_const hν))
              (scalarPull (ψ := χ.toMonoidHom) (map_continuous χ) hw hwk u))) := by
  have hJi : Function.Injective J.1 := hJ.injective
  -- the torus is fixed
  have hck : ∀ (k : K) x, φ (χ k) • c x = c x := fun k x => by
    have h := J'.2 k (x, 0)
    rw [Prod.smul_mk, smul_zero, show k • x = x from rfl] at h
    have h' := (hcJ (x, 0)).symm.trans ((congrArg (fun z => (fixedVal z.1, z.2.1)) h).trans
      (congrArg (φ (χ k) • ·) (hcJ (x, 0))))
    exact (congrArg Prod.fst (hJi (h'.trans (J.2 (φ (χ k)) _).symm))).symm
  let wc : TorusPair K κ × fixedVectors U (φ.comp χ).toMonoidHom t → Y × U := fun z =>
    (c z.1, z.2.1)
  have hwc : IsProperMap wc := hc.isProperMap.prodMap (isProperMap_fixedVectors _ t)
  have hwck : ∀ (k : K) z, wc (k • z) = (φ.comp χ).toMonoidHom k • wc z := fun k z =>
    Prod.ext (hck k z.1).symm rfl
  -- the frames over it
  obtain ⟨F, hFc, hFv, hFk, hFp, hFE⟩ := hq.exists_fixedFrame hwc.continuous hwck hcJ
  have hF : ∀ z, ((τ.fixed (φ.comp χ) t).prodSpace (fixedVectors V (φ.comp χ).toMonoidHom t)).proj
      (F z, (J'.1 z).2) = J'.1 z := fun z => Prod.ext (hFp z) rfl
  have hb₀ := τ.isBundleMapAlong_fixedFrame (V := V) t φ χ
  have hf₀ := isProperMap_fixed X t V φ χ
  have hb₁ : IsBundleMapAlong (φ.comp χ).toMonoidHom ((τ.fixed (φ.comp χ) t).prodSpace
      (fixedVectors V (φ.comp χ).toMonoidHom t)) (τ.pullback (compFst (V := V)
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ X X)))
      (fun z => (fixedVal z.1, z.2.1)) fun q => τ.fixedFrame (φ.comp χ) t q :=
    ⟨hb₀.continuous_map, hb₀.proj_map, hb₀.map_act, hb₀.map_smul⟩
  obtain ⟨ψ, hψ, hψz⟩ := hq.exists_isLineMap hb₁ hf₀ hJ hJ' hwc hwck hcJ hrange hF hFE hv₀ hν heig
  let E : (τ.fixed (φ.comp χ) t).TorusFrames κ (fixedVectors U (φ.comp χ).toMonoidHom t)
      (fixedVectors V (φ.comp χ).toMonoidHom t) :=
    { J := J'
      isOpenEmbedding := hJ'
      ρ := ρ
      continuous_rho := hρ
      rho_smul := hρk
      map_mul := hρJ
      F := F
      continuous_frame := hFc
      proj_frame := hFp
      π := fun k => π (φ (χ k))
      smul_frame := hFk
      M := M
      θ := θ
      continuous_theta := hθ
      frame_eq := fun x y => Subtype.ext ((hFv _).trans ((hθF x y).trans
        (congrArg (τ.act · (θ x y)) (hFv (torusPoint K κ 0 y, 0)).symm)))
      theta_add := hθM }
  -- the frames near the unit
  obtain ⟨D₀, q₀, hq₀, hD₀⟩ := hq.exists_alongLeft φ b
  refine ⟨E, ψ, hψ, D₀, rfl, fun _ => rfl, fun u z hu hz => ?_, ?_⟩
  · refine (hb₀.pullClass_alongK0 hf₀ hb₁ hf₀ z).trans
      ((hψz _ z (scalarPull_mem_twistedK _ _ _ hu) hz).trans (congrArg hψ.push ?_))
    have hp : IsProperMap fun z : TorusPair K κ × fixedVectors U (φ.comp χ).toMonoidHom t =>
        (z.2.1 : U) := (isProperMap_fixedVectors _ t).comp isProperMap_snd_of_compactSpace
    have h₁ := scalarPull_scalarPull (ψ := MonoidHom.id Γ) continuous_id (v := Prod.snd)
      (isProperMap_snd_of_compactSpace (X := Y)) (fun _ _ => rfl) (map_continuous (φ.comp χ)) hwc
      hwck (ω := (φ.comp χ).toMonoidHom) (map_continuous (φ.comp χ)) hp (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) u
    have h₂ := scalarPull_scalarPull (ψ := (φ.comp χ).toMonoidHom) (map_continuous (φ.comp χ))
      (v := Subtype.val) (isProperMap_fixedVectors _ t) (fun _ _ => rfl) (χ := MonoidHom.id K)
      continuous_id (w := Prod.snd) (isProperMap_snd_of_compactSpace (X := TorusPair K κ))
      (fun _ _ => rfl) (ω := (φ.comp χ).toMonoidHom) (map_continuous (φ.comp χ)) hp (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) u
    exact (congrArg (repAct _) (h₁.trans h₂.symm)).trans (scalarPull_repAct _ _ _ _).symm
  · have hcx : ∀ x : TorusPlane K κ × fixedVectors U (φ.comp χ).toMonoidHom t,
        ((b.1 (w x).1).out, (w x).2.out) = wc (c₀.1 x.1, x.2) := fun x => by
      rw [hwv]
      exact Prod.ext (hcb x.1).symm rfl
    let k : EquivariantMap K (TorusPlane K κ × fixedVectors U (φ.comp χ).toMonoidHom t)
        (TorusPair K κ × fixedVectors U (φ.comp χ).toMonoidHom t) :=
      c₀.prodMap ⟨ContinuousMap.id _, fun _ _ => rfl⟩
    have hk : IsOpenEmbedding k.1 := hc₀.prodMap IsOpenEmbedding.id
    have hrange₀ : ∀ z : fixedPart (Along (φ.comp χ) X) t × fixedVectors V (φ.comp χ).toMonoidHom t,
        (Along.mk φ (fixedVal z.1, z.2.1) : Along φ (X × V)) ∈
          Set.range (ConjugationTwisting.alongLeft φ J b).1 → z ∈ Set.range (J'.compMap k).1 := by
      rintro z ⟨⟨a, v⟩, hav⟩
      obtain ⟨⟨x, u⟩, rfl⟩ := hrange z ⟨_, hav⟩
      have h := hJi ((show J.1 ((b.1 a).out, v.out) = _ from hav).trans (hcJ (x, u)))
      have ha : χ t • a = a := hb.injective ((b.2 (χ t) a).trans
        ((congrArg (φ (χ t) • ·) (congrArg Prod.fst h)).trans
          ((hck t x).trans (congrArg Prod.fst h).symm)))
      obtain ⟨y, rfl⟩ := hδt a ha
      have hc' : J.1 (c x, u.1) = J.1 (c (c₀.1 y), u.1) :=
        congrArg (fun y => J.1 (y, u.1)) ((congrArg Prod.fst h).symm.trans (hcb y).symm)
      have hJ'' := (hcJ (x, u)).trans (hc'.trans (hcJ (c₀.1 y, u)).symm)
      exact ⟨(y, u), (Prod.ext (Subtype.ext (congrArg Prod.fst hJ''))
        (Subtype.ext (congrArg Prod.snd hJ''))).symm⟩
    obtain ⟨ψ₀, hψ₀, hψ₀z⟩ := hq₀.exists_isLineMap hb₀ hf₀ hJb (J' := J'.compMap k) (hJ'.comp hk)
      hw hwk (fun x => (hcJ (k.1 x)).trans (congrArg J.1 (hcx x)).symm) hrange₀
      (fun x => hF (k.1 x)) (fun x => (hFE (k.1 x)).trans
        ((congrArg (fun y => D.frame (q, y)) (hcx x)).symm.trans (hD₀ (w x)).symm)) hv₀ hν heig
    exact fun u z hu hz => (hψ₀z u z hu hz).trans
      (hψ.push_scalarPush hJ'.injective hF hk hψ₀ _).symm

end frames

end KTheory
