/-
The pairs of a class of bordisms are spanned by those of one system.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.ExcursionAbsorb
import Canon.DefectTQFT.Orbifold.Closure.Proofs.GaussTrace
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightShift
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Independence
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.UnionPairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.Equivalence
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Gauge.ClosedValue

/-!
# One system for a class of bordisms

An equivalence of bordisms carries the pairs of a glued system to those of its image, and a change
of the weight multiplies both maps of a pair by one number.  So the pairs of a class of bordisms
are multiples of the pairs of weight `0` of any one glued system on one of its bordisms.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.map_reweight`: the factor of a change of weight.
* `FurtherTheorems.GeneralisedOrbifolds.strandPairs_subset_map`: equivalences of bordisms.
* `FurtherTheorems.GeneralisedOrbifolds.bordismPairs_subset_span`: the pairs of a class of bordisms.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open ReshetikhinTuraev (anomalyFactor)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-! ### The weight -/

section Weight

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **A change of the weight** multiplies the map by the factor of the anomaly. -/
theorem map_reweight (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (Z : RTTheory k θ r)
    {S S' : DecoratedSurface C} (M : DecoratedCobordism S S') (n : ℤ) :
    Z.map (MappingCylinder.reweight M n) = anomalyFactor k θ r (n - M.weight) • Z.map M := by
  classical
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hdim := (hθ.isUnit_premodularDim k).ne_zero
  have hΔ : r / gaussSum k θ (-1) ≠ 0 := div_ne_zero
    (fun h => hdim (by rw [← hr, h, zero_pow two_ne_zero]))
    (right_ne_zero_of_mul (hθ.gaussSum_mul_gaussSum k ▸ hdim))
  obtain ⟨c, hc⟩ := MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  suffices h : (c : k) = r / gaussSum k θ (-1) by
    rw [hc, anomalyFactor, ← h, Units.val_zpow_eq_zpow_val]
  obtain ⟨X, hX, h0⟩ := Gauge.exists_connected_map_ne_zero hθ hr Z
  obtain ⟨T₁, hT₁, ⟨z, hz⟩, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
  obtain ⟨T₂, hT₂, -, hval'⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
    (MappingCylinder.reweight X (X.weight + 1)) hX
  obtain rfl : T₂ = T₁ := RibbonGraphB.InManifold.ext_figure (Eq.trans hT₂ hT₁.symm)
  have e : ∀ {a b : k}, a • 𝟙 (𝟙_ (ModuleCat.{v} k)) = b • 𝟙 (𝟙_ (ModuleCat.{v} k)) → a = b :=
    fun {a b} h => by simpa using congrArg (fun f => f.hom (1 : k)) h
  have h1 := hval' z hz
  rw [hc, add_sub_cancel_left, zpow_one, Linear.smul_comp, Linear.comp_smul, hval z hz,
    smul_smul] at h1
  refine mul_right_cancel₀ (fun h => h0 ((hval z hz).trans (by rw [h, zero_smul])))
    ((e h1).trans ?_)
  show (r / gaussSum k θ (-1)) ^ (X.weight + 1) * z = _ * ((r / gaussSum k θ (-1)) ^ X.weight * z)
  rw [zpow_add_one₀ hΔ]
  ring

end Weight

/-! ### Equivalences of bordisms -/

section Equivalence

variable {M N : BordismB.ClosedOrientedManifold 2} {V V' : BordismB M N}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- A map that agrees with the incoming collars near the boundary keeps the incoming end. -/
theorem apply_inEnd_of_collar (f : V.carrier → V'.carrier)
    (hf : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      f (V.inCollar p) = V'.inCollar p) (y : M.carrier) : f (V.inEnd y) = V'.inEnd y := by
  obtain ⟨ε, hε, h⟩ := hf
  exact h (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hε)

/-- A map that agrees with the outgoing collars near the boundary keeps the outgoing end. -/
theorem apply_outEnd_of_collar (f : V.carrier → V'.carrier)
    (hf : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      f (V.outCollar p) = V'.outCollar p) (y : N.carrier) : f (V.outEnd y) = V'.outEnd y := by
  obtain ⟨ε, hε, h⟩ := hf
  exact h (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hε)

/-- A homeomorphism that keeps both ends keeps the boundary. -/
theorem image_boundary_of_ends (e : V.carrier ≃ₜ V'.carrier)
    (hin : ∀ y, e (V.inEnd y) = V'.inEnd y) (hout : ∀ y, e (V.outEnd y) = V'.outEnd y) :
    e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V'.carrier := by
  rw [← range_endsMap, ← range_endsMap, ← range_comp]
  congr 1
  funext y
  rcases y with y | y
  exacts [hin y, hout y]

/-- An oriented system stays oriented under a diffeomorphism that preserves the orientation. -/
theorem isOriented_map_diffeomorph (ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier)
    (hψ : V.orientation.Preserves V'.orientation ψ)
    (hB : ψ.toHomeomorph '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V'.carrier)
    (hT : T.IsOriented V.orientation) :
    (T.map ψ.toHomeomorph hB).IsOriented V'.orientation := by
  have h : (T.map ψ.toHomeomorph hB).chain =
      AlgebraicTopology.singularChainPush 3 ⟨ψ, ψ.continuous⟩ T.chain := by
    simp [TetraSystem.chain, TetraSystem.map, map_sum,
      AlgebraicTopology.singularChainPush_single_ofMap]
    rfl
  unfold TetraSystem.IsOriented
  rw [h]
  exact hT.push_diffeomorph ψ hψ

/-- The free faces move with a homeomorphism that keeps the ends. -/
theorem freeFaces_map (e : V.carrier ≃ₜ V'.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V'.carrier)
    (hin : ∀ y, e (V.inEnd y) = V'.inEnd y) (hout : ∀ y, e (V.outEnd y) = V'.outEnd y)
    {τ : OrderedTriangulation M} {τ' : OrderedTriangulation N}
    (hF : freeFaces T = endFaces V τ τ') : freeFaces (T.map e hB) = endFaces V' τ τ' := by
  have h : freeFaces (T.map e hB) = (e ∘ ·) '' freeFaces T := by
    ext f
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  rw [h, hF, endFaces, endFaces, image_union, ← range_comp, ← range_comp]
  refine congrArg₂ (· ∪ ·) (congrArg range ?_) (congrArg range ?_)
  exacts [funext fun r => funext fun y => hin _, funext fun r => funext fun y => hout _]

end Equivalence

section Pairs

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable {S S' : DecoratedSurface D.CrossingObject} {V V' : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  (ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier)
  (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
    ψ (V.inCollar p) = V'.inCollar p)
  (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S'.surface.carrier, p.1.1 0 < ε →
    ψ (V.outCollar p) = V'.outCollar p)
  (hB : ψ.toHomeomorph '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V'.carrier)

include hin hout in
/-- **An equivalence of bordisms keeps smooth ends.** -/
theorem hasSmoothEnds_map_equiv {d : T.DualData D.CrossingObject} (hd : HasSmoothEnds d) :
    HasSmoothEnds (d.map ψ.toHomeomorph hB) := by
  have hk : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x := fun x =>
    ψ.mdifferentiable (by simp) x
  have key : ∀ {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
      (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (b : Fin T.card × Fin 4),
      T.legFrame b 1 = tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (fun z : ℝ × ℝ => T.chart b.1 (inward b.2 z.1 z.2 0)) ⟨0, ((1 / 2 : ℝ), (0 : ℝ))⟩ :=
    fun T b => Bundle.TotalSpace.ext (legPoint_one b) (heq_of_eq (if_pos rfl))
  have hleg : ∀ a, T.mate a = none → (T.map ψ.toHomeomorph hB).legFrame a 1 =
      tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ (T.legFrame a 1) := fun a ha => by
    have h : (fun z : ℝ × ℝ => (T.map ψ.toHomeomorph hB).chart a.1 (inward a.2 z.1 z.2 0)) =
        ψ ∘ fun z : ℝ × ℝ => T.chart a.1 (inward a.2 z.1 z.2 0) :=
      funext fun z => T.chart_map _ hB _ _
    refine (key (T.map ψ.toHomeomorph hB) a).trans ?_
    rw [h, key]
    exact tangentMap_comp_at _ (hk _) (mdifferentiableAt_of_hasSmoothEnds hd ha)
  have hin' := apply_inEnd_of_collar ψ hin
  have hout' := apply_outEnd_of_collar ψ hout
  refine ⟨fun a ha => ?_, ⟨fun a ha => ?_, fun p hp => ?_, fun p hp => ?_⟩⟩
  · exact (hd.free_smooth a ha).imp
      (fun ⟨g, h₁, h₂, h₃⟩ => ⟨g, h₁, h₂, h₃.mono fun z hz =>
        (T.chart_map _ hB _ _).trans ((congrArg ψ hz).trans (hin' _))⟩)
      fun ⟨g, h₁, h₂, h₃⟩ => ⟨g, h₁, h₂, h₃.mono fun z hz =>
        (T.chart_map _ hB _ _).trans ((congrArg ψ hz).trans (hout' _))⟩
  · rcases hd.marksMatch.free a ha with ⟨p, hp, h₁, h₂, h₃⟩ | ⟨p, hp, h₁, h₂, h₃⟩
    · refine Or.inl ⟨p, hp, h₁, h₂, ?_⟩
      rw [hleg a ha, h₃]
      refine (tangentMap_collarFlow_comp hk V.isLocalDiffeomorph_inCollar
        V'.isLocalDiffeomorph_inCollar (i := id) (Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph
        hin p.pt p.vec).trans ?_
      rw [mfderiv_id]
      rfl
    · refine Or.inr ⟨p, hp, h₁, h₂, ?_⟩
      rw [hleg a ha, h₃]
      refine (tangentMap_collarFlow_comp hk V.isLocalDiffeomorph_outCollar
        V'.isLocalDiffeomorph_outCollar (i := id) (Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph
        hout p.pt p.vec).trans ?_
      rw [mfderiv_id]
      rfl
  · obtain ⟨a, ha, h⟩ := hd.marksMatch.bottom p hp
    exact ⟨a, ha, (T.legPoint_map _ hB _ _).trans ((congrArg ψ h).trans (hin' _))⟩
  · obtain ⟨a, ha, h⟩ := hd.marksMatch.top p hp
    exact ⟨a, ha, (T.legPoint_map _ hB _ _).trans ((congrArg ψ h).trans (hout' _))⟩

include hin hout in
/-- **An equivalence of bordisms carries the pairs of a system to those of its image.** -/
theorem strandPairs_subset_map (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
    (hψ : V.orientation.Preserves V'.orientation ψ) (hT : T.IsOriented V.orientation) (n : ℤ) :
    strandPairs (S := S) (S' := S') (V := V) Z Z' n T ⊆
      strandPairs (S := S) (S' := S') (V := V') Z Z' n (T.map ψ.toHomeomorph hB) := by
  rintro p ⟨d, w, hw, hd, h₂, g, hg, h₁⟩
  have hT' := isOriented_map_diffeomorph ψ hψ hB hT
  have hd' := hasSmoothEnds_map_equiv ψ hin hout hB hd
  have hin' := apply_inEnd_of_collar ψ hin
  have hout' := apply_outEnd_of_collar ψ hout
  have hre : IsReindex (T.map ψ.toHomeomorph hB) (T.map ψ.toHomeomorph hB) (Equiv.refl _) :=
    fun _ => ⟨rfl, rfl⟩
  refine ⟨d.map ψ.toHomeomorph hB, w, (isCentreWeighting_map_iff _ hB).2 hw, hd',
    isGraphMap_of_isReindex Z'.isGraphTQFT.1 ψ.toHomeomorph hB hin' hout' hre (fun _ => rfl)
      (fun _ => rfl) hT' hd' h₂, g,
    isGraphMap_of_isReindex (S := strandSurface D S) (S' := strandSurface D S')
      Z.isGraphTQFT.1 ψ.toHomeomorph hB hin' hout' hre (fun _ => rfl) (fun _ => rfl) hT'
      (hasSmoothEnds_strandData hd' w) hg, ?_⟩
  rw [h₁, systemFactor, systemFactor, sum_vertexPoints_map]

end Pairs

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- **A change of the weight** multiplies both maps of a pair by one number. -/
theorem exists_smul_mem_strandPairs (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hD : D.IsSimple) (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r))
    {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {n : ℤ} {p}
    (hp : p ∈ strandPairs (S := S) (S' := S') (V := V) Z Z' n T) (m : ℤ) :
    ∃ (c : k) (q : _), q ∈ strandPairs (S := S) (S' := S') (V := V) Z Z' m T ∧ p = c • q := by
  classical
  have := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨-, hA, -, hdim, -, -⟩ := exists_structure (D := D) hθ hr hD
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hg := FurtherProofs.Orbifold.gaussSum_relation_of_excursion hθ hr hD
    fun {_} hn w sl hj => FurtherProofs.Orbifold.excursion_absorb D hn w sl hj
  obtain ⟨d, w, hw, hd, ⟨e, hB, q, q', hreg, hm, G, h₁, h₂, h₃, h₄, h₅, hp₂⟩, g,
    ⟨e', hB', s, s', hreg', hm', G', h₁', h₂', h₃', h₄', h₅', rfl⟩, hp₁⟩ := hp
  refine ⟨anomalyFactor k θ r (n - m), ⟨systemFactor D T • Z.map ⟨V, G', m⟩, Z'.map ⟨V, G, m⟩⟩,
    ⟨d, w, hw, hd, ⟨e, hB, q, q', hreg, hm, G, h₁, h₂, h₃, h₄, h₅, rfl⟩, _,
      ⟨e', hB', s, s', hreg', hm', G', h₁', h₂', h₃', h₄', h₅', rfl⟩, rfl⟩, Prod.ext ?_ ?_⟩
  · rw [hp₁]
    exact (congrArg (systemFactor D T • ·) (map_reweight hθ hr Z (S := strandSurface D S)
      (S' := strandSurface D S') ⟨V, G', m⟩ n)).trans (smul_comm _ _ _)
  · rw [hp₂]
    exact (map_reweight hA hdim Z' (S := S) (S' := S') ⟨V, G, m⟩ n).trans
      (congrArg (· • _) (anomalyFactor_sqrtDim hg _))

/-- **The pairs of a class of bordisms** are spanned by those of one glued system of weight `0`. -/
theorem bordismPairs_subset_span (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hD : D.IsSimple) (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r))
    {M N : BordismB.ClosedOrientedManifold 2} (V : BordismB M N)
    {a : ColouredSurface D.CrossingObject M} {b : ColouredSurface D.CrossingObject N}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hor : T.IsOriented V.orientation)
    (hglue : T.IsGlued)
    (hF : freeFaces T = endFaces V (reversedEnd a.triangulation) (reversedEnd b.triangulation)) :
    bordismPairs Z Z' (BordismB.Hom.mk V) a b ⊆ Submodule.span k
      (strandPairs (S := a.marked) (S' := b.marked) (V := V) Z Z' 0 T) := by
  have := hθ.1.1
  obtain ⟨-, hA, -, hdim, -, -⟩ := exists_structure (D := D) hθ hr hD
  rintro p ⟨V', t, n, hV, -, hp⟩
  obtain ⟨ψ, hψ, hin, hout⟩ := BordismB.Hom.mk_eq_mk_iff.1 hV
  have hin' := apply_inEnd_of_collar ψ hin
  have hout' := apply_outEnd_of_collar ψ hout
  have hB := image_boundary_of_ends ψ.toHomeomorph hin' hout'
  have hp' := strandPairs_subset_map (S := a.marked) (S' := b.marked) ψ hin hout hB Z Z' hψ
    (isOriented_orbifoldSystem t) n hp
  rw [strandPairs_eq (S := a.marked) (S' := b.marked) hθ hr hD hA hdim Z Z'
    (isOriented_map_diffeomorph ψ hψ hB (isOriented_orbifoldSystem t)) hor
    (fun x x' h => FieldTheoryResults.RimSystem.isGlued_ofTriangulation _ _ x x' (ψ.injective h)) hglue
    (freeFaces_map ψ.toHomeomorph hB hin' hout' (freeFaces_orbifoldSystem t)) hF n] at hp'
  obtain ⟨c, q, hq, rfl⟩ := exists_smul_mem_strandPairs (S := a.marked) (S' := b.marked) hθ hr hD
    Z Z' hp' 0
  exact Submodule.smul_mem _ c (Submodule.subset_span hq)

end FurtherTheorems.GeneralisedOrbifolds

end
