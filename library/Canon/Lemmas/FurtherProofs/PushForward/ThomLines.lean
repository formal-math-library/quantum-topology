/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Spinors.LinesSymbol
import Canon.Lemmas.KTheory.Spinors.TorusLines
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.RepresentationRing
import Canon.Lemmas.FurtherProofs.PushForward.ThomHom

/-!
# The Thom isomorphism of a connected commutative compact group

Exterior multiplication by the class of a linear symbol on a sum of lines is an isomorphism from the
equivariant `K_0` of an algebra to that of the functions on the lines with values in it: one line
splits off and gives multiplication by its Bott element.  For a connected commutative compact group
every representation with spinors is such a sum.

## Main results

* `KTheory.IsLinearSymbol.thomHom_bijective`: the isomorphism for linear symbols on lines.
* `KTheory.SpinorModule.thomHom`: the Thom homomorphism of a representation with spinors.
* `KTheory.SpinorModule.thomHom_bijective_of_comm`: it is bijective for connected commutative
  compact groups.
-/

noncomputable section

open Filter Matrix Topology
open FurtherProofs.CoherentStates
open scoped OnePoint ZeroAtInfty

namespace KTheory

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : AlgAction G A)

section Pull

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x)

/-- The functions on a homeomorphic space inside those on the compactifications. -/
theorem sectionsHom_k0EquivSpaceHomeomorph (w : (α.zeroAtInftySpace Y).k0) :
    α.sectionsHom X (α.k0EquivSpaceHomeomorph e he w) =
      equivariantK0.map (onePointPullback e)
        (onePointPullback_onePointAction he α.l1Action α.continuous_l1Action)
        (α.sectionsHom Y w) := by
  have hf := (α.isEquivariant_comp_of_commute (e.toCocompactMap : CocompactMap X Y) he).unitMap
  refine k0_map_square _ hf _ (α.onePointHom_equivariant X) _ (α.onePointHom_equivariant Y) _
    (onePointPullback_onePointAction he α.l1Action α.continuous_l1Action)
    (fun F => ContinuousMap.ext fun z => WithLp.ofLp_injective 1 ?_) w
  induction z using OnePoint.rec with
  | infty => simp [ofLp_onePointHom_infty]
  | coe x =>
    rw [onePointPullback_coe, ofLp_onePointHom_coe, ofLp_onePointHom_coe, fst_unitMap, snd_unitMap]
    rfl

end Pull

section Line

variable (χ : G →ₜ* Circle) (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MulAction G X] [ContinuousSMul G X]

omit [IsTopologicalGroup G] [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X] in
variable (A) in
/-- The functions on a line and a space inside the functions on their compactifications. -/
def lineSections : Unitization ℂ C₀(WeightLine χ, C₀(X, A)) →ₐ[ℂ]
    C(OnePoint (WeightLine χ), C(OnePoint X, WithLp 1 (Unitization ℂ A))) :=
  (((onePointHom X).comp (ofL1Hom C₀(X, A))).compLeftContinuous ℂ
    (continuous_onePointHom_comp_ofL1Hom (A := A) X)).comp (onePointHom (WeightLine χ))

/-- The inclusion of the functions on a line and a space is equivariant. -/
theorem lineSections_equivariant (g : G) (W : Unitization ℂ C₀(WeightLine χ, C₀(X, A))) :
    lineSections A χ X (((α.zeroAtInftySpace X).zeroAtInftySpace (WeightLine χ)).unitAction g W) =
      lineValuesAction χ (onePointAction X α.l1Action α.continuous_l1Action)
        (continuous_onePointAction X α.l1Action α.continuous_l1Action) g
        (lineSections A χ X W) :=
  (congrArg (((onePointHom X).comp (ofL1Hom C₀(X, A))).compLeftContinuous ℂ
        (continuous_onePointHom_comp_ofL1Hom (A := A) X))
    ((α.zeroAtInftySpace X).onePointHom_equivariant (WeightLine χ) g W)).trans
    (compLeft_onePointAction (hσ := (α.zeroAtInftySpace X).continuous_l1Action) _ _
      (fun g r => α.onePointHom_equivariant X g (WithLp.ofLp r)) g _)

/-- The product of a class over a space with the Bott element of a line is the image of its product
over the line and the space. -/
theorem map_lineSections_bottHom (x : (α.zeroAtInftySpace X).k0) :
    equivariantK0.map (lineSections A χ X) (α.lineSections_equivariant χ X)
        ((α.zeroAtInftySpace X).bottHom χ x :
          equivariantK0 ((α.zeroAtInftySpace X).zeroAtInftySpace (WeightLine χ)).unitAction) =
      bottMul χ (onePointAction X α.l1Action α.continuous_l1Action)
        (continuous_onePointAction X α.l1Action α.continuous_l1Action) (α.sectionsHom X x) := by
  have hκ : ∀ g r, (onePointHom (A := A) X).comp (ofL1Hom C₀(X, A))
      ((α.zeroAtInftySpace X).l1Action g r) =
      onePointAction X α.l1Action α.continuous_l1Action g
        ((onePointHom (A := A) X).comp (ofL1Hom C₀(X, A)) r) :=
    fun g r => α.onePointHom_equivariant X g (WithLp.ofLp r)
  have hx : equivariantK0.map _ hκ ((α.zeroAtInftySpace X).k0ToL1 x) = α.sectionsHom X x :=
    k0_map_map_eq _ _ _ hκ (onePointHom X) (α.onePointHom_equivariant X)
      (fun r => by rw [AlgHom.comp_apply, ofL1Hom_toL1Hom]) _
  have hnat := map_bottMul χ (α.zeroAtInftySpace X).l1Action
    (α.zeroAtInftySpace X).continuous_l1Action
    (onePointAction X α.l1Action α.continuous_l1Action)
    (continuous_onePointAction X α.l1Action α.continuous_l1Action) _
    (continuous_onePointHom_comp_ofL1Hom (A := A) X) hκ ((α.zeroAtInftySpace X).k0ToL1 x)
  rw [hx, ← sectionsHom_bottHom] at hnat
  exact (k0_map_map_eq _ _ _ _ (lineSections A χ X) (α.lineSections_equivariant χ X)
    (fun W => by rw [lineSections, AlgHom.comp_apply]) _).symm.trans hnat

/-- Classes over a line and a space with equal images agree. -/
theorem map_lineSections_injective [CompleteSpace A]
    {w w' : ((α.zeroAtInftySpace X).zeroAtInftySpace (WeightLine χ)).k0}
    (h : equivariantK0.map (lineSections A χ X) (α.lineSections_equivariant χ X) w =
      equivariantK0.map (lineSections A χ X) (α.lineSections_equivariant χ X) w') : w = w' := by
  obtain ⟨x, rfl⟩ := (α.zeroAtInftySpace X).bottHom_surjective χ w
  obtain ⟨x', rfl⟩ := (α.zeroAtInftySpace X).bottHom_surjective χ w'
  rw [map_lineSections_bottHom, map_lineSections_bottHom] at h
  rw [α.sectionsHom_injective X (bottMul_injective χ _ _ h)]

omit [IsTopologicalGroup G] [MulAction G X] [ContinuousSMul G X] in
/-- Functions of two variables inside the functions on the compactified product. -/
theorem lineSections_unitMap_curry (F : Unitization ℂ C₀(WeightLine χ × X, A)) :
    lineSections A χ X (unitMap curryZeroAtInfty F) =
      collapseCurry (WeightLine χ) X (onePointHom (WeightLine χ × X) F) := by
  refine ContinuousMap.ext fun u => ContinuousMap.ext fun v => WithLp.ofLp_injective 1 ?_
  have hv : lineSections A χ X (unitMap curryZeroAtInfty F) u v = onePointHom X (WithLp.ofLp
    (onePointHom (WeightLine χ) (unitMap curryZeroAtInfty F) u)) v := rfl
  rw [hv, collapseCurry_apply]
  induction u using OnePoint.rec <;> induction v using OnePoint.rec <;>
    simp only [onePointCollapse_coe, onePointCollapse_infty_left, onePointCollapse_infty_right,
      ofLp_onePointHom_infty, ofLp_onePointHom_coe, fst_unitMap, snd_unitMap, Unitization.fst_inl,
      Unitization.snd_inl, Unitization.fst_add, Unitization.snd_add, Unitization.fst_inr,
      Unitization.snd_inr, add_zero, zero_add, ZeroAtInftyContinuousMap.zero_apply,
      Unitization.inr_zero, curryZeroAtInfty_apply]

/-- The classes of functions of two variables inside those of functions on the compactifications. -/
theorem map_lineSections_k0EquivSpaceCurry (w : (α.zeroAtInftySpace (WeightLine χ × X)).k0) :
    equivariantK0.map (lineSections A χ X) (α.lineSections_equivariant χ X)
        (α.k0EquivSpaceCurry (X := WeightLine χ) (Y := X) w) =
      equivariantK0.map (collapseCurry (WeightLine χ) X)
        (collapseCurry_onePointAction (WeightLine χ) X α.l1Action α.continuous_l1Action)
        (α.sectionsHom (WeightLine χ × X) w) := by
  have hc : (α.zeroAtInftySpace (WeightLine χ × X)).IsEquivariant
      ((α.zeroAtInftySpace X).zeroAtInftySpace (WeightLine χ)) curryZeroAtInfty :=
    fun g f => by ext x y; simp [zeroAtInftySpace]
  exact k0_map_square _ hc.unitMap _ (α.lineSections_equivariant χ X) _
    (α.onePointHom_equivariant _) _
    (collapseCurry_onePointAction (WeightLine χ) X α.l1Action α.continuous_l1Action)
    (lineSections_unitMap_curry χ X) w

end Line

end AlgAction

/-- The class of a symbol vanishes at infinity. -/
theorem IsProperSymbol.map_infty_symbolClass {G : Type*} [Group G] [TopologicalSpace G] {X : Type*}
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
    {c : X → Matrix κ ι ℂ} {q : X → ℝ} (hc : IsProperSymbol ρ π c q) (hρ : Continuous ρ)
    (hπ : Continuous π) :
    equivariantK0.map (evalHom (∞ : OnePoint X))
      (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (hc.symbolClass hρ hπ) = 0 := by
  rw [symbolClass, map_sub, map_idemClass, map_idemClass, sub_eq_zero]
  refine idemClass_congr _ _ _ _ _ _ ?_
  rw [hc.map_evalHom_infty, Matrix.map_one _ (map_zero _) (map_one _)]
  exact (idemEquiv_swap IsIdempotentElem.zero intertwines_zero IsIdempotentElem.one
    intertwines_one).trans (isIdempotentElem_fromBlocks IsIdempotentElem.zero IsIdempotentElem.one)
    IsIdempotentElem.one (idemEquiv_fromBlocks_zero IsIdempotentElem.one intertwines_one)

/-- The value of the class of a symbol at a fixed zero is the difference of its representations. -/
theorem IsProperSymbol.character_map_symbolClass {G : Type*} [Group G] [TopologicalSpace G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ}
    {π : G →* Matrix κ κ ℂ} {c : X → Matrix κ ι ℂ} {q : X → ℝ} (hc : IsProperSymbol ρ π c q)
    (hρ : Continuous ρ) (hπ : Continuous π) {x : X}
    (hx : ∀ g : G, onePointTranslation X g (x : OnePoint X) = x) (h₀ : c x = 0) (hq : q x = 0)
    (g : G) :
    equivariantK0.character g (equivariantK0.map (evalHom (x : OnePoint X))
      (evalHom_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) hx)
      (hc.symbolClass hρ hπ)) = (ρ g).trace - (π g).trace := by
  rw [symbolClass, map_sub, map_idemClass, map_idemClass, map_sub, character_idemClass,
    character_idemClass, hc.map_evalHom_coe, graphValue, h₀, hq,
    Matrix.map_one _ (map_zero _) (map_one _)]
  simp [Matrix.trace, Fintype.sum_sum_type, fromBlocks_multiply]

/-- The virtual character of two representations of total dimension one is a unit. -/
theorem exists_character_mul_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} (hρ : Continuous ρ) (hπ : Continuous π)
    (hcard : Fintype.card ι + Fintype.card κ = 1) :
    ∃ c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)),
      ∀ g, equivariantK0.character g c * ((ρ g).trace - (π g).trace) = 1 := by
  let τ := blockRep ρ π
  let τ' : G →* Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
    { toFun := fun g => (τ g⁻¹)ᵀ
      map_one' := by simp
      map_mul' := fun g h => by simp [Matrix.transpose_mul] }
  have hτ' : Continuous τ' :=
    ((continuous_blockRep hρ hπ).comp continuous_inv).matrix_transpose
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 (Fintype.card_sum.trans hcard)
  obtain ⟨c, hc⟩ : ∃ c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)),
      ∀ g, equivariantK0.character g c * (τ g).trace = 1 := by
    refine ⟨idemClass 1 τ' hτ' 1 IsIdempotentElem.one intertwines_one, fun g => ?_⟩
    have h1 : ∀ M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ, M.trace = M i i := fun M =>
      Fintype.sum_eq_single i fun j hj => (hj (hi j)).elim
    have h2 : (τ g * τ g⁻¹) i i = τ g i i * τ g⁻¹ i i :=
      Fintype.sum_eq_single i fun j hj => (hj (hi j)).elim
    rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_eq] at h2
    rw [character_idemClass, Matrix.mul_one, h1, h1, h2, mul_comm]
    rfl
  have ht : ∀ g, (τ g).trace = (ρ g).trace + (π g).trace := fun g => by
    simp [τ, Matrix.trace, Fintype.sum_sum_type]
  cases i with
  | inl i =>
    have : IsEmpty κ := ⟨fun k => Sum.inr_ne_inl (hi (Sum.inr k))⟩
    refine ⟨c, fun g => (congrArg _ ?_).trans (hc g)⟩
    rw [ht, Matrix.trace_eq_zero_of_isEmpty (π g), sub_zero, add_zero]
  | inr i =>
    have : IsEmpty ι := ⟨fun k => Sum.inl_ne_inr (hi (Sum.inl k))⟩
    refine ⟨-c, fun g => ?_⟩
    rw [map_neg, neg_mul_comm, neg_sub]
    refine (congrArg _ ?_).trans (hc g)
    rw [ht, Matrix.trace_eq_zero_of_isEmpty (ρ g), sub_zero, zero_add]

namespace AlgAction

section Point

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : AlgAction G A) {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- Classes with inverse characters act by inverse maps. -/
theorem repMul_repMul_of_character {c d : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))}
    (h : ∀ g, equivariantK0.character g c * equivariantK0.character g d = 1) (y : α.k0) :
    α.repMul c (α.repMul d y) = y := by
  have h1 : Continuous (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) := continuous_const
  have hcd : k0Product (isCommutingPair_scalars (1 : G →* (ℂ →ₐ[ℂ] ℂ))) c d =
      idemClass 1 _ h1 1 IsIdempotentElem.one intertwines_one :=
    equivariantK0.eq_of_character_eq fun g => by
      rw [character_k0Product, h, character_idemClass]
      simp
  refine Subtype.ext (Function.LeftInverse.injective α.k0OfL1_k0ToL1 ?_)
  rw [k0ToL1_repMul, k0ToL1_repMul, k0Product_k0Product (isCommutingPair_scalars _), hcd,
    k0Product_idemClass_one_left]

variable [Subsingleton X] (x₀ : X)
  {b : equivariantK0 (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  (hb : equivariantK0.map (evalHom (∞ : OnePoint X))
    (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)

/-- Over a point exterior multiplication by a class with invertible character is bijective. -/
theorem thomHom_bijective_of_subsingleton
    (hz : ∀ g : G, onePointTranslation X g (x₀ : OnePoint X) = x₀)
    {c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))}
    (hc : ∀ g, equivariantK0.character g c * equivariantK0.character g
      (equivariantK0.map (evalHom (x₀ : OnePoint X)) (evalHom_onePointAction _ _ hz) b) = 1) :
    Function.Bijective (α.thomHom hb) := by
  set d := equivariantK0.map (evalHom (x₀ : OnePoint X)) (evalHom_onePointAction _ _ hz) b
  have : CompactSpace X := Subsingleton.compactSpace
  have hv : (α.zeroAtInftySpace X).IsEquivariant α (ZeroAtInftyContinuousMap.evalHom x₀) :=
    fun g f => congrArg (fun x => α.toFun g (f x)) (Subsingleton.elim _ _)
  let e : (α.zeroAtInftySpace X).k0 ≃+ α.k0 :=
    k0Equiv (ZeroAtInftyContinuousMap.evalHom x₀) (ZeroAtInftyContinuousMap.constHom X) hv
      (fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
      (fun F => ZeroAtInftyContinuousMap.ext fun x => congrArg F (Subsingleton.elim x₀ x))
      fun _ => rfl
  have key : ∀ y, e (α.thomHom hb y) = α.repMul d y := fun y => by
    refine Subtype.ext (Function.LeftInverse.injective α.k0OfL1_k0ToL1 ?_)
    rw [k0ToL1_repMul, ← map_evalHom_exteriorMul (hz := hz), ← sectionsHom_thomHom α hb]
    refine k0_map_square _ hv.unitMap _ α.toL1Hom_equivariant _ (α.onePointHom_equivariant X) _
      (evalHom_onePointAction _ _ hz) (fun F => WithLp.ofLp_injective 1 ?_) _
    rw [evalHom_apply, ofLp_onePointHom_coe]
    ext <;> simp
  refine (Function.Bijective.of_comp_iff' e.bijective _).1 ⟨fun y y' h => ?_, fun z => ?_⟩
  · rw [← α.repMul_repMul_of_character hc y, ← α.repMul_repMul_of_character hc y', ← key, ← key]
    exact congrArg _ h
  · exact ⟨α.repMul c z, (key _).trans
      (α.repMul_repMul_of_character (fun g => (mul_comm _ _).trans (hc g)) z)⟩

end Point

end AlgAction

namespace IsLinearSymbol

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A] (α : AlgAction G A)

universe v

/-- One line splits off and gives the product with its Bott element. -/
theorem exists_thomHom_factor {n : ℕ} {χ : Fin (n + 1) → (G →ₜ* Circle)} {ι κ : Type v} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
    {L : (Fin (n + 1) → ℂ) →ₗ[ℝ] Matrix κ ι ℂ} (h : IsLinearSymbol χ ρ π L)
    (hcard : Fintype.card ι + Fintype.card κ = 2 ^ (n + 1)) :
    ∃ (ι' κ' : Type v) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ') (_ : DecidableEq κ')
      (ρ' : G →* Matrix ι' ι' ℂ) (π' : G →* Matrix κ' κ' ℂ) (M : (Fin n → ℂ) →ₗ[ℝ] Matrix κ' ι' ℂ)
      (hM : IsLinearSymbol (fun i => χ i.succ) ρ' π' M),
      Fintype.card ι' + Fintype.card κ' = 2 ^ n ∧
      ∀ y, α.k0EquivSpaceCurry (X := WeightLine (χ 0)) (Y := LinesSpace fun i => χ i.succ)
          (α.k0EquivSpaceHomeomorph (linesConsHomeomorph χ) (linesConsHomeomorph_smul χ)
            (α.thomHom (h.isProperSymbol.map_infty_symbolClass h.continuous_source
              h.continuous_target) y)) =
        (α.zeroAtInftySpace (LinesSpace fun i => χ i.succ)).bottHom (χ 0)
          (α.thomHom (hM.isProperSymbol.map_infty_symbolClass hM.continuous_source
            hM.continuous_target) y) := by
  obtain ⟨p, hp, ρ', π', M, hM, hcard', key⟩ :=
    h.exists_bottMul_factor α.l1Action α.continuous_l1Action hcard
  refine ⟨_, _, _, _, _, _, ρ', π', M, hM, hcard', fun y => α.map_lineSections_injective (χ 0) _ ?_⟩
  refine (α.map_lineSections_k0EquivSpaceCurry (χ 0) _ _).trans
    (Eq.trans ?_ (α.map_lineSections_bottHom (χ 0) _ _).symm)
  rw [α.sectionsHom_k0EquivSpaceHomeomorph, α.sectionsHom_thomHom, α.sectionsHom_thomHom]
  exact key (α.k0ToL1 y)

/-- **The Thom isomorphism of a sum of lines.** -/
theorem thomHom_bijective [CompactSpace G] :
    ∀ {n : ℕ} {χ : Fin n → (G →ₜ* Circle)} {ι κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
      [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
      {L : (Fin n → ℂ) →ₗ[ℝ] Matrix κ ι ℂ} (h : IsLinearSymbol χ ρ π L),
      Fintype.card ι + Fintype.card κ = 2 ^ n →
      Function.Bijective (α.thomHom
        (h.isProperSymbol.map_infty_symbolClass h.continuous_source h.continuous_target)) := by
  intro n
  induction n with
  | zero =>
    intro χ ι κ _ _ _ _ ρ π L h hcard
    obtain ⟨c, hc⟩ := exists_character_mul_eq_one h.continuous_source h.continuous_target hcard
    let x₀ : LinesSpace χ := fun i => i.elim0
    have hz : ∀ g : G, onePointTranslation (LinesSpace χ) g (x₀ : OnePoint (LinesSpace χ)) = x₀ :=
      fun g => congrArg (fun x : LinesSpace χ => (x : OnePoint (LinesSpace χ)))
        (Subsingleton.elim (g • x₀) x₀)
    refine α.thomHom_bijective_of_subsingleton x₀ _ hz (c := c) fun g => ?_
    rw [h.isProperSymbol.character_map_symbolClass _ _ hz, hc]
    · rw [Subsingleton.elim (linesCoord x₀) 0, map_zero]
    · simp [linesNorm]
  | succ n ih =>
    intro χ ι κ _ _ _ _ ρ π L h hcard
    obtain ⟨ι', κ', _, _, _, _, ρ', π', M, hM, hcard', hsplit⟩ := h.exists_thomHom_factor α hcard
    have hbij := ((α.zeroAtInftySpace (LinesSpace fun i => χ i.succ)).bottHom_bijective (χ 0)).comp
      (ih hM hcard')
    refine ⟨fun y y' h => hbij.1 ((hsplit y).symm.trans (Eq.trans ?_ (hsplit y'))), fun z => ?_⟩
    · rw [h]
    · obtain ⟨y, hy⟩ := hbij.2 (α.k0EquivSpaceCurry
        (α.k0EquivSpaceHomeomorph (linesConsHomeomorph χ) (linesConsHomeomorph_smul χ) z))
      exact ⟨y, (α.k0EquivSpaceHomeomorph _ _).injective
        (α.k0EquivSpaceCurry.injective ((hsplit y).trans hy))⟩

end IsLinearSymbol

namespace SpinorModule

section Class

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [T2Space V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
  (S : SpinorModule G V q)

/-- **The Thom class as a class of scalar functions** on the one-point compactification. -/
def scalarThomClass :
    equivariantK0 (onePointAction V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) :=
  S.isProperSymbol.symbolClass S.continuous_evenRep S.continuous_oddRep

/-- The Thom class vanishes at infinity. -/
theorem map_infty_scalarThomClass : equivariantK0.map (evalHom (∞ : OnePoint V))
    (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      S.scalarThomClass = 0 :=
  S.isProperSymbol.map_infty_symbolClass _ _

variable [IsTopologicalGroup G] [LocallyCompactSpace V] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- **The Thom homomorphism** of an algebra with an action. -/
def thomHom (α : AlgAction G A) : α.k0 →+ (α.zeroAtInftySpace V).k0 :=
  α.thomHom S.map_infty_scalarThomClass

end Class

section Commutative

variable {T V : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [PreconnectedSpace T] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyCompactSpace V] [MulAction T V]
  [ContinuousSMul T V] {q : V → ℝ} (S : SpinorModule T V q) {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]

/-- **The Thom isomorphism of a connected commutative compact group.** -/
theorem thomHom_bijective_of_comm (α : AlgAction T A) : Function.Bijective (S.thomHom α) := by
  obtain ⟨n, χ, e, he, hq⟩ := S.exists_lines
  let f : V ≃ₜ LinesSpace χ :=
    e.toHomeomorph.trans (Homeomorph.piCongrRight fun i => WeightLine.toComplex (χ i)).symm
  have hf : ∀ v, linesCoord (f v) = e v := fun v => funext fun i =>
    (WeightLine.toComplex (χ i)).apply_symm_apply (e v i)
  have hfe : ∀ (g : T) v, f (g • v) = g • f v := fun g v => funext fun i =>
    (WeightLine.toComplex (χ i)).injective <| by
      rw [Pi.smul_apply, WeightLine.toComplex_smul]
      exact ((congrFun (hf (g • v)) i).trans (he g v i)).trans
        (congrArg _ (congrFun (hf v) i).symm)
  have hL := S.isLinearSymbol e he hq
  have hclass : equivariantK0.map (onePointPullback f)
      (onePointPullback_onePointAction hfe (1 : T →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (hL.isProperSymbol.symbolClass S.continuous_evenRep S.continuous_oddRep) =
      S.scalarThomClass := by
    rw [hL.isProperSymbol.map_symbolClass_comp f hfe]
    suffices ∀ c q', c = S.halfClifford → q' = q →
        ∀ h : IsProperSymbol S.evenRep S.oddRep c q',
          h.symbolClass S.continuous_evenRep S.continuous_oddRep = S.scalarThomClass from
      this _ _ (funext fun v => by simp [linesClifford, hf])
        (funext fun v => by rw [hf, hq]) _
    rintro c q' rfl rfl h
    rfl
  have key : ∀ y, α.k0EquivSpaceHomeomorph f hfe (α.thomHom
      (hL.isProperSymbol.map_infty_symbolClass S.continuous_evenRep S.continuous_oddRep) y) =
        S.thomHom α y := fun y => by
    refine α.sectionsHom_injective V ?_
    rw [α.sectionsHom_k0EquivSpaceHomeomorph, α.sectionsHom_thomHom, thomHom, α.sectionsHom_thomHom,
      map_onePointPullback_exteriorMul (he := hfe), hclass]
  rw [← show _ = ⇑(S.thomHom α) from funext key]
  exact (AddEquiv.bijective _).comp (hL.thomHom_bijective α (S.card_parts e))

end Commutative

end SpinorModule

end KTheory

end
