/-
The subdivision of a tetrahedron with any colours at its centre.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.CellHomeomorph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.PillowValue
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# The subdivision of a tetrahedron with any colours

The subdivision of a tetrahedron at its centre is a pillow on one of its faces and an exchange of
the two tetrahedra below the upper one of the pillow with three.  So it exists for every tetrahedron
of an oriented system, and its maps are known for all colours for which those of the two steps are.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsStar`: a system is the subdivision of another.
* `FurtherTheorems.GeneralisedOrbifolds.IsStarValue`: the colours of the two systems and their ratio.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isStar`: the subdivision exists.
* `FurtherTheorems.GeneralisedOrbifolds.IsStar.isMultiple`: its maps.
-/

open CategoryTheory MonoidalCategory DefectTQFT DGGPR Function Set TensorCat FieldTheoryResults.Orbifold
open DefectTQFT.ModelBall (point toCentre)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-! ### The subdivision -/

section Space

variable {W : Type} [TopologicalSpace W] {R : Set W}

/-- **The subdivision of the tetrahedron `t₀` at its centre**: the tetrahedron `star i` has the
centre in the place of the vertex `i`. -/
structure IsStar (T T' : TetraSystem W R) (t₀ : Fin T.card) (star : Fin 4 ↪ Fin T'.card)
    (other : {t : Fin T.card // t ≠ t₀} ↪ Fin T'.card) : Prop where
  mem_or_mem : ∀ t, t ∈ range star ∨ t ∈ range other
  star_ne_other : ∀ i t, star i ≠ other t
  cell_star : ∀ i y, T'.cell (star i) y = T.cell t₀ (toCentre (point i.castSucc y))
  positive_star : ∀ i : Fin 4, T'.positive (star i) = xor (T.positive t₀) (decide (Even (i : ℕ)))
  cell_other : ∀ t, T'.cell (other t) = T.cell t
  positive_other : ∀ t, T'.positive (other t) = T.positive t

variable {T : TetraSystem W R} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The tetrahedron `t₀` as a copy of the first side of a pillow. -/
theorem exists_isCopy_pillow (t₀ : Fin T.card) (D : (pillowBall (T.positive t₀)).Picture C)
    (hD : D.ball.PillowCoordinates (0 : Fin 1) (Equiv.refl (Fin 3)))
    {ψ : C((pillowBall (T.positive t₀)).space, stdSimplex ℝ (Fin 4))}
    (hψ : ∀ x, ((pillowBall (T.positive t₀)).system false).cell (0 : Fin 1) (ψ x) = x) :
    ∃ (m : ℕ) (inner : Fin 1 ↪ Fin T.card) (num : Fin m ≃ {t : Fin T.card // t ≠ t₀}),
      inner 0 = t₀ ∧ (pillowBall (T.positive t₀)).IsCopy false T ((T.cell t₀).comp ψ) inner
        (num.toEmbedding.trans (Embedding.subtype _)) := by
  have hno : ∀ x : (pillowBall (T.positive t₀)).space,
      (x : ℝ × ℝ × ℝ) ∈ interior (pillowBall (T.positive t₀)).space → ∀ j, ψ x j ≠ 0 :=
    fun x hx j hj => ((hD.mem_frontier_iff_inverse hψ x).2 ⟨j, hj⟩).2 hx
  have hcard : ∀ x : (pillowBall (T.positive t₀)).space,
      (x : ℝ × ℝ × ℝ) ∈ interior (pillowBall (T.positive t₀)).space →
        (Finset.univ.filter fun j => ψ x j = 0).card ≤ 1 := fun x hx => by
    simp [Finset.filter_eq_empty_iff.2 fun j _ => hno x hx j]
  let num : Fin (Fintype.card {t : Fin T.card // t ≠ t₀}) ≃ {t : Fin T.card // t ≠ t₀} :=
    (Fintype.equivFin _).symm
  refine ⟨_, ⟨fun _ => t₀, fun t t' _ => Subsingleton.elim _ _⟩, num, rfl, fun x y hx he => ?_,
    fun x hx hb => ?_, ?_, fun t y => ?_, fun x hx o y he => ?_, fun t => ?_⟩
  · rcases T.cell_injective _ _ _ _ (hcard x hx) he with ⟨-, h⟩ | ⟨j, -, -, hj, -⟩
    · rw [← hψ x, ← hψ y, h]
    · exact absurd hj (hno x hx j)
  · obtain ⟨j, hj, -⟩ := (T.mem_boundary _ _ (hcard x hx)).1 hb
    exact hno x hx j hj
  · ext t
    constructor
    · rintro ⟨o, rfl⟩ ⟨s, hs⟩
      exact (num o).2 hs.symm
    · intro ht
      exact ⟨num.symm ⟨t, fun h => ht ⟨(0 : Fin 1), h.symm⟩⟩, by simp⟩
  · obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (T.cell t₀) (hD.plain_injective (hψ _)).symm
  · rcases T.cell_injective _ _ _ _ (hcard x hx) he.symm with ⟨h, -⟩ | ⟨j, -, -, hj, -⟩
    · exact (num o).2 h.symm
    · exact hno x hx j hj
  · exact (positive_pillowBall_false _ t).symm

/-- The five places of a ball of `{1, 4}`. -/
theorem range_miss {σ : Bool} (Q : PatternBall σ {1, 4}) :
    range (Q.miss false) = ({1, 4} : Set (Fin 5)) ∧
      range (Q.miss true) = ({0, 2, 3} : Set (Fin 5)) := by
  refine ⟨by simp [Q.range_false], ?_⟩
  rw [Q.range_true]
  ext i
  fin_cases i <;> simp

end Space

/-- **The subdivision exists.** -/
theorem exists_isStar {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 3) W} {T : TetraSystem W ((𝓡∂ 3).boundary W)}
    (hT : T.IsOriented o) (t₀ : Fin T.card) :
    ∃ (T' : TetraSystem W ((𝓡∂ 3).boundary W)) (star : Fin 4 ↪ Fin T'.card)
      (other : {t : Fin T.card // t ≠ t₀} ↪ Fin T'.card),
      IsStar T T' t₀ star other ∧ T'.IsOriented o := by
  classical
  have hθ : IsRibbon (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) := isRibbon_refl_of_symmetric
  obtain ⟨DP, hP, -⟩ := exists_picture_unit hθ (σ := T.positive t₀) (X := fun _ => 𝟙_ _)
    (g := Arrow.mk (𝟙 (𝟙_ _ ⊗ 𝟙_ _))) ⟨rfl, rfl⟩ (1 : ℚ)
  obtain ⟨Q, ⟨D⟩⟩ : ∃ Q : PatternBall (!T.positive t₀) {1, 4},
      Nonempty (Q.ball.Picture (FGModuleCat.{0} ℚ)) := by
    cases T.positive t₀
    · obtain ⟨-, -, -, -, -, -, ⟨D, -⟩, -⟩ := exists_hasValue_oneFour_opposite (k := ℚ) hθ
        (u₁ := 𝟙 (𝟙_ _ ⊗ 𝟙_ _)) (u₂ := 𝟙 (𝟙_ _ ⊗ 𝟙_ _)) rfl
      exact ⟨_, ⟨D⟩⟩
    · obtain ⟨-, -, -, -, -, -, ⟨D, -⟩, -⟩ := exists_hasValue_oneFour (k := ℚ) hθ
        (u₁ := 𝟙 (𝟙_ _ ⊗ 𝟙_ _)) (u₂ := 𝟙 (𝟙_ _ ⊗ 𝟙_ _)) rfl
      exact ⟨_, ⟨D⟩⟩
  have hfive := PatternBall.fiveCoordinates D
  obtain ⟨h₀, h₁⟩ := range_miss Q
  obtain ⟨ψ, κ, η, hψ, hκi, hκ, hκint, hη, hfix, hηu, hηt⟩ := hP.exists_stellar hfive h₀ h₁
  obtain ⟨m, inner, num, -, hcopy⟩ := exists_isCopy_pillow t₀ DP hP hψ
  have := hP.contractibleSpace
  obtain ⟨T₁, in₁, out₁, hcopy₁, hcell₁, hpos₁, hor₁⟩ := hcopy.exists_isCopy DP hT
  let P := Dissection.Copies.pair hcopy hcopy₁ hcell₁ hpos₁
  obtain ⟨low, up, -, hup, hup', hlower⟩ := exists_isCopy_lower P hκi hκ hκint
  have := hfive.contractibleSpace false (a := 0) (by rw [h₀]; simp)
  obtain ⟨T₂, in₂, out₂, hcopy₂, hcell₂, hpos₂, hor₂⟩ := hlower.exists_isCopy D hor₁
  obtain ⟨e, H, het₀, hett, heB, heH⟩ := T.exists_homeomorph_of_cell t₀ η hη hfix
  have hne : ∀ t o, in₂ t ≠ out₂ o := fun t o h => hcopy₂.range_outside.subset ⟨o, rfl⟩ ⟨t, h⟩
  have hstar : ∀ i : Fin 4, ∃ s, (i = 1 ∧ s = out₂ 0) ∨
      ∃ t, Q.miss true t = i.castSucc ∧ s = in₂ t := fun i => by
    by_cases hi : i = 1
    · exact ⟨out₂ 0, Or.inl ⟨hi, rfl⟩⟩
    · obtain ⟨t, ht⟩ : i.castSucc ∈ range (Q.miss true) := by
        rw [h₁]
        fin_cases i <;> simp at hi ⊢
      exact ⟨in₂ t, Or.inr ⟨t, ht, rfl⟩⟩
  choose star hstar using hstar
  have hcell : ∀ o y, T₂.cell (out₂ o) y = T₁.cell (up o) y := fun o y => by rw [hcell₂]
  refine ⟨T₂.map e ((image_congr heB).trans (image_id' _)), ⟨star, fun i i' h => ?_⟩,
    ⟨fun t => out₂ (num.symm t).succ, fun t t' h => by simpa using out₂.injective h⟩,
    ⟨fun t => ?_, fun i t => ?_, fun i y => ?_, fun i => ?_, fun t => ?_, fun t => ?_⟩,
    hor₂.map_of_homotopy e _ H fun s x hx => (heH x hx s).symm ▸ hx⟩
  · rcases hstar i with ⟨rfl, e₁⟩ | ⟨t, ht, e₁⟩ <;>
      rcases hstar i' with ⟨rfl, e₂⟩ | ⟨t', ht', e₂⟩ <;>
        replace h := e₁.symm.trans (h.trans e₂)
    · rfl
    · exact absurd h.symm (hne _ _)
    · exact absurd h (hne _ _)
    · exact Fin.castSucc_injective _ (by rw [← ht, ← ht', in₂.injective h])
  · by_cases h : t ∈ range in₂
    · obtain ⟨s, rfl⟩ := h
      obtain ⟨i, hi⟩ : ∃ i : Fin 4, Q.miss true s = i.castSucc := by
        rcases h₁.subset ⟨s, rfl⟩ with h | h | h <;> [exact ⟨0, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩]
      refine Or.inl ⟨i, ?_⟩
      rcases hstar i with ⟨rfl, -⟩ | ⟨s', hs', h'⟩
      · exact absurd (h₁.subset ⟨s, rfl⟩) (by rw [hi]; decide)
      · exact h'.trans (congrArg in₂ ((Q.miss true).injective (hs'.trans hi.symm)))
    · obtain ⟨o, rfl⟩ := hcopy₂.range_outside.symm.subset h
      induction o using Fin.cases with
      | zero =>
        refine Or.inl ⟨1, ?_⟩
        rcases hstar 1 with ⟨-, h'⟩ | ⟨s', hs', -⟩
        · exact h'
        · exact absurd (h₁.subset ⟨s', rfl⟩) (by rw [hs']; decide)
      | succ o =>
        exact Or.inr ⟨num o, congrArg (fun x : Fin m => out₂ x.succ) (num.symm_apply_apply o)⟩
  · rcases hstar i with ⟨-, h⟩ | ⟨s, -, h⟩
    · intro he
      exact absurd (out₂.injective (h.symm.trans he)) (Fin.succ_ne_zero _).symm
    · exact fun he => hne _ _ (h.symm.trans he)
  · show e (T₂.cell (star i) y) = _
    rcases hstar i with ⟨rfl, h⟩ | ⟨s, hs, h⟩
    · rw [h, hcell, hup]
      exact (congrArg e (P.cell_inner true (2 : Fin 3) y)).trans
        ((het₀ _).trans (congrArg (T.cell t₀) (hηu y)))
    · rw [h, hcopy₂.cell_inner, ← hs]
      exact (het₀ _).trans (congrArg (T.cell t₀) (hηt s y))
  · show T₂.positive (star i) = _
    rcases hstar i with ⟨rfl, h⟩ | ⟨s, hs, h⟩
    · rw [h, hpos₂, hup]
      refine (P.positive_inner true (2 : Fin 3)).trans ((positive_pillowBall_true _ _).trans ?_)
      cases T.positive t₀ <;> decide
    · rw [h, hcopy₂.positive_inner, Q.positive, hs]
      fin_cases i <;> cases T.positive t₀ <;> decide
  · refine ContinuousMap.ext fun y => ?_
    show e (T₂.cell (out₂ (num.symm t).succ) y) = _
    rw [hcell, hup', show P.outside true (num.symm t) = out₁ (num.symm t) from rfl, hcell₁]
    simpa using hett _ t.2 y
  · show T₂.positive (out₂ (num.symm t).succ) = _
    rw [hpos₂, hup', show P.outside true (num.symm t) = out₁ (num.symm t) from rfl, hpos₁]
    simp

/-! ### Its maps -/

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {t₀ : Fin T.card}
  {star : Fin 4 ↪ Fin T'.card} {other : {t : Fin T.card // t ≠ t₀} ↪ Fin T'.card}

/-- A homeomorphism that fixes the boundary keeps the maps. -/
theorem isMultiple_map (Z : RTTheory k θ D₀) (hT : T.IsOriented V.orientation) (d : T.DualData C)
    (e : V.carrier ≃ₜ V.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x) : IsMultiple Z 1 d (d.map e hB) := by
  refine ⟨hasSmoothEnds_map_iff d e hB hfix, fun hd n => ?_⟩
  obtain ⟨a, ha⟩ := hd.exists_isGraphMap Z.map hT n
  refine ⟨a, ha, ?_⟩
  rw [one_smul]
  exact (TetraSystem.DualData.isGraphMap_map_iff e hB
    (fun y => hfix _ (BordismB.inEnd_mem_boundary V y))
    (fun y => hfix _ (BordismB.outEnd_mem_boundary V y)) _).2 ha

variable [MonoidalPreadditive C]

/-- **The value of a subdivided tetrahedron.**  On the second side of a ball of `{1, 4}` the colours
are those of the four tetrahedra without `star 1`, on the first side there are a tetrahedron with
the colour `Y` at the face `1` and the lower tetrahedron of a pillow, whose upper one is
`star 1`. -/
def IsStarValue (hθ : TensorCat.IsRibbon θ) (Q : PatternBall (!T.positive t₀) {1, 4})
    (star : Fin 4 ↪ Fin T'.card) (r : k) (d : T.DualData C) (d' : T'.DualData C) : Prop :=
  ∃ (X : Fin 5 → Fin 4 → C) (g : Fin 5 → Arrow C) (Y a b c : C), Q.HasValue hθ X g (1 : k) 1 ∧
    (∀ i : Fin 4, i ≠ 1 → (∀ j, d'.obj (star i, j) = X i.castSucc j) ∧
      Arrow.mk (d'.coupon (star i)) = g i.castSucc) ∧
    (∀ j, d'.obj (star 1, j) = ![a, b, c, d.obj (t₀, 1)] j) ∧
    (∀ j, X 4 j = ![d.obj (t₀, 0), Y, d.obj (t₀, 2), d.obj (t₀, 3)] j) ∧
    (∀ j, X 1 j = ![a, b, c, Y] j) ∧
    IsPillowValue θ (T.positive t₀) (fun j => d.obj (t₀, j)) Y a b c (g 4) (g 1)
      (Arrow.mk (d'.coupon (star 1))) (Arrow.mk (d.coupon t₀)) r

/-- **The maps of a subdivision** of a tetrahedron of a coloured system. -/
theorem IsStar.isMultiple [IsAlgClosed k] [MonoidalLinear k C] (Z : RTTheory k θ D₀)
    (hθ : TensorCat.IsModular k θ) (hD : D₀ ^ 2 = TensorCat.premodularDim k θ)
    (h : IsStar T T' t₀ star other) (hT : T.IsOriented V.orientation)
    (hT' : T'.IsOriented V.orientation) {Q : PatternBall (!T.positive t₀) {1, 4}} {r : k}
    {d : T.DualData C} {d' : T'.DualData C} (ho : ∀ t j, d'.obj (other t, j) = d.obj (t, j))
    (ho' : ∀ t, Arrow.mk (d'.coupon (other t)) = Arrow.mk (d.coupon t))
    (hv : IsStarValue hθ.1.2 Q star r d d') : IsMultiple Z r d d' := by
  classical
  obtain ⟨X, g, Y, a, b, c, hQ, hstar, hone, hfour, hlow', hpillow⟩ := hv
  obtain ⟨D, -⟩ := id hQ
  obtain ⟨DP, hP, -⟩ := exists_picture_unit hθ.1.2 (σ := T.positive t₀) (X := fun _ => 𝟙_ C)
    (g := Arrow.mk (𝟙 (𝟙_ C ⊗ 𝟙_ C))) ⟨rfl, rfl⟩ (1 : k)
  obtain ⟨h₀, h₁⟩ := range_miss Q
  obtain ⟨ψ, κ, η, hψ, hκi, hκ, hκint, hη, hfix, hηu, hηt⟩ :=
    hP.exists_stellar (PatternBall.fiveCoordinates D) h₀ h₁
  obtain ⟨m, inner, num, hinner, hcopy⟩ := exists_isCopy_pillow t₀ DP hP hψ
  have := hP.contractibleSpace
  obtain ⟨T₁, in₁, out₁, hcopy₁, hcell₁, hpos₁, hor₁⟩ := hcopy.exists_isCopy DP hT
  let P := Dissection.Copies.pair hcopy hcopy₁ hcell₁ hpos₁
  obtain ⟨low, up, hlow, hup, hup', hlower⟩ := exists_isCopy_lower P hκi hκ hκint
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  let ζ := (η.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective η hη)).symm
  have hζ : ∀ y, ζ (η y) = y := ζ.apply_symm_apply
  obtain ⟨e, H, het₀, hett, heB, heH⟩ := T.exists_homeomorph_of_cell t₀ ⟨ζ, ζ.continuous⟩
    ζ.bijective fun y hy => (congrArg ζ (hfix y hy)).symm.trans (hζ y)
  have hidx : ∀ t, ∃ i : Fin 4, i ≠ 1 ∧ Q.miss true t = i.castSucc := fun t => by
    rcases h₁.subset ⟨t, rfl⟩ with h | h | h
    exacts [⟨0, by decide, h⟩, ⟨2, by decide, h⟩, ⟨3, by decide, h⟩]
  choose idx hidx hmiss using hidx
  let in₂ : Fin (Q.ball.system true).card ↪ Fin T'.card := ⟨fun t => star (idx t), fun t t' h =>
    (Q.miss true).injective (by rw [hmiss, hmiss, star.injective h])⟩
  let out₂ : Fin (m + 1) ↪ Fin T'.card := ⟨Fin.cons (star 1) fun o => other (num o),
    Fin.cons_injective_iff.2 ⟨fun ⟨o, ho⟩ => h.star_ne_other _ _ ho.symm,
      other.injective.comp num.injective⟩⟩
  let T₂ := T'.map e ((image_congr heB).trans (image_id' _))
  have hor₂ : T₂.IsOriented V.orientation :=
    hT'.map_of_homotopy e _ H fun s x hx => (heH x hx s).symm ▸ hx
  have hcell : ∀ o, T₂.cell (out₂ o) = T₁.cell (up o) := fun o => by
    refine ContinuousMap.ext fun y => ?_
    induction o using Fin.cases with
    | zero =>
      rw [hup]
      refine (congrArg e (h.cell_star 1 y)).trans ((het₀ _).trans (Eq.trans ?_
        (P.cell_inner true (2 : Fin 3) y).symm))
      exact congrArg (T.cell t₀) ((congrArg ζ (hηu y)).symm.trans (hζ _))
    | succ o =>
      rw [hup']
      exact (congrArg (fun f => e (f y)) (h.cell_other (num o))).trans
        ((hett _ (num o).2 y).trans (DFunLike.congr_fun (hcell₁ o) y).symm)
  have hpos : ∀ o, T₂.positive (out₂ o) = T₁.positive (up o) := fun o => by
    induction o using Fin.cases with
    | zero =>
      rw [hup]
      refine (h.positive_star 1).trans (Eq.trans ?_ ((P.positive_inner true (2 : Fin 3)).trans
        (positive_pillowBall_true _ _)).symm)
      cases T.positive t₀ <;> decide
    | succ o =>
      rw [hup']
      exact (h.positive_other (num o)).trans (hpos₁ o).symm
  have hcopy₂ : Q.ball.IsCopy true T₂ (P.embed.comp κ) in₂ out₂ := by
    refine ⟨hlower.embed_injective, hlower.embed_notMem, ?_, fun t y => ?_,
      fun x hx o y => hcell o ▸ hlower.cell_ne x hx o y, fun t => ?_⟩
    · ext t
      constructor
      · rintro ⟨o, rfl⟩ ⟨s, hs⟩
        induction o using Fin.cases with
        | zero => exact hidx s (star.injective hs)
        | succ o => exact h.star_ne_other _ _ hs
      · intro ht
        rcases h.mem_or_mem t with ⟨i, rfl⟩ | ⟨s, rfl⟩
        · by_cases hi : i = 1
          · exact ⟨0, congrArg star hi.symm⟩
          · obtain ⟨t, hit⟩ : i.castSucc ∈ range (Q.miss true) := by
              rw [h₁]
              fin_cases i <;> simp at hi ⊢
            exact absurd ⟨t, congrArg star (Fin.castSucc_injective _ ((hmiss t).symm.trans hit))⟩ ht
        · exact ⟨(num.symm s).succ, congrArg other (num.apply_symm_apply s)⟩
    · refine (congrArg e (h.cell_star _ y)).trans ((het₀ _).trans (congrArg (T.cell t₀) ?_))
      rw [← hmiss]
      exact (congrArg ζ (hηt t y)).symm.trans (hζ _)
    · refine (h.positive_star _).trans ?_
      rw [Q.positive, hmiss]
      generalize idx t = i
      fin_cases i <;> cases T.positive t₀ <;> decide
  have hmul := isMultiple_exchange_pillow Z hθ hD (P := P) (fun | false => hT | true => hor₁) hlow
    hup hup' hlower hcopy₂ hcell hpos hor₂ hQ hpillow hfour hlow' (d := d)
    (d₂ := d'.map e ((image_congr heB).trans (image_id' _)))
    (fun t j => by
      obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg (fun s => d.obj (s, j)) hinner)
    (fun t => by
      obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg (fun s => Arrow.mk (d.coupon s)) hinner)
    (fun t j => ((hstar _ (hidx t)).1 j).trans (by rw [hmiss]))
    (fun t => (hstar _ (hidx t)).2.trans (by rw [hmiss])) hone rfl (fun o j => ho (num o) j)
    fun o => ho' (num o)
  exact one_mul r ▸ hmul.trans (isMultiple_map Z hT' d' e _ heB).symm

end FurtherTheorems.GeneralisedOrbifolds

end
