/-
The pairs of the copies of the ball of a pattern.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Weights
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.OnePair

/-!
# The pairs of the copies of the ball of a pattern

A ball of a pattern with strands gives, for all colours of one side in a system, colours of the
other side with the same map, both in `C_A` and with strands. So the two systems that contain the
two sides of the ball and agree elsewhere have the same pairs.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isSide`: the colours of one side in a system.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isStrandPair_copies`: colours of the other side.
* `FurtherTheorems.GeneralisedOrbifolds.strandPairs_copies`: the two systems have the same pairs.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Sides

variable {σ : Bool} {P : Finset (Fin 5)}

/-- Copies of a ball, with its two systems exchanged. -/
def Dissection.Copies.swap {n m : ℕ} {B : Dissection Bool n} {W : Type} [TopologicalSpace W]
    {S : Set W} (R : B.Copies W S m) : B.swap.Copies W S m where
  system i := R.system !i
  embed := R.embed
  embed_injective := R.embed_injective
  embed_notMem := R.embed_notMem
  inner i := R.inner !i
  outside i := R.outside !i
  range_outside i := R.range_outside !i
  cell_inner i := R.cell_inner !i
  cell_outside i i' := R.cell_outside (!i) !i'
  cell_ne x hx i := R.cell_ne x hx !i
  positive_inner i := R.positive_inner !i
  positive_outside i i' := R.positive_outside (!i) !i'

/-- The signs of the cells of a pattern are those of the opposite pattern. -/
theorem cellPositive_compl (σ : Bool) (P : Finset (Fin 5)) (l : Fin 5) :
    cellPositive (!σ) Pᶜ l = cellPositive σ P l := by
  unfold cellPositive
  by_cases hl : l ∈ P <;> cases σ <;> simp [hl, ← Nat.not_even_iff_odd]

/-- The sign of a cell on its side. -/
theorem cellPositive_eq_cellSign {i : Bool} {l : Fin 5} (h : l ∈ sideSet P i) :
    cellPositive σ P l = cellSign σ i l := by
  cases i
  · exact congrArg (xor σ) (if_pos h)
  · exact congrArg (xor σ) (if_neg (Finset.mem_compl.1 h))

variable {Q : PatternBall σ P} {W : Type} [TopologicalSpace W] {B : Set W} {m : ℕ}
  (R : Q.ball.Copies W B m)

/-- The tetrahedra of one side are glued along the faces that miss the places of both. -/
theorem mate_inner_copies (i : Bool) {t t' : Fin (Q.ball.system i).card} (h : t ≠ t') :
    (R.system i).mate (R.inner i t, TetraSystem.place (Q.miss i t) (Q.miss i t')) =
      some (R.inner i t', TetraSystem.place (Q.miss i t') (Q.miss i t)) := by
  obtain ⟨w, hw, -⟩ := exists_card_zero_le_one (TetraSystem.place (Q.miss i t) (Q.miss i t'))
  refine (R.system i).mate_eq_some_of_cell_eq hw
    (fun e => h ((R.inner i).injective (congrArg Prod.fst e))) ?_
  rw [R.cell_inner, R.cell_inner]
  exact congrArg R.embed ((Q.cell_eq_iff i _ _ _ _).2
    (ModelBall.point_face_comm ((Q.miss i).injective.ne h.symm) w))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The colours of a side in a system** fit together. -/
theorem exists_isSide (i : Bool) (d : (R.system i).DualData C) :
    ∃ X g, IsSide σ P (sideSet P i) X g ∧
      (∀ t j, d.obj (R.inner i t, j) = X (Q.miss i t) j) ∧
        ∀ t, Arrow.mk (d.coupon (R.inner i t)) = g (Q.miss i t) := by
  let X : Fin 5 → Fin 4 → C :=
    extend (Q.miss i) (fun t j => d.obj (R.inner i t, j)) fun _ _ => 𝟙_ C
  let g : Fin 5 → Arrow C :=
    extend (Q.miss i) (fun t => Arrow.mk (d.coupon (R.inner i t))) fun _ => Arrow.mk (𝟙 (𝟙_ C))
  have hX : ∀ t, X (Q.miss i t) = fun j => d.obj (R.inner i t, j) :=
    fun t => (Q.miss i).injective.extend_apply _ _ t
  have hg : ∀ t, g (Q.miss i t) = Arrow.mk (d.coupon (R.inner i t)) :=
    fun t => (Q.miss i).injective.extend_apply _ _ t
  have hmem : ∀ {p}, p ∈ sideSet P i → ∃ t, Q.miss i t = p := fun hp =>
    (Q.range_miss i).symm.subset hp
  refine ⟨X, g, ⟨fun l hl l' hl' hne => ?_, fun l hl => ?_⟩, fun t j => (congrFun (hX t) j).symm,
    fun t => (hg t).symm⟩
  · obtain ⟨t, rfl⟩ := hmem hl
    obtain ⟨t', rfl⟩ := hmem hl'
    rw [hX, hX]
    exact d.obj_mate _ _ (mate_inner_copies R i fun h => hne (congrArg _ h))
  · obtain ⟨t, rfl⟩ := hmem hl
    have hp : (R.system i).positive (R.inner i t) = cellPositive σ P (Q.miss i t) := by
      rw [R.positive_inner, Q.positive, cellPositive_eq_cellSign hl]
    rw [hX, hg, ← hp]
    exact ⟨rfl, rfl⟩

end Sides

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive

variable {hθ : TensorCat.IsRibbon θ} {hθ' : TensorCat.IsRibbon (orbifoldTwist D)}
  {σ : Bool} {P : Finset (Fin 5)} {Q : PatternBall σ P} {W : Type} [TopologicalSpace W] {B : Set W}
  {m : ℕ} (R : Q.ball.Copies W B m)

/-- **A ball with strands read backwards.** -/
theorem IsStrandBall.swap {E : Finset (Fin 5)} (h : IsStrandBall hθ hθ' E Q) :
    IsStrandBall hθ hθ' E Q.swap := by
  intro R hR X g hX
  obtain ⟨X', g', heq, hval⟩ := h R (by rwa [compl_compl, or_comm] at hR) X g
    ⟨hX.matching, fun l hl => cellPositive_compl σ P l ▸ hX.ends l hl⟩
  refine ⟨X', g', heq, hval.matching, hval.value.swap, fun m₀ => ?_⟩
  obtain ⟨m, b, h₁, h₂, h₃, h₄⟩ := hval.strands m₀
  exact ⟨m, b, h₁, h₂.compl, fun l => cellPositive_compl σ P l ▸ h₃ l, h₄.swap⟩

/-- **Strands along the copies of a ball**: colours of `C_A` with one value have strands of one
value, for some weightings of both systems. -/
theorem exists_isColoured_strandData {i₀ : Bool} {X : Fin 5 → Fin 4 → D.CrossingObject}
    {g : Fin 5 → Arrow D.CrossingObject} (h : IsStrandValue hθ hθ' (sideSet P i₀) Q X g)
    (hP : P.Nonempty) (hPc : Pᶜ.Nonempty) {d : ∀ i, (R.system i).DualData D.CrossingObject}
    {DA : Q.ball.Picture D.CrossingObject}
    (hobj : ∀ i t j, (DA.data i).obj (t, j) = X (Q.miss i t) j)
    (hcoupon : ∀ i t, Arrow.mk ((DA.data i).coupon t) = g (Q.miss i t)) (hd : R.IsColoured DA d) :
    ∃ (w : ∀ i, Fin (R.system i).card → Fin 4 → Fin 4 → ℕ) (DC : Q.ball.Picture C),
      (∀ i, IsCentreWeighting (R.system i) (w i)) ∧ DC.HasRatio hθ (1 : k) 1 ∧
        R.IsColoured DC fun i => strandData (d i) (w i) := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_isCentreWeighting (R.system i₀)
  obtain ⟨m, b, hm, hbal, hb, DC, hCobj, hCcoupon, hrel⟩ :=
    h.strands (extend (Q.miss i₀) (fun t => w₀ (R.inner i₀ t)) 0)
  have hm₀ : ∀ t, w₀ (R.inner i₀ t) = m (Q.miss i₀ t) := fun t => by
    rw [hm _ ((Q.range_miss i₀).subset ⟨t, rfl⟩), (Q.miss i₀).injective.extend_apply]
  obtain ⟨w, hw, hwin, hwout⟩ : ∃ w : ∀ i, Fin (R.system i).card → Fin 4 → Fin 4 → ℕ,
      (∀ i, IsCentreWeighting (R.system i) (w i)) ∧
      (∀ i t, w i (R.inner i t) = m (Q.miss i t)) ∧
      ∀ i i' o, w i (R.outside i o) = w i' (R.outside i' o) := by
    cases i₀
    · obtain ⟨w₁, hw₁, hin, hout⟩ := exists_isCentreWeighting_copies R DC hP hw₀ hbal hm₀
      exact ⟨fun | false => w₀ | true => w₁, fun | false => hw₀ | true => hw₁,
        fun | false => hm₀ | true => hin, by
          rintro (_ | _) (_ | _) o
          exacts [rfl, (hout o).symm, hout o, rfl]⟩
    · obtain ⟨w₁, hw₁, hin, hout⟩ :=
        exists_isCentreWeighting_copies (Q := Q.swap) R.swap DC.swap hPc hw₀ hbal.compl hm₀
      exact ⟨fun | false => w₁ | true => w₀, fun | false => hw₁ | true => hw₀,
        fun | false => hin | true => hm₀, by
          rintro (_ | _) (_ | _) o
          exacts [rfl, hout o, (hout o).symm, rfl]⟩
  have harrow := fun i t => isStrandArrow_strandData (d i) (w i) t
  refine ⟨w, DC, hw, hrel, fun i t j => ?_, fun i t => ?_,
    fun i i' o j => congrArg (strandLine D).obj (hd.obj_outside i i' o j), fun i i' o => ?_⟩
  · exact (congrArg (strandLine D).obj ((hd.obj_inner i t j).trans (hobj i t j))).trans
      (hCobj i t j).symm
  · refine Eq.trans ?_ (hCcoupon i t).symm
    have h₁ := harrow i (R.inner i t)
    rw [hwin, R.positive_inner, Q.positive, hd.coupon_inner, hcoupon,
      ← cellPositive_eq_cellSign (P := P) ((Q.range_miss i).subset ⟨t, rfl⟩),
      show (fun j => (d i).obj (R.inner i t, j)) = X (Q.miss i t) from
        funext fun j => (hd.obj_inner i t j).trans (hobj i t j)] at h₁
    exact h₁.eq (hb _)
  · have h₁ := harrow i (R.outside i o)
    rw [hwout i i', R.positive_outside i i', hd.coupon_outside i i',
      show (fun j => (d i).obj (R.outside i o, j)) = fun j => (d i').obj (R.outside i' o, j) from
        funext fun j => hd.obj_outside i i' o j] at h₁
    exact h₁.eq (harrow i' _)

end Strands

section Pairs

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}

include hθ hr hθ' hr' in
/-- **Colours of one side with a value** extend to the other side with the same pair. -/
theorem exists_isStrandPair_copies {σ : Bool} {P : Finset (Fin 5)} {Q : PatternBall σ P}
    (hP : 2 ≤ P.card) (hPc : 2 ≤ Pᶜ.card) {i₀ : Bool} {X : Fin 5 → Fin 4 → D.CrossingObject}
    {g : Fin 5 → Arrow D.CrossingObject} (hval : IsStrandValue hθ.1.2 hθ'.1.2 (sideSet P i₀) Q X g)
    {m : ℕ} (R : Q.ball.Copies V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m)
    (hor : ∀ i, (R.system i).IsOriented V.orientation) (hglue : ∀ i, (R.system i).IsGlued)
    {i : Bool} {d₀ : (R.system i).DualData D.CrossingObject}
    (hX : ∀ t j, d₀.obj (R.inner i t, j) = X (Q.miss i t) j)
    (hg : ∀ t, Arrow.mk (d₀.coupon (R.inner i t)) = g (Q.miss i t))
    {p : (Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')}
    (hp : IsStrandPair Z Z' n d₀ p) :
    ∃ (d : ∀ i, (R.system i).DualData D.CrossingObject) (DA : Q.ball.Picture D.CrossingObject),
      d i = d₀ ∧ R.IsColoured DA d ∧ (∀ i t j, (DA.data i).obj (t, j) = X (Q.miss i t) j) ∧
        (∀ i t, Arrow.mk ((DA.data i).coupon t) = g (Q.miss i t)) ∧
          ∀ i, IsStrandPair Z Z' n (d i) p := by
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨-, -, hd₀, -⟩ := id hp
  obtain ⟨DA, hobj, hcoupon, hrelA⟩ := hval.value
  obtain ⟨d, rfl, hd⟩ := R.exists_isColoured DA (i₀ := i) (d₀ := d₀)
    (fun t j => by rw [hobj, hX]) fun t => by rw [hcoupon, hg]
  obtain ⟨w, DC, hw, hrelC, hdC⟩ := exists_isColoured_strandData R hval
    (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega)) hobj hcoupon hd
  obtain ⟨hends, hmapA⟩ := hd.exists_isGraphMap Z' hθ' hr' hor hrelA
  have hends' : ∀ i', HasSmoothEnds (d i') := fun
    | false => by cases i; exacts [hd₀, hends.1 hd₀]
    | true => by cases i; exacts [hends.2 hd₀, hd₀]
  obtain ⟨a, a', ha, ha', haa'⟩ := hmapA (hends' false) n
  obtain ⟨b, b', hb, hb', hbb'⟩ := (hdC.exists_isGraphMap (S := strandSurface D S)
    (S' := strandSurface D S') (V := V) Z hθ hr hor hrelC).2
    (hasSmoothEnds_strandData (hends' false) _) n
  rw [one_smul, one_smul] at haa' hbb'
  subst haa' hbb'
  have hfactor : systemFactor D (R.system true) = systemFactor D (R.system false) := by
    rw [systemFactor, systemFactor, vertexPoints_copies R DC hP hPc]
  have key : ∀ i, IsStrandPair Z Z' n (d i) (systemFactor D (R.system false) • b', a') := fun
    | false => ⟨_, hw false, hends' false, ha, b', hb, rfl⟩
    | true => ⟨_, hw true, hends' true, ha', b', hb', by rw [hfactor]⟩
  exact ⟨d, DA, rfl, hd, hobj, hcoupon, hp.eq hθ hr (hglue i) (key i) ▸ key⟩

include hθ hr hθ' hr' in
/-- **Copies of a ball with strands have the same pairs.** -/
theorem strandPairs_copies {σ : Bool} {P : Finset (Fin 5)} {Q : PatternBall σ P}
    (hP : 2 ≤ P.card) (hPc : 2 ≤ Pᶜ.card) {i₀ : Bool}
    (hQ : IsStrandBall hθ.1.2 hθ'.1.2 (sideSet P i₀) Q) {m : ℕ}
    (R : Q.ball.Copies V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m)
    (hor : ∀ i, (R.system i).IsOriented V.orientation) (hglue : ∀ i, (R.system i).IsGlued) :
    strandPairs Z Z' n (R.system true) = strandPairs Z Z' n (R.system false) := by
  suffices key : ∀ i i', strandPairs (V := V) Z Z' n (R.system i) ⊆
      strandPairs (V := V) Z Z' n (R.system i') from Subset.antisymm (key _ _) (key _ _)
  rintro i i' p ⟨d₀, hp⟩
  obtain ⟨X, h, hside, hX, hh⟩ := exists_isSide R i d₀
  obtain ⟨X', h', hXX', hval⟩ := hQ _ (by cases i; exacts [Or.inl rfl, Or.inr rfl]) X h hside
  have hmem : ∀ t, Q.miss i t ∈ sideSet P i := fun t => (Q.range_miss i).subset ⟨t, rfl⟩
  obtain ⟨d, -, -, -, -, -, hd⟩ := exists_isStrandPair_copies hθ hr hθ' hr' Z Z' hP hPc hval R hor
    hglue (fun t j => by rw [hX, (hXX' _ (hmem t)).1]) (fun t => by rw [hh, (hXX' _ (hmem t)).2]) hp
  exact ⟨d i', hd i'⟩

end Pairs

end FurtherTheorems.GeneralisedOrbifolds

end
