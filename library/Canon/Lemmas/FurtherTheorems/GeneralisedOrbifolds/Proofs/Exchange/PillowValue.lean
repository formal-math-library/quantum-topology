/-
The maps of a system with a pillow of any colours.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.PillowSlide
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Weights

/-!
# The maps of a system with a pillow of any colours

A pillow can have another colour on its free face than on the face that it covers, if the coupon of
the tetrahedron below it changes too.  Then the maps are in the ratio of the coupon below the
pillow, followed by the partial trace of the pillow, and the coupon without it.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isCopy_lower`: the tetrahedron and the lower tetrahedron
  of a pillow are a side of `{1, 4}`.
* `FurtherTheorems.GeneralisedOrbifolds.isMultiple_pillow`: the maps.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.MoveBall DGGPR Function Set TensorCat
open DefectTQFT.ModelBall.PillowCoordinates (lowerCell pillowMissing_lowerCell exists_lowerCell)
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Lower

variable {σ : Bool} {W : Type} [TopologicalSpace W] {R : Set W} {m : ℕ}
  (P : (pillowBall σ).Copies W R m)

/-- **The tetrahedron below a pillow and the lower tetrahedron of the pillow** are a copy of the
first side of a ball of `{1, 4}`. -/
theorem exists_isCopy_lower {Q : PatternBall (!σ) {1, 4}}
    {κ : C(Q.ball.space, (pillowBall σ).space)} (hκi : Function.Injective κ)
    (hκ : ∀ t y, κ ((Q.ball.system false).cell t y) =
      ((pillowBall σ).system true).cell (lowerCell (Q.miss false t)) y)
    (hint : ∀ x : Q.ball.space, (x : ℝ × ℝ × ℝ) ∈ interior Q.ball.space →
      (κ x : ℝ × ℝ × ℝ) ∈ interior (pillowBall σ).space ∧
        ∀ y, κ x ≠ ((pillowBall σ).system true).cell (2 : Fin 3) y) :
    ∃ (low : Fin (Q.ball.system false).card ↪ Fin (P.system true).card)
      (up : Fin (m + 1) ↪ Fin (P.system true).card),
      (∀ t, low t = P.inner true (lowerCell (Q.miss false t))) ∧
      up 0 = P.inner true (2 : Fin 3) ∧ (∀ o : Fin m, up o.succ = P.outside true o) ∧
      Q.ball.IsCopy false (P.system true) (P.embed.comp κ) low up := by
  have hmem : ∀ t, Q.miss false t ∈ ({1, 4} : Set (Fin 5)) := fun t => by
    simpa using Q.range_false.subset (mem_range_self t)
  have hlow := fun t => pillowMissing_lowerCell (hmem t)
  have hne : ∀ (t : Fin 3) o, P.inner true t ≠ P.outside true o := fun t o h =>
    (P.range_outside true).subset ⟨o, rfl⟩ ⟨t, h⟩
  refine ⟨⟨fun t => P.inner true (lowerCell (Q.miss false t)), fun t t' h =>
      (Q.miss false).injective
        ((hlow t).1.symm.trans ((congrArg _ ((P.inner true).injective h)).trans (hlow t').1))⟩,
    ⟨Fin.cons (P.inner true (2 : Fin 3)) (P.outside true), Fin.cons_injective_iff.2
      ⟨fun ⟨o, ho⟩ => hne _ o ho.symm, (P.outside true).injective⟩⟩, fun t => rfl, rfl,
    fun o => rfl, fun x y hx h => hκi (P.embed_injective _ _ (hint x hx).1 h),
    fun x hx => P.embed_notMem _ (hint x hx).1, ?_, fun t y => ?_, fun x hx o y => ?_, fun t => ?_⟩
  · ext t
    constructor
    · rintro ⟨o, rfl⟩ ⟨s, hs⟩
      induction o using Fin.cases with
      | zero => exact (hlow s).2 ((P.inner true).injective hs)
      | succ o => exact hne _ o hs
    · intro ht
      by_cases h : t ∈ range (P.inner true)
      · obtain ⟨s, rfl⟩ := h
        by_cases hs : s = (2 : Fin 3)
        · exact ⟨0, congrArg _ hs.symm⟩
        · obtain ⟨i, hi, rfl⟩ := exists_lowerCell hs
          obtain ⟨s, rfl⟩ : i ∈ range (Q.miss false) := by
            rw [Q.range_false]
            simpa using hi
          exact absurd ⟨s, rfl⟩ ht
      · obtain ⟨o, rfl⟩ := (P.range_outside true).symm.subset h
        exact ⟨o.succ, rfl⟩
  · exact (P.cell_inner true _ y).trans (congrArg P.embed (hκ t y).symm)
  · induction o using Fin.cases with
    | zero =>
      intro h
      refine (hint x hx).2 y (P.embed_injective _ _ (hint x hx).1 ?_)
      exact h.symm.trans (P.cell_inner true _ y)
    | succ o => exact P.cell_ne _ (hint x hx).1 true o y
  · refine (P.positive_inner true _).trans ((positive_pillowBall_true σ _).trans ?_)
    rw [Q.positive]
    rcases hmem t with h | h <;> rw [h] <;> cases σ <;> decide

end Lower

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface} {m : ℕ}

/-- **The maps of a system with a pillow** on one of its tetrahedra are `r` times those of the
system without it. -/
theorem isMultiple_pillow (Z : RTTheory k θ D₀) (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) {σ : Bool}
    {P : (pillowBall σ).Copies V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m}
    (hor : ∀ i, (P.system i).IsOriented V.orientation) {X : Fin 4 → C} {Y a b c : C}
    {g l u g₀ : Arrow C} {r : k} (h : IsPillowValue θ σ X Y a b c g l u g₀ r)
    {d₀ : (P.system false).DualData C} {d₁ : (P.system true).DualData C}
    (hobj₀ : ∀ (t : Fin 1) j, d₀.obj (P.inner false t, j) = X j)
    (hcoupon₀ : ∀ t : Fin 1, Arrow.mk (d₀.coupon (P.inner false t)) = g₀)
    (hobj₁ : ∀ (t : Fin 3) j, d₁.obj (P.inner true t, j) =
      pillowColours ![X 0, Y, X 2, X 3] (X 1) a b c t j)
    (hcoupon₁ : ∀ t : Fin 3, Arrow.mk (d₁.coupon (P.inner true t)) = ![g, l, u] t)
    (hobj : ∀ o j, d₁.obj (P.outside true o, j) = d₀.obj (P.outside false o, j))
    (hcoupon : ∀ o, Arrow.mk (d₁.coupon (P.outside true o)) =
      Arrow.mk (d₀.coupon (P.outside false o))) : IsMultiple Z r d₀ d₁ := by
  obtain ⟨l', h', DA, hA₀, hA₀', hA₁, hA₁', hA⟩ := h.exists_picture_unit hθ.1.2
  obtain ⟨Q, hQ⟩ := exists_slideBall (k := k) hθ.1.2 σ
  obtain ⟨g₁, s, t, g₂, g₃, g₅, ⟨DB, hB, hB', hrB⟩, DE, hE, hE', hrE⟩ := hQ h'
  have hg : HasEnds σ X g₀ := by
    cases σ <;> obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := h <;> exact ⟨rfl, rfl⟩
  obtain ⟨DC, hpillow, hC₀, hC₀', hC₁, hC₁', hC⟩ := exists_picture_unit hθ.1.2 hg r
  have hfive := PatternBall.fiveCoordinates DB
  have h₀ : range (Q.miss false) = ({1, 4} : Set (Fin 5)) := by
    rw [Q.range_false]
    simp
  have := hfive.contractibleSpace false (a := 0) (by rw [h₀]; simp)
  obtain ⟨κ, hκi, hκ, hint⟩ := hpillow.exists_lower hfive h₀
  obtain ⟨low, up, hlow, hup, hup', hcopy⟩ := exists_isCopy_lower P hκi hκ hint
  obtain ⟨T₂, in₂, out₂, hcopy', hcell, hpos, hor₂⟩ := hcopy.exists_isCopy DB (hor true)
  let R := Dissection.Copies.pair hcopy hcopy' hcell hpos
  have hR : ∀ i, (R.system i).IsOriented V.orientation := fun | false => hor true | true => hor₂
  obtain ⟨dA, rfl, hdA⟩ := (P.comap fun _ : Bool => true).exists_isColoured DA (i₀ := false)
    (d₀ := d₁) (fun t j => (hobj₁ t j).trans (hA₀ t j).symm)
    fun t => (hcoupon₁ t).trans (hA₀' t).symm
  have hmem : ∀ t, Q.miss false t = 1 ∨ Q.miss false t = 4 := fun t => by
    simpa using h₀.subset (mem_range_self t)
  have hmem' : ∀ t, Q.miss true t = 0 ∨ Q.miss true t = 2 ∨ Q.miss true t = 3 := fun t => by
    have h := Q.range_true.subset (mem_range_self t)
    revert h
    generalize Q.miss true t = p
    fin_cases p <;> simp
  obtain ⟨dB, hdB₀, hdB⟩ := R.exists_isColoured DB (i₀ := false) (d₀ := dA true)
    (fun t j => by
      refine (congrArg (fun s => (dA true).obj (s, j)) (hlow t)).trans
        ((hdA.obj_inner true _ j).trans ((hA₁ _ j).trans (Eq.trans ?_ (hB false t j).symm)))
      rcases hmem t with e | e <;> rw [e] <;> rfl)
    fun t => by
      refine (congrArg (fun s => Arrow.mk ((dA true).coupon s)) (hlow t)).trans
        ((hdA.coupon_inner true _).trans ((hA₁' _).trans (Eq.trans ?_ (hB' false t).symm)))
      rcases hmem t with e | e <;> rw [e] <;> rfl
  obtain ⟨dE, hdE₁, hdE⟩ := R.exists_isColoured DE (i₀ := true) (d₀ := dB true)
    (fun t j => by
      refine (hdB.obj_inner true t j).trans ((hB true t j).trans (Eq.trans ?_ (hE true t j).symm))
      rcases hmem' t with e | e | e <;> simp [e, triangleColours])
    fun t => by
      refine (hdB.coupon_inner true t).trans ((hB' true t).trans (Eq.trans ?_ (hE' true t).symm))
      rcases hmem' t with e | e | e <;> simp [e]
  have hupper : ∀ o j, (dE false).obj (up o, j) = (dA true).obj (up o, j) := fun o j =>
    (hdE.obj_outside false true o j).trans
      ((congrArg (fun d => TetraSystem.DualData.obj d (out₂ o, j)) hdE₁).trans
      ((hdB.obj_outside true false o j).trans
        (congrArg (fun d => TetraSystem.DualData.obj d (up o, j)) hdB₀)))
  have hupper' : ∀ o, Arrow.mk ((dE false).coupon (up o)) = Arrow.mk ((dA true).coupon (up o)) :=
    fun o => (hdE.coupon_outside false true o).trans
      ((congrArg (fun d => Arrow.mk (TetraSystem.DualData.coupon d (out₂ o))) hdE₁).trans
      ((hdB.coupon_outside true false o).trans
        (congrArg (fun d => Arrow.mk (TetraSystem.DualData.coupon d (up o))) hdB₀)))
  have hout : ∀ o j, (dE false).obj (P.outside true o, j) = d₀.obj (P.outside false o, j) :=
    fun o j => by
      rw [← hup', hupper, hup']
      exact (hdA.obj_outside true false o j).trans (hobj o j)
  have hout' : ∀ o, Arrow.mk ((dE false).coupon (P.outside true o)) =
      Arrow.mk (d₀.coupon (P.outside false o)) := fun o => by
    rw [← hup', hupper', hup']
    exact (hdA.coupon_outside true false o).trans (hcoupon o)
  have hsplit : ∀ t : Fin 3, t = 2 ∨ ∃ s, t = lowerCell (Q.miss false s) := fun t => by
    by_cases ht : t = 2
    · exact Or.inl ht
    · obtain ⟨i, hi, rfl⟩ := exists_lowerCell ht
      obtain ⟨s, rfl⟩ := h₀.symm.subset hi
      exact Or.inr ⟨s, rfl⟩
  have hcolour : P.IsColoured DC (fun | false => d₀ | true => dE false) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_ | _) t j
      · exact (hobj₀ t j).trans (hC₀ t j).symm
      · refine Eq.trans ?_ (hC₁ t j).symm
        rcases hsplit t with rfl | ⟨s, rfl⟩
        · show (dE false).obj (P.inner true (2 : Fin 3), j) = _
          rw [← hup, hupper, hup]
          exact (hdA.obj_inner true (2 : Fin 3) j).trans (hA₁ 2 j)
        · show (dE false).obj (P.inner true (lowerCell (Q.miss false s)), j) = _
          rw [← hlow]
          refine (hdE.obj_inner false s j).trans ((hE false s j).trans ?_)
          rcases hmem s with e | e <;> rw [e]
          · rfl
          · fin_cases j <;> rfl
    · rintro (_ | _) t
      · exact (hcoupon₀ t).trans (hC₀' t).symm
      · refine Eq.trans ?_ (hC₁' t).symm
        rcases hsplit t with rfl | ⟨s, rfl⟩
        · show Arrow.mk ((dE false).coupon (P.inner true (2 : Fin 3))) = _
          rw [← hup, hupper', hup]
          exact (hdA.coupon_inner true (2 : Fin 3)).trans (hA₁' 2)
        · show Arrow.mk ((dE false).coupon (P.inner true (lowerCell (Q.miss false s)))) = _
          rw [← hlow]
          refine (hdE.coupon_inner false s).trans ((hE' false s).trans ?_)
          rcases hmem s with e | e <;> rw [e] <;> rfl
    · rintro (_ | _) (_ | _) o j
      exacts [rfl, (hout o j).symm, hout o j, rfl]
    · rintro (_ | _) (_ | _) o
      exacts [rfl, (hout' o).symm, hout' o, rfl]
  have hmulA := hdA.isMultiple Z hθ hD (fun _ => hor true) hA
  have hmulB := hdB.isMultiple Z hθ hD hR hrB
  have hmulE := hdE.isMultiple Z hθ hD hR hrE
  have hmulC := hcolour.isMultiple Z hθ hD hor hC
  rw [hdE₁] at hmulE
  rw [hdB₀] at hmulB
  have hmul := (hmulC.trans hmulE).trans (hmulB.symm.trans hmulA.symm)
  rw [mul_one, one_mul, one_mul] at hmul
  exact hmul

/-- **A pillow and an exchange of `{1, 4}`**: the maps of the system with the second side in the
place of the tetrahedron and the lower tetrahedron of the pillow. -/
theorem isMultiple_exchange_pillow (Z : RTTheory k θ D₀) (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) {σ : Bool}
    {P : (pillowBall σ).Copies V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m}
    (hP : ∀ i, (P.system i).IsOriented V.orientation) {Q : PatternBall (!σ) {1, 4}}
    {embed : C(Q.ball.space, V.carrier)}
    {low : Fin (Q.ball.system false).card ↪ Fin (P.system true).card}
    {up : Fin (m + 1) ↪ Fin (P.system true).card}
    (hlow : ∀ t, low t = P.inner true (lowerCell (Q.miss false t)))
    (hup : up 0 = P.inner true (2 : Fin 3)) (hup' : ∀ o : Fin m, up o.succ = P.outside true o)
    (hcopy : Q.ball.IsCopy false (P.system true) embed low up)
    {T₂ : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    {inner : Fin (Q.ball.system true).card ↪ Fin T₂.card} {outside : Fin (m + 1) ↪ Fin T₂.card}
    (hcopy₂ : Q.ball.IsCopy true T₂ embed inner outside)
    (hcell : ∀ o, T₂.cell (outside o) = (P.system true).cell (up o))
    (hpos : ∀ o, T₂.positive (outside o) = (P.system true).positive (up o))
    (hT₂ : T₂.IsOriented V.orientation) {X : Fin 5 → Fin 4 → C} {g : Fin 5 → Arrow C}
    (hQ : Q.HasValue hθ.1.2 X g (1 : k) 1) {X₀ : Fin 4 → C} {Y a b c : C} {u g₀ : Arrow C} {r : k}
    (hpillow : IsPillowValue θ σ X₀ Y a b c (g 4) (g 1) u g₀ r)
    (hfour : ∀ j, X 4 j = ![X₀ 0, Y, X₀ 2, X₀ 3] j) (hone : ∀ j, X 1 j = ![a, b, c, Y] j)
    {d : (P.system false).DualData C} {d₂ : T₂.DualData C}
    (hobj₀ : ∀ (t : Fin 1) j, d.obj (P.inner false t, j) = X₀ j)
    (hcoupon₀ : ∀ t : Fin 1, Arrow.mk (d.coupon (P.inner false t)) = g₀)
    (hobj : ∀ t j, d₂.obj (inner t, j) = X (Q.miss true t) j)
    (hcoupon : ∀ t, Arrow.mk (d₂.coupon (inner t)) = g (Q.miss true t))
    (hobj₁ : ∀ j, d₂.obj (outside 0, j) = ![a, b, c, X₀ 1] j)
    (hcoupon₁ : Arrow.mk (d₂.coupon (outside 0)) = u)
    (hobj₂ : ∀ (o : Fin m) j, d₂.obj (outside o.succ, j) = d.obj (P.outside false o, j))
    (hcoupon₂ : ∀ o : Fin m, Arrow.mk (d₂.coupon (outside o.succ)) =
      Arrow.mk (d.coupon (P.outside false o))) : IsMultiple Z r d d₂ := by
  obtain ⟨D, hX, hg, hrel⟩ := hQ
  let R := Dissection.Copies.pair hcopy hcopy₂ hcell hpos
  obtain ⟨dR, rfl, hdR⟩ := R.exists_isColoured D (i₀ := true) (d₀ := d₂)
    (fun t j => (hobj t j).trans (hX true t j).symm) fun t => (hcoupon t).trans (hg true t).symm
  have hmem : ∀ t, Q.miss false t = 1 ∨ Q.miss false t = 4 := fun t => by
    simpa using Q.range_false.subset (mem_range_self t)
  have hsplit : ∀ t : Fin 3, t = 2 ∨ ∃ s, t = lowerCell (Q.miss false s) := fun t => by
    by_cases ht : t = 2
    · exact Or.inl ht
    · obtain ⟨i, hi, rfl⟩ := exists_lowerCell ht
      obtain ⟨s, rfl⟩ : i ∈ range (Q.miss false) := by
        rw [Q.range_false]
        simpa using hi
      exact Or.inr ⟨s, rfl⟩
  have hmulR := hdR.isMultiple Z hθ hD (fun | false => hP true | true => hT₂) hrel
  have hupper : ∀ o j, (dR false).obj (up o, j) = (dR true).obj (outside o, j) :=
    hdR.obj_outside false true
  have hupper' : ∀ o, Arrow.mk ((dR false).coupon (up o)) =
      Arrow.mk ((dR true).coupon (outside o)) := hdR.coupon_outside false true
  have hmul := (isMultiple_pillow Z hθ hD (P := P) hP hpillow (d₁ := dR false) hobj₀ hcoupon₀
    (fun t j => ?_) (fun t => ?_) (fun o j => ?_) fun o => ?_).trans hmulR
  · rwa [one_mul] at hmul
  · rcases hsplit t with rfl | ⟨s, rfl⟩
    · show (dR false).obj (P.inner true (2 : Fin 3), j) = _
      rw [← hup, hupper]
      exact hobj₁ j
    · show (dR false).obj (P.inner true (lowerCell (Q.miss false s)), j) = _
      rw [← hlow]
      refine (hdR.obj_inner false s j).trans ((hX false s j).trans ?_)
      rcases hmem s with e | e <;> rw [e]
      exacts [hone j, hfour j]
  · rcases hsplit t with rfl | ⟨s, rfl⟩
    · show Arrow.mk ((dR false).coupon (P.inner true (2 : Fin 3))) = _
      rw [← hup, hupper']
      exact hcoupon₁
    · show Arrow.mk ((dR false).coupon (P.inner true (lowerCell (Q.miss false s)))) = _
      rw [← hlow]
      refine (hdR.coupon_inner false s).trans ((hg false s).trans ?_)
      rcases hmem s with e | e <;> rw [e] <;> rfl
  · rw [← hup', hupper]
    exact hobj₂ o j
  · rw [← hup', hupper']
    exact hcoupon₂ o

end FurtherTheorems.GeneralisedOrbifolds

end
