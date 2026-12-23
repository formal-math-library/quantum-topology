import Canon.Lemmas.LanglandsTheory.UnitAssociative.SectionEdges

/-!
# Two bracketings at a point with restrictions

Two chains of two operators with one composite act at a point through their middle levels.  If at
the restrictions to their second operators the moves are jointly injective over a common output,
and the first move of one is slot injective, every tuple of cycles of one degree has a boundary
among its members at the leaves of the point.

## Main results

* `LanglandsTheory.mk₁_toOperation_eq`: maps of parts of a restricted chain;
* `LanglandsTheory.exists_topSquare`: the square at a restriction to the second operator;
* `LanglandsTheory.exists_mem_boundaries_of_squares`: the lemma in the family of modules;
* `LanglandsTheory.sectionAt_bracketings_eq`: the outer sides of two bracketings;
* `LanglandsTheory.SmallMovesJointlyInjective`: the hypothesis on the second operators;
* `LanglandsTheory.exists_mem_boundaries_bracketings`: the lemma.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

section Restricted

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n m : ℕ}
  {σ : ComposableArrows O n} {τ : ComposableArrows O m} {θ : Fin (m + 1) →o Fin (n + 1)}

/-- A part of a restricted chain has the same operation. -/
theorem toOperation_obj_eq (h : σ.whiskerLeft θ.monotone.functor = τ) {x : SubOperation π τ}
    {x' : SubOperation π σ} (h₁ : x'.first = θ x.first) (h₂ : x'.level = θ x.level)
    (h₃ : x'.last = θ x.last) (hr : x'.root ≍ x.root) :
    (SubOperation.toOperation σ).obj x' = (SubOperation.toOperation τ).obj x := by
  subst h
  obtain rfl := eq_restrict_obj x x' h₁ h₂ h₃ hr
  rfl

/-- A map of parts of a restricted chain lies over the same map of operations. -/
theorem mk₁_toOperation_eq (h : σ.whiskerLeft θ.monotone.functor = τ) {x y : SubOperation π τ}
    {x' y' : SubOperation π σ} (h₁ : x'.first = θ x.first) (h₂ : x'.level = θ x.level)
    (h₃ : x'.last = θ x.last) (hr : x'.root ≍ x.root) (k₁ : y'.first = θ y.first)
    (k₂ : y'.level = θ y.level) (k₃ : y'.last = θ y.last) (kr : y'.root ≍ y.root)
    (f : x ⟶ y) (f' : x' ⟶ y') :
    ComposableArrows.mk₁ ((SubOperation.toOperation σ).map f') =
      ComposableArrows.mk₁ ((SubOperation.toOperation τ).map f) := by
  subst h
  obtain rfl := eq_restrict_obj x x' h₁ h₂ h₃ hr
  obtain rfl := eq_restrict_obj y y' k₁ k₂ k₃ kr
  obtain rfl : f' = (SubOperation.restrict σ θ).map f :=
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  rfl

end Restricted

section Square

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {σ : ComposableArrows O 2} {r : Fin (π.obj (σ.obj 2)).card}

variable (r) in
/-- Forgetting the first operator at a level. -/
def dropFirst {l : Fin 3} (hl : (1 : Fin 3) ≤ l) :
    partAtLevel π σ (i := 0) (l := l) (j := 2) (Fin.zero_le _) (Fin.le_last _) r ⟶
      partAtLevel π σ (i := 1) hl (Fin.le_last l) r :=
  ⟨Fin.zero_le _, le_rfl, le_rfl, by
    rw [show σ.map (homOfLE (le_refl (2 : Fin 3))) = 𝟙 _ from σ.map_id _]
    exact congrFun (positionMap_id π _) _⟩

variable (r) in
/-- Forgetting the operators before the output. -/
def toLast {i : Fin 3} (hi : i ≤ 2) :
    partAtLevel π σ (i := i) (l := 2) (j := 2) hi le_rfl r ⟶
      partAtLevel π σ (i := 2) (l := 2) (j := 2) le_rfl le_rfl r :=
  ⟨hi, le_rfl, le_rfl, by
    rw [show σ.map (homOfLE (le_refl (2 : Fin 3))) = 𝟙 _ from σ.map_id _]
    exact congrFun (positionMap_id π _) _⟩

/-- **The square at a restriction to the second operator**, with the triangle to the output. -/
theorem exists_topSquare (a b y : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _) r)))
    (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r)))
    (hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 2) (l := 2) (j := 2) le_rfl le_rfl r)))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map (dropFirst r (le_refl (1 : Fin 3)))))
    (t : W _⦋2⦌) (ht : ω.app _ t = ComposableArrows.mk₂
      ((SubOperation.toOperation σ).map (dropFirst r (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation σ).map (toLast r (Fin.le_last (1 : Fin 3)))))
    (ht₂ : W.δ 2 t = ρ.edge) (ρy : SSet.Edge a y) (ht₁ : W.δ 1 t = ρy.edge) :
    ∃ (eg : SSet.Edge (pointOf _ a ha).point (pointOf _ b hb).point)
      (eg' : SSet.Edge (pointOf (partAtLevel π σ (i := 0) (l := 2) (j := 2) (Fin.zero_le _) le_rfl
        r)
        a ha).point (pointOf (partAtLevel π σ (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl r)
        b hb).point)
      (eh : SSet.Edge (pointOf _ a ha).point
        (pointOf (partAtLevel π σ (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl r) b hb).point)
      (R : SSet.Edge (pointOf (partAtLevel π σ (i := 0) (l := 2) (j := 2) (Fin.zero_le _) le_rfl r)
        a ha).point (pointOf _ y hy).point)
      (R' : SSet.Edge (pointOf (partAtLevel π σ (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl r)
        b hb).point (pointOf _ y hy).point),
      ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge =
          ComposableArrows.mk₁ (dropFirst r (le_refl (1 : Fin 3))) ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge = ρ.edge) ∧
      ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eg'.edge =
          ComposableArrows.mk₁ (dropFirst r (Fin.le_last (1 : Fin 3))) ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eg'.edge = ρ.edge) ∧
      ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge =
          ComposableArrows.mk₁ (toLast r (Fin.zero_le (2 : Fin 3))) ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge = ρy.edge) ∧
      ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ R'.edge =
          ComposableArrows.mk₁ (toLast r (Fin.le_last (1 : Fin 3))) ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ R'.edge = W.δ 0 t) ∧
      Nonempty (SSet.Edge.CompStruct
        (moveEdge (Fin.zero_le 1) (Fin.le_last 1) (le_refl 2) r a ha) eg' eh) ∧
      Nonempty (SSet.Edge.CompStruct eg
        (moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2) r b hb) eh) ∧
      Nonempty (SSet.Edge.CompStruct eg' R' R) := by
  obtain ⟨ef, eg', eg, ef', eh, hef, hefr, heg, hegr, heg', hegr', hef', hefr', hT, hT'⟩ :=
    exists_levelSquare (moveHom σ (Fin.zero_le 1) (Fin.le_last 1) (le_refl 2) r)
      (dropFirst r (le_refl (1 : Fin 3)))
      (dropFirst r (Fin.le_last (1 : Fin 3))) (moveHom σ (le_refl 1) (Fin.le_last 1) (le_refl 2) r)
      ρ.edge rfl (toOperation_moveHom σ _ _ _ r) rfl (toOperation_moveHom σ _ _ _ r) hρ
      (pointOf _ a ha) (pointOf (partAtLevel π σ (i := 0) (l := 2) (j := 2) (Fin.zero_le _) le_rfl
        r)
        a ha) (pointOf _ b hb)
      (pointOf (partAtLevel π σ (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl r) b hb)
      (ρ.src_eq.trans (val_pointOf ..).symm) (ρ.src_eq.trans (val_pointOf ..).symm)
      (ρ.tgt_eq.trans (val_pointOf ..).symm) (ρ.tgt_eq.trans (val_pointOf ..).symm)
  obtain rfl : ef = moveEdge (Fin.zero_le 1) (Fin.le_last 1) (le_refl 2) r a ha :=
    edge_eq_of_fst_snd (hef.trans (fst_moveEdge ..).symm)
      ((hefr.trans (congrArg (W.σ 0) (val_pointOf _ a ha))).trans (snd_moveEdge ..).symm)
  obtain rfl : ef' = moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2) r b hb :=
    edge_eq_of_fst_snd (hef'.trans (fst_moveEdge ..).symm)
      ((hefr'.trans (congrArg (W.σ 0) (val_pointOf _ b hb))).trans (snd_moveEdge ..).symm)
  have hδ : ∀ i : Fin 3, ω.app _ (W.δ i t) = (nerve (Operation π)).δ i _ := fun i =>
    (SSet.δ_naturality_apply ω i t).trans (congrArg ((nerve (Operation π)).δ i) ht)
  obtain ⟨R, hR, hRr⟩ := exists_edge (toLast r (Fin.zero_le (2 : Fin 3))) (W.δ 1 t)
    ((hδ 1).trans ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁
      (((SubOperation.toOperation σ).map_comp _ _).symm.trans (congrArg _
        (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))))))
    (pointOf _ a ha) (pointOf _ y hy) ((congrArg _ ht₁).trans
      (ρy.src_eq.trans (val_pointOf ..).symm))
    ((congrArg _ ht₁).trans (ρy.tgt_eq.trans (val_pointOf _ y hy).symm))
  obtain ⟨R', hR', hRr'⟩ := exists_edge (toLast r (Fin.le_last (1 : Fin 3))) (W.δ 0 t)
    ((hδ 0).trans (nerve.δ₀_mk₂_eq _ _))
    (pointOf _ b hb) (pointOf _ y hy)
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t).symm.trans
      ((congrArg (W.δ 0) ht₂).trans (ρ.tgt_eq.trans (val_pointOf ..).symm)))
    (((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) t).trans (congrArg (W.δ 0) ht₁)).trans
      (ρy.tgt_eq.trans (val_pointOf _ y hy).symm))
  refine ⟨eg, eg', eh, R, R', ⟨heg, hegr⟩, ⟨heg', hegr'⟩, ⟨hR, hRr.trans ht₁⟩, ⟨hR', hRr'⟩, hT,
    hT', ?_⟩
  exact nonempty_compStruct (dropFirst r (Fin.le_last (1 : Fin 3)))
    (toLast r (Fin.le_last (1 : Fin 3)))
    t ht heg' hR' (hR.trans (congrArg ComposableArrows.mk₁
      (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)))
    (ht₂.trans hegr'.symm) hRr'.symm hRr.symm

end Square

section Modules

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {a b c a' c' d a₁ b₁ c₁ a₁' c₁' d₁ : (moduleFamily k) _⦋0⦌}

/-- **Associativity with squares on both sides**: two bracketings with one long edge and one
restriction of it to the output, each with a square to its small move, leave no tuple of non-zero
classes of one degree if the small moves are jointly injective and one first move is slot
injective. -/
theorem exists_mem_boundaries_of_squares {f : SSet.Edge a b} {g : SSet.Edge b c}
    {h : SSet.Edge a c} {eg : SSet.Edge b a'} {eg' : SSet.Edge c c'} {f' : SSet.Edge a' c'}
    {eh : SSet.Edge b c'} {R : SSet.Edge c d} {R' : SSet.Edge c' d}
    (T : SSet.Edge.CompStruct f g h) (U : SSet.Edge.CompStruct g eg' eh)
    (U' : SSet.Edge.CompStruct eg f' eh) (V : SSet.Edge.CompStruct eg' R' R)
    {f₁ : SSet.Edge a₁ b₁} {g₁ : SSet.Edge b₁ c₁} {h₁ : SSet.Edge a₁ c₁}
    {eg₁ : SSet.Edge b₁ a₁'} {eg₁' : SSet.Edge c₁ c₁'} {f₁' : SSet.Edge a₁' c₁'}
    {eh₁ : SSet.Edge b₁ c₁'} {R₁ : SSet.Edge c₁ d₁} {R₁' : SSet.Edge c₁' d₁}
    (T₁ : SSet.Edge.CompStruct f₁ g₁ h₁) (U₁ : SSet.Edge.CompStruct g₁ eg₁' eh₁)
    (U₁' : SSet.Edge.CompStruct eg₁ f₁' eh₁) (V₁ : SSet.Edge.CompStruct eg₁' R₁' R₁)
    (ea : a₁ = a) (ec : c₁ = c) (ed : d₁ = d) (hh : h₁.edge = h.edge) (hR₀ : R₁.edge = R.edge)
    {l : Fin (vertexTuple d).index.card} {j : Fin (vertexTuple c).index.card}
    {m : Fin (vertexTuple c').index.card} {j₁ : Fin (vertexTuple c₁).index.card}
    {m₁ : Fin (vertexTuple c₁').index.card} {l₁ : Fin (vertexTuple d₁).index.card}
    (hj : fibre (levelEdgeMap eg').indexHom m = {j}) (hR : fibre (levelEdgeMap R).indexHom l = {j})
    (hR' : fibre (levelEdgeMap R').indexHom l = {m}) (hl : (l₁ : ℕ) = l)
    (hj₁ : fibre (levelEdgeMap eg₁').indexHom m₁ = {j₁})
    (hR₁ : fibre (levelEdgeMap R₁).indexHom l₁ = {j₁})
    (hR₁' : fibre (levelEdgeMap R₁').indexHom l₁ = {m₁}) (q : ℤ)
    (hf : ∀ S v, crossing (levelEdgeMap f).indexHom S v = 0)
    (hg : ∀ S v, crossing (levelEdgeMap g).indexHom S v = 0)
    (he : ∀ S v, crossing (levelEdgeMap eg).indexHom S v = 0)
    (hf₁ : ∀ S v, crossing (levelEdgeMap f₁).indexHom S v = 0)
    (hg₁ : ∀ S v, crossing (levelEdgeMap g₁).indexHom S v = 0)
    (he₁ : ∀ S v, crossing (levelEdgeMap eg₁).indexHom S v = 0)
    (hq : ∀ p ∈ fibre (levelEdgeMap f').indexHom m, ∃ p',
      fibre (levelEdgeMap eg).indexHom p = {p'} ∧ ((levelEdgeMap eg).maps p).IsQuasiIsoAt p')
    (H₁ : ∀ i, IsSlotInjective (levelEdgeMap f) i fun _ => q)
    (H₂ : ∀ (R₂ : SSet.Edge c₁' d), R₂.edge = R₁'.edge →
      ∀ hR₂ : fibre (levelEdgeMap R₂).indexHom l = {m₁},
        IsJointlyInjective (levelEdgeMap f') (levelEdgeMap f₁') hR' hR₂
          (fun p => ∑ i ∈ fibre (levelEdgeMap eg).indexHom p,
            ∑ _c ∈ fibre (levelEdgeMap f).indexHom i, q)
          fun p => ∑ i ∈ fibre (levelEdgeMap eg₁).indexHom p,
            ∑ _c ∈ fibre (levelEdgeMap f₁).indexHom i, q)
    (x : ∀ p, ((vertexTuple a).obj p).cycles q) :
    ∃ p, (x p).1 ∈ ((vertexTuple a).obj p).boundaries q := by
  subst ea ec ed
  obtain rfl : h₁ = h := SSet.Edge.ext hh
  obtain rfl : R₁ = R := SSet.Edge.ext hR₀
  obtain rfl : l₁ = l := Fin.ext hl
  obtain rfl : j₁ = j := Finset.singleton_injective (hR₁.symm.trans hR)
  obtain ⟨p, -, hp⟩ := exists_mem_boundaries_of_bracketings T T₁ hR (hf _ _) (hf₁ _ _)
    (isJointlyInjective_of_squares U U' V U₁ U₁' V₁ hj hR hR' hj₁ hR₁ hR₁' (hg _ _) (he _ _)
      (hg₁ _ _) (he₁ _ _) hq (H₂ R₁' rfl hR₁'))
    (fun i _ => H₁ i) x
  exact ⟨p, hp⟩

end Modules

section Family

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k}
  {σ : ComposableArrows O 2} {r : Fin (π.obj (σ.obj 2)).card}

/-- At the level of the output the output is the only leaf. -/
theorem card_leaves_last {i : Fin 3} (hi : i ≤ 2) :
    (partAtLevel π σ (i := i) (l := 2) (j := 2) hi le_rfl r).leaves.card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨r, Finset.ext fun a => ?_⟩
  rw [SubOperation.mem_leaves, Finset.mem_singleton,
    show σ.map (homOfLE (le_refl (2 : Fin 3))) = 𝟙 _ from σ.map_id _,
    congrFun (positionMap_id π _) a, Option.some.injEq]

/-- The small moves at restrictions `b` to the second operator of `σ` and `b'` to that of `σ'`,
followed by the restrictions over `e` and `e'` to the common output, are jointly injective on
values of tuples of one degree `q` at the point. -/
def SmallMovesJointlyInjective (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
    (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)
    {σ' : ComposableArrows O 2} (r : Fin (π.obj (σ.obj 2)).card)
    (r' : Fin (π.obj (σ'.obj 2)).card) (a y : W _⦋0⦌)
    (ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 2) (l := 2) (j := 2) le_rfl le_rfl r)))
    (ha₀' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r')))
    (hy' : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 2) (l := 2) (j := 2) le_rfl le_rfl r')))
    (b : W _⦋0⦌) (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r)))
    (ρ : SSet.Edge a b) (w : W _⦋1⦌)
    (b' : W _⦋0⦌) (hb' : ω.app _ b' = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r')))
    (ρ' : SSet.Edge a b') (w' : W _⦋1⦌) (q : ℤ) : Prop :=
  ∀ (eg : SSet.Edge
      (pointOf (partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _) r)
        a ha₀).point (pointOf _ b hb).point)
    (eg₁ : SSet.Edge
      (pointOf (partAtLevel π σ' (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _) r')
        a ha₀').point (pointOf _ b' hb').point),
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge =
        ComposableArrows.mk₁ (dropFirst r (le_refl (1 : Fin 3))) →
    (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge = ρ.edge →
    (pullback.fst (nerveMap (SubOperation.toOperation σ')) ω).app _ eg₁.edge =
        ComposableArrows.mk₁ (dropFirst r' (le_refl (1 : Fin 3))) →
    (pullback.snd (nerveMap (SubOperation.toOperation σ')) ω).app _ eg₁.edge = ρ'.edge →
    ∀ (R : SSet.Edge
        (pointOf (partAtLevel π σ (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl r)
          b hb).point (pointOf _ y hy).point)
      (R₁ : SSet.Edge
        (pointOf (partAtLevel π σ' (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl r')
          b' hb').point (pointOf _ y hy').point),
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge =
        ComposableArrows.mk₁ (toLast r (Fin.le_last (1 : Fin 3))) →
    (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge = w →
    (pullback.fst (nerveMap (SubOperation.toOperation σ')) ω).app _ R₁.edge =
        ComposableArrows.mk₁ (toLast r' (Fin.le_last (1 : Fin 3))) →
    (pullback.snd (nerveMap (SubOperation.toOperation σ')) ω).app _ R₁.edge = w' →
    ∀ (R₂ : SSet.Edge
        ((sectionAt F hF σ').app _ (pointOf
          (partAtLevel π σ' (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl r') b' hb').point)
        ((sectionAt F hF σ).app _ (pointOf _ y hy).point)),
      R₂.edge = (R₁.map (sectionAt F hF σ')).edge →
    ∀ {l m m₁} (hR : fibre (levelEdgeMap (R.map (sectionAt F hF σ))).indexHom l = {m})
      (hR₂ : fibre (levelEdgeMap R₂).indexHom l = {m₁}),
      IsJointlyInjective
        (levelEdgeMap ((moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2) r b hb).map
          (sectionAt F hF σ)))
        (levelEdgeMap ((moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2) r' b' hb').map
          (sectionAt F hF σ'))) hR hR₂
        (fun p => ∑ i ∈ fibre (levelEdgeMap (eg.map (sectionAt F hF σ))).indexHom p,
          ∑ _c ∈ fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r
            a ha₀).map (sectionAt F hF σ))).indexHom i, q)
        fun p => ∑ i ∈ fibre (levelEdgeMap (eg₁.map (sectionAt F hF σ'))).indexHom p,
          ∑ _c ∈ fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r'
            a ha₀').map (sectionAt F hF σ'))).indexHom i, q

/-- **Two bracketings share their outer sides**: the values at the point, at its long move, at the
output and at the restriction to it do not depend on the middle level. -/
theorem sectionAt_bracketings_eq (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
    (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)
    {σ' : ComposableArrows O 2} {τ : ComposableArrows O 1} {θ : Fin 2 →o Fin 3}
    (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = 2) (h : σ.whiskerLeft θ.monotone.functor = τ)
    (h' : σ'.whiskerLeft θ.monotone.functor = τ)
    {r' : Fin (π.obj (σ'.obj 2)).card} {r₀ : Fin (π.obj (τ.obj 1)).card} (hr : r ≍ r₀)
    (hr' : r' ≍ r₀) (a y : W _⦋0⦌) (ρy : SSet.Edge a y)
    (ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 2) (l := 2) (j := 2) le_rfl le_rfl r)))
    (ha₀' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r')))
    (hy' : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 2) (l := 2) (j := 2) le_rfl le_rfl r')))
    (R : SSet.Edge (pointOf (partAtLevel π σ (i := 0) (l := 2) (j := 2) (Fin.zero_le _) le_rfl r)
      a ha₀).point (pointOf _ y hy).point)
    (hR : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge =
      ComposableArrows.mk₁ (toLast r (Fin.zero_le (2 : Fin 3))))
    (hRv : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge = ρy.edge)
    (R₁ : SSet.Edge (pointOf (partAtLevel π σ' (i := 0) (l := 2) (j := 2) (Fin.zero_le _) le_rfl r')
      a ha₀').point (pointOf _ y hy').point)
    (hR₁ : (pullback.fst (nerveMap (SubOperation.toOperation σ')) ω).app _ R₁.edge =
      ComposableArrows.mk₁ (toLast r' (Fin.zero_le (2 : Fin 3))))
    (hRv₁ : (pullback.snd (nerveMap (SubOperation.toOperation σ')) ω).app _ R₁.edge = ρy.edge) :
    (sectionAt F hF σ').app _ (pointOf _ a ha₀').point =
        (sectionAt F hF σ).app _ (pointOf _ a ha₀).point ∧
      (sectionAt F hF σ').app _ (pointOf (partAtLevel π σ' (i := 0) (l := 2) (j := 2)
          (Fin.zero_le _) le_rfl r') a ha₀').point =
        (sectionAt F hF σ).app _ (pointOf (partAtLevel π σ (i := 0) (l := 2) (j := 2)
          (Fin.zero_le _) le_rfl r) a ha₀).point ∧
      (sectionAt F hF σ').app _ (pointOf _ y hy').point =
        (sectionAt F hF σ).app _ (pointOf _ y hy).point ∧
      (sectionAt F hF σ').app _ (moveEdge (le_refl (0 : Fin 3)) (Fin.zero_le 2) (le_refl 2) r'
          a ha₀').edge =
        (sectionAt F hF σ).app _ (moveEdge (le_refl (0 : Fin 3)) (Fin.zero_le 2) (le_refl 2) r
          a ha₀).edge ∧
      (sectionAt F hF σ').app _ R₁.edge = (sectionAt F hF σ).app _ R.edge := by
  let xa := partAtLevel π τ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₀
  let xc := partAtLevel π τ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl r₀
  let xy := partAtLevel π τ (i := 1) (l := 1) (j := 1) le_rfl le_rfl r₀
  have ga : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj xa) :=
    ha₀.trans (congrArg _ (toOperation_obj_eq h hθ₀.symm hθ₀.symm hθ₁.symm hr))
  have gy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj xy) :=
    hy.trans (congrArg _ (toOperation_obj_eq h hθ₁.symm hθ₁.symm hθ₁.symm hr))
  let fy : xc ⟶ xy := ⟨Fin.zero_le _, le_rfl, le_rfl, by
    rw [show τ.map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ from τ.map_id _]
    exact congrFun (positionMap_id π (τ.obj 1)) r₀⟩
  have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋1⦌)) R.edge
  have hρy : ω.app _ ρy.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map (toLast r (Fin.zero_le (2 : Fin 3)))) :=
    (congrArg (fun e => ω.app (op ⦋1⦌) e) hRv.symm).trans (hcond.symm.trans
      ((congrArg (fun e => (nerveMap (SubOperation.toOperation σ)).app (op ⦋1⦌) e) hR).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  obtain ⟨Rτ, hRτ, hRτv⟩ := exists_edge fy ρy.edge
    (hρy.trans
      (mk₁_toOperation_eq h hθ₀.symm hθ₁.symm hθ₁.symm hr hθ₁.symm hθ₁.symm hθ₁.symm hr fy
        (toLast r (Fin.zero_le (2 : Fin 3)))))
    (pointOf xc a ga) (pointOf xy y gy) (ρy.src_eq.trans (val_pointOf ..).symm)
    (ρy.tgt_eq.trans (val_pointOf ..).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (sectionAt_point_eq F hF h' hθ₀.symm hθ₀.symm hθ₁.symm hr' (pointOf xa a ga) _
      ((val_pointOf ..).trans (val_pointOf ..).symm)).trans
      (sectionAt_point_eq F hF h hθ₀.symm hθ₀.symm hθ₁.symm hr (pointOf xa a ga) _
        ((val_pointOf ..).trans (val_pointOf ..).symm)).symm
  · exact (sectionAt_point_eq F hF h' hθ₀.symm hθ₁.symm hθ₁.symm hr' (pointOf xc a ga) _
      ((val_pointOf ..).trans (val_pointOf ..).symm)).trans
      (sectionAt_point_eq F hF h hθ₀.symm hθ₁.symm hθ₁.symm hr (pointOf xc a ga) _
        ((val_pointOf ..).trans (val_pointOf ..).symm)).symm
  · exact (sectionAt_point_eq F hF h' hθ₁.symm hθ₁.symm hθ₁.symm hr' (pointOf xy y gy) _
      ((val_pointOf ..).trans (val_pointOf ..).symm)).trans
      (sectionAt_point_eq F hF h hθ₁.symm hθ₁.symm hθ₁.symm hr (pointOf xy y gy) _
        ((val_pointOf ..).trans (val_pointOf ..).symm)).symm
  · exact (sectionAt_edge_eq F hF h' hθ₀.symm hθ₀.symm hθ₁.symm hr' hθ₀.symm hθ₁.symm hθ₁.symm hr'
      (moveEdge (le_refl (0 : Fin 2)) (Fin.zero_le 1) (le_refl 1) r₀ a ga).edge _ (fst_moveEdge ..)
      (fst_moveEdge ..) ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)).trans
      (sectionAt_edge_eq F hF h hθ₀.symm hθ₀.symm hθ₁.symm hr hθ₀.symm hθ₁.symm hθ₁.symm hr
      (moveEdge (le_refl (0 : Fin 2)) (Fin.zero_le 1) (le_refl 1) r₀ a ga).edge _ (fst_moveEdge ..)
      (fst_moveEdge ..) ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)).symm
  · exact (sectionAt_edge_eq F hF h' hθ₀.symm hθ₁.symm hθ₁.symm hr' hθ₁.symm hθ₁.symm hθ₁.symm hr'
      Rτ.edge _ hRτ hR₁ (hRv₁.trans hRτv.symm)).trans
      (sectionAt_edge_eq F hF h hθ₀.symm hθ₁.symm hθ₁.symm hr hθ₁.symm hθ₁.symm hθ₁.symm hr
      Rτ.edge _ hRτ hR (hRv.trans hRτv.symm)).symm

/-- **Two bracketings at a point**: if the small moves at the restrictions to the second operators
are jointly injective over the common output and one first move is slot injective, one of any
classes of degree `q` at the leaves of the point vanishes. -/
theorem exists_mem_boundaries_bracketings [Algebra ℚ k]
    (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
    (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)
    {σ' : ComposableArrows O 2} {τ : ComposableArrows O 1} {θ : Fin 2 →o Fin 3}
    (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = 2) (h : σ.whiskerLeft θ.monotone.functor = τ)
    (h' : σ'.whiskerLeft θ.monotone.functor = τ)
    {r' : Fin (π.obj (σ'.obj 2)).card} {r₀ : Fin (π.obj (τ.obj 1)).card} (hr : r ≍ r₀)
    (hr' : r' ≍ r₀)
    (hm : ∀ (i j : Fin 3) (hij : i ≤ j) a a' c c', a ≤ a' →
      positionMap π (σ.map (homOfLE hij)) a = some c →
      positionMap π (σ.map (homOfLE hij)) a' = some c' → c ≤ c')
    (hm' : ∀ (i j : Fin 3) (hij : i ≤ j) a a' c c', a ≤ a' →
      positionMap π (σ'.map (homOfLE hij)) a = some c →
      positionMap π (σ'.map (homOfLE hij)) a' = some c' → c ≤ c')
    (a y : W _⦋0⦌) (ρy : SSet.Edge a y)
    (ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 2) (l := 2) (j := 2) le_rfl le_rfl r)))
    (ha₀' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r')))
    (hy' : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 2) (l := 2) (j := 2) le_rfl le_rfl r')))
    (b : W _⦋0⦌) (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r)))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map (dropFirst r (le_refl (1 : Fin 3)))))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (t : W _⦋2⦌) (ht : ω.app _ t = ComposableArrows.mk₂
      ((SubOperation.toOperation σ).map (dropFirst r (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation σ).map (toLast r (Fin.le_last (1 : Fin 3)))))
    (ht₂ : W.δ 2 t = ρ.edge) (ht₁ : W.δ 1 t = ρy.edge)
    (b' : W _⦋0⦌) (hb' : ω.app _ b' = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r')))
    (ρ' : SSet.Edge a b') (hρ' : ω.app _ ρ'.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ').map (dropFirst r' (le_refl (1 : Fin 3)))))
    (t' : W _⦋2⦌) (ht' : ω.app _ t' = ComposableArrows.mk₂
      ((SubOperation.toOperation σ').map (dropFirst r' (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation σ').map (toLast r' (Fin.le_last (1 : Fin 3)))))
    (ht₂' : W.δ 2 t' = ρ'.edge) (ht₁' : W.δ 1 t' = ρy.edge) (q : ℤ)
    (H₁ : ∀ i, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1)
      (Fin.le_last 1) r a ha₀).map (sectionAt F hF σ))) i fun _ => q)
    (H₂ : SmallMovesJointlyInjective F hF r r' a y ha₀ hy ha₀' hy' b hb ρ (W.δ 0 t) b' hb' ρ'
      (W.δ 0 t') q)
    (x : ∀ p, ((vertexTuple ((sectionAt F hF σ).app _
      (pointOf _ a ha₀).point)).obj p).cycles q) :
    ∃ p, (x p).1 ∈ ((vertexTuple ((sectionAt F hF σ).app _
      (pointOf _ a ha₀).point)).obj p).boundaries q := by
  obtain ⟨eg, eg', eh, R, R', ⟨heg, hegv⟩, ⟨heg', -⟩, ⟨hR, hRv⟩, ⟨hR', hRv'⟩, ⟨U⟩, ⟨U'⟩, ⟨V⟩⟩ :=
    exists_topSquare a b y ha₀ hb hy ρ hρ t ht ht₂ ρy ht₁
  obtain ⟨eg₁, eg₁', eh₁, R₁, R₁', ⟨heg₁, hegv₁⟩, ⟨heg₁', -⟩, ⟨hR₁, hRv₁⟩, ⟨hR₁', hRv₁'⟩, ⟨U₁⟩,
    ⟨U₁'⟩,
    ⟨V₁⟩⟩ := exists_topSquare a b' y ha₀' hb' hy' ρ' hρ' t' ht' ht₂' ρy ht₁'
  obtain ⟨T⟩ := nonempty_compStruct_moveEdge (le_refl (0 : Fin 3)) (Fin.zero_le 1) r a
    (Fin.le_last 1) (le_refl (2 : Fin 3)) ha₀
  obtain ⟨T₁⟩ := nonempty_compStruct_moveEdge (le_refl (0 : Fin 3)) (Fin.zero_le 1) r' a
    (Fin.le_last 1) (le_refl (2 : Fin 3)) ha₀'
  obtain ⟨ea, ec, ed, eh', eR⟩ := sectionAt_bracketings_eq F hF hθ₀ hθ₁ h h' hr hr' a y ρy ha₀ hy
    ha₀' hy' R hR hRv R₁ hR₁ hRv₁
  have hs := isCorrespondenceSection_sectionAt F hF σ
  have hs' := isCorrespondenceSection_sectionAt F hF σ'
  let d : Fin (partAtLevel π σ (i := 2) (l := 2) (j := 2) le_rfl le_rfl r).leaves.card :=
    ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos (card_leaves_last (σ := σ) le_rfl).symm⟩
  let d₁ : Fin (partAtLevel π σ' (i := 2) (l := 2) (j := 2) le_rfl le_rfl r').leaves.card :=
    ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos (card_leaves_last (σ := σ') le_rfl).symm⟩
  obtain ⟨c, hc⟩ := exists_leaves_single (toLast r (Fin.zero_le (2 : Fin 3))) d
  obtain ⟨c', hc'⟩ := exists_leaves_single (toLast r (Fin.le_last (1 : Fin 3))) d
  obtain ⟨c₁, hc₁⟩ := exists_leaves_single (toLast r' (Fin.zero_le (2 : Fin 3))) d₁
  obtain ⟨c₁', hc₁'⟩ := exists_leaves_single (toLast r' (Fin.le_last (1 : Fin 3))) d₁
  obtain ⟨c₂, hc₂⟩ := exists_leaves_single (dropFirst r (Fin.le_last (1 : Fin 3))) c'
  obtain ⟨c₃, hc₃⟩ := exists_leaves_single (dropFirst r' (Fin.le_last (1 : Fin 3))) c₁'
  obtain rfl : c₂ = c :=
    (Fin.subsingleton_iff_le_one.2 (card_leaves_last (Fin.zero_le 2)).le).elim c₂ c
  obtain rfl : c₃ = c₁ :=
    (Fin.subsingleton_iff_le_one.2 (card_leaves_last (Fin.zero_le 2)).le).elim c₃ c₁
  refine exists_mem_boundaries_of_squares (T.map _) (U.map _) (U'.map _) (V.map _) (T₁.map _)
    (U₁.map _) (U₁'.map _) (V₁.map _) ea ec ed eh' eR
    (l := leafPosition hs _ d) (j := leafPosition hs _ c₂) (m := leafPosition hs _ c')
    (j₁ := leafPosition hs' _ c₃) (m₁ := leafPosition hs' _ c₁') (l₁ := leafPosition hs' _ d₁)
    ((fibre_eq_leaves hs heg' c').trans ((congrArg (Finset.map _) hc₂).trans
      (Finset.map_singleton _ _)))
    (by rw [fibre_eq_leaves hs hR, hc, Finset.map_singleton]; rfl)
    (by rw [fibre_eq_leaves hs hR', hc', Finset.map_singleton]; rfl)
    rfl
    ((fibre_eq_leaves hs' heg₁' c₁').trans ((congrArg (Finset.map _) hc₃).trans
      (Finset.map_singleton _ _)))
    (by rw [fibre_eq_leaves hs' hR₁, hc₁, Finset.map_singleton]; rfl)
    (by rw [fibre_eq_leaves hs' hR₁', hc₁', Finset.map_singleton]; rfl) q
    (crossing_eq_zero_of_leaves hs (fst_moveEdge ..) (leavesMap_monotone _ (hm _ _ _)))
    (crossing_eq_zero_of_leaves hs (fst_moveEdge ..) (leavesMap_monotone _ (hm _ _ _)))
    (crossing_eq_zero_of_leaves hs heg (leavesMap_monotone _ (hm _ _ _)))
    (crossing_eq_zero_of_leaves hs' (fst_moveEdge ..) (leavesMap_monotone _ (hm' _ _ _)))
    (crossing_eq_zero_of_leaves hs' (fst_moveEdge ..) (leavesMap_monotone _ (hm' _ _ _)))
    (crossing_eq_zero_of_leaves hs' heg₁ (leavesMap_monotone _ (hm' _ _ _)))
    (fun p _ => ?_) H₁
    (fun R₂ hR₂ hR₂' => H₂ eg eg₁ heg hegv heg₁ hegv₁ R' R₁' hR' hRv' hR₁' hRv₁' R₂ hR₂ _ hR₂') x
  obtain ⟨u, rfl⟩ := (leafPosition hs _).surjective p
  obtain ⟨v, hv⟩ := exists_leaves_single (dropFirst r (le_refl (1 : Fin 3))) u
  refine ⟨leafPosition hs _ v, by rw [fibre_eq_leaves hs heg, hv, Finset.map_singleton]; rfl, ?_⟩
  refine isQuasiIsoAt_of_levelEdge hs heg rfl ?_
    (by rw [fibre_eq_leaves hs heg, hv, Finset.map_singleton]; rfl)
  rw [hegv, hρβ]
  exact congrArg _ (congrArg _ (val_pointOf ..).symm)

end Family

end LanglandsTheory

end
