import Canon.Lemmas.LanglandsTheory.UnitAssociative.LeafBracketings
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations

/-!
# Three steps with classes of one degree

At a point of the convolution of three steps the two bracketings have one value.  If the moves of
two steps are slot injective at the restrictions to them, and the two last products are jointly
injective over the output, then the three steps do not all have non-zero classes of one degree.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.positionMap_monotone`: the positions of the bracketings keep
  their order;
* `LanglandsTheory.UnitAssociative.exists_forall_mem_boundaries_threeSteps`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsStatement

namespace LanglandsTheory.UnitAssociative

/-- A chain of two monotone convolutions of steps keeps the order of positions. -/
theorem positionMap_monotone {p q s : ℕ} (f : Fin p →o Fin q) (hf : Function.Surjective f)
    (g : Fin q →o Fin s) (hg : Function.Surjective g) (i j : Fin 3) (hij : i ≤ j)
    (a a' : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj
      ((ComposableArrows.mk₂ (stepsMap f hf) (stepsMap g hg)).obj i)).card)
    (c c' : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj
      ((ComposableArrows.mk₂ (stepsMap f hf) (stepsMap g hg)).obj j)).card) (h : a ≤ a')
    (hc : positionMap FactorisationOperad.toFinPtd
      ((ComposableArrows.mk₂ (stepsMap f hf) (stepsMap g hg)).map (homOfLE hij)) a = some c)
    (hc' : positionMap FactorisationOperad.toFinPtd
      ((ComposableArrows.mk₂ (stepsMap f hf) (stepsMap g hg)).map (homOfLE hij)) a' = some c') :
    c ≤ c' := by
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  all_goals first
    | (change positionMap _ (𝟙 _) _ = _ at hc hc'
       rw [positionMap_id] at hc hc'
       exact (Option.some.inj hc).symm.le.trans (h.trans (Option.some.inj hc').le))
    | exact (Option.some.inj hc).symm.le.trans ((f.monotone h).trans (Option.some.inj hc').le)
    | exact (Option.some.inj hc).symm.le.trans ((g.monotone h).trans (Option.some.inj hc').le)
    | exact (Option.some.inj hc).symm.le.trans
        ((g.monotone (f.monotone h)).trans (Option.some.inj hc').le)

variable {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation FactorisationOperad.toFinPtd.{u + 1})}
  {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k}

variable (F : nerve FactorisationOperad.{u + 1} ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- The convolution of all three steps. -/
abbrev threeSteps : ComposableArrows FactorisationOperad.{u + 1} 1 :=
  ComposableArrows.mk₁ (stepsMap (all 3) (surjective_all 2))

/-- **Three steps with classes of one degree contradict associativity.**  At a point `a` over the
convolution of three steps with restrictions `b`, `b'` to the second operators of the two
bracketings over the output `y`, if the first moves are slot injective at the restrictions to
single outputs and the last ones jointly injective, then at some leaf all cycles of degree `q` are
boundaries. -/
theorem exists_forall_mem_boundaries_threeSteps [Algebra ℚ k]
    (hW : SSet.leftFibrations (lift ω β)) (a y : W _⦋0⦌) (ρy : SSet.Edge a y)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation threeSteps).obj
      (partAtLevel _ threeSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
        (0 : Fin 1))))
    (ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))))
    (ha₀' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps).obj
      (partAtLevel _ rightSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (hy' : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps).obj
      (partAtLevel _ rightSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))))
    (b : W _⦋0⦌) (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1))))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation leftSteps).map
        (dropFirst (π := FactorisationOperad.toFinPtd) (σ := leftSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (t : W _⦋2⦌) (ht : ω.app _ t = ComposableArrows.mk₂
      ((SubOperation.toOperation leftSteps).map (dropFirst (π := FactorisationOperad.toFinPtd) (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation leftSteps).map (toLast (π := FactorisationOperad.toFinPtd) (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))))
    (ht₂ : W.δ 2 t = ρ.edge) (ht₁ : W.δ 1 t = ρy.edge)
    (b' : W _⦋0⦌) (hb' : ω.app _ b' = ComposableArrows.mk₀
      ((SubOperation.toOperation rightSteps).obj
      (partAtLevel _ rightSteps (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1))))
    (ρ' : SSet.Edge a b') (hρ' : ω.app _ ρ'.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation rightSteps).map
        (dropFirst (π := FactorisationOperad.toFinPtd) (σ := rightSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))))
    (t' : W _⦋2⦌) (ht' : ω.app _ t' = ComposableArrows.mk₂
      ((SubOperation.toOperation rightSteps).map (dropFirst (π := FactorisationOperad.toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation rightSteps).map (toLast (π := FactorisationOperad.toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))))
    (ht₂' : W.δ 2 t' = ρ'.edge) (ht₁' : W.δ 1 t' = ρy.edge) (q : ℤ)
    (H₁ : ∀ (i : Fin 2) (b₁ : W _⦋0⦌)
      (hb₁ : ω.app _ b₁ = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
        (partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)))
      (g : partAtLevel _ leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
          (0 : Fin 1) ⟶
        partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)
      (ρ₁ : SSet.Edge a b₁), ω.app _ ρ₁.edge = ComposableArrows.mk₁
        ((SubOperation.toOperation leftSteps).map g) →
      β.app _ ρ₁.edge = (DGAlgebra k).σ 0 (β.app _ a) → ∀ z,
      IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) i b₁
        hb₁).map (sectionAt F hF leftSteps))) z fun _ => q)
    (H₂ : SmallMovesJointlyInjective (σ := leftSteps) F hF (σ' := rightSteps) (0 : Fin 1)
      (0 : Fin 1) a y ha₀ hy ha₀' hy' b hb ρ (W.δ 0 t) b' hb' ρ' (W.δ 0 t') q) :
    ∃ p, ∀ x : ((vertexTuple ((sectionAt F hF threeSteps).app _
        (pointOf _ a ha).point)).obj p).cycles q,
      x.1 ∈ ((vertexTuple ((sectionAt F hF threeSteps).app _
        (pointOf _ a ha).point)).obj p).boundaries q := by
  exact exists_forall_mem_boundaries_bracketings hW F hF (σ := leftSteps) (σ' := rightSteps)
    (τ := threeSteps) (θ := (SimplexCategory.δ (1 : Fin 3)).toOrderHom) rfl rfl
    whiskerLeft_bracketings.1 whiskerLeft_bracketings.2 HEq.rfl HEq.rfl
    (positionMap_monotone _ _ _ _) (positionMap_monotone _ _ _ _) a y ρy ha₀ hy ha₀' hy' ha b hb ρ
    hρ hρβ t ht ht₂ ht₁ b' hb' ρ' hρ' t' ht' ht₂' ht₁' q (fun i _ => H₁ i) H₂

end LanglandsTheory.UnitAssociative

end
