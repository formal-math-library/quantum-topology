/-
The wheeling map.
-/
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.Links2.Proofs.Jacobi.Gluing
import Canon.Lemmas.Links2.Proofs.LieAlgebra.DufloOperator
import Canon.Other.Proofs.FiniteType.Wheeling.WheelingMap

/-!
# The wheeling map

The proofs define the wheeling map as the exponential of the operator `∑ b_n ∂_{w_n}`, where `w_n`
is the wheel with `n` spokes and `b_n` are the modified Bernoulli numbers. The official map applies
the series `Ω = exp (∑ b_n w_n)` as an operator. On diagrams without a skeleton, with legs of any
colours, these maps are the same.

## Main statements

* `Published2.Links.Jacobi.tangleSpaceEquiv_wheelingMap`: the wheeling maps agree.
* `Published2.Links.Jacobi.openSpaceEquiv_wheelingMap`: the case of open diagrams with one colour.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

/-- The wheels are the same. -/
def matchingWheel (n : ℕ) :
    Matching ((wheelDiagram n).embedSites (isPartialInv_equiv openSites)) (wheel n) where
  vertex := Equiv.refl _
  leg := (Equiv.emptySum (Σ x : (Skeleton.circles 0).Component, Fin 0) (Fin n)).symm
  mate_apply := by
    rintro (⟨v, i⟩ | l)
    · fin_cases i <;> rfl
    · rfl
  point x := x.elim (·.elim0) (·.elim0)
  mem_colour j := List.mem_finRange j

section

variable (k : Type*) [Field k] [CharZero k] {S : Type} {κ : S → SiteKind} {y : S}
  (hy : κ y = .asterisk ∨ κ y = .circledAsterisk)

/-- The official operator `∑ b_n ∂_{w_n}` of the wheels with at most `N` spokes. -/
def wheelsSum (N : ℕ) : Module.End k (TangleSpace k κ) :=
  ∑ m ∈ Finset.range (N + 1), algebraMap ℚ k (_root_.modifiedBernoulli m) •
    diffOp k y hy (Jacobi.wheel k m)

variable {k} {N : ℕ}

/-- The value of this operator. -/
theorem wheelsSum_apply (x : TangleSpace k κ) : wheelsSum k hy N x =
    ∑ m ∈ Finset.range (N + 1), algebraMap ℚ k (_root_.modifiedBernoulli m) •
      diffOp k y hy (Jacobi.wheel k m) x := by
  simp only [wheelsSum, LinearMap.sum_apply, LinearMap.smul_apply]

/-- On few legs only the wheels with few spokes act. -/
theorem wheelsSum_eq_of_le {N' : ℕ} (h : N ≤ N') {x : TangleSpace k κ}
    (hx : x ∈ TangleSpace.legsLE k κ y N) : wheelsSum k hy N' x = wheelsSum k hy N x := by
  rw [wheelsSum_apply, wheelsSum_apply]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun m _ hm => ?_).symm
  have hb : Jacobi.wheel k m ∈ OpenSpace.balancedPart k m :=
    Submodule.subset_span ⟨wheelDiagram m, Fintype.card_fin m, Fintype.card_fin m, rfl⟩
  rw [diffOp_apply_eq_zero_of_mem_legsLE k y hy hb hx (by simpa using hm), smul_zero]

/-- The operator of the wheels does not raise the number of legs. -/
theorem wheelsSum_mem_legsLE {x : TangleSpace k κ} (hx : x ∈ TangleSpace.legsLE k κ y N) :
    wheelsSum k hy N x ∈ TangleSpace.legsLE k κ y N := by
  rw [wheelsSum_apply]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have hb : Jacobi.wheel k m ∈ OpenSpace.balancedPart k m :=
    Submodule.subset_span ⟨wheelDiagram m, Fintype.card_fin m, Fintype.card_fin m, rfl⟩
  refine TangleSpace.legsLE_mono k κ y (Nat.sub_le N m) (diffOp_apply_mem_legsLE k y hy hb ?_)
  rwa [Nat.sub_add_cancel (by simpa [Nat.lt_succ_iff] using hm)]

/-- The official wheeling map is the exponential of this operator. -/
theorem wheelingMap_eq_sum_wheelsSum {x : TangleSpace k κ}
    (hx : x ∈ TangleSpace.legsLE k κ y N) : Jacobi.wheelingMap k y hy x =
      ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ • (wheelsSum k hy N ^ j) x :=
  wheelingMap_eq_sum_pow k y hy hx

end

/-- No colour has more legs than the diagram. -/
theorem Matching.numLegs_le {X : Skeleton} {C : Type} {T : TangleDiagram (X.Component ⊕ C)}
    {D : JacobiDiagram X C} (m : Matching T D) (y : C) : T.numLegs (.inr y) ≤ D.numLegs := by
  choose f hf _ using fun l : {l // l ∈ T.legs (.inr y)} => m.exists_leg_eq_inr l.2
  have hn : ((T.legs (.inr y)).attach.map f).Nodup :=
    (List.nodup_attach.2 (T.legs_nodup _)).map fun l l' h => Subtype.ext
      (m.leg.injective ((hf l).trans ((congrArg Sum.inr h).trans (hf l').symm)))
  simpa [TangleDiagram.numLegs] using hn.length_le_card

variable {k : Type*} [Field k] [CharZero k] {C : Type} [DecidableEq C] {y : C} (hy) {N : ℕ}

/-- The operators `∑ b_n ∂_{w_n}` agree. -/
theorem tangleSpaceEquiv_wheelsLogOperator {x : OpenJacobiSpace k C}
    (hx : tangleSpaceEquiv k (Skeleton.circles 0) C x ∈ TangleSpace.legsLE k _ (.inr y) N) :
    tangleSpaceEquiv k (Skeleton.circles 0) C (wheelsLogOperator k y x) =
      wheelsSum k (y := .inr y) hy N (tangleSpaceEquiv k (Skeleton.circles 0) C x) := by
  have key : TangleSpace.legsLE k _ (.inr y) N ≤ LinearMap.eqLocus
      ((tangleSpaceEquiv k (Skeleton.circles 0) C).toLinearMap ∘ₗ wheelsLogOperator k y ∘ₗ
        (tangleSpaceEquiv k (Skeleton.circles 0) C).symm.toLinearMap) (wheelsSum k hy N) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨D, ⟨m⟩⟩ := exists_matching T
    have hD := m.hasNoClosedComponent
    have h₀ : (tangleSpaceEquiv k (Skeleton.circles 0) C).symm (TangleSpace.of k _ T) =
        JacobiModule.mk D hD :=
      (LinearEquiv.symm_apply_eq _).2 (tangleSpaceEquiv_mk k m hD).symm
    have h₁ : tangleSpaceEquiv k (Skeleton.circles 0) C
        (wheelsLogOperator k y (JacobiModule.mk D hD)) =
          wheelsSum k hy D.numLegs (TangleSpace.of k (kinds (Skeleton.circles 0) C false) T) := by
      rw [wheelsLogOperator, JacobiModule.legwise_mk, LinearMap.sum_apply, map_sum]
      refine (Finset.sum_congr rfl fun n _ => ?_).trans (wheelsSum_apply hy _).symm
      rw [LinearMap.smul_apply, map_smul,
        tangleSpaceEquiv_diagrammaticOperator (matchingWheel n) k y hy,
        tangleSpaceEquiv_mk k m hD, Published2.Links.DufloOperator.modifiedBernoulli_eq]
      rfl
    have h₂ := TangleSpace.of_mem_legsLE k (kinds (Skeleton.circles 0) C false) (.inr y) T le_rfl
    refine ((congrArg (fun z => tangleSpaceEquiv k (Skeleton.circles 0) C
      (wheelsLogOperator k y z)) h₀).trans h₁).trans ?_
    exact (wheelsSum_eq_of_le hy (m.numLegs_le y) h₂).trans (wheelsSum_eq_of_le hy hT h₂).symm
  simpa using key hx

/-- The powers of the operators `∑ b_n ∂_{w_n}` agree, and do not raise the number of legs. -/
theorem tangleSpaceEquiv_wheelsLogOperator_pow {x : OpenJacobiSpace k C}
    (hx : tangleSpaceEquiv k (Skeleton.circles 0) C x ∈ TangleSpace.legsLE k _ (.inr y) N)
    (j : ℕ) :
    tangleSpaceEquiv k (Skeleton.circles 0) C ((wheelsLogOperator k y ^ j) x) =
        (wheelsSum k (y := .inr y) hy N ^ j) (tangleSpaceEquiv k (Skeleton.circles 0) C x) ∧
      tangleSpaceEquiv k (Skeleton.circles 0) C ((wheelsLogOperator k y ^ j) x) ∈
        TangleSpace.legsLE k _ (.inr y) N := by
  induction j with
  | zero => exact ⟨rfl, hx⟩
  | succ j ih =>
    have h := tangleSpaceEquiv_wheelsLogOperator hy ih.2
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih.1, h]
    exact ⟨rfl, wheelsSum_mem_legsLE hy ih.2⟩

/-- **The wheeling maps agree.** -/
theorem tangleSpaceEquiv_wheelingMap (x : OpenJacobiSpace k C) :
    tangleSpaceEquiv k (Skeleton.circles 0) C (Canon.FiniteType.wheelingMap k y x) =
      Jacobi.wheelingMap k (.inr y) hy (tangleSpaceEquiv k (Skeleton.circles 0) C x) := by
  have key : (tangleSpaceEquiv k (Skeleton.circles 0) C).toLinearMap ∘ₗ
      Canon.FiniteType.wheelingMap k y = Jacobi.wheelingMap k (.inr y) hy ∘ₗ
        (tangleSpaceEquiv k (Skeleton.circles 0) C).toLinearMap := by
    refine JacobiModule.linearMap_ext fun D hD => ?_
    have m := matchingToTangle D hD
    have hx : tangleSpaceEquiv k (Skeleton.circles 0) C (JacobiModule.mk D hD) ∈
        TangleSpace.legsLE k _ (.inr y) D.numLegs := by
      rw [tangleSpaceEquiv_mk k m hD]
      exact TangleSpace.of_mem_legsLE k _ _ _ (m.numLegs_le y)
    have h₀ : Canon.FiniteType.wheelingMap k y (JacobiModule.mk D hD) =
        ∑ j ∈ Finset.range (D.numLegs + 1), algebraMap ℚ k (1 / (j.factorial : ℚ)) •
          (wheelsLogOperator k y ^ j) (JacobiModule.mk D hD) := by
      rw [Canon.FiniteType.wheelingMap, JacobiModule.legwise_mk, LinearMap.sum_apply]
      rfl
    have h₁ := wheelingMap_eq_sum_wheelsSum hy hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h₀, h₁, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : algebraMap ℚ k (1 / (j.factorial : ℚ)) = (j.factorial : k)⁻¹ := by simp
    rw [map_smul, (tangleSpaceEquiv_wheelsLogOperator_pow hy hx j).1, hj]
  exact LinearMap.congr_fun key x

variable {S : Type} {κ : S → SiteKind} {e : S ≃ (Skeleton.circles 0).Component ⊕ C}
  (hκ : ∀ s, kinds (Skeleton.circles 0) C false (e s) = κ s)

/-- The wheeling maps agree for any names of the sites. -/
theorem spaceEquiv_wheelingMap {s : S} (hs : e s = .inr y) (h) (x : OpenJacobiSpace k C) :
    spaceEquiv k e hκ (Canon.FiniteType.wheelingMap k y x) =
      Jacobi.wheelingMap k s h (spaceEquiv k e hκ x) := by
  have key : ∀ t h', t = .inr y →
      Jacobi.wheelingMap k t h' (tangleSpaceEquiv k (Skeleton.circles 0) C x) =
        tangleSpaceEquiv k (Skeleton.circles 0) C (Canon.FiniteType.wheelingMap k y x) := by
    rintro _ h' rfl
    exact (tangleSpaceEquiv_wheelingMap h' x).symm
  have h' := (congrArg (fun κ : SiteKind => κ = .asterisk ∨ κ = .circledAsterisk) (hκ s)).mpr h
  refine (TangleSpace.embedSites_bijective k κ _ hκ (isPartialInv_equiv e) e.surjective).1 ?_
  rw [TangleSpace.embedSites_wheelingMap κ _ _ hκ s h h', embedSites_spaceEquiv,
    embedSites_spaceEquiv]
  exact (key _ h' hs).symm

/-- The wheeling map of open diagrams with one colour is the official one. -/
theorem openSpaceEquiv_wheelingMap (x : OpenJacobiSpace k Unit) :
    openSpaceEquiv k (Canon.FiniteType.wheelingMap k () x) =
      Jacobi.wheelingMap k () (.inl rfl) (openSpaceEquiv k x) :=
  spaceEquiv_wheelingMap _ rfl _ x

end Published2.Links.Jacobi
