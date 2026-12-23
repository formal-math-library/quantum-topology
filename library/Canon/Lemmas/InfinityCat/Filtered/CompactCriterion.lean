import Canon.Lemmas.InfinityCat.Filtered.SolvableTotals
import Canon.Lemmas.InfinityCat.CompactObjects.PathModel

/-!
# Compactness from solvable lifting problems

Over a filtered base let `z` be a left fibration on a cylinder whose end `1` is the product of a
Kan complex `L` and the base.  If every boundary of a simplex in the paths ending in `L` is filled
after transport along the base, the end `0` is the whole up to weak equivalence.  Applied to the
arrows out of an object into the legs of a cocone, this is a criterion for the object to be
compact: every sphere of arrows to the values of a filtered diagram which bounds in the arrows to
the colimit bounds after transport along the diagram.

## Main results

* `SSet.Eventual.isWeakEquivalence_start_of_solvable`: the criterion for left fibrations.
* `InfinityCat.isCardinalCompact_of_solvable`: the criterion for compact objects.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet.Eventual

variable {S L K Z : SSet.{u}} {z : Z ⟶ (S ⊗ K) ⊗ Δ[1]} {g : L ⟶ S} {e : L ⊗ K ⟶ Z}

/-- If the problems on boundaries of simplices in the paths with end in the Kan complex `L` are
solvable, the end `0` is weakly equivalent to the whole. -/
theorem isWeakEquivalence_start_of_solvable [KanComplex L] (hz : leftFibrations z)
    (sq : IsPullback e (g ▷ K) z ι₁)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hsolv : ∀ (d : ℕ) (σ : Δ[d] ⟶ L) (k : K _⦋0⦌) (u : (∂Δ[d] : SSet.{u}) ⟶ pathSpace z),
      u ≫ pathEnd z sq = lift (∂Δ[d].ι ≫ σ) (const k) → Solvable (pathEnd z sq) ∂Δ[d].ι σ k u) :
    HigherCat.IsWeakEquivalence (pullback.fst z (ι₀ : S ⊗ K ⟶ _)) := by
  have hend := isWeakEquivalence_of_solvable (leftFibrations_pathEnd sq hz) hK hsolv
  obtain ⟨k, -⟩ := hK (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (Subcomplex.isInitialBot.to K)
  have hfst : HigherCat.IsWeakEquivalence (fst L K) := by
    have hKc : HigherCat.IsWeakEquivalence (toUnit K) := by
      have h := CobordismProgram.isWeakEquivalence_of_sSet
        (isContractible_of_finite_nullhomotopic hK)
      rw [toUnit_unique (toUnit K) (stdSimplex.isTerminalObj₀.from K ≫ toUnit _)]
      exact h.comp isWeakEquivalence_toUnit_point
    let c : Δ[0] ⟶ K := const k
    have : Mono c := mono_of_mono_fac (show c ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hc : HigherCat.IsWeakEquivalence c := hKc.of_comp_right (by
      rw [toUnit_unique (c ≫ toUnit K) (toUnit _)]
      exact isWeakEquivalence_toUnit_point)
    have hs : HigherCat.IsWeakEquivalence (L ◁ c) := .of_anodyneExtensions
      ((TangleGeneral.anodyneExtensions_of_isWeakEquivalence hc).whiskerLeft L)
    refine hs.of_comp_left ?_
    rw [whiskerLeft_fst]
    exact CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦ ⟨fun {a b} sq' ↦ ⟨⟨
      { l := lift b (stdSimplex.isTerminalObj₀.from _)
        fac_left := CartesianMonoidalCategory.hom_ext _ _
          (by rw [Category.assoc, lift_fst]; exact sq'.w.symm)
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
        fac_right := lift_fst _ _ }⟩⟩⟩
  obtain ⟨r, her, H, hH₀, hH₁⟩ := exists_retraction_end hz sq
  have he : HigherCat.IsWeakEquivalence e := by
    refine HigherCat.isWeakEquivalence_of_homotopyInverse e r (by rw [her]) ?_
    refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (RelativeMorphism.Homotopy.mk H hH₀ hH₁ ?_)).symm
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim
  have h₁ : HigherCat.IsWeakEquivalence (pathEnd z sq ≫ e) := (hfst.of_comp_right hend).comp he
  have h₀ : HigherCat.IsWeakEquivalence
      (ι₀ ≫ pathEval (z := z) (𝟙 (pathSpace z)) : pathSpace z ⟶ Z) := by
    have h := pathEnd_comp sq (𝟙 (pathSpace z))
    rw [Category.id_comp] at h
    refine (h ▸ h₁).of_homotopyClass_eq (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (RelativeMorphism.Homotopy.mk (pathEval (z := z) (𝟙 _)) rfl rfl ?_)).symm
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim
  refine (CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦ rlp_pathStart hz i ‹_›).of_comp_left ?_
  have h := pathStart_fst (z := z) (𝟙 (pathSpace z))
  rw [Category.id_comp] at h
  rwa [h]

end SSet.Eventual

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {κ : Cardinal.{w}}

/-- An object is compact if, for every colimit cocone on a small filtered diagram, every boundary
of a simplex of arrows out of it to the values, with a filler among the arrows to the colimit, is
filled after transport along the diagram. -/
theorem isCardinalCompact_of_solvable {a : C _⦋0⦌} (hκ : Cardinal.aleph0 ≤ κ)
    (hsolv : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      SSet.IsCardinalFiltered.{w} κ K → ∀ (p : K ⟶ C) (c : (coconeSpace p) _⦋0⦌),
        SSet.IsColimitCocone c → ∀ (d : ℕ) (σ : Δ[d] ⟶ apexArrows a (coconeApex c)) (k : K _⦋0⦌)
          (u : (∂Δ[d] : SSet.{u}) ⟶ Eventual.pathSpace (legProj a (coconeCylinder c))),
          u ≫ Eventual.pathEnd (legProj a (coconeCylinder c))
              (isPullback_apexIncl a (ι₁_coconeCylinder c)) = lift (∂Δ[d].ι ≫ σ) (const k) →
            Eventual.Solvable (Eventual.pathEnd (legProj a (coconeCylinder c))
              (isPullback_apexIncl a (ι₁_coconeCylinder c))) ∂Δ[d].ι σ k u) :
    SSet.IsCardinalCompact.{w} κ a := by
  intro K hKs p c hK hc
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have hL : leftFibrations (apexProj a (coconeApex c)) := leftFibrations_comma_const_snd a _
  have := hL.fibration_of_kanComplex
  have : KanComplex (apexArrows a (coconeApex c)) :=
    (isFibrant_iff_of_isTerminal (apexProj a (coconeApex c)) stdSimplex.isTerminalObj₀).2
      inferInstance
  have hw := Eventual.isWeakEquivalence_start_of_solvable (leftFibrations_comma_const_snd a _)
    (isPullback_apexIncl a (ι₁_coconeCylinder c)) (hK.exists_homotopy_const hκ)
    (hsolv K hKs hK p c hc)
  have key : ∀ (h : K ⊗ Δ[1] ⟶ C), ι₀ ≫ h = p → ∀ c : (coconeSpace p) _⦋0⦌,
      coconeCylinder c = h → HigherCat.IsWeakEquivalence (pullback.fst (legProj a h) ι₀) →
        SSet.IsWeakEquivalence (pullback.fst (comma.toProd (const (X := (Δ[0] : SSet.{u})) a)
          (coconeHomotopy c))
          ((Δ[0] : SSet.{u}) ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) := by
    rintro h rfl c hc hw
    exact (isWeakEquivalence_legArrows_iff a h c hc).2 hw
  exact key _ (ι₀_coconeCylinder c) c rfl hw

end InfinityCat
