/-
Homotopy equivalences of disoriented complexes from inverses on entries.
-/
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy

/-!
# Homotopy equivalences from inverses on entries

Let `ρ` and `ψ` be chain maps homotopic to the identities of the source and the target of a chain
map `f`.  Maps `χ` back, not supposed to commute with the differentials, with `χ ≫ f = ψ`,
`ρ ≫ f ≫ χ = ρ` and `χ ≫ ρ = χ` do commute with them and make `f` a homotopy equivalence.

## Main results

* `ClarkMorrisonWalker.exists_homotopyEquiv_of_graded`: for complexes in a preadditive category.
* `ClarkMorrisonWalker.exists_matrix_inverse`: such maps from an inverse on a retract.
* `ClarkMorrisonWalker.exists_homotopyEquiv_of_entries`: for the complexes of diagrams.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Diagram.PD

/-- A chain map with an inverse in each degree up to maps homotopic to the identities is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_of_graded {C : Type*} [Category C] [Preadditive C] {ι : Type*}
    {c : ComplexShape ι} {X Y : HomologicalComplex C c} (f : X ⟶ Y) {ρ : X ⟶ X} {ψ : Y ⟶ Y}
    (hρ : Homotopy ρ (𝟙 X)) (hψ : Homotopy ψ (𝟙 Y)) (χ : ∀ i, Y.X i ⟶ X.X i)
    (h₁ : ∀ i, χ i ≫ f.f i = ψ.f i) (h₂ : ∀ i, ρ.f i ≫ f.f i ≫ χ i = ρ.f i)
    (h₃ : ∀ i, χ i ≫ ρ.f i = χ i) : ∃ e : HomotopyEquiv X Y, e.hom = f := by
  have h₄ : ∀ i, ψ.f i ≫ χ i = χ i := fun i => by
    calc ψ.f i ≫ χ i = (χ i ≫ ρ.f i) ≫ f.f i ≫ χ i := by rw [← h₁, h₃, Category.assoc]
      _ = χ i := by rw [Category.assoc, h₂, h₃]
  let g : Y ⟶ X :=
    { f := χ
      comm' := fun i j _ => by
        calc χ i ≫ X.d i j = χ i ≫ ρ.f i ≫ X.d i j := by rw [← Category.assoc, h₃]
          _ = χ i ≫ X.d i j ≫ ρ.f j ≫ f.f j ≫ χ j := by rw [h₂, ρ.comm]
          _ = (χ i ≫ ρ.f i) ≫ f.f i ≫ Y.d i j ≫ χ j := by
            rw [← Category.assoc (X.d i j), ← ρ.comm, Category.assoc, Category.assoc,
              ← Category.assoc (X.d i j), ← f.comm, Category.assoc]
          _ = ψ.f i ≫ Y.d i j ≫ χ j := by rw [h₃, ← Category.assoc, h₁]
          _ = Y.d i j ≫ χ j := by rw [← Category.assoc, ψ.comm, Category.assoc, h₄] }
  refine ⟨⟨f, g, ?_, (Homotopy.ofEq (by ext i; exact h₁ i)).trans hψ⟩, rfl⟩
  refine ((Homotopy.ofEq (Category.id_comp _).symm).trans (hρ.symm.compRight (f ≫ g))).trans
    ((Homotopy.ofEq (by ext i; exact h₂ i)).trans hρ)

/-- **A matrix of morphisms with an inverse on a retract has one up to the projections**: `ρ` goes
through the inclusion `ι` of the kept objects, and `B` undoes `f` there. -/
theorem exists_matrix_inverse {C : Type*} [Category C] [Preadditive C] {n : ℕ}
    {X Y : Fin n → C} (K : Fin n → Prop) [DecidablePred K] (f : ∀ i j, X i ⟶ Y j)
    (ρ ι : ∀ i j, X i ⟶ X j) (ψ : ∀ i j, Y i ⟶ Y j) (B : ∀ j i, Y j ⟶ X i)
    (hB : ∀ j u, ¬ K u → B j u = 0)
    (hρ : ∀ i k, ρ i k = ∑ u, if K u then ρ i u ≫ ι u k else 0)
    (hιρ : ∀ u k, K u → ∑ t, ι u t ≫ ρ t k = ι u k)
    (hιf : ∀ u k, ∑ t, ι u t ≫ f t k = f u k)
    (hBf : ∀ j k, ∑ u, B j u ≫ f u k = ψ j k)
    (hfB : ∀ u, K u → ∑ j, f u j ≫ B j u = 𝟙 _)
    (hfB' : ∀ u w, K u → w ≠ u → ∑ j, f u j ≫ B j w = 0) :
    ∃ χ : ∀ j i, Y j ⟶ X i, (∀ j k, ∑ i, χ j i ≫ f i k = ψ j k) ∧
      (∀ i k, ∑ t, ρ i t ≫ ∑ j, f t j ≫ χ j k = ρ i k) ∧ ∀ j k, ∑ t, χ j t ≫ ρ t k = χ j k := by
  let χ : ∀ j i, Y j ⟶ X i := fun j i => ∑ u, B j u ≫ ι u i
  refine ⟨χ, fun j k => ?_, fun i k => ?_, fun j k => ?_⟩
  · simp only [χ, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_comm, ← hBf]
    exact Finset.sum_congr rfl fun u _ => by rw [← Preadditive.comp_sum, hιf]
  · have h : ∀ u, K u → ∑ t, ι u t ≫ ∑ j, f t j ≫ χ j k = ι u k := fun u hu => by
      have e : ∑ t, ι u t ≫ ∑ j, f t j ≫ χ j k = ∑ w, (∑ j, f u j ≫ B j w) ≫ ι w k := by
        simp only [χ, Preadditive.comp_sum, Preadditive.sum_comp, ← hιf u, Category.assoc]
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
      rw [e, Finset.sum_eq_single u (fun w _ hw => by rw [hfB' u w hu hw, Limits.zero_comp])
        (by simp), hfB u hu, Category.id_comp]
    rw [hρ i k]
    calc ∑ t, ρ i t ≫ ∑ j, f t j ≫ χ j k
        = ∑ t, ∑ u, if K u then ρ i u ≫ ι u t ≫ ∑ j, f t j ≫ χ j k else 0 :=
          Finset.sum_congr rfl fun t _ => by
            rw [hρ i t, Preadditive.sum_comp]
            exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with hu
        · rw [← Preadditive.comp_sum, h u hu]
        · simp
  · simp only [χ, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : K u
    · rw [← Preadditive.comp_sum, hιρ u k hu]
    · simp [hB j u hu]

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}

/-- **A chain map between the complexes of diagrams is a homotopy equivalence** if its entries have
an inverse up to maps homotopic to the identities. -/
theorem exists_homotopyEquiv_of_entries (f : recordComplex R ω X ⟶ recordComplex R ω Y)
    {ρ : recordComplex R ω X ⟶ recordComplex R ω X} {ψ : recordComplex R ω Y ⟶ recordComplex R ω Y}
    (hρ : Homotopy ρ (𝟙 _)) (hψ : Homotopy ψ (𝟙 _))
    (χ : ∀ b a, stateObject R ω Y b ⟶ stateObject R ω X a)
    (h₁ : ∀ b b', ∑ a, χ b a ≫ chainEntry f a b' = chainEntry ψ b b')
    (h₂ : ∀ a a', ∑ t, chainEntry ρ a t ≫ ∑ b, chainEntry f t b ≫ χ b a' = chainEntry ρ a a')
    (h₃ : ∀ b a, ∑ t, χ b t ≫ chainEntry ρ t a = χ b a) :
    ∃ e : HomotopyEquiv (recordComplex R ω X) (recordComplex R ω Y), e.hom = f := by
  refine exists_homotopyEquiv_of_graded f hρ hψ (fun r s t => χ s.1 t.1) (fun r => ?_) (fun r => ?_)
    fun r => ?_
  · funext s t
    refine (Mat_.comp_apply _ _ _ _).trans
      (Eq.trans ?_ ((h₁ s.1 t.1).trans (chainEntry_eq_f ψ s t)))
    refine Eq.trans (Finset.sum_congr rfl fun u _ => congrArg (_ ≫ ·) (chainEntry_eq_f f u t).symm)
      (sum_layer (P := fun a => X.toCode.1.stateHeight X.toCode.2 a = r)
        (fun a => χ s.1 a ≫ chainEntry f a t.1) fun a ha => ?_)
    exact (congrArg (_ ≫ ·) (chainEntry_eq_zero f fun e => ha (e.symm.trans t.2))).trans
      Limits.comp_zero
  · funext s t
    refine (Mat_.comp_apply _ _ _ _).trans
      (Eq.trans ?_ ((h₂ s.1 t.1).trans (chainEntry_eq_f ρ s t)))
    refine Eq.trans (Finset.sum_congr rfl fun u _ => congrArg₂ (· ≫ ·) (chainEntry_eq_f ρ s u).symm
      ((Mat_.comp_apply _ _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun v _ =>
        congrArg (· ≫ _) (chainEntry_eq_f f u v).symm)
          (sum_layer (P := fun b => Y.toCode.1.stateHeight Y.toCode.2 b = r)
            (fun b => chainEntry f u.1 b ≫ χ b t.1) fun b hb => ?_))))
      (sum_layer (P := fun a => X.toCode.1.stateHeight X.toCode.2 a = r)
        (fun a => chainEntry ρ s.1 a ≫ ∑ b, chainEntry f a b ≫ χ b t.1) fun a ha => ?_)
    · exact (congrArg (· ≫ _) (chainEntry_eq_zero f fun e => hb (e.trans u.2))).trans
        Limits.zero_comp
    · exact (congrArg (· ≫ _) (chainEntry_eq_zero ρ fun e => ha (e.trans s.2))).trans
        Limits.zero_comp
  · funext s t
    refine (Mat_.comp_apply _ _ _ _).trans (Eq.trans ?_ (h₃ s.1 t.1))
    refine Eq.trans (Finset.sum_congr rfl fun u _ => congrArg (_ ≫ ·) (chainEntry_eq_f ρ u t).symm)
      (sum_layer (P := fun a => X.toCode.1.stateHeight X.toCode.2 a = r)
        (fun a => χ s.1 a ≫ chainEntry ρ a t.1) fun a ha => ?_)
    exact (congrArg (_ ≫ ·) (chainEntry_eq_zero ρ fun e => ha (e.symm.trans t.2))).trans
      Limits.comp_zero

end ClarkMorrisonWalker
