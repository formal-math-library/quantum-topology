import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.PointedLifts

/-!
# Lifts of homotopies along a left fibration with a prescribed square at a vertex

Two lifts of a transformation of maps to the base whose starts are joined over the base are joined
by a cylinder over it, with prescribed square at a vertex when the homotopy of the starts has its
first side there.

## Main results

* `LanglandsSpectral.exists_cylinder_of_starts`
* `LanglandsSpectral.exists_cylinder_of_starts_at`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {P Y B : SSet.{u}} {q : Y ⟶ B} (base : P ⊗ Δ[1] ⟶ B) (H H' E : P ⊗ Δ[1] ⟶ Y)

/-- **A cylinder between lifts with starts joined over the base.** -/
theorem exists_cylinder_of_starts (hq : leftFibrations q) (hH : H ≫ q = base) (hH' : H' ≫ q = base)
    (hE : E ≫ q = fst _ _ ≫ ι₀ ≫ base) (hE₀ : ι₀ ≫ E = ι₀ ≫ H) (hE₁ : ι₁ ≫ E = ι₀ ≫ H') :
    ∃ C : (P ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y, C ≫ q = fst _ _ ≫ base ∧ ι₀ ≫ C = H ∧ ι₁ ≫ C = H' ∧
      ι₀ ▷ Δ[1] ≫ C = E := by
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hj : P ◁ j = fst P _ ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [j])
  obtain ⟨G, hG₀, hG₁, hGA, -, hGq⟩ := altSlice.exists_cylinder_lift hq (⊥ : P.Subcomplex) j
    (leftAnodyne_vertexZero 1) (fst _ _ ≫ base) H H' (fst P _ ▷ Δ[1] ≫ E)
    (((⊥ : P.Subcomplex).ι ▷ Δ[1]) ▷ Δ[1] ≫ fst _ _ ≫ H) (by rw [hH, ι₀_fst_assoc])
    (by rw [hH', ι₁_fst_assoc])
    (by rw [ι₀_comp_assoc, hE₀, hj, Category.assoc])
    (by rw [ι₁_comp_assoc, hE₁, hj, Category.assoc])
    (by simp only [Category.assoc, hE, whiskerRight_fst_assoc, hj])
    (by ext d ⟨⟨b, hb⟩, z⟩; exact absurd hb (by simp))
    (by ext d ⟨⟨b, hb⟩, z⟩; exact absurd hb (by simp))
    (by ext d ⟨⟨⟨b, hb⟩, z⟩, s⟩; exact absurd hb (by simp))
    (by ext d ⟨⟨⟨b, hb⟩, z⟩, s⟩; exact absurd hb (by simp))
  refine ⟨G, hGq, hG₀, hG₁, ?_⟩
  have e : ι₀ ▷ (Δ[1] : SSet.{u}) =
      (lift (𝟙 P) (SSet.stdSimplex.isTerminalObj₀.from P)) ▷ Δ[1] ≫ (P ◁ j) ▷ Δ[1] := by
    rw [← comp_whiskerRight, lift_whiskerLeft]
    exact congrArg (· ▷ (Δ[1] : SSet.{u})) (CartesianMonoidalCategory.hom_ext _ _
      (by simp [SSet.ι₀]) (by simp [SSet.ι₀, j, SSet.comp_const]))
  rw [e, Category.assoc, hGA, ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight,
    Category.id_comp]

/-- **The cylinder with a prescribed square at a vertex.** -/
theorem exists_cylinder_of_starts_at (hq : leftFibrations q) (hH : H ≫ q = base)
    (hH' : H' ≫ q = base) (hE : E ≫ q = fst _ _ ≫ ι₀ ≫ base) (hE₀ : ι₀ ≫ E = ι₀ ≫ H)
    (hE₁ : ι₁ ≫ E = ι₀ ≫ H') (x : P _⦋0⦌) (Q : Δ[1] ⊗ Δ[1] ⟶ Y)
    (hQ : Q ≫ q = fst _ _ ≫ lift (SSet.const x) (𝟙 _) ≫ base)
    (hQ₀ : ι₀ ≫ Q = lift (SSet.const x) (𝟙 _) ≫ H)
    (hQ₁ : ι₁ ≫ Q = lift (SSet.const x) (𝟙 _) ≫ H')
    (hQE : lift (SSet.const x) (𝟙 _) ≫ E =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Q) :
    ∃ C : (P ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y, C ≫ q = fst _ _ ≫ base ∧ ι₀ ≫ C = H ∧ ι₁ ≫ C = H' ∧
      ι₀ ▷ Δ[1] ≫ C = E ∧ lift (SSet.const x) (𝟙 _) ▷ Δ[1] ≫ C = Q := by
  let R := Subcomplex.range (SSet.const x : (Δ[0] : SSet.{u}) ⟶ P)
  have hx₀ : x ∈ R.obj (op ⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0, SSet.const_app_vertex x _⟩
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hj : P ◁ j = fst P _ ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [j])
  have hR : R.ι ▷ (Δ[1] : SSet.{u}) = snd _ _ ≫ lift (SSet.const x) (𝟙 _) := by
    simpa using range_const_whiskerRight x (𝟙 (P ⊗ (Δ[1] : SSet.{u})))
  obtain ⟨G, hG₀, hG₁, hGA, hGR, hGq⟩ := altSlice.exists_cylinder_lift hq R j
    (leftAnodyne_vertexZero 1) (fst _ _ ≫ base) H H' (fst P _ ▷ Δ[1] ≫ E)
    ((snd _ _) ▷ Δ[1] ≫ Q) (by rw [hH, ι₀_fst_assoc]) (by rw [hH', ι₁_fst_assoc])
    (by rw [ι₀_comp_assoc, hE₀, hj, Category.assoc])
    (by rw [ι₁_comp_assoc, hE₁, hj, Category.assoc])
    (by simp only [Category.assoc, hE, whiskerRight_fst_assoc, hj])
    (by rw [ι₀_comp_assoc, hQ₀, range_const_whiskerRight])
    (by rw [ι₁_comp_assoc, hQ₁, range_const_whiskerRight])
    (by rw [Category.assoc, hQ, whiskerRight_fst_assoc, whiskerRight_fst_assoc, hR, Category.assoc])
    (by
      ext d ⟨⟨b, z⟩, s⟩
      refine (congrArg (fun y : P.obj d => E.app d (y, s))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (range_const_ι x) d) b)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hQE d) s)
  refine ⟨G, hGq, hG₀, hG₁, ?_, ?_⟩
  · have e : ι₀ ▷ (Δ[1] : SSet.{u}) =
        (lift (𝟙 P) (SSet.stdSimplex.isTerminalObj₀.from P)) ▷ Δ[1] ≫ (P ◁ j) ▷ Δ[1] := by
      rw [← comp_whiskerRight, lift_whiskerLeft]
      exact congrArg (· ▷ (Δ[1] : SSet.{u})) (CartesianMonoidalCategory.hom_ext _ _
        (by simp [SSet.ι₀]) (by simp [SSet.ι₀, j, SSet.comp_const]))
    rw [e, Category.assoc, hGA, ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight,
      Category.id_comp]
  · have e := congrArg (lift (SSet.const (⟨x, hx₀⟩ : (R : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ▷ Δ[1] ≫ ·) hGR
    simp only [← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp, R] at e
    refine Eq.trans ?_ e
    refine congrArg (fun m : (Δ[1] : SSet.{u}) ⟶ P ⊗ Δ[1] => m ▷ (Δ[1] : SSet.{u}) ≫ G) ?_
    ext n z <;> rfl

end LanglandsSpectral

end
