import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.ModuleCategory.TransportArrows
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# CoCartesian edges over a cylinder and their sources

For a coCartesian fibration `P : E ⟶ K × Δ¹` the coCartesian edges over the edges `{k} × Δ¹` are
determined by their sources, in families and up to equivalence.

## Main results

* `InfinityCat.transportArrows.exists_start_section`
* `InfinityCat.transportArrows.areNaturallyEquivalentOver_of_start`
* `InfinityCat.transportArrows.exists_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat.transportArrows

variable {K E F A : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]}

/-- The edges `{k} × Δ¹` start in the first end. -/
theorem cylinderArrows_arrowEnd_zero : cylinderArrows K ≫ arrowEnd (K ⊗ Δ[1]) 0 = ι₀ :=
  cylinderArrows_arrowEnd K 0

/-- The sources lie over the first end. -/
theorem start_comp : coCartesianArrowsOver.start P (cylinderArrows K) ≫ P = proj P ≫ ι₀ := by
  rw [coCartesianArrowsOver.start_comp, cylinderArrows_arrowEnd_zero]

/-- The coCartesian edges over `{k} × Δ¹` form a trivial fibration over their sources. -/
theorem trivialFibrations_start (hP : IsCoCartesianFibration P) {a : F ⟶ E} {p : F ⟶ K}
    (sq : IsPullback a p P ι₀) : trivialFibrations (sq.lift _ _ start_comp) := by
  intro A L i hi
  have : Mono i := hi
  refine ⟨fun {τ b} w => ?_⟩
  obtain ⟨σ, h₁, h₂, h₃⟩ := coCartesianArrowsOver.exists_extension hP i τ (b ≫ p) (b ≫ a)
    (by rw [← w.w_assoc, sq.lift_snd])
    (by rw [Category.assoc, Category.assoc, cylinderArrows_arrowEnd_zero, sq.w])
    (by rw [← w.w_assoc, sq.lift_fst])
  exact ⟨⟨σ, h₁, sq.hom_ext (by rw [Category.assoc, sq.lift_fst, h₃])
    (by rw [Category.assoc, sq.lift_snd, h₂])⟩⟩

/-- A map that gives the sources is the one to the part over the first end. -/
theorem eq_lift_of_start {a : F ⟶ E} {p : F ⟶ K} (sq : IsPullback a p P ι₀)
    {s : transportArrows P ⟶ F} (hs : s ≫ a = coCartesianArrowsOver.start _ _) :
    s = sq.lift _ _ start_comp := by
  refine sq.hom_ext (hs.trans (sq.lift_fst _ _ _).symm) ?_
  have h : (s ≫ p) ≫ ι₀ = proj P ≫ ι₀ := by
    rw [Category.assoc, ← sq.w, ← Category.assoc, hs, start_comp]
  rw [sq.lift_snd]
  simpa only [Category.assoc, ι₀_fst, Category.comp_id] using congrArg (· ≫ fst K Δ[1]) h

/-- The sources have a section, which is an inverse over the base. -/
theorem exists_start_section (hP : IsCoCartesianFibration P) {a : F ⟶ E} {p : F ⟶ K}
    (sq : IsPullback a p P ι₀) :
    ∃ σ : F ⟶ transportArrows P, σ ≫ proj P = p ∧ σ ≫ sq.lift _ _ start_comp = 𝟙 F ∧
      AreNaturallyEquivalentOver (proj P) (𝟙 _) (sq.lift _ _ start_comp ≫ σ) := by
  have ht := trivialFibrations_start hP sq
  have hσ := trivialFibrationSection_comp ht
  have hs : sq.lift _ _ start_comp ≫ p = proj P := sq.lift_snd _ _ _
  have := (coCartesianArrowsOver.isCoCartesianFibration_proj (g := cylinderArrows K) hP).1
  refine ⟨trivialFibrationSection ht, ?_, hσ, ?_⟩
  · exact (congrArg (_ ≫ ·) hs.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ p) hσ).trans (Category.id_comp p)))
  · obtain ⟨H, h₀, h₁, hH, hi⟩ := exists_invertibleTransformation_of_comp_eq ht (f := 𝟙 _)
      (g := sq.lift _ _ start_comp ≫ trivialFibrationSection ht)
      (by rw [Category.assoc, hσ, Category.id_comp, Category.comp_id])
    refine areNaturallyEquivalentOver_of_transformation H h₀ h₁ ?_ hi
    rw [← hs, ← Category.assoc, hH, Category.id_comp, Category.id_comp, Category.assoc]

/-- **Families of coCartesian edges with equivalent sources are equivalent.** -/
theorem areNaturallyEquivalentOver_of_start (hP : IsCoCartesianFibration P)
    {v w : A ⟶ transportArrows P} (hvw : w ≫ proj P = v ≫ proj P)
    (h : AreNaturallyEquivalentOver P (v ≫ coCartesianArrowsOver.start _ _)
      (w ≫ coCartesianArrowsOver.start _ _)) : AreNaturallyEquivalentOver (proj P) v w := by
  have sq := IsPullback.of_hasPullback P (ι₀ : K ⟶ _)
  let s : transportArrows P ⟶ pullback P (ι₀ : K ⟶ _) := sq.lift _ _ start_comp
  have hs : s ≫ pullback.fst _ _ = coCartesianArrowsOver.start _ _ := sq.lift_fst _ _ _
  have hsp : s ≫ pullback.snd _ _ = proj P := sq.lift_snd _ _ _
  have hT := coCartesianArrowsOver.isCoCartesianFibration_proj (g := cylinderArrows K) hP
  have := hT.1
  obtain ⟨σ, hσp, -, hσ⟩ := exists_start_section hP sq
  have h₁ : AreNaturallyEquivalentOver (pullback.snd _ _) (v ≫ s) (w ≫ s) :=
    h.baseChangeOver sq hP (i := 𝟙 _) (by rw [Category.assoc, hs, Category.id_comp])
      (by rw [Category.assoc, hs, Category.id_comp])
      (by rw [Category.assoc, Category.assoc, hsp, hvw])
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right σ hσp h₁
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left v hσ
  have h₄ := CatTransfer.areNaturallyEquivalentOver_comp_left w hσ
  simp only [Category.assoc, Category.comp_id] at h₂ h₃ h₄
  exact CatTransfer.areNaturallyEquivalentOver_trans hT h₃
    (CatTransfer.areNaturallyEquivalentOver_trans hT h₂
      (CatTransfer.areNaturallyEquivalentOver_symm hT h₄))

/-- A homotopy that consists of coCartesian edges over `{k} × Δ¹` is a family of them. -/
theorem exists_lift {τ : A ⟶ K} {κ : A ⊗ Δ[1] ⟶ E} (hκ : κ ≫ P = τ ▷ Δ[1])
    (hc : ∀ x : A _⦋0⦌, IsCoCartesianEdge P (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ κ))) :
    ∃ v : A ⟶ transportArrows P, v ≫ proj P = τ ∧
      v ≫ coCartesianArrowsOver.start _ _ = ι₀ ≫ κ ∧
        v ≫ coCartesianArrowsOver.finish _ _ = ι₁ ≫ κ := by
  have hβ : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ (β_ Δ[1] A).hom =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨v, hv, hva⟩ := coCartesianArrowsOver.exists_lift (p := P) (g := cylinderArrows K) τ
    ((β_ Δ[1] A).hom ≫ κ) (by
      rw [Category.assoc, hκ, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      exact (BraidedCategory.braiding_naturality_right Δ[1] τ).symm) (fun x => by
      rw [← Category.assoc, lift_braiding_hom]
      exact hc x)
  refine ⟨v, hv, ?_, ?_⟩
  · rw [coCartesianArrowsOver.start, ← Category.assoc, hva, curry_arrowEnd, reassoc_of% hβ 0]
    rfl
  · rw [coCartesianArrowsOver.finish, ← Category.assoc, hva, curry_arrowEnd, reassoc_of% hβ 1]
    rfl

end InfinityCat.transportArrows
