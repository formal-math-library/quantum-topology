import Canon.Lemmas.InfinityCat.Proofs.GenerationDetects

/-!
# Detection of invertible edges through adjunctions

The slice under `x` over the image of an edge under a map `q` and the comma object of `x` and `q`
over the edge have the same lifting properties.  For an adjunction `F ⊣ G` the latter are those of
the slice under `F x`, so mapping spaces out of `F x` see an edge `e` as mapping spaces out of `x`
see `G e`.

## Main results

* `InfinityCat.SolvesBoxes.of_comma_const`: from the comma object to the slice.
* `InfinityCat.Adjunction.solvesBoxes_map`: from the slice under `F x` to the slice under `x`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open HomInitial (endMap)

/-- Extension of sections of the comma object of a vertex and a map over an edge gives it for the
slice under the vertex over the image of the edge. -/
theorem SolvesBoxes.of_comma_const {C D : SSet.{u}} (x : C _⦋0⦌) (q : D ⟶ C) {e : Δ[1] ⟶ D}
    (h : SolvesBoxes (comma.toProd (SSet.const (X := (Δ[0] : SSet.{u})) x) q ≫ snd _ _) e) :
    SolvesBoxes (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (e ≫ q) := by
  intro B A a b ha hb hab
  obtain ⟨Ga, va, a₀, a₁, rfl⟩ := altSlice.exists_lift_eq a
  obtain ⟨Gb, vb, b₀, b₁, rfl⟩ := altSlice.exists_lift_eq b
  rw [altSlice.lift_forget'] at ha hb
  subst ha hb
  rw [altSlice.comp_lift, altSlice.comp_lift] at hab
  obtain ⟨habG, -⟩ := altSlice.eq_of_lift_eq hab
  let pr : ∀ W : SSet.{u}, W ⟶ (Δ[0] : SSet.{u}) ⊗ W :=
    fun W => CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W)
  have hpr : ∀ {W W' : SSet.{u}} (j : W' ⟶ W), j ≫ pr W = pr W' ≫ (Δ[0] : SSet.{u}) ◁ j :=
    fun j => CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [pr])
  have hinv : ∀ W : SSet.{u}, snd (Δ[0] : SSet.{u}) W ≫ pr W = 𝟙 _ := fun W =>
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [pr])
  obtain ⟨a', ha'c, ha'e⟩ := exists_commaCylinder_eq
    (p := SSet.const (X := (Δ[0] : SSet.{u})) x) (q := q)
    (pr _ ≫ (Δ[0] : SSet.{u}) ◁ (fst _ _ ≫ e)) ((pr _ ▷ Δ[1]) ≫ Ga)
    (by rw [ι₀_comp_assoc, a₀, comp_const, comp_const, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, a₁]; simp [pr])
  obtain ⟨b', hb'c, hb'e⟩ := exists_commaCylinder_eq
    (p := SSet.const (X := (Δ[0] : SSet.{u})) x) (q := q)
    (pr _ ≫ (Δ[0] : SSet.{u}) ◁ (endMap 1 B ≫ fst _ _ ≫ e)) ((pr _ ▷ Δ[1]) ≫ Gb)
    (by rw [ι₀_comp_assoc, b₀, comp_const, comp_const, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, b₁]; simp [pr])
  obtain ⟨l, hla, hlb, hl⟩ := h A a' b' (by rw [reassoc_of% ha'e]; simp [pr])
    (by rw [reassoc_of% hb'e]; simp [pr]) (by
      refine comma_hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
      · rw [commaCylinder_comp, commaCylinder_comp, ha'c, hb'c, ← comp_whiskerRight_assoc, hpr,
          comp_whiskerRight_assoc, habG, ← comp_whiskerRight_assoc, ← hpr, comp_whiskerRight_assoc]
      · simp only [Category.assoc, reassoc_of% ha'e, reassoc_of% hb'e]
        simp [pr, HomInitial.endMap])
  refine ⟨altSlice.lift ((snd _ _ ▷ Δ[1]) ≫ commaCylinder l) (fst _ _ ≫ e ≫ q) ?_ ?_, ?_, ?_,
    altSlice.lift_forget' _ _ _ _⟩
  · rw [ι₀_comp_assoc, ι₀_commaCylinder, comp_const, comp_const, comp_const, comp_const,
      comp_const]
  · rw [ι₁_comp_assoc, ι₁_commaCylinder, ← reassoc_of% hl]
  · rw [altSlice.comp_lift]
    congr 1
    rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc, ← commaCylinder_comp,
      hla, ha'c, ← comp_whiskerRight_assoc, hinv, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  · rw [altSlice.comp_lift]
    congr 1
    rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc, ← commaCylinder_comp,
      hlb, hb'c, ← comp_whiskerRight_assoc, hinv, MonoidalCategory.id_whiskerRight,
      Category.id_comp]

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] Adjunction.quasicategory_obj

/-- Along an adjunction, extension of sections of the slice under a value `F x` over an edge gives
it for the slice under `x` over the image of the edge. -/
theorem Adjunction.solvesBoxes_map (adj : InfinityCat.Adjunction F G) (x : C.obj _⦋0⦌)
    {e : Δ[1] ⟶ D.obj}
    (he : SolvesBoxes (altSlice.forget
      (SSet.const (F.hom.app _ x) : (Δ[0] : SSet.{u}) ⟶ D.obj)) e) :
    SolvesBoxes (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C.obj)) (e ≫ G.hom) := by
  obtain ⟨Φ, Ψ, H, H', hΦ, hΨ, -, H₀, H₁, hH⟩ := adj.exists_comma_equivalence x
  refine SolvesBoxes.of_comma_const x G.hom ?_
  exact SolvesBoxes.of_retract (leftFibrations_comma_const_snd _ _) Ψ Φ H'
    (by rw [reassoc_of% hΨ]) (by rw [reassoc_of% hΦ]) H₀ H₁ (by rw [reassoc_of% hH])
    (SolvesBoxes.comma_const _ _ (by rwa [Category.comp_id]))

end InfinityCat
