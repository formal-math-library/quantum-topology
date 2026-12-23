import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Colimits of constant diagrams at an initial object

In a quasicategory an initial object is a colimit of the constant diagram at it, of any shape:
the slice under that diagram projects to the quasicategory by a trivial fibration.

## Main results

* `InfinityCat.trivialFibrations_forget_const`: that trivial fibration.
* `InfinityCat.isColimitCocone_of_eq_const_isHomInitial`: a cocone with initial apex on the
  constant diagram at that apex is a colimit cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}} [Quasicategory X] {x : X _⦋0⦌}

/-- The slice under a constant diagram at an initial object projects to the quasicategory by a
trivial fibration. -/
theorem trivialFibrations_forget_const (hx : IsHomInitial X x) (K : SSet.{u}) :
    trivialFibrations (altSlice.forget (const x : K ⟶ X)) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {s w} sq => ?_⟩
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq s
  have hv : v = i ≫ w := by rw [← sq.w, altSlice.lift_forget']
  let G' : (Δ[0] ⊗ (K ⊗ A)) ⊗ Δ[1] ⟶ X := (snd Δ[0] (K ⊗ A) ▷ Δ[1]) ≫ G
  let s' : K ⊗ A ⟶ altSlice (const x : (Δ[0] : SSet.{u}) ⟶ X) :=
    altSlice.lift G' (snd K A ≫ v)
      (by rw [ι₀_comp_assoc, hG₀, comp_const, comp_const, comp_const])
      (by rw [ι₁_comp_assoc, hG₁])
  have hw : s' ≫ altSlice.forget _ = (K ◁ i) ≫ (snd K B ≫ w) := by
    rw [altSlice.lift_forget', whiskerLeft_snd_assoc, hv]
  have : Mono (K ◁ i) := ⟨fun a b h => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simpa using h =≫ fst K B
    · rw [← cancel_mono i]
      simpa using h =≫ snd K B⟩
  have := HomInitial.trivialFibrations_forget hx (K ◁ i)
    (MorphismProperty.monomorphisms.infer_property _)
  have sq' : CommSq s' (K ◁ i) (altSlice.forget _) (snd K B ≫ w) := ⟨hw⟩
  obtain ⟨L, hL₁, hL₂⟩ : ∃ L, (K ◁ i) ≫ L = s' ∧
      L ≫ altSlice.forget _ = snd K B ≫ w := ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  obtain ⟨H, vH, hH₀, hH₁, rfl⟩ := altSlice.exists_lift_eq L
  rw [altSlice.lift_forget'] at hL₂
  rw [altSlice.comp_lift] at hL₁
  obtain ⟨hH, -⟩ := altSlice.eq_of_lift_eq hL₁
  let e : K ⊗ B ⟶ Δ[0] ⊗ (K ⊗ B) := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  refine ⟨⟨⟨altSlice.lift ((e ▷ Δ[1]) ≫ H) w ?_ ?_, ?_, ?_⟩⟩⟩
  · rw [ι₀_comp_assoc, hH₀, comp_const, comp_const, comp_const]
  · rw [ι₁_comp_assoc, hH₁, hL₂, lift_snd_assoc, Category.id_comp]
  · rw [altSlice.comp_lift]
    congr 1
    · have e1 : (K ◁ i) ≫ e =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (K ⊗ A)) ≫ (Δ[0] ◁ (K ◁ i)) := by
        refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
        simp [e]
      rw [← comp_whiskerRight_assoc, e1, comp_whiskerRight_assoc, hH, ← comp_whiskerRight_assoc,
        lift_snd, id_whiskerRight, Category.id_comp]
    · exact hv.symm
  · rw [altSlice.lift_forget']

/-- A cocone on the constant diagram at an initial object, with that object as apex, is a
colimit cocone. -/
theorem isColimitCocone_of_eq_const_isHomInitial (hx : IsHomInitial X x) {K : SSet.{u}}
    {p : K ⟶ X} (hp : p = const x) (c : (coconeSpace p) _⦋0⦌) (hc : coconeApex c = x) :
    SSet.IsColimitCocone c := by
  subst hp
  refine IsColimitCocone.sset ?_
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (ι₀_coconeCylinder c)
    (ι₁_coconeCylinder c),
    ← isStronglyInitial_app_iff_of_trivialFibration (trivialFibrations_forget_const hx K)]
  have : (altSlice.forget (const x : K ⟶ X)).app (op ⦋0⦌)
      (altSlice.coconeVertexOf (coconeCylinder c) (coconeApex c)
        (ι₀_coconeCylinder c) (ι₁_coconeCylinder c)) = coconeApex c := SSet.yonedaEquiv_const _
  rw [this, hc]
  exact isStronglyInitial_of_isHomInitial hx

end InfinityCat
