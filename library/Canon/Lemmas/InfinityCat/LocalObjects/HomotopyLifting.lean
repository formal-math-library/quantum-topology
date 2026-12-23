import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Homotopy lifting from the end `1`

A map `π : R ⟶ C` lifts homotopies from the end `1` if every homotopy in `C` whose lift is given
on a simplicial subset, together with a lift of its end `1`, has a lift extending both.  The fat
slice `C // z ⟶ C` of a quasicategory over an object has this property (it is a right fibration),
and so has every base change of such a map.  The lifts of a diagram `p : W ⟶ C` to `C // z` are
the cocones under `p` with vertex `z`.

## Main definitions and results

* `InfinityCat.LiftsHomotopiesFromOne`: the property.
* `InfinityCat.LiftsHomotopiesFromOne.altSliceOver_forget`: the fat slice over an object.
* `InfinityCat.LiftsHomotopiesFromOne.of_isPullback`: base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {R C R' C' : SSet.{u}}

/-- A map `π` lifts homotopies from the end `1` if a homotopy in the base, a lift of it on a
simplicial subset and a lift of its end `1` that agree extend to a lift of the homotopy. -/
def LiftsHomotopiesFromOne (π : R ⟶ C) : Prop :=
  ∀ ⦃B : SSet.{u}⦄ (A : B.Subcomplex) (H : B ⊗ Δ[1] ⟶ C) (g : (A : SSet.{u}) ⊗ Δ[1] ⟶ R)
    (f : B ⟶ R), g ≫ π = A.ι ▷ Δ[1] ≫ H → f ≫ π = ι₁ ≫ H → ι₁ ≫ g = A.ι ≫ f →
      ∃ L : B ⊗ Δ[1] ⟶ R, A.ι ▷ Δ[1] ≫ L = g ∧ ι₁ ≫ L = f ∧ L ≫ π = H

/-- A base change of a map that lifts homotopies from the end `1` does so too. -/
theorem LiftsHomotopiesFromOne.of_isPullback {π : R ⟶ C} {π' : R' ⟶ C'} {G : C' ⟶ C}
    {G' : R' ⟶ R} (sq : IsPullback G' π' π G) (h : LiftsHomotopiesFromOne π) :
    LiftsHomotopiesFromOne π' := by
  intro B A H g f hg hf hgf
  obtain ⟨L, hLg, hLf, hL⟩ := h A (H ≫ G) (g ≫ G') (f ≫ G')
    (by rw [Category.assoc, sq.w, reassoc_of% hg])
    (by rw [Category.assoc, sq.w, reassoc_of% hf])
    (by rw [reassoc_of% hgf])
  refine ⟨sq.lift L H hL, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hLg]
  · rw [Category.assoc, sq.lift_snd, hg]
  · rw [Category.assoc, sq.lift_fst, hLf]
  · rw [Category.assoc, sq.lift_snd, hf]

/-- The fat slice of a quasicategory over an object lifts homotopies from the end `1`. -/
theorem LiftsHomotopiesFromOne.altSliceOver_forget [Quasicategory C] (z : C _⦋0⦌) :
    LiftsHomotopiesFromOne (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) := by
  intro B A H g f hg hf hgf
  let cg : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := g ▷ Δ[1] ≫ altSliceOver.cocone z
  let cf : B ⊗ Δ[1] ⟶ C := f ▷ Δ[1] ≫ altSliceOver.cocone z
  have cg₀ : ι₀ ≫ cg = A.ι ▷ Δ[1] ≫ H := by
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hg]
  have cg₁ : ι₁ ≫ cg = SSet.const z := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have cf₀ : ι₀ ≫ cf = ι₁ ≫ H := by
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hf]
  have cf₁ : ι₁ ≫ cf = SSet.const z := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have hgf' : (ι₁ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ cg = A.ι ▷ Δ[1] ≫ cf := by
    simp only [cg, cf, ← comp_whiskerRight_assoc, hgf]
  -- the homotopy on the rim of the cylinder of cocones
  let G : Δ[1] ⊗ ((A : SSet.{u}) ⊗ Δ[1]) ⟶ C :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫ cg
  obtain ⟨k, hk₀, hk₁, hkA⟩ := exists_homotopyOnEnds A G
    (CartesianMonoidalCategory.lift (snd Δ[1] B) (fst Δ[1] B) ≫ H) (SSet.const z)
    (fun d s a => congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (a, s)) cg₀)
    (fun d s a => congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (a, s)) cg₁)
  obtain ⟨l, hl, hl₁⟩ := HomInitial.exists_extension_one (cylinderRim A)
    (mem_cylinderRim_zero A) k cf (by
      ext d ⟨⟨b, t⟩, hy⟩
      change k.app d (endSimplex d 1, ⟨(b, t), hy⟩) = cf.app d (b, t)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
      · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
        dsimp only at hi
        subst hi
        fin_cases i
        · exact (hk₀ d _ b).trans (congrArg (fun φ : B ⟶ C => φ.app d b) cf₀).symm
        · exact (hk₁ d _ b).trans (congrArg (fun φ : B ⟶ C => φ.app d b) cf₁).symm
      · exact (hkA d _ ⟨b, h⟩ t).trans
          (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (⟨b, h⟩, t)) hgf'))
    (fun n b _ hbA => by
      refine ⟨z, ?_⟩
      have h1 := (ends_of_not_mem_cylinderRim hbA).2.1
      have key : (B ⊗ Δ[1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b =
          (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b.1, endSimplex _ 1) :=
        Prod.ext rfl (stdSimplex.ext _ _ fun j => h1)
      have hz : (SSet.const z : Δ[1] ⊗ B ⟶ C).app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
            B.σ 0 (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b.1)) = C.σ 0 z :=
        congrArg (fun φ => C.map φ z) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
      refine Eq.trans ?_ ((hk₁ (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
        (B.σ 0 (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b.1))).trans hz)
      refine congrArg (k.app (op ⦋1⦌)) (Prod.ext rfl (Subtype.ext ?_))
      change (B ⊗ Δ[1] : SSet.{u}).map _ ((B ⊗ Δ[1] : SSet.{u}).map _ b) = _
      rw [key]
      exact Prod.ext (congrArg (fun φ => B.map φ _) (congrArg Quiver.Hom.op
        (Subsingleton.elim _ _))) (stdSimplex.ext _ _ fun _ => rfl))
  -- the cylinder of cocones as a lift
  let E : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _)
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ l
  have hlk : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (y : (cylinderRim A : SSet.{u}).obj d),
      l.app d (s, y.1) = k.app d (s, y) := fun d s y =>
    congrArg (fun φ : Δ[1] ⊗ (cylinderRim A : SSet.{u}) ⟶ C => φ.app d (s, y)) hl
  have hE₀ : ι₀ ≫ E = H := by
    ext d ⟨b, s⟩
    exact (hlk d s ⟨(b, endSimplex d 0), end_mem_cylinderRim A d b 0⟩).trans (hk₀ d s b)
  have hE₁ : ι₁ ≫ E = SSet.const z := by
    ext d ⟨b, s⟩
    exact (hlk d s ⟨(b, endSimplex d 1), end_mem_cylinderRim A d b 1⟩).trans (hk₁ d s b)
  let E' : ((B ⊗ Δ[1]) ⊗ Δ[0]) ⊗ Δ[1] ⟶ C := fst _ _ ▷ Δ[1] ≫ E
  let L : B ⊗ Δ[1] ⟶ altSliceOver (SSet.yonedaEquiv.symm z) := altSliceOver.lift E' H
    (by rw [ι₀_comp_assoc, hE₀])
    (by
      rw [ι₁_comp_assoc, hE₁, comp_const, yonedaEquiv_symm_zero, comp_const])
  have hL : L ▷ Δ[1] ≫ altSliceOver.cocone z = E := by
    have h := (altSliceOver.whiskerRight_comp_cocone L).trans (altSliceOver.lift_eval _ _ _ _)
    have : Epi (fst (B ⊗ Δ[1]) Δ[0] ▷ (Δ[1] : SSet.{u})) :=
      (SplitEpi.mk (CartesianMonoidalCategory.lift (𝟙 (B ⊗ Δ[1] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from _) ▷ Δ[1])
        (by rw [← comp_whiskerRight, lift_fst, id_whiskerRight])).epi
    exact (cancel_epi _).1 h
  refine ⟨L, altSliceOver.hom_ext_cocone ?_, altSliceOver.hom_ext_cocone ?_,
    altSliceOver.lift_forget _ _ _ _⟩
  · rw [comp_whiskerRight_assoc, hL]
    ext d ⟨⟨a, s⟩, t⟩
    exact (hlk d s ⟨(a.1, t), mem_cylinderRim A a.2 t⟩).trans (hkA d s a t)
  · rw [comp_whiskerRight_assoc, hL]
    ext d ⟨b, t⟩
    exact congrArg (fun φ : B ⊗ Δ[1] ⟶ C => φ.app d (b, t)) hl₁

end InfinityCat
