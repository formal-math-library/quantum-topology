import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Homotopy invariance of extension problems

Whether a map into a Kan complex extends along a monomorphism depends only on its homotopy
class. So when one Kan complex is a retract up to homotopy of another, and in particular when
the two are weakly equivalent, the second has fillers for all the boundaries of simplices of a
dimension as soon as the first has.

## Main results

* `HigherCat.exists_comp_eq_of_homotopyClass_eq`
* `HigherCat.IsWeakEquivalence.exists_comp_eq_iff`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {A B K L : SSet.{u}} (j : A ⟶ B) [Mono j]

/-- The homotopy extension property: an extension at one end of a homotopy gives one at the
other end. -/
theorem exists_comp_eq_of_cylinder [SSet.KanComplex L] (H : A ⊗ Δ[1] ⟶ L) (i i' : Fin 2)
    (b : B ⟶ L)
    (hb : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = j ≫ b) :
    ∃ b' : B ⟶ L,
      j ≫ b' = lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) ≫ H := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j (Λ[1, i].ι)
  have w : j ▷ (Λ[1, i] : SSet.{u}) ≫ fst B _ ≫ b = A ◁ Λ[1, i].ι ≫ H := by
    rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, Category.assoc, hb,
      whiskerRight_fst_assoc]
  let top : sq.pt ⟶ L := sq.isPushout.desc (fst B _ ≫ b) H w
  obtain ⟨G, hG⟩ := exists_extension_of_anodyneExtensions
    (SSet.anodyneExtensions_pushoutObjObjι sq (SSet.anodyneExtensions.horn_ι i)) top
  refine ⟨lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) ≫ G, ?_⟩
  have e : j ≫ lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) =
      lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) ≫ j ▷ Δ[1] := by
    ext : 1 <;> simp [SSet.comp_const]
  have hr : j ▷ Δ[1] ≫ G = H := by
    have h := congrArg (sq.inr ≫ ·) hG
    simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
    exact h.trans (sq.isPushout.inr_desc _ _ _)
  rw [← Category.assoc, e, Category.assoc, hr]

/-- Whether a map into a Kan complex extends depends only on its homotopy class. -/
theorem exists_comp_eq_of_homotopyClass_eq [SSet.KanComplex L] {a a' : A ⟶ L}
    (h : HomotopyClass.mk a = HomotopyClass.mk a') :
    (∃ b, j ≫ b = a) ↔ ∃ b, j ≫ b = a' := by
  have h' := HomotopyClass.mk_eq_mk_iff.1 h
  clear h
  induction h' with
  | rel x y H =>
    obtain ⟨H⟩ := H
    have e₀ : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H.h = x :=
      H.h₀
    have e₁ : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H.h = y :=
      H.h₁
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨b', hb'⟩ := exists_comp_eq_of_cylinder j H.h 0 1 b (e₀.trans hb.symm)
      exact ⟨b', hb'.trans e₁⟩
    · rintro ⟨b, hb⟩
      obtain ⟨b', hb'⟩ := exists_comp_eq_of_cylinder j H.h 1 0 b (e₁.trans hb.symm)
      exact ⟨b', hb'.trans e₀⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A retract up to homotopy of a Kan complex has the extensions that it has. -/
theorem exists_comp_eq_of_homotopyRetract [SSet.KanComplex L] {f : K ⟶ L} {g : L ⟶ K}
    (hgf : HomotopyClass.mk (g ≫ f) = HomotopyClass.mk (𝟙 L))
    (hK : ∀ a : A ⟶ K, ∃ b, j ≫ b = a) (a : A ⟶ L) : ∃ b, j ≫ b = a := by
  obtain ⟨b, hb⟩ := hK (a ≫ g)
  refine (exists_comp_eq_of_homotopyClass_eq j (L := L) (a := (a ≫ g) ≫ f) ?_).1
    ⟨b ≫ f, by rw [← Category.assoc, hb]⟩
  rw [Category.assoc]
  exact (HomotopyClass.mk_comp_congr_right a hgf).trans (by rw [Category.comp_id])

/-- Weakly equivalent Kan complexes have the same extension properties. -/
theorem IsWeakEquivalence.exists_comp_eq_iff [SSet.KanComplex K] [SSet.KanComplex L]
    {f : K ⟶ L} (hf : IsWeakEquivalence f) :
    (∀ a : A ⟶ K, ∃ b, j ≫ b = a) ↔ ∀ a : A ⟶ L, ∃ b, j ≫ b = a := by
  obtain ⟨g, hfg, hgf⟩ := hf.exists_homotopyInverse
  exact ⟨exists_comp_eq_of_homotopyRetract j hgf, exists_comp_eq_of_homotopyRetract j hfg⟩

end HigherCat
