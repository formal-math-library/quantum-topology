/-
Base change of right anodyne maps and proper maps of simplicial sets.
-/
import Canon.AlgebraicTopology.Quasicategory.ProperSmooth
import Canon.Bridge.Proofs.FactorizationHomology.Finality.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase

/-!
# Proper maps and base change of right anodyne maps

The proofs ask of a map `ω : W ⟶ T` of simplicial sets that base change along it carries right
anodyne maps over `T` to right anodyne maps over `W`.  The official notion is that of a proper map:
the pullbacks of final maps along the base changes of `ω` are final.  The two properties agree for
all maps of simplicial sets.

## Main result

* `Published2.Links.Quasicategory.preservesRightAnodyne_iff_properMorphisms`
-/

universe u

open CategoryTheory Limits Simplicial
open CartesianMonoidalCategory (fst)
open SSet (rightAnodyne)
open SSet.baseChange (PreservesRightAnodyne)

namespace Published2.Links.Quasicategory

variable {W T : SSet.{u}} {ω : W ⟶ T}

/-- The pullbacks of right anodyne maps along the base changes of a map that preserves right anodyne
maps are right anodyne. -/
theorem rightAnodyne_of_isPullback (h : PreservesRightAnodyne ω) {A B A' B' : SSet.{u}}
    {i : A ⟶ B} {i' : A' ⟶ B'} {a : A' ⟶ A} {b : B' ⟶ B} {x : B' ⟶ W} {y : B ⟶ T}
    (sq : IsPullback x b ω y) (sq' : IsPullback i' a b i) (hi : rightAnodyne i) :
    rightAnodyne i' := by
  have s := SSet.baseChange.isPullback ω y
  have t : IsPullback (SSet.baseChange.map ω i rfl) _ _ i :=
    IsPullback.of_right (SSet.baseChange.isPullback ω (i ≫ y)) rfl s
  let e := sq.isoIsPullback _ _ s
  have t' : IsPullback (i' ≫ e.hom) a ((SSet.baseChange.complex ω y).ι ≫ fst _ _) i :=
    IsPullback.of_iso sq' (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp [e]) (by simp)
  exact (MorphismProperty.arrow_mk_iso_iff SSet.rightFibrations_o.llp
    (Arrow.isoMk (t'.isoIsPullback _ _ t) e (t'.isoIsPullback_hom_fst _ _ t))).2
      (h i (i ≫ y) y rfl hi)

/-- Base change along a map of simplicial sets preserves right anodyne maps exactly when the map is
proper. -/
theorem preservesRightAnodyne_iff_properMorphisms :
    PreservesRightAnodyne ω ↔ SSet.properMorphisms ω := by
  have e : rightAnodyne.{u} = SSet.rightHornInclusions.rlp.llp := by
    rw [rightAnodyne, ← SSet.rightHornInclusions_rlp]
    congr 2
    ext A B f
    simp only [SSet.rightHornInclusions_o, SSet.rightHornInclusions, MorphismProperty.iSup_iff]
    refine exists_congr fun n => ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi.ne'
      exact .mk k
    · rintro ⟨k⟩
      exact .mk (ι := {j : Fin (n + 2) // 0 < j}) ⟨k.succ, Fin.succ_pos k⟩
  constructor
  · rintro h A' B' A'' B'' u p' w u' p'' v sq₁ sq₂ ⟨C, i, q, hi, hq, rfl⟩
    have s := IsPullback.of_hasPullback p' q
    have w' : u' ≫ p' = (p'' ≫ i) ≫ q := by simpa using sq₂.w
    have t : IsPullback (s.lift u' (p'' ≫ i) w') p'' (pullback.snd p' q) i :=
      IsPullback.of_right (by simpa using sq₂) (by simp) s
    exact ⟨_, _, _, e ▸ rightAnodyne_of_isPullback h (s.paste_horiz sq₁) t (e ▸ hi),
      MorphismProperty.of_isPullback s.flip hq, s.lift_fst _ _ w'⟩
  · rintro h A B i _ π rfl hi
    have s := SSet.baseChange.isPullback ω π
    have t : IsPullback (SSet.baseChange.map ω i rfl) _ _ i :=
      IsPullback.of_right (SSet.baseChange.isPullback ω (i ≫ π)) rfl s
    obtain ⟨C, j, q, hj, hq, hjq⟩ := h _ _ _ _ _ _ s t ⟨B, i, 𝟙 B, e ▸ hi,
      fun _ _ _ _ => inferInstance, Category.comp_id i⟩
    have : Mono i := SSet.rightAnodyne_le_monomorphisms _ hi
    have : Mono (SSet.baseChange.map ω i (π := i ≫ π) rfl) := t.mono_fst_of_mono
    rw [← SSet.rlp_monomorphisms] at hq
    have := hq _ this
    rw [e]
    exact MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty hjq) hj

end Published2.Links.Quasicategory
