/-
Summands of the third tensor power that come from two different summands of the square.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.Grothendieck.ClassIso
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Pullback

/-!
# Two summands of a square with a common neighbour

* `TubaWenzl.exists_simple_hook`: if `V ⊗ V` is the unit and two objects whose products with `V`
  share a simple object `W`, and contains no simple object twice, then two different simple summands
  of `V ⊗ V`, none of them the unit, have the summand `W` in their products with `V`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe w v u

namespace TubaWenzl

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Abelian D]
  [Linear k D] [MonoidalCategory D] [IsTensor k D] [IsSemisimple D]

include k in
/-- **Two summands with a common neighbour.** -/
theorem exists_simple_hook {V Y Z W : D} (e : V ⊗ V ≅ 𝟙_ D ⊞ (Y ⊞ Z))
    (hY : Nontrivial (W ⟶ Y ⊗ V)) (hZ : Nontrivial (W ⟶ Z ⊗ V))
    (hone : ∀ T : D, Simple T → finrank k (T ⟶ V ⊗ V) ≤ 1) :
    ∃ Y' Z' : D, Simple Y' ∧ Simple Z' ∧ IsEmpty (Y' ≅ Z') ∧ IsEmpty (Y' ≅ 𝟙_ D) ∧
      IsEmpty (Z' ≅ 𝟙_ D) ∧ Nontrivial (Y' ⟶ V ⊗ V) ∧ Nontrivial (Z' ⟶ V ⊗ V) ∧
      Nontrivial (W ⟶ Y' ⊗ V) ∧ Nontrivial (W ⟶ Z' ⊗ V) := by
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB k
  have hfin : ∀ X Y : D, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hsum (T : D) : finrank k (T ⟶ V ⊗ V) =
      finrank k (T ⟶ 𝟙_ D) + (finrank k (T ⟶ Y) + finrank k (T ⟶ Z)) := by
    obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom k T
    have hadd (S T : D) : (GrothendieckRing.mk (S ⊞ T) : GrothendieckRing D) =
        GrothendieckRing.mk S + GrothendieckRing.mk T :=
      AdditiveOnShortExact.map_biprod _ (fun _ hS => GrothendieckRing.mk_shortExact hS) S T
    have h := congrArg m (GrothendieckRing.mk_eq_of_iso e)
    rw [hadd, hadd, map_add, map_add, hm, hm, hm, hm] at h
    exact_mod_cast h
  have hpos {S T : D} (h : Nontrivial (S ⟶ T)) : 1 ≤ finrank k (S ⟶ T) :=
    Module.finrank_pos
  obtain ⟨Y', sY, h1, h2⟩ := exists_simple_of_hom_obj k (tensorRight V) hY
  obtain ⟨Z', sZ, h3, h4⟩ := exists_simple_of_hom_obj k (tensorRight V) hZ
  have hiso {S T : D} (i : S ≅ T) (R : D) : finrank k (S ⟶ R) = finrank k (T ⟶ R) :=
    (Linear.homCongr k i (Iso.refl R)).finrank_eq
  have hid (S : D) [Simple S] : Nontrivial (S ⟶ S) := ⟨𝟙 S, 0, id_nonzero S⟩
  have := simple_unit k (C := D)
  have hY1 := hsum Y' ▸ hone Y' sY
  have hZ1 := hsum Z' ▸ hone Z' sZ
  refine ⟨Y', Z', sY, sZ, ⟨fun i => ?_⟩, ⟨fun i => ?_⟩, ⟨fun i => ?_⟩, ?_, ?_, h2, h4⟩
  · have := hiso i Z
    have := hpos h1
    have := hpos h3
    omega
  · have := hiso i (𝟙_ D)
    have := hpos h1
    have := hpos (hid (𝟙_ D))
    omega
  · have := hiso i (𝟙_ D)
    have := hpos h3
    have := hpos (hid (𝟙_ D))
    omega
  · exact Module.nontrivial_of_finrank_pos (R := k) (by rw [hsum]; have := hpos h1; omega)
  · exact Module.nontrivial_of_finrank_pos (R := k) (by rw [hsum]; have := hpos h3; omega)

end TubaWenzl
