import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone

/-!
# Colimit cones and trivial fibrations

A cone over the nerve of a category is a colimit cone over a map `p` if every family of cones with
this one first, given on the rim, extends over any given extension of its image under `p`.  The
inclusion of the first cone into the rim and that of the rim are monomorphisms, so a trivial
fibration lifts such families.

## Main result

* `InfinityCat.NerveCone.isColimitOver_comp_iff_of_rlp`: trivial fibrations keep and reflect colimit
  cones.
-/

universe u

open CategoryTheory SSet

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{0} K]

/-- The cone at the vertex `0` is a part of the rim. -/
instance mono_toRim (r : ℕ) : Mono (toRim (K := K) r) := by
  have : Mono (nerveMap (inclZero K (r + 1)) : nerve (Join K (Fin 1)) ⟶ _) :=
    have := fun d ↦ (mono_iff_injective ((nerveMap (inclZero K (r + 1))).app d)).2
      (nerveMap_app_injective _ (Reflective.mapPair_obj_injective _ _ (fun _ _ e ↦ e)
        fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) _ _) d)
    NatTrans.mono_of_mono_app _
  exact mono_of_mono_fac (Subcomplex.lift_ι _ _ : toRim (K := K) r ≫ (rim K (r + 1)).ι = _)

variable {E X S : SSet.{u}} {φ : E ⟶ X} (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
  (p : X ⟶ S) (F : nerve (Join K (Fin 1)) ⟶ E)

include hφ

/-- **Trivial fibrations keep and reflect colimit cones.** -/
theorem isColimitOver_comp_iff_of_rlp : IsColimitOver (φ ≫ p) F ↔ IsColimitOver p (F ≫ φ) := by
  refine ⟨fun h r f w hfw hf ↦ ?_, fun h r f w hfw hf ↦ ?_⟩
  · have hl := hφ (toRim (K := K) r) (.infer_property _)
    have sq : CommSq F (toRim (K := K) r) φ f := ⟨hf.symm⟩
    obtain ⟨G, hG, hGw⟩ := h r sq.lift w (by rw [sq.fac_right_assoc, hfw]) sq.fac_left
    exact ⟨G ≫ φ, by rw [← Category.assoc, hG, sq.fac_right], by rw [Category.assoc, hGw]⟩
  · obtain ⟨G, hG, hGw⟩ :=
      h r (f ≫ φ) w (by rw [Category.assoc, hfw]) (by rw [← hf, Category.assoc])
    have hl := hφ (rim K (r + 1)).ι (.infer_property _)
    have sq : CommSq f (rim K (r + 1)).ι φ G := ⟨hG.symm⟩
    exact ⟨sq.lift, sq.fac_left, by rw [← hGw, ← Category.assoc, sq.fac_right]⟩

end InfinityCat.NerveCone
