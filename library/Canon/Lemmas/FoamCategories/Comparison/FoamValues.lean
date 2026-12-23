/-
The values of the foam functor on shifts of the identity.
-/
import Canon.Lemmas.FoamCategories.Comparison.FoamSide

/-!
# Foams from a shifted identity

When the foams on the identity web of a bounded weight are scalars, the foams from `1{t}` to
`q^j 1` are the scalars for `t = -j` and zero otherwise.

* `FoamCat.IsFoamation.subsingleton_foamsTo_unit`: nothing at the other shifts.
* `FoamCat.IsFoamation.nonempty_foamsTo_unit`: the scalars at `t = -j`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- The maps to an object with scalar endomorphisms from an isomorphic one are the scalars. -/
theorem nonempty_hom_of_scalar_end {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {X Y : C} (e : X ≅ Y) (hne : 𝟙 Y ≠ 0) (hsc : ∀ φ : Y ⟶ Y, ∃ c : k, φ = c • 𝟙 Y) :
    Nonempty (k ≃ₗ[k] (X ⟶ Y)) := by
  refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ e.hom)
    ⟨fun a b hab => ?_, fun φ => ?_⟩⟩
  · simp only [LinearMap.toSpanSingleton_apply] at hab
    have h0 : (a - b) • 𝟙 Y = 0 := by
      rw [← e.inv_hom_id, ← Linear.comp_smul, sub_smul, hab, sub_self, Limits.comp_zero]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hne)
  · obtain ⟨c, hc⟩ := hsc (e.inv ≫ φ)
    refine ⟨c, ?_⟩
    simp only [LinearMap.toSpanSingleton_apply]
    rw [← Category.comp_id e.hom, ← Linear.comp_smul, ← hc, Iso.hom_inv_id_assoc]

/-- The image in `nFoam•` of a shifted identity is a shifted identity web. -/
theorem IsFoamation.nonempty_bullet_killedUnit (h : IsFoamation n Φ) {lam : Fin m → ℤ}
    (hb : IsBounded n lam) (t : ℤ) :
    Nonempty ((toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).obj
        ((h.killedLift lam lam).obj (killedWord (k := k) n [] lam lam rfl t)) ≅
      (toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).obj
        (qIdentity (Φ.obj (glWeight k lam)) (-t))) := by
  obtain ⟨e⟩ := h.nonempty_completedFunctor_shiftedUnit hb t
  exact ⟨(toBullet _ _).mapIso e⟩

/-- There are no foams from another shift of the identity to `q^j 1`. -/
theorem IsFoamation.subsingleton_foamsTo_unit (h : IsFoamation n Φ) {lam : Fin m → ℤ}
    (hb : IsBounded n lam) (hs : HasScalarEnd k n (eraseZeros (labels lam))) (j t : ℤ)
    (ht : t ≠ -j) :
    Subsingleton ((h.foamsTo lam j).obj
      (Opposite.op (killedWord (k := k) n [] lam lam rfl t))) := by
  let _ := bulletLinear (Φ.obj (glWeight k lam))
  obtain ⟨e⟩ := h.nonempty_bullet_killedUnit hb t
  have key : ∀ φ : (toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).obj
      ((h.killedLift lam lam).obj (killedWord (k := k) n [] lam lam rfl t)) ⟶
        (toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).obj
          (qIdentity (Φ.obj (glWeight k lam)) j), φ = 0 := fun φ => by
    rw [← Category.id_comp φ, ← e.hom_inv_id, Category.assoc,
      hs.qIdentity_hom_eq_zero (h.eraseObject_label_obj hb) (fun he => ht (by omega))
        (e.inv ≫ φ), Limits.comp_zero]
  exact ⟨fun x y => ((key x).trans (key y).symm :)⟩

/-- The foams from the identity shifted by `-j` to `q^j 1` are the scalars. -/
theorem IsFoamation.nonempty_foamsTo_unit (h : IsFoamation n Φ) {lam : Fin m → ℤ}
    (hb : IsBounded n lam) (hs : HasScalarEnd k n (eraseZeros (labels lam))) (j : ℤ) :
    Nonempty (k ≃ₗ[k] (h.foamsTo lam j).obj
      (Opposite.op (killedWord (k := k) n [] lam lam rfl (-j)))) := by
  let _ := bulletLinear (Φ.obj (glWeight k lam))
  obtain ⟨e⟩ := h.nonempty_bullet_killedUnit hb (-j)
  let T := toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))
  let e' : T.obj ((h.killedLift lam lam).obj (killedWord (k := k) n [] lam lam rfl (-j))) ≅
      T.obj (qIdentity (Φ.obj (glWeight k lam)) j) :=
    e ≪≫ eqToIso (by rw [neg_neg])
  exact nonempty_hom_of_scalar_end e'
    (hs.id_qIdentity_ne_zero (a := Φ.obj (glWeight k lam)) (h.eraseObject_label_obj hb) j)
    (hs.exists_smul_qIdentity (a := Φ.obj (glWeight k lam)) (h.eraseObject_label_obj hb) j)

end FoamCat

end
