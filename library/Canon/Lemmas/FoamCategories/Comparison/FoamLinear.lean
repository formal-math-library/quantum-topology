/-
Taking foams to a shifted identity is linear.
-/
import Canon.Lemmas.FoamCategories.Comparison.FoamSide

/-!
# Linearity of the foam functor

* `FoamCat.IsFoamation.map₂_smul`: a foamation takes multiples to multiples, entry by entry.
* `FoamCat.toBullet_map_eq_smul`: so does passing to `nFoam•`.
* `FoamCat.IsFoamation.foamsTo_map_smul`: the foam functor is linear.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- A foamation takes multiples to multiples, entry by entry. -/
theorem IsFoamation.map₂_smul {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (h : IsFoamation n Φ) {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k) (η ψ : F ⟶ G)
    (hψ : ∀ p q, (ψ p q).1 = r • (η p q).1) (p : (Φ.map F).ι) (q : (Φ.map G).ι) :
    (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 := by
  have hl := h.map₂_linear (r - 1) η η ψ
    (fun p q => (hψ p q).trans (by rw [sub_smul, one_smul, sub_add_cancel])) p q
  rwa [sub_smul, one_smul, sub_add_cancel] at hl

/-- Passing to more relations takes multiples to multiples. -/
theorem coarsenFoam_smul {v v' : Bool}
    (h : ∀ o x y, variantRel k n v o x y ⊆ variantRel k n v' o x y) {a b : FoamTwoCategory k n v}
    {f g : a ⟶ b} (r : k) (η : f ⟶ g) : coarsenFoam h (r • η) = r • coarsenFoam h η :=
  map_smul (coarsenClass h _ _ _) r η

/-- A functor applied to the entries of matrices takes entrywise multiples to multiples. -/
theorem functorExtension₂_mapMat_map_eq_smul {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive]
    {P Q : Idempotents.Karoubi (Mat_ C)} (r : k) (f g : P ⟶ Q)
    (h : ∀ p q, F.map (g.f p q) = r • F.map (f.f p q)) :
    letI := Mat_.entrywiseLinear (C := D) (k := k)
    letI : Linear k (Idempotents.Karoubi (Mat_ D)) := Idempotents.Karoubi.linear k
    ((Idempotents.functorExtension₂ _ _).obj F.mapMat_).map g =
      r • ((Idempotents.functorExtension₂ _ _).obj F.mapMat_).map f :=
  Idempotents.Karoubi.hom_ext _ _ (funext fun p => funext fun q => h p q)

/-- The class of an entry.  (The kernel is slow on the equation read from left to right.) -/
theorem bulletShifted_map_val {a : FormalSums (Shifted (NFoamDiagrams k n))} {f g : a.as ⟶ a.as}
    (η : f ⟶ g) : bulletFoam η.1 = ((bulletShifted a a).map η).1 :=
  rfl

/-- A morphism of sums of webs with `r` times the entries of another has `r` times its class. -/
theorem toBullet_map_eq_smul {a : NFoam k n} {P Q : Idempotents.Karoubi (a ⟶ a)} (r : k)
    (f g : P ⟶ Q) (hfg : ∀ p q, (g.f p q).1 = r • (f.f p q).1) :
    letI := bulletLinear a
    (toBullet a a).map g = r • (toBullet a a).map f :=
  letI := Shifted.homLinear (k := k) (B := NFoamBulletDiagrams k n) smul_mem_bulletDegree
    (FormalSums.as (bulletObj a)) (FormalSums.as (bulletObj a))
  functorExtension₂_mapMat_map_eq_smul (bulletShifted a a) r f g fun p q =>
    Subtype.ext ((bulletShifted_map_val (g.f p q)).symm.trans
      (((congrArg bulletFoam (hfg p q)).trans (coarsenFoam_smul _ r _)).trans
        (congrArg (r • ·) (bulletShifted_map_val (f.f p q)))))

/-- The foam functor is linear. -/
theorem IsFoamation.foamsTo_map_smul {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (h : IsFoamation n Φ) (lam : Fin m → ℤ) (j : ℤ)
    (X Z : killedWeight (k := k) n lam ⟶ killedWeight n lam) (r : k) (f : X ⟶ Z) :
    (h.foamsTo lam j).map (r • f).op = r • (h.foamsTo lam j).map f.op := by
  let _ := bulletLinear (Φ.obj (glWeight k lam))
  let _ : Linear k (Idempotents.Karoubi
      (bulletObj (completedObj Φ lam).as ⟶ bulletObj (completedObj Φ lam).as)) :=
    bulletLinear (Φ.obj (glWeight k lam))
  obtain ⟨X⟩ := X
  obtain ⟨Z⟩ := Z
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
  refine Eq.trans (congrArg (fun z => z ≫ φ) ?_) (Linear.smul_comp _ _ _ r
    ((toBullet _ _).map ((h.killedLift lam lam).map ((toKilled (k := k) n lam lam).map g))) φ)
  exact toBullet_map_eq_smul r _ _ fun p q => h.map₂_smul r g.f _ (fun _ _ => rfl) p q

end FoamCat

end
