import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor

/-!
# Units under a right adjoint

Let `F` be a monoidal functor, as a functor of categories of operators, with right adjoint `G`.  A
unit is the end of a universal arrow from the empty tuple.  If every map of images into the image of
the unit comes from a map into the unit, and an endomorphism of the unit with trivial image is
trivial, then `G` sends units to units.

## Main results

* `FurtherNotions.isUniversalArrow_map_rightAdjoint`
-/

universe w v v' u u'

open CategoryTheory InfinityCat InfinityCat.Operators

namespace FurtherNotions

/-- An endomorphism of `{*, 1}` that is the second factor of an isomorphism is one. -/
theorem isIso_of_isIso_comp {X Y Z : FinPtd.{w}} (hX : X = FinPtd.of 1) (hY : Y = FinPtd.of 1)
    (hZ : Z = FinPtd.of 1) (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso (f ≫ g)] : IsIso g := by
  subst hX hY hZ
  have hg : g = 𝟙 (FinPtd.of.{w} 1) := funext fun i => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i (0 : Fin 1)
    rcases h : g (0 : Fin 1) with _ | j
    · exfalso
      have h₀ := congrFun (IsIso.hom_inv_id (f ≫ g)) (0 : Fin 1)
      change ((f (0 : Fin 1)).bind g).bind _ = some (0 : Fin 1) at h₀
      rcases hf : f (0 : Fin 1) with _ | i
      · rw [hf] at h₀
        exact nomatch h₀
      · obtain rfl := Subsingleton.elim (α := Fin 1) i (0 : Fin 1)
        rw [hf] at h₀
        change (g (0 : Fin 1)).bind _ = _ at h₀
        rw [h] at h₀
        exact nomatch h₀
    · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  exact hg ▸ inferInstance

variable {E : Type u} [Category.{v} E] {E' : Type u'} [Category.{v'} E'] {P : E ⥤ FinPtd.{w}}
  {P' : E' ⥤ FinPtd.{w}}

/-- Every object has exactly one map to an empty tuple. -/
theorem existsUnique_hom_empty (hP : IsOperatorCategory P) {a : E} (ha : P.obj a = FinPtd.of 0)
    (b : E) : ∃ h : b ⟶ a, ∀ g : b ⟶ a, g = h := by
  let x : Fin 0 → E := fun i => i.elim0
  let π : ∀ i, a ⟶ x i := fun i => i.elim0
  have hπ : IsOperatorTuple P π := fun i => i.elim0
  obtain ⟨h, -, -⟩ := hP.existsUnique_components π ha hπ b (fun _ => none) (fun i => i.elim0)
    fun i => i.elim0
  exact ⟨h, fun g => hπ.hom_ext hP ha fun i => i.elim0⟩

/-- Maps between empty tuples are invertible. -/
theorem isIso_of_empty (hP : IsOperatorCategory P) {a b : E} (ha : P.obj a = FinPtd.of 0)
    (hb : P.obj b = FinPtd.of 0) (f : a ⟶ b) : IsIso f := by
  obtain ⟨g, -⟩ := existsUnique_hom_empty hP ha b
  obtain ⟨_, h₁⟩ := existsUnique_hom_empty hP ha a
  obtain ⟨_, h₂⟩ := existsUnique_hom_empty hP hb b
  exact ⟨g, (h₁ _).trans (h₁ _).symm, (h₂ _).trans (h₂ _).symm⟩

/-- Pointed maps out of the empty set are equal. -/
theorem eq_of_source_zero {X Y : FinPtd.{w}} (hX : X = FinPtd.of 0) (f g : X ⟶ Y) : f = g := by
  subst hX
  exact funext fun i => (show Fin 0 from i).elim0

/-- **A right adjoint sends units to units** if the maps into the unit are those of the images. -/
theorem isUniversalArrow_map_rightAdjoint (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P')
    (F : OperatorMap P P') {G : E' ⥤ E} (a : F.functor ⊣ G) {w s : E} {e : w ⟶ s}
    (he : IsUniversalArrow P e) (hw : P.obj w = FinPtd.of 0) (hs : P.obj s = FinPtd.of 1)
    {o₀ o₁ : E'} {u : o₀ ⟶ o₁} (hu : IsUniversalArrow P' u) (h₀ : P'.obj o₀ = FinPtd.of 0)
    (h₁ : P'.obj o₁ = FinPtd.of 1) (hG₀ : P.obj (G.obj o₀) = FinPtd.of 0)
    (hG₁ : P.obj (G.obj o₁) = FinPtd.of 1)
    (full : ∀ g : F.functor.obj (G.obj o₁) ⟶ F.functor.obj s, IsIso (P'.map g) →
      ∃ r, F.functor.map r = g)
    (faithful : ∀ h : s ⟶ s, F.functor.map h = 𝟙 _ → h = 𝟙 s) : IsUniversalArrow P (G.map u) := by
  have hF (x : E) : P'.obj (F.functor.obj x) = P.obj x := Functor.congr_obj F.over_eq x
  have hFe := F.preservesUniversal e he
  obtain ⟨θ, -⟩ := existsUnique_hom_empty hP hG₀ w
  have hθ := isIso_of_empty hP hw hG₀ θ
  obtain ⟨θ', hθ'⟩ := existsUnique_hom_empty hP' h₀ (F.functor.obj w)
  have hi := isIso_of_empty hP' ((hF w).trans hw) h₀ θ'
  have hu' := (isUniversalArrow_of_isIso (P := P') θ').comp hu
  -- the image of the one unit is the other
  obtain ⟨ψ, ⟨hψ, hψe⟩, -⟩ := hFe o₁ (θ' ≫ u) (eqToHom (((hF s).trans hs).trans h₁.symm))
    (eq_of_source_zero ((hF w).trans hw) _ _)
  obtain ⟨χ, ⟨hχ, hχe⟩, -⟩ := hu' (F.functor.obj s) (F.functor.map e)
    (eqToHom (h₁.trans ((hF s).trans hs).symm)) (eq_of_source_zero ((hF w).trans hw) _ _)
  have hψi : IsIso ψ := ⟨χ,
    hFe.hom_ext (by rw [P'.map_comp, hψ, hχ, eqToHom_trans, eqToHom_refl, P'.map_id])
      (by rw [reassoc_of% hψe, ← Category.assoc, hχe, Category.comp_id]),
    hu'.hom_ext (by rw [P'.map_comp, hψ, hχ, eqToHom_trans, eqToHom_refl, P'.map_id])
      (by rw [← Category.assoc, hχe, hψe, Category.comp_id])⟩
  let v : s ⟶ G.obj o₁ := a.homEquiv _ _ ψ
  have hv : e ≫ v = θ ≫ G.map u := by
    rw [← a.homEquiv_naturality_left, hψe, ← hθ' ((a.homEquiv _ _).symm θ),
      a.homEquiv_naturality_right, Equiv.apply_symm_apply]
  have hvψ : F.functor.map v ≫ a.counit.app o₁ = ψ :=
    (a.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)
  -- it is an isomorphism
  have hε : IsIso (P'.map (a.counit.app o₁)) := by
    have : IsIso (P'.map (F.functor.map v) ≫ P'.map (a.counit.app o₁)) := by
      rw [← P'.map_comp, hvψ]
      infer_instance
    exact isIso_of_isIso_comp ((hF s).trans hs) ((hF _).trans hG₁) h₁
      (P'.map (F.functor.map v)) _
  obtain ⟨r, hr⟩ := full (a.counit.app o₁ ≫ inv ψ) (by rw [P'.map_comp]; infer_instance)
  have hvi : IsIso v := by
    refine ⟨r, faithful _ ?_, (a.homEquiv _ _).symm.injective ?_⟩
    · rw [F.functor.map_comp, hr, reassoc_of% hvψ, IsIso.hom_inv_id]
    · rw [a.homEquiv_counit, a.homEquiv_counit, F.functor.map_comp, hr, Category.assoc, hvψ,
        Category.assoc, IsIso.inv_hom_id, F.functor.map_id, Category.comp_id, Category.id_comp]
  have h : G.map u = inv θ ≫ e ≫ v := by rw [hv, IsIso.inv_hom_id_assoc]
  exact h ▸ (isUniversalArrow_of_isIso _).comp (he.comp (isUniversalArrow_of_isIso _))

end FurtherNotions
