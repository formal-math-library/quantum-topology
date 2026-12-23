import Canon.Lemmas.InfinityCat.CompactObjects.SquareLinks
import Canon.Lemmas.InfinityCat.GenerationDetects.Slices
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.OverSliceRightFibration

/-!
# From spheres over an object to sections over an edge

Let `e` be an edge with target `x` and `u` the object of the slice over `x` that it gives.  If
spheres of morphisms to `u` fill from every object of the slice over `x` lying over `g`, then
sections of the slice under `g` over `e` extend, so that composition with `e` identifies the maps
out of `g`.  The two kinds of squares involved are exchanged by tetrahedra.

## Main results

* `InfinityCat.altSliceOver.liftsHomotopiesFromOne_restrictEnd`: restriction to the target of an
  edge lifts homotopies from the end `1`.
* `InfinityCat.solvesBoxes_of_spheres`: the passage from spheres to sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

open altSliceOver (restrictEnd endPoint eval)
open HomInitial (endMap)

/-- Restriction of slices over an edge to its target lifts homotopies from the end `1`. -/
theorem altSliceOver.liftsHomotopiesFromOne_restrictEnd (e : Δ[1] ⟶ C) :
    LiftsHomotopiesFromOne (restrictEnd e) := fun B A H g f hg hf hgf => by
  let σ : ∀ Z : SSet.{u}, Δ[1] ⊗ Z ⟶ Z ⊗ Δ[1] := fun Z =>
    CartesianMonoidalCategory.lift (snd _ _) (fst _ _)
  have hσ : ∀ (Z : SSet.{u}), endMap 1 Z ≫ σ Z = ι₁ := fun Z => by
    ext d z <;> rfl
  obtain ⟨L, hL, hLg, hLf⟩ := exists_homotopy_lift_one e A (σ _ ≫ g) (σ _ ≫ H) f
    (by rw [Category.assoc, hg]; rfl) (by rw [reassoc_of% hσ, hf])
    (by rw [reassoc_of% hσ, hgf])
  let τ : ∀ Z : SSet.{u}, Z ⊗ Δ[1] ⟶ Δ[1] ⊗ Z := fun Z =>
    CartesianMonoidalCategory.lift (snd _ _) (fst _ _)
  refine ⟨τ _ ≫ L, (congrArg (τ _ ≫ ·) hLg).trans rfl, hLf, ?_⟩
  rw [Category.assoc, hL]
  rfl

omit [Quasicategory C] in
/-- Maps to the slice over `x` are determined by their homotopies. -/
theorem overObjects.hom_ext_of_homotopy {x : C _⦋0⦌} {Z : SSet.{u}}
    {f f' : Z ⟶ overObjects (𝟙 C) x} (h : overObjects.homotopy f = overObjects.homotopy f') :
    f = f' := by
  refine overObjects.hom_ext ?_ h
  simpa using (overObjects.ι₀_homotopy f).symm.trans
    ((congrArg (ι₀ ≫ ·) h).trans (overObjects.ι₀_homotopy f'))

omit [Quasicategory C] in
/-- The homotopy of a constant map to the slice over `x`. -/
theorem overObjects.homotopy_const {x : C _⦋0⦌} (Z : SSet.{u}) (w : (overObjects (𝟙 C) x) _⦋0⦌)
    {φ : Δ[1] ⟶ C} (hw : overObjects.homotopy (SSet.yonedaEquiv.symm w) = snd _ _ ≫ φ) :
    overObjects.homotopy (SSet.const w : Z ⟶ overObjects (𝟙 C) x) = snd _ _ ≫ φ := by
  rw [show (SSet.const w : Z ⟶ overObjects (𝟙 C) x) =
    stdSimplex.isTerminalObj₀.from Z ≫ SSet.yonedaEquiv.symm w by
      rw [yonedaEquiv_symm_zero, comp_const], overObjects.homotopy_comp, hw,
    whiskerRight_snd_assoc]

variable {g x : C _⦋0⦌} {e : Δ[1] ⟶ C} {u : (overObjects (𝟙 C) x) _⦋0⦌}

/-- If spheres of morphisms to `u` fill over `g`, spheres fill in the fibres over `g` of the
restriction to the target of the edge of `u`. -/
theorem exists_filler_restrictEnd (hex : e.app _ (stdSimplex.obj₀Equiv.symm 1) = x)
    (hu : overObjects.homotopy (SSet.yonedaEquiv.symm u) = snd _ _ ≫ e)
    (hfill : ∀ w, (overObjects.base (𝟙 C) x).app _ w = g → ∀ (m : ℕ)
      (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
      f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const w →
        ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
          ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const w)
    {w₀ : (altSliceOver (endPoint e)) _⦋0⦌}
    (hw₀ : (altSliceOver.forget (endPoint e)).app _ w₀ = g) {m : ℕ}
    (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver e) (hf : f ≫ restrictEnd e = SSet.const w₀) :
    ∃ F : Δ[m] ⟶ altSliceOver e, ∂Δ[m].ι ≫ F = f ∧ F ≫ restrictEnd e = SSet.const w₀ := by
  let B : (Δ[m] : SSet.{u}).Subcomplex := ∂Δ[m]
  let T : SSet.{u} := (B : SSet.{u})
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let φ : Δ[1] ⟶ C := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (SSet.const w₀) (SSet.const pt)) (𝟙 _) ≫ eval (endPoint e)
  have hφ₀ : φ.app _ (stdSimplex.obj₀Equiv.symm 0) = g := by
    refine (congrArg (fun ψ : altSliceOver (endPoint e) ⊗ Δ[0] ⟶ C => ψ.app (op ⦋0⦌)
      ((SSet.const w₀ : Δ[1] ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0),
        (SSet.const pt : Δ[1] ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0)))
      (altSliceOver.ι₀_eval (endPoint e))).trans ?_
    exact (congrArg ((altSliceOver.forget (endPoint e)).app _) (const_app_zero w₀
      (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌))).trans hw₀
  have hφ₁ : φ.app _ (stdSimplex.obj₀Equiv.symm 1) = x := by
    refine (congrArg (fun ψ : altSliceOver (endPoint e) ⊗ Δ[0] ⟶ C => ψ.app (op ⦋0⦌)
      ((SSet.const w₀ : Δ[1] ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 1),
        (SSet.const pt : Δ[1] ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 1)))
      (altSliceOver.ι₁_eval (endPoint e))).trans ?_
    refine Eq.trans (congrArg (e.app (op ⦋0⦌))
      (SSet.stdSimplex.ext _ (stdSimplex.obj₀Equiv.symm 1) fun _ => rfl)) hex
  have hforget : f ≫ altSliceOver.forget e = SSet.const g := by
    rw [← altSliceOver.restrictEnd_forget e, ← Category.assoc, hf, const_comp, hw₀]
  let W' : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := (f ▷ Δ[1] ▷ Δ[1]) ≫ eval e
  have hW' : IsPathSquare φ (snd T Δ[1] ≫ e) W' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hφ₀, ι₀_comp_assoc, altSliceOver.ι₀_eval, whiskerRight_fst_assoc, hforget, comp_const]
    · rw [ι₁_comp_assoc, altSliceOver.ι₁_eval, whiskerRight_snd_assoc]
    · ext d ⟨z, t⟩
      have key := ConcreteCategory.congr_hom (NatTrans.congr_app
        (altSliceOver.comp_restrictEnd_eval e f) d)
        ((((z, (stdSimplex.isTerminalObj₀.from T).app d z), t) :
          ((T ⊗ Δ[0]) ⊗ Δ[1]).obj d))
      rw [hf] at key
      refine Eq.trans ?_ (key.symm.trans ?_)
      · exact congrArg (fun ε => W'.app d ((z, ε), t))
          (SSet.stdSimplex.ext _ _ fun _ => rfl)
      · exact congrArg (fun o => (eval (endPoint e)).app d
          (((SSet.const w₀ : T ⟶ _).app d z, o), t))
          (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  -- the square in the slice over `x`, and the sphere it is
  let none_ : (((⊥ : T.Subcomplex) : SSet.{u}) ⊗ Δ[3]) ⟶ C :=
    { app := fun d => ↾fun z => z.1.2.elim
      naturality := fun _ _ _ => by ext z; exact z.1.2.elim }
  obtain ⟨S, hS, -, hlink⟩ := exists_sliceSquare_of_pathSquare hW' (⊥ : T.Subcomplex)
    (S' := ((⊥ : T.Subcomplex).ι ▷ _) ▷ _ ≫ W')
    ⟨by ext d z; exact z.1.2.elim, none_, by ext d z; exact z.1.2.elim,
      by ext d z; exact z.1.2.elim, fun d z => z.2.elim⟩
  let h : T ⊗ Δ[1] ⟶ overObjects (𝟙 C) x := overObjects.mk (ι₀ ≫ S) S (Category.comp_id _).symm
    (by rw [hS.far, hφ₁])
  have hh : overObjects.homotopy h = S := overObjects.homotopy_mk _ _ _ _
  let w : (overObjects (𝟙 C) x) _⦋0⦌ := SSet.yonedaEquiv (overObjects.mk
    (ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ φ) (snd _ _ ≫ φ) (Category.comp_id _).symm
    (by rw [ι₁_snd_assoc, const_comp, hφ₁]))
  have hw : overObjects.homotopy (SSet.yonedaEquiv.symm w) = snd _ _ ≫ φ := by
    rw [Equiv.symm_apply_apply, overObjects.homotopy_mk]
  have hwg : (overObjects.base (𝟙 C) x).app _ w = g := by
    rw [← SSet.yonedaEquiv_comp, overObjects.mk_base, ι₀_snd_assoc, const_comp,
      SSet.yonedaEquiv_const, hφ₀]
  have hh₀ : ι₀ ≫ h = SSet.const w := overObjects.hom_ext_of_homotopy (by
    rw [overObjects.homotopy_comp, hh, hS.side₀, overObjects.homotopy_const T w hw])
  have hh₁ : ι₁ ≫ h = SSet.const u := overObjects.hom_ext_of_homotopy (by
    rw [overObjects.homotopy_comp, hh, hS.side₁, overObjects.homotopy_const T u hu])
  obtain ⟨f', hf'h, hf'⟩ := exists_lift_of_cocone (SSet.const w) h hh₀ hh₁
  obtain ⟨F', hF', hF'w⟩ := hfill w hwg m f' hf'
  let h' : Δ[m] ⊗ Δ[1] ⟶ overObjects (𝟙 C) x := F' ▷ Δ[1] ≫ altSliceOver.cocone u
  have h'₀ : ι₀ ≫ h' = SSet.const w := by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hF'w]
  have h'₁ : ι₁ ≫ h' = SSet.const u := by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have hSS : IsSliceSquare φ (snd Δ[m] Δ[1] ≫ e) (overObjects.homotopy h') := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← overObjects.homotopy_comp, h'₀, overObjects.homotopy_const _ w hw]
    · rw [← overObjects.homotopy_comp, h'₁, overObjects.homotopy_const _ u hu]
    · rw [overObjects.ι₁_homotopy, hφ₁]
  have hres : (B.ι ▷ _) ▷ _ ≫ overObjects.homotopy h' = S := by
    rw [← overObjects.homotopy_comp, ← comp_whiskerRight_assoc, hF', hf'h, hh]
  obtain ⟨W, hW, hWW', -⟩ := exists_pathSquare_of_sliceSquare hSS B (W' := W')
    (by rw [hres]; exact hlink)
  refine ⟨altSliceOver.lift W (SSet.const g)
    (by rw [hW.side₀, hφ₀, comp_const]) hW.side₁, ?_, ?_⟩
  · refine altSliceOver.hom_ext ?_ ?_
    · rw [MonoidalCategory.comp_whiskerRight, comp_whiskerRight_assoc, altSliceOver.lift_eval]
      exact hWW'
    · rw [Category.assoc, altSliceOver.lift_forget, comp_const, hforget]
  · refine altSliceOver.hom_ext ?_ ?_
    · rw [altSliceOver.comp_restrictEnd_eval, altSliceOver.lift_eval]
      ext d ⟨⟨z, o⟩, t⟩
      refine Eq.trans ?_ ((congrArg (fun ψ : Δ[m] ⊗ Δ[1] ⟶ C => ψ.app d (z, t)) hW.far).trans ?_)
      · exact congrArg (fun ε => W.app d ((z, ε), t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)
      · exact congrArg (fun o' => (eval (endPoint e)).app d
          (((SSet.const w₀ : Δ[m] ⟶ _).app d z, o'), t))
          (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    · rw [Category.assoc, altSliceOver.restrictEnd_forget, altSliceOver.lift_forget, const_comp,
        hw₀]

/-- **Sections from spheres.**  If spheres of morphisms to the object `u` of the slice over `x`
fill from every object over `g`, sections of the slice under `g` over the edge of `u` extend. -/
theorem solvesBoxes_of_spheres (hex : e.app _ (stdSimplex.obj₀Equiv.symm 1) = x)
    (hu : overObjects.homotopy (SSet.yonedaEquiv.symm u) = snd _ _ ≫ e)
    (hfill : ∀ w, (overObjects.base (𝟙 C) x).app _ w = g → ∀ (m : ℕ)
      (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
      f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const w →
        ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
          ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const w) :
    SolvesBoxes (altSlice.forget (SSet.const g : (Δ[0] : SSet.{u}) ⟶ C)) e := by
  refine solvesBoxes_of_lifts fun B A f v hfv hv => ?_
  have hπ := altSliceOver.liftsHomotopiesFromOne_restrictEnd e
  have : Quasicategory (altSliceOver (endPoint e)) := by
    have h : endPoint e = SSet.yonedaEquiv.symm (e.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
      rw [yonedaEquiv_symm_zero, endPoint, const_comp]
    rw [h]
    exact (LiftsHomotopiesFromOne.altSliceOver_forget _).quasicategory
  have := hπ.quasicategory
  let D : (altSliceOver (endPoint e)).Subcomplex := (Subcomplex.range
    (SSet.const g : (Δ[0] : SSet.{u}) ⟶ C)).preimage (altSliceOver.forget (endPoint e))
  have hD : D.ι ≫ altSliceOver.forget (endPoint e) = SSet.const g := by
    ext d ⟨z, o, ho⟩
    exact ho.symm.trans (congrArg (fun θ : d.unop ⟶ ⦋0⦌ => C.map θ.op g) (Subsingleton.elim _ _))
  have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd (restrictEnd e) D.ι) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    refine ⟨fun {s τ} sq => ?_⟩
    have hs : (s ≫ pullback.fst (restrictEnd e) D.ι) ≫ restrictEnd e = ∂Δ[m].ι ≫ τ ≫ D.ι := by
      rw [Category.assoc, pullback.condition, sq.w_assoc]
    have hτ : ∀ z, (altSliceOver.forget (endPoint e)).app _ ((τ ≫ D.ι).app _ z) = g := fun z =>
      (congrArg (fun ψ : (D : SSet.{u}) ⟶ C => ψ.app _ (τ.app _ z)) hD).trans (const_app_zero g _)
    obtain ⟨F, hF, hFπ⟩ : ∃ F : Δ[m] ⟶ altSliceOver e,
        ∂Δ[m].ι ≫ F = s ≫ pullback.fst (restrictEnd e) D.ι ∧ F ≫ restrictEnd e = τ ≫ D.ι := by
      cases m with
      | zero =>
        have hτ₀ : τ ≫ D.ι = SSet.const ((τ ≫ D.ι).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
          conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply (τ ≫ D.ι), yonedaEquiv_symm_zero]
          exact congrArg SSet.const (congrArg ((τ ≫ D.ι).app _)
            (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
        obtain ⟨F, hF, hFπ⟩ := exists_filler_restrictEnd hex hu hfill
          (hτ (stdSimplex.obj₀Equiv.symm 0)) (s ≫ pullback.fst (restrictEnd e) D.ι)
          (hs.trans ((congrArg (∂Δ[0].ι ≫ ·) hτ₀).trans (comp_const _ _)))
        exact ⟨F, hF, hFπ.trans hτ₀.symm⟩
      | succ n =>
        exact hπ.isRightFibration.exists_lift_boundary_of_first (τ ≫ D.ι)
          (fun f' hf' => exists_filler_restrictEnd hex hu hfill (hτ _) f' hf') _ hs
    exact ⟨⟨⟨pullback.lift F τ hFπ, pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, hF])
      (by rw [Category.assoc, pullback.lift_snd, sq.w]), pullback.lift_snd _ _ _⟩⟩⟩
  have hvD : Subcomplex.range v ≤ D := by
    rintro d _ ⟨z, rfl⟩
    exact ⟨z.1, (congrArg (fun ψ : (Δ[0] : SSet.{u}) ⊗ B ⟶ C => ψ.app d z) hv).symm⟩
  have := mono_whiskerLeft (Δ[0] : SSet.{u}) A.ι
  have sq : CommSq (pullback.lift f ((Δ[0] : SSet.{u}) ◁ A.ι ≫ Subcomplex.lift v hvD)
      (by rw [hfv, Category.assoc, Subcomplex.lift_ι]) : _ ⟶ pullback (restrictEnd e) D.ι)
      ((Δ[0] : SSet.{u}) ◁ A.ι) (pullback.snd (restrictEnd e) D.ι) (Subcomplex.lift v hvD) :=
    ⟨pullback.lift_snd _ _ _⟩
  have := htriv _ (MorphismProperty.monomorphisms.infer_property ((Δ[0] : SSet.{u}) ◁ A.ι))
  refine ⟨sq.lift ≫ pullback.fst (restrictEnd e) D.ι, ?_, ?_⟩
  · rw [sq.fac_left_assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, sq.fac_right_assoc, Subcomplex.lift_ι]

end InfinityCat
