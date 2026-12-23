import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NerveFullSubcategory

/-!
# The deformation of a nerve into a reflective full subcategory

When every object of a category has a universal arrow to the objects of a class, the nerve
deforms into the full simplicial subset on the class, stationary there, along universal arrows,
and the end of the deformation inverts them.  These are the inputs of the criteria for sections
over a reflective part of the base.

## Main results

* `InfinityCat.exists_reflection_deformation`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {E : Type u} [Category.{v} E] {P : ObjectProperty E}

open scoped Classical in
/-- Universal arrows can be chosen as a natural transformation to a functor with values in the
class that is the identity on the class. -/
theorem exists_natTrans_isUniversalArrowTo
    (h : ∀ z : E, ∃ (N : P.FullSubcategory) (η : z ⟶ P.ι.obj N), P.ι.IsUniversalArrowTo η) :
    ∃ (R : E ⥤ E) (η : 𝟭 E ⟶ R) (hR : P.ι = P.ι ⋙ R),
      (∀ z, ∃ hz : P (R.obj z), P.ι.IsUniversalArrowTo (N := ⟨R.obj z, hz⟩) (η.app z)) ∧
        Functor.whiskerLeft P.ι η = eqToHom hR := by
  have h' : ∀ z : E, ∃ (w : E) (η : z ⟶ w),
      (P w ∧ ∀ v, P v → Function.Bijective (fun g : w ⟶ v => η ≫ g)) ∧
      (P z → ∃ e : w = z, η ≫ eqToHom e = 𝟙 z) := fun z => by
    by_cases hz : P z
    · exact ⟨z, 𝟙 z, ⟨hz, fun v _ => by
        simp only [Category.id_comp]; exact Function.bijective_id⟩,
        fun _ => ⟨rfl, by simp⟩⟩
    · obtain ⟨N, η, hη⟩ := h z
      refine ⟨N.obj, η, ⟨N.property, fun v hv => ?_⟩, fun hz' => absurd hz' hz⟩
      exact (Function.Bijective.of_comp_iff _ (P.fullyFaithfulι.homEquiv
        (X := N) (Y := ⟨v, hv⟩)).bijective).1 (hη ⟨v, hv⟩)
  choose w η hη hid using h'
  let r : ∀ {z z' : E}, (z ⟶ z') → (w z ⟶ w z') := fun {z z'} f =>
    ((hη z).2 _ (hη z').1).2 (f ≫ η z') |>.choose
  have hr : ∀ {z z' : E} (f : z ⟶ z'), η z ≫ r f = f ≫ η z' := fun {z z'} f =>
    (((hη z).2 _ (hη z').1).2 (f ≫ η z')).choose_spec
  have ext : ∀ {z v : E} {a b : w z ⟶ v}, P v → η z ≫ a = η z ≫ b → a = b :=
    fun {z v} {a b} hv hab => ((hη z).2 v hv).1 hab
  let R : E ⥤ E :=
    { obj := w
      map := r
      map_id := fun z => ext (hη z).1 (by rw [hr, Category.id_comp, Category.comp_id])
      map_comp := fun f g => ext (hη _).1 (by
        rw [hr, ← Category.assoc, hr f, Category.assoc, Category.assoc, hr]) }
  have hR : P.ι = P.ι ⋙ R := by
    refine CategoryTheory.Functor.ext (fun x => (hid x.obj x.property).choose.symm) fun x y f => ?_
    obtain ⟨ex, hx⟩ := hid x.obj x.property
    obtain ⟨ey, hy⟩ := hid y.obj y.property
    have hx' : η x.obj = eqToHom ex.symm := by
      rw [← cancel_mono (eqToHom ex), hx, eqToHom_trans, eqToHom_refl]
    have hy' : η y.obj = eqToHom ey.symm := by
      rw [← cancel_mono (eqToHom ey), hy, eqToHom_trans, eqToHom_refl]
    have := hr f.hom
    rw [hx', hy'] at this
    change f.hom = eqToHom ex.symm ≫ r f.hom ≫ eqToHom ey
    rw [reassoc_of% this, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine ⟨R, { app := η, naturality := fun z z' f => (hr f).symm }, hR,
    fun z => ⟨(hη z).1, fun W => ((hη z).2 _ W.property).comp (P.fullyFaithfulι.homEquiv (X := ⟨w z, (hη z).1⟩) (Y := W)).bijective⟩, ?_⟩
  ext x
  obtain ⟨ex, hx⟩ := hid x.obj x.property
  rw [eqToHom_app]
  change η x.obj = eqToHom _
  rw [← cancel_mono (eqToHom ex), hx, eqToHom_trans, eqToHom_refl]

/-- **The deformation of a nerve into a reflective full subcategory.** -/
theorem exists_reflection_deformation
    (h : ∀ z : E, ∃ (N : P.FullSubcategory) (η : z ⟶ P.ι.obj N), P.ι.IsUniversalArrowTo η) :
    ∃ (r : nerve E ⟶ (fullSubcomplex (nerve E) (nerveVertices P) : SSet.{max u v}))
      (H : Δ[1] ⊗ nerve E ⟶ nerve E),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = 𝟙 _ ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H =
        r ≫ (fullSubcomplex (nerve E) (nerveVertices P)).ι ∧
      Δ[1] ◁ (fullSubcomplex (nerve E) (nerveVertices P)).ι ≫ H =
        snd _ _ ≫ (fullSubcomplex (nerve E) (nerveVertices P)).ι ∧
      (∀ s : (nerve E) _⦋0⦌, (nerve E).IsInvertibleEdge (SSet.yonedaEquiv
        (lift (𝟙 Δ[1]) (SSet.const s) ≫ H ≫ r ≫
          (fullSubcomplex (nerve E) (nerveVertices P)).ι))) ∧
      ∀ z : E, ∃ (N : P.FullSubcategory) (η : z ⟶ P.ι.obj N), P.ι.IsUniversalArrowTo η ∧
        SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (nerveEquiv.symm z)) ≫ H) =
          ComposableArrows.mk₁ η := by
  obtain ⟨R, η, hR, hη, hηP⟩ := exists_natTrans_isUniversalArrowTo h
  let A := fullSubcomplex (nerve E) (nerveVertices P)
  let r : nerve E ⟶ (A : SSet.{max u v}) := Subcomplex.lift (nerveMap R)
    (range_le_fullSubcomplex _ fun x => (hη (nerveEquiv x)).choose)
  let H : Δ[1] ⊗ nerve E ⟶ nerve E := lift (snd _ _) (fst _ _) ≫ nerveHomotopy η
  have hHι : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (nerve E)) ≫ H =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ nerveHomotopy η := fun i => by
    rw [comp_lift_assoc, lift_snd, lift_fst]
  have hk : ∀ s, lift (𝟙 Δ[1]) (SSet.const s) ≫ H =
      lift (SSet.const s) (𝟙 Δ[1]) ≫ nerveHomotopy η := fun s => by
    rw [comp_lift_assoc, lift_snd, lift_fst]
  refine ⟨r, H, ?_, ?_, ?_, fun s => ?_, fun z => ?_⟩
  · rw [hHι]
    exact (ι₀_nerveHomotopy η).trans rfl
  · rw [hHι]
    exact (ι₁_nerveHomotopy η).trans (Subcomplex.lift_ι _ _).symm
  · have e : fullToNerve P ≫ nerveMap P.ι = A.ι := by
      rw [← nerveToFull_ι, ← Category.assoc, fullToNerve_nerveToFull, Category.id_comp]
    have e' : nerveMap P.ι ▷ Δ[1] ≫ nerveHomotopy η = fst _ _ ≫ nerveMap P.ι := by
      exact (nerveMap_whiskerRight_nerveHomotopy P.ι η).trans
        ((congrArg nerveHomotopy hηP).trans (nerveHomotopy_eqToHom hR))
    change Δ[1] ◁ A.ι ≫ H = snd _ _ ≫ A.ι
    rw [← e]
    simp only [H, comp_lift_assoc, whiskerLeft_snd, whiskerLeft_fst]
    rw [show lift (snd Δ[1] (A : SSet.{max u v}) ≫ fullToNerve P ≫ nerveMap P.ι) (fst _ _) =
      lift (snd _ _ ≫ fullToNerve P) (fst _ _) ≫ nerveMap P.ι ▷ Δ[1] by
        rw [lift_whiskerRight, Category.assoc], Category.assoc, e', lift_fst_assoc, Category.assoc]
  · obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective s
    have hiso : IsIso (R.map (η.app z)) := by
      have hz := congr($(hηP).app ⟨R.obj z, (hη z).choose⟩)
      rw [eqToHom_app] at hz
      have : R.map (η.app z) = η.app (R.obj z) :=
        congrArg (fun g : (⟨R.obj z, (hη z).choose⟩ : P.FullSubcategory) ⟶
            ⟨R.obj (R.obj z), (hη (R.obj z)).choose⟩ => g.hom) (((hη z).choose_spec ⟨_, (hη (R.obj z)).choose⟩).1
          (a₁ := ObjectProperty.homMk (R.map (η.app z))) (a₂ := ObjectProperty.homMk (η.app (R.obj z)))
          (η.naturality (η.app z)).symm)
      rw [this]
      exact (congrArg IsIso hz).mpr inferInstance
    have hι : r ≫ A.ι = nerveMap R := Subcomplex.lift_ι _ _
    rw [hι]
    refine Eq.mpr (congrArg (nerve E).IsInvertibleEdge
      ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ nerveMap R) (hk (nerveEquiv.symm z))))).trans
          ((SSet.yonedaEquiv_comp _ _).trans
            (congrArg ((nerveMap R).app _) (component_nerveHomotopy η z))))) ?_
    refine Eq.mpr (congrArg (nerve E).IsInvertibleEdge ?_)
      (isInvertibleEdge_nerve_mk₁ (R.map (η.app z)))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ⟨⟨R.obj z, (hη z).choose⟩, η.app z, (hη z).choose_spec, (congrArg SSet.yonedaEquiv (hk (nerveEquiv.symm z))).trans
      (component_nerveHomotopy η z)⟩

end InfinityCat
