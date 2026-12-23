import Canon.Lemmas.InfinityCat.FibrationEdgeKernel
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibration
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration

/-!
# Connectedness of the sections of a kernel

Let `α : G ⟶ F` and `β : F ⟶ F'` be natural maps of diagrams of Kan complexes with `β` a levelwise
Kan fibration, `α` levelwise injective with image a fibre of `β`. If the sections of `F` are
connected and triangles in the sections of `F'` bound, the sections of `G` are connected.

## Main results

* `InfinityCat.RelativeNerve.leftFibrations_nerveMapNat`
* `InfinityCat.RelativeNerve.exists_comp_eq_kernelSections`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

open Export (relativeNerve)

variable {I : Type u} [SmallCategory I]

/-- Levelwise Kan fibrations give left fibrations of relative nerves. -/
theorem leftFibrations_nerveMapNat {F F' : I ⥤ SSet.{u}} (β : F ⟶ F')
    (hβ : ∀ i, Fibration (β.app i)) : leftFibrations (nerveMapNat β) := by
  intro A B i hi
  obtain @⟨n, i, hn⟩ := hi
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨L, h₁, h₂⟩ := exists_lift_of_components β (last_mem_of_notMem_horn hn.ne) σ τ sq.w
    fun s t _ _ _ hst => by
      have sq' : CommSq s Λ[n + 1, i].ι (β.app _) t := ⟨hst⟩
      have : sq'.HasLift := ((fibration_iff _).1 (hβ _) _ (horn_ι_mem_J _ i)).sq_hasLift sq'
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  exact ⟨⟨⟨L, h₁, h₂⟩⟩⟩

variable {G F F' : I ⥤ SSet.{u}} (α : G ⟶ F) {K : SSet.{u}} {b : K ⟶ nerve I}

/-- The values of equal maps. -/
theorem family_val_congr {s s' : K ⟶ relativeNerve F} (e : s = s')
    (h : s ≫ Export.relativeNerve.proj F = b) (h' : s' ≫ Export.relativeNerve.proj F = b)
    {k : SimplexCategory} (a : K.obj (op k)) :
    (Family.ofHom s h).val k a = (Family.ofHom s' h').val k a := by
  subst e
  rfl

/-- Maps into the relative nerve agree if their images under a levelwise injective map do. -/
theorem eq_of_comp_nerveMapNat_eq (hα : ∀ i n, Function.Injective ((α.app i).app n))
    {s s' : K ⟶ relativeNerve G} (h : s ≫ Export.relativeNerve.proj G = b)
    (h' : s' ≫ Export.relativeNerve.proj G = b) (e : s ≫ nerveMapNat α = s' ≫ nerveMapNat α) :
    s = s' :=
  Monadicity.hom_ext h h' fun k a => hα _ _ ((Family.ofHom_nerveMapNat α s h k a).symm.trans
    ((family_val_congr e _ _ a).trans (Family.ofHom_nerveMapNat α s' h' k a)))

variable (β : F ⟶ F')
  (hker : ∀ i n (x : (F.obj i).obj n) (g : (G.obj i).obj n),
    (β.app i).app n x = (β.app i).app n ((α.app i).app n g) → ∃ g', (α.app i).app n g' = x)

include hker in
/-- A map with the image of a map from the kernel comes from the kernel. -/
theorem exists_comp_nerveMapNat (hα : ∀ i n, Function.Injective ((α.app i).app n))
    {s : K ⟶ relativeNerve F} {g : K ⟶ relativeNerve G}
    (h : s ≫ Export.relativeNerve.proj F = b) (hg : g ≫ Export.relativeNerve.proj G = b)
    (e : s ≫ nerveMapNat β = g ≫ nerveMapNat α ≫ nerveMapNat β) :
    ∃ g' : K ⟶ relativeNerve G, g' ≫ nerveMapNat α = s ∧
      g' ≫ Export.relativeNerve.proj G = b := by
  have hgα : (g ≫ nerveMapNat α) ≫ Export.relativeNerve.proj F = b :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (nerveMapNat_proj α)).trans hg)
  have hv (k : SimplexCategory) (a : K.obj (op k)) :
      ∃ v, (α.app _).app (op k) v = (Family.ofHom s h).val k a := by
    refine hker _ _ _ ((Family.ofHom g hg).val k a) ?_
    refine (Family.ofHom_nerveMapNat β s h k a).symm.trans
      ((family_val_congr (e.trans (Category.assoc _ _ _).symm) _ _ a).trans
        ((Family.ofHom_nerveMapNat β (g ≫ nerveMapNat α) hgα k a).trans
          (congrArg ((β.app _).app (op k)) ?_)))
    exact Family.ofHom_nerveMapNat α g hg k a
  choose v hv using hv
  let φ : Family b G :=
    { val := v
      compat := fun {k l} ψ a => hα _ _ (by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          (α.naturality (lastTransition b ψ a)) (op l)) _).trans ?_
        refine (congrArg ((F.map _).app (op l)) (hv l _)).trans ?_
        refine ((Family.ofHom s h).compat ψ a).trans ?_
        exact (congrArg ((F.obj _).map ψ.op) (hv k a)).symm.trans
          (NatTrans.naturality_apply (α.app _) ψ.op _).symm) }
  refine ⟨φ.toHom, Monadicity.hom_ext ((Category.assoc _ _ _).trans
    ((congrArg (φ.toHom ≫ ·) (nerveMapNat_proj α)).trans φ.toHom_proj)) h fun k a => ?_,
    φ.toHom_proj⟩
  refine (Family.ofHom_nerveMapNat α φ.toHom φ.toHom_proj k a).trans ?_
  exact (congrArg ((α.app _).app (op k))
    (congrArg (fun ξ : Family b G => ξ.val k a) φ.ofHom_toHom)).trans (hv k a)

variable (hconst : ∀ i n (g g' : (G.obj i).obj n),
  (β.app i).app n ((α.app i).app n g) = (β.app i).app n ((α.app i).app n g'))

include hconst in
/-- The composite of the two maps forgets the map. -/
theorem comp_nerveMapNat_nerveMapNat_eq {g g' : K ⟶ relativeNerve G}
    (h : g ≫ Export.relativeNerve.proj G = b) (h' : g' ≫ Export.relativeNerve.proj G = b) :
    g ≫ nerveMapNat α ≫ nerveMapNat β = g' ≫ nerveMapNat α ≫ nerveMapNat β := by
  have hp : ∀ {x : K ⟶ relativeNerve G}, x ≫ Export.relativeNerve.proj G = b →
      (x ≫ nerveMapNat α) ≫ Export.relativeNerve.proj F = b := fun hx =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (nerveMapNat_proj α)).trans hx)
  rw [← Category.assoc, ← Category.assoc]
  refine Monadicity.hom_ext (b := b)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (nerveMapNat_proj β)).trans (hp h)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (nerveMapNat_proj β)).trans (hp h')))
    fun k a => ?_
  refine (Family.ofHom_nerveMapNat β _ (hp h) k a).trans
    ((congrArg ((β.app _).app (op k)) (Family.ofHom_nerveMapNat α g h k a)).trans
      (Eq.trans ?_ ((Family.ofHom_nerveMapNat β _ (hp h') k a).trans
        (congrArg ((β.app _).app (op k)) (Family.ofHom_nerveMapNat α g' h' k a))).symm))
  exact hconst _ _ _ _

include hker hconst in
/-- **The sections of a kernel are connected** if those of the total diagram are and triangles in
those of the base bound. -/
theorem exists_comp_eq_kernelSections
    (hF' : ∀ i, KanComplex (F'.obj i)) (hβ : ∀ i, Fibration (β.app i))
    (hα : ∀ i n, Function.Injective ((α.app i).app n))
    (h₁ : ∀ a : (∂Δ[1] : SSet.{u}) ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj F),
      ∃ τ, ∂Δ[1].ι ≫ τ = a)
    (h₂ : ∀ a : (∂Δ[2] : SSet.{u}) ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj F'),
      ∃ τ, ∂Δ[2].ι ≫ τ = a)
    (a : (∂Δ[1] : SSet.{u}) ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj G)) :
    ∃ τ, ∂Δ[1].ι ≫ τ = a := by
  let C := mapOver.postcomp (𝟙 (nerve I)) (nerveMapNat α) (nerveMapNat_proj α)
  let D := mapOver.postcomp (𝟙 (nerve I)) (nerveMapNat β) (nerveMapNat_proj β)
  have : Fibration D := mapOver.fibration_postcomp (leftFibrations_proj F' hF')
    (leftFibrations_nerveMapNat β hβ) (nerveMapNat_proj β) _
  have hproj : ∀ {B : SSet.{u}} {H : I ⥤ SSet.{u}}
      (g : B ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj H)),
      ((nerve I ◁ g) ≫ mapOver.ev _ _) ≫ Export.relativeNerve.proj H = fst _ _ ≫ 𝟙 _ := fun g => by
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  have hev : ∀ {B : SSet.{u}} (g : B ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj G)),
      (nerve I ◁ (g ≫ C)) ≫ mapOver.ev _ _ =
        ((nerve I ◁ g) ≫ mapOver.ev _ _) ≫ nerveMapNat α := fun g => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
      Category.assoc]
  have hev' : ∀ {B : SSet.{u}} (g : B ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj F)),
      (nerve I ◁ (g ≫ D)) ≫ mapOver.ev _ _ =
        ((nerve I ◁ g) ≫ mapOver.ev _ _) ≫ nerveMapNat β := fun g => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
      Category.assoc]
  have hinj : ∀ {B : SSet.{u}} (g g' : B ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj G)),
      g ≫ C = g' ≫ C → g = g' := fun g g' e =>
    mapOver.hom_ext _ _ (eq_of_comp_nerveMapNat_eq α hα (hproj g) (hproj g')
      ((hev g).symm.trans ((congrArg (fun x => (nerve I ◁ x) ≫ mapOver.ev _ _) e).trans (hev g'))))
  have hCD : ∀ {B : SSet.{u}} (g g' : B ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj G)),
      (g ≫ C) ≫ D = (g' ≫ C) ≫ D := fun g g' => mapOver.hom_ext _ _ (by
    rw [hev', hev', hev, hev, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    simpa only [Category.assoc] using
      comp_nerveMapNat_nerveMapNat_eq α β hconst (hproj g) (hproj g'))
  have hinj₀ : ∀ v w, C.app (op ⦋0⦌) v = C.app (op ⦋0⦌) w → v = w := fun v w e =>
    SSet.yonedaEquiv.symm.injective (hinj _ _ (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact e)))
  let x := a.app _ (boundaryVertex 0 0)
  let y := a.app _ (boundaryVertex 0 1)
  obtain ⟨l⟩ := (boundary_one_extension_iff (a ≫ C)).1 (h₁ _)
  have hxy : D.app _ (C.app _ x) = D.app _ (C.app _ y) :=
    SSet.yonedaEquiv.symm.injective (by
      have := hCD (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
      simpa only [yonedaEquiv_symm_comp] using this)
  obtain ⟨l', hl'⟩ := exists_edge_over_degenerate D h₂ l hxy
  let f : Δ[1] ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj G) :=
    stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm x
  have hx : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm x ≫ C) ≫ D) = D.app _ (C.app _ x) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hl : SSet.yonedaEquiv (SSet.yonedaEquiv.symm l'.edge ≫ D) = D.app _ l'.edge := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hf : SSet.yonedaEquiv.symm l'.edge ≫ D = (f ≫ C) ≫ D := SSet.yonedaEquiv.injective (by
    refine hl.trans (hl'.trans ((congrArg ((mapOver (𝟙 (nerve I)) _).σ 0) hx.symm).trans ?_))
    simp only [f, Category.assoc]
    exact SSet.yonedaEquiv_naturality (SimplexCategory.σ (0 : Fin 1)) _)
  obtain ⟨g, hg, hgp⟩ := exists_comp_nerveMapNat α β hker hα
    (hproj (SSet.yonedaEquiv.symm l'.edge)) (hproj f) (by
      refine ((hev' _).symm.trans ((congrArg (fun z => (nerve I ◁ z) ≫ mapOver.ev _ _) hf).trans
        ((hev' _).trans (congrArg (· ≫ nerveMapNat β) (hev f))))).trans (Category.assoc _ _ _))
  let m := mapOver.curry (𝟙 (nerve I)) (Export.relativeNerve.proj G) g hgp
  have hm : m ≫ C = SSet.yonedaEquiv.symm l'.edge := mapOver.hom_ext _ _ (by
    rw [hev, mapOver.whiskerLeft_curry_ev]
    exact hg)
  have he : C.app _ (SSet.yonedaEquiv m) = l'.edge := by
    rw [← SSet.yonedaEquiv_comp, hm, Equiv.apply_symm_apply]
  refine (boundary_one_extension_iff a).2 ⟨Edge.mk (SSet.yonedaEquiv m) ?_ ?_⟩
  · exact hinj₀ _ _ ((NatTrans.naturality_apply C (SimplexCategory.δ (1 : Fin 2)).op _).trans
      ((congrArg _ he).trans l'.src_eq))
  · exact hinj₀ _ _ ((NatTrans.naturality_apply C (SimplexCategory.δ (0 : Fin 2)).op _).trans
      ((congrArg _ he).trans l'.tgt_eq))

end InfinityCat.RelativeNerve

end
