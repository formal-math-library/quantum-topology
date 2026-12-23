import Canon.Lemmas.LanglandsSatake.Weight.AffineSections
import Canon.Lemmas.LanglandsSatake.Weight.OpenExtension
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechAcyclic
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence

/-!
# Extensions from an open commute with closed pushforward

A sheaf of modules is the extension of its restriction to an open `W` when each of its sections
over `V ⊓ W` extends uniquely to `V`. A map of such sheaves is invertible once it is so over `W`.
For a closed immersion `g` of smooth schemes the pushforward of a quasi-coherent D-module
determined on `g⁻¹ W` is determined on `W`: by Kashiwara's equivalence the map to its extension
from `W` has a retraction, which is then an inverse.

## Main results

* `LanglandsSatake.isIso_of_isIso_over`
* `LanglandsSatake.bijective_restriction_pushforwardDModule`
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace LanglandsSatake

open ClassicalLanglands

section Space

variable {X : AlgebraicGeometry.Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M N : SheafOfModules.{u} R} {W : X.Opens}

/-- Restriction between two names of one open is bijective. -/
theorem bijective_resHom_of_le (M : SheafOfModules.{u} R) {U V : X.Opens} (h : U ≤ V)
    (h' : V ≤ U) : Function.Bijective (resHom M h) := by
  have hid : ∀ {A : X.Opens} (x : M.val.obj (op A)), resHom M (le_refl A) x = x := fun {A} x =>
    (ConcreteCategory.congr_hom (congrArg M.val.presheaf.map
      (Subsingleton.elim _ (𝟙 (op A)))) x).trans (ConcreteCategory.congr_hom
        (M.val.presheaf.map_id _) x)
  exact ⟨fun a b hab => by
      have := congrArg (resHom M h') hab
      rwa [resHom_resHom, resHom_resHom, hid, hid] at this,
    fun z => ⟨resHom M h' z, by rw [resHom_resHom, hid]⟩⟩

/-- A map with kernel and cokernel vanishing inside an open is invertible over it. -/
theorem isIso_over_of_isZero (f : M ⟶ N) (hk : IsZero ((kernel f).over W))
    (hc : IsZero ((cokernel f).over W)) : IsIso ((SheafOfModules.overFunctor R W).map f) := by
  let F := SheafOfModules.overFunctor R W
  have hπ : IsIso (F.map (Abelian.coimage.π f)) := by
    have hk' : F.map (kernel.ι f) = 0 := hk.eq_of_src _ _
    have h0 : IsIso (cokernel.π (F.map (kernel.ι f))) :=
      ⟨cokernel.desc _ (𝟙 _) (by rw [hk', zero_comp]), by simp,
        (cancel_epi (cokernel.π (F.map (kernel.ι f)))).1 (by simp)⟩
    rw [show F.map (Abelian.coimage.π f) = F.map (cokernel.π (kernel.ι f)) from rfl,
      ← π_comp_cokernelComparison (kernel.ι f) F]
    infer_instance
  have hι : IsIso (F.map (Abelian.image.ι f)) := by
    have hc' : F.map (cokernel.π f) = 0 := hc.eq_of_tgt _ _
    have : Mono (F.map (Abelian.image.ι f)) := F.map_mono _
    have : Epi (F.map f) := Preadditive.epi_of_cokernel_zero
      ((cancel_mono (cokernelComparison f F)).1 (by
        rw [π_comp_cokernelComparison, hc', zero_comp]))
    have : Epi (F.map (Abelian.image.ι f)) := by
      have e : F.map f = F.map (Abelian.factorThruImage f) ≫ F.map (Abelian.image.ι f) := by
        rw [← F.map_comp, Abelian.image.fac]
      exact @epi_of_epi _ _ _ _ _ (F.map (Abelian.factorThruImage f)) _ (e ▸ this)
    exact isIso_of_mono_of_epi _
  have : IsIso (F.map (Abelian.coimageImageComparison f)) := inferInstance
  rw [← Abelian.coimage_image_factorisation f, F.map_comp, F.map_comp]
  infer_instance

/-- Maps to a sheaf determined on an open that agree over it are equal. -/
theorem eq_of_over_eq (hN : ∀ V : X.Opens, Function.Bijective
      (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) {f g : M ⟶ N}
    (h : (SheafOfModules.overFunctor R W).map f = (SheafOfModules.overFunctor R W).map g) :
    f = g :=
  (SheafOfModules.bijective_overFunctor_map hN).1 h

/-- A map to a sheaf determined on an open that is invertible over it has a retraction. -/
theorem exists_retraction_of_isIso_over (hM : ∀ V : X.Opens, Function.Bijective
      (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) (f : M ⟶ N)
    [IsIso ((SheafOfModules.overFunctor R W).map f)] :
    ∃ r : N ⟶ M, f ≫ r = 𝟙 M ∧
      (SheafOfModules.overFunctor R W).map r = inv ((SheafOfModules.overFunctor R W).map f) := by
  obtain ⟨r, hr⟩ := (SheafOfModules.bijective_overFunctor_map hM).2
    (inv ((SheafOfModules.overFunctor R W).map f))
  refine ⟨r, eq_of_over_eq hM ?_, hr⟩
  rw [Functor.map_comp, CategoryTheory.Functor.map_id]
  exact (congrArg (_ ≫ ·) hr).trans (IsIso.hom_inv_id _)

/-- A map of sheaves determined on an open that is invertible over it is invertible. -/
theorem isIso_of_isIso_over (hM : ∀ V : X.Opens, Function.Bijective
      (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (hN : ∀ V : X.Opens, Function.Bijective
      (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (f : M ⟶ N) [IsIso ((SheafOfModules.overFunctor R W).map f)] : IsIso f := by
  obtain ⟨r, hr, hr'⟩ := exists_retraction_of_isIso_over hM f
  refine ⟨r, hr, eq_of_over_eq hN ?_⟩
  rw [Functor.map_comp, CategoryTheory.Functor.map_id]
  exact (congrArg (· ≫ _) hr').trans (IsIso.inv_hom_id _)

/-- A sheaf whose map to its extension from an open is invertible is determined there. -/
theorem bijective_restriction_of_isIso_unit (M : SheafOfModules.{u} R)
    [IsIso ((extendFromOpenUnit W R).app M)] (V : X.Opens) :
    Function.Bijective (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  let e := asIso ((extendFromOpenUnit W R).app M)
  have h : Function.Bijective (((extendFromOpenUnit W R).app M).val.app (op V)) :=
    ⟨fun a b hab => ((congr(($(e.hom_inv_id)).val.app (op V) a)).symm.trans
        (congrArg (e.inv.val.app (op V)) hab)).trans (congr(($(e.hom_inv_id)).val.app (op V) b)),
      fun z => ⟨e.inv.val.app (op V) z, congr(($(e.inv_hom_id)).val.app (op V) z)⟩⟩
  have h' := (bijective_resHom_of_le M (inf_comm _ _).le (inf_comm _ _).le :
    Function.Bijective (resHom M ((inf_comm _ _).le : V ⊓ W ≤ W ⊓ V))).comp h
  have he : ⇑(M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op).hom = _ :=
    funext fun x => (resHom_resHom M ((inf_comm _ _).le : V ⊓ W ≤ W ⊓ V) inf_le_right x).symm
  exact he ▸ h'

/-- The map of a sheaf determined on an open to its extension from there is invertible. -/
theorem isIso_unit_of_bijective_restriction (hM : ∀ V : X.Opens, Function.Bijective
      (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) :
    IsIso ((extendFromOpenUnit W R).app M) :=
  haveI := isIso_over_extendFromOpenUnit (R := R) (W := W) (M := M)
  isIso_of_isIso_over hM (bijective_restriction_extendFromOpen W) _

/-- A retraction of the map to the extension from an open is its inverse. -/
theorem isIso_unit_of_retraction
    {r : (extendFromOpen W R).obj M ⟶ M}
    (h : (extendFromOpenUnit W R).app M ≫ r = 𝟙 M) :
    IsIso ((extendFromOpenUnit W R).app M) := by
  let F := SheafOfModules.overFunctor R W
  have : IsIso (F.map ((extendFromOpenUnit W R).app M)) :=
    isIso_over_extendFromOpenUnit
  refine ⟨r, h, eq_of_over_eq (W := W) (bijective_restriction_extendFromOpen W) ?_⟩
  rw [← cancel_epi (F.map ((extendFromOpenUnit W R).app M)),
    ← F.map_comp, ← F.map_comp, ← Category.assoc, h]
  exact congrArg F.map ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The image of `a` under a full functor `G` is determined on an open if its extension from
there is an image and every map out of `a` whose image is invertible over the open has a
retraction. -/
theorem bijective_restriction_of_map {C : Type*} [Category C] (G : C ⥤ SheafOfModules.{u} R)
    {a b : C} (hG : Function.Surjective (G.map (X := a) (Y := b)))
    (e : G.obj b ≅ (extendFromOpen W R).obj (G.obj a))
    (hret : ∀ p : a ⟶ b, IsIso ((SheafOfModules.overFunctor R W).map (G.map p)) →
      ∃ q : b ⟶ a, p ≫ q = 𝟙 a)
    (V : X.Opens) :
    Function.Bijective ((G.obj a).val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  obtain ⟨p, hp⟩ := hG ((extendFromOpenUnit W R).app (G.obj a) ≫ e.inv)
  have := isIso_over_extendFromOpenUnit (R := R) (W := W) (M := G.obj a)
  obtain ⟨q, hq⟩ := hret p (by rw [hp, Functor.map_comp]; infer_instance)
  have := isIso_unit_of_retraction (r := e.inv ≫ G.map q) <| by
    rw [← Category.assoc]
    exact (congrArg (· ≫ G.map q) hp.symm).trans
      ((G.map_comp p q).symm.trans ((congrArg G.map hq).trans (G.map_id a)))
  exact bijective_restriction_of_isIso_unit _ V

/-- The kernel of the map to the extension from an open vanishes inside it. -/
theorem isZero_kernel_unit_over : IsZero ((kernel ((extendFromOpenUnit W R).app M)).over W) := by
  let F := SheafOfModules.overFunctor R W
  let f := (extendFromOpenUnit W R).app M
  have : IsIso (F.map f) := isIso_over_extendFromOpenUnit
  have : Mono (F.map (kernel.ι f)) := F.map_mono _
  refine (IsZero.iff_id_eq_zero _).2 ((cancel_mono (F.map (kernel.ι f))).1 ?_)
  rw [Category.id_comp, zero_comp, ← cancel_mono (F.map f), ← F.map_comp, kernel.condition,
    F.map_zero, zero_comp]

/-- If the map to the extension from an open is zero, the sheaf vanishes inside the open. -/
theorem isZero_over_of_unit_eq_zero (h : (extendFromOpenUnit W R).app M = 0) : IsZero (M.over W) := by
  let F := SheafOfModules.overFunctor R W
  have : IsIso (F.map ((extendFromOpenUnit W R).app M)) := isIso_over_extendFromOpenUnit
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← cancel_mono (F.map ((extendFromOpenUnit W R).app M)), h, Functor.map_zero, comp_zero,
    comp_zero]

end Space

open AlgebraicGeometry DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}

variable [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- A map that becomes invertible over `W` after closed pushforward is so over `g⁻¹ W`. -/
theorem isIso_over_preimage_of_pushforwardDModule {W : Y.left.Opens}
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    [IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf Y) W).map
      ((pushforwardDModule g).map f))] :
    IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf X) (g.left ⁻¹ᵁ W)).map f) := by
  let G := pushforwardDModule g
  let F := SheafOfModules.overFunctor (differentialOperatorSheaf Y) W
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g
  have hk : IsZero (F.obj (G.obj (kernel f))) := by
    refine (IsZero.iff_id_eq_zero _).2 ((cancel_mono (F.map (G.map (kernel.ι f)))).1 ?_)
    rw [zero_comp, Category.id_comp, ← cancel_mono (F.map (G.map f)), ← F.map_comp, ← G.map_comp,
      kernel.condition, G.map_zero, F.map_zero, zero_comp]
  have hc : IsZero (F.obj (G.obj (cokernel f))) := by
    refine (IsZero.iff_id_eq_zero _).2 ((cancel_epi (F.map (G.map (cokernel.π f)))).1 ?_)
    rw [comp_zero, Category.comp_id, ← cancel_epi (F.map (G.map f)), ← F.map_comp, ← G.map_comp,
      cokernel.condition, G.map_zero, F.map_zero, comp_zero]
  exact isIso_over_of_isZero f
    ((SheafOfModules.isZero_over_iff _).2 ((isZeroOn_pushforwardDModule_iff g _).1
      ((SheafOfModules.isZero_over_iff _).1 hk)))
    ((SheafOfModules.isZero_over_iff _).2 ((isZeroOn_pushforwardDModule_iff g _).1
      ((SheafOfModules.isZero_over_iff _).1 hc)))

/-- **Closed pushforward keeps being determined on an open.** -/
theorem bijective_restriction_pushforwardDModule (W : Y.left.Opens) [QuasiCompact W.ι]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (hbij : ∀ V : X.left.Opens, Function.Bijective
      (M.val.map (homOfLE (inf_le_left : V ⊓ (g.left ⁻¹ᵁ W) ≤ V)).op)) (V : Y.left.Opens) :
    Function.Bijective (((pushforwardDModule g).obj M).val.map
      (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  let R := differentialOperatorSheaf Y
  let G := pushforwardDModule g
  let B := G.obj M
  let C : Y.left.Opens :=
    ⟨(Set.range g.left)ᶜ, g.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hB : isQuasicoherentDModule Y B :=
    isQuasicoherentDModule_pushforwardModules (hasTransferCharts g) hM
  have hB0 : IsZeroOn B C := (isZeroOn_pushforwardDModule_iff g M).2 fun U hU =>
    ⟨fun a b => dSections_ext_nhds fun z hz => absurd ⟨z, rfl⟩ (hU hz)⟩
  have hN0 : IsZeroOn ((extendFromOpen W R).obj B) C := fun U hU =>
    hB0 (W ⊓ U) (inf_le_right.trans hU)
  obtain ⟨N₀, -, ⟨e⟩⟩ := exists_iso_pushforwardDModule_of_isZeroOn g
    (isQuasicoherentDModule_extendFromOpen_of_quasiCompact W hB) hN0
  refine bijective_restriction_of_map G (bijective_map_pushforwardDModule g M N₀).2 e
    (fun p hp => ?_) V
  have := isIso_over_preimage_of_pushforwardDModule g (W := W) p
  exact (exists_retraction_of_isIso_over hbij p).imp fun _ h => h.1

end LanglandsSatake

end
