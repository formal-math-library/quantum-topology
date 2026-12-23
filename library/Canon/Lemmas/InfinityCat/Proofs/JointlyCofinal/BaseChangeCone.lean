import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.SlotColimits
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarColimits
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.EquivalentMaps
import Canon.Lemmas.InfinityCat.KanExtension.JoinCocone
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Colimit cones over a base change

Let `p` be the base change of a map `q`.  A cone is a colimit cone over `p` if its image is one over
`q`.  Now let `q` be a coCartesian fibration over the nerve of a category `L` and `p` its base
change along a functor `g : B ⥤ L`.  A diagram over a cone in `B` has a colimit cone over it, if its
transport to the fibre of `q` over the image of the apex has a colimit there that the functors
associated to the images of the arrows out of the apex preserve.  Other arrows of `L` do not matter.

## Main results

* `InfinityCat.NerveCone.IsColimitOver.of_isPullback`
* `InfinityCat.NerveCone.exists_isColimitOver_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable {B K L : Type u} [Category.{0} B] [Category.{0} K] [Category.{0} L]

/-- **A cone over a base change is a colimit cone if its image is one.** -/
theorem IsColimitOver.of_isPullback {X V S T : SSet.{u}} {top : X ⟶ V} {p : X ⟶ S} {q : V ⟶ T}
    {g : S ⟶ T} (sq : IsPullback top p q g) {F : nerve (Join K (Fin 1)) ⟶ X}
    (h : IsColimitOver q (F ≫ top)) : IsColimitOver p F := by
  intro r f w hw hF
  obtain ⟨G, hG, hGq⟩ := h r (f ≫ top) (w ≫ g) (by rw [Category.assoc, sq.w, reassoc_of% hw])
    (by rw [← hF, Category.assoc])
  exact ⟨sq.lift G w hGq, sq.hom_ext (by simp [hG]) (by simp [hw]), sq.lift_snd _ _ _⟩

variable {V X : SSet.{u}} {q : V ⟶ nerve L} (hq : IsCoCartesianFibration q) {g : B ⥤ L}
  {top : X ⟶ V} {p : X ⟶ nerve B} (sq : IsPullback top p q (nerveMap g))

include hq sq

/-- **Colimit cones over a base change** from the transport to the apex. -/
theorem exists_isColimitOver_of_isPullback (γ : Join K (Fin 1) ⥤ B) {D : nerve K ⟶ X}
    (hD : D ≫ p = nerveMap (Join.inclLeft K (Fin 1) ⋙ γ))
    (hcolim : ∀ (l : nerve K ⊗ Δ[1] ⟶ V)
      (d : nerve K ⟶ (fibre q (nerveEquiv.symm (g.obj (γ.obj (.right 0)))) : SSet.{u})),
      l ≫ q = nerveHomotopy (coconeOfJoin (γ ⋙ g)) → ι₀ ≫ l = D ≫ top →
      (∀ k : (nerve K) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ l))) →
      ι₁ ≫ l = d ≫ (fibre q _).ι →
      (∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z) ∧
        ∀ {b : B} (φ : γ.obj (.right 0) ⟶ b)
          {G : (fibre q (nerveEquiv.symm (g.obj (γ.obj (.right 0)))) : SSet.{u}) ⟶
            fibre q (nerveEquiv.symm (g.obj b))},
          IsAssociatedFunctor q (nerve.edgeMk (g.map φ)) G → PreservesColimitOf G d) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = D ∧
      F ≫ p = nerveMap γ ∧ IsColimitOver p F := by
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have := hq.1
  have := hp.1
  have : ∀ b : B, Quasicategory (fibre p (nerveEquiv.symm b) : SSet.{u}) :=
    fun _ ↦ quasicategory_fibre _ _
  have : ∀ b : L, Quasicategory (fibre q (nerveEquiv.symm b) : SSet.{u}) :=
    fun _ ↦ quasicategory_fibre _ _
  obtain ⟨l, hl, hl₀, hlc⟩ := hq.exists_lift_nerveHomotopy (coconeOfJoin (γ ⋙ g)) (D ≫ top)
    (by rw [Category.assoc, sq.w, reassoc_of% hD]; rfl)
  obtain ⟨d, hd⟩ : ∃ d : nerve K ⟶
      (fibre q (nerveEquiv.symm (g.obj (γ.obj (.right 0)))) : SSet.{u}),
      d ≫ (fibre q _).ι = ι₁ ≫ l :=
    ⟨Subcomplex.lift (ι₁ ≫ l) (range_le_fibre q _ _ (by
      rw [Category.assoc, hl, ι₁_nerveHomotopy, nerveMap_const]
      rfl)), Subcomplex.lift_ι _ _⟩
  obtain ⟨⟨k, z, hk₀, hk⟩, hpres⟩ := hcolim l d hl hl₀ hlc hd.symm
  -- the same transport over `B`
  let h : nerve K ⊗ Δ[1] ⟶ X := sq.lift l (nerveHomotopy (coconeOfJoin γ)) (by
    rw [hl, ← nerveHomotopy_whiskerRight]
    exact nerveHomotopy_congr rfl
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (g.map_id _).symm)
      fun _ ↦ HEq.rfl)
  have hht : h ≫ top = l := sq.lift_fst _ _ _
  have hhp : h ≫ p = nerveHomotopy (coconeOfJoin γ) := sq.lift_snd _ _ _
  have hfib : ∀ b : B, ∃ E : (fibre p (nerveEquiv.symm b) : SSet.{u}) ≅
      (fibre q (nerveEquiv.symm (g.obj b)) : SSet.{u}),
      E.hom ≫ (fibre q _).ι = (fibre p _).ι ≫ top := fun b ↦
    SectionKan.exists_fibreIso sq (nerveMap_app_mk₀ g b)
  choose E hE using hfib
  have hE' : ∀ b, (E b).inv ≫ (fibre p _).ι ≫ top = (fibre q _).ι := fun b ↦ by
    rw [← hE, Iso.inv_hom_id_assoc]
  have hiso : ∀ {X' Y' : SSet.{u}} (e : X' ≅ Y') (d' : nerve K ⟶ X'),
      PreservesColimitOf e.hom d' := fun e d' k z _ hk ↦ by
    obtain ⟨H, eH, -⟩ := id hk.exists_homotopy
    exact (isColimitCylinder_comp_iso_iff e (eH ▸ H.h₁)).2 hk
  refine exists_isColimitOver_of_preservesColimitOf hp rfl (α := coconeOfJoin γ)
    (fun a ↦ (Category.comp_id _).symm) (h := h) hhp (sq.hom_ext ?_ ?_) (fun a ↦ ?_)
    (d₁ := d ≫ (E _).inv) (sq.hom_ext ?_ ?_) ?_ fun {t} φ G hG ↦ ?_
  · rw [Category.assoc, hht, hl₀]
  · rw [Category.assoc, hhp, ι₀_nerveHomotopy, hD]
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hht]
    exact hlc a
  · rw [Category.assoc, hht, Category.assoc, Category.assoc, hE', hd]
  · rw [Category.assoc, hhp, ι₁_nerveHomotopy, nerveMap_const, Category.assoc, Category.assoc]
    exact ((congrArg (d ≫ (E _).inv ≫ ·) (fibre_ι_comp p _)).trans
      ((congrArg (d ≫ ·) (comp_const _ _)).trans (comp_const _ _))).symm
  · exact ⟨k ≫ (E _).inv, (E _).inv.app _ z, by rw [← Category.assoc, hk₀],
      hiso (E _).symm d k z hk₀ hk⟩
  · obtain ⟨G', hG'⟩ := hq.exists_isAssociatedFunctor (nerve.edgeMk (g.map φ))
    have hG₁ : IsAssociatedFunctor p (nerve.edgeMk φ) ((E _).hom ≫ G' ≫ (E t).inv) :=
      IsAssociatedFunctor.of_isPullback_named sq (nerve.edgeMk φ) (nerve.edgeMk (g.map φ))
        (nerveMap_app_mk₁ g φ) (nerveMap_app_mk₀ g _) (nerveMap_app_mk₀ g t) (hE _) (hE t) hG'
    refine PreservesColimitOf.congr_map ((hiso (E _) _).comp (PreservesColimitOf.comp (g := G') ?_
      (hiso (E t).symm _))) (hG₁.areNaturallyEquivalent hp rfl hG).areEquivalentMaps
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hpres φ hG'

end InfinityCat.NerveCone
