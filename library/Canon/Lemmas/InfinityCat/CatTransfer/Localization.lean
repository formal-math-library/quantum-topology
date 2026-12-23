import Canon.InfinityCat.Localization
import Canon.Lemmas.InfinityCat.CoCartesianSectionsHomotopy
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Localisations along homotopy inverse maps

Let `e : C ⟶ C'` and `g : C' ⟶ C` be maps of simplicial sets, inverse up to invertible
transformations, that exchange two classes of edges `W` and `W'`.  If `f` is a localisation of `C`
at `W`, then `g ≫ f` is a localisation of `C'` at `W'`: restriction along `g` is an equivalence of
the functors that invert `W` with those that invert `W'`.

## Main results

* `InfinityCat.CatTransfer.isLocalization_comp_of_homotopyInverse`
* `InfinityCat.CatTransfer.uliftTransformation`: transformations in a larger universe.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre pre_map curry uncurry)

namespace InfinityCat.CatTransfer

variable {C C' D E : SSet.{u}}

/-- A vertex of the simplicial set of maps inverts an edge exactly when its map does. -/
theorem mem_invertingFunctors_iff (W : Set (C _⦋1⦌)) (G : ((ihom C).obj E) _⦋0⦌) :
    G ∈ invertingFunctors W E ↔
      ∀ a ∈ W, InvertsEdge ((homVertexEquiv C E).symm G) a := by
  have h : lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫
      uncurry (SSet.yonedaEquiv.symm G) = (homVertexEquiv C E).symm G := by
    rw [homVertexEquiv_symm_eq_lift_ev, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
      SSet.yonedaEquiv_symm_zero, comp_const]
  rw [← h]
  rfl

/-- Restriction along a map that carries one class of edges into another, between the functors
that invert them. -/
theorem range_pre_le_invertingFunctors (a : C' ⟶ C) (W : Set (C _⦋1⦌)) (W' : Set (C' _⦋1⦌))
    (ha : ∀ x ∈ W', a.app _ x ∈ W) (E : SSet.{u}) :
    Subcomplex.range ((fullSubcomplex ((ihom C).obj E) (invertingFunctors W E)).ι ≫
      (pre a).app E) ≤ fullSubcomplex ((ihom C').obj E) (invertingFunctors W' E) := by
  refine range_le_fullSubcomplex _ fun G => ?_
  rw [mem_invertingFunctors_iff, NatTrans.comp_app_apply, homVertexEquiv_symm_pre_app]
  intro x hx
  exact (mem_invertingFunctors_iff W _).1 ((vertex_mem_fullSubcomplex_iff _).1 G.2) _ (ha x hx)

/-- A self-transformation of `C` with invertible components restricts maps out of `C` to
naturally equivalent maps. -/
theorem areNaturallyEquivalent_pre [Quasicategory E] (H : C ⊗ Δ[1] ⟶ C)
    (hH : IsInvertibleTransformation H) :
    AreNaturallyEquivalent ((pre (ι₀ ≫ H)).app E) ((pre (ι₁ ≫ H)).app E) := by
  refine ⟨homotopyPrecomp H E, ι_homotopyPrecomp H rfl E, ι_homotopyPrecomp H rfl E,
    fun w => ?_⟩
  rw [component_homotopyPrecomp]
  refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_curry_of_components _ fun k => ?_)
  have := (isInvertibleEdge_iff_edge _).1 ((hH k).map ((homVertexEquiv C E).symm w))
  refine (congrArg (E.IsInvertibleEdge) ?_).mp this
  change ((homVertexEquiv C E).symm w).app (op ⦋1⦌)
    (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc]

/-- The restrictions to inverting functors along two maps that are homotopy inverse on one side
compose to a map naturally equivalent to the identity. -/
theorem areNaturallyEquivalent_restrict [Quasicategory E] {W : Set (C _⦋1⦌)}
    {W' : Set (C' _⦋1⦌)} (e : C ⟶ C') (g : C' ⟶ C) (he : ∀ a ∈ W, e.app _ a ∈ W')
    (hg : ∀ a ∈ W', g.app _ a ∈ W)
    (hpre : AreNaturallyEquivalent (𝟙 ((ihom C).obj E)) ((pre (e ≫ g)).app E)) :
    AreNaturallyEquivalent (𝟙 _)
      (Subcomplex.lift _ (range_pre_le_invertingFunctors g W W' hg E) ≫
        Subcomplex.lift _ (range_pre_le_invertingFunctors e W' W he E)) := by
  refine areNaturallyEquivalent_of_comp_ι ?_
  have h := hpre.comp_left (fullSubcomplex ((ihom C).obj E) (invertingFunctors W E)).ι
  rw [pre_map, NatTrans.comp_app, Category.comp_id] at h
  rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
    Category.assoc]
  exact h

/-- **Localisations are transferred along homotopy inverse maps.** -/
theorem isLocalization_comp_of_homotopyInverse (e : C ⟶ C') (g : C' ⟶ C) (H : C ⊗ Δ[1] ⟶ C)
    (H₀ : ι₀ ≫ H = 𝟙 C) (H₁ : ι₁ ≫ H = e ≫ g) (hH : IsInvertibleTransformation H)
    (H' : C' ⊗ Δ[1] ⟶ C') (H'₀ : ι₀ ≫ H' = g ≫ e) (H'₁ : ι₁ ≫ H' = 𝟙 C')
    (hH' : IsInvertibleTransformation H') {W : Set (C _⦋1⦌)} {W' : Set (C' _⦋1⦌)}
    (he : ∀ a ∈ W, e.app _ a ∈ W') (hg : ∀ a ∈ W', g.app _ a ∈ W) {f : C ⟶ D}
    (hf : IsLocalization f W) : IsLocalization (g ≫ f) W' := by
  refine ⟨hf.1, fun E hE => ?_⟩
  have := hE
  obtain ⟨R, hR, hReq⟩ := hf.2 E hE
  refine ⟨R ≫ Subcomplex.lift _ (range_pre_le_invertingFunctors g W W' hg E), ?_,
    hReq.comp ⟨hReq.2.1, quasicategory_fullSubcomplex _,
      Subcomplex.lift _ (range_pre_le_invertingFunctors e W' W he E), ?_, ?_⟩⟩
  · rw [Category.assoc, Subcomplex.lift_ι, reassoc_of% hR, pre_map, NatTrans.comp_app]
  · refine areNaturallyEquivalent_restrict e g he hg ?_
    have h := areNaturallyEquivalent_pre (E := E) H hH
    rwa [H₀, H₁, MonoidalClosed.pre_id, NatTrans.id_app] at h
  · refine (areNaturallyEquivalent_restrict g e hg he ?_).symm
    have h := (areNaturallyEquivalent_pre (E := E) H' hH').symm
    rwa [H'₀, H'₁, MonoidalClosed.pre_id, NatTrans.id_app] at h

/-- A transformation in a larger universe. -/
noncomputable def uliftTransformation {C D : SSet.{u}} (H : C ⊗ Δ[1] ⟶ D) :
    SSet.uliftFunctor.{v, u}.obj C ⊗ Δ[1] ⟶ SSet.uliftFunctor.{v, u}.obj D where
  app m := TypeCat.ofHom fun z : (SSet.uliftFunctor.{v, u}.obj C ⊗ Δ[1] : SSet.{max u v}).obj m =>
    (ULift.up (H.app m (z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))) :
      (SSet.uliftFunctor.{v, u}.obj D).obj m)
  naturality m m' θ := by
    ext z
    refine ULift.ext _ _ ?_
    exact NatTrans.naturality_apply H θ
      ((z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2)) : (C ⊗ Δ[1] : SSet.{u}).obj m)

/-- The start of a lifted transformation. -/
theorem ι₀_uliftTransformation {C D : SSet.{u}} (H : C ⊗ Δ[1] ⟶ D) :
    ι₀ ≫ uliftTransformation.{v} H = SSet.uliftFunctor.{v, u}.map (ι₀ ≫ H) := by
  ext m z
  rfl

/-- The end of a lifted transformation. -/
theorem ι₁_uliftTransformation {C D : SSet.{u}} (H : C ⊗ Δ[1] ⟶ D) :
    ι₁ ≫ uliftTransformation.{v} H = SSet.uliftFunctor.{v, u}.map (ι₁ ≫ H) := by
  ext m z
  rfl

/-- A lifted transformation has invertible components when the transformation has. -/
theorem isInvertibleTransformation_uliftTransformation {C D : SSet.{u}} {H : C ⊗ Δ[1] ⟶ D}
    (hH : IsInvertibleTransformation H) :
    IsInvertibleTransformation (uliftTransformation.{v} H) := by
  intro k
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := hH k.down
  refine ⟨Edge.mk ⟨g.edge⟩ (ULift.ext _ _ g.src_eq) (ULift.ext _ _ g.tgt_eq),
    Edge.mk ⟨l.edge⟩ (ULift.ext _ _ l.src_eq) (ULift.ext _ _ l.tgt_eq),
    ⟨Edge.CompStruct.mk ⟨σ.simplex⟩ (ULift.ext _ _ σ.d₂) (ULift.ext _ _ σ.d₀)
      (ULift.ext _ _ σ.d₁)⟩,
    ⟨Edge.CompStruct.mk ⟨τ.simplex⟩ (ULift.ext _ _ τ.d₂) (ULift.ext _ _ τ.d₀)
      (ULift.ext _ _ τ.d₁)⟩⟩

end InfinityCat.CatTransfer
