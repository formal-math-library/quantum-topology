import Canon.DefectTQFT.Orbifold.Theory
import Canon.Lemmas.FurtherTheory.DefectMap.Reflect

/-!
# Orbifold data along morphisms of defect data

A morphism of defect data changes the labels of the decorated duals.  If a theory on the source
agrees with one on the target on these duals, an orbifold datum of the first is one of the second,
and it has the same orbifold theories.

* `FurtherTheory.DefectMap.labels h A`: the labels.
* `FurtherTheory.DefectMap.Comparison`: agreement of two theories on the duals.
* `FurtherTheory.DefectMap.Comparison.datum`: the orbifold datum.
* `FurtherTheory.DefectMap.Comparison.isOrbifoldTheory`: its orbifold theories.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
open Functor.LaxMonoidal

noncomputable section

universe u w

namespace FurtherTheory.DefectMap

section Labels

variable {n : ℕ} {D D' : DefectData.{u} n} (h : DefectMap D D') (A : OrbifoldLabels D)

/-- The images of the labels `A`. -/
def labels : OrbifoldLabels D' :=
  .mk (fun j => h.label _ (A.label j)) (h.label 0 A.pos) (h.label 0 A.neg)

/-- The image of a label with its index. -/
def sigmaLabel (x : Σ i, D.Label i) : Σ i, D'.Label i :=
  ⟨x.1, h.label x.1 x.2⟩

/-- The labels of the strata of a dual are the images of those for `A`. -/
theorem stratum_labels (p : ℕ) (ε : ℤˣ) :
    (h.labels A).stratum p ε = h.sigmaLabel (A.stratum p ε) := by
  unfold OrbifoldLabels.stratum
  split_ifs <;> rfl

/-- The decorated dual for the images of the labels. -/
theorem dualComplex_labels (c : ℕ) {N : ℕ} (K : PreAbstractSimplicialComplex (Fin N))
    (sign : Finset (Fin N) → ℤˣ) :
    (h.labels A).dualComplex c K sign = (A.dualComplex c K sign).mapLabel h.label := by
  have hl : ∀ s, (h.labels A).dualLabel c K sign s =
      (A.dualLabel c K sign s).map
        fun x => (⟨x.1, h.label x.1 x.2⟩ : Σ i, D'.Label i) := fun s => by
    unfold OrbifoldLabels.dualLabel
    split_ifs
    · exact congrArg some (h.stratum_labels A _ _)
    · rfl
  exact StratifiedComplex.ext (funext hl) (funext fun s =>
    topOrient_mapLabel h.label c hl (g := fun u => endFactor n c (dualCell (chainOf N u)).card *
      dualOrientation sign ((u.sort (· ≤ ·)).map (vertexSetOf N))) (fun _ _ => rfl) s)

end Labels

variable {m : ℕ} {D D' : DefectData.{u} (m + 1)} {k : Type w} [Field k]

/-- The theories `Z` and `Z'` agree on the decorated duals for the labels `A`: isomorphisms of the
spaces of all objects, compatible with products and renamings, identify the values on all bordisms
whose complexes are such duals. -/
structure Comparison (h : DefectMap D D') (A : OrbifoldLabels D) (Z : DefectObj D ⥤ ModuleCat.{w} k)
    [Z.Braided] (Z' : DefectObj D' ⥤ ModuleCat.{w} k) [Z'.Braided] where
  /-- The isomorphisms. -/
  iso : ∀ X : DefectObj D, Z.obj X ≅ Z'.obj (h.functor.obj X)
  map_dual : ∀ {X Y : DefectObj D} (W : DefectBordism X Y) {N : ℕ}
    (K : PreAbstractSimplicialComplex (Fin N)) (sign : Finset (Fin N) → ℤˣ),
    W.complex = A.dualComplex 0 K sign →
      Z.map W.toHom ≫ (iso Y).hom = (iso X).hom ≫ Z'.map (h.functor.map W.toHom)
  map_rename : ∀ {X Y : DefectObj D} (f : ℕ → ℕ) (hf : Set.InjOn f X.complex.vertices)
    (hY : Y.complex = X.complex.map f),
    Z.map (DefectObj.renameHom f hf hY) ≫ (iso Y).hom =
      (iso X).hom ≫ Z'.map (h.functor.map (DefectObj.renameHom f hf hY))
  unit : ε Z ≫ (iso (𝟙_ (DefectObj D))).hom = ε Z' ≫ Z'.map (ε h.functor)
  tensor : ∀ X Y : DefectObj D, μ Z X Y ≫ (iso (X ⊗ Y)).hom =
    ((iso X).hom ⊗ₘ (iso Y).hom) ≫ μ Z' _ _ ≫ Z'.map (μ h.functor X Y)

/-- A theory agrees with its pullback. -/
def Comparison.refl (h : DefectMap D D') (A : OrbifoldLabels D)
    (Z' : DefectObj D' ⥤ ModuleCat.{w} k) [Z'.Braided] :
    Comparison h A (h.functor ⋙ Z') Z' where
  iso _ := Iso.refl _
  map_dual _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  map_rename _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  unit := (Category.comp_id _).trans (Functor.LaxMonoidal.comp_ε _ _)
  tensor _ _ := (Category.comp_id _).trans ((Functor.LaxMonoidal.comp_μ _ _ _ _).trans
    ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)))

namespace Comparison

variable {h : DefectMap D D'} {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]
  {Z' : DefectObj D' ⥤ ModuleCat.{w} k} [Z'.Braided] (A : OrbifoldDatum Z)
  (e : Comparison h A.toOrbifoldLabels Z Z')

include e in
/-- An orbifold datum of `Z` is one of `Z'`. -/
theorem exists_datum :
    ∃ A' : OrbifoldDatum Z', A'.toOrbifoldLabels = h.labels A.toOrbifoldLabels := by
  refine ⟨⟨h.labels A.toOrbifoldLabels, fun ε v hv => ?_, fun S hS hS' ε => ?_⟩, rfl⟩
  · rw [OrbifoldLabels.sphereComplex, dualComplex_labels] at hv ⊢
    exact (A.isModelledAt ε v ((vertices_mapLabel h.label _).subset hv)).mapLabel _ h.mk_mapLabel
  · obtain ⟨E, B, B', hE, hB, hBo, hB', hBo', hZ⟩ := A.map_move S hS hS' ε
    refine ⟨h.obj E, h.bordism B, h.bordism B', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg _ hE).trans (h.dualComplex_labels _ _ _ _).symm
    · exact (congrArg _ hB).trans (h.dualComplex_labels _ _ _ _).symm
    · exact hBo.mono (vertices_mapLabel h.label _).subset
    · exact (congrArg _ hB').trans (h.dualComplex_labels _ _ _ _).symm
    · exact hBo'.mono (vertices_mapLabel h.label _).subset
    · have h₁ := e.map_dual B _ _ hB
      have h₂ := e.map_dual B' _ _ hB'
      rw [hZ] at h₁
      exact (cancel_epi (e.iso (𝟙_ (DefectObj D))).hom).1 (h₁.symm.trans h₂)

include e in
/-- An orbifold theory of a datum of `Z` is one of the same datum of `Z'`. -/
theorem isOrbifoldTheory {A' : OrbifoldDatum Z'}
    (hA' : A'.toOrbifoldLabels = h.labels A.toOrbifoldLabels)
    {T : BordismB.TQFT m (ModuleCat.{w} k)} (hT : IsOrbifoldTheory A T) :
    IsOrbifoldTheory A' T := by
  obtain ⟨A', hm, hmove⟩ := A'
  obtain rfl : A' = h.labels A.toOrbifoldLabels := hA'
  obtain ⟨Δ, ι, h1, h2, h3, h4, h5⟩ := hT
  have hnat : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      (t : BordismTriangulation W τ₁ τ₂), Z.map (Δ.bordism t).toHom ≫ (e.iso _).hom =
        (e.iso _).hom ≫ Z'.map (h.functor.map (Δ.bordism t).toHom) := fun t =>
    e.map_dual _ _ _ (Δ.bordism_complex t)
  have heq : ∀ {X Y : DefectObj D} (hXY : X = Y), Z.map (eqToHom hXY) ≫ (e.iso Y).hom =
      (e.iso X).hom ≫ Z'.map (eqToHom (congrArg h.functor.obj hXY)) := by
    rintro X _ rfl
    simp
  refine ⟨⟨fun τ => h.obj (Δ.obj τ), fun τ => ?_, fun t => h.bordism (Δ.bordism t), fun t => ?_,
    fun t => Δ.bordism_inMap t, fun t => Δ.bordism_outMap t⟩, fun τ => ι τ ≫ (e.iso _).hom, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact (congrArg _ (Δ.obj_complex τ)).trans (h.dualComplex_labels _ _ _ _).symm
  · exact (congrArg _ (Δ.bordism_complex t)).trans (h.dualComplex_labels _ _ _ _).symm
  · intro X τ W t hW
    obtain ⟨hinj, hran⟩ := h1 W t hW
    refine ⟨(e.iso _).toLinearEquiv.injective.comp hinj, ?_⟩
    have hn := congrArg (fun g => LinearMap.range g.hom) (hnat t)
    simp only [ModuleCat.hom_comp, LinearMap.range_comp] at hn
    refine ((LinearMap.range_comp _ _).trans ((congrArg _ hran).trans hn)).trans ?_
    rw [show LinearMap.range (e.iso (Δ.obj τ)).hom.hom = ⊤ from
      LinearMap.range_eq_top.2 (e.iso (Δ.obj τ)).toLinearEquiv.surjective, Submodule.map_top]
    rfl
  · intro X τ τ' W t hW
    show (ι τ ≫ (e.iso _).hom) ≫ Z'.map (h.functor.map (Δ.bordism t).toHom) =
      ι τ' ≫ (e.iso _).hom
    rw [Category.assoc, ← hnat, ← Category.assoc, h2 W t hW]
  · intro X Y W τ₁ τ₂ t
    show T.map _ ≫ ι τ₂ ≫ (e.iso _).hom =
      (ι τ₁ ≫ (e.iso _).hom) ≫ Z'.map (h.functor.map (Δ.bordism t).toHom)
    rw [← Category.assoc, h3 t, Category.assoc, hnat, Category.assoc]
  · intro τ
    obtain ⟨hτ, hε⟩ := h4 τ
    refine ⟨congrArg h.obj hτ, ?_⟩
    have hid : ε h.functor = 𝟙 (𝟙_ (DefectObj D')) := objIso_self_hom rfl
    have hu := (e.unit.trans (congrArg (ε Z' ≫ ·) (congrArg Z'.map hid))).trans
      ((congrArg (ε Z' ≫ ·) (Z'.map_id _)).trans (Category.comp_id _))
    show ε T.toFunctor ≫ ι τ ≫ (e.iso _).hom =
      ε Z' ≫ Z'.map (eqToHom (congrArg h.functor.obj hτ))
    rw [← Category.assoc, hε, Category.assoc, heq, ← Category.assoc, hu]
    rfl
  · intro X Y τ₁ τ₂ τ f₁ f₂ hτ
    obtain ⟨hf, hN, hμ⟩ := h5 f₁ f₂ hτ
    have hc := h.complex_tensor (Δ.obj τ₁) (Δ.obj τ₂)
    have hf' : Set.InjOn (sumBarycentre f₁ f₂)
        (h.obj (Δ.obj τ₁) ⊗ h.obj (Δ.obj τ₂)).complex.vertices := by
      rw [← hc]
      exact (vertices_mapLabel h.label (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex).symm ▸ hf
    have hN' : (h.obj (Δ.obj τ)).complex = (h.obj (Δ.obj τ₁) ⊗ h.obj (Δ.obj τ₂)).complex.map
        (sumBarycentre f₁ f₂) := by
      rw [← hc]
      exact (congrArg _ hN).trans (map_mapLabel h.label _ _).symm
    refine ⟨hf', hN', ?_⟩
    have hr : μ h.functor (Δ.obj τ₁) (Δ.obj τ₂) ≫
        h.functor.map (DefectObj.renameHom (sumBarycentre f₁ f₂) hf hN) =
          DefectObj.renameHom (sumBarycentre f₁ f₂) hf' hN' := by
      rw [map_renameHom]
      exact DefectObj.renameHom_comp _ _ _ _
    have hr' := (Z'.map_comp _ _).symm.trans (congrArg Z'.map hr)
    refine Eq.trans ?_ (congrArg (fun g => ((ι τ₁ ≫ (e.iso _).hom) ⊗ₘ (ι τ₂ ≫ (e.iso _).hom)) ≫
      μ Z' (h.functor.obj _) (h.functor.obj _) ≫ g) hr')
    show μ T.toFunctor X Y ≫ ι τ ≫ (e.iso _).hom = _
    rw [← Category.assoc, hμ, Category.assoc, Category.assoc, e.map_rename,
      ← Category.assoc (μ Z _ _), e.tensor, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rfl

omit A e in
/-- An orbifold datum of `Z'` whose labels come from labels `L` of an injective morphism is one of
`Z`. -/
theorem exists_datum_of_labels (hf : ∀ i, Function.Injective (h.label i)) {L : OrbifoldLabels D}
    (e : Comparison h L Z Z') {A' : OrbifoldDatum Z'} (hA' : A'.toOrbifoldLabels = h.labels L) :
    ∃ A : OrbifoldDatum Z, A.toOrbifoldLabels = L := by
  obtain ⟨A', hm, hmove⟩ := A'
  obtain rfl : A' = h.labels L := hA'
  refine ⟨⟨L, fun ε v hv => ?_, fun S hS hS' ε => ?_⟩, rfl⟩
  · refine isModelledAt_of_mapLabel hf h.mk_mapLabel ?_
    have h' := hm ε v
    rw [OrbifoldLabels.sphereComplex, dualComplex_labels, vertices_mapLabel] at h'
    exact h' hv
  · obtain ⟨E', B₁, B₂, hE, hB₁, ho₁, hB₂, ho₂, hZ⟩ := hmove S hS hS' ε
    obtain ⟨E, hE₀, rfl⟩ := h.exists_obj_eq hf (hE.trans (h.dualComplex_labels _ _ _ _))
    obtain ⟨C₁, hC₁, rfl⟩ := h.exists_bordism_eq hf (X := 𝟙_ (DefectObj D)) (Y := E) (W' := B₁)
      (hB₁.trans (h.dualComplex_labels _ _ _ _))
    obtain ⟨C₂, hC₂, rfl⟩ := h.exists_bordism_eq hf (X := 𝟙_ (DefectObj D)) (Y := E) (W' := B₂)
      (hB₂.trans (h.dualComplex_labels _ _ _ _))
    refine ⟨E, C₁, C₂, hE₀, hC₁, ho₁.mono (vertices_mapLabel h.label _).superset, hC₂,
      ho₂.mono (vertices_mapLabel h.label _).superset, ?_⟩
    have h₁ := e.map_dual C₁ _ _ hC₁
    have h₂ := e.map_dual C₂ _ _ hC₂
    exact (cancel_mono (e.iso E).hom).1 (h₁.trans ((congrArg (_ ≫ ·) hZ).trans h₂.symm))

end Comparison

end FurtherTheory.DefectMap
