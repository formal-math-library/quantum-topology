/-
Orbifold graph theories from a splitting of the maps of the foams.
-/
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Canon.FurtherTheorems.GeneralisedOrbifolds.GraphTheory

/-!
# Orbifold graph theories from a splitting

The values of the foamifications of all bordisms may factor through the spaces and maps of a graph
theory `Z'` of the category `C_A` of bimodules with crossings, each space of `Z'` being a retract of
the space of every skeleton.  Then the spaces of `Z'` are the colimits of the orbifold graph theory,
and every orbifold graph theory has exactly one monoidal isomorphism to `Z'`.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.SplitsThrough L Z Z'`: a splitting of the values of the
  foamifications through `Z'`.

## Main statements

* `FurtherTheorems.GeneralisedOrbifolds.exists_unique_iso_of_splitsThrough`: it gives the orbifold
  graph theory and its isomorphism to `Z'`.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ} {r r' : k}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal}

/-- The values of the foamifications split through the graph theory `Z'` of `C_A`: its spaces are
retracts of the spaces that `Z` gives to the skeleta, the value of a foamification vanishes on the
kernel of the retraction and induces the map of `Z'`, and the retractions respect unions and the
empty surface. -/
structure SplitsThrough (L : (CrossingObject.forget D).LaxMonoidal) (Z : RTTheory k θ r)
    (Z' : RTTheory k θ' r') where
  /-- The retraction. -/
  proj : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Z.obj G.surface ⟶ Z'.obj S
  /-- The inclusion. -/
  incl : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Z'.obj S ⟶ Z.obj G.surface
  /-- They form a retract. -/
  incl_proj : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), incl G ≫ proj G = 𝟙 _
  /-- The value of a foamification factors through the retraction and induces the map of `Z'`. -/
  forFoams : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
    (G : Skeleton S) (G' : Skeleton S'), ForFoams θ' L Z.map M G G' fun Ψ =>
      Ψ ≫ proj G' = proj G ≫ Z'.map M ∧ proj G ≫ incl G ≫ Ψ = Ψ
  /-- The retractions respect unions. -/
  proj_μ : ∀ {S S' : DecoratedSurface D.CrossingObject} (G : Skeleton S) (G' : Skeleton S')
    (H : Skeleton (S.sum S')),
    (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) H.triangulation
      G.triangulation G'.triangulation a b) →
    ∀ h : G.surface.sum G'.surface = H.surface,
      (proj G ⊗ₘ proj G') ≫ (Z'.μ S S').hom =
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ proj H
  /-- They respect the empty surface. -/
  proj_unit : ∀ (H : Skeleton (D := D) DecoratedSurface.empty)
    (h : DecoratedSurface.empty = H.surface),
    Z'.unit.hom = Z.unit.hom ≫ eqToHom (congrArg Z.obj h) ≫ proj H

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalCategory D.CrossingObject]
  [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject] in
/-- A skeleton of the empty surface has no points. -/
theorem empty_eq_surface (H : Skeleton (D := D) DecoratedSurface.empty) :
    DecoratedSurface.empty = H.surface := by
  have e : ∀ (m : Set (MarkedPoint C (ExtendedSurface.empty).surface)) (hf : m.Finite)
      (hi : Set.InjOn MarkedPoint.pt m),
      DecoratedSurface.empty = (⟨ExtendedSurface.empty, m, hf, hi⟩ : DecoratedSurface C) := by
    intro m hf hi
    obtain rfl : m = ∅ := Set.eq_empty_of_forall_notMem fun p _ =>
      (DecoratedSurface.isEmpty_surface_empty (C := C)).elim p.pt
    rfl
  exact e _ _ _

variable {Z : RTTheory k θ r} {Z' : RTTheory k θ' r'}

namespace SplitsThrough

variable (P : SplitsThrough L Z Z')

include P in
/-- The retractions are compatible with the foamified cylinders. -/
theorem isCocone_proj (S : DecoratedSurface D.CrossingObject) :
    IsCocone θ' L Z.map fun G : Skeleton S => P.proj G := by
  intro I hI G G' t Γ hΓ
  have hid : Z'.map I = 𝟙 (Z'.obj S) := Z'.isGraphTQFT.1.map_id S I hI
  exact (P.forFoams I G G' t Γ hΓ).1.trans (by rw [hid, Category.comp_id])

/-- The space of `Z'` is the colimit. -/
theorem existsUnique_desc
    (hskel : ∀ S : DecoratedSurface D.CrossingObject, Nonempty (Skeleton S))
    (hfoam : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'),
      ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
        (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
        IsFoamification θ' L M t Γ)
    (S : DecoratedSurface D.CrossingObject) (V : ModuleCat.{v} k)
    (g : ∀ G : Skeleton S, Z.obj G.surface ⟶ V) (hg : IsCocone θ' L Z.map g) :
    ∃! h : Z'.obj S ⟶ V, ∀ G, P.proj G ≫ h = g G := by
  obtain ⟨G₀⟩ := hskel S
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  have hid : Z'.map I = 𝟙 (Z'.obj S) := Z'.isGraphTQFT.1.map_id S I hI
  have h₀ : P.proj G₀ ≫ P.incl G₀ ≫ g G₀ = g G₀ := by
    obtain ⟨t, Γ, hΓ⟩ := hfoam I G₀ G₀
    have h := hg I hI G₀ G₀ t Γ hΓ
    have h' := (P.forFoams I G₀ G₀ t Γ hΓ).2
    dsimp only at h h'
    rw [← h, reassoc_of% h']
  refine ⟨P.incl G₀ ≫ g G₀, fun G => ?_, fun h hh => ?_⟩
  · obtain ⟨t, Γ, hΓ⟩ := hfoam I G G₀
    have h := hg I hI G G₀ t Γ hΓ
    have h' := (P.forFoams I G G₀ t Γ hΓ).1
    dsimp only at h h'
    rw [hid, Category.comp_id] at h'
    rw [← h, ← h₀, reassoc_of% h', h₀]
  · rw [← hh G₀, ← Category.assoc, P.incl_proj, Category.id_comp]

/-- The orbifold graph theory with the spaces and maps of `Z'`. -/
def theory (hL : D.IsCanonicalStructure θ' L)
    (hskel : ∀ S : DecoratedSurface D.CrossingObject, Nonempty (Skeleton S))
    (hfoam : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'),
      ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
        (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
        IsFoamification θ' L M t Γ) : OrbifoldGraphTheory hL Z where
  obj := Z'.obj
  proj := P.proj
  isCocone_proj := P.isCocone_proj
  existsUnique_desc := P.existsUnique_desc hskel hfoam
  map := Z'.map
  proj_map M G G' t Γ hΓ := (P.forFoams M G G' t Γ hΓ).1.symm
  μ := Z'.μ
  proj_μ := P.proj_μ
  unit := Z'.unit
  proj_unit := P.proj_unit

end SplitsThrough

/-- A monoidal isomorphism from a graph theory to a Reshetikhin–Turaev theory is determined, since
the vectors of the bordisms with graphs span the spaces of the latter. -/
theorem IsMonoidalIso.unique {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    [RightRigidCategory V] [Preadditive V] [Linear k V] {ϑ : 𝟭 V ≅ 𝟭 V} {d : k}
    {T : RTTheory k ϑ d} {F : DecoratedSurface V → ModuleCat.{v} k}
    {m : ∀ {S S' : DecoratedSurface V}, DecoratedCobordism S S' → (F S ⟶ F S')}
    {μ : ∀ S S' : DecoratedSurface V, F S ⊗ F S' ≅ F (S.sum S')}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ F DecoratedSurface.empty} {e e' : ∀ S, F S ≅ T.obj S}
    (h : IsMonoidalIso m μ u T.map T.μ T.unit e) (h' : IsMonoidalIso m μ u T.map T.μ T.unit e') :
    e = e' := by
  have key : ∀ {e : ∀ S, F S ≅ T.obj S}, IsMonoidalIso m μ u T.map T.μ T.unit e →
      ∀ {S : DecoratedSurface V} (M : DecoratedCobordism DecoratedSurface.empty S),
        (e S).inv.hom ((T.unit.hom ≫ T.map M).hom (1 : k)) = (u.hom ≫ m M).hom (1 : k) := by
    intro e h S M
    have e' : (T.unit.hom ≫ T.map M) ≫ (e S).inv = u.hom ≫ m M := by
      rw [Iso.comp_inv_eq, Category.assoc, h.naturality M, ← h.unit, Category.assoc]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e') (1 : k)
  funext S
  refine Iso.ext_inv (ModuleCat.hom_ext (LinearMap.ext_on_range
    (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings T.isGraphTQFT.2.1 S)
    fun M => ?_))
  exact (key h M).trans (key h' M).symm

/-- The isomorphism of the space of an orbifold graph theory with that of `Z'`, both being colimits
of the spaces of the skeleta. -/
theorem SplitsThrough.exists_iso {hL : D.IsCanonicalStructure θ' L} (P : SplitsThrough L Z Z')
    (O : OrbifoldGraphTheory hL Z)
    (hskel : ∀ S : DecoratedSurface D.CrossingObject, Nonempty (Skeleton S))
    (hfoam : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'),
      ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
        (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
        IsFoamification θ' L M t Γ) (S : DecoratedSurface D.CrossingObject) :
    ∃ e : O.obj S ≅ Z'.obj S, ∀ G : Skeleton S, O.proj G ≫ e.hom = P.proj G := by
  obtain ⟨f, hf, -⟩ := O.existsUnique_desc S (Z'.obj S) _ (P.isCocone_proj S)
  obtain ⟨g, hg, -⟩ := P.existsUnique_desc hskel hfoam S (O.obj S) _ (O.isCocone_proj S)
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · refine (O.existsUnique_desc S (O.obj S) _ (O.isCocone_proj S)).unique (fun G => ?_)
      fun G => Category.comp_id _
    rw [← Category.assoc, hf, hg]
  · refine (P.existsUnique_desc hskel hfoam S (Z'.obj S) _ (P.isCocone_proj S)).unique
      (fun G => ?_) fun G => Category.comp_id _
    rw [← Category.assoc, hg, hf]

/-- **The orbifold graph theory from a splitting.**  If the values of the foamifications split
through the graph theory `Z'` of the category of bimodules with crossings, and every surface has a
skeleton, every union one made of two, and every bordism a foamification between any skeleta, then
an orbifold graph theory exists, and every one has exactly one monoidal isomorphism to `Z'`. -/
theorem exists_unique_iso_of_splitsThrough (hL : D.IsCanonicalStructure θ' L)
    (P : SplitsThrough L Z Z')
    (hskel : ∀ S : DecoratedSurface D.CrossingObject, Nonempty (Skeleton S))
    (hsum : ∀ S S' : DecoratedSurface D.CrossingObject, ∃ (G : Skeleton S) (G' : Skeleton S')
      (H : Skeleton (S.sum S')), (∃ a b, OrderedTriangulation.IsSum (X := S.surface)
        (Y := S'.surface) H.triangulation G.triangulation G'.triangulation a b) ∧
        G.surface.sum G'.surface = H.surface)
    (hfoam : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'),
      ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
        (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
        IsFoamification θ' L M t Γ) :
    Nonempty (OrbifoldGraphTheory hL Z) ∧
      ∀ O : OrbifoldGraphTheory hL Z, ∃! e : ∀ S, O.obj S ≅ Z'.obj S,
        IsMonoidalIso O.map O.μ O.unit Z'.map Z'.μ Z'.unit e := by
  refine ⟨⟨P.theory hL hskel hfoam⟩, fun O => ?_⟩
  choose e he using P.exists_iso O hskel hfoam
  have hproj : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S),
      O.proj G = P.proj G ≫ (e S).inv := fun G => (Iso.eq_comp_inv _).2 (he _ G)
  have hsplit : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S),
      ((e S).hom ≫ P.incl G) ≫ O.proj G = 𝟙 _ := fun {S} G => by
    rw [hproj, Category.assoc, ← Category.assoc (P.incl G), P.incl_proj, Category.id_comp,
      Iso.hom_inv_id]
  have hepi : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Epi (O.proj G) :=
    fun G => (SplitEpi.mk _ (hsplit G)).epi
  have hmono : IsMonoidalIso O.map O.μ O.unit Z'.map Z'.μ Z'.unit e := by
    refine ⟨fun {S S'} M => ?_, fun S S' => ?_, ?_⟩
    · obtain ⟨G⟩ := hskel S
      obtain ⟨G'⟩ := hskel S'
      obtain ⟨t, Γ, hΓ⟩ := hfoam M G G'
      have hM := O.proj_map M G G' t Γ hΓ
      have hP := (P.forFoams M G G' t Γ hΓ).1
      dsimp only at hM hP
      have := hepi G
      rw [← cancel_epi (O.proj G), ← Category.assoc, hM, Category.assoc, he, hP, ← Category.assoc,
        he]
    · obtain ⟨G, G', H, hGH, h⟩ := hsum S S'
      have : Epi (O.proj G ⊗ₘ O.proj G') :=
        (SplitEpi.mk (((e S).hom ≫ P.incl G) ⊗ₘ ((e S').hom ≫ P.incl G')) (by
          rw [tensorHom_comp_tensorHom, hsplit, hsplit, id_tensorHom_id])).epi
      rw [← cancel_epi (O.proj G ⊗ₘ O.proj G'), ← Category.assoc, O.proj_μ G G' H hGH h,
        Category.assoc, Category.assoc, he, ← P.proj_μ G G' H hGH h, ← Category.assoc,
        tensorHom_comp_tensorHom, he, he]
    · obtain ⟨H⟩ := hskel DecoratedSurface.empty
      rw [O.proj_unit H (empty_eq_surface H), P.proj_unit H (empty_eq_surface H), Category.assoc,
        Category.assoc, he]
  exact ⟨e, hmono, fun e' he' => IsMonoidalIso.unique he' hmono⟩

end FurtherTheorems.GeneralisedOrbifolds
