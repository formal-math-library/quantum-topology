/-
A splitting of the maps of the foams that respects unions.
-/
import Canon.DGGPR.StateSpace.Proofs.Bichrome.Forms
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Calculus
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.FromSplitting
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Union

/-!
# The splitting respects unions

The values of the foamifications factor through the spaces and maps of a graph theory `Z'` of the
category `C_A` of bimodules with crossings, by a retraction of the space of every skeleton onto the
space of `Z'`.  The union of two foams is a foam, so these retractions respect unions and the empty
surface up to one common factor.

## Main statements

* `FurtherTheorems.GeneralisedOrbifolds.exists_splitsThrough`: after a change by this factor they
  respect both.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A cobordism without points of weight `0` is a mapping cylinder of every diffeomorphism. -/
private theorem isMappingCylinder_of_isEmpty {S S' : DecoratedSurface C}
    (M : DecoratedCobordism S S') [IsEmpty M.toBordismB.carrier] (h : M.weight = 0)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier) : M.IsMappingCylinder f := by
  have h0 : IsEmpty S'.surface.carrier := ⟨fun x => isEmptyElim (M.toBordismB.outEnd x)⟩
  have h0' : IsEmpty S.surface.carrier := ⟨fun x => isEmptyElim (M.toBordismB.inEnd x)⟩
  have h1 : IsEmpty (Set.Icc (0 : ℝ) 1 × S'.surface.carrier) := inferInstance
  refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x }, ?_, ?_, h⟩
  · exact ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _, 1, one_pos,
      fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩
  · refine Prod.ext ?_ ?_
    · ext z
      exact isEmptyElim z.1
    · ext w
      exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)

end DGGPR.DecoratedCobordism

namespace DefectTQFT

variable {k : Type v} [Field k]

/-- A map between lines is a multiple of a given isomorphism. -/
private theorem exists_eq_smul_of_iso {V W : ModuleCat.{v} k} (e : 𝟙_ (ModuleCat.{v} k) ≅ V)
    (i : V ≅ W) (f : V ⟶ W) : ∃ c : k, f = c • i.hom := by
  refine ⟨(e.hom ≫ f ≫ i.inv ≫ e.inv).hom (1 : k), ?_⟩
  have h : e.hom ≫ f ≫ i.inv ≫ e.inv = (e.hom ≫ f ≫ i.inv ≫ e.inv).hom (1 : k) • 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
  have h' := congrArg (fun g => e.inv ≫ g ≫ e.hom ≫ i.hom) h
  simpa using h'

/-- Scalars pass a tensor product of maps. -/
private theorem smul_tensorHom_smul {V V' W W' : ModuleCat.{v} k} (a b : k) (f : V ⟶ V')
    (g : W ⟶ W') : (a • f) ⊗ₘ (b • g) = (a * b) • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- The unit condition of a theory at a cobordism without points. -/
private theorem RTTheory.map_of_isEmpty (Z : RTTheory k θ r) {A B X Y : DecoratedSurface C}
    (hA : DecoratedSurface.empty = A) (hB : DecoratedSurface.empty = B) (hX : A.sum B = X)
    (hY : DecoratedSurface.empty = Y) (M : DecoratedCobordism X Y) [IsEmpty M.toBordismB.carrier]
    (hM : M.weight = 0) :
    ((Z.unit.hom ≫ eqToHom (congrArg Z.obj hA)) ⊗ₘ (Z.unit.hom ≫ eqToHom (congrArg Z.obj hB))) ≫
        (Z.μ A B).hom ≫ eqToHom (congrArg Z.obj hX) ≫ Z.map M =
      (λ_ (𝟙_ (ModuleCat.{v} k))).hom ≫ Z.unit.hom ≫ eqToHom (congrArg Z.obj hY) := by
  subst hA hB hX hY
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have h := Z.isGraphTQFT.1.left_unitality _ M (M.isMappingCylinder_of_isEmpty hM _)
  rw [← leftUnitor_naturality, h, ← Category.assoc (_ ◁ _), ← tensorHom_def']

/-- Maps to a tensor product of two spaces agree if they agree after the maps of all cobordisms into
the empty surface. -/
private theorem RTTheory.hom_ext_tensor (Z : RTTheory k θ r) {S S' : DecoratedSurface C}
    {X : ModuleCat.{v} k} {f g : X ⟶ Z.obj S ⊗ Z.obj S'}
    (h : ∀ (M : DecoratedCobordism S DecoratedSurface.empty)
      (M' : DecoratedCobordism S' DecoratedSurface.empty),
      f ≫ (Z.map M ⊗ₘ Z.map M') = g ≫ (Z.map M ⊗ₘ Z.map M')) : f = g := by
  have hsep : ∀ (T : DecoratedSurface C) (x : Z.obj T), (∀ a ∈ Set.range fun M :
      DecoratedCobordism T DecoratedSurface.empty => (Z.map M ≫ Z.unit.inv).hom, a x = 0) →
      x = 0 := fun T x hx =>
    SkeinStructure.GraphBasis.IsUniversalConstruction.separates Z.isGraphTQFT.2.1 x fun N => by
      have h0 := congrArg Z.unit.hom.hom (hx _ ⟨N, rfl⟩)
      simpa using h0
  refine ModuleCat.hom_ext (LinearMap.ext fun z => sub_eq_zero.1
    (Canon.FillingKernel.eq_zero_of_forall_map (hsep S) (hsep S') ?_))
  rintro _ ⟨M, rfl⟩ _ ⟨M', rfl⟩
  have e : TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Z.map M ≫ Z.unit.inv).hom
      (Z.map M' ≫ Z.unit.inv).hom) = TensorProduct.lift ((LinearMap.mul k k).compl₁₂
        Z.unit.inv.hom Z.unit.inv.hom) ∘ₗ (Z.map M ⊗ₘ Z.map M').hom :=
    TensorProduct.ext' fun _ _ => rfl
  have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h M M')) z
  rw [e, LinearMap.comp_apply, map_sub]
  exact (congrArg _ (sub_eq_zero.2 h')).trans (map_zero _)

end DefectTQFT

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ} {r r' : k}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal}

/-- The foam of a graph is a foamification of the bordism with this graph. -/
theorem IsDrawnFoam.isFoamification {S S' : DecoratedSurface D.CrossingObject}
    {G : Skeleton S} {G' : Skeleton S'} {W : BordismB S.surface S'.surface}
    {t : BordismTriangulation W G.triangulation G'.triangulation}
    {R : CobordismGraph (S := S) (S' := S') W}
    {Γ : CobordismGraph (S := G.surface) (S' := G'.surface) W} (h : IsDrawnFoam L t R Γ)
    (hL : D.IsCanonicalStructure θ' L) (n : ℤ) :
    IsFoamification θ' L (⟨W, R, n⟩ : DecoratedCobordism S S') t Γ :=
  isFoamification_iff.2 ⟨hL, R, isEqualInCalculus_equivalence.refl _, h⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalCategory D.CrossingObject]
  [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject] in
/-- The 3-strata of a bordism without points have no weight. -/
private theorem volumeFactor_of_isEmpty {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')
    [IsEmpty W.carrier] : D.volumeFactor t = 1 := by
  have : IsEmpty (Fin t.toTriangulation.numVertices) := ⟨fun v =>
    isEmptyElim (t.toTriangulation.toHomeomorph (t.toTriangulation.complex.vertex v))⟩
  simp [volumeFactor]

section Factor

variable {Z : RTTheory k θ r} {Z' : RTTheory k θ' r'}
  {P : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Z.obj G.surface ⟶ Z'.obj S}
  {J : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Z'.obj S ⟶ Z.obj G.surface}
  (hJP : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), J G ≫ P G = 𝟙 _)
  (hfoams : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
    (G : Skeleton S) (G' : Skeleton S'),
    ForFoams θ' L Z.map M G G' fun Ψ => Ψ ≫ P G' = P G ≫ Z'.map M)

include hJP in
/-- The retraction of the line of the empty surface is an isomorphism. -/
private theorem proj_comp_incl_of_empty (E : Skeleton (D := D) DecoratedSurface.empty) :
    P E ≫ J E = 𝟙 _ := by
  let i := Z.unit ≪≫ eqToIso (congrArg Z.obj (empty_eq_surface E))
  let j := i.symm ≪≫ Z'.unit
  obtain ⟨a, ha⟩ := exists_eq_smul_of_iso i j (P E)
  obtain ⟨b, hb⟩ := exists_eq_smul_of_iso Z'.unit j.symm (J E)
  have h := congrArg (fun f => j.hom ≫ f ≫ j.inv) (hJP E)
  rw [ha, hb] at h ⊢
  simpa [smul_smul, mul_comm] using h

include hJP hfoams in
/-- The value of a foamification of a bordism into the empty surface. -/
private theorem eq_of_empty {S : DecoratedSurface D.CrossingObject}
    (M : DecoratedCobordism S DecoratedSurface.empty) (G : Skeleton S)
    (E : Skeleton (D := D) DecoratedSurface.empty) :
    ForFoams θ' L Z.map M G E fun Ψ => Ψ = P G ≫ Z'.map M ≫ J E := by
  intro t Γ hΓ
  have h := hfoams M G E t Γ hΓ
  dsimp only at h ⊢
  rw [← reassoc_of% h, proj_comp_incl_of_empty hJP, Category.comp_id]

include hJP hfoams in
/-- The graph on the foam has the same map. -/
private theorem map_eq_of_isDrawnFoam {S S' : DecoratedSurface D.CrossingObject}
    {G : Skeleton S} {G' : Skeleton S'} {M : DecoratedCobordism S S'}
    {t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation}
    {Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB}
    {R : CobordismGraph (S := S) (S' := S') M.toBordismB}
    (h : IsFoamification θ' L M t Γ) (hR : IsDrawnFoam L t R Γ) :
    Z'.map (⟨M.toBordismB, R, M.weight⟩ : DecoratedCobordism S S') = Z'.map M := by
  have h₁ := hfoams M G G' t Γ h
  have h₂ := hfoams ⟨M.toBordismB, R, M.weight⟩ G G' t Γ
    (hR.isFoamification (isFoamification_iff.1 h).1 M.weight)
  dsimp only at h₁ h₂
  have h₃ := congrArg (fun f => J G ≫ f) (h₂.symm.trans h₁)
  simpa [reassoc_of% hJP G] using h₃

include hJP hfoams in
/-- The maps of the foams of a union of two bordisms into the empty surface. -/
private theorem tensor_proj_map {S₁ S₂ : DecoratedSurface D.CrossingObject} {G₁ : Skeleton S₁}
    {G₂ : Skeleton S₂} {H : Skeleton (S₁.sum S₂)}
    {E₁ E₂ : Skeleton (D := D) DecoratedSurface.empty}
    {E : Skeleton (D := D) (DecoratedSurface.empty.sum DecoratedSurface.empty)}
    (hH : ∃ a b, OrderedTriangulation.IsSum (X := S₁.surface) (Y := S₂.surface) H.triangulation
      G₁.triangulation G₂.triangulation a b)
    (e : G₁.surface.sum G₂.surface = H.surface) (e' : E₁.surface.sum E₂.surface = E.surface)
    (hfoam : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'),
      ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
        (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
        IsFoamification θ' L M t Γ)
    (M₁ : DecoratedCobordism S₁ DecoratedSurface.empty)
    (M₂ : DecoratedCobordism S₂ DecoratedSurface.empty) :
    ((P G₁ ≫ Z'.map M₁ ≫ J E₁) ⊗ₘ (P G₂ ≫ Z'.map M₂ ≫ J E₂)) ≫ (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj e') ≫ P E =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) ≫ P H ≫ (Z'.μ _ _).inv ≫
        (Z'.map M₁ ⊗ₘ Z'.map M₂) ≫ (Z'.μ _ _).hom := by
  obtain ⟨t₁, Γ₁, h₁⟩ := hfoam M₁ G₁ E₁
  obtain ⟨t₂, Γ₂, h₂⟩ := hfoam M₂ G₂ E₂
  obtain ⟨hL, R₁, -, hR₁⟩ := isFoamification_iff.1 h₁
  obtain ⟨-, R₂, -, hR₂⟩ := isFoamification_iff.1 h₂
  obtain ⟨t, R, Γ, hR, hv, hu⟩ := exists_isDrawnFoam_union L Z (H' := E) hH e e' hR₁ hR₂
  obtain ⟨hu, hΓ⟩ := hu M₁.weight M₂.weight
  let X : DecoratedCobordism (S₁.sum S₂) (DecoratedSurface.empty.sum DecoratedSurface.empty) :=
    ⟨M₁.toBordismB.sum M₂.toBordismB, R, M₁.weight + M₂.weight⟩
  have e₁ := eq_of_empty hJP hfoams M₁ G₁ E₁ t₁ Γ₁ h₁
  have e₂ := eq_of_empty hJP hfoams M₂ G₂ E₂ t₂ Γ₂ h₂
  have e₃ : (D.volumeFactor t • Z.map (⟨M₁.toBordismB.sum M₂.toBordismB, Γ,
      M₁.weight + M₂.weight⟩ : DecoratedCobordism H.surface E.surface)) ≫ P E = P H ≫ Z'.map X :=
    hfoams X H E t Γ (hR.isFoamification hL (M₁.weight + M₂.weight))
  have hμ := Z'.isGraphTQFT.1.μ_natural _ _ X hu
  dsimp only at e₁ e₂ hμ
  rw [map_eq_of_isDrawnFoam hJP hfoams h₁ hR₁, map_eq_of_isDrawnFoam hJP hfoams h₂ hR₂] at hμ
  rw [hμ, Iso.inv_hom_id_assoc, ← e₁, ← e₂, smul_tensorHom_smul, ← hv, Linear.smul_comp,
    ← Category.assoc (Z.μ _ _).hom, ← Category.assoc, hΓ, ← Linear.smul_comp, ← Linear.comp_smul,
    ← Linear.comp_smul]
  exact (Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _)
    ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) e₃)))

include hJP hfoams in
/-- The retractions respect unions up to one factor. -/
private theorem exists_factor
    (hsum : ∀ S S' : DecoratedSurface D.CrossingObject, ∃ (G : Skeleton S) (G' : Skeleton S')
      (H : Skeleton (S.sum S')), (∃ a b, OrderedTriangulation.IsSum (X := S.surface)
        (Y := S'.surface) H.triangulation G.triangulation G'.triangulation a b) ∧
        G.surface.sum G'.surface = H.surface)
    (hfoam : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'),
      ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
        (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
        IsFoamification θ' L M t Γ) :
    ∃ c : k, ∀ {S S' : DecoratedSurface D.CrossingObject} (G : Skeleton S) (G' : Skeleton S')
      (H : Skeleton (S.sum S')),
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) H.triangulation
        G.triangulation G'.triangulation a b) →
      ∀ h : G.surface.sum G'.surface = H.surface,
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ P H =
          c • (P G ⊗ₘ P G') ≫ (Z'.μ S S').hom := by
  obtain ⟨E₁, E₂, E, -, e'⟩ := hsum DecoratedSurface.empty DecoratedSurface.empty
  obtain ⟨c, hc⟩ := exists_eq_smul_of_iso ((λ_ _).symm ≪≫ (Z'.unit ⊗ᵢ Z'.unit)) (Z'.μ _ _)
    ((J E₁ ⊗ₘ J E₂) ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e') ≫ P E)
  refine ⟨c, fun {S S'} G G' H hH h => ?_⟩
  suffices hs : (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ P H ≫ (Z'.μ S S').inv =
      c • (P G ⊗ₘ P G') by
    rw [← Linear.smul_comp, ← hs]
    simp
  refine Z'.hom_ext_tensor fun M M' => ?_
  have hM := tensor_proj_map hJP hfoams hH h e' hfoam M M'
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, hc,
    Linear.comp_smul, Linear.comp_smul] at hM
  rw [← cancel_mono (Z'.μ _ _).hom]
  simpa only [Linear.smul_comp, Category.assoc] using hM.symm

include hJP hfoams in
/-- The scalars by which the retractions of the line of the empty surface differ from the unit of
`Z'` are all the same product. -/
private theorem eq_of_unit_proj {c : k} {E₁ E₂ : Skeleton (D := D) DecoratedSurface.empty}
    {E : Skeleton (D := D) (DecoratedSurface.empty.sum DecoratedSurface.empty)}
    (e : E₁.surface.sum E₂.surface = E.surface)
    (hc : (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) ≫ P E =
      c • (P E₁ ⊗ₘ P E₂) ≫ (Z'.μ _ _).hom)
    (hfoam : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'),
      ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
        (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
        IsFoamification θ' L M t Γ)
    {s : Skeleton (D := D) DecoratedSurface.empty → k}
    (hs : ∀ G, Z.unit.hom ≫ eqToHom (congrArg Z.obj (empty_eq_surface G)) ≫ P G =
      s G • Z'.unit.hom) (G : Skeleton (D := D) DecoratedSurface.empty) :
    s G = c * (s E₁ * s E₂) := by
  let M : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty :
    DecoratedSurface D.CrossingObject) DecoratedSurface.empty := DecoratedCobordism.ofIsEmpty _ _ 0
  obtain ⟨t, Γ, hΓ⟩ := hfoam M E G
  have h₁ := eq_of_empty hJP hfoams M E G t Γ hΓ
  dsimp only at h₁
  have : IsEmpty M.toBordismB.carrier := DecoratedCobordism.isEmpty_carrier_ofIsEmpty _ _ _
  rw [volumeFactor_of_isEmpty, one_smul] at h₁
  have h₂ := Z.map_of_isEmpty (empty_eq_surface E₁) (empty_eq_surface E₂) e (empty_eq_surface G)
    (⟨M.toBordismB, Γ, M.weight⟩ : DecoratedCobordism E.surface G.surface) rfl
  have h₃ := Z'.map_of_isEmpty rfl rfl rfl rfl M rfl
  rw [h₁] at h₂
  have h₄ : s G • ((λ_ _).hom ≫ Z'.unit.hom) = (c * (s E₁ * s E₂)) • ((λ_ _).hom ≫ Z'.unit.hom) :=
    calc _ = ((λ_ _).hom ≫ Z.unit.hom ≫ eqToHom (congrArg Z.obj (empty_eq_surface G))) ≫ P G := by
          simp [hs]
      _ = ((Z.unit.hom ≫ eqToHom (congrArg Z.obj (empty_eq_surface E₁))) ⊗ₘ
            (Z.unit.hom ≫ eqToHom (congrArg Z.obj (empty_eq_surface E₂)))) ≫
              ((Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) ≫ P E) ≫ Z'.map M := by
          simp [← h₂, hJP]
      _ = _ := by
          rw [hc, Linear.smul_comp, Linear.comp_smul, ← Category.assoc, ← Category.assoc,
            tensorHom_comp_tensorHom, Category.assoc, Category.assoc, Category.assoc, hs, hs,
            smul_tensorHom_smul, Linear.smul_comp, smul_smul]
          exact congrArg _ (by simpa using h₃)
  have h₅ := congrArg (fun f => (λ_ _).inv ≫ f ≫ Z'.unit.inv) h₄
  have h₆ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₅) (1 : k)
  simpa using h₆

end Factor

/-- **Maps through which the values of the foamifications factor form a splitting**, after a change
by one factor. -/
theorem exists_splitsThrough (Z : RTTheory k θ r) (Z' : RTTheory k θ' r')
    (P : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Z.obj G.surface ⟶ Z'.obj S)
    (J : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Z'.obj S ⟶ Z.obj G.surface)
    (hJP : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), J G ≫ P G = 𝟙 _)
    (hfoams : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'), ForFoams θ' L Z.map M G G' fun Ψ =>
        Ψ ≫ P G' = P G ≫ Z'.map M ∧ P G ≫ J G ≫ Ψ = Ψ)
    (hsum : ∀ S S' : DecoratedSurface D.CrossingObject, ∃ (G : Skeleton S) (G' : Skeleton S')
      (H : Skeleton (S.sum S')), (∃ a b, OrderedTriangulation.IsSum (X := S.surface)
        (Y := S'.surface) H.triangulation G.triangulation G'.triangulation a b) ∧
        G.surface.sum G'.surface = H.surface)
    (hfoam : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'),
      ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
        (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
        IsFoamification θ' L M t Γ) :
    Nonempty (SplitsThrough L Z Z') := by
  have hnat := fun {S S'} (M : DecoratedCobordism S S') G G' t Γ hΓ => (hfoams M G G' t Γ hΓ).1
  obtain ⟨c, hc⟩ := exists_factor hJP hnat hsum hfoam
  obtain ⟨E₁, E₂, E, hE, e⟩ := hsum DecoratedSurface.empty DecoratedSurface.empty
  choose s hs using fun G : Skeleton (D := D) DecoratedSurface.empty =>
    exists_eq_smul_of_iso (Iso.refl _) Z'.unit
      (Z.unit.hom ≫ eqToHom (congrArg Z.obj (empty_eq_surface G)) ≫ P G)
  have hs' := eq_of_unit_proj hJP hnat e (hc E₁ E₂ E hE e) hfoam hs
  have hs0 : s E₁ ≠ 0 := fun h0 => by
    have h := hs E₁
    rw [h0, zero_smul] at h
    have h' := congrArg (fun f => Z'.unit.hom ≫ J E₁ ≫
      eqToHom (congrArg Z.obj (empty_eq_surface E₁).symm) ≫ Z.unit.inv ≫ f ≫ Z'.unit.inv) h
    have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h') (1 : k)
    simp [reassoc_of% hJP E₁] at h₁
  have hc1 : ∀ G, c * s G = 1 := fun G => by
    rw [hs' G, ← hs' E₁]
    have h := hs' E₁
    rw [(hs' E₂).trans (hs' E₁).symm, ← mul_assoc] at h
    exact mul_right_cancel₀ hs0 (h.symm.trans (one_mul _).symm)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one (hc1 E₁)
  exact ⟨{
    proj := fun G => c • P G
    incl := fun G => c⁻¹ • J G
    incl_proj := fun G => by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, hJP, inv_mul_cancel₀ hc0, one_smul]
    forFoams := fun M G G' t Γ hΓ => by
      have h := hfoams M G G' t Γ hΓ
      dsimp only at h ⊢
      rw [Linear.comp_smul, h.1, Linear.smul_comp, Linear.smul_comp, Linear.smul_comp,
        Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
      exact ⟨rfl, h.2⟩
    proj_μ := fun G G' H hH h => by
      rw [smul_tensorHom_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hc G G' H hH h,
        smul_smul]
    proj_unit := fun H h => by
      rw [Linear.comp_smul, Linear.comp_smul, hs, smul_smul, hc1, one_smul] }⟩

end FurtherTheorems.GeneralisedOrbifolds
