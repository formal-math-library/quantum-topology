import Canon.Lemmas.InfinityCat.Stable.SuspensionSection

/-!
# The choice of the identification with suspension

The suspension functor of a section of the suspension squares has exactly one identification with
suspension that is the identity at the squares of the section.  Two identifications of the shift
with suspension differ by an automorphism of the shift functor, and the triangles of the one are
those of the other with the last map composed with this automorphism.  So another identification
only renames the suspension.

## Main results

* `InfinityCat.existsUnique_suspensionIso_section`
* `InfinityCat.exists_iso_isCofiberTriangle_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Pretriangulated
open InfinityFoundations

namespace InfinityCat

/-- Composing the last maps of two isomorphic triangles with an endomorphism of the shift gives
isomorphic triangles. -/
theorem nonempty_iso_comp_shift {D : Type*} [Category* D] [HasShift D ℤ]
    (α : shiftFunctor D (1 : ℤ) ⟶ shiftFunctor D (1 : ℤ)) {T T' : Triangle D} (e : T ≅ T') :
    Nonempty (Triangle.mk T.mor₁ T.mor₂ (T.mor₃ ≫ α.app T.obj₁) ≅
      Triangle.mk T'.mor₁ T'.mor₂ (T'.mor₃ ≫ α.app T'.obj₁)) :=
  ⟨Triangle.isoMk _ _ (Triangle.π₁.mapIso e) (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e)
    e.hom.comm₁ e.hom.comm₂ (by
      change (T.mor₃ ≫ α.app T.obj₁) ≫ (shiftFunctor D 1).map e.hom.hom₁ =
        e.hom.hom₃ ≫ T'.mor₃ ≫ α.app T'.obj₁
      rw [Category.assoc, ← α.naturality, reassoc_of% e.hom.comm₃])⟩

/-- Two isomorphisms of `F ⋙ S` with `E`, for an equivalence `F`, differ by an automorphism of
`S`. -/
theorem exists_iso_inv_app {M D : Type*} [Category* M] [Category* D] {F E : M ⥤ D} {S : D ⥤ D}
    [F.IsEquivalence] (φ ψ : F ⋙ S ≅ E) :
    ∃ α : S ≅ S, ∀ c {X : D} (f : F.obj c ⟶ X),
      φ.inv.app c ≫ S.map f = ψ.inv.app c ≫ S.map f ≫ α.hom.app X := by
  let W := Functor.FullyFaithful.ofFullyFaithful ((Functor.whiskeringLeft _ _ D).obj F)
  refine ⟨W.preimageIso (ψ ≪≫ φ.symm), fun c X f => ?_⟩
  have h : (W.preimageIso (ψ ≪≫ φ.symm)).hom.app (F.obj c) = ψ.hom.app c ≫ φ.inv.app c :=
    congrArg (fun η => η.app c) (W.map_preimage (ψ ≪≫ φ.symm).hom)
  rw [NatTrans.naturality, h, Category.assoc, Iso.inv_hom_id_app_assoc]

variable {C : SSet.{u}}

/-- The isomorphism with the suspension functor of a section `s` has the components of the
identification at the squares of `s`. -/
theorem suspensionIsoEquivOfSection_hom_app (hC : IsStableCategory C)
    {s : C ⟶ (suspensionDiagrams C : SSet.{u})} (hs : s ≫ suspensionSource C = 𝟙 C)
    {S : hoFunctor.obj C ⥤ hoFunctor.obj C} (φ : SuspensionIso C S) (x : hoFunctor.obj C) :
    ∃ h h', (suspensionIsoEquivOfSection hC hs S φ).hom.app x =
      S.map (eqToHom h) ≫ φ.hom.app ((hoFunctor.map s).toFunctor.obj x) ≫ eqToHom h' := by
  have e₀ : (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map (suspensionSource C)).toFunctor = 𝟭 _ := by
    rw [← Cat.Hom.comp_toFunctor, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
    rfl
  have e₁ : (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map (suspensionTarget C)).toFunctor =
      (hoFunctor.map (s ≫ suspensionTarget C)).toFunctor := by
    rw [Functor.map_comp, Cat.Hom.comp_toFunctor]
  refine ⟨(Functor.congr_obj e₀ x).symm, Functor.congr_obj e₁ x, ?_⟩
  change (((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso e₀) S ≪≫
    S.leftUnitor).symm ≪≫ ((Functor.whiskeringLeft _ _ (hoFunctor.obj C)).obj
      (hoFunctor.map s).toFunctor).mapIso φ.toIso ≪≫ eqToIso e₁).hom.app x = _
  simp [eqToHom_map]

/-- The suspension functor `e ∘ s` of a section `s` is identified with suspension in exactly one way
that is the identity at the squares of the section. -/
theorem existsUnique_suspensionIso_section (hC : IsStableCategory C)
    {s : C ⟶ (suspensionDiagrams C : SSet.{u})} (hs : s ≫ suspensionSource C = 𝟙 C) :
    ∃! φ : SuspensionIso C (hoFunctor.map (s ≫ suspensionTarget C)).toFunctor,
      ∀ x, ∃ h, φ.hom.app ((hoFunctor.map s).toFunctor.obj x) = eqToHom h := by
  have key : ∀ φ : SuspensionIso C (hoFunctor.map (s ≫ suspensionTarget C)).toFunctor,
      (∀ x, ∃ h, φ.hom.app ((hoFunctor.map s).toFunctor.obj x) = eqToHom h) ↔
        suspensionIsoEquivOfSection hC hs _ φ = Iso.refl _ := fun φ => by
    refine ⟨fun h => Iso.ext (NatTrans.ext (funext fun x => ?_)), fun h x => ?_⟩
    · obtain ⟨a, b, e⟩ := suspensionIsoEquivOfSection_hom_app hC hs φ x
      obtain ⟨c, hc⟩ := h x
      rw [e, hc]
      simp [eqToHom_map]
    · obtain ⟨a, b, e⟩ := suspensionIsoEquivOfSection_hom_app hC hs φ x
      rw [h, Iso.refl_hom, NatTrans.id_app, eqToHom_map, eq_comm, eqToHom_comp_iff,
        comp_eqToHom_iff, Category.comp_id, eqToHom_trans] at e
      exact ⟨_, e⟩
  exact ⟨(suspensionIsoEquivOfSection hC hs _).symm (Iso.refl _), (key _).2 (by simp),
    fun ψ hψ => (Equiv.eq_symm_apply _).2 ((key ψ).1 hψ)⟩

variable [HasShift (hoFunctor.obj C) ℤ]

/-- **Two identifications of the shift with suspension give the same triangles up to an
automorphism of the shift.** -/
theorem exists_iso_isCofiberTriangle_iff (hC : IsStableCategory C)
    (φ ψ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) :
    ∃ α : shiftFunctor (hoFunctor.obj C) (1 : ℤ) ≅ shiftFunctor (hoFunctor.obj C) (1 : ℤ),
      ∀ T : Triangle (hoFunctor.obj C), IsCofiberTriangle ψ T ↔
        IsCofiberTriangle φ (.mk T.mor₁ T.mor₂ (T.mor₃ ≫ α.hom.app T.obj₁)) := by
  have := isEquivalence_hoFunctor_suspensionSource hC
  obtain ⟨α, hα⟩ := exists_iso_inv_app φ.toIso ψ.toIso
  have hD : ∀ {D : Δ[2] ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D), hD.triangle φ =
      .mk (hD.triangle ψ).mor₁ (hD.triangle ψ).mor₂
        ((hD.triangle ψ).mor₃ ≫ α.hom.app (hD.triangle ψ).obj₁) := fun {D} hD => by
    refine congrArg (Triangle.mk (hD.triangle ψ).mor₁ (hD.triangle ψ).mor₂) ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (cofiberShapeHom D 1 1 2 1 ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (eqToHom _ ≫ ·) ((hα hD.outer _).trans (Category.assoc _ _ _).symm)
  have hT : ∀ T : Triangle (hoFunctor.obj C),
      .mk T.mor₁ T.mor₂ ((T.mor₃ ≫ α.hom.app T.obj₁) ≫ α.inv.app T.obj₁) = T := fun T => by
    rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rfl
  refine ⟨α, fun T => ⟨fun ⟨D, h, ⟨e⟩⟩ => ⟨D, h, ?_⟩, fun ⟨D, h, ⟨e⟩⟩ => ⟨D, h, ?_⟩⟩⟩
  · rw [hD h]
    exact nonempty_iso_comp_shift α.hom e
  · rw [hD h] at e
    exact (nonempty_iso_comp_shift α.inv e).map fun e' =>
      eqToIso (hT T).symm ≪≫ e' ≪≫ eqToIso (hT _)

end InfinityCat
