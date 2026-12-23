import Canon.ClassicalLanglands.SquareRootDet
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackDet
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.Restriction
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.FurtherNotions.BorelBundle

/-!
# Families of Borel torsors with their induced torsors

The torsors induced from a family of `B`-torsors along `B → T` and `B → G` exist, so a family of
`B`-torsors is one with its induced torsors, and so is the family of `B`-torsors induced from a
family of `T`-torsors, whose induced `T`-torsor is the given one.

## Main definitions

* `FurtherNotions.BorelBundle.withInduced`: a family of `B`-torsors with the induced torsors.
* `FurtherNotions.BorelBundle.torusWithInduced`: the same for the family induced from `T`-torsors.
* `FurtherNotions.BorelBundle.fixedWithInduced`: the same on the fibre `Bun_{N,F}`.
-/

noncomputable section

universe u v v' v'' w w' w''

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard AlgebraicGeometry.SchemeTorsor
open scoped MonObj TensorProduct

namespace FurtherNotions.BorelBundle

section StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {Y' : Type w}
  [Category.{v} Y'] {π' : Y' ⥤ Over B} {Z : Type w'} [Category.{v'} Z] {W : Type w''}
  [Category.{v''} W] {ρ : W ⥤ Over B} {σ : Z ⥤ Over B}

/-- If the inverse images of two modules agree, then so do those along all maps of stacks that
factor. -/
theorem nonempty_pullbackAlong_iso {L : StackModule π} {L' : StackModule π'} {G : Z ⥤ Y}
    {G' : Z ⥤ Y'} {hG : G ⋙ π = σ} {hG' : G' ⋙ π' = σ}
    (e : Nonempty (L.pullbackAlong G hG ≅ L'.pullbackAlong G' hG')) (F : W ⥤ Z) (hF : F ⋙ σ = ρ)
    {K : W ⥤ Y} {K' : W ⥤ Y'} (hK : F ⋙ G = K) (hK' : F ⋙ G' = K') (h : K ⋙ π = ρ)
    (h' : K' ⋙ π' = ρ) : Nonempty (L.pullbackAlong K h ≅ L'.pullbackAlong K' h') := by
  have key {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} (L : StackModule π) (G : Z ⥤ Y)
      (hG : G ⋙ π = σ) (h : (F ⋙ G) ⋙ π = ρ) :
      L.pullbackAlong (F ⋙ G) h = (L.pullbackAlong G hG).pullbackAlong F hF := by
    subst hG hF
    exact L.pullback_comp F G
  subst hK hK' hF
  obtain ⟨e⟩ := e
  rw [key L G hG, key L' G' hG']
  exact ⟨(StackModule.pullbackFunctor F).mapIso e⟩

/-- Isomorphic modules have isomorphic inverse images. -/
def pullbackAlongIso {L L' : StackModule σ} (e : L ≅ L') (F : W ⥤ Z) (h : F ⋙ σ = ρ) :
    L.pullbackAlong F h ≅ L'.pullbackAlong F h := by
  subst h
  exact (StackModule.pullbackFunctor F).mapIso e

/-- If the inverse image of a module along a map of stacks is the square of a constant line, then so
is that along every map that factors through it. -/
theorem nonempty_pullback_iso_const {L : StackModule π} {M : B.Modules} {_ : M.IsQuasicoherent}
    {G : Z ⥤ Y} (F : W ⥤ Z) {K : W ⥤ Y} (h : F ⋙ G = K)
    (e : L.pullback G ≅ (StackModule.const _ M).tensor (StackModule.const _ M)) :
    Nonempty (L.pullback K ≅ (StackModule.const _ M).tensor (StackModule.const _ M)) := by
  subst h
  rw [L.pullback_comp F G]
  exact ⟨(StackModule.pullbackFunctor F).mapIso e ≪≫
    eqToIso ((StackModule.pullback_tensor _ _ F).trans (by rw [StackModule.pullback_const]; rfl))⟩

end StackModule

section Torsor

variable {B : Scheme.{u}} {G G₁ G₂ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂] {π₁ : G ⟶ G₁}
  {π₂ : G₁ ⟶ G₂} [IsMonHom π₁] [IsMonHom π₂] [IsAffineHom G₁.hom] [Flat G₁.hom]
  [LocallyOfFinitePresentation G₁.hom] [IsAffineHom G₂.hom] [Flat G₂.hom]
  [LocallyOfFinitePresentation G₂.hom] {Y Y' : Over B}

omit [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom] in
/-- A map of a torsor to another that is equivariant along a homomorphism factors through the torsor
induced along it. -/
theorem exists_factor {T : SchemeTorsor G₁ Y'} {F : SchemeTorsor G₂ Y} {q : Y' ⟶ Y}
    {θ : T.tot ⟶ F.tot} (hp : θ ≫ F.proj = T.proj ≫ q)
    (ha : T.act ≫ θ = lift (fst _ _ ≫ θ) (snd _ _ ≫ π₂) ≫ F.act) :
    ∃ θ' : (inducedAlong π₂ T).tot ⟶ F.tot, toInducedAlong π₂ T ≫ θ' = θ ∧
      θ' ≫ F.proj = (inducedAlong π₂ T).proj ≫ q ∧ (inducedAlong π₂ T).act ≫ θ' =
        lift (fst _ _ ≫ θ') (snd _ _) ≫ F.act :=
  (existsUnique_induced_desc π₂ (toInducedAlong π₂ T) (toInducedAlong_proj _ _)
    (act_toInducedAlong _ _) θ hp ha).exists

/-- A map of a torsor that is equivariant along a composite of two homomorphisms extends in one way
to the torsor induced along the first of them, equivariantly along the second. -/
theorem existsUnique_extension {E : SchemeTorsor G Y'} {F : SchemeTorsor G₂ Y} {q : Y' ⟶ Y}
    (h : E.tot ⟶ F.tot) (hp : h ≫ F.proj = E.proj ≫ q)
    (ha : E.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ π₁ ≫ π₂) ≫ F.act) :
    ∃! θ : (inducedAlong π₁ E).tot ⟶ F.tot, toInducedAlong π₁ E ≫ θ = h ∧
      θ ≫ F.proj = (inducedAlong π₁ E).proj ≫ q ∧ (inducedAlong π₁ E).act ≫ θ =
        lift (fst _ _ ≫ θ) (snd _ _ ≫ π₂) ≫ F.act := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, hu⟩ := existsUnique_induced_desc (π₁ ≫ π₂)
    (toInducedAlong π₁ E ≫ toInducedAlong π₂ (inducedAlong π₁ E)) (by simp)
    (SatakeTheory.Tori.act_toInducedAlong_toInducedAlong π₁ π₂ E) h hp ha
  refine ⟨toInducedAlong π₂ (inducedAlong π₁ E) ≫ θ,
    ⟨by rw [← h₁, Category.assoc], by rw [Category.assoc, h₂, toInducedAlong_proj_assoc], ?_⟩, ?_⟩
  · rw [reassoc_of% act_toInducedAlong π₂ (inducedAlong π₁ E), h₃, comp_lift_assoc]
    simp
  · rintro θ₁ ⟨k₁, k₂, k₃⟩
    obtain ⟨θ', l₁, l₂, l₃⟩ := exists_factor k₂ k₃
    rw [← l₁, hu θ' ⟨by rw [Category.assoc, l₁, k₁], l₂, l₃⟩]

end Torsor

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) (P : BorelTorus k H X)
  {C : Over (Spec (CommRingCat.of k))}

/-- The inclusion of the torus is a section of the projection. -/
theorem torusInclusion_torusProjection : P.torusInclusion ≫ torusProjection P hG = 𝟙 _ :=
  (existsUnique_torusProjection hG P).choose_spec.1.2.1

/-- The projection is trivial on the unipotent radical. -/
theorem radicalInclusion_torusProjection : P.radicalInclusion ≫ torusProjection P hG = 1 :=
  (existsUnique_torusProjection hG P).choose_spec.1.2.2

variable {P} in
/-- The projection is the one given by any retraction of functions. -/
theorem torusProjection_eq {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) :
    torusProjection P hG = BorelTorus.borelProjection r :=
  (existsUnique_torusProjection hG P).unique
    ⟨inferInstance, torusInclusion_torusProjection hG P, radicalInclusion_torusProjection hG P⟩
    ⟨inferInstance, BorelTorus.torusInclusion_borelProjection hr,
      BorelTorus.radicalInclusion_borelProjection hr⟩

variable {P} in
/-- A map to a `T`-torsor induces it exactly when it is equivariant along the projection. -/
theorem inducesTorusTorsor_iff {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
    {E : SchemeTorsor P.borelGroup Y'} {F : SchemeTorsor P.torusGroup Y} {h : E.tot ⟶ F.tot} :
    BorelTorus.InducesTorusTorsor q E F h ↔ h ≫ F.proj = E.proj ≫ q ∧
      E.act ≫ h =
        lift (fst E.tot P.borelGroup ≫ h) (snd E.tot P.borelGroup ≫ torusProjection P hG) ≫
          F.act := by
  obtain ⟨hinj, r, hr⟩ := exists_retraction hG P
  rw [torusProjection_eq hG hr]
  exact BorelTorus.inducesTorusTorsor_iff hinj hr

/-- A `B`-torsor with the torsors induced from it. -/
@[reducible] def torsorWithInduced (b : Bun C P.borelGroup) : P.BunInduced C where
  bundle := b
  torusTorsor := inducedAlong (torusProjection P hG) b.torsor
  toTorus := toInducedAlong (torusProjection P hG) b.torsor
  inducesTorus := (inducesTorusTorsor_iff hG).2 ⟨by simp, act_toInducedAlong _ _⟩
  groupTorsor := inducedAlong P.borelInclusion b.torsor
  toGroup := toInducedAlong P.borelInclusion b.torsor
  inducesGroup := ⟨by simp, act_toInducedAlong _ _⟩

/-- A map of `B`-torsors with the maps of the induced torsors. -/
@[reducible] def torsorMapWithInduced {a b : Bun C P.borelGroup} (f : a ⟶ b) :
    torsorWithInduced hG P a ⟶ torsorWithInduced hG P b where
  bundle := f
  torus := (borelToTorus P C hG).map f
  group := (borelToGroup P C).map f
  torus_base := rfl
  group_base := rfl
  hom_toTorus := (toInducedAlong_inducedMapOver f.map).symm
  hom_toGroup := (toInducedAlong_inducedMapOver f.map).symm

/-- A family of `B`-torsors with the torsors induced from it. -/
def withInduced : Bun C P.borelGroup ⥤ P.BunInduced C where
  obj := torsorWithInduced hG P
  map := torsorMapWithInduced hG P
  map_id b := BorelTorus.BunInduced.Hom.ext rfl
    ((borelToTorus P C hG).map_id b)
    ((borelToGroup P C).map_id b)
  map_comp f g := BorelTorus.BunInduced.Hom.ext (Eq.refl (f ≫ g))
    ((borelToTorus P C hG).map_comp f g)
    ((borelToGroup P C).map_comp f g)

/-- The `B`-torsor induced from a `T`-torsor maps to the `T`-torsor. -/
theorem existsUnique_toTorus {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
    {E : SchemeTorsor P.torusGroup Y'} {F : SchemeTorsor P.torusGroup Y} (m : MapOver q E F) :
    ∃! θ : (inducedAlong P.torusInclusion E).tot ⟶ F.tot,
      toInducedAlong P.torusInclusion E ≫ θ = m.hom ∧
      θ ≫ F.proj = (inducedAlong P.torusInclusion E).proj ≫ q ∧
      (inducedAlong P.torusInclusion E).act ≫ θ =
        lift (fst _ _ ≫ θ) (snd _ _ ≫ torusProjection P hG) ≫ F.act :=
  existsUnique_extension (π₁ := P.torusInclusion) (π₂ := torusProjection P hG) m.hom m.isPullback.w
    (by rw [torusInclusion_torusProjection, Category.comp_id]; exact m.act_hom)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The `B`-torsor induced from a `T`-torsor maps to the `G`-torsor induced from it. -/
theorem existsUnique_toGroup {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
    {E : SchemeTorsor P.torusGroup Y'} {F : SchemeTorsor P.torusGroup Y} (m : MapOver q E F) :
    ∃! θ : (inducedAlong P.torusInclusion E).tot ⟶
        (inducedAlong (P.torusInclusion ≫ P.borelInclusion) F).tot,
      toInducedAlong P.torusInclusion E ≫ θ =
        m.hom ≫ toInducedAlong (P.torusInclusion ≫ P.borelInclusion) F ∧
      θ ≫ (inducedAlong (P.torusInclusion ≫ P.borelInclusion) F).proj =
        (inducedAlong P.torusInclusion E).proj ≫ q ∧
      (inducedAlong P.torusInclusion E).act ≫ θ = lift (fst _ _ ≫ θ) (snd _ _ ≫ P.borelInclusion) ≫
        (inducedAlong (P.torusInclusion ≫ P.borelInclusion) F).act :=
  existsUnique_extension (π₁ := P.torusInclusion) (π₂ := P.borelInclusion)
    (m.hom ≫ toInducedAlong (P.torusInclusion ≫ P.borelInclusion) F)
    (by rw [Category.assoc, toInducedAlong_proj, m.isPullback.w]) (by
      rw [reassoc_of% m.act_hom, act_toInducedAlong, comp_lift_assoc]
      simp)

/-- The map to a `T`-torsor from the `B`-torsor induced from it. -/
def toTorus {Y : Over (Spec (CommRingCat.of k))} (E : SchemeTorsor P.torusGroup Y) :
    (inducedAlong P.torusInclusion E).tot ⟶ E.tot :=
  (existsUnique_toTorus hG P (MapOver.idMap E rfl)).choose

theorem toTorus_spec {Y : Over (Spec (CommRingCat.of k))} (E : SchemeTorsor P.torusGroup Y) :
    toInducedAlong P.torusInclusion E ≫ toTorus hG P E = 𝟙 _ ∧
      toTorus hG P E ≫ E.proj = (inducedAlong P.torusInclusion E).proj ≫ 𝟙 Y ∧
      (inducedAlong P.torusInclusion E).act ≫ toTorus hG P E =
        lift (fst _ _ ≫ toTorus hG P E) (snd _ _ ≫ torusProjection P hG) ≫ E.act :=
  (existsUnique_toTorus hG P (MapOver.idMap E rfl)).choose_spec.1

/-- The map to the `G`-torsor induced from a `T`-torsor from the `B`-torsor induced from it. -/
def toGroup {Y : Over (Spec (CommRingCat.of k))} (E : SchemeTorsor P.torusGroup Y) :
    (inducedAlong P.torusInclusion E).tot ⟶
      (inducedAlong (P.torusInclusion ≫ P.borelInclusion) E).tot :=
  (existsUnique_toGroup P (MapOver.idMap E rfl)).choose

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem toGroup_spec {Y : Over (Spec (CommRingCat.of k))} (E : SchemeTorsor P.torusGroup Y) :
    toInducedAlong P.torusInclusion E ≫ toGroup P E =
        𝟙 _ ≫ toInducedAlong (P.torusInclusion ≫ P.borelInclusion) E ∧
      toGroup P E ≫ (inducedAlong (P.torusInclusion ≫ P.borelInclusion) E).proj =
        (inducedAlong P.torusInclusion E).proj ≫ 𝟙 Y ∧
      (inducedAlong P.torusInclusion E).act ≫ toGroup P E =
        lift (fst _ _ ≫ toGroup P E) (snd _ _ ≫ P.borelInclusion) ≫
          (inducedAlong (P.torusInclusion ≫ P.borelInclusion) E).act :=
  (existsUnique_toGroup P (MapOver.idMap E rfl)).choose_spec.1

variable {P} in
/-- The maps to the `T`-torsors are natural. -/
theorem toTorus_naturality {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
    {E : SchemeTorsor P.torusGroup Y'} {F : SchemeTorsor P.torusGroup Y} (f : MapOver q E F) :
    (inducedMapOver P.torusInclusion f).hom ≫ toTorus hG P F = toTorus hG P E ≫ f.hom := by
  obtain ⟨h₁, h₂, h₃⟩ := toTorus_spec hG P E
  obtain ⟨k₁, k₂, k₃⟩ := toTorus_spec hG P F
  let m := inducedMapOver P.torusInclusion f
  refine (existsUnique_toTorus hG P f).unique (y₁ := m.hom ≫ toTorus hG P F)
    (y₂ := toTorus hG P E ≫ f.hom) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
  · rw [toInducedAlong_inducedMapOver_assoc, k₁, Category.comp_id]
  · rw [Category.assoc, k₂, Category.comp_id, m.isPullback.w]
  · rw [reassoc_of% m.act_hom, k₃, comp_lift_assoc]
    simp
  · rw [reassoc_of% h₁]
  · rw [Category.assoc, f.isPullback.w, reassoc_of% h₂]
  · rw [reassoc_of% h₃, f.act_hom, comp_lift_assoc]
    simp

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
variable {P} in
/-- The maps to the `G`-torsors are natural. -/
theorem toGroup_naturality {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
    {E : SchemeTorsor P.torusGroup Y'} {F : SchemeTorsor P.torusGroup Y} (f : MapOver q E F) :
    (inducedMapOver P.torusInclusion f).hom ≫ toGroup P F =
      toGroup P E ≫ (inducedMapOver (P.torusInclusion ≫ P.borelInclusion) f).hom := by
  obtain ⟨h₁, h₂, h₃⟩ := toGroup_spec P E
  obtain ⟨k₁, k₂, k₃⟩ := toGroup_spec P F
  let m := inducedMapOver P.torusInclusion f
  let n := inducedMapOver (P.torusInclusion ≫ P.borelInclusion) f
  refine (existsUnique_toGroup P f).unique (y₁ := m.hom ≫ toGroup P F)
    (y₂ := toGroup P E ≫ n.hom) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
  · rw [toInducedAlong_inducedMapOver_assoc, k₁, Category.id_comp]
  · rw [Category.assoc, k₂, Category.comp_id, m.isPullback.w]
  · rw [reassoc_of% m.act_hom, k₃, comp_lift_assoc]
    simp
  · rw [reassoc_of% h₁, toInducedAlong_inducedMapOver]
  · rw [Category.assoc, n.isPullback.w, reassoc_of% h₂]
  · rw [reassoc_of% h₃, n.act_hom, comp_lift_assoc]
    simp

/-- The `B`-torsor induced from a `T`-torsor, with its induced torsors. -/
@[reducible] def torusTorsorWithInduced (a : Bun C P.torusGroup) : P.BunInduced C where
  bundle := (StatementNotions.inducedBundle C P.torusInclusion).obj a
  torusTorsor := a.torsor
  toTorus := toTorus hG P a.torsor
  inducesTorus := (inducesTorusTorsor_iff hG).2 (toTorus_spec hG P a.torsor).2
  groupTorsor := inducedAlong (P.torusInclusion ≫ P.borelInclusion) a.torsor
  toGroup := toGroup P a.torsor
  inducesGroup := ⟨(toGroup_spec P a.torsor).2.1, (toGroup_spec P a.torsor).2.2⟩

/-- The map of `B`-torsors induced from a map of `T`-torsors, with the maps of the induced
torsors. -/
@[reducible] def torusTorsorMapWithInduced {a b : Bun C P.torusGroup} (f : a ⟶ b) :
    torusTorsorWithInduced hG P a ⟶ torusTorsorWithInduced hG P b where
  bundle := (StatementNotions.inducedBundle C P.torusInclusion).map f
  torus := f
  group := (torusToGroup P C).map f
  torus_base := rfl
  group_base := rfl
  hom_toTorus := toTorus_naturality hG f.map
  hom_toGroup := toGroup_naturality f.map

/-- The family of `B`-torsors induced from a family of `T`-torsors, with its induced torsors. -/
def torusWithInduced : Bun C P.torusGroup ⥤ P.BunInduced C where
  obj := torusTorsorWithInduced hG P
  map := torusTorsorMapWithInduced hG P
  map_id a := BorelTorus.BunInduced.Hom.ext
    ((StatementNotions.inducedBundle C P.torusInclusion).map_id a) (Eq.refl (𝟙 a))
    ((torusToGroup P C).map_id a)
  map_comp f g := BorelTorus.BunInduced.Hom.ext
    ((StatementNotions.inducedBundle C P.torusInclusion).map_comp f g) (Eq.refl (f ≫ g))
    ((torusToGroup P C).map_comp f g)

variable (F : SchemeTorsor P.torusGroup C)

/-- An object of `Bun_{N,F}` with its induced torsors. -/
def fixedWithInduced : P.BunFixedTorus C F ⥤ P.BunFibreInduced F where
  obj y := ⟨(withInduced hG P).obj y.bundle, y, Iso.refl y.bundle⟩
  map f := ⟨(withInduced hG P).map f.bundle, f,
    (Category.comp_id f.bundle).trans (Category.id_comp f.bundle).symm⟩
  map_id y := CategoricalPullback.Hom.ext ((withInduced hG P).map_id y.bundle) (Eq.refl (𝟙 y))
  map_comp f g := CategoricalPullback.Hom.ext ((withInduced hG P).map_comp f.bundle g.bundle)
    (Eq.refl (f ≫ g))

/-- The map to `Bun_G` takes the induced torsor. -/
theorem fixedWithInduced_comp_toBunGroup :
    fixedWithInduced hG P F ⋙ BorelTorus.BunFibreInduced.toBunGroup P F =
      fixedTorusToGroup P C F :=
  rfl

end FurtherNotions.BorelBundle

end
