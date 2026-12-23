/-
Connections descend to parameter rings of finite type and specialise to rational points.
-/
import Canon.ClassicalLanglands.ConnectionFamily
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Canon.Lemmas.ClassicalLanglands.Torsor.SubalgebraIsom

/-!
# Connections over algebras of parameters specialise to connections

A torsor on `X × A` that is the inverse image of one on `X × S₀` and has a connection along `X`
already has isomorphic inverse images at infinitesimally close points over some finitely generated
`T ⊇ S₀`, so at every rational point of `T` it has a connection: an identification of the two
inverse images, divided by its restriction to the diagonal, is one.

## Main results

* `AlgebraicGeometry.SchemeTorsor.nonempty_connection_of_iso`
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.exists_subalgebra_iso`
* `AlgebraicGeometry.SchemeTorsor.nonempty_connection_pullback_point`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite ReducedPoints
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag
  firstDiag_firstFst firstDiag_firstSnd)

namespace AlgebraicGeometry.SchemeTorsor

section

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {X : Over B} [IsSeparated X.hom]

/-- **An identification of the two inverse images on the first neighbourhood gives a
connection**: divide it by its restriction to the diagonal. -/
theorem nonempty_connection_of_iso {P : SchemeTorsor G X}
    (e : P.pullback (firstSnd X) ≅ P.pullback (firstFst X)) : Nonempty P.Connection := by
  let s := P.sectionLift (firstDiag X) (firstSnd X) (firstDiag_firstSnd X)
  have hs : P.act ≫ s = lift (fst _ _ ≫ s) (snd _ _) ≫ (P.pullback (firstSnd X)).act := by
    apply (P.isPullback_pullbackFst _).hom_ext
    · rw [Category.assoc, sectionLift_fst, Category.comp_id, Category.assoc, act_pullbackFst,
        comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, sectionLift_fst,
        Category.comp_id, lift_fst_snd, Category.id_comp]
    · rw [Category.assoc, sectionLift_proj, Category.assoc, (P.pullback _).act_proj,
        lift_fst_assoc, Category.assoc, sectionLift_proj, reassoc_of% P.act_proj]
  let α : P ⟶ P :=
    { hom := s ≫ e.hom.hom ≫ P.pullbackFst (firstFst X)
      hom_proj := by
        rw [Category.assoc, Category.assoc, pullbackFst_proj, e.hom.hom_proj_assoc,
          sectionLift_proj_assoc, firstDiag_firstFst, Category.comp_id]
      act_hom := by
        rw [reassoc_of% hs, reassoc_of% e.hom.act_hom, act_pullbackFst, comp_lift_assoc,
          comp_lift_assoc, lift_fst_assoc, lift_snd]
        simp only [Category.assoc, lift_fst_assoc, lift_snd] }
  obtain ⟨γ, hγ⟩ : ∃ γ : P ⟶ P, α ≫ γ = 𝟙 P := ⟨inv α, IsIso.hom_inv_id α⟩
  have hγ' : (s ≫ e.hom.hom ≫ P.pullbackFst (firstFst X)) ≫ γ.hom = 𝟙 _ :=
    congrArg Hom.hom hγ
  refine ⟨⟨e ≪≫ asIso (pullbackMap (firstFst X) γ), (P.isPullback_pullbackFst _).hom_ext ?_ ?_⟩⟩
  · simp only [Iso.trans_hom, asIso_hom, comp_hom, Category.assoc, pullbackMap_fst,
      sectionLift_fst]
    rw [show P.sectionLift (firstDiag X) (firstSnd X) (firstDiag_firstSnd X) = s from rfl]
    simpa only [Category.assoc] using hγ'
  · rw [Category.assoc, Hom.hom_proj, sectionLift_proj, sectionLift_proj]

/-- Inverse images along compatible maps are carried by a map of torsors. -/
theorem MapOver.nonempty_iso_pullback {Y Y' N N' : Over B} {P : SchemeTorsor G Y}
    {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y} (m : MapOver f Q P) (p' : N' ⟶ Y') (p : N ⟶ Y)
    (g : N' ⟶ N) (w : g ≫ p = p' ≫ f) :
    Nonempty (Q.pullback p' ≅ (P.pullback p).pullback g) :=
  ⟨((MapOver.ofPullback _ g).lift (m.pulledBack p' p g w) (𝟙 N') (Category.id_comp g)).toIso rfl⟩

end

variable {k : Type u} [Field k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsAffineHom G.hom] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A : CommAlgCat.{u} k}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- **A connection descends to a subalgebra of finite type** as an identification of the inverse
images at infinitesimally close points. -/
theorem ConnectionAlongFst.exists_subalgebra_iso {S₀ : FGSubalgebra A}
    {E : SchemeTorsor G (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S₀.1)))}
    {P : SchemeTorsor G (X ⊗ (algSpec (CommRingCat.of k)).obj (op A))}
    (m : MapOver (X ◁ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom S₀.1.val).op) P E)
    (C : P.ConnectionAlongFst) :
    ∃ (T : FGSubalgebra A) (hT : S₀ ≤ T), Nonempty
      ((E.pullback (firstSnd X ▷ _)).pullback
          (firstOver X ◁ (algSpec (CommRingCat.of k)).map ((diagram A).map (homOfLE hT)).op) ≅
        (E.pullback (firstFst X ▷ _)).pullback
          (firstOver X ◁ (algSpec (CommRingCat.of k)).map ((diagram A).map (homOfLE hT)).op)) := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have : CompactSpace (Limits.pullback X.hom X.hom : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.fst X.hom X.hom)
  have : QuasiSeparatedSpace (Limits.pullback X.hom X.hom : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.fst X.hom X.hom)
  have : CompactSpace (firstOver X).left :=
    QuasiCompact.compactSpace_of_compactSpace (Scheme.diagonalNeighbourhood.ι X.hom 1)
  have : QuasiSeparatedSpace (firstOver X).left :=
    quasiSeparatedSpace_of_quasiSeparated (Scheme.diagonalNeighbourhood.ι X.hom 1)
  obtain ⟨a⟩ := m.nonempty_iso_pullback (firstSnd X ▷ _) (firstSnd X ▷ _) (firstOver X ◁ _)
    (whisker_exchange (firstSnd X) _)
  obtain ⟨b⟩ := m.nonempty_iso_pullback (firstFst X ▷ _) (firstFst X ▷ _) (firstOver X ◁ _)
    (whisker_exchange (firstFst X) _)
  exact SchemeTorsor.exists_subalgebra_iso _ _ (a.inv ≫ C.iso.hom ≫ b.hom)

omit [IsAffineHom G.hom] in
/-- **At every point of the parameters an identification gives a connection.** -/
theorem nonempty_connection_pullback_point {S T : Over (Spec (CommRingCat.of k))} (t : T ⟶ S)
    {E : SchemeTorsor G (X ⊗ S)}
    (e : (E.pullback (firstSnd X ▷ S)).pullback (firstOver X ◁ t) ≅
      (E.pullback (firstFst X ▷ S)).pullback (firstOver X ◁ t))
    {K : Over (Spec (CommRingCat.of k))} [IsIso (fst X K)] [Mono (toUnit K)] (x : K ⟶ T) :
    Nonempty (E.pullback (inv (fst X K) ≫ X ◁ (x ≫ t))).Connection := by
  let pK : X ⟶ K := inv (fst X K) ≫ snd X K
  have hj : inv (fst X K) ≫ X ◁ (x ≫ t) = lift (𝟙 X) (pK ≫ x ≫ t) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [pK])
  have hpK {Y : Over (Spec (CommRingCat.of k))} (f g : Y ⟶ X) : f ≫ pK = g ≫ pK :=
    (cancel_mono (toUnit K)).1 (toUnit_unique _ _)
  let g : firstOver X ⟶ firstOver X ⊗ T := lift (𝟙 _) (firstSnd X ≫ pK ≫ x)
  have h₂ : (g ≫ firstOver X ◁ t) ≫ firstSnd X ▷ S =
      firstSnd X ≫ inv (fst X K) ≫ X ◁ (x ≫ t) := by
    rw [hj]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [g]) (by simp [g])
  have h₁ : (g ≫ firstOver X ◁ t) ≫ firstFst X ▷ S =
      firstFst X ≫ inv (fst X K) ≫ X ◁ (x ≫ t) := by
    rw [hj]
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [g]) ?_
    simp only [g, Category.assoc, whiskerRight_snd, whiskerLeft_snd, lift_snd_assoc, lift_snd]
    rw [← Category.assoc (firstFst X) pK, hpK (firstFst X) (firstSnd X)]
    simp [pK]
  let m := MapOver.ofPullback E (inv (fst X K) ≫ X ◁ (x ≫ t))
  obtain ⟨a⟩ := m.nonempty_iso_pullback (firstSnd X) (firstSnd X ▷ S) _ h₂
  obtain ⟨b⟩ := m.nonempty_iso_pullback (firstFst X) (firstFst X ▷ S) _ h₁
  let r (F : SchemeTorsor G (firstOver X ⊗ S)) :
      F.pullback (g ≫ firstOver X ◁ t) ≅ (F.pullback (firstOver X ◁ t)).pullback g :=
    (((MapOver.ofPullback _ g).lift ((MapOver.ofPullback F (firstOver X ◁ t)).lift
      (MapOver.ofPullback F _) g rfl) (𝟙 _) (Category.id_comp g)).toIso rfl)
  exact nonempty_connection_of_iso
    (a ≪≫ r _ ≪≫ (pullbackFunctor g).mapIso e ≪≫ (r _).symm ≪≫ b.symm)

end AlgebraicGeometry.SchemeTorsor
