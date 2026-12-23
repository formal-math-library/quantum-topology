import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.AffinePoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.TorsorTransport

/-!
# Equivariant transports are connections

An equivariant transport of the points of a torsor along close points identifies the two inverse
images of the torsor along close maps from any scheme. Over the first neighbourhood of the
diagonal this is a connection, and the only one whose transport it extends. So a torsor with
connection on a smooth curve is a torsor with equivariant descent data to the de Rham space.

## Main results

* `DeRhamCrystal.Transport.existsUnique_pullbackHom`: the identification of inverse images.
* `DeRhamCrystal.Transport.existsUnique_connection`: equivariant transports are connections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag
  firstDiag_firstFst firstDiag_firstSnd)

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {X N : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G X}
  (τ : Transport P.proj fun _ _ _ a b => IsClose a b)

/-- A transport commutes with the action. -/
def Transport.IsEquivariant : Prop :=
  ∀ {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot)
    (g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ G) (b) (h : IsClose (p ≫ P.proj) b) (h'),
    τ.map (lift p g ≫ P.act) b h' = lift (τ.map p b h) g ≫ P.act

variable {τ}

/-- **An equivariant transport identifies the inverse images along close maps.** -/
theorem Transport.existsUnique_pullbackHom (hτ : τ.IsEquivariant) (a b : N ⟶ X)
    (hab : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N), IsClose (w ≫ a) (w ≫ b)) :
    ∃! φ : P.pullback a ⟶ P.pullback b, ∀ (T : Type u) [CommRing T] [Algebra k T]
      (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback a).tot) h,
      q ≫ φ.hom ≫ P.pullbackFst b =
        τ.map (q ≫ P.pullbackFst a) (q ≫ (P.pullback a).proj ≫ b) h := by
  have hclose : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback a).tot),
      IsClose ((q ≫ P.pullbackFst a) ≫ P.proj) (q ≫ (P.pullback a).proj ≫ b) := fun T _ _ q => by
    simpa [SchemeTorsor.pullbackFst_proj] using hab T (q ≫ (P.pullback a).proj)
  obtain ⟨m, hm⟩ := exists_hom_affinePoints (W := (P.pullback a).tot) (Z := P.tot)
    (fun T _ _ q => τ.map _ _ (hclose T q)) fun {T T'} _ _ _ _ φ q =>
      (τ.comp_map φ _ _ _ (by simpa using hclose T' (algHomEquivSpec φ ≫ q))).trans
        (τ.map_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
  have hproj : m ≫ P.proj = (P.pullback a).proj ≫ b :=
    hom_ext_affinePoints fun T _ _ q => by rw [← Category.assoc, hm, τ.map_proj]
  refine existsUnique_of_exists_of_unique ⟨{
    hom := (P.isPullback_pullbackFst b).lift m (P.pullback a).proj hproj
    hom_proj := IsPullback.lift_snd _ _ _ _
    act_hom := ?_ }, fun T _ _ q h => ?_⟩ fun φ φ' hφ hφ' => ?_
  · apply (P.isPullback_pullbackFst b).hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, Category.assoc, SchemeTorsor.act_pullbackFst,
        comp_lift_assoc]
      simp only [lift_fst_assoc, lift_snd, Category.assoc, IsPullback.lift_fst]
      refine hom_ext_affinePoints fun T _ _ q => ?_
      rw [← Category.assoc q (P.pullback a).act, hm]
      have hq : (q ≫ (P.pullback a).act) ≫ P.pullbackFst a =
          lift ((q ≫ fst _ G) ≫ P.pullbackFst a) (q ≫ snd _ G) ≫ P.act := by
        rw [Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc, Category.assoc]
      have hb : (q ≫ (P.pullback a).act) ≫ (P.pullback a).proj ≫ b =
          (q ≫ fst _ G) ≫ (P.pullback a).proj ≫ b := by
        rw [Category.assoc, reassoc_of% (P.pullback a).act_proj, Category.assoc]
      have h₁ := hclose T (q ≫ fst _ G)
      refine (τ.map_congr hq hb (h' := ?_)).trans ((hτ _ _ _ h₁ _).trans ?_)
      · rw [Category.assoc, P.act_proj, lift_fst_assoc]
        exact h₁
      · rw [comp_lift_assoc]
        exact congrArg (fun z => lift z (q ≫ snd _ G) ≫ P.act)
          ((hm T (q ≫ fst _ G)).symm.trans (Category.assoc _ _ _))
    · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, (P.pullback b).act_proj,
        lift_fst_assoc, Category.assoc, IsPullback.lift_snd, (P.pullback a).act_proj]
  · exact (congrArg (q ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans (hm T q)
  · refine SchemeTorsor.Hom.ext ((P.isPullback_pullbackFst b).hom_ext ?_ ?_)
    · exact hom_ext_affinePoints fun T _ _ q =>
        (hφ T q (hclose T q)).trans (hφ' T q (hclose T q)).symm
    · rw [φ.hom_proj, φ'.hom_proj]

/-- **An equivariant transport is the transport of exactly one connection.** -/
theorem Transport.existsUnique_connection [IsSeparated X.hom] (hτ : τ.IsEquivariant) :
    ∃! C : P.Connection, τ.Extends C.firstTransport := by
  obtain ⟨φ, hφ, -⟩ := Transport.existsUnique_pullbackHom hτ (firstSnd X) (firstFst X)
    fun T _ _ w => isClose_firstOver w
  have hdiag : P.sectionLift (firstDiag X) (firstSnd X) (firstDiag_firstSnd X) ≫ φ.hom =
      P.sectionLift (firstDiag X) (firstFst X) (firstDiag_firstFst X) := by
    apply (P.isPullback_pullbackFst (firstFst X)).hom_ext
    · refine hom_ext_affinePoints fun T _ _ q => ?_
      have e₁ : (q ≫ P.sectionLift (firstDiag X) (firstSnd X) (firstDiag_firstSnd X)) ≫
          P.pullbackFst (firstSnd X) = q := by simp
      have e₂ : (q ≫ P.sectionLift (firstDiag X) (firstSnd X) (firstDiag_firstSnd X)) ≫
          (P.pullback (firstSnd X)).proj ≫ firstFst X = q ≫ P.proj := by simp
      rw [SchemeTorsor.sectionLift_fst, Category.comp_id, Category.assoc, ← Category.assoc q]
      exact ((hφ T _ (by rw [e₁, e₂]; exact .refl _)).trans (τ.map_congr e₁ e₂)).trans
        (τ.map_self q (.refl _))
    · rw [Category.assoc, φ.hom_proj, SchemeTorsor.sectionLift_proj,
        SchemeTorsor.sectionLift_proj]
  refine ⟨⟨asIso φ, hdiag⟩, fun {T} _ _ c p hp h => ?_, fun C' hC' => ?_⟩
  · let q := (P.isPullback_pullbackFst (firstSnd X)).lift p c hp
    have e₁ : q ≫ P.pullbackFst (firstSnd X) = p := IsPullback.lift_fst _ _ _ _
    have e₂ : q ≫ (P.pullback (firstSnd X)).proj ≫ firstFst X = c ≫ firstFst X := by
      rw [← Category.assoc, IsPullback.lift_snd]
    change _ = q ≫ φ.hom ≫ P.pullbackFst (firstFst X)
    exact (τ.map_congr e₁.symm e₂.symm).trans (hφ T q (by rwa [e₁, e₂])).symm
  · refine SchemeTorsor.Connection.ext (Iso.ext (SchemeTorsor.Hom.ext
      ((P.isPullback_pullbackFst (firstFst X)).hom_ext ?_ ?_)))
    · refine hom_ext_affinePoints fun T _ _ q => ?_
      have hp : (q ≫ P.pullbackFst (firstSnd X)) ≫ P.proj =
          (q ≫ (P.pullback (firstSnd X)).proj) ≫ firstSnd X := by
        simp [SchemeTorsor.pullbackFst_proj]
      have h : IsClose ((q ≫ P.pullbackFst (firstSnd X)) ≫ P.proj)
          ((q ≫ (P.pullback (firstSnd X)).proj) ≫ firstFst X) := hp ▸ isClose_firstOver _
      have hl : (P.isPullback_pullbackFst (firstSnd X)).lift _ _ hp = q := by
        apply (P.isPullback_pullbackFst (firstSnd X)).hom_ext <;> simp
      have key : τ.map _ _ h = q ≫ C'.iso.hom.hom ≫ P.pullbackFst (firstFst X) :=
        (hC' (q ≫ (P.pullback (firstSnd X)).proj) _ hp h).trans
          (congrArg (· ≫ C'.iso.hom.hom ≫ P.pullbackFst (firstFst X)) hl)
      change _ = q ≫ φ.hom ≫ P.pullbackFst (firstFst X)
      rw [← key, hφ T q (by simpa using h)]
      exact τ.map_congr rfl (Category.assoc _ _ _)
    · rw [C'.iso.hom.hom_proj, asIso_hom, φ.hom_proj]

end DeRhamCrystal
