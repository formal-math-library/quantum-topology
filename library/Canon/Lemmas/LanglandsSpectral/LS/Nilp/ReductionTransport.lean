import Canon.Lemmas.LanglandsSpectral.LS.ConnectionTransport
import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# Compatible maps along a map of groups commute with transports

A map of torsors with connection along a map of groups is compatible with the connections exactly
when it commutes with carrying points along them, and then it commutes with the transports along
all pairs of close points.

## Main results

* `LanglandsSpectral.TorsorMapAlong.pointAlong_comp`: compatible maps carry points along.
* `LanglandsSpectral.TorsorMapAlong.isCompatible_of_affinePointAlong`: the converse.
* `LanglandsSpectral.TorsorMapAlong.map_comp_transport`: compatible maps commute with transports.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open ClassicalLanglands DeRhamCrystal LanglandsStatement
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open AlgebraicGeometry.SchemeTorsor (pointAlong)

namespace LanglandsSpectral.TorsorMapAlong

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

section Identifications

variable {Y N T : Over (Spec (CommRingCat.of k))}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  (w : TorsorMapAlong π P' P) {q₂ q₁ : N ⟶ Y} {e' : P'.pullback q₂ ≅ P'.pullback q₁}
  {e : P.pullback q₂ ≅ P.pullback q₁}

/-- The inverse image of a map along groups lies over the map. -/
theorem pullback_fst (q : N ⟶ Y) :
    (w.pullback q).hom ≫ P.pullbackFst q = P'.pullbackFst q ≫ w.hom :=
  IsPullback.lift_fst _ _ _ _

/-- An isomorphism of torsors, on total spaces. -/
theorem iso_inv_hom_comp {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {R R' : SchemeTorsor G Y} (f : R ≅ R') : f.inv.hom ≫ f.hom.hom = 𝟙 _ := by
  rw [← SchemeTorsor.comp_hom, f.inv_hom_id, SchemeTorsor.id_hom]

/-- A map commuting with the inverse identifications carries points along them. -/
theorem pointAlong_comp_of_comm
    (h : e'.inv.hom ≫ P'.pullbackFst q₂ ≫ w.hom =
      (w.pullback q₁).hom ≫ e.inv.hom ≫ P.pullbackFst q₂)
    (a : T ⟶ N) (p : T ⟶ P'.tot) (hp : p ≫ P'.proj = a ≫ q₂) :
    pointAlong e' a p hp ≫ w.hom =
      pointAlong e a (p ≫ w.hom) (by rw [Category.assoc, w.hom_proj, hp]) := by
  have hinv : e'.hom.hom ≫ e'.inv.hom = 𝟙 _ := iso_inv_hom_comp e'.symm
  have hl : ((P'.isPullback_pullbackFst q₂).lift p a hp ≫ e'.hom.hom ≫ (w.pullback q₁).hom) ≫
      e.inv.hom = (P.isPullback_pullbackFst q₂).lift (p ≫ w.hom) a
        (by rw [Category.assoc, w.hom_proj, hp]) := by
    apply (P.isPullback_pullbackFst q₂).hom_ext
    · simp only [Category.assoc]
      rw [← h, reassoc_of% hinv, IsPullback.lift_fst_assoc, IsPullback.lift_fst]
    · simp [SchemeTorsor.Hom.hom_proj, (w.pullback _).hom_proj]
  rw [pointAlong, pointAlong, ← hl]
  simp only [Category.assoc, reassoc_of% iso_inv_hom_comp e, w.pullback_fst]

/-- A map that carries affine points along identifications commutes with their inverses. -/
theorem comm_of_pointAlong
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A]
      (a : (Spec (.of A)).asOver (Spec (.of k)) ⟶ N)
      (p : (Spec (.of A)).asOver (Spec (.of k)) ⟶ P'.tot) (hp : p ≫ P'.proj = a ≫ q₂),
      pointAlong e' a p hp ≫ w.hom =
        pointAlong e a (p ≫ w.hom) (by rw [Category.assoc, w.hom_proj, hp])) :
    e'.inv.hom ≫ P'.pullbackFst q₂ ≫ w.hom =
      (w.pullback q₁).hom ≫ e.inv.hom ≫ P.pullbackFst q₂ := by
  refine hom_ext_affinePoints fun A _ _ q => ?_
  let p := q ≫ e'.inv.hom ≫ P'.pullbackFst q₂
  let a := q ≫ (P'.pullback q₁).proj
  have hp : p ≫ P'.proj = a ≫ q₂ := by simp [p, a, SchemeTorsor.pullbackFst_proj]
  have hl : (P'.isPullback_pullbackFst q₂).lift p a hp = q ≫ e'.inv.hom := by
    apply (P'.isPullback_pullbackFst q₂).hom_ext <;> simp [p, a]
  let l := (P.isPullback_pullbackFst q₂).lift (p ≫ w.hom) a
    (by rw [Category.assoc, w.hom_proj, hp])
  have key : l ≫ e.hom.hom = q ≫ (w.pullback q₁).hom := by
    apply (P.isPullback_pullbackFst q₁).hom_ext
    · have e₀ := h A a p hp
      simp only [pointAlong, hl, Category.assoc, reassoc_of% iso_inv_hom_comp e'] at e₀
      simp only [l, Category.assoc, w.pullback_fst, e₀]
    · simp [l, a, (w.pullback _).hom_proj]
  have hinv : e.hom.hom ≫ e.inv.hom = 𝟙 _ := iso_inv_hom_comp e.symm
  rw [← Category.assoc q (w.pullback _).hom, ← key, Category.assoc, reassoc_of% hinv]
  simp only [l, p, IsPullback.lift_fst, Category.assoc]

end Identifications

variable {X S T : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (w : TorsorMapAlong π P' P) {c' : P'.ConnectionAlongFst} {c : P.ConnectionAlongFst}

/-- **A compatible map carries points along the connections.** -/
theorem pointAlong_comp (hc : w.IsCompatible c' c) (a : T ⟶ firstOver X ⊗ S) (p : T ⟶ P'.tot)
    (hp : p ≫ P'.proj = a ≫ firstSnd X ▷ S) :
    pointAlong c'.iso a p hp ≫ w.hom =
      pointAlong c.iso a (p ≫ w.hom) (by rw [Category.assoc, w.hom_proj, hp]) := by
  refine w.pointAlong_comp_of_comm ?_ a p hp
  rw [IsCompatible, connectionTransport_hom, connectionTransport_hom, Category.assoc]
    at hc
  exact hc

/-- A map that carries points along the connections is compatible with them. -/
theorem isCompatible_of_affinePointAlong
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A]
      (a : (Spec (.of A)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ S)
      (p : (Spec (.of A)).asOver (Spec (.of k)) ⟶ P'.tot)
      (hp : p ≫ P'.proj = a ≫ firstSnd X ▷ S),
      pointAlong c'.iso a p hp ≫ w.hom =
        pointAlong c.iso a (p ≫ w.hom) (by rw [Category.assoc, w.hom_proj, hp])) :
    w.IsCompatible c' c := by
  rw [IsCompatible, connectionTransport_hom, connectionTransport_hom, Category.assoc]
  exact w.comm_of_pointAlong h

end LanglandsSpectral.TorsorMapAlong

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {R : CommAlgCat.{u} k}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {c' : Q.ConnectionAlongFst} {c : P.ConnectionAlongFst}

/-- **A compatible map commutes with the transports.** -/
theorem TorsorMapAlong.map_comp_transport (w : TorsorMapAlong π Q P) (hc : w.IsCompatible c' c)
    {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) (b)
    (h : IsParameterClose T (p ≫ Q.proj) b) (h' : IsParameterClose T ((p ≫ w.hom) ≫ P.proj) b) :
    (connectionTransport ⟨⟨R, P⟩, c⟩).map (p ≫ w.hom) b h' =
      (connectionTransport ⟨⟨R, Q⟩, c'⟩).map p b h ≫ w.hom := by
  have := isAffineHom_group (k := k) (H := H)
  have := isAffineHom_group (k := k) (H := H')
  have := Q.isAffineHom_proj
  have := P.isAffineHom_proj
  exact (connectionTransport ⟨⟨R, Q⟩, c'⟩).map_comp_of_firstOrder_parameter
    (connectionTransport ⟨⟨R, P⟩, c⟩) w.hom w.hom_proj
    (fun a p hp k₁ k₂ =>
      (extendsConnection_connectionTransport (⟨⟨R, P⟩, c⟩ : LocalSystemPoint X _) a _
        (by rw [Category.assoc, w.hom_proj, hp]) k₂).trans
        ((w.pointAlong_comp hc a p hp).symm.trans (congrArg (· ≫ w.hom)
          (extendsConnection_connectionTransport (⟨⟨R, Q⟩, c'⟩ : LocalSystemPoint X _) a p hp
            k₁).symm)))
    p b h h'

end LanglandsSpectral

end
