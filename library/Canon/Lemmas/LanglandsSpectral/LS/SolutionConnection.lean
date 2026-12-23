import Canon.Lemmas.LanglandsSpectral.LS.HorizontalValues

/-!
# Restricting a connection to a reduction of the torsor

Let `j` include a torsor `Q` of a group `G'` into a torsor `P` of a group `G`, equivariantly.  If
an identification of two inverse images of `P` and its inverse carry points of `Q` to points of
`Q`, then they restrict to an identification of the inverse images of `Q`.  In particular a
connection restricts to the subtorsor where a horizontal section kills a set of vectors.

## Main results

* `LanglandsSpectral.exists_connection_comm`: the connection on the subtorsor.
* `LanglandsSpectral.exists_lift_pointAlong`: horizontal sections give the two hypotheses.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstSnd firstFst firstDiag
  firstDiag_firstFst firstDiag_firstSnd)
open scoped TensorProduct

namespace LanglandsSpectral

section Restrict

variable {S : Scheme.{u}} {G G' : Over S} [GrpObj G] [GrpObj G'] {Y N T : Over S}
  {P : SchemeTorsor G Y} {Q : SchemeTorsor G' Y} {j : Q.tot ⟶ P.tot} {q₂ q₁ : N ⟶ Y}

/-- Carrying back a point carried along an identification gives the point. -/
theorem pointAlong_symm_pointAlong (e : P.pullback q₂ ≅ P.pullback q₁) (c : T ⟶ N)
    (p : T ⟶ P.tot) (hp : p ≫ P.proj = c ≫ q₂) :
    pointAlong e.symm c (pointAlong e c p hp) (pointAlong_proj e c p hp) = p :=
  lift_comp_inv_pullbackFst e c p hp

/-- Carrying along an identification a point carried back gives the point. -/
theorem pointAlong_pointAlong_symm (e : P.pullback q₂ ≅ P.pullback q₁) (c : T ⟶ N)
    (p : T ⟶ P.tot) (hp : p ≫ P.proj = c ≫ q₁) :
    pointAlong e c (pointAlong e.symm c p hp) (pointAlong_proj e.symm c p hp) = p :=
  pointAlong_symm_pointAlong e.symm c p hp

/-- The tautological point of an inverse image of the subtorsor, in the torsor. -/
theorem pullbackFst_comp_proj (hj : j ≫ P.proj = Q.proj) (q : N ⟶ Y) :
    (Q.pullbackFst q ≫ j) ≫ P.proj = (Q.pullback q).proj ≫ q := by
  rw [Category.assoc, hj, Q.pullbackFst_proj]

variable (hj : j ≫ P.proj = Q.proj) {φ : G' ⟶ G}
  (hact : Q.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ φ) ≫ P.act) [Mono j]

include hact in
/-- An identification carrying points of the subtorsor to points of it gives a map of its inverse
images. -/
theorem exists_hom_comm (e : P.pullback q₂ ≅ P.pullback q₁)
    (h : ∀ {T : Over S} (c : T ⟶ N) (p : T ⟶ Q.tot) (hp : (p ≫ j) ≫ P.proj = c ≫ q₂),
      ∃ w, w ≫ j = pointAlong e c (p ≫ j) hp) :
    ∃ f : Q.pullback q₂ ⟶ Q.pullback q₁, f.hom ≫ Q.pullbackFst q₁ ≫ j =
      pointAlong e (Q.pullback q₂).proj (Q.pullbackFst q₂ ≫ j) (pullbackFst_comp_proj hj q₂) := by
  obtain ⟨w, hw⟩ := h (Q.pullback q₂).proj (Q.pullbackFst q₂) (pullbackFst_comp_proj hj q₂)
  have hwp : w ≫ Q.proj = (Q.pullback q₂).proj ≫ q₁ := by
    rw [← hj, ← Category.assoc, hw, pointAlong_proj]
  refine ⟨⟨(Q.isPullback_pullbackFst q₁).lift w _ hwp, IsPullback.lift_snd _ _ _ _, ?_⟩,
    by rw [IsPullback.lift_fst_assoc, hw]⟩
  refine (Q.isPullback_pullbackFst q₁).hom_ext ?_ ?_
  · rw [← cancel_mono j]
    simp only [Category.assoc, act_pullbackFst_assoc, hact, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, IsPullback.lift_fst_assoc, hw]
    rw [comp_pointAlong, comp_pointAlong, ← pointAlong_act]
    refine pointAlong_congr _ _ _ _ (Q.pullback q₂).act_proj ?_
    simp [act_pullbackFst_assoc, hact]
  · simp [(Q.pullback q₂).act_proj, (Q.pullback q₁).act_proj]

include hj hact in
/-- **An identification that carries points of the subtorsor to points of it, with its inverse,
restricts to the subtorsor.** -/
theorem exists_iso_comm (e : P.pullback q₂ ≅ P.pullback q₁)
    (h : ∀ {T : Over S} (c : T ⟶ N) (p : T ⟶ Q.tot) (hp : (p ≫ j) ≫ P.proj = c ≫ q₂),
      ∃ w, w ≫ j = pointAlong e c (p ≫ j) hp)
    (h' : ∀ {T : Over S} (c : T ⟶ N) (p : T ⟶ Q.tot) (hp : (p ≫ j) ≫ P.proj = c ≫ q₁),
      ∃ w, w ≫ j = pointAlong e.symm c (p ≫ j) hp) :
    ∃ f : Q.pullback q₂ ≅ Q.pullback q₁, ∀ {T : Over S} (c : T ⟶ N) (p : T ⟶ Q.tot)
      (hp : p ≫ Q.proj = c ≫ q₂), pointAlong f c p hp ≫ j =
        pointAlong e c (p ≫ j) (by rw [Category.assoc, hj, hp]) := by
  obtain ⟨f, hf⟩ := exists_hom_comm hj hact e h
  obtain ⟨g, hg⟩ := exists_hom_comm hj hact e.symm h'
  refine ⟨⟨f, g, SchemeTorsor.hom_ext ((Q.isPullback_pullbackFst q₂).hom_ext ?_ (by simp)),
    SchemeTorsor.hom_ext ((Q.isPullback_pullbackFst q₁).hom_ext ?_ (by simp))⟩, fun c p hp => ?_⟩
  · rw [← cancel_mono j]
    simp only [comp_hom, id_hom, Category.assoc, Category.id_comp, hg, comp_pointAlong]
    exact (pointAlong_congr _ _ _ _ f.hom_proj hf).trans (pointAlong_symm_pointAlong e _ _ _)
  · rw [← cancel_mono j]
    simp only [comp_hom, id_hom, Category.assoc, Category.id_comp, hf, comp_pointAlong]
    exact (pointAlong_congr _ _ _ _ g.hom_proj hg).trans (pointAlong_symm_pointAlong e.symm _ _ _)
  · change ((Q.isPullback_pullbackFst q₂).lift p c hp ≫ f.hom ≫ Q.pullbackFst q₁) ≫ j = _
    rw [Category.assoc, Category.assoc, hf, comp_pointAlong]
    exact pointAlong_congr _ _ _ _ (IsPullback.lift_snd _ _ _ _)
      (by rw [IsPullback.lift_fst_assoc])

end Restrict

/-- **A connection carrying points of a subtorsor to points of it, with its inverse, restricts to
the subtorsor.** -/
theorem exists_connection_comm {S : Scheme.{u}} {G G' : Over S} [GrpObj G] [GrpObj G']
    {X Z : Over S} [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ Z)}
    {Q : SchemeTorsor G' (X ⊗ Z)} {j : Q.tot ⟶ P.tot} [Mono j] (hj : j ≫ P.proj = Q.proj)
    {φ : G' ⟶ G} (hact : Q.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ φ) ≫ P.act)
    (C : P.ConnectionAlongFst)
    (h : ∀ {T : Over S} (c : T ⟶ firstOver X ⊗ Z) (p : T ⟶ Q.tot)
      (hp : (p ≫ j) ≫ P.proj = c ≫ firstSnd X ▷ Z), ∃ w, w ≫ j = pointAlong C.iso c (p ≫ j) hp)
    (h' : ∀ {T : Over S} (c : T ⟶ firstOver X ⊗ Z) (p : T ⟶ Q.tot)
      (hp : (p ≫ j) ≫ P.proj = c ≫ firstFst X ▷ Z),
        ∃ w, w ≫ j = pointAlong C.iso.symm c (p ≫ j) hp) :
    ∃ D : Q.ConnectionAlongFst, ∀ {T : Over S} (c : T ⟶ firstOver X ⊗ Z) (p : T ⟶ Q.tot)
      (hp : p ≫ Q.proj = c ≫ firstSnd X ▷ Z), pointAlong D.iso c p hp ≫ j =
        pointAlong C.iso c (p ≫ j) (by rw [Category.assoc, hj, hp]) := by
  obtain ⟨f, hf⟩ := exists_iso_comm hj hact C.iso h h'
  refine ⟨⟨f, ?_⟩, hf⟩
  refine (Q.isPullback_pullbackFst _).hom_ext ?_ (by simp)
  rw [sectionLift_fst, ← cancel_mono j]
  have hc := hf (Q.proj ≫ firstDiag X ▷ Z) (𝟙 _)
    (by rw [Category.assoc, firstDiag_whisker_snd, Category.comp_id, Category.id_comp])
  rw [pointAlong_section C.iso _ _ _ C.iso_diag rfl] at hc
  refine Eq.trans ?_ hc
  simp only [pointAlong, Category.assoc]
  congr 1

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (s : A.horizontalSections (coadjointComodule k H)) {W : Set (PointDerivation k H)}
  {Q : Over (Spec (CommRingCat.of k))} {j : Q ⟶ A.toBunPoint.torsor.tot}

/-- **The connection and its inverse carry points where a horizontal section kills a set to such
points.** -/
theorem exists_lift_pointAlong
    (hkill : ∀ {B : Type u} [CommRing B] [Algebra k B]
      (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Q), ∀ ξ ∈ W,
        pointValue (horizontalVector A s) (x ≫ j) ξ = 0)
    (hlift : ∀ {Z : Over (Spec (CommRingCat.of k))} (z : Z ⟶ A.toBunPoint.torsor.tot),
      (∀ (B : Type u) [CommRing B] [Algebra k B]
        (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Z), ∀ ξ ∈ W,
          pointValue (horizontalVector A s) (x ≫ z) ξ = 0) → ∃ w, w ≫ j = z)
    {T : Over (Spec (CommRingCat.of k))}
    (c : T ⟶ firstOver X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))
    (p : T ⟶ Q) :
    (∀ hp : (p ≫ j) ≫ A.toBunPoint.torsor.proj = c ≫ firstSnd X ▷ _,
      ∃ w, w ≫ j = pointAlong A.connection.iso c (p ≫ j) hp) ∧
    ∀ hp : (p ≫ j) ≫ A.toBunPoint.torsor.proj = c ≫ firstFst X ▷ _,
      ∃ w, w ≫ j = pointAlong A.connection.iso.symm c (p ≫ j) hp := by
  refine ⟨fun hp => hlift _ fun B _ _ x ξ hξ => ?_, fun hp => hlift _ fun B _ _ x ξ hξ => ?_⟩
  · rw [comp_pointAlong, pointValue_pointAlong, ← Category.assoc]
    exact hkill _ ξ hξ
  · have h2 : (x ≫ p ≫ j) ≫ A.toBunPoint.torsor.proj = (x ≫ c) ≫ firstFst X ▷ _ := by
      rw [Category.assoc, hp, Category.assoc]
    have hq := pointValue_pointAlong A s (x ≫ c)
      (pointAlong A.connection.iso.symm (x ≫ c) (x ≫ p ≫ j) h2)
      (pointAlong_proj A.connection.iso.symm (x ≫ c) (x ≫ p ≫ j) h2)
    rw [pointAlong_pointAlong_symm] at hq
    rw [comp_pointAlong, ← hq, ← Category.assoc]
    exact hkill _ ξ hξ

end LanglandsSpectral
