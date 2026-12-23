import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClass.Points

/-!
# Points over a thickening of an algebra with a point

An algebra with a map from an algebra with a point of the scheme gives a point of the de Rham
space, maps congruent modulo nilpotents give maps of these points, and a projection at the point
gives projections at all of them.  On a thickening of an affine open where the rational function,
or its inverse, is regular these are the two standard projections.

## Main definitions

* `RankOne.liftedPoint`, `RankOne.liftedHom`

## Main results

* `RankOne.isPointProjection_liftedPoint`
* `RankOne.isLineProjection_fromSpec`, `RankOne.isLineProjection_fromSpec'`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace RankOne

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The point over an algebra receiving one with a point. -/
abbrev liftedPoint {A : CommAlgCat.{u} k} (B : Type u) [CommRing B] [Algebra k B]
    (hB : Algebra.FiniteType k B) (i : A →ₐ[k] B)
    (p : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X) : CurvePoints X :=
  ⟨⟨CommAlgCat.of k B, hB⟩,
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
      (CommAlgCat.ofHom i ≫ (CommAlgCat.toReduction k).app (CommAlgCat.of k B)) p⟩

variable {A A' : CommAlgCat.{u} k} {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] {hB : Algebra.FiniteType k B} {hB' : Algebra.FiniteType k B'}
  {i : A →ₐ[k] B} {i' : A' →ₐ[k] B'} {p : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X}
  {p' : (algSpec (CommRingCat.of k)).obj (op A') ⟶ X}

/-- A map congruent to a restriction modulo nilpotents is a map of lifted points. -/
def liftedHom (h : B →ₐ[k] B') (r : A ⟶ A')
    (hp : (algSpec (CommRingCat.of k)).map r.op ≫ p = p')
    (hh : ∀ x, IsNilpotent (h (i x) - i' (r.hom x))) :
    liftedPoint B hB i p ⟶ liftedPoint B' hB' i' p' :=
  CategoryOfElements.homMk _ _ (ObjectProperty.homMk (CommAlgCat.ofHom h)) (by
    let F := (Scheme.schemePoints (CommRingCat.of k)).obj X
    change F.map ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom h))
        (F.map (CommAlgCat.ofHom i ≫ (CommAlgCat.toReduction k).app (CommAlgCat.of k B)) p) =
      F.map (CommAlgCat.ofHom i' ≫ (CommAlgCat.toReduction k).app (CommAlgCat.of k B')) p'
    have hp' : F.map r p = p' := hp
    rw [← hp']
    refine (Functor.map_comp_apply F _ _ p).symm.trans (Eq.trans ?_
      (Functor.map_comp_apply F _ _ p))
    refine congrArg (fun φ => F.map φ p) (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
    change Ideal.Quotient.mk (nilradical B') (h (i x)) =
      Ideal.Quotient.mk (nilradical B') (i' (r.hom x))
    rw [Ideal.Quotient.eq, mem_nilradical]
    exact hh x)

/-- The matrix over an algebra as global functions on its spectrum. -/
abbrev spectrumGlobal {R : Type u} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) Γ(Spec (CommRingCat.of R), ⊤) :=
  M.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

variable {W₁ W₂ : X.left.Opens} {a : Γ(X.left, W₁)} {b : Γ(X.left, W₂)}

/-- The map to the scheme of a point over an algebra. -/
abbrev algPointMap (p : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X) :
    Spec (CommRingCat.of A) ⟶ X.left :=
  p.left

/-- **A projection at a point gives one at every lifted point.** -/
theorem isPointProjection_liftedPoint {M : Matrix (Fin 2) (Fin 2) A} (ht : M.trace = 1)
    (hd : M.det = 0)
    (hM : IsLineProjection ((algPointMap p).app W₁ a) ((algPointMap p).app W₂ b)
      (spectrumGlobal M)) :
    IsPointProjection a b (liftedPoint B hB i p) (M.map i) := by
  refine ⟨(AddMonoidHom.map_trace i.toRingHom.toAddMonoidHom M).symm.trans
    ((congrArg i ht).trans (map_one i)),
    (i.toRingHom.map_det M).symm.trans ((congrArg i hd).trans (map_zero i)), ?_⟩
  let g : CommRingCat.of A ⟶ CommRingCat.of (B ⧸ nilradical B) :=
    CommRingCat.ofHom ((Ideal.Quotient.mk (nilradical B)).comp i.toRingHom)
  have hq : Spec.map g ≫ algPointMap p = pointMap (liftedPoint B hB i p) := rfl
  have key : ∀ q', Spec.map g ≫ algPointMap p = q' →
      IsLineProjection (q'.app W₁ a) (q'.app W₂ b)
        ((spectrumGlobal M).map (Spec.map g).appTop.hom) := by
    rintro _ rfl
    exact hM.map (Spec.map g)
  have hmat : (spectrumGlobal M).map (Spec.map g).appTop.hom = reducedGlobal (M.map i) := by
    ext x y
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality g) (M x y)).symm
  have := key _ hq
  rwa [hmat] at this

section FromSpec

variable {S : Scheme.{u}} {U₁ U₂ : S.Opens} {α : Γ(S, U₁)} {β : Γ(S, U₂)}
  (hab : (S.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op).hom α *
    (S.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op).hom β = 1)
  {U : S.Opens} (hU : IsAffineOpen U)

/-- Restrictions compose. -/
theorem res_res {T : Scheme.{u}} {A B C : (TopologicalSpace.Opens T)ᵒᵖ} (i : A ⟶ B) (j : B ⟶ C)
    (x : Γ(T, A.unop)) (l : A ⟶ C) :
    (T.presheaf.map j).hom ((T.presheaf.map i).hom x) = (T.presheaf.map l).hom x := by
  rw [Subsingleton.elim l (i ≫ j), T.presheaf.map_comp]
  rfl

/-- Restriction to the same open. -/
theorem res_self {T : Scheme.{u}} {A : (TopologicalSpace.Opens T)ᵒᵖ} (i : A ⟶ A)
    (x : Γ(T, A.unop)) : (T.presheaf.map i).hom x = x := by
  rw [Subsingleton.elim i (𝟙 A), T.presheaf.map_id]
  rfl

include hab in
/-- **The standard projection where the function is regular.** -/
theorem isLineProjection_fromSpec (h : U ≤ U₁) :
    IsLineProjection (hU.fromSpec.app U₁ α) (hU.fromSpec.app U₂ β)
      (spectrumGlobal !![1, (S.presheaf.map (homOfLE h).op).hom α; 0, 0]) := by
  have htop : hU.fromSpec ⁻¹ᵁ U = ⊤ := hU.fromSpec_preimage_self
  have hle : (⊤ : (Spec Γ(S, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U₁ :=
    htop.symm.le.trans (fun x hx => h hx)
  have hα : restrictGlobal (hU.fromSpec ⁻¹ᵁ U₁)
      ((Scheme.ΓSpecIso Γ(S, U)).inv.hom ((S.presheaf.map (homOfLE h).op).hom α)) =
      (hU.fromSpec.app U₁).hom α := by
    have h₁ := ConcreteCategory.congr_hom (hU.fromSpec.naturality (homOfLE h).op) α
    have h₂ := ConcreteCategory.congr_hom hU.fromSpec_app_self
      ((S.presheaf.map (homOfLE h).op).hom α)
    have h₄ := congrArg ((Spec Γ(S, U)).presheaf.map (homOfLE (show hU.fromSpec ⁻¹ᵁ U₁ ≤
      hU.fromSpec ⁻¹ᵁ U from le_top.trans htop.symm.le)).op).hom (h₂.symm.trans h₁)
    exact (res_res _ _ _ _).symm.trans (h₄.trans
      ((res_res _ _ _ (𝟙 _)).trans (res_self _ _)))
  refine ⟨by simp [spectrumGlobal, Matrix.trace_fin_two], ?_⟩
  rw [Fin.forall_fin_two]
  have he : ∀ W : (Spec Γ(S, U)).Opens, restrictGlobal W
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(S, U))).inv.hom 1) = 1 := fun W => by
    rw [map_one, map_one]
  have hb : restrictGlobal (hU.fromSpec ⁻¹ᵁ U₂)
      ((Scheme.ΓSpecIso Γ(S, U)).inv.hom ((S.presheaf.map (homOfLE h).op).hom α)) *
        (hU.fromSpec.app U₂).hom β = 1 := by
    let V := hU.fromSpec ⁻¹ᵁ U₂
    have hV : V ≤ hU.fromSpec ⁻¹ᵁ (U₁ ⊓ U₂) := le_inf (le_top.trans hle) le_rfl
    have h₁ := congrArg ((Spec Γ(S, U)).presheaf.map (homOfLE hV).op).hom
      (congrArg (hU.fromSpec.app (U₁ ⊓ U₂)).hom hab)
    rw [map_mul, map_mul, map_one, map_one] at h₁
    refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) h₁
    · refine Eq.trans ?_ (congrArg ((Spec Γ(S, U)).presheaf.map (homOfLE hV).op).hom
        (ConcreteCategory.congr_hom
          (hU.fromSpec.naturality (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op) α).symm)
      exact ((congrArg ((Spec Γ(S, U)).presheaf.map (homOfLE (le_top.trans hle : V ≤ _)).op).hom
        hα.symm).trans (res_res _ _ _ _)).symm.trans (res_res _ _ _ _).symm
    · refine Eq.trans ?_ (congrArg ((Spec Γ(S, U)).presheaf.map (homOfLE hV).op).hom
        (ConcreteCategory.congr_hom
          (hU.fromSpec.naturality (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op) β).symm)
      exact ((res_res _ _ _ (𝟙 _)).trans (res_self _ _)).symm
  refine ⟨⟨?_, ?_⟩, by simp [spectrumGlobal]⟩
  · simp only [spectrumGlobal, Matrix.map_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val_fin_one, he, one_mul]
    exact hα
  · simp only [spectrumGlobal, Matrix.map_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val_fin_one, he]
    exact hb.symm

/-- The matrix with the two coordinates exchanged. -/
theorem isLineProjection_swap {T : Scheme.{u}} {V₁ V₂ : T.Opens} {x : Γ(T, V₁)} {y : Γ(T, V₂)}
    {e : Matrix (Fin 2) (Fin 2) Γ(T, ⊤)} (he : IsLineProjection x y e) :
    IsLineProjection y x (e.submatrix Fin.rev Fin.rev) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← he.1, Matrix.trace_fin_two, Matrix.trace_fin_two, add_comm]
    rfl
  · exact ⟨(he.2 i.rev).2, (he.2 i.rev).1⟩

include hab in
/-- **The standard projection where the inverse is regular.** -/
theorem isLineProjection_fromSpec' (h : U ≤ U₂) :
    IsLineProjection (hU.fromSpec.app U₁ α) (hU.fromSpec.app U₂ β)
      (spectrumGlobal !![0, 0; (S.presheaf.map (homOfLE h).op).hom β, 1]) := by
  have hba : (S.presheaf.map (homOfLE (inf_le_left : U₂ ⊓ U₁ ≤ U₂)).op).hom β *
      (S.presheaf.map (homOfLE (inf_le_right : U₂ ⊓ U₁ ≤ U₁)).op).hom α = 1 := by
    have h := congrArg (S.presheaf.map (homOfLE (inf_comm U₂ U₁).le).op).hom hab
    rw [map_mul, map_one, mul_comm] at h
    refine Eq.trans ?_ h
    congr 1 <;> exact ConcreteCategory.congr_hom ((congrArg S.presheaf.map
      (Subsingleton.elim _ _)).trans (S.presheaf.map_comp _ _)) _
  have := isLineProjection_swap (isLineProjection_fromSpec hba hU h)
  convert this using 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end FromSpec

end RankOne

end
