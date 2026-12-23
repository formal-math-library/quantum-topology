import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.OpenEquations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LowerEntries

/-!
# Frames with the diagonal entries one

Let two decompositions of the strands of a web into lines be related by matrices. Where the diagonal
entries of these are invertible, there is exactly one choice of bases of the lines of the second
decomposition for which they are one. So the other entries are coordinates, and the invertible
matrices are an open part of an affine space over the quotient stack of the first decomposition.

## Main definitions

* `WebsterWilliamson.Web.frameDiagonal W k`: the product of the diagonal entries.
* `WebsterWilliamson.Web.unitLines W k`: the first decomposition, where they are invertible.
* `WebsterWilliamson.Web.universalFrame y`: the matrices with variables as entries.

## Main results

* `WebsterWilliamson.Web.isUniversal_universalFrame`: the fibre products of this map.
* `WebsterWilliamson.Web.entryIdeal_universalFrame`: the equations of triangular matrices.
* `WebsterWilliamson.Web.isUnit_mk_frameDiagonal`: the diagonal entries of triangular matrices are
  invertible.
-/

open Matrix

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack

variable {N : ℕ} (W : Web N)

/-- The entries off the diagonal of the matrices of the edges. -/
abbrev OffDiagonal : Type :=
  {p : W.Edge × Fin N × Fin N // W.edge p.1 p.2.1 = W.edge p.1 p.2.2 ∧ p.2.1 ≠ p.2.2}

variable {W} {ρ : W.Edge → Fin N → ℕ}

section Matrices

variable {A : Type*} [CommRing A]

open scoped Classical in
/-- The matrices with given entries off the diagonal and with the diagonal entries one. -/
def frameMatrix (v : W.OffDiagonal → A) (x : W.Edge) : Matrix (Fin N) (Fin N) A :=
  .of fun i j ↦ if h : W.edge x i = W.edge x j ∧ i ≠ j then v ⟨(x, i, j), h⟩
    else (1 : Matrix (Fin N) (Fin N) A) i j

variable (v : W.OffDiagonal → A)

theorem frameMatrix_apply (p : W.OffDiagonal) : frameMatrix v p.1.1 p.1.2.1 p.1.2.2 = v p :=
  dif_pos p.2

theorem frameMatrix_apply_self (x : W.Edge) (i : Fin N) : frameMatrix v x i i = 1 :=
  (dif_neg fun h ↦ h.2 rfl).trans (one_apply_eq i)

theorem frameMatrix_apply_eq_zero {x : W.Edge} {i j : Fin N} (h : W.edge x i ≠ W.edge x j) :
    frameMatrix v x i j = 0 :=
  (dif_neg fun h' ↦ h h'.1).trans (one_apply_ne fun h' ↦ h (congrArg _ h'))

theorem map_frameMatrix {B : Type*} [CommRing B] (f : A →+* B) (x : W.Edge) :
    (frameMatrix v x).map f = frameMatrix (f ∘ v) x := by
  ext i j
  change f (dite _ _ _) = dite _ _ _
  rw [apply_dite f]
  refine dite_congr rfl (fun _ ↦ rfl) fun _ ↦ ?_
  rw [one_apply, one_apply, apply_ite f, map_one, map_zero]

/-- A matrix with the diagonal entries one has this form. -/
theorem frameMatrix_eq {M : W.Edge → Matrix (Fin N) (Fin N) A} {x : W.Edge} (h : ∀ i, M x i i = 1)
    (h' : ∀ i j, W.edge x i ≠ W.edge x j → M x i j = 0) :
    frameMatrix (fun p : W.OffDiagonal ↦ M p.1.1 p.1.2.1 p.1.2.2) x = M x := by
  ext i j
  by_cases hij : W.edge x i = W.edge x j
  · obtain rfl | hne := eq_or_ne i j
    · rw [frameMatrix_apply_self, h]
    · exact frameMatrix_apply _ ⟨(x, i, j), hij, hne⟩
  · rw [frameMatrix_apply_eq_zero _ hij, h' i j hij]

/-- The determinant of a triangular matrix is the product of its diagonal entries. -/
theorem det_eq_prod_of_lowerEntries (hρ : ∀ x p q, W.edge x p = W.edge x q → ρ x p = ρ x q → p = q)
    {x : W.Edge} {M : Matrix (Fin N) (Fin N) A} (h : ∀ i j, W.edge x i ≠ W.edge x j → M i j = 0)
    (h' : ∀ p ∈ W.lowerEntries ρ x, M p.1 p.2 = 0) : M.det = ∏ i, M i i := by
  let f (i : Fin N) : Fin N ×ₗ ℕ := toLex (W.edge x i, ρ x i)
  have hf : Function.Injective f := fun i j hij ↦ by
    have hij := Prod.mk.inj (toLex.injective hij)
    exact hρ x i j hij.1 hij.2
  refine @det_of_isUpperTriangular _ _ _ _ _ _ (LinearOrder.lift' f hf) fun i j hij ↦ ?_
  by_cases he : W.edge x i = W.edge x j
  · refine h' (i, j) ⟨he, ?_⟩
    obtain hlt | hlt := Prod.Lex.toLex_lt_toLex.1 (show f j < f i from hij)
    · exact (hlt.ne he.symm).elim
    · exact hlt.2
  · exact h i j he

end Matrices

section Points

variable {k : Type} [CommRing k] {A : Type} [CommRing A] [Algebra k A]

/-- Diagonal matrices act on the entries of the matrices of the vertices. -/
theorem flags_smul_apply (t : W.Edge → Fin N → Aˣ) (z : (W.flags.stack k).Points A) (a : W.Vertex)
    (i j : Fin N) : (W.flags.points A
      ((W.flags.group (k := k) A).symm (fun x ↦ blockSubgroup.diagonal id (t x)) • z) a).1.1 i j =
        t (W.left a) i * (W.flags.points A z a).1.1 i j * ((t (W.right a) j)⁻¹ : Aˣ) :=
  blockSubgroup.diagonal_mul_mul_apply ..

/-- Every element of the group consists of diagonal matrices. -/
theorem exists_flags_group_eq (g : (W.flags.stack k).Group A) : ∃ t : W.Edge → Fin N → Aˣ,
    (W.flags.group (k := k) A).symm (fun x ↦ blockSubgroup.diagonal id (t x)) = g := by
  choose t ht using fun x ↦ blockSubgroup.bijective_diagonal.2 (W.flags.group A g x)
  exact ⟨t, (W.flags.group (k := k) A).injective (funext ht)⟩

end Points

/-- The universal property of a localisation of a polynomial ring. -/
theorem existsUnique_algHom_away {k A C ι : Type} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing C] [Algebra k C] (d : MvPolynomial ι A) (f : A →ₐ[k] C) (v : ι → C)
    (hd : IsUnit (MvPolynomial.eval₂ f.toRingHom v d)) : ∃! σ : Localization.Away d →ₐ[k] C,
      σ.comp (IsScalarTower.toAlgHom k A _) = f ∧
        σ ∘ algebraMap (MvPolynomial ι A) _ ∘ MvPolynomial.X = v := by
  let : Algebra A C := f.toRingHom.toAlgebra
  have : IsScalarTower k A C := .of_algHom f
  let e : MvPolynomial ι A →ₐ[k] C := (MvPolynomial.aeval v).restrictScalars k
  have h : (IsScalarTower.toAlgHom k (MvPolynomial ι A) (Localization.Away d)).comp
      (IsScalarTower.toAlgHom k A _) = IsScalarTower.toAlgHom k A _ :=
    AlgHom.ext fun a ↦ (IsScalarTower.algebraMap_apply A (MvPolynomial ι A) _ a).symm
  obtain ⟨σ, hσ, hσ'⟩ := existsUnique_comp_away d e hd
  refine ⟨σ, ⟨?_, funext fun i ↦ ?_⟩, fun τ hτ ↦ hσ' τ (AlgHom.coe_ringHom_injective ?_)⟩
  · rw [← h, ← AlgHom.comp_assoc, hσ]
    exact AlgHom.ext fun a ↦ MvPolynomial.aeval_C v a
  · exact congr($hσ (MvPolynomial.X i)).trans (MvPolynomial.aeval_X v i)
  · refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
    · rw [← h, ← AlgHom.comp_assoc] at hτ
      exact congr($(hτ.1) a).trans (MvPolynomial.aeval_C v a).symm
    · exact (congrFun hτ.2 i).trans (MvPolynomial.aeval_X v i).symm

variable (W) (k : Type) [CommRing k] [Fintype W.Edge]

/-- The product of the diagonal entries of the matrices of the new vertices. -/
def frameDiagonal : SemiInvariant (W.framed.flags.stack k) :=
  let p (x : W.Edge) (i : Fin N) : W.framed.flags.Pivot := ⟨.inr x, i, fun _ ↦ id, fun _ ↦ id⟩
  ⟨fun A _ _ z ↦ ∏ x, ∏ i, ((p x i).entry k).value z,
    fun A B _ _ _ _ f z ↦ by simp_rw [map_prod, SemiInvariant.map_value],
    fun A _ _ t z ↦ .prod _ _ _ fun x _ ↦ .prod _ _ _ fun i _ ↦
      ((p x i).entry k).associated_value_smul t z⟩

/-- The open part where the diagonal entries of the matrices of the new vertices are invertible. -/
abbrev unitFrames : QuotientStack k :=
  Weil.openSubstack (W.frameDiagonal k).openPart

/-- The first decomposition into lines, where the diagonal entries are invertible. -/
abbrev unitLines : Map (W.unitFrames k) (W.flags.stack k) :=
  (W.firstLines.map k).comp (W.frameDiagonal k).openPart.inclusion

variable {W k} {A : Type} [CommRing A] [Algebra k A]

theorem value_frameDiagonal (z : (W.framed.flags.stack k).Points A) :
    (W.frameDiagonal k).value z = ∏ x, ∏ i, (W.group A (frame z) x).1.1 i i :=
  rfl

/-- The point with given matrices that have the diagonal entries one. -/
def unitFrame (y : (W.flags.stack k).Points A) (v : W.OffDiagonal → A)
    (hv : IsUnit (∏ x, (frameMatrix v x).det)) : (W.unitFrames k).Points A :=
  ⟨(W.framed.flags.points A).symm (Sum.rec (W.flags.points A y) fun x ↦
    ⟨((isUnit_iff_isUnit_det _).2 (IsUnit.prod_univ_iff.1 hv x)).unit,
      fun _ _ ↦ frameMatrix_apply_eq_zero v⟩), by
    refine (congrArg IsUnit (value_frameDiagonal _)).mpr ?_
    refine IsUnit.prod_univ_iff.2 fun x ↦ IsUnit.prod_univ_iff.2 fun i ↦ ?_
    exact (congrArg IsUnit (frameMatrix_apply_self v x i)).mpr isUnit_one⟩

theorem mapPoint_unitFrame {y : (W.flags.stack k).Points A} {v : W.OffDiagonal → A}
    {hv : IsUnit (∏ x, (frameMatrix v x).det)} {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (hv' : IsUnit (∏ x, (frameMatrix (f ∘ v) x).det)) :
    mapPoint f (unitFrame y v hv) = unitFrame (mapPoint f y) (f ∘ v) hv' := by
  refine Subtype.ext ((W.framed.flags.points B).injective (funext ?_))
  rintro (a | x)
  · rfl
  · exact Subtype.ext (Units.ext (map_frameMatrix v f.toRingHom x))

/-- A point is given by matrices with the diagonal entries one, if these are the diagonal
entries. -/
theorem exists_eq_unitFrame (x : (W.unitFrames k).Points A)
    (hx : ∀ e i, (W.framed.flags.points A x.1 (.inr e)).1.1 i i = 1) :
    ∃ (v : W.OffDiagonal → A) (hv : IsUnit (∏ x, (frameMatrix v x).det)),
      x = unitFrame ((W.unitLines k).onPoints x) v hv := by
  let M (e : W.Edge) := (W.framed.flags.points A x.1 (.inr e)).1.1
  let v (p : W.OffDiagonal) : A := M p.1.1 p.1.2.1 p.1.2.2
  have hM (e : W.Edge) : frameMatrix v e = M e :=
    frameMatrix_eq (hx e) (W.framed.flags.points A x.1 (.inr e)).2
  refine ⟨v, IsUnit.prod_univ_iff.2 fun e ↦ ?_,
    Subtype.ext ((W.framed.flags.points A).injective (funext ?_))⟩
  · rw [hM]
    exact (isUnit_iff_isUnit_det _).1 (W.framed.flags.points A x.1 (.inr e)).1.isUnit
  · rintro (a | e)
    · rfl
    · exact Subtype.ext (Units.ext (hM e).symm)

/-- There is exactly one way to make the diagonal entries one. -/
theorem existsUnique_smul (x : (W.unitFrames k).Points A) (h : (W.flags.stack k).Group A) :
    ∃! g : (W.unitFrames k).Group A, (W.unitLines k).onGroup A g = h ∧
      ∀ e i, (W.framed.flags.points A (g • x).1 (.inr e)).1.1 i i = 1 := by
  obtain ⟨t, rfl⟩ := exists_flags_group_eq h
  have hx (e : W.Edge) (i : Fin N) : IsUnit ((W.framed.flags.points A x.1 (.inr e)).1.1 i i) :=
    IsUnit.prod_univ_iff.1 (IsUnit.prod_univ_iff.1 x.2 e) i
  let d (e : W.Edge) (i : Fin N) : Aˣ := t e i * (hx e i).unit
  refine ⟨(W.framed.flags.group A).symm fun e ↦ blockSubgroup.diagonal id (Sum.elim t d e),
    ⟨rfl, fun e i ↦ ?_⟩, fun g hg ↦ ?_⟩
  · refine (flags_smul_apply (W := W.framed) (Sum.elim t d) x.1 (.inr e) i i).trans ?_
    exact (d e i).mul_inv
  · obtain ⟨s, rfl⟩ := exists_flags_group_eq (W := W.framed) g
    obtain rfl : s ∘ .inl = t := funext fun e ↦ blockSubgroup.bijective_diagonal.1 (congrFun hg.1 e)
    refine congrArg (fun s : W.Edge ⊕ W.Edge → Fin N → Aˣ ↦ (W.framed.flags.group (k := k) A).symm
      fun e ↦ blockSubgroup.diagonal id (s e)) (funext ?_)
    rintro (e | e)
    · rfl
    · refine funext fun i ↦ Units.ext ?_
      have h := (flags_smul_apply (W := W.framed) s x.1 (.inr e) i i).symm.trans (hg.2 e i)
      exact ((s (.inr e) i).mul_inv_eq_one.1 h).symm

variable (W A) in
/-- The product of the determinants of the matrices with variables off the diagonal. -/
def unitDet : MvPolynomial W.OffDiagonal A :=
  ∏ x, (frameMatrix (W := W) MvPolynomial.X x).det

theorem map_unitDet {B : Type} [CommRing B] (f : MvPolynomial W.OffDiagonal A →+* B) :
    f (W.unitDet A) = ∏ x, (frameMatrix (f ∘ MvPolynomial.X) x).det := by
  rw [unitDet, map_prod]
  exact Finset.prod_congr rfl fun x _ ↦ (f.map_det _).trans (congrArg det (map_frameMatrix _ f x))

/-- The universal point with the diagonal entries one. -/
def universalFrame (y : (W.flags.stack k).Points A) :
    (W.unitFrames k).Points (Localization.Away (W.unitDet A)) :=
  unitFrame (mapPoint (IsScalarTower.toAlgHom k A _) y)
    (algebraMap (MvPolynomial W.OffDiagonal A) _ ∘ MvPolynomial.X) (by
      rw [← map_unitDet]
      exact IsLocalization.Away.algebraMap_isUnit _)

theorem mapPoint_universalFrame {y : (W.flags.stack k).Points A} {C : Type} [CommRing C]
    [Algebra k C] {f : A →ₐ[k] C} {v : W.OffDiagonal → C}
    {σ : Localization.Away (W.unitDet A) →ₐ[k] C}
    (hσ : σ.comp (IsScalarTower.toAlgHom k A (Localization.Away (W.unitDet A))) = f)
    (hσ' : σ ∘ algebraMap (MvPolynomial W.OffDiagonal A) _ ∘ MvPolynomial.X = v)
    (hv : IsUnit (∏ x, (frameMatrix v x).det)) :
    mapPoint σ (universalFrame y) = unitFrame (mapPoint f y) v hv := by
  subst hσ hσ'
  rw [universalFrame, mapPoint_unitFrame _ hv, mapPoint_comp]

theorem unitFrame_inj {y y' : (W.flags.stack k).Points A} {v v' : W.OffDiagonal → A}
    {hv : IsUnit (∏ x, (frameMatrix v x).det)} {hv' : IsUnit (∏ x, (frameMatrix v' x).det)}
    (h : unitFrame y v hv = unitFrame y' v' hv') : v = v' :=
  funext fun p ↦ (frameMatrix_apply v p).symm.trans
    (congr((W.framed.flags.points A ($h).1 (.inr p.1.1)).1.1 p.1.2.1 p.1.2.2).trans
      (frameMatrix_apply v' p))

theorem isUniversal_universalFrame (y : (W.flags.stack k).Points A) :
    (W.unitLines k).IsUniversal y (universalFrame y) 1 where
  smul_onPoints := one_smul _ _
  existsUnique {C} _ _ f x h hx := by
    obtain ⟨g, ⟨hg, hg'⟩, hu⟩ := existsUnique_smul x h
    obtain ⟨v, hv, h₁⟩ := exists_eq_unitFrame (g • x) hg'
    rw [Map.onPoints_smul, hg, hx] at h₁
    obtain ⟨σ, ⟨hσ, hσ'⟩, hu'⟩ := existsUnique_algHom_away (W.unitDet A) f v (by
      refine (congrArg IsUnit (map_unitDet (MvPolynomial.eval₂Hom f.toRingHom v))).mpr ?_
      exact (funext fun i ↦ MvPolynomial.eval₂_X f.toRingHom v i :
        MvPolynomial.eval₂Hom f.toRingHom v ∘ MvPolynomial.X = v).symm ▸ hv)
    refine ⟨(σ, g), ⟨hσ, h₁.trans (mapPoint_universalFrame hσ hσ' hv).symm, ?_⟩, ?_⟩
    · rw [map_one, one_mul, hg]
    · rintro ⟨τ, u⟩ ⟨e₁, e₂, e₃⟩
      have hv' : IsUnit (∏ x, (frameMatrix
          (τ ∘ algebraMap (MvPolynomial W.OffDiagonal A) _ ∘ MvPolynomial.X) x).det) := by
        have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (W.unitDet A))
          (W.unitDet A)).map τ
        exact (congrArg IsUnit (map_unitDet (τ.toRingHom.comp (algebraMap _ _)))).mp h
      have h₂ := e₂.trans (mapPoint_universalFrame e₁ rfl hv')
      have h₃ : (W.unitLines k).onGroup C u = h := by
        rw [← e₃, map_one, one_mul]
      obtain rfl := hu u ⟨h₃, fun e i ↦ h₂ ▸ frameMatrix_apply_self _ e i⟩
      exact Prod.ext (hu' τ ⟨e₁, unitFrame_inj (h₂.symm.trans h₁)⟩) rfl

theorem lowerIdeal_unitFrame (ρ : W.Edge → Fin N → ℕ) (y : (W.flags.stack k).Points A)
    (v : W.OffDiagonal → A) (hv : IsUnit (∏ x, (frameMatrix v x).det)) :
    lowerIdeal ρ (unitFrame y v hv).1 =
      Ideal.span (v '' {p | p.1.2 ∈ W.lowerEntries ρ p.1.1}) := by
  refine congrArg Ideal.span (Set.ext fun c ↦ ⟨?_, ?_⟩)
  · rintro ⟨a | x, p, hp, rfl⟩
    · exact hp.elim
    · have h : p.1 ≠ p.2 := fun h ↦ hp.2.ne (congrArg (ρ x) h.symm)
      exact ⟨⟨(x, p), hp.1, h⟩, hp, (frameMatrix_apply v ⟨(x, p), hp.1, h⟩).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨.inr p.1.1, p.1.2, hp, frameMatrix_apply v p⟩

/-- The equations of triangular frames, at the universal point. -/
theorem entryIdeal_universalFrame (E : W.Vertex → Set (Fin N × Fin N)) (ρ : W.Edge → Fin N → ℕ)
    (y : (W.flags.stack k).Points A) :
    ((entryIdeal (W := W.flags) E y).map MvPolynomial.C ⊔
        Ideal.span (MvPolynomial.X '' {p | p.1.2 ∈ W.lowerEntries ρ p.1.1})).map
          (algebraMap (MvPolynomial W.OffDiagonal A) (Localization.Away (W.unitDet A))) =
      entryIdeal (W := W.framed.flags) (Sum.elim E (W.lowerEntries ρ)) (universalFrame y).1 := by
  rw [entryIdeal_framed, universalFrame, lowerIdeal_unitFrame, Ideal.map_sup, Ideal.map_map,
    Ideal.map_span, ← Set.image_comp]
  congr 1
  exact map_entryIdeal (IsScalarTower.toAlgHom k A (Localization.Away (W.unitDet A))) y

variable (hρ : ∀ x p q, W.edge x p = W.edge x q → ρ x p = ρ x q → p = q)

include hρ

/-- Triangular matrices with the diagonal entries one are invertible. -/
theorem isUnit_mk_unitDet {I : Ideal (MvPolynomial W.OffDiagonal A)}
    (hI : ∀ p : W.OffDiagonal, p.1.2 ∈ W.lowerEntries ρ p.1.1 → MvPolynomial.X p ∈ I) :
    IsUnit (Ideal.Quotient.mk I (W.unitDet A)) := by
  rw [map_unitDet]
  refine IsUnit.prod_univ_iff.2 fun x ↦ ?_
  rw [det_eq_prod_of_lowerEntries hρ (fun _ _ ↦ frameMatrix_apply_eq_zero _) fun p hp ↦ ?_]
  · simp_rw [frameMatrix_apply_self, Finset.prod_const_one]
    exact isUnit_one
  · have h : p.1 ≠ p.2 := fun h ↦ hp.2.ne (congrArg (ρ x) h.symm)
    exact (frameMatrix_apply _ ⟨(x, p), hp.1, h⟩).trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (hI ⟨(x, p), hp.1, h⟩ hp))

/-- The diagonal entries of invertible triangular matrices are invertible. -/
theorem isUnit_mk_frameDiagonal (z : (W.framed.flags.stack k).Points A) {I : Ideal A}
    (hI : lowerIdeal ρ z ≤ I) :
    IsUnit (Ideal.Quotient.mk I ((W.frameDiagonal k).value z)) := by
  rw [value_frameDiagonal, map_prod]
  refine IsUnit.prod_univ_iff.2 fun x ↦ ?_
  let g := W.group A (frame z) x
  have h : ((Ideal.Quotient.mk I).mapMatrix g.1.1).det = ∏ i, Ideal.Quotient.mk I (g.1.1 i i) :=
    det_eq_prod_of_lowerEntries hρ (fun i j h ↦ (congrArg (Ideal.Quotient.mk I) (g.2 i j h)).trans
      (map_zero _))
      fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hI (mem_lowerIdeal z x hp))
  rw [map_prod, ← h, ← RingHom.map_det]
  exact ((isUnit_iff_isUnit_det _).1 g.1.isUnit).map _

end WebsterWilliamson.Web
