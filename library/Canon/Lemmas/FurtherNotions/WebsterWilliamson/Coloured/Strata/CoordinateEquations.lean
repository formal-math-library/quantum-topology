import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedRings

/-!
# Closed substacks whose equations are coordinates

Let the fibres of a map of quotient stacks be affine spaces. Let the equations of a closed substack
of the source be those of a closed substack of the target, together with some of the coordinates of
the fibres. Then the two closed substacks have the same cohomology.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.bijective_mapExactFunctor_comp_of_isUniversal`: a
  criterion by the functions on closed subschemes of universal points.
* `WebsterWilliamson.QuotientStack.Equations.bijective_mapExactFunctor_comp_of_coordinates`
-/

universe u v w w'

open CategoryTheory Abelian StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.EtaleCohomology

open MvPolynomial

variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] {s : Set ι} {I : Ideal A}
  {I' : Ideal (MvPolynomial ι A)} (hI : I' = I.map C ⊔ Ideal.span (X '' s))

open scoped Classical in
/-- The quotient of a polynomial ring by an ideal of scalars and by some of the variables is a
polynomial ring in the others. -/
def coordinatesEquiv : MvPolynomial ↥sᶜ (A ⧸ I) ≃+* MvPolynomial ι A ⧸ I' :=
  have h₁ (a : A) (ha : a ∈ I) : ((Ideal.Quotient.mk I').comp C) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (hI ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem C ha))
  let f : MvPolynomial ι A →+* MvPolynomial ↥sᶜ (A ⧸ I) :=
    eval₂Hom (C.comp (Ideal.Quotient.mk I)) fun i ↦ if h : i ∈ s then 0 else X ⟨i, h⟩
  have h₂ (a : MvPolynomial ι A) (ha : a ∈ I') : f a = 0 := by
    have h : I' ≤ RingHom.ker f := by
      rw [hI, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le]
      refine ⟨fun a ha ↦ ?_, ?_⟩
      · simp [f, Ideal.Quotient.eq_zero_iff_mem.2 ha]
      · rintro _ ⟨i, hi, rfl⟩
        simp [f, hi]
    exact h ha
  .ofRingHom (eval₂Hom (Ideal.Quotient.lift I _ h₁) fun i ↦ Ideal.Quotient.mk I' (X i.1))
    (Ideal.Quotient.lift I' f h₂)
    (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a ↦ by simp [f]) fun i ↦ by
      by_cases hi : i ∈ s
      · have : X i ∈ I' := hI ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨i, hi, rfl⟩)
        simp [f, Ideal.Quotient.eq_zero_iff_mem.2 this]
      · simp [f, hi]))
    (MvPolynomial.ringHom_ext (fun a ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp [f]) fun i ↦ by
        have : i.1 ∉ s := i.2
        simp [f, this])

include hI in
/-- An algebra over an algebraically closed field has the same cohomology of roots of unity as the
closed subscheme of an affine space over it where some coordinates vanish. -/
theorem UnitsResolution.isTorsionEquiv_quotientMap (J : UnitsResolution.{u, v} k) {F : Type u}
    [Field F] [IsAlgClosed F] [Algebra k F] [Algebra F A] [IsScalarTower k F A] {N : ℕ}
    (hN : (N : F) ≠ 0) [Finite ι]
    (h : I ≤ I'.comap (IsScalarTower.toAlgHom k A (MvPolynomial ι A))) :
    J.IsTorsionEquiv N
      (Ideal.quotientMapₐ I' (IsScalarTower.toAlgHom k A (MvPolynomial ι A)) h) := by
  let e : MvPolynomial ↥sᶜ (A ⧸ I) ≃ₐ[k] MvPolynomial ι A ⧸ I' :=
    .ofRingEquiv (f := coordinatesEquiv hI) fun c ↦
      (eval₂_C _ _ (algebraMap k (A ⧸ I) c)).trans (Ideal.Quotient.lift_mk ..)
  have he : Ideal.quotientMapₐ I' (IsScalarTower.toAlgHom k A (MvPolynomial ι A)) h =
      (e : MvPolynomial ↥sᶜ (A ⧸ I) →ₐ[k] MvPolynomial ι A ⧸ I').comp
        (IsScalarTower.toAlgHom k (A ⧸ I) (MvPolynomial ↥sᶜ (A ⧸ I))) :=
    Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun a ↦
      ((eval₂_C _ _ (Ideal.Quotient.mk I a)).trans (Ideal.Quotient.lift_mk ..)).symm
  exact (congrArg (J.IsTorsionEquiv N) he).mpr ((FlasqueComplex.isTorsionEquiv_algEquiv e).comp
    (J.isTorsionEquiv_mvPolynomial hN (A ⧸ I) ↥sᶜ))

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack.Equations

open Chart Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {φ : Map S T} (hφ : φ.IsSmooth)
  {E : Equations T} {E' : Equations S} [NeZero (ℓ : k)] [IsAlgClosed F] (b : ℤ)
  {Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} {s : constantSheaf F ℓ ∅ b ⟶ Y}
  (hs : IsOpenQuotient (openSubstack_of_hom F E.openPart) s)
  {Y' : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {s' : constantSheaf F ℓ ∅ b ⟶ Y'}
  (hs' : IsOpenQuotient (openSubstack_of_hom F E'.openPart) s')
  {r : (inverseImage hφ ℤ_[ℓ]).obj Y ⟶ Y'}
  (hr : (inverseImage hφ ℤ_[ℓ]).map s ≫ r =
    locallyConstantPullback hφ (Z := ∅) (Z' := ∅) (fun _ h ↦ h.elim) _ _ ≫ s')

section Universal

variable {B : Chart T F → Type} [∀ q, CommRing (B q)] [∀ q, Algebra k (B q)] [∀ q, Algebra F (B q)]
  [∀ q, IsScalarTower k F (B q)] [∀ q, Algebra.FiniteType F (B q)] [∀ q, Algebra q.ring (B q)]
  [∀ q, IsScalarTower k q.ring (B q)] [∀ q, IsScalarTower F q.ring (B q)]
  {x : ∀ q, S.Points (B q)} {g : ∀ q, T.Group (B q)}
  (hx : ∀ q : Chart T F, φ.IsUniversal q.point (x q) (g q))

/-- The fibre products with charts given by universal points. -/
def universalAdjunction : chartMap (F := F) hφ ⊣ chartPullback hφ (fun q ↦ (hx q).projection hφ)
    fun q ↦ (hx q).bijective_projection hφ :=
  chartAdjunction _ _ _

omit [IsAlgClosed F] in
theorem counit_universalAdjunction (q : Chart T F) :
    (universalAdjunction hφ hx).counit.app q = (hx q).projection hφ :=
  (congrArg (· ≫ (hx q).projection hφ) ((chartMap hφ).map_id _)).trans (Category.id_comp _)

variable (h : ∀ {A : Type} [CommRing A] [Algebra k A] (x : S.Points A),
    E.ideal (φ.onPoints x) ≤ E'.ideal x)
  {J : UnitsResolution.{0, 0} k}
  (hJ : ∀ (q : Chart T F) (h : E.ideal q.point ≤ (E'.ideal (x q)).comap
    (IsScalarTower.toAlgHom k q.ring (B q))), J.IsTorsionEquiv (ℓ ^ q.level)
      (Ideal.quotientMapₐ (E'.ideal (x q)) (IsScalarTower.toAlgHom k q.ring (B q)) h))

include hx h hJ hs hs' hr in
/-- The inverse image for a smooth map preserves the cohomology of closed substacks, if the closed
subschemes of the universal points over charts have the same cohomology as those of the charts. -/
theorem bijective_mapExactFunctor_comp_of_isUniversal
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))]
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X Y n ↦
      (x.mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp (Ext.mk₀ r) (add_zero n) := by
  let adj := universalAdjunction hφ hx
  have hε := counit_universalAdjunction hφ hx
  refine bijective_mapExactFunctor_comp (adj := adj) (h := h) (hp := fun q ↦ ?_)
    (hl := fun q ↦ rfl) (J := J) b hs hs' hr (fun q ↦ ?_) X n
  · rw [hε]
    rfl
  · have e : (adj.counit.app q).algHom = IsScalarTower.toAlgHom k q.ring (B q) := by
      rw [hε]
      rfl
    have key := hJ q (e ▸ Ideal.map_le_iff_le_comap.1
      ((E.map_ideal_point (adj.counit.app q)).le.trans (h _)))
    exact key

end Universal

section Coordinates

variable {ι : Type} [Finite ι] {Z : Set ι}
  (hx : ∀ (A : Type) [CommRing A] [Algebra k A] (y : T.Points A),
    ∃ (x : S.Points (MvPolynomial ι A)) (g : T.Group (MvPolynomial ι A)), φ.IsUniversal y x g ∧
      E'.ideal x = (E.ideal y).map MvPolynomial.C ⊔ Ideal.span (MvPolynomial.X '' Z))

omit [Fintype k] [Finite ι] in
include hx in
theorem ideal_onPoints_le {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) :
    E.ideal (φ.onPoints x) ≤ E'.ideal x := by
  obtain ⟨x₀, g, h, h'⟩ := hx A (φ.onPoints x)
  obtain ⟨⟨f, c⟩, ⟨h₁, h₂, -⟩, -⟩ := h.existsUnique (AlgHom.id k A) x 1
    ((one_smul _ _).trans (mapPoint_id _).symm)
  intro a ha
  have ha' : MvPolynomial.C a ∈ E'.ideal x₀ :=
    h' ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem MvPolynomial.C ha)
  have key := Ideal.mem_map_of_mem f ha'
  rw [E'.map_ideal, ← h₂, E'.ideal_smul] at key
  exact (congr($h₁ a) : f (MvPolynomial.C a) = a) ▸ key

include hx hs hs' hr in
/-- The inverse image for a map whose fibres are affine spaces preserves the cohomology of closed
substacks, if their equations are those of the target and some of the coordinates. -/
theorem bijective_mapExactFunctor_comp_of_coordinates
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))]
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X Y n ↦
      (x.mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp (Ext.mk₀ r) (add_zero n) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  choose x g h h' using fun q : Chart T F ↦ hx q.ring q.point
  refine bijective_mapExactFunctor_comp_of_isUniversal hφ b hs hs' hr h (ideal_onPoints_le hx)
    (J := J) (fun q hq ↦ J.isTorsionEquiv_quotientMap (h' q) (F := F) ?_ hq) X n
  rw [Nat.cast_pow, ← map_natCast (algebraMap k F)]
  exact pow_ne_zero _ ((map_ne_zero _).2 (NeZero.ne _))

end Coordinates

end WebsterWilliamson.QuotientStack.Equations
