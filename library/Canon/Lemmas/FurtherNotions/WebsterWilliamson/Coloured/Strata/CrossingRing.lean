import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.CrossingEquations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.LocalRings

/-!
# The closed substack where the first columns of square blocks are zero

Where the first columns of the square blocks of a coloured diagram are zero, their image is a
summand of a vector bundle of the edge on the left. Its complements form an affine space. So this
closed substack has the same cohomology as the one of the web in which the summand is split off,
where the columns span it.

## Main results

* `WebsterWilliamson.Web.isTorsionEquiv_of_algebraMap_eq`: the functions over a point.
* `WebsterWilliamson.Web.bijective_mapExactFunctor_crossing`: the extensions.
-/

universe w w'

open CategoryTheory Matrix Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack Charts StatementNotions.WebsterWilliamson

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {I : ι → ℕ}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
  (hκ' : Function.Injective fun t ↦ W.left (κ t).vertex)
  (hlr : ∀ s t, W.left (κ s).vertex ≠ W.right (κ t).vertex)
  (h₁ : ∀ t (j : Fin (m t)), (j : ℕ) < I t → (κ t).col j ∉ Set.range (κ t).row)
  (h₂ : ∀ t (j : Fin (m t)), (j : ℕ) < I t → ∀ q,
    W.vertex (κ t).vertex q = W.vertex (κ t).vertex ((κ t).col j) ↔ q ∈ Set.range (κ t).row ∨
      W.edge (W.left (κ t).vertex) q = W.edge (W.left (κ t).vertex) ((κ t).col j))
  [Finite W.Edge]

instance : Finite (kernelWeb κ I).Edge := ‹Finite W.Edge›

section Rings

variable {k : Type} [CommRing k] {A : Type} [CommRing A] [Algebra k A]

variable (κ I) in
/-- The universal projectors over a point. -/
def projectorPoint (x : ((kernelWeb κ I).stack k).Points A) :
    ((kernelWeb κ I).projectors (kernelRows κ I) k).Points
      (BlockProjector.UniversalRing (kernelWeb κ I).edge (kernelRows κ I) A) :=
  ((mapPoint (IsScalarTower.toAlgHom k A _) x, BlockProjector.universal _ _ A) :
    ((kernelWeb κ I).stack k).Points _ × _)

include hκ hκ' hlr h₂ in
/-- The variety of the projectors whose images contain the first columns of the square blocks has
the same cohomology as the closed subscheme where these columns are zero. -/
theorem isTorsionEquiv_of_algebraMap_eq (J : UnitsResolution.{0, 0} k) {F : Type} [Field F]
    [IsAlgClosed F] [Algebra k F] [Algebra F A] [IsScalarTower k F A] {n : ℕ} (hn : (n : F) ≠ 0)
    {x : ((kernelWeb κ I).stack k).Points A} {f : A ⧸ entryIdeal (kernelEntries κ I) x →ₐ[k]
      BlockProjector.UniversalRing (kernelWeb κ I).edge (kernelRows κ I) A ⧸
        (crossingEquations κ I k).ideal (projectorPoint κ I x)}
    (hf : ∀ a, f (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A _ a)) :
    J.IsTorsionEquiv n f := by
  let E := crossingEquations κ I k
  let U := BlockProjector.UniversalRing (kernelWeb κ I).edge (kernelRows κ I) A
  let z := projectorPoint κ I x
  let B := A ⧸ entryIdeal (kernelEntries κ I) x
  let R := U ⧸ E.ideal z
  let π := Ideal.Quotient.mkₐ k (entryIdeal (kernelEntries κ I) x)
  let : Algebra B R := f.toRingHom.toAlgebra
  have : IsScalarTower k B R := .of_algHom f
  obtain ⟨e, he⟩ := exists_forall_ideal_eq_bot_iff hκ hκ' hlr h₂ (y := mapPoint π x) (by
    rw [← map_entryIdeal]
    exact Ideal.map_quotient_self _)
  let p (x) : BlockProjector ((kernelWeb κ I).edge x) (kernelRows κ I x) R :=
    (BlockProjector.universal _ _ A x).map (Ideal.Quotient.mk (E.ideal z))
  have hp := (he f p).1 (by
    refine Eq.trans ?_ (E.ideal_mapPoint_mk z)
    refine congrArg E.ideal (Prod.ext ?_ rfl)
    exact (mapPoint_comp f π x).symm.trans
      ((congrArg (mapPoint · x) (AlgHom.ext hf)).trans (mapPoint_comp _ _ x)))
  have hf' : f = IsScalarTower.toAlgHom k B R := rfl
  rw [hf']
  refine BlockProjector.isTorsionEquiv_of_existsUnique J hn (e := e) (p := p) hp fun C _ _ P hP ↦ ?_
  let : Algebra k C := ((algebraMap B C).comp (algebraMap k B)).toAlgebra
  have : IsScalarTower k B C := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra A C := ((algebraMap B C).comp π.toRingHom).toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq fun _ ↦ rfl
  let β : U →ₐ[A] C := BlockProjector.lift A P
  have hβ : (E.ideal z).map (β.restrictScalars k) = ⊥ := by
    refine (E.map_ideal _ z).trans (Eq.trans ?_ ((he (IsScalarTower.toAlgHom k B C) P).2 hP))
    refine congrArg E.ideal (Prod.ext ?_ (funext (BlockProjector.map_lift_universal P)))
    exact (mapPoint_comp (β.restrictScalars k) _ x).symm.trans
      ((congrArg (mapPoint · x) (AlgHom.ext β.commutes)).trans (mapPoint_comp _ π x))
  let γ : R →ₐ[B] C :=
    { Ideal.Quotient.lift (E.ideal z) β.toRingHom fun u hu ↦
        (Ideal.mem_bot (R := C)).1 (hβ ▸ Ideal.mem_map_of_mem (β.restrictScalars k) hu) with
      commutes' b := by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact (congrArg (Ideal.Quotient.lift (E.ideal z) β.toRingHom _) (hf b)).trans
          (β.commutes b) }
  have hγ (u : U) : γ (Ideal.Quotient.mk (E.ideal z) u) = β u := rfl
  have hγ' (x) : ((p x).map γ.toRingHom).matrix =
      (BlockProjector.universalMatrix _ _ A x).map β :=
    Matrix.ext fun i j ↦ hγ (BlockProjector.universalMatrix _ _ A x i j)
  refine ⟨γ, fun x ↦ BlockProjector.ext ((hγ' x).trans (BlockProjector.map_universalMatrix P x)),
    fun g hg ↦ AlgHom.ext fun r ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective r
  let g' : U →ₐ[A] C :=
    { g.toRingHom.comp (Ideal.Quotient.mk (E.ideal z)) with
      commutes' b := (congrArg g (hf b)).symm.trans (g.commutes (π b)) }
  have hg' : g' = β := BlockProjector.hom_ext fun x ↦
    (hg x).trans (BlockProjector.map_lift_universal P x).symm
  exact congr($hg' u)

end Rings

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

include hlr h₁ h₂ in
/-- **The closed substack where the first columns of the square blocks are zero** has the same
cohomology as the one where the image of these columns is a summand on the left. -/
theorem bijective_mapExactFunctor_crossing
    [HasExt.{w} (Sheaf (etaleTopology ((kernelWeb κ I).stack k) F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology ((crossingWeb κ I).stack k) F) (ModuleCat.{0} ℤ_[ℓ]))]
    (b : ℤ) {Y : Sheaf (etaleTopology ((kernelWeb κ I).stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
    {s : constantSheaf F ℓ ∅ b ⟶ Y} (hs : IsOpenQuotient (openSubstack_of_hom F
      (nonzeroPart (isBlockUnion_kernelEntries I hκ) k)) s)
    {Y' : Sheaf (etaleTopology ((crossingWeb κ I).stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
    {s' : constantSheaf F ℓ ∅ b ⟶ Y'} (hs' : IsOpenQuotient (openSubstack_of_hom F
      (nonzeroPart (isBlockUnion_crossingEntries (I := I) hκ hκ') k)) s')
    (hf : ((fromCrossing κ I).map k).IsSmooth) {r : (inverseImage hf ℤ_[ℓ]).obj Y ⟶ Y'}
    (hr : (inverseImage hf ℤ_[ℓ]).map s ≫ r = (constantIso F hf ℓ b).hom ≫ s')
    (X : Sheaf (etaleTopology ((kernelWeb κ I).stack k) F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X Y n ↦
      (x.mapExactFunctor (inverseImage hf ℤ_[ℓ])).comp (Ext.mk₀ r) (add_zero n) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  have hn (q : Chart ((kernelWeb κ I).stack k) F) : (ℓ ^ q.level : ℕ) ≠ (0 : F) := by
    rw [Nat.cast_pow, ← map_natCast (algebraMap k F)]
    exact pow_ne_zero _ ((map_ne_zero _).2 (NeZero.ne _))
  exact Equations.bijective_mapExactFunctor_comp_of_isLocalEquivalence
    (S := (crossingWeb κ I).stack k) (E := entryEquations (isBlockUnion_kernelEntries I hκ) k)
    (adj := (kernelWeb κ I).projectorAdjunction (kernelRows κ I) k F)
    (h := fun x ↦ entryIdeal_kernelEntries_le hκ hκ' h₁ x)
    (hp := fun q ↦ congrArg Chart.Hom.power (counit_projectorAdjunction q)) (hl := fun _ ↦ rfl)
    ((kernelWeb κ I).isLocalEquivalence_toProjectors (kernelRows κ I) k)
    (fun A _ _ x ↦ by rw [ideal_crossingEquations hκ hκ']; rfl)
    (fun q ↦ isTorsionEquiv_of_algebraMap_eq hκ hκ' hlr h₂ J (hn q) fun _ ↦ rfl) b hs hs' hf hr X n

end WebsterWilliamson.Web
