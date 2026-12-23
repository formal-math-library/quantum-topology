import Canon.LanglandsStatement.GradedVec
import Canon.Lemmas.FusionFieldTheory.Pivotal.TwistedRegular
import Canon.Other.Proofs.Category.Fusion.VecG

/-!
# One-dimensional graded vector spaces

The proofs describe a graded vector space by a finite homogeneous basis, and its maps by matrices;
the line `δ_g` has one basis vector, of degree `g`. Officially a graded vector space is a family of
vector spaces, and the line of degree `g` is the ground field placed in degree `g`. The functor that
sends a homogeneous basis to the space it spans is an equivalence between the two kinds of graded
vector spaces, and it matches the lines, for every field and every monoid of degrees.

## Main results

* `realise`, `isEquivalence_realise`: the equivalence.
* `realise_delta`: it sends the line `δ_g` in `Vec_G^ω` to the official line of degree `g`.
* `realise_line`: the same for the lines in the finite tensor category `Vec_G` of a finite group.
-/

noncomputable section

open CategoryTheory MonoidalCategory LanglandsStatement

universe u

namespace Published2.Links.GradedVect

variable {k : Type u} [Field k] {G : Type u}

/-- The part of degree `l` of the space spanned by a homogeneous basis: the coordinate vectors that
vanish outside the basis vectors of degree `l`. -/
def part (X : Canon.GradedVect k G) (l : G) : Submodule k (X.Index → k) where
  carrier := {v | ∀ s, X.degree s ≠ l → v s = 0}
  add_mem' hv hw s h := by rw [Pi.add_apply, hv s h, hw s h, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c v hv s h := by rw [Pi.smul_apply, hv s h, smul_zero]

/-- A matrix that preserves degrees maps each part to the part of the same degree. -/
theorem vecMul_mem_part {X Y : Canon.GradedVect k G} (f : X ⟶ Y) (l : G) {v : X.Index → k}
    (hv : v ∈ part X l) : (Canon.GradedVect.matrix f).vecMulLinear v ∈ part Y l := fun t ht => by
  refine Finset.sum_eq_zero fun s _ => ?_
  show v s * Canon.GradedVect.matrix f s t = 0
  by_cases hs : X.degree s = l
  · rw [Canon.GradedVect.matrix_eq_zero f fun h => ht (h.symm.trans hs), mul_zero]
  · rw [hv s hs, zero_mul]

/-- The map between the parts of degree `l` given by a matrix that preserves degrees. -/
def partMap {X Y : Canon.GradedVect k G} (f : X ⟶ Y) (l : G) : part X l →ₗ[k] part Y l :=
  (Canon.GradedVect.matrix f).vecMulLinear.restrict fun _ => vecMul_mem_part f l

/-- The family of the parts of the space spanned by a homogeneous basis. The official degrees are
written additively. -/
def parts : Canon.GradedVect k G ⥤ GradedObject (Additive G) (ModuleCat.{u} k) where
  obj X l := ModuleCat.of k (part X l.toMul)
  map f l := ModuleCat.ofHom (partMap f l.toMul)
  map_id X := by
    classical
    funext l
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
    exact (congrArg (Matrix.vecMul v.1) Canon.GradedVect.matrix_id).trans (Matrix.vecMul_one v.1)
  map_comp f g := by
    funext l
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
    exact (Matrix.vecMul_vecMul v.1 _ _).symm

open scoped Classical in
/-- A basis vector, as an element of the part of its degree. -/
def basisVector (X : Canon.GradedVect k G) (s : X.Index) : part X (X.degree s) :=
  ⟨Pi.single s 1, fun t ht => Pi.single_eq_of_ne (fun h => ht (by rw [h])) 1⟩

/-- The value of the map of a matrix at a basis vector is the row of the matrix. -/
theorem partMap_basisVector {X Y : Canon.GradedVect k G} (f : X ⟶ Y) (s : X.Index) (t : Y.Index) :
    (partMap f _ (basisVector X s)).1 t = Canon.GradedVect.matrix f s t := by
  classical
  exact congrFun (Matrix.single_one_vecMul s (Canon.GradedVect.matrix f)) t

/-- Linear maps out of a part agree if they agree on the basis vectors in it. -/
theorem part_hom_ext {X : Canon.GradedVect k G} {l : G} {M : Type*} [AddCommGroup M] [Module k M]
    {φ ψ : part X l →ₗ[k] M}
    (h : ∀ (s : X.Index) (hs : X.degree s = l), φ (hs ▸ basisVector X s) =
      ψ (hs ▸ basisVector X s)) : φ = ψ := by
  classical
  refine LinearMap.ext fun v => ?_
  have hv : v = ∑ s, if hs : X.degree s = l then v.1 s • (hs ▸ basisVector X s) else 0 := by
    refine Subtype.ext (funext fun t => ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single t]
    · split_ifs with ht
      · subst ht
        simp [basisVector]
      · exact v.2 t ht
    · intro s _ hst
      split_ifs with hs
      · subst hs
        simp [basisVector, hst.symm]
      · rfl
    · simp
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · rw [map_smul, map_smul, h s hs]
  · rw [map_zero, map_zero]

instance : (parts (k := k) (G := G)).Faithful where
  map_injective {X Y f g} h := by
    refine Canon.GradedVect.hom_ext fun s t => ?_
    rw [← partMap_basisVector, ← partMap_basisVector]
    exact congrArg (fun φ : part X (X.degree s) →ₗ[k] part Y (X.degree s) =>
      (φ (basisVector X s)).1 t) (congrArg ModuleCat.Hom.hom (congrFun h (.ofMul (X.degree s))))

instance : (parts (k := k) (G := G)).Full where
  map_surjective {X Y} φ := by
    let c (s : X.Index) : part Y (X.degree s) := (φ (.ofMul (X.degree s))).hom (basisVector X s)
    refine ⟨Canon.GradedVect.homMk (fun s t => (c s).1 t) fun s t h => (c s).2 t h.symm, ?_⟩
    funext l
    refine ModuleCat.hom_ext (part_hom_ext fun s hs => ?_)
    obtain rfl : Additive.ofMul (X.degree s) = l := hs
    exact Subtype.ext (funext fun t => partMap_basisVector _ s t)

open scoped Classical in
/-- A part has the basis vectors of its degree as a basis. -/
def partEquiv (X : Canon.GradedVect k G) (l : G) :
    part X l ≃ₗ[k] ({s : X.Index // X.degree s = l} → k) where
  toFun v s := v.1 s
  invFun w := ⟨fun s => if h : X.degree s = l then w ⟨s, h⟩ else 0, fun _ h => dif_neg h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext (funext fun s => by
    by_cases h : X.degree s = l
    · exact dif_pos h
    · exact (dif_neg h).trans (v.2 s h).symm)
  right_inv w := funext fun s => dif_pos s.2

/-- The dimension of a part is the number of basis vectors of its degree. -/
theorem finrank_part (X : Canon.GradedVect k G) (l : G) :
    Module.finrank k (part X l) = Nat.card {s : X.Index // X.degree s = l} := by
  classical
  rw [(partEquiv X l).finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- A homogeneous basis spans a graded vector space of finite total dimension. -/
theorem isFiniteFamily_parts (X : Canon.GradedVect k G) :
    IsFiniteFamily.{u} (parts.{u}.obj X) := by
  refine ⟨fun l => inferInstanceAs (Module.Finite k (part X l.toMul)),
    (Set.finite_range fun s => Additive.ofMul (X.degree s)).subset fun l hl => ?_⟩
  by_contra h
  refine not_subsingleton_iff_nontrivial.2 hl ⟨fun v w => Subtype.ext (funext fun s => ?_)⟩
  have hs : X.degree s ≠ l.toMul := fun e => h ⟨s, e⟩
  exact (v.2 s hs).trans (w.2 s hs).symm

/-- Two families of finite-dimensional spaces of the same dimensions are isomorphic. -/
theorem nonempty_iso_of_finrank {Λ : Type u} [AddMonoid Λ] [DecidableEq Λ]
    {A B : FinGradedVec k Λ} (h : ∀ l, Module.finrank k (A.obj l) = Module.finrank k (B.obj l)) :
    Nonempty (A ≅ B) :=
  ⟨ObjectProperty.isoMk _ <| GradedObject.isoMk _ _ fun l =>
    have := A.2.1 l
    have := B.2.1 l
    (LinearEquiv.ofFinrankEq (A.obj l) (B.obj l) (h l)).toModuleIso⟩

variable [Monoid G] [DecidableEq (Additive G)]

/-- The functor that sends a finite homogeneous basis to the graded vector space that it spans, and
a matrix to the linear map of which it is the matrix. -/
def realise : Canon.GradedVect k G ⥤ FinGradedVec k (Additive G) :=
  (IsFiniteFamily (k := k) (Λ := Additive G)).lift parts isFiniteFamily_parts

/-- The dimension of a homogeneous part is the number of basis vectors of its degree. -/
theorem finrank_realise (X : Canon.GradedVect k G) (l : Additive G) :
    Module.finrank k ((realise.obj X).obj l) = Nat.card {s : X.Index // X.degree s = l.toMul} :=
  finrank_part X l.toMul

instance : (realise (k := k) (G := G)).Full := inferInstanceAs
  ((IsFiniteFamily (k := k) (Λ := Additive G)).lift parts isFiniteFamily_parts).Full

instance : (realise (k := k) (G := G)).Faithful := inferInstanceAs
  ((IsFiniteFamily (k := k) (Λ := Additive G)).lift parts isFiniteFamily_parts).Faithful

instance : (realise (k := k) (G := G)).EssSurj where
  mem_essImage A := by
    let B (l : Additive G) := Module.Free.ChooseBasisIndex k (A.obj l)
    have hfin : ∀ l, Module.Finite k (A.obj l) := A.2.1
    have : Finite {l : Additive G // Nontrivial (A.obj l)} := A.2.2
    have hB (p : Σ l, B l) : Nontrivial (A.obj p.1) :=
      ⟨Module.Free.chooseBasis k (A.obj p.1) p.2, 0, (Module.Free.chooseBasis k _).ne_zero p.2⟩
    have : Finite (Σ l, B l) :=
      Finite.of_injective (β := Σ l : {l : Additive G // Nontrivial (A.obj l)}, B l.1)
        (fun p => ⟨⟨p.1, hB p⟩, p.2⟩) fun p q h => by
          obtain ⟨l, b⟩ := p
          obtain ⟨l', b'⟩ := q
          simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h
          exact Sigma.ext h.1 h.2
    have : Fintype (Σ l, B l) := Fintype.ofFinite _
    let X : Canon.GradedVect k G := { Index := Σ l, B l, degree := fun p => p.1.toMul }
    exact ⟨X, nonempty_iso_of_finrank fun l => (finrank_realise X l).trans <|
      (Nat.card_congr (Equiv.sigmaSubtype l)).trans
        (Module.finrank_eq_nat_card_basis (Module.Free.chooseBasis k (A.obj l))).symm⟩

/-- Graded vector spaces given by homogeneous bases are the official graded vector spaces of finite
dimension. -/
instance isEquivalence_realise : (realise (k := k) (G := G)).IsEquivalence where

/-- The official line of degree `g` has dimension one in degree `g` and zero in all others. -/
theorem finrank_character {Λ : Type u} [AddMonoid Λ] [DecidableEq Λ] (g l : Λ) :
    Module.finrank k ((FinGradedVec.character (k := k) g).obj l) = if g = l then 1 else 0 := by
  split_ifs with h
  · exact (GradedObject.singleObjApplyIsoOfEq g (𝟙_ (ModuleCat.{u} k)) l
      h.symm).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  · have : Subsingleton ((FinGradedVec.character (k := k) g).obj l) :=
      ModuleCat.subsingleton_of_isZero
        (GradedObject.isInitialSingleObjApply g (𝟙_ (ModuleCat.{u} k)) l (Ne.symm h)).isZero
    exact Module.finrank_zero_of_subsingleton

/-- The space with one basis vector, of degree `g`, is the official line of degree `g`. -/
theorem nonempty_realise_single (g : G) :
    Nonempty (realise.obj (Canon.GradedVect.single g : Canon.GradedVect k G) ≅
      FinGradedVec.character (Additive.ofMul g)) :=
  nonempty_iso_of_finrank fun l => by
    rw [finrank_realise, finrank_character]
    split_ifs with h
    · exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => h)).trans Nat.card_unique
    · have : IsEmpty {s : PUnit.{u + 1} // g = l.toMul} := ⟨fun s => h s.2⟩
      exact Nat.card_of_isEmpty

/-- The line `δ_g` of the proofs is the official line of degree `g`, whatever the three-cocycle that
twists the associator. -/
theorem realise_delta (ω : Canon.ThreeCocycle G kˣ) (g : G) :
    Nonempty (realise.obj (Canon.VecG.δ ω g : Canon.GradedVect k G) ≅
      FinGradedVec.character (Additive.ofMul g)) :=
  nonempty_realise_single g

section matrixModel

variable {k : Type} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The official matrix model of graded vector spaces has the same objects and morphisms as the
model of the proofs. -/
def ofMatrixModel : TensorCat.VecG k ω ⥤ Canon.GradedVect k G where
  obj X := { Index := X.ι, degree := X.deg }
  map f := ⟨TensorCat.VecG.mat f, fun _ _ h => TensorCat.VecG.mat_eq_zero f h⟩
  map_id X := Canon.GradedVect.matrix_injective <|
    (Canon.GradedVect.matrix_id (X := { Index := X.ι, degree := X.deg })).symm
  map_comp _ _ := rfl

instance : (ofMatrixModel (ω := ω)).Faithful where
  map_injective h := TensorCat.VecG.mat_injective (congrArg Canon.GradedVect.matrix h)

instance : (ofMatrixModel (ω := ω)).Full where
  map_surjective f := ⟨TensorCat.VecG.ofMat f.1 f.2, rfl⟩

instance : (ofMatrixModel (ω := ω)).EssSurj where
  mem_essImage X := by
    classical
    exact ⟨TensorCat.VecG.Obj.of k ω X.Index X.degree, ⟨Iso.refl _⟩⟩

instance isEquivalence_ofMatrixModel : (ofMatrixModel (ω := ω)).IsEquivalence where

/-- The line of degree `h` in the finite tensor category `Vec_H` is the official line of degree
`h`, for every finite group `H`. -/
theorem realise_line [Finite G] [DecidableEq (Additive G)] (g : G) :
    Nonempty ((ofMatrixModel ⋙ realise).obj (FusionFieldTheory.line k g) ≅
      FinGradedVec.character (Additive.ofMul g)) :=
  nonempty_realise_single g

end matrixModel

end Published2.Links.GradedVect
