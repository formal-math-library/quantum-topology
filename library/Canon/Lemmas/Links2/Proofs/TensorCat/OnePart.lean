/-
The part of degree one of an object is the coreflection into the official trivial component.
-/
import Canon.Lemmas.TensorCat.GradingOnePart
import Canon.TensorCat.TrivialComponent

/-!
# The part of degree one of an object of a graded category

For a grading of a monoidal preadditive category in which idempotents split, the proofs attach to
every object `X` its part of degree `1`. This is the summand of `X` that belongs to the official
trivial component of the grading.

## Main results

* `Published2.Links.TensorCat.isBilimitOnePartBicone`: the part of degree `1` of a direct sum of
  homogeneous objects is the direct sum of those of degree `1`.
* `Published2.Links.TensorCat.onePartAdjunction`: taking the part of degree `1` is right adjoint to
  the inclusion of the trivial component.
* `Published2.Links.TensorCat.trivialComponent_iff_isIso_onePartι`: the trivial component consists
  of the objects that are their part of degree `1`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Published2.Links.TensorCat

variable {G : Type w} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C) [IsIdempotentComplete C]

/-- The part of degree `1` of a direct sum of homogeneous objects, with the injections and the
projections of the summands of degree `1`. -/
noncomputable def onePartBicone {n : ℕ} {g : Fin n → G} {Y : Fin n → C} (b : Bicone Y)
    (hY : ∀ i, γ.component (g i) (Y i)) : Bicone fun i : {i // g i = 1} => Y i where
  pt := γ.onePart b.pt
  π i := γ.onePartι b.pt ≫ b.π i
  ι i := b.ι i ≫ γ.onePartπ b.pt
  ι_π i j := by
    have hi : γ.component 1 (Y i) := (congrArg (γ.component · (Y i)) i.2).mp (hY i)
    have h := γ.comp_onePartπ_ι_assoc hi (b.ι i) (b.π j)
    simp only [Category.assoc] at h ⊢
    rw [h]
    split_ifs with hij
    · subst hij
      simp
    · exact bicone_ι_π_ne b fun e => hij (Subtype.ext e)

/-- **The part of degree `1` of a direct sum of homogeneous objects is the direct sum of the
summands of degree `1`**, for every object and each of its decompositions. -/
noncomputable def isBilimitOnePartBicone {n : ℕ} {g : Fin n → G} {Y : Fin n → C} (b : Bicone Y)
    (hb : b.IsBilimit) (hY : ∀ i, γ.component (g i) (Y i)) :
    (onePartBicone γ b hY).IsBilimit := by
  refine isBilimitOfTotal _ ?_
  have h0 : ∀ i, g i ≠ 1 → γ.onePartι b.pt ≫ b.π i = 0 := fun i hi =>
    γ.eq_zero_of_ne (Ne.symm hi) (γ.onePart_mem b.pt) (hY i) _
  let f : Fin n → (γ.onePart b.pt ⟶ γ.onePart b.pt) := fun i =>
    (γ.onePartι b.pt ≫ b.π i) ≫ b.ι i ≫ γ.onePartπ b.pt
  calc ∑ i : {i // g i = 1}, f i = ∑ i with g i = 1, f i :=
        (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ i, f i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rfl
        · exact (zero_comp.symm.trans (congrArg (· ≫ _) (h0 i h).symm))
    _ = γ.onePartι b.pt ≫ (∑ i, b.π i ≫ b.ι i) ≫ γ.onePartπ b.pt := by
        simp only [f, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 _ := by
        rw [IsBilimit.total hb]
        simp

/-- **Taking the part of degree `1` is right adjoint to the inclusion of the official trivial
component.** -/
noncomputable def onePartAdjunction : γ.trivialComponent.ι ⊣ γ.onePartFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Z X =>
        { toFun := fun f => ObjectProperty.homMk (f ≫ γ.onePartπ X)
          invFun := fun f => f.hom ≫ γ.onePartι X
          left_inv := fun f => (Category.assoc _ _ _).trans (γ.comp_onePartπ_ι Z.property f)
          right_inv := fun f => ObjectProperty.hom_ext _ <|
            (Category.assoc _ _ _).trans ((congrArg (f.hom ≫ ·) (γ.onePartι_π X)).trans
              (Category.comp_id f.hom)) }
      homEquiv_naturality_left_symm := fun f g => Category.assoc f.hom g.hom _
      homEquiv_naturality_right := fun {Z X Y} f g => ObjectProperty.hom_ext _ <| by
        change (f ≫ g) ≫ γ.onePartπ Y = (f ≫ γ.onePartπ X) ≫ γ.onePartι X ≫ g ≫ γ.onePartπ Y
        rw [Category.assoc, Category.assoc, γ.onePartπ_ι_assoc, γ.proj_comp_assoc,
          γ.proj_onePartπ] }

/-- An object belongs to the official trivial component exactly when it is its part of
degree `1`. -/
theorem trivialComponent_iff_isIso_onePartι (X : C) :
    γ.trivialComponent X ↔ IsIso (γ.onePartι X) := by
  constructor
  · intro h
    refine ⟨γ.onePartπ X, γ.onePartι_π X, ?_⟩
    rw [γ.onePartπ_ι, ← Category.id_comp (γ.proj 1 X), γ.comp_proj_of_mem h, if_pos rfl]
  · intro h
    have := γ.isClosedUnderIsomorphisms 1
    exact (γ.component 1).prop_of_iso (asIso (γ.onePartι X)) (γ.onePart_mem X)

end Published2.Links.TensorCat
