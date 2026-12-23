import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Gluing families on the two ends and the side of a cylinder

For a simplicial subset `S` of `T` the two ends and the side over `S` form a simplicial subset of
the cylinder `Δ[1] × T`.  Two maps to functors on `T` with the same restriction to `S` are the
ends of one to functors on that subset which is constant over the side.

## Main definitions and results

* `InfinityCat.flipHom`: a family of functors on `B` as a family of functors on `A`.
* `InfinityCat.cylinderSub`: the ends and the side.
* `InfinityCat.exists_cylinderSub_family`: the glued family.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

variable {A A' B B' Y T : SSet.{u}}

/-- A family indexed by `A` of functors on `B` as a family indexed by `B` of functors on `A`. -/
def flipHom (h : A ⟶ (ihom B).obj Y) : B ⟶ (ihom A).obj Y :=
  MonoidalClosed.curry ((β_ _ _).hom ≫ MonoidalClosed.uncurry h)

theorem flipHom_flipHom (h : A ⟶ (ihom B).obj Y) : flipHom (flipHom h) = h := by
  rw [flipHom, flipHom, uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry]

theorem flipHom_injective : Function.Injective (flipHom : (A ⟶ (ihom B).obj Y) → _) :=
  fun h h' e => by rw [← flipHom_flipHom h, e, flipHom_flipHom]

theorem flipHom_comp_pre (h : A ⟶ (ihom B).obj Y) (f : B' ⟶ B) :
    flipHom (h ≫ (pre f).app Y) = f ≫ flipHom h := by
  rw [flipHom, flipHom, uncurry_pre_app, ← curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc]

theorem comp_flipHom (i : A' ⟶ A) (h : A ⟶ (ihom B).obj Y) :
    flipHom (i ≫ h) = flipHom h ≫ (pre i).app Y := by
  rw [flipHom, flipHom, uncurry_natural_left, curry_pre_app,
    BraidedCategory.braiding_naturality_left_assoc]

variable (S : T.Subcomplex)

/-- The ends and the side over `S` of the cylinder on `T`. -/
abbrev cylinderSub : (Δ[1] ⊗ T : SSet.{u}).Subcomplex :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd S

/-- An end of the cylinder, in the ends and the side. -/
def cylinderEnd (i : Fin 2) : T ⟶ (cylinderSub S : SSet.{u}) :=
  Subcomplex.lift (HomInitial.endMap i T) (by
    rintro d _ ⟨x, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
    exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _
      (show stdSimplex.obj₀Equiv.symm i ∈ _ by simp [boundary_obj_eq_univ]))

/-- The side of the cylinder, in the ends and the side. -/
def cylinderSide : Δ[1] ⊗ (S : SSet.{u}) ⟶ (cylinderSub S : SSet.{u}) :=
  Subcomplex.lift (Δ[1] ◁ S.ι) (by
    rintro d _ ⟨x, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl x.2.2))

/-- Maps on the ends and the side are equal when they are on each of them. -/
theorem cylinderSub_hom_ext {W : SSet.{u}} {f g : (cylinderSub S : SSet.{u}) ⟶ W}
    (h₀ : cylinderEnd S 0 ≫ f = cylinderEnd S 0 ≫ g)
    (h₁ : cylinderEnd S 1 ≫ f = cylinderEnd S 1 ≫ g)
    (h : cylinderSide S ≫ f = cylinderSide S ≫ g) : f = g := by
  ext d ⟨⟨t, x⟩, hq⟩
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hq with hx | ht
  · exact congrArg (fun φ : Δ[1] ⊗ (S : SSet.{u}) ⟶ W => φ.app d (t, ⟨x, hx⟩)) h
  · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · exact congrArg (fun φ : T ⟶ W => φ.app d x) h₀
    · exact congrArg (fun φ : T ⟶ W => φ.app d x) h₁

/-- The ends and the side contain the vertices of the cylinder. -/
theorem mem_cylinderSub_zero (b : (Δ[1] ⊗ T : SSet.{u}) _⦋0⦌) :
    b ∈ (cylinderSub S).obj (op ⦋0⦌) :=
  (Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inr (show b.1 ∈ _ by simp [boundary_obj_eq_univ]))

/-- Two families of functors on `T` with one restriction to `S` are the ends of a family of
functors on the ends and the side, constant over the side. -/
theorem exists_cylinderSub_family (g₀ g₁ : B ⟶ (ihom T).obj Y)
    (h : g₀ ≫ (pre S.ι).app Y = g₁ ≫ (pre S.ι).app Y) :
    ∃ s : B ⟶ (ihom (cylinderSub S : SSet.{u})).obj Y,
      s ≫ (pre (cylinderEnd S 0)).app Y = g₀ ∧ s ≫ (pre (cylinderEnd S 1)).app Y = g₁ ∧
      s ≫ (pre (cylinderSide S)).app Y = g₀ ≫ (pre S.ι).app Y ≫ (pre (snd Δ[1] _)).app Y := by
  have h' : S.ι ≫ flipHom g₀ = S.ι ≫ flipHom g₁ := by
    rw [← flipHom_comp_pre, ← flipHom_comp_pre, h]
  obtain ⟨f, hf₀, hf₁, hfG⟩ := HomInitial.exists_glue_ends S (snd _ _ ≫ S.ι ≫ flipHom g₀)
    (flipHom g₀) (flipHom g₁) (by rw [lift_snd_assoc, Category.id_comp])
    (by rw [lift_snd_assoc, Category.id_comp, h'])
  refine ⟨flipHom f, flipHom_injective ?_, flipHom_injective ?_, flipHom_injective ?_⟩
  · rw [flipHom_comp_pre, flipHom_flipHom]
    ext d x
    exact hf₀ d _ rfl
  · rw [flipHom_comp_pre, flipHom_flipHom]
    ext d x
    exact hf₁ d _ rfl
  · rw [flipHom_comp_pre, flipHom_flipHom, ← Category.assoc, flipHom_comp_pre, flipHom_comp_pre]
    ext d ⟨t, x⟩
    exact hfG d ⟨(t, x.1), _⟩ x.2

end InfinityCat
