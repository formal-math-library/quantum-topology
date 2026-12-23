import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.HalfBraiding

/-!
# Half-braidings are invertible

A natural family of 2-morphisms `s i ⊗ y ⟶ y ⊗ s j` that is compatible with the tensor product and
invertible for the units is invertible for every object with duals.

## Main results

* `isIso_halfBraiding`: half-braidings past objects with duals are invertible.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l m : ι}

/-- A 2-morphism is split epi if its image under the dual is. -/
theorem isSplitEpi_of_toDual {y : D.hom i j} {y' : D.hom j i} {ev : D.tensor y' y ⟶ D.unit j}
    {coev : D.unit i ⟶ D.tensor y y'} (ζ : coevLeft coev ≫ evRight ev ≅ 𝟙 y) {p p' : y ⟶ y}
    (θ : p ⟶ p') [IsSplitEpi ((toDual ev).map θ)] : IsSplitEpi θ := by
  have h := NatIso.naturality_2 (dualIso ev coev ζ) θ
  have : IsSplitEpi ((dualIso ev coev ζ).hom.app p ≫ (toDual ev ⋙ ofDual coev).map θ ≫
      (dualIso ev coev ζ).inv.app p') :=
    have : IsSplitEpi ((toDual ev ⋙ ofDual coev).map θ) :=
      inferInstanceAs (IsSplitEpi ((ofDual coev).map ((toDual ev).map θ)))
    inferInstance
  rwa [h] at this

/-- A 2-morphism is invertible if its image under the dual is. -/
theorem isIso_of_toDual {y : D.hom i j} {y' : D.hom j i} {ev : D.tensor y' y ⟶ D.unit j}
    {coev : D.unit i ⟶ D.tensor y y'} (ζ : coevLeft coev ≫ evRight ev ≅ 𝟙 y) {p p' : y ⟶ y}
    (θ : p ⟶ p') [IsIso ((toDual ev).map θ)] : IsIso θ :=
  (NatIso.isIso_map_iff (dualIso ev coev ζ) θ).2
    (inferInstanceAs (IsIso ((ofDual coev).map ((toDual ev).map θ))))

section

variable {s : ∀ i, D.EndUnit i}
  (h : ∀ {i j : ι} (x : D.hom i j), (D.actRight x).obj (s i) ⟶ (D.actLeft x).obj (s j))
  (hn : ∀ {i j : ι} {x y : D.hom i j} (f : x ⟶ y), h x ▷ f ≫ (D.swapLeft (s j) f).hom =
    (D.swapRight (s i) f).hom ≫ f ◁ h y)
  (ht : ∀ {i j l : ι} (x : D.hom i j) (y : D.hom j l), h (D.tensor x y) =
    eqToHom (D.actRight_tensor x y _) ≫ ((D.right y).map x x).map (h x) ≫
      eqToHom (D.act_middle x y _) ≫ ((D.left x).map y y).map (h y) ≫
        eqToHom (D.actLeft_tensor x y _).symm)
  (hu : ∀ i, IsIso (h (D.unit i)))

omit h hn ht hu in
/-- An endomorphism in the middle, as a 1-morphism to the unit. -/
theorem toDual_middle {y : D.hom i j} {y' : D.hom j i} (ev : D.tensor y' y ⟶ D.unit j)
    (z : D.EndUnit i) : ((D.right y).map _ _).obj ((D.actLeft y').obj z) ≫ ev =
      (toDual ev).obj ((D.actRight y).obj z) :=
  congrArg (· ≫ ev) (D.act_middle y' y z)

/-- The half-braiding past the first factor of a dual pair, as a 2-morphism to the unit. -/
def firstFactor {y : D.hom i j} {y' : D.hom j i} (ev : D.tensor y' y ⟶ D.unit j) :
    ((D.right y).map _ _).obj ((D.actRight y').obj (s j)) ≫ ev ⟶
      (toDual ev).obj ((D.actRight y).obj (s i)) :=
  ((D.right y).map _ _).map (h y') ▷ ev ≫ eqToHom (toDual_middle ev (s i))

include hn ht hu in
/-- The factors of the half-braiding past a dual pair compose to an invertible 2-morphism. -/
theorem isIso_dual {y : D.hom i j} {y' : D.hom j i} (ev : D.tensor y' y ⟶ D.unit j) :
    IsIso (firstFactor h ev ≫ (toDual ev).map (h y)) := by
  have h₁ := hn ev
  have := hu j
  rw [← Iso.eq_comp_inv] at h₁
  have h₂ : IsIso (h (D.tensor y' y) ▷ ev) := by
    rw [h₁]; infer_instance
  let a : ((D.right y).map _ _).obj ((D.actRight y').obj (s j)) ≫ ev ≅
      (D.actRight (D.tensor y' y)).obj (s j) ≫ ev := eqToIso (eq_of_arr (by simp))
  let c : (D.actLeft (D.tensor y' y)).obj (s j) ≫ ev ≅ (toDual ev).obj ((D.actLeft y).obj (s j)) :=
    eqToIso (eq_of_arr (by simp))
  have h₃ : firstFactor h ev ≫ (toDual ev).map (h y) = a.hom ≫ h (D.tensor y' y) ▷ ev ≫ c.hom := by
    rw [ht y' y]
    apply eq_of_cell
    simp [a, c, firstFactor]
  rw [h₃]
  infer_instance

include hn ht hu in
/-- A half-braiding past an object with a dual is split epi. -/
theorem isSplitEpi_halfBraiding (y : D.hom i j) (hy : ∃ y', D.IsDualPair y y') :
    IsSplitEpi (h y) := by
  obtain ⟨y', ev, coev, ⟨e⟩, -⟩ := hy
  let ζ : coevLeft coev ≫ evRight ev ≅ 𝟙 y := castIso e (by simp) rfl
  have h₁ := isIso_dual h hn ht hu ev
  have : IsSplitEpi ((toDual ev).map (h y)) :=
    IsSplitEpi.mk' ⟨inv (firstFactor h ev ≫ (toDual ev).map (h y)) ≫ firstFactor h ev, by simp⟩
  exact isSplitEpi_of_toDual ζ (h y)

include hn ht hu in
/-- **A half-braiding past objects with duals is invertible.** -/
theorem isIso_halfBraiding (hd : D.HasDuals) (y : D.hom i j) : IsIso (h y) := by
  obtain ⟨y', ev, coev, ⟨e⟩, -⟩ := (hd y).1
  let ζ : coevLeft coev ≫ evRight ev ≅ 𝟙 y := castIso e (by simp) rfl
  have h₁ := isIso_dual h hn ht hu ev
  have h₂ := isSplitEpi_halfBraiding h hn ht hu y' (hd y').1
  have h₃ : IsSplitEpi (firstFactor h ev) := by
    have : IsSplitEpi (((D.right y).map _ _).map (h y') ▷ ev) :=
      inferInstanceAs (IsSplitEpi ((postcomp _ ev).map (((D.right y).map _ _).map (h y'))))
    unfold firstFactor
    infer_instance
  have h₄ : Mono (firstFactor h ev) := mono_of_mono _ ((toDual ev).map (h y))
  have h₅ : IsIso (firstFactor h ev) := isIso_of_mono_of_isSplitEpi _
  have : IsIso ((toDual ev).map (h y)) := IsIso.of_isIso_comp_left (firstFactor h ev) _
  exact isIso_of_toDual ζ (h y)

end

end FurtherProofs.MultifusionClassification
