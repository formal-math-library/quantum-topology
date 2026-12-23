/-
The functor from the dotted Temperley–Lieb category to the Bar-Natan category of the annulus.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Functor
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Shifted

/-!
# The dotted Temperley–Lieb category and the annulus

The dotted Temperley–Lieb category maps to the Bar-Natan category of the annulus: `n` strands go to
`n` concentric circles.  On the morphisms such a functor is a family of linear maps that respects
the composition.  The lemmas are stated for any such family; the family of `exists_homs` takes a
diagram to its surface of revolution.

## Main definitions

* `FurtherNotions.AnnularCobordism.functorOfHoms`: the functor of a family of linear maps.

## Main results

* `FurtherNotions.AnnularCobordism.exists_homs`: the linear maps that take the dot, the cup and the cap
  to their surfaces of revolution.
-/

open Set TopologicalSpace CategoryTheory FoamCat FoamCat.DottedTL Bicategory

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

section

variable {k : Type} [CommRing k]

/-- Every 1-morphism of the dotted Temperley–Lieb bicategory is the object with as many strands as
it is long. -/
theorem obj_length (X : pt k ⟶ pt k) : obj k X.1.length = X :=
  Subtype.ext (eq_of_length_eq (by simp [obj, word]))

/-- A morphism keeps its degree when its ends are replaced by equal ones. -/
theorem eqToHom_comp_mem_deg {X X' Y Y' : pt k ⟶ pt k} (h : X' = X) (h' : Y = Y') {d : ℤ}
    {η : X ⟶ Y} : eqToHom h ≫ η ≫ eqToHom h' ∈ Grading.deg X' Y' d ↔ η ∈ Grading.deg X Y d := by
  subst h h'
  simp

variable (F : ∀ n m : ℕ, (obj k n ⟶ obj k m) →ₗ[k] Mor k (roundCurve n) (roundCurve m))

/-- The functor that takes `n` strands to `n` concentric circles and is given by linear maps on the
morphisms. -/
def functorOfHoms (hid : ∀ n, F n n (𝟙 _) = cls k (cylinder (roundCurve n)))
    (hcomp : ∀ {n m l : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k l),
      F n l (f ≫ g) = comp _ _ _ (F n m f) (F m l g)) :
    (pt k ⟶ pt k) ⥤ BarNatan k annulus where
  obj X := ⟨roundCurve X.1.length⟩
  map {X Y} η := F _ _ (eqToHom (obj_length X) ≫ η ≫ eqToHom (obj_length Y).symm)
  map_id X := by
    rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
    exact hid _
  map_comp η θ := by
    refine Eq.trans ?_ (hcomp _ _)
    simp

variable {F} {hid : ∀ n, F n n (𝟙 _) = cls k (cylinder (roundCurve n))}
  {hcomp : ∀ {n m l : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k l),
    F n l (f ≫ g) = comp _ _ _ (F n m f) (F m l g)}

instance : (functorOfHoms F hid hcomp).Additive where
  map_add {X Y f g} := by
    refine Eq.trans ?_ ((F _ _).map_add _ _)
    simp [functorOfHoms]

instance : (functorOfHoms F hid hcomp).Linear k where
  map_smul {X Y} f c := by
    refine Eq.trans ?_ ((F _ _).map_smul c _)
    simp [functorOfHoms]

/-- The functor is faithful if all the linear maps are injective. -/
theorem faithful_functorOfHoms (h : ∀ n m, Function.Injective (F n m)) :
    (functorOfHoms F hid hcomp).Faithful where
  map_injective e := (cancel_mono _).1 ((cancel_epi _).1 (h _ _ e))

/-- The functor is full if all the linear maps are surjective. -/
theorem full_functorOfHoms (h : ∀ n m, Function.Surjective (F n m)) :
    (functorOfHoms F hid hcomp).Full where
  map_surjective {X Y} f := by
    obtain ⟨η, hη⟩ := h _ _ f
    exact ⟨eqToHom (obj_length X).symm ≫ η ≫ eqToHom (obj_length Y), by
      refine (congrArg (F _ _) ?_).trans hη
      simp⟩

/-- The functor respects and reflects the degree if all the linear maps do. -/
theorem functorOfHoms_mem_degreePart_iff
    (h : ∀ {n m : ℕ} {d : ℤ} {f : obj k n ⟶ obj k m},
      F n m f ∈ degreePart k (roundCurve n) (roundCurve m) d ↔
        f ∈ Grading.deg (obj k n) (obj k m) d)
    {X Y : pt k ⟶ pt k} {d : ℤ} {η : X ⟶ Y} : (functorOfHoms F hid hcomp).map η ∈
      degreePart k ((functorOfHoms F hid hcomp).obj X).curve
        ((functorOfHoms F hid hcomp).obj Y).curve d ↔ η ∈ Grading.deg X Y d :=
  h.trans (eqToHom_comp_mem_deg _ _)

/-- The images of a morphism under the linear maps, for two ways to write the numbers of strands,
agree up to the identifications of the shifted curves. -/
theorem mk_comp_eqToHom {n n' m m' : ℕ} {t s : ℤ} (h : n' = n) (h' : m' = m)
    (η : obj k n ⟶ obj k m)
    (p : F n' m' (eqToHom (congrArg (obj k) h) ≫ η ≫ eqToHom (congrArg (obj k) h'.symm)) ∈
      degreePart k (roundCurve n') (roundCurve m') (t - s))
    (q : F n m η ∈ degreePart k (roundCurve n) (roundCurve m) (t - s)) :
    (⟨_, p⟩ : (⟨roundCurve n', t⟩ : ShiftedCurve k annulus) ⟶ ⟨roundCurve m', s⟩) ≫
        eqToHom (congrArg (fun i => (⟨roundCurve i, s⟩ : ShiftedCurve k annulus)) h') =
      eqToHom (congrArg (fun i => (⟨roundCurve i, t⟩ : ShiftedCurve k annulus)) h) ≫
        (⟨_, q⟩ : (⟨roundCurve n, t⟩ : ShiftedCurve k annulus) ⟶ ⟨roundCurve m, s⟩) := by
  subst h h'
  simp

end

/-- **The surfaces of revolution of diagrams.**  Over a field of characteristic zero there are
bijective linear maps from the morphisms of the dotted Temperley–Lieb category to the linear
combinations of dotted surfaces that respect composition and the degree and take the generators to
their surfaces of revolution. -/
theorem exists_homs (k : Type) [Field k] [CharZero k] :
    ∃ F : ∀ n m : ℕ, (obj k n ⟶ obj k m) →ₗ[k] Mor k (roundCurve n) (roundCurve m),
      (∀ n, F n n (𝟙 _) = cls k (cylinder (roundCurve n))) ∧
        (∀ {n m l : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k l),
          F n l (f ≫ g) = comp _ _ _ (F n m f) (F m l g)) ∧
        (∀ {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n) (hm : a + g.cod + b = m),
          F n m (gen g a b hn hm) = cls k (genSurface g a b hn hm)) ∧
        (∀ n m, Function.Bijective (F n m)) ∧
        ∀ {n m : ℕ} {d : ℤ} {f : obj k n ⟶ obj k m},
          F n m f ∈ degreePart k (roundCurve n) (roundCurve m) d ↔
            f ∈ Grading.deg (obj k n) (obj k m) d :=
  ⟨genHom k, genHom_id k, genHom_comp, genHom_gen, genHom_bijective, genHom_mem_degreePart_iff⟩

end FurtherNotions.AnnularCobordism
