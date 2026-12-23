import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Basic
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Staircases with a given fold

Let `W` be a diagram of pinned planes over Segal's category whose objects have inverses for the
tensor product. The isomorphism classes of simplices over one label form commutative monoids, on
which the operators act. For an edge `f` from `a` to `b` and an edge `l` from `b` to `a`, a
computation in these monoids gives a staircase whose fold has the edges `f`, `l`, `f`: its first and
last components are `f`, and the second is the product of `l` with the inverses of `a` and `b`.

## Main results

* `FurtherProofs.RelativeLoops.exists_operator`: the action of the operators on classes.
* `FurtherProofs.RelativeLoops.exists_of_components`: simplices over three labels, from their
  components.
* `FurtherProofs.RelativeLoops.exists_isStaircase`: the staircase.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.Bridge HigherCat.SegalDiagram

variable {W : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hW : ∀ m, IsPinned (W.obj m)) (hP : ∀ l, SegalDiagram (simplexDiagram hW l))
  (hinv : ∀ a : gammaLevel (simplexDiagram hW 0) 1, HasInverse (hP 0) a)

/-- The isomorphism class of a simplex over one label. -/
noncomputable abbrev simplexClass {l : ℕ} (x : levelPoint (W.obj (1 : ℕ)) l) :
    Skeleton (gammaLevel (simplexDiagram hW l) 1) :=
  toSkeleton ⟨x⟩

/-- An operator acts on the isomorphism classes of simplices by a homomorphism. -/
theorem exists_operator {l l' : ℕ} (θ : ⦋l'⦌ ⟶ ⦋l⦌) :
    letI := (hP l).monoidalCategory
    letI := (hP l').monoidalCategory
    ∃ F : Skeleton (gammaLevel (simplexDiagram hW l) 1) →*
        Skeleton (gammaLevel (simplexDiagram hW l') 1),
      ∀ x : levelPoint (W.obj (1 : ℕ)) l,
        F (simplexClass hW x) = simplexClass hW (levelMap θ x) := by
  let := (hP l).monoidalCategory
  let := (hP l).symmetricCategory
  let := (hP l').monoidalCategory
  let := (hP l').symmetricCategory
  obtain ⟨_⟩ := nonempty_braided_map (simplexMap hW θ) (hP l) (hP l')
  exact ⟨Skeleton.monoidHom (levelFunctor (simplexMap hW θ) 1), fun x =>
    Functor.mapSkeleton_obj_toSkeleton (levelFunctor (simplexMap hW θ) 1) ⟨x⟩⟩

/-- Three simplices over one label are the components of a simplex over three labels, and the class
of its fold is their product. -/
theorem exists_of_components {l : ℕ} (x : Fin 3 → levelPoint (W.obj (1 : ℕ)) l) :
    letI := (hP l).monoidalCategory
    ∃ Z : levelPoint (W.obj (3 : ℕ)) l,
      (∀ i, Nonempty ((⟨mapPoint (W.map (SegalGamma.segalMorphism 3 i)) Z⟩ :
        HoPoint ((hW (1 : ℕ)).segal l)) ≅ ⟨x i⟩)) ∧
      simplexClass hW (mapPoint (W.map foldThree) Z) =
        simplexClass hW (x 0) * simplexClass hW (x 1) * simplexClass hW (x 2) := by
  let := (hP l).monoidalCategory
  let I := (hP l).liftIso fun i => ⟨x i⟩
  refine ⟨((hP l).lift fun i => ⟨x i⟩).point, fun i => ⟨(I i).symm⟩, ?_⟩
  refine (toSkeleton_eq_toSkeleton_iff.2 ⟨(hP l).foldIso split₁₂₃
    ((hP l).foldIso split₁₂ (I 0) (I 1)) (I 2)⟩).symm.trans ?_
  exact (Skeleton.toSkeleton_tensorObj _ _).trans
    (congrArg (· * _) (Skeleton.toSkeleton_tensorObj _ _))

include hinv in
/-- A staircase whose fold has the edges `f`, `l`, `f`. -/
theorem exists_isStaircase (f l : levelPoint (W.obj (1 : ℕ)) 1)
    (h₁ : Nonempty ((⟨endOf f⟩ : HoPoint ((hW (1 : ℕ)).segal 0)) ≅ ⟨startOf l⟩))
    (h₂ : Nonempty ((⟨endOf l⟩ : HoPoint ((hW (1 : ℕ)).segal 0)) ≅ ⟨startOf f⟩)) :
    ∃ (y : levelPoint (W.obj (1 : ℕ)) 1) (Z : levelPoint (W.obj (3 : ℕ)) 3),
      IsStaircase hW Z ![f, y, f] ∧ HasInverseEnds hW (hP 0) f y ∧
      Nonempty ((⟨edgeOf _ (mapPoint (W.map foldThree) Z) 0 1⟩ :
        HoPoint ((hW (1 : ℕ)).segal 1)) ≅ ⟨f⟩) ∧
      Nonempty ((⟨edgeOf _ (mapPoint (W.map foldThree) Z) 1 2⟩ :
        HoPoint ((hW (1 : ℕ)).segal 1)) ≅ ⟨l⟩) ∧
      Nonempty ((⟨edgeOf _ (mapPoint (W.map foldThree) Z) 2 3⟩ :
        HoPoint ((hW (1 : ℕ)).segal 1)) ≅ ⟨f⟩) := by
  let := fun k => (hP k).monoidalCategory
  let := fun k => (hP k).symmetricCategory
  have hop := fun {k k' : ℕ} (θ : ⦋k'⦌ ⟶ ⦋k⦌) => exists_operator hW hP θ
  choose F hF using @hop
  have hid : ∀ {k : ℕ} {θ : ⦋k⦌ ⟶ ⦋k⦌} (_ : θ = 𝟙 _) (x : levelPoint (W.obj (1 : ℕ)) k),
      levelMap θ x = x := fun e x => by simp [levelMap, e]
  have hu : ∀ x : levelPoint (W.obj (1 : ℕ)) 0, ∃ y : levelPoint (W.obj (1 : ℕ)) 0,
      simplexClass hW x * simplexClass hW y = 1 := fun x => by
    obtain ⟨y, hy⟩ := hinv ⟨x⟩
    exact ⟨y.point, (Skeleton.toSkeleton_tensorObj _ _).symm.trans
      (toSkeleton_eq_toSkeleton_iff.2 hy)⟩
  obtain ⟨a, ha⟩ := hu (startOf f)
  obtain ⟨b, hb⟩ := hu (endOf f)
  have hl₀ : simplexClass hW (startOf l) = simplexClass hW (endOf f) :=
    (toSkeleton_eq_toSkeleton_iff.2 h₁).symm
  have hl₁ : simplexClass hW (endOf l) = simplexClass hW (startOf f) :=
    toSkeleton_eq_toSkeleton_iff.2 h₂
  -- the middle edge, and its ends
  let s : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.σ 0
  have hs : ∀ (θ : ⦋0⦌ ⟶ ⦋1⦌) (x : levelPoint (W.obj (1 : ℕ)) 0),
      F θ (F s (simplexClass hW x)) = simplexClass hW x := fun θ x => by
    rw [hF, hF, IsPinned.levelMap_levelMap rfl, hid (Subsingleton.elim _ _)]
  obtain ⟨y, hy⟩ : ∃ y : levelPoint (W.obj (1 : ℕ)) 1, simplexClass hW y =
      F s (simplexClass hW b) * (simplexClass hW l * F s (simplexClass hW a)) := by
    obtain ⟨y, hy⟩ := Quotient.exists_rep
      (F s (simplexClass hW b) * (simplexClass hW l * F s (simplexClass hW a)))
    exact ⟨y.point, hy⟩
  have hy₀ : simplexClass hW (startOf y) = simplexClass hW a := by
    rw [← hF, hy, map_mul, map_mul, hs, hs, hF, hl₀, ← mul_assoc, mul_comm (simplexClass hW b), hb,
      one_mul]
  have hy₁ : simplexClass hW (endOf y) = simplexClass hW b := by
    rw [← hF, hy, map_mul, map_mul, hs, hs, hF, hl₁, ha, mul_one]
  -- the staircase, and the edges of its fold
  obtain ⟨Z, hZ, hZ'⟩ := exists_of_components hW hP fun i => levelMap (stepMap i) (![f, y, f] i)
  have hθ : ∀ θ : ⦋1⦌ ⟶ ⦋3⦌, simplexClass hW (levelMap θ (mapPoint (W.map foldThree) Z)) =
      simplexClass hW (levelMap (θ ≫ stepMap 0) f) * simplexClass hW (levelMap (θ ≫ stepMap 1) y) *
        simplexClass hW (levelMap (θ ≫ stepMap 2) f) := fun θ => by
    rw [← hF, hZ', map_mul, map_mul, hF, hF, hF, IsPinned.levelMap_levelMap rfl,
      IsPinned.levelMap_levelMap rfl, IsPinned.levelMap_levelMap rfl]
    rfl
  have hs₀ : ∀ {φ : ⦋1⦌ ⟶ ⦋1⦌} (_ : φ = s ≫ SimplexCategory.δ 1) x,
      simplexClass hW (levelMap φ x) = F s (simplexClass hW (startOf x)) := fun e x => by
    rw [e, ← IsPinned.levelMap_levelMap rfl, hF]
  have hs₁ : ∀ {φ : ⦋1⦌ ⟶ ⦋1⦌} (_ : φ = s ≫ SimplexCategory.δ 0) x,
      simplexClass hW (levelMap φ x) = F s (simplexClass hW (endOf x)) := fun e x => by
    rw [e, ← IsPinned.levelMap_levelMap rfl, hF]
  have ha' : F s (simplexClass hW a) * F s (simplexClass hW (startOf f)) = 1 := by
    rw [← map_mul, mul_comm, ha, map_one]
  have hb' : F s (simplexClass hW (endOf f)) * F s (simplexClass hW b) = 1 := by
    rw [← map_mul, hb, map_one]
  have e₀ := hθ (SimplexCategory.mkOfLe 0 1 (by decide))
  have e₁ := hθ (SimplexCategory.mkOfLe 1 2 (by decide))
  have e₂ := hθ (SimplexCategory.mkOfLe 2 3 (by decide))
  rw [hid (by decide), hs₀ (by decide), hs₀ (by decide), hy₀, mul_assoc, ha', mul_one] at e₀
  rw [hs₁ (by decide), hid (by decide), hs₀ (by decide), hy, ← mul_assoc, hb', one_mul, mul_assoc,
    ha', mul_one] at e₁
  rw [hs₁ (by decide), hs₁ (by decide), hid (by decide), hy₁, hb', one_mul] at e₂
  exact ⟨y, Z, hZ, ⟨toSkeleton_eq_toSkeleton_iff.1 ((Skeleton.toSkeleton_tensorObj _ _).trans
      ((congrArg _ hy₀).trans ha)), toSkeleton_eq_toSkeleton_iff.1
        ((Skeleton.toSkeleton_tensorObj _ _).trans ((congrArg _ hy₁).trans hb))⟩,
    toSkeleton_eq_toSkeleton_iff.1 e₀, toSkeleton_eq_toSkeleton_iff.1 e₁,
    toSkeleton_eq_toSkeleton_iff.1 e₂⟩

end FurtherProofs.RelativeLoops
