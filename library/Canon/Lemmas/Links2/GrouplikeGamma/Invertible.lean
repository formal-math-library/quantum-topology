import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.Links2.GrouplikeGamma.LevelwiseObjects
import Canon.Published2.SegalGamma.MonoidalUple

/-!
# Levelwise equivalences and invertible objects

Invertibility of an object of a symmetric monoidal n-uple simplicial space with Kan levels depends
only on the path component of the object, and a levelwise weak homotopy equivalence preserves and
reflects it. It also preserves and reflects the conditions for a symmetric monoidal n-uple Segal
space.

## Main results

* `Published2.SegalGamma.isInvertibleObj_congr`
* `Published2.SegalGamma.isInvertibleObj_iff_of_levelwise`
* `Published2.SegalGamma.isSymmetricMonoidalUple_iff_of_levelwise`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace Published2.SegalGamma

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat NUpleSegal

variable {n : ℕ} {A B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- An object in the path component of an invertible object is invertible. -/
theorem isInvertibleObj_congr (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    {x x' : (A.obj (1 : ℕ)).Obj} (e : SSet.π₀.mk x = SSet.π₀.mk x') (h : IsInvertibleObj A x) :
    IsInvertibleObj A x' := by
  obtain ⟨y, p, c, h₀, h₁, h₂⟩ := h
  exact ⟨y, p, c, isEquivalentObj_congr (kA _) rfl e h₀, h₁, h₂⟩

/-- The image of an object under a natural transformation, moved along a morphism of `Γ`. -/
private theorem objMap_naturality (f : A ⟶ B) {a b : HigherCat.SegalGamma} (g : a ⟶ b)
    (x : (A.obj a).Obj) :
    objMap (B.map g) (objMap (f.app a) x) = objMap (f.app b) (objMap (A.map g) x) :=
  (congrArg (fun t => objMap t x) (f.naturality g)).symm

/-- Every object of the target of a levelwise weak homotopy equivalence lies in the path component
of the image of some object. -/
private theorem exists_π₀_mk_objMap_eq (f : A ⟶ B)
    (h : ∀ m K, IsWeakEquivalence ((f.app m).app K)) (m : HigherCat.SegalGamma)
    (b : (B.obj m).Obj) :
    ∃ a : (A.obj m).Obj, SSet.π₀.mk (objMap (f.app m) a) = SSet.π₀.mk b := by
  obtain ⟨c, hc⟩ := (h m (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk b)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨a, hc⟩

/-- A levelwise weak homotopy equivalence between functors from `Γ` to n-uple simplicial spaces
with Kan levels preserves and reflects invertibility of objects. -/
theorem isInvertibleObj_iff_of_levelwise (f : A ⟶ B)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K))
    (h : ∀ m K, IsWeakEquivalence ((f.app m).app K)) (x : (A.obj (1 : ℕ)).Obj) :
    IsInvertibleObj B (objMap (f.app (1 : ℕ)) x) ↔ IsInvertibleObj A x := by
  have refl := fun (a b : (A.obj (1 : ℕ)).Obj) =>
    isEquivalentObj_iff_of_levelwise (f.app (1 : ℕ)) (kA _) (kB _) (h _) a b
  constructor
  · rintro ⟨y, p, e, h₀, h₁, h₂⟩
    obtain ⟨y', hy⟩ := exists_π₀_mk_objMap_eq f h _ y
    obtain ⟨p', hp⟩ := exists_π₀_mk_objMap_eq f h _ p
    obtain ⟨e', he⟩ := exists_π₀_mk_objMap_eq f h _ e
    have map : ∀ {a b : HigherCat.SegalGamma} (g : a ⟶ b) (x : (A.obj a).Obj) (z : (B.obj a).Obj),
        SSet.π₀.mk (objMap (f.app a) x) = SSet.π₀.mk z →
        SSet.π₀.mk (objMap (B.map g) z) = SSet.π₀.mk (objMap (f.app b) (objMap (A.map g) x)) := by
      intro a b g x z hz
      rw [← objMap_naturality]
      exact congrArg (SSet.mapπ₀ ((B.map g).app (op (zeroIndex n)))) hz.symm
    exact ⟨y', p', e', (refl _ _).1 (isEquivalentObj_congr (kB _) (map _ _ _ hp) rfl h₀),
      (refl _ _).1 (isEquivalentObj_congr (kB _) (map _ _ _ hp) hy.symm h₁),
      (refl _ _).1 (isEquivalentObj_congr (kB _) (map _ _ _ hp) (map _ _ _ he) h₂)⟩
  · rintro ⟨y, p, e, h₀, h₁, h₂⟩
    refine ⟨objMap (f.app (1 : ℕ)) y, objMap (f.app (2 : ℕ)) p, objMap (f.app (0 : ℕ)) e,
      ?_, ?_, ?_⟩
    · rw [objMap_naturality]
      exact (refl _ _).2 h₀
    · rw [objMap_naturality]
      exact (refl _ _).2 h₁
    · rw [objMap_naturality, objMap_naturality]
      exact (refl _ _).2 h₂

/-- A levelwise weak homotopy equivalence between functors from `Γ` to n-uple simplicial spaces
with Kan levels preserves and reflects the condition that every object is invertible. -/
theorem forall_isInvertibleObj_iff_of_levelwise (f : A ⟶ B)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K))
    (h : ∀ m K, IsWeakEquivalence ((f.app m).app K)) :
    (∀ x, IsInvertibleObj A x) ↔ ∀ y, IsInvertibleObj B y := by
  refine ⟨fun hA y => ?_, fun hB x => (isInvertibleObj_iff_of_levelwise f kA kB h x).1 (hB _)⟩
  obtain ⟨x, hx⟩ := exists_π₀_mk_objMap_eq f h _ y
  exact isInvertibleObj_congr kB hx ((isInvertibleObj_iff_of_levelwise f kA kB h x).2 (hA x))

/-- A levelwise weak homotopy equivalence between functors from `Γ` to n-uple simplicial spaces
with Kan levels preserves and reflects symmetric monoidal n-uple Segal spaces. -/
theorem isSymmetricMonoidalUple_iff_of_levelwise (f : A ⟶ B)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K))
    (h : ∀ m K, IsWeakEquivalence ((f.app m).app K)) :
    IsSymmetricMonoidalUple A ↔ IsSymmetricMonoidalUple B := by
  refine and_congr (forall_congr' fun m =>
    FurtherTheory.FusionLoops.HigherCat.isNUpleSegal_iff_of_levelwise (f.app m) (kA m) (kB m) (h m))
    (forall_congr' fun m => forall_congr' fun k => ?_)
  have : ∀ _ : Fin m, SSet.KanComplex ((A.obj (1 : ℕ)).obj k) := fun _ => kA _ k
  have : ∀ _ : Fin m, SSet.KanComplex ((B.obj (1 : ℕ)).obj k) := fun _ => kB _ k
  have hp := isWeakEquivalence_pi_map (f := fun _ : Fin m => (f.app (1 : ℕ)).app k) fun _ => h _ k
  have e : (Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app k) ≫
      Limits.Pi.map (fun _ : Fin m => (f.app (1 : ℕ)).app k) = (f.app m).app k ≫
        Pi.lift fun β : Fin m => (B.map (SegalGamma.segalMorphism m β)).app k := by
    ext β : 1
    simp only [Category.assoc, Limits.Pi.map_π, limit.lift_π, Fan.mk_π_app, limit.lift_π_assoc]
    exact congrArg (fun t => t.app k) (f.naturality (SegalGamma.segalMorphism m β))
  exact ⟨fun hA => .of_comp_left (h m k) (e ▸ hA.comp hp),
    fun hB => .of_comp_right hp (e.symm ▸ (h m k).comp hB)⟩

end Published2.SegalGamma
