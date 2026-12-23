import Canon.HigherCat.Gamma
import Canon.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.LoopingPi
import Canon.Lemmas.HigherCat.PiComponents
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# The Segal functors of homotopy categories

For a symmetric monoidal Segal space the functor from the homotopy category of the value at
`⟨m⟩` to the tuples in that of the value at `⟨1⟩`, given by the Segal morphisms, is an
equivalence: on objects and on classes of arrows it is the bijection of path components of a
weak homotopy equivalence into a finite product.

## Main definitions and results

* `HigherCat.hoSegalFunctor A m`: the Segal functor.
* `HigherCat.IsSymmetricMonoidal.isEquivalence_hoSegalFunctor`
* `HigherCat.IsSymmetricMonoidal.nonempty_hoCat_zero_hom`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

open NUpleSimplicialSpace

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1))

/-- The functor to tuples given by the Segal morphisms. -/
noncomputable def hoSegalFunctor (m : ℕ) :
    hoCat (A.obj m) ⥤ (Fin m → hoCat (A.obj (1 : ℕ))) :=
  Functor.pi' fun β => hoCat.map (A.map (SegalGamma.segalMorphism m β))

/-- A weak equivalence into a finite product is surjective and injective on families of path
components. -/
theorem bijective_π₀_of_pi_lift {ι : Type} [Finite ι] {K : SSet.{u}} {F : ι → SSet.{u}}
    (φ : ∀ i, K ⟶ F i) (h : IsWeakEquivalence (Pi.lift φ)) :
    Function.Bijective fun (c : SSet.π₀ K) i => SSet.mapπ₀ (φ i) c := by
  have e : ∀ (a : K _⦋0⦌) (i : ι), SSet.mapπ₀ (φ i) (SSet.π₀.mk a) =
      SSet.π₀.mk ((Pi.π F i).app (op ⦋0⦌) ((Pi.lift φ).app (op ⦋0⦌) a)) := fun a i =>
    (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
      (congrArg (fun t : K ⟶ F i => t.app (op ⦋0⦌) a) (Pi.lift_π φ i).symm))
  refine ⟨fun c c' hc => ?_, fun v => ?_⟩
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective c'
    exact (IsWeakEquivalence.bijective_mapπ₀ h).1 ((SSet.mapπ₀_mk _ _).trans
      ((π₀_mk_eq_of_forall_pi_π fun i =>
        (e a i).symm.trans ((congrFun hc i).trans (e b i))).trans (SSet.mapπ₀_mk _ _).symm))
  · choose a ha using fun i => SSet.π₀.mk_surjective (v i)
    let p : (∏ᶜ F) _⦋0⦌ := SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (a i))
    obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ h).2 (SSet.π₀.mk p)
    refine ⟨c, funext fun i => ?_⟩
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective c
    have hp : (Pi.π F i).app (op ⦋0⦌) p = a i :=
      (SSet.yonedaEquiv_comp (Pi.lift fun i => SSet.yonedaEquiv.symm (a i)) (Pi.π F i)).symm.trans
        (by rw [Pi.lift_π, Equiv.apply_symm_apply])
    have hq := congrArg (SSet.mapπ₀ (Pi.π F i)) ((SSet.mapπ₀_mk (Pi.lift φ) b).symm.trans hc)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hp, ha i] at hq
    exact (e b i).trans hq

variable {A}

/-- The Segal functors of the homotopy categories of a symmetric monoidal Segal space are
equivalences. -/
theorem IsSymmetricMonoidal.isEquivalence_hoSegalFunctor (hA : IsSymmetricMonoidal A) (m : ℕ) :
    (hoSegalFunctor A m).IsEquivalence := by
  let γ : ∀ β : Fin m, A.obj m ⟶ A.obj (1 : ℕ) := fun β => A.map (SegalGamma.segalMorphism m β)
  have kA : ∀ (l : SegalGamma) K, SSet.KanComplex ((A.obj l).obj K) := fun l K =>
    (hA.1 l).1.kanComplex_obj 0 K.unop
  have hS : ∀ l : SegalGamma, IsSegalSpace (A.obj l).zeroSlice := fun l => by
    rw [← slice_first_eq_zeroSlice]
    exact (hA.1 l).1 0 _
  have hbij : ∀ x y : (A.obj m).Obj, Function.Bijective
      fun (c : SSet.π₀ (((A.obj m).homSpace x y).obj (op (zeroIndex 0)))) β =>
        SSet.mapπ₀ ((homSpaceMap (γ β) x y).app (op (zeroIndex 0))) c := fun x y =>
    bijective_π₀_of_pi_lift _ (isWeakEquivalence_pi_lift_homSpaceMapOfEq_app γ (fun _ => rfl)
      (fun _ => rfl) (kA m) (fun _ => kA _) (hA.2 m) _)
  refine { faithful := ⟨fun {p q} g₁ g₂ hg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩,
           essSurj := ⟨fun v => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (hS m) g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq (hS m) g₂
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((hbij x y).1 (funext fun β => ?_)))
    exact (SSet.mapπ₀_mk _ _).trans ((hoCat.π₀_mk_eq_of_homMk_eq (hS _)
      ((hoCat.map_map_homMk (γ β) a).symm.trans
        ((congrFun hg β).trans (hoCat.map_map_homMk (γ β) b)))).trans (SSet.mapπ₀_mk _ _).symm)
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    choose c hc using fun β => hoCat.exists_homMk_eq (hS (1 : ℕ))
      (x := objMap (γ β) x) (y := objMap (γ β) y) (φ β)
    obtain ⟨u, hu⟩ := (hbij x y).2 fun β => SSet.π₀.mk (c β)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    have key : ∀ β, (hoCat.map (γ β)).map (hoCat.homMk a) = φ β := fun β => by
      have e := congrFun hu β
      rw [← hc β, hoCat.map_map_homMk]
      exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
        ((SSet.mapπ₀_mk _ _).symm.trans e))
    exact ⟨hoCat.homMk a, funext key⟩
  · obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift (fun β => (γ β).app (op (zeroIndex 1)))
      (hA.2 m _)).2 fun β => SSet.π₀.mk (v β).as
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨hoCat.mk x, ⟨Pi.isoMk fun β => Classical.choice ?_⟩⟩
    have := kA (1 : ℕ) (op (zeroIndex 1))
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ ((SSet.mapπ₀_mk _ _).symm.trans (congrFun hc β))
    exact hoCat.nonempty_iso_of_edge e

/-- Any two objects of the homotopy category of the value at `⟨0⟩` are joined by a morphism. -/
theorem IsSymmetricMonoidal.nonempty_hoCat_zero_hom (hA : IsSymmetricMonoidal A)
    (p q : hoCat (A.obj (0 : ℕ))) : Nonempty (p ⟶ q) :=
  have := hA.isEquivalence_hoSegalFunctor 0
  ⟨(hoSegalFunctor A 0).preimage fun β => β.elim0⟩

end HigherCat
