import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.OrderedMonoidModule

/-!
# The tensor product of an ordered commutative monoid

An ordered commutative monoid `G`, seen as a monoidal poset, is a symmetric monoidal
infinity-category whose tensor product is the product of `G`.  It is presentably symmetric monoidal
when the nerve of `G` is presentable and the product preserves all least upper bounds.

## Main results

* `InfinityCat.OrderedMonoidModule.isPresentablySymmetricMonoidal`
* `InfinityCat.OrderedMonoidModule.isPresentablySymmetricMonoidal_truthValues`: the two truth values
  with conjunction.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.OrderedMonoidModule

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- Every tensor product takes the product. -/
theorem app_of_isTensorProduct {hq : IsSymmetricMonoidal (proj G)}
    {T : (underlying (proj G) : SSet.{u}) ⊗ (underlying (proj G) : SSet.{u}) ⟶
      (underlying (proj G) : SSet.{u})}
    (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, proj G, hq⟩ T) (g x : G) :
    T.app (op ⦋0⦌) (OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => g,
        OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => x) =
      OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => g * x := by
  obtain ⟨F, H, hF, hH, h⟩ := hT
  let a : (monoidFunctor G).obj (FinPtd.of 2) := (![g, x] : Fin 2 → G)
  have hHa : ∀ i, (H i).app (op ⦋0⦌) (OrderedAction.fibrePt _ (FinPtd.of 2) a) =
      OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => (![g, x] : Fin 2 → G) i :=
    fun i => (OrderedAction.app_fibrePt (hH i) a).trans
      (congrArg (OrderedAction.fibrePt _ _) (funext fun j => by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact map_rho G 2 i _))
  have hFa : F.app (op ⦋0⦌) (OrderedAction.fibrePt _ (FinPtd.of 2) a) =
      OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => g * x :=
    (OrderedAction.app_fibrePt hF a).trans
      (congrArg (OrderedAction.fibrePt _ _) (funext fun j => by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg (fun s => ∏ i ∈ s, (![g, x] : Fin 2 → G) i)
          (Finset.filter_true_of_mem fun _ _ => rfl)).trans (Fin.prod_univ_two _)))
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (OrderedAction.eq_of_areNaturallyEquivalent h) (op ⦋0⦌))
      (OrderedAction.fibrePt _ (FinPtd.of 2) a)
  exact (congrArg (T.app (op ⦋0⦌)) (Prod.ext (hHa 0).symm (hHa 1).symm)).trans (e.symm.trans hFa)

/-- An ordered commutative monoid in which the product preserves all least upper bounds, and whose
nerve is presentable, is presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal (hX : IsPresentable.{w} (nerve G))
    (hmul : ∀ (g : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((g * ·) '' S) (g * b)) :
    SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w}
      ⟨_, proj G, (isCommutativeModule G).isSymmetricMonoidal⟩ := by
  let e : nerve G ≅ (underlying (proj G) : SSet.{u}) :=
    pointIso G (monoidFunctor G) (FinPtd.of 1) (OrderIso.funUnique (Fin 1) G).symm
  refine ⟨⟨@quasicategory_fibre _ _ (proj G)
    (isCommutativeModule G).isSymmetricMonoidal.isCoCartesianFibration.1 _, ?_⟩, fun T hT => ?_⟩
  · obtain ⟨hc, hl, κ, S, hκ, hS, hcomp, hgen⟩ := hX
    obtain ⟨S', hS', hcomp', hgen'⟩ := exists_generators_of_iso e ⟨S, hS, hcomp, hgen⟩
    exact ⟨exists_isColimitCocone_of_iso e hc,
      exists_small_isWeakEquivalence_homSpace_of_iso e hl, κ, S', hκ, hS', hcomp', hgen'⟩
  · refine preservesColimitsInEachVariable_of_app_eq_mul G e e T (fun g x => ?_)
      (fun x _ _ h => mul_le_mul_left h x) hmul
    exact app_of_isTensorProduct hT g x

local instance : MulLeftMono PUnit.{u + 1} := ⟨fun _ _ _ _ => le_rfl⟩

/-- The two truth values with conjunction are presentably symmetric monoidal, in every universe. -/
theorem isPresentablySymmetricMonoidal_truthValues :
    SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w}
      ⟨_, proj (WithZero PUnit.{u + 1}), (isCommutativeModule _).isSymmetricMonoidal⟩ := by
  have : Finite (WithZero PUnit.{u + 1}) := inferInstanceAs (Finite (Option PUnit.{u + 1}))
  have : Small.{w} (WithZero PUnit.{u + 1}) := Countable.toSmall _
  have hx : ∀ x : WithZero PUnit.{u + 1}, x = 0 ∨ x = 1 := fun x => by
    rcases x with _ | ⟨⟨⟩⟩
    exacts [.inl rfl, .inr rfl]
  have hle : ∀ x : WithZero PUnit.{u + 1}, x ≤ 1 := fun x => by
    obtain rfl | rfl := hx x
    exacts [bot_le, le_rfl]
  refine isPresentablySymmetricMonoidal (isPresentable_nerve_of_forall_exists_le (fun S => ?_)
    fun x S b ⟨y, hy⟩ hb hxb => ?_) fun g S b hb => ?_
  · by_cases h : (1 : WithZero PUnit.{u + 1}) ∈ S
    · exact ⟨1, fun x _ => hle x, fun c hc => hc h⟩
    · refine ⟨0, fun x hS => ?_, fun c _ => bot_le⟩
      obtain rfl | rfl := hx x
      exacts [le_rfl, absurd hS h]
  · by_cases h : (1 : WithZero PUnit.{u + 1}) ∈ S
    · exact ⟨1, h, hle x⟩
    · refine ⟨y, hy, (hxb.trans (hb.2 fun z hz => ?_)).trans bot_le⟩
      obtain rfl | rfl := hx z
      exacts [le_rfl, absurd hz h]
  · obtain rfl | rfl := hx g
    · refine ⟨?_, fun c _ => (zero_mul b).trans_le bot_le⟩
      rintro _ ⟨y, _, rfl⟩
      exact ((zero_mul y).trans (zero_mul b).symm).le
    · simpa using hb

end InfinityCat.OrderedMonoidModule
