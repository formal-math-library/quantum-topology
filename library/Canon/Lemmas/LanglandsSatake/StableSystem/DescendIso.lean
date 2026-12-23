/-
Descended functors along invertible transition maps.
-/
import Canon.Lemmas.LanglandsSatake.StableSystem.DescendLevel

/-!
# Descended functors along invertible transition maps

When the maps `τ n : H n ⟶ F n ⋙ H (n + 1)` are invertible the value of the descended functor on a
system is that of any level from the start on, naturally for the maps that are compatible there.
So properties of the functors at the levels pass to the colimit.

## Main results

* `LanglandsSatake.bijective_spreadGerm_of_isIso`: the value at a level.
* `LanglandsSatake.descend_map_spreadGerm`: the effect of a compatible family.
* `LanglandsSatake.descendMap_spreadGerm`: the effect of a descended natural map.
* `LanglandsSatake.map_spreadGerm_eq_germsIn`: germs in subspaces preserved by the transitions.
-/

noncomputable section

universe t w v u

open CategoryTheory

namespace LanglandsSatake

open CategoryTheory.StableSystemCat

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {k : Type t} [CommRing k] (H : ∀ n, C n ⥤ ModuleCat.{t} k)
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1))

/-- The transition maps are bijective. -/
theorem bijective_transition [∀ n, IsIso (τ n)] (A : StableSystem F) (n : ℕ) (h : A.start ≤ n) :
    Function.Bijective (transition H τ A n h).hom := by
  have : IsIso (transition H τ A n h) := by unfold transition; infer_instance
  exact (asIso (transition H τ A n h)).toLinearEquiv.bijective

/-- With invertible transitions spreading from a level reaches every class exactly once. -/
theorem bijective_spreadGerm_of_isIso [∀ n, IsIso (τ n)] (A : StableSystem F) {m : ℕ}
    (hm : A.start ≤ m) : Function.Bijective (spreadGerm H τ A hm) := by
  have hb := fun n (hn : m ≤ n) => bijective_transition H τ A n (hm.trans hn)
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨l, hl⟩ := germ_eq_iff.1 hxy
    have key : ∀ n, m ≤ n → spread H τ A m x n = spread H τ A m y n → x = y := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => rw [spread_self, spread_self]; exact id
      | succ n hn ih =>
        intro h
        rw [spread_succ H τ A x hn (hm.trans hn), spread_succ H τ A y hn (hm.trans hn)] at h
        exact ih ((hb n hn).1 h)
    exact key (max m l) (le_max_left _ _) (hl _ (le_max_right _ _))
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨l, hx⟩ := x.2
    have key : ∀ n, m ≤ n → ∀ y, ∃ a, spread H τ A m a n = y := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact fun y => ⟨y, spread_self H τ A m y⟩
      | succ n hn ih =>
        intro y
        obtain ⟨y', rfl⟩ := (hb n hn).2 y
        obtain ⟨a, rfl⟩ := ih y'
        exact ⟨a, spread_succ H τ A a hn (hm.trans hn)⟩
    obtain ⟨a, ha⟩ := key (max m l) (le_max_left _ _) (x.1 _)
    refine ⟨a, germ_eq_iff.2 ⟨max m l, fun n hn => ?_⟩⟩
    change spread H τ A m a n = x.1 n
    induction n, hn using Nat.le_induction with
    | base => exact ha
    | succ n hn ih =>
      rw [spread_succ H τ A a ((le_max_left _ _).trans hn) (hm.trans ((le_max_left _ _).trans hn)),
        ih]
      exact hx n ((le_max_right _ _).trans hn) _

/-- A family compatible from `n` acts on the classes spread from `n` by its member there. -/
theorem descend_map_spreadGerm {A B : StableSystemCat R F} {n : ℕ}
    (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n)
    (f : StableSystem.compatibleFamilies R A B) (hf : StableSystem.CompatibleFrom A B n f.1)
    (x : (H n).obj (StableSystem.obj A n)) :
    ((descend (R := R) H τ).map (germ f)).hom (spreadGerm H τ A hA x) =
      spreadGerm H τ B hB (((H n).map (f.1 n)).hom x) := by
  rw [germ_eq_extendHom hA hB hf]
  exact descend_map_extendHom_spreadGerm H τ hA hB (f.1 n) x

/-- The germs in subspaces that the transitions carry onto one another are the classes spread
from the subspace at one level. -/
theorem map_spreadGerm_eq_germsIn (A : StableSystem F) {m : ℕ} (hm : A.start ≤ m)
    [∀ n, IsIso (τ n)] (S : ∀ n, Submodule k ((H n).obj (A.obj n)))
    (hS : ∀ n (hn : m ≤ n), (S n).map (transition H τ A n (hm.trans hn)).hom = S (n + 1)) :
    (S m).map (spreadGerm H τ A hm) = germsIn H τ A S := by
  have key : ∀ n, m ≤ n → ∀ a, spread H τ A m a n ∈ S n ↔ a ∈ S m := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact fun a => by rw [spread_self]
    | succ n hn ih =>
      intro a
      rw [spread_succ H τ A a hn (hm.trans hn), ← hS n hn, ← ih a]
      exact (bijective_transition H τ A n (hm.trans hn)).1.mem_set_image
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact mk_mem_germsIn_iff.2 ⟨m, fun n hn => (key n hn a).2 ha⟩
  · obtain ⟨a, rfl⟩ := (bijective_spreadGerm_of_isIso H τ A hm).2 z
    obtain ⟨l, hl⟩ := mk_mem_germsIn_iff.1 hz
    exact ⟨a, (key (max m l) (le_max_left _ _) a).1 (hl _ (le_max_right _ _)), rfl⟩

section Precomp

universe v' u'

variable {D : Type u'} [Category.{v'} D] (G : D ⥤ StableSystemCat R F)

/-- The classes that come from level `n`, read on a composite with the descended functor. -/
def levelPrecomp (A : D) {n : ℕ} (hn : StableSystem.start (G.obj A) ≤ n) :
    (H n).obj (StableSystem.obj (G.obj A) n) →ₗ[k] (G ⋙ descend (R := R) H τ).obj A :=
  spreadGerm H τ (G.obj A) hn

/-- With invertible transitions these classes are all. -/
theorem bijective_levelPrecomp [∀ n, IsIso (τ n)] (A : D) {n : ℕ}
    (hn : StableSystem.start (G.obj A) ≤ n) : Function.Bijective (levelPrecomp H τ G A hn) :=
  bijective_spreadGerm_of_isIso H τ (G.obj A) hn

/-- A compatible family acts on them by its member at the level. -/
theorem map_levelPrecomp {A B : D} (i : A ⟶ B)
    (f : StableSystem.compatibleFamilies R (G.obj A) (G.obj B)) (hfi : germ f = G.map i) {n : ℕ}
    (hf : StableSystem.CompatibleFrom (G.obj A) (G.obj B) n f.1)
    (hA : StableSystem.start (G.obj A) ≤ n) (hB : StableSystem.start (G.obj B) ≤ n)
    (x : (H n).obj (StableSystem.obj (G.obj A) n)) :
    ((G ⋙ descend (R := R) H τ).map i).hom (levelPrecomp H τ G A hA x) =
      levelPrecomp H τ G B hB (((H n).map (f.1 n)).hom x) := by
  rw [Functor.comp_map, ← hfi]
  exact descend_map_spreadGerm H τ hA hB f hf x

end Precomp

variable {H τ} {H' : ∀ n, C n ⥤ ModuleCat.{t} k} {τ' : ∀ n, H' n ⟶ F n ⋙ H' (n + 1)}
  (η : ∀ n, H n ⟶ H' n)
  (hη : ∀ n, η n ≫ τ' n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))

/-- The descended natural map is read at a level. -/
theorem descendMap_spreadGerm (A : StableSystem F) {m : ℕ}
    (hm : A.start ≤ m) (x : (H m).obj (A.obj m)) :
    ((descendMap (R := R) η hη).app A).hom (spreadGerm H τ A hm x) =
      spreadGerm H' τ' A hm (((η m).app _).hom x) := by
  refine germ_eq_iff.2 ⟨m, fun n hn => ?_⟩
  change ((η n).app _).hom (spread H τ A m x n) = spread H' τ' A m _ n
  induction n, hn using Nat.le_induction with
  | base => rw [spread_self, spread_self]
  | succ n hn ih =>
    rw [spread_succ H τ A x hn (hm.trans hn), spread_succ H' τ' A _ hn (hm.trans hn), ← ih]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (transition_comm (η := η) hη n (hm.trans hn))) _).symm

end LanglandsSatake

end
