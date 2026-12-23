/-
Bounded products of finite families of disjoint opens.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.FieldTheory.Prefactorization

/-!
# Bounded products

A prefactorization algebra with linear forms on its values has bounded extension maps and bounded
products of finite families of disjoint opens when those of two opens are bounded.

* `FurtherNotions.PrefactorizationAlgebra.isScalarlyBoundedMap_extend`: extension maps.
* `FurtherNotions.PrefactorizationAlgebra.isScalarlyBounded_prod`: products of finite families.
-/

open Set TopologicalSpace

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)}

variable (hmul : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
  (hr : p + q = r) (A : Set ((F.obj U).X p)) (B : Set ((F.obj V).X q)),
  IsScalarlyBounded (fun φ : probe U p => φ.1) A → IsScalarlyBounded (fun φ : probe V q => φ.1) B →
    IsScalarlyBounded (fun φ : probe W r => φ.1) (image2 (fun a b => F.mul hU hV h hr a b) A B))
include hmul

/-- **Extension maps are bounded** if the products of two opens are: they are products with the
unit. -/
theorem isScalarlyBoundedMap_extend {U W : Opens X} (h : U ≤ W) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe W p => φ.1) univ
      ((F.extend h).f p) := fun B _ hB φ => by
  obtain ⟨C, hC⟩ := hmul bot_le h disjoint_bot_left (zero_add p) {F.one} B
    (fun φ => ⟨_, by rintro _ rfl; exact le_rfl⟩) hB φ
  refine ⟨C, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hC _ ⟨_, rfl, a, ha, F.one_mul h a⟩

/-- **Products of finite families of opens are bounded** if those of two opens are. -/
theorem isScalarlyBounded_prod {k : ℕ} {U : Fin k → Opens X} {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (B : ∀ i, Set ((F.obj (U i)).X (p i)))
    (hB : ∀ i, IsScalarlyBounded (fun φ : probe (U i) (p i) => φ.1) (B i)) :
    IsScalarlyBounded (fun φ : probe W r => φ.1) (F.prod U hU h hr '' univ.pi B) := by
  induction k generalizing W r with
  | zero =>
    refine fun φ => ⟨|φ.1 (F.prod U hU h hr fun i => i.elim0)|, ?_⟩
    rintro _ ⟨a, -, rfl⟩
    rw [show a = fun i => i.elim0 from Subsingleton.elim _ _]
  | succ k ih =>
    intro φ
    obtain ⟨C, hC⟩ := hmul (hU 0) (iSup_le fun i => hU i.succ)
      (disjoint_iSup_iff.2 fun i => h (Fin.succ_ne_zero i).symm)
      ((Fin.sum_univ_succ p).symm.trans hr) _ _ (hB 0) (ih (fun i => le_iSup (fun j => U j.succ) i)
        (fun _ _ hij => h fun e => hij (Fin.succ_injective _ e)) rfl _ fun i => hB i.succ) φ
    refine ⟨C, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [PrefactorizationAlgebra.prod.eq_def]
    exact hC _ ⟨_, ha 0 trivial, _, ⟨fun i => a i.succ, fun i _ => ha i.succ trivial, rfl⟩, rfl⟩

end FurtherNotions.PrefactorizationAlgebra
