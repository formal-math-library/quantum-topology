/-
Linear forms on a constant ring.
-/
import Canon.Lemmas.FieldTheory.BV.Translation.Forms
import Canon.Lemmas.FurtherNotions.CompletedDescent.ConstantRing

/-!
# Linear forms on a constant ring

Linear forms that make a commutative real algebra a convenient vector space make the values of its
constant prefactorization algebra convenient vector spaces, and the products are bounded if that of
the algebra is.

* `FurtherNotions.PrefactorizationAlgebra.isConvenientOn_plainFiltration`: steps of a filtration.
* `FurtherNotions.PrefactorizationAlgebra.ConstantRing.forms`: linear forms on the values.
* `FurtherNotions.PrefactorizationAlgebra.ConstantRing.isConvenientOn_forms`: the values are convenient.
* `FurtherNotions.PrefactorizationAlgebra.ConstantRing.isScalarlyBounded_forms`: their bounded sets.
-/

open Filter Set TopologicalSpace

noncomputable section

/-- The zero subspace of a convenient vector space is one. -/
theorem IsConvenientOn.singleton_zero {V ι : Type*} [AddCommGroup V] [Module ℝ V] {φ : ι → V → ℝ}
    (h : IsConvenientOn φ univ) : IsConvenientOn φ {0} := by
  refine ⟨rfl, ?_, ?_, fun i x _ y _ => h.map_add i x trivial y trivial,
    fun i c x _ => h.map_smul i c x trivial, fun x hx _ => hx, fun x t B hx _ _ _ _ =>
      ⟨0, rfl, fun i => ?_⟩⟩
  · rintro _ rfl _ rfl
    exact add_zero 0
  · rintro c _ rfl
    exact smul_zero c
  · simp only [show ∀ j, x j = 0 from hx, tendsto_const_nhds]

namespace FurtherNotions.PrefactorizationAlgebra

section Plain

variable {R X : Type*} [CommRing R] [TopologicalSpace X] {F : PrefactorizationAlgebra R X}
  {U : Opens X} {p : ℤ}

/-- The steps of the filtration that ends after one step are convenient if the values are. -/
theorem isConvenientOn_plainFiltration [Module ℝ ((F.obj U).X p)] {κ : Type*}
    {φ : κ → (F.obj U).X p → ℝ} (h : IsConvenientOn φ univ) (k : ℕ) :
    IsConvenientOn φ (plainFiltration F k U p) := by
  obtain _ | k := k
  · rwa [show plainFiltration F 0 U p = univ from eq_univ_of_forall fun _ => Or.inl rfl]
  · rw [show plainFiltration F (k + 1) U p = {0} from Set.ext fun a =>
      ⟨fun h => h.resolve_left k.succ_ne_zero, Or.inr⟩]
    exact h.singleton_zero

/-- A sequence that becomes compatible modulo its steps has its second element as a limit. -/
theorem sub_mem_plainFiltration {b : ℕ → (F.obj U).X p}
    (hb : ∀ k, b (k + 1) - b k ∈ plainFiltration F k U p) (k : ℕ) :
    b 1 - b k ∈ plainFiltration F k U p := by
  obtain _ | k := k
  · exact Or.inl rfl
  · refine Or.inr (sub_eq_zero.2 ?_)
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (sub_eq_zero.1 ((hb _).resolve_left k.succ_ne_zero)).symm

end Plain

namespace ConstantRing

variable {A : Type} [CommRing A] [Algebra ℝ A] {κ : Type*} {φ : κ → A → ℝ}

/-- The differential, which is zero, is bounded. -/
theorem isScalarlyBoundedMap_d {probe : ∀ U p, Set (((ringData ℕ A).algebra.obj U).X p → ℝ)}
    (U : Opens ℕ) (p : ℤ) : IsScalarlyBoundedMap (fun ψ : probe U p => ψ.1)
      (fun ψ : probe U (p + 1) => ψ.1) univ (((ringData ℕ A).algebra.obj U).d p (p + 1)) := by
  refine fun B _ _ ψ => ⟨|ψ.1 0|, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  rw [d_eq_zero rfl]

/-- Linear forms on the algebra, on the values. -/
def forms (φ : κ → A → ℝ) (U : Opens ℕ) (p : ℤ) : Set (((ringData ℕ A).algebra.obj U).X p → ℝ) :=
  {ψ | ∃ i, ψ = fun a => φ i (single A U p a ())}

/-- The bounded sets are those of the algebra. -/
theorem isScalarlyBounded_forms {U : Opens ℕ} {p : ℤ}
    {B : Set (((ringData ℕ A).algebra.obj U).X p)} :
    IsScalarlyBounded (fun ψ : forms φ U p => ψ.1) B ↔
      IsScalarlyBounded φ ((fun a => single A U p a ()) '' B) :=
  isScalarlyBounded_forms_iff rfl

/-- The values are convenient vector spaces if the algebra is. -/
theorem isConvenientOn_forms (h : IsConvenientOn φ univ) (U : Opens ℕ) (p : ℤ) :
    letI := Module.compHom (((ringData ℕ A).algebra.obj U).X p) (algebraMap ℝ ℝ)
    IsConvenientOn (fun ψ : forms φ U p => ψ.1) univ := by
  have h1 : IsConvenientOn φ {a | p ≠ 0 → a = 0} := by
    by_cases hp : p = 0
    · simpa [hp] using h
    · simpa [hp] using h.singleton_zero
  exact h1.of_identification (e := fun a => single A U p a ()) (fun _ _ => rfl) (fun _ _ => rfl)
    Subtype.val_injective (Subtype.range_coe.trans (Set.ext fun a => mem_S_iff)) rfl

/-- The products are bounded exactly when that of the algebra is. -/
theorem isScalarlyBounded_mul_forms {U V W : Opens ℕ} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r : ℤ} (hr : p + q = r) (B : Set (((ringData ℕ A).algebra.obj U).X p))
    (B' : Set (((ringData ℕ A).algebra.obj V).X q)) :
    IsScalarlyBounded (fun ψ : forms φ W r => ψ.1)
        (image2 (fun a b => (ringData ℕ A).algebra.mul hU hV h hr a b) B B') ↔
      IsScalarlyBounded φ (image2 (· * ·) ((fun a => single A U p a ()) '' B)
        ((fun a => single A V q a ()) '' B')) := by
  rw [isScalarlyBounded_forms, image_image2, image2_image_left, image2_image_right]
  rfl

end ConstantRing

end FurtherNotions.PrefactorizationAlgebra
