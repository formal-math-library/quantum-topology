/-
Decompositions of the colimit along a stable system.
-/
import Canon.CategoryTheory.StableSystem.Descent
import Mathlib.Algebra.DirectSum.Module

/-!
# Decompositions of germs

Subspaces of the levels of a stable system that decompose each level from some index on and that
the transition maps preserve give a decomposition of the germs.

## Main results

* `LanglandsSatake.spreadGerm_eq_mk`: a germ is that of its value at a late level.
* `LanglandsSatake.isInternal_germsIn`: the decomposition.
* `LanglandsSatake.biSup_germsIn_eq`: sums of some of the pieces.
* `LanglandsSatake.descendMorphism_mem_germsIn`: maps respect the pieces they respect levelwise.
-/

noncomputable section

universe t w v u s

open CategoryTheory CategoryTheory.StableSystemCat

namespace LanglandsSatake

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {k : Type t} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat.{t} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)} {A : StableSystem F}

/-- A compatible sequence represents the germ of its value at every late enough level. -/
theorem spreadGerm_eq_mk (x : compatibleSequences H τ A) :
    ∃ m, ∀ n, m ≤ n → ∀ h : A.start ≤ n,
      spreadGerm H τ A h (x.1 n) = Submodule.Quotient.mk x := by
  obtain ⟨m, hx⟩ := x.2
  refine ⟨m, fun n hn h => germ_eq_iff.2 ⟨n, fun j hj => ?_⟩⟩
  change spread H τ A n (x.1 n) j = x.1 j
  induction j, hj using Nat.le_induction with
  | base => rw [spread_self]
  | succ j hj ih =>
    rw [spread_succ H τ A _ hj (h.trans hj), ih]
    exact hx j (hn.trans hj) _

/-- The germ of an element of a piece lies in the germs of that piece. -/
theorem spreadGerm_mem_germsIn {T : ∀ n, Submodule k ((H n).obj (A.obj n))} {m : ℕ}
    (hm : A.start ≤ m)
    (hT : ∀ n, m ≤ n → ∀ h, ∀ x ∈ T n, (transition H τ A n h).hom x ∈ T (n + 1))
    {y : (H m).obj (A.obj m)} (hy : y ∈ T m) :
    spreadGerm H τ A hm y ∈ germsIn H τ A T := by
  refine mk_mem_germsIn_iff.2 ⟨m, fun n hn => ?_⟩
  change spread H τ A m y n ∈ T n
  induction n, hn using Nat.le_induction with
  | base => rwa [spread_self]
  | succ n hn ih =>
    rw [spread_succ H τ A _ hn (hm.trans hn)]
    exact hT n hn _ _ ih

variable {ι : Type s} {S : ∀ n, ι → Submodule k ((H n).obj (A.obj n))} {m₀ : ℕ}
  (htr : ∀ n, m₀ ≤ n → ∀ h i, ∀ x ∈ S n i, (transition H τ A n h).hom x ∈ S (n + 1) i)

include htr

/-- A sum of some of the pieces, read on germs. -/
theorem biSup_germsIn_eq {T : ∀ n, Submodule k ((H n).obj (A.obj n))} (p : ι → Prop)
    (hT : ∀ n, m₀ ≤ n → ⨆ (i) (_ : p i), S n i = T n) :
    ⨆ (i) (_ : p i), germsIn H τ A (fun n => S n i) = germsIn H τ A T := by
  refine le_antisymm (iSup₂_le fun i hi z hz => ?_) fun z hz => ?_
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨m, hx⟩ := mk_mem_germsIn_iff.1 hz
    exact mk_mem_germsIn_iff.2 ⟨max m m₀, fun n hn => hT n ((le_max_right _ _).trans hn) ▸
      Submodule.mem_iSup_of_mem i
        (Submodule.mem_iSup_of_mem hi (hx n ((le_max_left _ _).trans hn)))⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨m, hx⟩ := mk_mem_germsIn_iff.1 hz
    obtain ⟨m', hm'⟩ := spreadGerm_eq_mk x
    let n := max (max m m') (max m₀ A.start)
    have h₁ : m ≤ n := (le_max_left _ _).trans (le_max_left _ _)
    have h₂ : m' ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    have h₃ : m₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have h₄ : A.start ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    rw [← hm' n h₂ h₄]
    have hle : ∀ i, p i → (S n i).map (spreadGerm H τ A h₄) ≤ germsIn H τ A (fun n => S n i) := by
      rintro i - _ ⟨y, hy, rfl⟩
      exact spreadGerm_mem_germsIn h₄ (fun j hj h' => htr j (h₃.trans hj) h' i) hy
    refine iSup₂_mono hle ?_
    simp only [← Submodule.map_iSup]
    rw [hT n h₃]
    exact ⟨_, hx n h₁, rfl⟩

/-- **Decomposition of germs.** -/
theorem isInternal_germsIn [DecidableEq ι]
    (hint : ∀ n, m₀ ≤ n → DirectSum.IsInternal (S n)) :
    DirectSum.IsInternal fun i => germsIn H τ A fun n => S n i := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨m, hx⟩ := mk_mem_germsIn_iff.1 hz
    have hz'' : (Submodule.Quotient.mk x : Germ H τ A) ∈
        germsIn H τ A fun n => ⨆ (j) (_ : j ≠ i), S n j :=
      biSup_germsIn_eq htr (fun j => j ≠ i) (fun n _ => rfl) ▸ hz'
    obtain ⟨m', hx'⟩ := mk_mem_germsIn_iff.1 hz''
    exact germ_eq_zero_iff.2 ⟨max (max m m') m₀, fun n hn => Submodule.disjoint_def.1
      ((hint n ((le_max_right _ _).trans hn)).submodule_iSupIndep i) _
      (hx n (((le_max_left _ _).trans (le_max_left _ _)).trans hn))
      (hx' n (((le_max_right _ _).trans (le_max_left _ _)).trans hn))⟩
  · have h := biSup_germsIn_eq (T := fun _ => ⊤) htr (fun _ => True) fun n hn => by
      simpa using (hint n hn).submodule_iSup_eq_top
    simp only [iSup_pos] at h
    rw [h]
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact mk_mem_germsIn_iff.2 ⟨0, fun n _ => Submodule.mem_top⟩

omit htr in
/-- A map of systems carries germs in pieces to germs in pieces which its members respect. -/
theorem descendMorphism_mem_germsIn {B : StableSystem F}
    {T : ∀ n, Submodule k ((H n).obj (A.obj n))} {T' : ∀ n, Submodule k ((H n).obj (B.obj n))}
    (f : StableSystem.Hom R A B)
    (hT : ∃ m, ∀ n, m ≤ n → ∀ (g : A.obj n ⟶ B.obj n), ∀ x ∈ T n, ((H n).map g).hom x ∈ T' n)
    {z : Germ H τ A} (hz : z ∈ germsIn H τ A T) :
    descendMorphism H τ f z ∈ germsIn H τ B T' := by
  obtain ⟨f, rfl⟩ := StableSystem.Hom.mk_surjective (R := R) f
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨m, hx⟩ := mk_mem_germsIn_iff.1 hz
  obtain ⟨m', hm'⟩ := hT
  exact mk_mem_germsIn_iff.2 ⟨max m m', fun n hn =>
    hm' n ((le_max_right _ _).trans hn) _ _ (hx n ((le_max_left _ _).trans hn))⟩

end LanglandsSatake

end
