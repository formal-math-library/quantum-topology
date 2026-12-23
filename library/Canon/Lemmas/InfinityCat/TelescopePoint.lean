import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Sigma.Order

/-!
# Types as colimits of copies of the natural numbers

The telescope of `ℕ` along the truncated subtractions has the point as its colimit, so a type is
the colimit of one telescope for each of its elements.  Hence `ℕ` generates the category of types
under colimits.

## Main results

* `InfinityCat.TelescopePoint.exists_isColimitCocone`: a type as the colimit of its telescopes.
* `InfinityCat.TelescopePoint.mem_of_closed`: a class of types closed under small colimits and
  containing `ℕ` contains every type.
-/

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.TelescopePoint

variable (X : Type)

/-- The stages of the telescopes: one copy of `ℕ` for each element, copies being unrelated. -/
abbrev Stage : Type 1 := ULift.{1} (Σ _ : X, ℕ)

variable {X}

/-- An edge of the stages stays in one copy and increases. -/
theorem le_of_edge {k k' : (nerve (Stage X)) _⦋0⦌} (ε : Edge k k') :
    (nerveEquiv k).down.1 = (nerveEquiv k').down.1 ∧
      (nerveEquiv k).down.2 ≤ (nerveEquiv k').down.2 := by
  have h : (nerveEquiv k).down ≤ (nerveEquiv k').down :=
    leOfHom (x := nerveEquiv k) (y := nerveEquiv k') (nerve.homEquiv ε)
  obtain ⟨h₁, h₂⟩ := Sigma.le_def.1 h
  exact ⟨h₁, by simpa using h₂⟩

/-- The map of a telescope from stage `i` to stage `j`. -/
noncomputable def step (i j : ℕ) : ℕ ⟶ ℕ := ↾fun z => z - (j - i)

/-- The steps of a telescope compose. -/
theorem step_comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) : step i j ≫ step j k = step i k :=
  ConcreteCategory.hom_ext _ _ fun z => by
    change z - (j - i) - (k - j) = z - (k - i)
    omega

/-- A step that goes nowhere is the identity. -/
theorem step_self (i : ℕ) : step i i = 𝟙 ℕ :=
  ConcreteCategory.hom_ext _ _ fun z => by
    change z - (i - i) = z
    omega

variable (X)

/-- The telescopes of `ℕ`, one for each element of `X`. -/
noncomputable def telescopes : nerve (Stage X) ⟶ nerve Type :=
  InfinityCat.nerveLift (A := nerve (Stage X)) (E := Type) (fun _ => ℕ)
    (fun {x y} _ => step (nerveEquiv x).down.2 (nerveEquiv y).down.2) (fun _ => step_self _)
    (fun {_} {_} {_} {e₀₁} {e₁₂} {_} _ => step_comp (le_of_edge e₀₁).2 (le_of_edge e₁₂).2)

/-- Each stage is `ℕ`. -/
theorem telescopes_app_zero (k : (nerve (Stage X)) _⦋0⦌) :
    (telescopes X).app _ k = nerveEquiv.symm ℕ :=
  InfinityCat.nerveLift_app_zero (A := nerve (Stage X)) (E := Type) (fun _ => ℕ)
    (fun {x y} _ => step (nerveEquiv x).down.2 (nerveEquiv y).down.2) (fun _ => step_self _)
    (fun {_} {_} {_} {e₀₁} {e₁₂} {_} _ => step_comp (le_of_edge e₀₁).2 (le_of_edge e₁₂).2) k

/-- A type is the colimit of its telescopes. -/
theorem exists_isColimitCocone :
    ∃ c : (coconeSpace (telescopes X)) _⦋0⦌,
      SSet.IsColimitCocone c ∧ coconeApex c = nerveEquiv.symm X := by
  let α : ∀ k, nerveEquiv ((telescopes X).app (op ⦋0⦌) k) ⟶ X := fun k =>
    ↾fun _ => (nerveEquiv k).down.1
  obtain ⟨H, h₀, h₁, hl⟩ := InfinityCat.exists_cocone_of_legs.{0, 1} (telescopes X) X α
    fun ε => ConcreteCategory.hom_ext _ _ fun _ => (le_of_edge ε).1.symm
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq H (nerveEquiv.symm X) h₀ h₁
  refine ⟨c, ?_, hx⟩
  rw [isColimitCocone_nerve_iff_infinityCat.{0, 1}, hc, hx,
    InfinityCat.isColimitCocone_nerve_iff_of_legs.{0, 1} H h₀ h₁ hl]
  intro b β hβ
  let at' : X → ℕ → (nerve (Stage X)) _⦋0⦌ := fun x i => nerveEquiv.symm (ULift.up ⟨x, i⟩)
  have hat : ∀ x i, (nerveEquiv (at' x i)).down = ⟨x, i⟩ := fun x i =>
    congrArg ULift.down (Equiv.apply_symm_apply nerveEquiv _)
  have hmap : ∀ {k k' : (nerve (Stage X)) _⦋0⦌} (ε : Edge k k'),
      nerve.homEquiv (ε.map (telescopes X)) =
        step (nerveEquiv k).down.2 (nerveEquiv k').down.2 :=
    fun {k k'} ε => InfinityCat.mk₁_injective ((InfinityCat.mk₁_homEquiv_map _ ε).trans
      (InfinityCat.nerveLift_app_edge (A := nerve (Stage X)) (E := Type) (fun _ => ℕ)
        (fun {x y} _ => step (nerveEquiv x).down.2 (nerveEquiv y).down.2) (fun _ => step_self _)
        (fun {_} {_} {_} {e₀₁} {e₁₂} {_} _ => step_comp (le_of_edge e₀₁).2 (le_of_edge e₁₂).2) ε))
  -- in each copy the leg of `z` is the leg of `0` at a later stage
  have key : ∀ (k : (nerve (Stage X)) _⦋0⦌) (z m : ℕ), (nerveEquiv k).down.2 + z ≤ m →
      β k z = β (at' (nerveEquiv k).down.1 m) (0 : ℕ) := fun k z m h => by
    have hle : nerveEquiv k ≤ nerveEquiv (at' (nerveEquiv k).down.1 m) := by
      change (nerveEquiv k).down ≤ (nerveEquiv (at' (nerveEquiv k).down.1 m)).down
      rw [hat]
      exact Sigma.le_def.2 ⟨rfl, (Nat.le_add_right _ z).trans h⟩
    let ε : Edge k (at' (nerveEquiv k).down.1 m) := nerve.homEquiv.symm (homOfLE hle)
    have h0 := hβ ε
    rw [hmap ε] at h0
    refine (ConcreteCategory.congr_hom h0 z).symm.trans
      (congrArg (β (at' (nerveEquiv k).down.1 m)) ?_)
    change z - ((nerveEquiv (at' (nerveEquiv k).down.1 m)).down.2 - (nerveEquiv k).down.2) = 0
    rw [hat]
    dsimp only
    omega
  refine ⟨↾fun x => β (at' x 0) (0 : ℕ), fun k => ConcreteCategory.hom_ext _ _ fun z => ?_,
    fun g hg => ConcreteCategory.hom_ext _ _ fun x => ?_⟩
  · change β (at' (nerveEquiv k).down.1 0) (0 : ℕ) = β k z
    let m := (nerveEquiv k).down.2 + (show ℕ from z)
    have e := key (at' (nerveEquiv k).down.1 0) 0 m (by rw [hat]; exact Nat.zero_le _)
    rw [hat] at e
    exact e.trans (key k z m le_rfl).symm
  · exact (congrArg g (congrArg Sigma.fst (hat x 0)).symm).trans
      (ConcreteCategory.congr_hom (hg (at' x 0)) (0 : ℕ))

/-- A class of types that contains `ℕ` and is closed under small colimits contains every type. -/
theorem mem_of_closed (P : (nerve Type) _⦋0⦌ → Prop) (hN : P (nerveEquiv.symm ℕ))
    (hcol : ∀ (K : SSet.{1}) (_ : ∀ n, Small.{0} (K.obj n)) (p : K ⟶ nerve Type)
      (c : (SSet.coconeSpace p) _⦋0⦌),
        (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c → P (SSet.coconeApex c))
    (y : (nerve Type) _⦋0⦌) : P y := by
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨c, hc, hx⟩ := exists_isColimitCocone Y
  rw [← hx]
  exact hcol _ (fun n => small_nerve_obj _ n) (telescopes Y) c
    (fun v => (telescopes_app_zero Y v).symm ▸ hN) hc

end InfinityCat.TelescopePoint
