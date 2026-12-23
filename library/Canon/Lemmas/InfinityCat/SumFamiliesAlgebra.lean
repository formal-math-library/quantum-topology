import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.SumFamilies
import Mathlib.Algebra.BigOperators.Fin

/-!
# Commutative algebras in an ordered commutative monoid

In an ordered commutative monoid, with the addition as tensor product, an element is the object of
a commutative algebra exactly when it is nonnegative, which gives the unit, and its double is at
most the element, which gives the multiplication.

## Main results

* `InfinityCat.SumFam.exists_eq_of_proj_app`: the edges over a pointed map.
* `InfinityCat.SumFam.exists_isOperadMap_iff`
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.SumFam

variable {L : Type w} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]

/-- An edge over a pointed map is an inequality between the pushforward of its source and its
target. -/
theorem exists_eq_of_proj_app {m n : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of n)
    (e : (nerve (SumFam L)) _⦋1⦌) (he : (proj L).app _ e = ComposableArrows.mk₁ α) :
    ∃ (x : Fin m → L) (y : Fin n → L) (h : ∀ b, push α x b ≤ y b),
      e = ComposableArrows.mk₁ (⟨α, h⟩ : (⟨m, x⟩ : SumFam L) ⟶ ⟨n, y⟩) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ (index L) f).symm.trans he)
  obtain ⟨m', x⟩ := X
  obtain ⟨n', y⟩ := Y
  obtain rfl : m' = m := congrArg ULift.down h₁
  obtain rfl : n' = n := congrArg ULift.down h₂
  obtain rfl : f.1 = α := hf.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨x, y, f.2, rfl⟩

/-- The constant families at an element with a unit and a multiplication. -/
def algebraSection (x : L) (h₀ : 0 ≤ x) (h : x + x ≤ x) : FinPtd.{w} ⥤ SumFam L where
  obj n := ⟨n.card, fun _ => x⟩
  map α := ⟨α, fun b => by
    rw [push, ← Finset.sum_filter]
    exact Finset.sum_induction _ (· ≤ x) (fun _ _ ha hb => (add_le_add ha hb).trans h) h₀
      fun _ _ => le_rfl⟩

/-- **The commutative algebras of an ordered commutative monoid** are the elements that are
nonnegative and at least their double. -/
theorem exists_isOperadMap_iff (x : L) :
    (∃ E : NFin.{w} ⟶ nerve (SumFam L), IsOperadMap (𝟙 NFin.{w}) (proj L) E ∧
      E.app (op ⦋0⦌) (NFin.pt 1) = ComposableArrows.mk₀ (⟨1, fun _ => x⟩ : SumFam L)) ↔
        0 ≤ x ∧ x + x ≤ x := by
  constructor
  · rintro ⟨E, hE, hx⟩
    have key : ∀ {m n : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of n),
        ∃ (y : Fin m → L) (z : Fin n → L) (h : ∀ b, push α y b ≤ z b),
          E.app (op ⦋1⦌) (ComposableArrows.mk₁ α) =
            ComposableArrows.mk₁ (⟨α, h⟩ : (⟨m, y⟩ : SumFam L) ⟶ ⟨n, z⟩) ∧
          E.app (op ⦋0⦌) (NFin.pt m) = ComposableArrows.mk₀ (⟨m, y⟩ : SumFam L) ∧
          E.app (op ⦋0⦌) (NFin.pt n) = ComposableArrows.mk₀ (⟨n, z⟩ : SumFam L) := fun {m n} α => by
      obtain ⟨y, z, h, he⟩ := exists_eq_of_proj_app α (E.app (op ⦋1⦌) (ComposableArrows.mk₁ α))
        (congrArg (fun φ : NFin.{w} ⟶ NFin.{w} => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ α)) hE.1)
      refine ⟨y, z, h, he, ?_, ?_⟩
      · refine (congrArg (E.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
          NFin.pt.{w} m = NFin.{w}.δ 1 (ComposableArrows.mk₁ α))).trans ?_
        exact (SSet.δ_naturality_apply E 1 _).trans ((congrArg ((nerve (SumFam L)).δ 1) he).trans
          (ComposableArrows.ext₀ rfl))
      · refine (congrArg (E.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
          NFin.pt.{w} n = NFin.{w}.δ 0 (ComposableArrows.mk₁ α))).trans ?_
        exact (SSet.δ_naturality_apply E 0 _).trans ((congrArg ((nerve (SumFam L)).δ 0) he).trans
          (ComposableArrows.ext₀ rfl))
    have mem : ∀ {n : ℕ} {y z : Fin n → L},
        (ComposableArrows.mk₀ (⟨n, y⟩ : SumFam L) : (nerve (SumFam L)) _⦋0⦌) =
          ComposableArrows.mk₀ (⟨n, z⟩ : SumFam L) → y = z := fun h =>
      eq_of_heq (SumFam.mk.inj
        (congrArg (fun s : ComposableArrows (SumFam L) 0 => s.obj 0) h)).2
    constructor
    · obtain ⟨y, z, h, -, -, hz⟩ := key (fun i => i.elim0 : FinPtd.of.{w} 0 ⟶ FinPtd.of 1)
      obtain rfl := mem (hz.symm.trans hx)
      exact (Finset.sum_empty (f := fun a : Fin 0 => _)).symm.le.trans (h 0)
    · obtain ⟨y, z, h, -, hy, hz⟩ := key (fun _ => some 0 : FinPtd.of.{w} 2 ⟶ FinPtd.of 1)
      obtain rfl := mem (hz.symm.trans hx)
      have hle : ∀ i, x ≤ y i := fun i => by
        obtain ⟨y', z', h', he, hy', hz'⟩ := key (FinPtd.rho.{w} 2 i)
        obtain rfl := mem (hy'.symm.trans hy)
        obtain rfl := mem (hz'.symm.trans hx)
        have hco := (hE.2 (ComposableArrows.mk₁ (FinPtd.rho.{w} 2 i))
          ⟨?_, isCoCartesianEdge_id _⟩).2
        · exact ((isCoCartesianEdge_iff _).1 (he ▸ hco) 0).trans (push_rho i y' 0).le
        · intro j
          exact ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)),
            fun k hk => by_contra fun hne => nomatch hk.symm.trans (if_neg hne)⟩
      exact (add_le_add (hle 0) (hle 1)).trans ((Fin.sum_univ_two y).symm.le.trans (h 0))
  · rintro ⟨h₀, h⟩
    refine ⟨nerveMap (algebraSection x h₀ h), ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩,
      ComposableArrows.ext₀ rfl⟩
    obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (congrArg (IsCoCartesianEdge (proj L)) (nerveMap_app_mk₁ _ α)).mpr
      ((isCoCartesianEdge_iff _).2 fun b => ?_)
    obtain ⟨a, ha, ha'⟩ := he.1 b
    refine le_of_eq (Eq.symm ((Finset.sum_eq_single a (fun c _ hc => if_neg fun h => hc (ha' c h))
      fun h => absurd (Finset.mem_univ a) h).trans (if_pos ha)))

end InfinityCat.SumFam
