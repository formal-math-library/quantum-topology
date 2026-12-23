/-
Composites that are coCartesian because their two factors are.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.SymmetricMonoidalCoCartesianCriterion
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# An edge followed by the tensor product of two coCartesian projections

Let `d : x ⟶ y` be an edge of a symmetric monoidal infinity-category and let `c` be a coCartesian
edge out of `y` over a pointed map that is a map `π` to two points followed by their fold.  If the
composites of `d` with the coCartesian edges over the two components of `π` are coCartesian, then
so is the composite of `d` with `c`.

## Main results

* `FoundationalLemmas.RegularBimodule.isCoCartesianEdge_comp_fold_two`.
-/

namespace FoundationalLemmas.RegularBimodule

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

variable {V : SSet.{u}}

/-- Composition of edges of a quasicategory is associative: if `f` is `a` followed by the
composite of `b` and `c`, then it is the composite of `a` and `b` followed by `c`. -/
theorem nonempty_compStruct_assoc [Quasicategory V] {w x y z : V _⦋0⦌} {a : Edge w x}
    {b : Edge x y} {c : Edge y z} {ab : Edge w y} {bc : Edge x z} {f : Edge w z}
    (hab : Edge.CompStruct a b ab) (hbc : Edge.CompStruct b c bc)
    (hf : Edge.CompStruct a bc f) : Nonempty (Edge.CompStruct ab c f) := by
  rw [TwoCells.nonempty_compStruct_iff, ← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨hab⟩,
    Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨hbc⟩,
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨hf⟩]

variable {D : Type u} [Category.{0} D] {p : V ⟶ nerve D}

/-- A composite of edges over `mk₁ a` and `mk₁ b` is over `mk₁ (a ≫ b)`. -/
theorem app_eq_mk₁_comp {x y z : V _⦋0⦌} {e : Edge x y} {g : Edge y z} {f : Edge x z}
    (s : Edge.CompStruct e g f) {P Q R : D} {a : P ⟶ Q} {b : Q ⟶ R}
    (he : p.app _ e.edge = ComposableArrows.mk₁ a) (hg : p.app _ g.edge = ComposableArrows.mk₁ b) :
    p.app _ f.edge = ComposableArrows.mk₁ (a ≫ b) := by
  have key : ∀ t : ComposableArrows D 2, (nerve D).δ 2 t = ComposableArrows.mk₁ a →
      (nerve D).δ 0 t = ComposableArrows.mk₁ b →
        (nerve D).δ 1 t = ComposableArrows.mk₁ (a ≫ b) := by
    intro t h₂ h₀
    obtain ⟨x₀, x₁, x₂, f₁, f₂, rfl⟩ := ComposableArrows.mk₂_surjective t
    rw [nerve.δ₂_mk₂_eq] at h₂
    rw [nerve.δ₀_mk₂_eq] at h₀
    obtain rfl : x₀ = P := Functor.congr_obj h₂ 0
    obtain rfl : x₁ = Q := Functor.congr_obj h₂ 1
    obtain rfl : x₂ = R := Functor.congr_obj h₀ 1
    obtain rfl : f₁ = a := mk₁_injective h₂
    obtain rfl : f₂ = b := mk₁_injective h₀
    exact nerve.δ₁_mk₂_eq f₁ f₂
  rw [← s.d₁, δ_naturality_apply]
  exact key _ (by rw [← δ_naturality_apply, s.d₂, he]) (by rw [← δ_naturality_apply, s.d₀, hg])

/-- The source of an edge over `mk₁ a` lies over the source of `a`. -/
theorem app_source_eq {x y : V _⦋0⦌} {e : Edge x y} {P Q : D} {a : P ⟶ Q}
    (he : p.app _ e.edge = ComposableArrows.mk₁ a) : p.app _ x = nerveEquiv.symm P := by
  rw [← e.src_eq, δ_naturality_apply, he]
  exact (nerve.edgeMk a).src_eq

/-- The target of an edge over `mk₁ a` lies over the target of `a`. -/
theorem app_target_eq {x y : V _⦋0⦌} {e : Edge x y} {P Q : D} {a : P ⟶ Q}
    (he : p.app _ e.edge = ComposableArrows.mk₁ a) : p.app _ y = nerveEquiv.symm Q := by
  rw [← e.tgt_eq, δ_naturality_apply, he]
  exact (nerve.edgeMk a).tgt_eq

/-- A coCartesian edge over `a` is a first factor of every coCartesian edge over `a ≫ b`, and the
second factor, over `b`, is coCartesian. -/
theorem exists_coCartesian_factor (hp : InnerFibration p) {x y z : V _⦋0⦌} {t : Edge x y}
    {c : Edge x z} (ht : IsCoCartesianEdge p t.edge) (hc : IsCoCartesianEdge p c.edge) {P Q R : D}
    {a : P ⟶ Q} {b : Q ⟶ R} (hta : p.app _ t.edge = ComposableArrows.mk₁ a)
    (hcb : p.app _ c.edge = ComposableArrows.mk₁ (a ≫ b)) :
    ∃ g : Edge y z, p.app _ g.edge = ComposableArrows.mk₁ b ∧ IsCoCartesianEdge p g.edge ∧
      Nonempty (Edge.CompStruct t g c) := by
  obtain ⟨s, hs₂, hs₁, hs⟩ := ht.exists_two_simplex c.edge (c.src_eq.trans t.src_eq.symm)
    (ComposableArrows.mk₂ a b) ((nerve.δ₂_mk₂_eq a b).trans hta.symm)
    ((nerve.δ₁_mk₂_eq a b).trans hcb.symm)
  refine ⟨Edge.mk (V.δ 0 s) ?_ ?_, ?_, ?_, ⟨Edge.CompStruct.mk s hs₂ rfl hs₁⟩⟩
  · refine Eq.trans ?_ ((congrArg (V.δ 0) hs₂).trans t.tgt_eq)
    exact (δ_comp_δ_apply (S := V) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) s).symm
  · refine Eq.trans ?_ ((congrArg (V.δ 0) hs₁).trans c.tgt_eq)
    exact (δ_comp_δ_apply (S := V) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl s).symm
  · exact (δ_naturality_apply p 0 s).trans ((congrArg _ hs).trans (nerve.δ₀_mk₂_eq a b))
  · exact IsCoCartesianEdge.second_of_triangle hp s (hs₂.symm ▸ ht) (hs₁.symm ▸ hc)

variable {q : V ⟶ NFin.{u}}

/-- **Detection of a coCartesian edge into a tensor product of two objects.**  Let `c` be a
coCartesian edge out of `y` over `π` followed by the fold of two points.  An edge into `y`
followed by `c` is coCartesian if it is so followed by the coCartesian edges over the two
components of `π`. -/
theorem isCoCartesianEdge_comp_fold_two (hq : IsSymmetricMonoidal q) {x y b : V _⦋0⦌}
    {z : Fin 2 → V _⦋0⦌} {d : Edge x y} {c : Edge y b} {f : Edge x b} {a : ∀ i, Edge y (z i)}
    {h : ∀ i, Edge x (z i)} {T : FinPtd.{u}} (π : T ⟶ FinPtd.of 2)
    (hc : IsCoCartesianEdge q c.edge)
    (hqc : q.app _ c.edge = ComposableArrows.mk₁ (π ≫ FinPtd.fold.{u} 2))
    (ha : ∀ i, IsCoCartesianEdge q (a i).edge)
    (hqa : ∀ i, q.app _ (a i).edge = ComposableArrows.mk₁ (π ≫ FinPtd.rho.{u} 2 i))
    (hdc : Edge.CompStruct d c f) (hda : ∀ i, Edge.CompStruct d (a i) (h i))
    (hh : ∀ i, IsCoCartesianEdge q (h i).edge) : IsCoCartesianEdge q f.edge := by
  let q' : V ⟶ nerve FinPtd.{u} := q
  have hi : InnerFibration q' := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q'
  have hy : q'.app _ y = nerveEquiv.symm T := app_source_eq (p := q') hqc
  obtain rfl : T = nerveEquiv (q'.app _ y) := by rw [hy, Equiv.apply_symm_apply]
  obtain ⟨w, t, hqt, ht⟩ := IsCoCartesianFibration.exists_edge (p := q')
    hq.isCoCartesianFibration y π
  have hw : q'.app _ w = NFin.pt.{u} 2 := app_target_eq (p := q') hqt
  obtain ⟨v, ⟨sv⟩⟩ := InfinityCat.exists_compStruct d t
  have hv : IsCoCartesianEdge q' v.edge := by
    refine IsSymmetricMonoidal.isCoCartesianEdge_of_rho hq v hw fun i => ?_
    obtain ⟨g, hqg, hg, ⟨sg⟩⟩ := exists_coCartesian_factor (p := q') hi ht (ha i) hqt (hqa i)
    exact ⟨_, g, h i, hg, hqg, nonempty_compStruct_assoc sv sg (hda i), hh i⟩
  obtain ⟨g, -, hg, ⟨sg⟩⟩ := exists_coCartesian_factor (p := q') hi ht hc hqt hqc
  obtain ⟨s⟩ := nonempty_compStruct_assoc sv sg hdc
  have := IsCoCartesianEdge.long_of_triangle hi s.simplex (s.d₂.symm ▸ hv) (s.d₀.symm ▸ hg)
  exact s.d₁ ▸ this

end FoundationalLemmas.RegularBimodule
