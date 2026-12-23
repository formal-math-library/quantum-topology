import Canon.InfinityCat.InfinityOperad
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The ∞-operad without colours

A single vertex over `⟨0⟩` is an ∞-operad: there are no colours, so the empty family is the only
one to realise, and `⟨0⟩` has no inert map except its identity. Above `⟨n⟩` for `n ≥ 1` it has no
object at all, so an ∞-operad need not meet every fibre.

## Main results

* `FoundationalLemmas.InfinityOperad.isInfinityOperad_noColours`: this map is an ∞-operad.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace FoundationalLemmas.InfinityOperad

open InfinityCat

/-- A composable sequence all of whose objects are `⟨0⟩` is constant. -/
theorem composable_eq {m : ℕ} (F G : ComposableArrows FinPtd.{u} m)
    (hF : ∀ i, (F.obj i).card = 0) (hG : ∀ i, (G.obj i).card = 0) : F = G := by
  refine _root_.CategoryTheory.Functor.ext
    (fun i : Fin (m + 1) => ULift.ext (F.obj i) (G.obj i) ((hF i).trans (hG i).symm))
    fun i _ _ => ?_
  funext a
  exact Fin.elim0 (Fin.cast (hF i) a)

/-- A simplex of `N(Fin_*)` whose vertices are all `⟨0⟩` is the constant one. -/
theorem eq_const {m : ℕ} (τ : Δ[m] ⟶ NFin.{u})
    (h : ∀ v : (Δ[m] : SSet.{u}) _⦋0⦌, τ.app _ v = NFin.pt 0) :
    τ = SSet.const (NFin.pt 0) := by
  apply yonedaEquiv.injective
  refine composable_eq _ _ (fun i => ?_) (fun i => rfl)
  have hi := h (stdSimplex.obj₀Equiv.symm i)
  have e : τ.app _ (stdSimplex.obj₀Equiv.symm i) =
      NFin.{u}.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op (yonedaEquiv τ) := by
    rw [yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_map]
    rfl
  rw [e] at hi
  exact congrArg (fun s : ComposableArrows FinPtd.{u} 0 => (s.obj 0).card) hi

/-- An inert edge out of `⟨0⟩` is the identity of `⟨0⟩`. -/
theorem edge_eq_const (g : NFin.{u} _⦋1⦌) (hs : NFin.δ 1 g = NFin.pt 0) (hg : NFin.IsInertEdge g) :
    g = (SSet.const (NFin.pt 0) : (Δ[0] : SSet.{u}) ⟶ NFin.{u}).app _
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) := by
  have h0 : (g.obj 0).card = 0 :=
    congrArg (fun s : ComposableArrows FinPtd.{u} 0 => (s.obj 0).card) hs
  have h1 : (g.obj 1).card = 0 := by
    by_contra hne
    obtain ⟨a, -, -⟩ := hg ⟨0, Nat.pos_of_ne_zero hne⟩
    exact Fin.elim0 (Fin.cast h0 a)
  refine composable_eq (g : ComposableArrows FinPtd.{u} 1) _ (fun i => ?_) (fun i => rfl)
  match i with
  | 0 => exact h0
  | 1 => exact h1

/-- The ∞-operad without colours: the vertex over `⟨0⟩` alone is an ∞-operad. -/
theorem isInfinityOperad_noColours :
    IsInfinityOperad (SSet.const (NFin.pt 0) : (Δ[0] : SSet.{u}) ⟶ NFin.{u}) := by
  refine ⟨{ hornFilling' := fun _ _ _ _ _ =>
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩ },
    fun _ g hg hs => ?_, fun n _ _ hx _ => ?_, fun n c hc => ?_⟩
  · refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0),
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _),
      (edge_eq_const g (hs.trans rfl) hg).symm, fun k _ τ hσ _ =>
        ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), stdSimplex.ext₀, ?_⟩⟩
    refine ((eq_const τ fun v => ?_).trans ?_).symm
    · obtain ⟨w, rfl⟩ : ∃ w : (Λ[k + 2, 0] : SSet.{u}) _⦋0⦌, w.1 = v :=
        ⟨⟨v, by rw [horn_obj_zero]; exact Set.mem_univ v⟩, rfl⟩
      exact (congrArg (fun f => f.app _ w) hσ).symm
    · rfl
  · obtain rfl : n = 0 :=
      congrArg (fun s : ComposableArrows FinPtd.{u} 0 => (s.obj 0).card) hx.symm
    intro k _ _ τ₀ _ _ _ _ h₀ _ _
    refine ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), stdSimplex.ext₀,
      ((eq_const τ₀ fun v => ?_).trans rfl).symm, fun i => i.elim0⟩
    obtain ⟨w, rfl⟩ : ∃ w : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌, w.1 = v :=
      ⟨⟨v, by rw [boundary_obj_eq_univ 0 (k + 1) (Nat.succ_pos k)]; exact Set.mem_univ v⟩, rfl⟩
    exact congrArg (fun f => f.app _ w) h₀
  · match n with
    | 0 => exact ⟨stdSimplex.obj₀Equiv.symm 0, Fin.elim0, rfl, fun i => i.elim0⟩
    | n + 1 =>
      have h := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => (s.obj 0).card) (hc 0)
      exact absurd (show (0 : ℕ) = 1 from h) (by omega)

end FoundationalLemmas.InfinityOperad
