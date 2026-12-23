/-
Combinations of elementary foams between webs that are moved in the plane.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.FrameCells
import Canon.Lemmas.FoamCategories.Sl2.Webs.MovedMembranes

/-!
# Moved combinations of foams

If two closed webs are moved by a vector of bricks, every composite of elementary foams between them
is moved to one, and the closures have the same values.  So combinations of elementary foams in a
frame evaluate as before when they are moved to another place.

* `FoamCat.Sl2.IsComposite.exists_moved`: moved composites.
* `FoamCat.Sl2.place_mem_frameValues`: **moved combinations.**
-/

open GlFoam GlFoam.Brick FloerLinks
open Finsupp (single)

noncomputable section

/-- A dot on a moved foam. -/
theorem GlFoam.IsRenamed.withTopDot {π : ℝ × ℝ ≃ ℝ × ℝ} {Γ Δ : PlaneWeb}
    (hΓ : PlaneWeb.IsRenaming π Γ Δ) {F : FoamBetween PlaneWeb.empty Γ}
    {F' : FoamBetween PlaneWeb.empty Δ} (h : IsRenamed π F.toDecoratedFoam F'.toDecoratedFoam)
    {e : Fin Γ.numEdges} {e' : Fin Δ.numEdges} (ht : Δ.tail e' = π (Γ.tail e))
    (hh : Δ.head e' = π (Γ.head e)) :
    IsRenamed π (F.withTopDot e).toDecoratedFoam (F'.withTopDot e').toDecoratedFoam := by
  obtain ⟨R, hR, hnum⟩ := h
  obtain ⟨σ, hσ⟩ := hΓ.exists_equiv
  obtain rfl : σ e = e' := Δ.eq_of_ends (by rw [(hσ e).1, (hσ e).2.1, ht, hh])
  refine ⟨R, hR, fun N c => ?_⟩
  have e₁ := F'.numerator_withTopDot (σ e) (R.colouringEquiv N c)
  have e₂ := F.numerator_withTopDot e c
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  rw [hnum, topPigments_colouringEquiv (σ := σ) (f := π) R (fun p _ => by rw [hR]; rfl)
    (fun e => (hσ e).1) fun e => (hσ e).2.1, Function.comp_apply, Equiv.symm_apply_apply]

namespace FoamCat.Sl2

variable (z : ℤ × ℤ) {H₀ H H' : ℤ × ℤ →₀ ℤ} {R R' : Set (ℤ × ℤ)}

/-- **Moved composites** of elementary foams. -/
theorem IsComposite.exists_moved (hR : ∀ p ∈ R, z + p ∈ R') {l : List Move} {T : Continuation H₀ H}
    {d : ℤ} (h : IsComposite R l T d) :
    ∃ T' : Continuation (moveHeight z H₀) (moveHeight z H),
      IsComposite R' (l.map (Move.add z)) T' d ∧
        ∀ (X : FoamBetween PlaneWeb.empty (web H₀))
          (X' : FoamBetween PlaneWeb.empty (web (moveHeight z H₀))),
          IsRenamed (brickShift z).perm X.toDecoratedFoam X'.toDecoratedFoam →
            IsRenamed (brickShift z).perm (T _ X).toDecoratedFoam (T' _ X').toDecoratedFoam := by
  induction h with
  | nil => exact ⟨_, .nil, fun _ _ h => h⟩
  | @membrane l H H' T d S p c _ hp hc hH' hS ih =>
    obtain ⟨T', hT', h⟩ := ih
    obtain ⟨S', hS', hSS'⟩ := hS.exists_moved z
    have hd : thinDegree (moveHeight z H) (z + p) = thinDegree H p := by
      simp only [thinDegree, hexNeighbour_add, moveHeight_add_apply]
    refine ⟨fun Γ X => (T' Γ X).stack S', ?_, fun X X' hX => ?_⟩
    · rw [List.map_append, ← hd]
      exact hT'.membrane (hR p hp) hc (by rw [hH', moveHeight_add_single]) hS'
    · exact SlabFoam.isRenamed_stack (F := (T _ X).toSlab) (G := S.toSlab)
        (F' := (T' _ X').toSlab) (G' := S'.toSlab) (h X X' hX) hSS'
  | @dot l H T d _ e hl hr ih =>
    obtain ⟨T', hT', h⟩ := ih
    obtain ⟨e', he'⟩ := exists_segmentOf_eq (H := moveHeight z H)
      (s := (z + (segmentOf H e).1, (segmentOf H e).2))
      (by rw [jump_moveHeight]; exact jump_segmentOf_ne H e)
    obtain ⟨h₁, h₂⟩ := leftBrick_rightBrick_add z (segmentOf H e)
    refine ⟨fun Γ X => (T' Γ X).withTopDot e', ?_, fun X X' hX => ?_⟩
    · rw [List.map_append, List.map_singleton, Move.add, ← he']
      exact hT'.dot e' (by rw [he', h₁]; exact hR _ hl) (by rw [he', h₂]; exact hR _ hr)
    · obtain ⟨ht, hh⟩ := source_target_add z H (segmentOf H e)
      exact (h X X' hX).withTopDot (isRenaming_moveHeight z H)
        ((congrArg (fun s => point (source _ s)) he').trans ht)
        ((congrArg (fun s => point (target _ s)) he').trans hh)

/-- Moved closed foams have the same value. -/
theorem _root_.GlFoam.IsRenamed.polynomialValue_eq {π : ℝ × ℝ ≃ ℝ × ℝ}
    {X X' : FoamBetween PlaneWeb.empty PlaneWeb.empty}
    (h : IsRenamed π X.toDecoratedFoam X'.toDecoratedFoam) (N : ℕ) :
    X'.toDecoratedFoam.polynomialValue N ℤ = X.toDecoratedFoam.polynomialValue N ℤ :=
  Subtype.ext (congrArg (fun s : SymPoly N ℤ => MvPolynomial.map (Int.castRingHom ℤ) s.1)
    (h.integralValue_eq N X.isClosed_of_empty))

/-- **Moved combinations** of elementary foams in a frame evaluate as before. -/
theorem place_mem_frameValues {M L M' L' : ℕ} (h₁ : 0 ≤ z.1) (h₁' : z.1 + M ≤ M') (h₂ : 0 ≤ z.2)
    (h₂' : z.2 + L ≤ L') {F f} {g} (h : (F, f) ∈ frameValues M L H₀ H)
    (hg : ∀ A A' B B', IsRenamed (brickShift z).perm (FoamBetween.toDecoratedFoam A)
      (FoamBetween.toDecoratedFoam A') → IsRenamed (brickShift z).perm
        (FoamBetween.toDecoratedFoam B) (FoamBetween.toDecoratedFoam B') → g A' B' = f A B) :
    (AllWebs.place z F, g) ∈ frameValues M' L' (moveHeight z H₀) (moveHeight z H) := by
  let a : FoamBetween PlaneWeb.empty (web (moveHeight z H₀)) →
      FoamBetween PlaneWeb.empty (web H₀) :=
    (brickShift z).symm.foam (PlaneWeb.isRenaming_empty _) (isRenaming_moveHeight z H₀).symm
  let b : FoamBetween (web (moveHeight z H)) PlaneWeb.empty → FoamBetween (web H) PlaneWeb.empty :=
    (brickShift z).symm.foam (isRenaming_moveHeight z H).symm (PlaneWeb.isRenaming_empty _)
  have key : ∀ x ∈ frameValues M L H₀ H, (AllWebs.place z x.1, fun A B => x.2 (a A) (b B)) ∈
      frameValues M' L' (moveHeight z H₀) (moveHeight z H) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, T, e, s, k, hT, hl, hs, rfl⟩ := hx
      obtain ⟨T', hT', h'⟩ := hT.exists_moved z (R' := ladderBricks M' L') fun p hp => by
        simp only [ladderBricks, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hp ⊢
        omega
      refine Submodule.subset_span ⟨_, T', e, s, k, hT', fun p c hp => ?_, hs, Prod.ext ?_ ?_⟩
      · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hp
        cases q with
        | membrane q c =>
          obtain ⟨rfl, rfl⟩ := Move.membrane.inj hqp
          have := hl q c hq
          simp only [Prod.fst_add, Prod.snd_add]
          omega
        | dot s => exact absurd hqp (by simp [Move.add])
      · rw [map_smul, map_list_prod, List.map_map, List.map_map]
        exact congrArg (fun f => s • (l.map f).prod) (funext fun x => AllWebs.place_ι z x)
      · funext A B
        exact congrArg (fun v => oppositeValue (s * v)) (IsRenamed.polynomialValue_eq
          (X := (T _ (a A)).stack (b B)) (X' := (T' _ A).stack B) (SlabFoam.isRenamed_stack
            (F := (T _ (a A)).toSlab) (G := (b B).toSlab) (F' := (T' _ A).toSlab) (G' := B.toSlab)
              (h' (a A) A (isRenamed_mapVertices_symm _)) (isRenamed_mapVertices_symm _)) 2).symm
    | zero =>
      rw [Prod.fst_zero, map_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [Prod.fst_add, map_add]
      exact add_mem hx hy
    | smul n x _ hx =>
      have e : (AllWebs.place z (n • x).1, fun A B => (n • x).2 (a A) (b B)) =
        n • (AllWebs.place z x.1, fun A B => x.2 (a A) (b B)) :=
        Prod.ext (map_zsmul (AllWebs.place z) n x.1) rfl
      exact e ▸ Submodule.smul_mem _ n hx
  have e : g = fun A B => f (a A) (b B) := funext₂ fun A B =>
    hg _ _ _ _ (isRenamed_mapVertices_symm _) (isRenamed_mapVertices_symm _)
  exact e ▸ key _ h

end FoamCat.Sl2
