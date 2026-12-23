/-
Maps of degree two between equal corners of a third move, before and after.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdVanish

/-!
# Maps of degree two in the disc of a third move

The corners before and after a third move are equal webs in pairs.  So a map of degree two between
the webs of a pair vanishes as soon as it has no entries where certain pigments meet at the rim, as
an endomorphism does.  A map between two other corners with one thick edge becomes such a map after
two more steps, which lose nothing of it.

* `FoamCat.first_eq_zero`, `FoamCat.second_eq_zero`, `FoamCat.plain_eq_zero`: **degree two**, with
  one thick edge or none.
* `FoamCat.firstLast_eq_zero`: **there is nothing between the first crossing before and the last
  after.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner FloerLinks.ThirdMove
open FloerLinks.Sweep KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {l l' l'' : Bool} {n : ℤ} {x y z : BraidCorner}

section Rims

variable {C : Type*} {v w : Fin 13 → C} {i : Fin 3}

/-- Where pigments change sides. -/
theorem slides_iff :
    (Slides true 0 w ↔ w 0 ≠ w 10) ∧ (Slides true 1 w ↔ w 10 ≠ w 4) ∧
      (Slides true 2 w ↔ w 3 ≠ w 12) ∧ (Slides false 0 w ↔ w 10 ≠ w 4) ∧
        (Slides false 1 w ↔ w 3 ≠ w 12) ∧ (Slides false 2 w ↔ w 12 ≠ w 6) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩

/-- **Where the rim tells that the pigments at a crossing before the move** are different and keep
their sides. -/
theorem slides_before (hx : Runs true x v) (hy : Runs false y w) (hr : SameRim v w)
    (h : (i, x, y) ∈ [(0, .ab, .a), (0, .ab, .c), (0, .ab, .ac), (1, .b, .none), (1, .ab, .b),
      (1, .bc, .b), (2, .bc, .none), (2, .bc, .c), ((2 : Fin 3), .bc, BraidCorner.ac)]) :
    Slides true i v := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h <;>
  simp [runs_iff, slides_iff, SameRim, Crosses, BraidCorner.mask] at * <;>
  grind

/-- **Where it tells so of a crossing after the move.** -/
theorem slides_after (hx : Runs true x v) (hy : Runs false y w) (hr : SameRim v w)
    (h : (i, x, y) ∈ [(0, .none, .ab), (0, .a, .ab), (1, .none, .b), (1, .a, .none), (1, .b, .b),
      (2, .a, .c), (2, .a, .bc), ((2 : Fin 3), .b, BraidCorner.none)]) :
    Slides false i w := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h <;>
  simp [runs_iff, slides_iff, SameRim, Crosses, BraidCorner.mask] at * <;>
  grind

/-- Pigments that meet first or last at a thick edge before the move differ at the rim. -/
theorem rim_ne_before (hx : Runs true x w) (hr : SameRim v w) :
    (x.mask 0 = 1 ∨ x.mask 1 = 0 ∧ x.mask 2 = 1 → v 0 ≠ v 1) ∧
    (x.mask 2 = 1 ∨ x.mask 1 = 0 ∧ x.mask 0 = 1 → v 7 ≠ v 8) ∧
    (x.mask 1 = 1 ∧ x.mask 0 = 0 → v 1 ≠ v 2) ∧ (x.mask 1 = 1 ∧ x.mask 2 = 0 → v 8 ≠ v 9) := by
  simp [runs_iff, SameRim, Crosses] at *
  grind

/-- So do those that meet at one after the move. -/
theorem rim_ne_after (hx : Runs false x w) (hr : SameRim v w) :
    (x.mask 0 = 1 ∨ x.mask 1 = 0 ∧ x.mask 2 = 1 → v 1 ≠ v 2) ∧
    (x.mask 2 = 1 ∨ x.mask 1 = 0 ∧ x.mask 0 = 1 → v 8 ≠ v 9) ∧
    (x.mask 1 = 1 ∧ x.mask 0 = 0 → v 0 ≠ v 1) ∧ (x.mask 1 = 1 ∧ x.mask 2 = 0 → v 7 ≠ v 8) := by
  simp [runs_iff, SameRim, Crosses] at *
  grind

end Rims

/-- Maps with terms keep the rim. -/
theorem _root_.FloerLinks.ThirdMove.HasTerms.keepsRim
    {φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    (h : HasTerms φ) (P : Placed) (o : Fin P.m → Fin 2) : KeepsRim (φ P o) :=
  keepsRim_of_isPieceSum (h.2.2.choose_spec P o)

/-- So do graded maps. -/
theorem IsGradedPart.keepsRim
    {φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    (h : IsGradedPart l l' n φ) (P : Placed) (o : Fin P.m → Fin 2) : KeepsRim (φ P o) :=
  h.1.keepsRim P o

/-- Through a corner go only pigments that run through it. -/
theorem exists_runs {P : Placed} {o : Fin P.m → Fin 2}
    {φ : PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y} (hφ : KeepsRim φ)
    {ψ : PlacedSpace P N l' o y →ₗ[SymPoly N ℤ] PlacedSpace P N l'' o z} {γ ε}
    (h : mapEntries (ψ ∘ₗ φ) γ ε ≠ 0) :
    ∃ w : Fin 13 → Fin N, Runs l' y w ∧ SameRim (cornerStrands γ) w := by
  rw [mapEntries_comp, Matrix.mul_apply] at h
  obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨_, runs_cornerStrands δ, hφ γ δ (left_ne_zero_of_mul hδ)⟩

/-- Injective maps lose nothing. -/
theorem eq_zero_of_injective_comp {R M M' M'' : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid M'] [AddCommMonoid M''] [Module R M] [Module R M'] [Module R M'']
    {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''} (hg : Function.Injective g) (h : g ∘ₗ f = 0) : f = 0 :=
  (LinearMap.cancel_left hg).1 (h.trans (LinearMap.comp_zero g).symm)

/-- **One thick edge between the first strands:** a map of degree two vanishes if it has no entries
where the second and the third pigment agree, below or above. -/
theorem first_eq_zero
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .a →ₗ[SymPoly N ℤ] PlacedSpace P N false o .b}
    (hφ : IsGradedPart true false n φ) (hn : n = 2)
    (h : ∀ (P : Placed) o γ δ, mapEntries (φ P o) γ δ ≠ 0 →
      cornerStrands γ 1 ≠ cornerStrands γ 2 ∧ cornerStrands γ 8 ≠ cornerStrands γ 9) (P : Placed)
    (o : Fin P.m → Fin 2) : φ P o = 0 := by
  subst hn
  have hg := (isGradedPart_turn (N := N)).2.comp (isGradedPart_matchedEdge.2.2.comp hφ)
  rw [add_zero, add_zero] at hg
  have e := eq_zero_of_first hg (fun P o γ δ hne => by
    rw [← LinearMap.comp_assoc, mapEntries_comp, Matrix.mul_apply] at hne
    obtain ⟨ε, -, hε⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact h P o γ ε (left_ne_zero_of_mul hε)) P o
  exact eq_zero_of_injective_comp (placedMatch P N o).c.symm.injective
    (eq_zero_of_injective_comp (Function.LeftInverse.injective
      (placedCube P N true o).turn_turnBack_apply) e)

/-- **One thick edge between the last strands:** a map of degree two vanishes if it has no entries
where the first and the second pigment agree, below or above. -/
theorem second_eq_zero
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .b →ₗ[SymPoly N ℤ] PlacedSpace P N false o .c}
    (hφ : IsGradedPart true false n φ) (hn : n = 2)
    (h : ∀ (P : Placed) o γ δ, mapEntries (φ P o) γ δ ≠ 0 →
      cornerStrands γ 0 ≠ cornerStrands γ 1 ∧ cornerStrands γ 7 ≠ cornerStrands γ 8) (P : Placed)
    (o : Fin P.m → Fin 2) : φ P o = 0 := by
  subst hn
  have hg := (isGradedPart_matchedEdge (N := N)).1.2.comp hφ
  rw [add_zero] at hg
  exact eq_zero_of_injective_comp (placedMatch P N o).b.symm.injective
    (eq_zero_of_second hg (fun P o γ δ hne => by
      rw [mapEntries_comp, Matrix.mul_apply] at hne
      obtain ⟨ε, -, hε⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact h P o γ ε (left_ne_zero_of_mul hε)) P o)

/-- **No thick edge:** a map of degree two vanishes if it has no entries where the second pigment
agrees with another. -/
theorem plain_eq_zero
    {φ : ∀ (P : Placed) o,
      PlacedSpace P N true o .none →ₗ[SymPoly N ℤ] PlacedSpace P N false o .none}
    (hφ : IsGradedPart true false n φ) (hn : n = 2)
    (h : ∀ (P : Placed) o γ δ, mapEntries (φ P o) γ δ ≠ 0 →
      cornerStrands γ 0 ≠ cornerStrands γ 1 ∧ cornerStrands γ 1 ≠ cornerStrands γ 2) (P : Placed)
    (o : Fin P.m → Fin 2) : φ P o = 0 := by
  subst hn
  have hs := fun P => isShiftedPart_placedMatch (N := N) (P := P)
  have hg := IsGradedPart.comp (φ := φ) (n' := 0)
    ⟨(hasTerms_placedMatch (N := N)).2.2.2.2.2, fun P => (hs P).2.2.2.2.2.1⟩ hφ
  rw [add_zero] at hg
  exact eq_zero_of_injective_comp (placedMatch P N o).none.symm.injective
    (eq_zero_of_plain hg (fun P o γ δ hne => by
      rw [mapEntries_comp, Matrix.mul_apply] at hne
      obtain ⟨ε, -, hε⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact h P o γ ε (left_ne_zero_of_mul hε)) P o)

/-- **From the first crossing before to the last one after** there is no map of degree zero. -/
theorem firstLast_eq_zero
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .a →ₗ[SymPoly N ℤ] PlacedSpace P N false o .c}
    (hφ : IsGradedPart true false n φ) (hn : n = 0) (P : Placed) (o : Fin P.m → Fin 2) :
    φ P o = 0 := by
  subst hn
  have hd : IsDrop 2 BraidCorner.c BraidCorner.none := by decide
  have hu : IsDrop 1 BraidCorner.b BraidCorner.none := by decide
  have h₁ := (isGradedPart_step hd).1.comp hφ
  have key := first_eq_zero ((isGradedPart_step hu).2.comp h₁) rfl (fun P o γ δ hne => by
    rw [← LinearMap.comp_assoc] at hne
    obtain ⟨w, hw, hr⟩ := exists_runs (hφ.keepsRim P o) hne
    have k := rim_ne_after hw hr
    exact ⟨k.1 (.inr ⟨rfl, rfl⟩), k.2.1 (.inl rfl)⟩) P o
  have key' := (h₁.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_up_comp hu key γ (slides_after hγ hδ hr (by simp))
  exact (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_down_comp hd key' γ (slides_after hγ hδ hr (by simp))

end FoamCat
