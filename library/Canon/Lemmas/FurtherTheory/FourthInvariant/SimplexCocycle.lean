/-
Pentagon phases on the simplices of a nerve.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SimplexPentagon
import Canon.TensorCat.Picard.ClassifyingCohomology

/-!
# Pentagon phases on the simplices of a nerve

* `FurtherTheory.FourthInvariant.existsUnique_pentagon_scalar`: five associativity isomorphisms with
  an invertible target fail the pentagon by one phase.
* `FurtherTheory.FourthInvariant.mem_ker_coboundary_four`: a function of 4-simplices whose values on
  the faces of each 5-simplex cancel is a cocycle of the nerve.
* `FurtherTheory.FourthInvariant.coboundary_three_apply`: the coboundary of a function of
  3-simplices.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat TensorCat.BimodClass

universe w v u t

section Phase

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- **The pentagon fails by one phase.** Five associativity isomorphisms between the bracketings of
four products with invertible target have two composites that differ by a unique scalar. -/
theorem existsUnique_pentagon_scalar [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    {M₁ M₂ M₃ M₄ M₁₂ M₂₃ M₃₄ M₂₃₄ M₁₂₃ X : FinBimodCat k C C} {c₁₂ : Composite M₁ M₂ M₁₂}
    {c₂₃ : Composite M₂ M₃ M₂₃} {c₃₄ : Composite M₃ M₄ M₃₄} {cA : Composite M₁₂ M₃ M₁₂₃}
    {cB : Composite M₁ M₂₃ M₁₂₃} {cC : Composite M₂₃ M₄ M₂₃₄} {cD : Composite M₂ M₃₄ M₂₃₄}
    {cW : Composite M₁₂₃ M₄ X} {cO : Composite M₁₂ M₃₄ X} {cZ : Composite M₁ M₂₃₄ X}
    (hX : X.IsInvertible) (e₁ : AssocIso cA cW c₃₄ cO) (e₂ : AssocIso c₁₂ cO cD cZ)
    (e₃ : AssocIso c₁₂ cA c₂₃ cB) (e₄ : AssocIso cB cW cC cZ) (e₅ : AssocIso c₂₃ cC c₃₄ cD) :
    ∃! z : kˣ, ∀ (u : M₁.carrier) (v : M₂.carrier) (r : M₃.carrier) (s : M₄.carrier),
      (e₁.iso ((c₁₂.functor.functor.obj u).obj v) r s).hom ≫
          (e₂.iso u v ((c₃₄.functor.functor.obj r).obj s)).hom =
        (z : k) • ((cW.functor.functor.map (e₃.iso u v r).hom).app s ≫
          (e₄.iso u ((c₂₃.functor.functor.obj v).obj r) s).hom ≫
            (cZ.functor.functor.obj u).map (e₅.iso v r s).hom) := by
  obtain ⟨z, hz⟩ := AssocIso.exists_pentagon_scalar hX e₁ e₂ e₃ e₄ e₅
  refine ⟨z, hz, fun z' hz' => ?_⟩
  obtain ⟨u, v, r, s, hne⟩ := exists_quad_not_isZero' hX c₁₂ cA cW
  exact Units.ext (smul_iso_hom_injective hne
    ((cW.functor.functor.mapIso (e₃.iso u v r)).app s ≪≫
      e₄.iso u ((c₂₃.functor.functor.obj v).obj r) s ≪≫
        (cZ.functor.functor.obj u).mapIso (e₅.iso v r s)) ((hz' u v r s).symm.trans (hz u v r s)))

end Phase

section Coboundary

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K] {A : Type t}
  [AddCommGroup A] {ι : Type} [Preorder ι]

/-- The tetrahedron on four vertices in increasing order. -/
def tetrahedron (x : Simplex K ι) {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    Simplex K (Fin 4) :=
  x.pullback ⟨![i, j, l, m], Fin.monotone_iff_le_succ.2 fun a => by fin_cases a <;> assumption⟩

/-- The 4-simplex on five vertices in increasing order. -/
def pentatope (x : Simplex K ι) {i j l m n : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m)
    (s : m ≤ n) : Simplex K (Fin 5) :=
  x.pullback ⟨![i, j, l, m, n], Fin.monotone_iff_le_succ.2 fun a => by fin_cases a <;> assumption⟩

/-- **The coboundary on a 4-simplex** is the alternating sum over its five tetrahedra. -/
theorem coboundary_three_apply (c : Simplex K (Fin 4) → A) (x : Simplex K (Fin 5)) :
    coboundary K A 3 c x =
      c (tetrahedron x (i := 1) (j := 2) (l := 3) (m := 4) (by decide) (by decide) (by decide)) -
      c (tetrahedron x (i := 0) (j := 2) (l := 3) (m := 4) (by decide) (by decide) (by decide)) +
      c (tetrahedron x (i := 0) (j := 1) (l := 3) (m := 4) (by decide) (by decide) (by decide)) -
      c (tetrahedron x (i := 0) (j := 1) (l := 2) (m := 4) (by decide) (by decide) (by decide)) +
      c (tetrahedron x (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide)
        (by decide)) := by
  have hδ : ∀ (i : Fin 5) (f : Fin 4 →o Fin 5), (∀ j, f j = i.succAbove j) →
      (classifyingSSet K).δ i x = x.pullback f := fun i f hf => by
    obtain rfl : f = (SimplexCategory.δ i).toOrderHom := OrderHom.ext _ _ (funext fun j => hf j)
    rfl
  change ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • c ((classifyingSSet K).δ i x) = _
  rw [Fin.sum_univ_five, hδ 0 ⟨![1, 2, 3, 4], by decide⟩ (by decide),
    hδ 1 ⟨![0, 2, 3, 4], by decide⟩ (by decide), hδ 2 ⟨![0, 1, 3, 4], by decide⟩ (by decide),
    hδ 3 ⟨![0, 1, 2, 4], by decide⟩ (by decide), hδ 4 ⟨![0, 1, 2, 3], by decide⟩ (by decide)]
  simp [tetrahedron]
  abel

/-- **Cocycles in degree four.** A function of 4-simplices is a cocycle when its values on the faces
of each 5-simplex cancel. -/
theorem mem_ker_coboundary_four {c : Simplex K (Fin 5) → A}
    (h : ∀ (x : Simplex K (Fin 6)) {i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6} (h₁ : i₀ ≤ i₁) (h₂ : i₁ ≤ i₂)
      (h₃ : i₂ ≤ i₃) (h₄ : i₃ ≤ i₄) (h₅ : i₄ ≤ i₅),
      c (pentatope x (h₁.trans h₂) h₃ h₄ h₅) + c (pentatope x h₁ h₂ (h₃.trans h₄) h₅) +
          c (pentatope x h₁ h₂ h₃ h₄) =
        c (pentatope x h₂ h₃ h₄ h₅) + c (pentatope x h₁ (h₂.trans h₃) h₄ h₅) +
          c (pentatope x h₁ h₂ h₃ (h₄.trans h₅))) :
    c ∈ (coboundary K A 4).ker := by
  refine AddMonoidHom.mem_ker.2 (funext fun x => ?_)
  have hδ : ∀ (i : Fin 6) (f : Fin 5 →o Fin 6), (∀ j, f j = i.succAbove j) →
      (classifyingSSet K).δ i x = Simplex.pullback x f := fun i f hf => by
    obtain rfl : f = (SimplexCategory.δ i).toOrderHom := OrderHom.ext _ _ (funext fun j => hf j)
    rfl
  have key := h x (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := 3) (i₄ := 4) (i₅ := 5) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  change ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) • c ((classifyingSSet K).δ i x) = 0
  rw [Fin.sum_univ_six, hδ 0 ⟨![1, 2, 3, 4, 5], by decide⟩ (by decide),
    hδ 1 ⟨![0, 2, 3, 4, 5], by decide⟩ (by decide), hδ 2 ⟨![0, 1, 3, 4, 5], by decide⟩ (by decide),
    hδ 3 ⟨![0, 1, 2, 4, 5], by decide⟩ (by decide), hδ 4 ⟨![0, 1, 2, 3, 5], by decide⟩ (by decide),
    hδ 5 ⟨![0, 1, 2, 3, 4], by decide⟩ (by decide)]
  rw [← sub_eq_zero] at key
  rw [← neg_eq_zero, ← key]
  simp [pentatope]
  abel

end Coboundary

end FurtherTheory.FourthInvariant

end
