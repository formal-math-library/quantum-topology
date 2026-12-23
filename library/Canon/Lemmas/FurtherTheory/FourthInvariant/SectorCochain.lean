/-
The pentagon phases become a coboundary over the Picard 2-group.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorComparison
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorNerve

/-!
# The pentagon phases over `BPic(C)`

Choose flux sectors of all braided autoequivalences, identifications of their products and
associativity isomorphisms: a section of `BPic(C) → BAut^br(C)` over the 3-skeleton.  The scalars
by which all other associativity isomorphisms differ from the chosen ones are a cochain of `BPic(C)`
whose coboundary is the pullback of the pentagon phases.

* `FurtherTheory.FourthInvariant.AutSectors.exists_topCochain`,
  `FurtherTheory.FourthInvariant.AutSectors.exists_cochain`: this cochain.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory Simplicial

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- The tetrahedron on four vertices in increasing order. -/
def bimodTetrahedron {B : BimodClass.{w, w, w + 1, t} k C} {ι : Type} [Preorder ι] (x : B.Simplex ι)
    {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) : B.Simplex (Fin 4) :=
  x.pullback _ ⟨![i, j, l, m], Fin.monotone_iff_le_succ.2 fun a => by fin_cases a <;> assumption⟩

/-- The coboundary on a 4-simplex of the nerve of a 2-group is the alternating sum over its five
tetrahedra. -/
theorem sum_bimodTetrahedron {B : BimodClass.{w, w, w + 1, t} k C} {A : Type*} [AddCommGroup A]
    (u : B.Simplex (Fin 4) → A) (x : B.Simplex (Fin 5)) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u (B.sSet.δ i x) =
      u (bimodTetrahedron x (i := 1) (j := 2) (l := 3) (m := 4) (by decide) (by decide)
        (by decide)) -
      u (bimodTetrahedron x (i := 0) (j := 2) (l := 3) (m := 4) (by decide) (by decide)
        (by decide)) +
      u (bimodTetrahedron x (i := 0) (j := 1) (l := 3) (m := 4) (by decide) (by decide)
        (by decide)) -
      u (bimodTetrahedron x (i := 0) (j := 1) (l := 2) (m := 4) (by decide) (by decide)
        (by decide)) +
      u (bimodTetrahedron x (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide)
        (by decide)) := by
  have hδ : ∀ (i : Fin 5) (f : Fin 4 →o Fin 5), (∀ j, f j = i.succAbove j) →
      B.sSet.δ i x = x.pullback _ f := fun i f hf => by
    obtain rfl : f = (SimplexCategory.δ i).toOrderHom := OrderHom.ext _ _ (funext fun j => hf j)
    rfl
  rw [Fin.sum_univ_five, hδ 0 ⟨![1, 2, 3, 4], by decide⟩ (by decide),
    hδ 1 ⟨![0, 2, 3, 4], by decide⟩ (by decide), hδ 2 ⟨![0, 1, 3, 4], by decide⟩ (by decide),
    hδ 3 ⟨![0, 1, 2, 4], by decide⟩ (by decide), hδ 4 ⟨![0, 1, 2, 3], by decide⟩ (by decide)]
  simp [bimodTetrahedron]
  abel

variable [IsAlgClosed k] [CharZero k] [BraidedCategory C.carrier] [IsFusion k C.carrier]
  {hC : HasTrivialMugerCenter C.carrier}

/-- The products of a simplex of `BPic(C)` carry the isomorphisms of the flux sectors through the
morphisms of its projection. -/
theorem isProduct_triangle {ι : Type} [Preorder ι] (x : (sectorClass hC).Simplex ι) {i j l : ι}
    (p : i ≤ j) (q : j ≤ l) :
    (sectors hC).IsProduct (x.triangle p q) ((projection x).triangle p q) :=
  ⟨x.triangle_isComposite p q, ((sectors hC).existsUnique_carries (x.triangle p q)).choose_spec.1⟩

variable {S : AutSectors C} {t : S.Identifications}

variable (hC) in
/-- **The pentagon phases become a coboundary over `BPic(C)`**, that of a cochain which grows with
the associativity isomorphism on the four vertices. -/
theorem AutSectors.exists_topCochain (a : t.Associators)
    {c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker}
    (hc : ∀ x, IsPhase a x (Additive.toMul (c.1 x))) :
    ∃ u : (sectorClass hC).Simplex (Fin 4) → Additive kˣ,
      (∀ x : (sectorClass hC).sSet _⦋4⦌,
        ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u ((sectorClass hC).sSet.δ i x) = c.1 (projection x)) ∧
      ∀ (x y : (sectorClass hC).Simplex (Fin 4)) β, x.toPre = y.toPre.rescale β →
        u x = u y + Additive.ofMul (β 0 1 2 3) := by
  obtain ⟨β, hβ, h⟩ := exists_comparison (sectors hC) a
  have h₀ : (0 : Fin 4) ≤ 1 := by decide
  have h₁ : (1 : Fin 4) ≤ 2 := by decide
  have h₂ : (2 : Fin 4) ≤ 3 := by decide
  let b (x : (sectorClass hC).Simplex (Fin 4)) : kˣ := β (isProduct_triangle x h₀ h₁)
    (isProduct_triangle x (h₀.trans h₁) h₂) (isProduct_triangle x h₁ h₂)
    (isProduct_triangle x h₀ (h₁.trans h₂)) (x.tetrahedron h₀ h₁ h₂)
  refine ⟨fun x => Additive.ofMul (b x), fun x => ?_, fun x y r h => ?_⟩
  · refine (sum_bimodTetrahedron (fun x => Additive.ofMul (b x)) x).trans ?_
    have g₁ : (0 : Fin 5) ≤ 1 := by decide
    have g₂ : (1 : Fin 5) ≤ 2 := by decide
    have g₃ : (2 : Fin 5) ≤ 3 := by decide
    have g₄ : (3 : Fin 5) ≤ 4 := by decide
    have key : Additive.toMul (c.1 (projection x)) *
        (b (bimodTetrahedron x g₁ g₂ (g₃.trans g₄)) * b (bimodTetrahedron x (g₁.trans g₂) g₃ g₄)) =
          b (bimodTetrahedron x g₂ g₃ g₄) * b (bimodTetrahedron x g₁ (g₂.trans g₃) g₄) *
            b (bimodTetrahedron x g₁ g₂ g₃) :=
      (h (fun i j p => BimodClass.Simplex.edge x i j p) (fun p q => x.triangle p q)
        (fun p q => (projection x).triangle p q) (fun p q => isProduct_triangle x p q)
        (fun p q r => x.tetrahedron p q r) (projection x).triangle_assoc (projection x).exists_unit
        (z := 1) (z' := Additive.toMul (c.1 (projection x))) g₁ g₂ g₃ g₄
        (fun u v m n => by
          rw [Units.val_one, one_smul]
          exact x.pentagon g₁ g₂ g₃ g₄ u v m n) (hc (projection x))).trans (one_mul _)
    have key' := congrArg Additive.ofMul key
    simp only [ofMul_mul, ofMul_toMul] at key'
    rw [← sub_eq_zero] at key' ⊢
    rw [← neg_eq_zero, ← key']
    abel
  · have ha := congr_arg_heq (fun z : BimodClass.PreSimplex _ _ => z.tetrahedron h₀ h₁ h₂) h
    have hF := congrArg BimodClass.PreSimplex.toSimplexFrame h
    obtain ⟨e, t, _, a, _, _⟩ := x
    obtain ⟨e', t', _, a', _, _⟩ := y
    obtain ⟨rfl, hF⟩ := (BimodClass.SimplexFrame.mk.injEq ..).mp hF
    obtain rfl : @t = @t' := eq_of_heq hF
    exact (congrArg Additive.ofMul ((congrArg (β _ _ _ _) (eq_of_heq ha)).trans
      (hβ _ _ _ _ (a' h₀ h₁ h₂) _))).trans (add_comm _ _)

variable (hC) in
/-- The cochain grows by `z` when the associativity isomorphism of a 3-simplex is multiplied by
`z`. -/
theorem AutSectors.exists_cochain (a : t.Associators)
    {c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker}
    (hc : ∀ x, IsPhase a x (Additive.toMul (c.1 x))) :
    ∃ u : (sectorClass hC).Simplex (Fin 4) → Additive kˣ,
      (∀ x : (sectorClass hC).sSet _⦋4⦌,
        ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u ((sectorClass hC).sSet.δ i x) = c.1 (projection x)) ∧
      ∀ x z, u (x.scale z) = u x + Additive.ofMul z := by
  obtain ⟨u, hu, hu'⟩ := exists_topCochain hC a hc
  exact ⟨u, hu, fun x z => hu' (x.scale z) x _ rfl⟩

end FurtherTheory.FourthInvariant

end
