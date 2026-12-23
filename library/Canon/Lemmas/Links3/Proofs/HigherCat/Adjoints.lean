/-
Adjoints up to paths and adjoints up to invertible cells agree in (∞, n)-categories.
-/
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.HigherCat.InftyCategory
import Canon.Lemmas.HigherCat.TwoFold.EquivalentObjects

/-!
# Adjoint morphisms in the proofs and officially

Officially an n-uple simplicial space admits adjoints for `j`-morphisms when every `j`-morphism is
isomorphic to the left adjoint of an adjunction and to the right adjoint of another.  The proofs
ask for adjunctions with the given `j`-morphism up to a path.  In an `(∞, n)`-category invertible
morphisms come from paths, so the two conditions agree.

## Main results

* `Published3.Links.π₀_mk_src_eq_tgt`: in a complete Segal space isomorphic objects are joined by
  paths.
* `Published3.Links.admitsAdjointCells_iff`: the two conditions agree when the `(j + 1)`-morphisms
  form a complete Segal space.
* `Published3.Links.admitsAdjointCells_iff_of_isInftyNCategory`: they agree in `(∞, n)`-categories.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published3.Links

/-- In a complete Segal space the ends of an invertible arrow of the homotopy category lie in one
path component. -/
theorem π₀_mk_src_eq_tgt {Y : SimplicialObject SSet.{u}} (h : IsCompleteSegalSpace Y)
    {a : HoArrow Y} (ha : a.IsIso) : SSet.π₀.mk a.src = SSet.π₀.mk a.tgt := by
  obtain ⟨⟨b, x, y, z, a₁, b₁, c₁, ⟨t, h₁, h₂, h₃⟩, ea, eb, ec⟩,
    b', x', y', z', b₁', a₁', c₁', ⟨t', h₁', h₂', h₃'⟩, eb', ea', ec'⟩ := ha
  -- the class of the underlying point of `Y₁`
  let κ : HoArrow Y → SSet.π₀ (Y _⦋1⦌) := fun u => SSet.mapπ₀ (hoPullback.fst _ _) u.2.2
  have hκ (p : (Y _⦋0⦌) _⦋0⦌) : κ (HoArrow.id p) = SSet.π₀.mk ((Y.σ 0).app (op ⦋0⦌) p) :=
    mapSpace.mapπ₀_fst_point _ (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _)
  let T := (hoPullback.fst _ _).app (op ⦋0⦌) t
  let T' := (hoPullback.fst _ _).app (op ⦋0⦌) t'
  have k₁ : κ a = SSet.π₀.mk ((Y.δ 2).app (op ⦋0⦌) T) := by
    have e : compSpace.first Y x y z ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Y.δ 2 :=
      hoPullback.map_fst _ _ _ _ _
    rw [ea, ← h₁]
    exact congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) t)) e
  have k₂ : κ a = SSet.π₀.mk ((Y.δ 0).app (op ⦋0⦌) T') := by
    have e : compSpace.second Y x' y' z' ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Y.δ 0 :=
      hoPullback.map_fst _ _ _ _ _
    rw [ea', ← h₂']
    exact congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) t')) e
  have k₃ : κ (HoArrow.id a.src) = SSet.π₀.mk ((Y.δ 1).app (op ⦋0⦌) T) := by
    have e : compSpace.composite Y x y z ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Y.δ 1 :=
      hoPullback.map_fst _ _ _ _ _
    rw [ec, ← h₃]
    exact congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) t)) e
  have k₄ : κ (HoArrow.id a.tgt) = SSet.π₀.mk ((Y.δ 1).app (op ⦋0⦌) T') := by
    have e : compSpace.composite Y x' y' z' ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Y.δ 1 :=
      hoPullback.map_fst _ _ _ _ _
    rw [ec', ← h₃']
    exact congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) t')) e
  have hi : IsInvertible Y ((Y.δ 2).app (op ⦋0⦌) T) := isInvertible_of_triangles h.1 T T'
    ((isInvertible_congr_of_π₀_mk_eq h.1.1 (k₃.symm.trans (hκ _))).2 (isInvertible_degenerate _ _))
    ((isInvertible_congr_of_π₀_mk_eq h.1.1 (k₄.symm.trans (hκ _))).2 (isInvertible_degenerate _ _))
    (k₁.symm.trans k₂)
  obtain ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, hφ⟩ := mapSpace.exists_eq_pathPoint Y
    (SSet.yonedaEquiv.symm ((compSpace.first Y x y z).app (op ⦋0⦌) t) : Δ[0] ⟶ mapSpace Y x y)
  have he : (Y.δ 2).app (op ⦋0⦌) T = e := by
    have e₁ : compSpace.first Y x y z ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Y.δ 2 :=
      hoPullback.map_fst _ _ _ _ _
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) t) e₁).symm.trans ?_
    change (hoPullback.fst _ _).app (op ⦋0⦌) ((compSpace.first Y x y z).app (op ⦋0⦌) t) = e
    rw [SSet.yonedaEquiv.symm_apply_eq.1 hφ]
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
  have hs : ∀ {w w' : (Y _⦋0⦌) _⦋0⦌} {r : Δ[1] ⟶ Y _⦋0⦌}, intervalVertex 0 ≫ r = SSet.const w →
      intervalVertex 1 ≫ r = SSet.const w' → SSet.π₀.mk w = SSet.π₀.mk w' := fun h h' =>
    (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const _)).symm.trans
      ((SSet.π₀.sound (edgeOfEndpoints _ h h')).trans
        (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const _)))
  rw [he] at hi
  rw [ea]
  exact (hs hp₀ hp₁).symm.trans ((π₀_mk_edgeSource_eq_edgeTarget h hi).trans (hs hq₀ hq₁))

/-- **Adjoints up to paths, as in the proofs, are adjoints up to invertible cells, as in the
official notion**, when all levels are Kan complexes and the `(j + 1)`-morphisms between the
`j`-morphisms form a complete Segal space. -/
theorem admitsAdjointCells_iff {N : ℕ} {j : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (hc : IsCompleteSegalSpace ((X.cells j) _⦋1⦌)) :
    Bridge.AdmitsAdjointCells (X.cells j) ↔ AdmitsAdjoints j X := by
  refine ⟨Bridge.AdmitsAdjointCells.admitsAdjoints hX, fun h f => ?_⟩
  obtain ⟨⟨l, ω, hω, -, e, he, hs, ht⟩, r, ω', hω', ⟨e', he', hs', ht'⟩, -⟩ := h f
  refine ⟨⟨ω', hω', ?_⟩, ω, hω, ?_⟩
  · rw [← ht', ← hs', π₀_mk_src_eq_tgt hc he']
  · rw [← ht, ← hs, π₀_mk_src_eq_tgt hc he]

/-- In an `(∞, n)`-category the `(j + 1)`-morphisms between `j`-morphisms form a complete Segal
space, for `j < n`. -/
theorem isCompleteSegalSpace_cells {N : ℕ} {j : ℕ} (hj : j < N)
    {X : NUpleSimplicialSpace.{u} N} (hX : IsInftyNCategory X) :
    IsCompleteSegalSpace ((X.cells j) _⦋1⦌) := by
  let i : Fin N := ⟨j, hj⟩
  have e : Prod.sectR ⦋1⦌ SimplexCategory ⋙ cellIndexFunctor j N =
      sliceFunctor i (zeroAfter i fun _ => ⦋1⦌) := by
    refine Functor.pi_ext _ _ fun k => ?_
    rw [Functor.assoc, cellIndexFunctor, sliceFunctor, Functor.pi'_eval, Functor.pi'_eval]
    rcases lt_trichotomy (k : ℕ) j with h | h | h
    · have h₁ : k ≠ i := fun h' => by simp [h', i] at h
      have h₂ : ¬ i < k := fun h' => by simp [i, Fin.lt_def] at h'; omega
      rw [if_neg h₁, zeroAfter, if_neg h₂]
      split_ifs <;> first | rfl | omega
    · obtain rfl : k = i := Fin.ext h
      simp [i]
      rfl
    · have h₁ : k ≠ i := fun h' => by simp [h', i] at h
      have h₂ : i < k := h
      rw [if_neg h₁, zeroAfter, if_pos h₂, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rfl
  have h := hX.2.2 i fun _ => ⦋1⦌
  rw [NUpleSimplicialSpace.slice, ← e] at h
  exact h

/-- **In an `(∞, n)`-category the proofs' condition on adjoints of `j`-morphisms is the official
one**, for `j < n`. -/
theorem admitsAdjointCells_iff_of_isInftyNCategory {N : ℕ} {j : ℕ} (hj : j < N)
    {X : NUpleSimplicialSpace.{u} N} (hX : IsInftyNCategory X) :
    Bridge.AdmitsAdjointCells (X.cells j) ↔ AdmitsAdjoints j X :=
  admitsAdjointCells_iff (fun k => hX.2.1 k.unop) (isCompleteSegalSpace_cells hj hX)

end Published3.Links
