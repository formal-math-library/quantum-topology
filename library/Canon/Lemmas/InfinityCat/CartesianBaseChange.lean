import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder

/-!
# Cartesian edges and base change along coCartesian edges

Naturally equivalent diagrams in the total space of an inner fibration over a quasicategory have
the same Cartesian and the same coCartesian edges.  For a coCartesian fibration this gives two
reductions for a statement of the kind “if two edges of a diagram are coCartesian and a third is
Cartesian then so is a fourth”: it only depends on the diagram of the base up to natural
equivalence, and for squares it only has to be checked on one lift of each Cartesian edge.

## Main results

* `InfinityCat.IsCartesianEdge.of_areNaturallyEquivalent`,
  `InfinityCat.IsCoCartesianEdge.of_areNaturallyEquivalent`: invariance of the two classes.
* `InfinityCat.IsCoCartesianFibration.exists_areNaturallyEquivalent_lift`: natural equivalences
  of the base lift.
* `InfinityCat.IsCoCartesianFibration.isCartesianEdge_of_base`: the reduction in the base.
* `InfinityCat.IsCoCartesianFibration.isCartesianEdge_app_end`,
  `InfinityCat.IsCoCartesianFibration.isCartesianEdge_of_square`: the reduction to one lift.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- The start of a homotopy with Cartesian components carries an edge to a Cartesian edge if
the end does. -/
theorem isCartesianEdge_app_start (hq : InnerFibration q) (h : K ⊗ Δ[1] ⟶ X) (e : K _⦋1⦌)
    (he : SSet.IsCartesianEdge q ((ι₁ ≫ h).app _ e))
    (hh : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) :
    SSet.IsCartesianEdge q ((ι₀ ≫ h).app _ e) := by
  let i : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  have hcomp : ∀ k : K _⦋0⦌,
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) = h.app _ (K.σ 0 k, i) := fun k => by
    refine congrArg (h.app _) (Prod.ext ?_ rfl)
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)
  let t₁ : X _⦋2⦌ := h.app _ (K.σ 1 e, (Δ[1] : SSet.{u}).σ 0 i)
  let t₂ : X _⦋2⦌ := h.app _ (K.σ 0 e, (Δ[1] : SSet.{u}).σ 1 i)
  have hδ : ∀ (j : Fin 3) (a : K _⦋2⦌) (b : (Δ[1] : SSet.{u}) _⦋2⦌),
      X.δ j (h.app _ (a, b)) = h.app _ (K.δ j a, (Δ[1] : SSet.{u}).δ j b) := fun j a b =>
    (δ_naturality_apply h j ((a, b) : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌)).symm
  have d₂ : SSet.IsCartesianEdge q (X.δ 1 t₂) := by
    refine IsCartesianEdge.long_of_triangle hq t₂ ?_ ?_
    · refine cast (congrArg (SSet.IsCartesianEdge q) (Eq.symm ((hδ 0 _ _).trans ?_))) he
      refine congrArg (h.app _) (Prod.ext ?_ ?_)
      · exact δ_comp_σ_self_apply (0 : Fin 2) e
      · apply SSet.stdSimplex.ext
        intro l
        fin_cases l <;> rfl
    · refine cast (congrArg (SSet.IsCartesianEdge q)
        (Eq.symm ((hδ 2 _ _).trans ?_))) (hh (K.δ 1 e))
      rw [hcomp]
      refine congrArg (h.app _) (Prod.ext ?_ ?_)
      · exact δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) e
      · exact δ_comp_σ_succ_apply (1 : Fin 2) i
  have hsame : X.δ 1 t₂ = X.δ 1 t₁ := by
    rw [hδ, hδ]
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact (δ_comp_σ_succ_apply (0 : Fin 2) e).trans (δ_comp_σ_self_apply (1 : Fin 2) e).symm
    · exact (δ_comp_σ_self_apply (1 : Fin 2) i).trans (δ_comp_σ_succ_apply (0 : Fin 2) i).symm
  have key := IsCartesianEdge.first_of_triangle hq t₁ ?_ (hsame ▸ d₂)
  · refine cast (congrArg (SSet.IsCartesianEdge q) ((hδ 2 _ _).trans ?_)) key
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact δ_comp_σ_succ_apply (1 : Fin 2) e
    · apply SSet.stdSimplex.ext
      intro l
      fin_cases l <;> rfl
  · refine cast (congrArg (SSet.IsCartesianEdge q)
      (Eq.symm ((hδ 0 _ _).trans ?_))) (hh (K.δ 0 e))
    rw [hcomp]
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_le K (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) e
    · exact δ_comp_σ_self_apply (0 : Fin 2) i

/-- Naturally equivalent maps have the same Cartesian edges. -/
theorem IsCartesianEdge.of_areNaturallyEquivalent (hq : InnerFibration q) {f g : K ⟶ X}
    (hfg : AreNaturallyEquivalent f g) {e : K _⦋1⦌}
    (he : SSet.IsCartesianEdge q (f.app _ e)) : SSet.IsCartesianEdge q (g.app _ e) := by
  have := hq
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨h, rfl, rfl, hh⟩ := hfg.symm
  exact isCartesianEdge_app_start hq h e he
    fun k => isCartesianEdge_of_isInvertibleEdge hq _ (hh k)

/-- Naturally equivalent maps have the same coCartesian edges. -/
theorem IsCoCartesianEdge.of_areNaturallyEquivalent (hq : InnerFibration q) {f g : K ⟶ X}
    (hfg : AreNaturallyEquivalent f g) {e : K _⦋1⦌}
    (he : IsCoCartesianEdge q (f.app _ e)) : IsCoCartesianEdge q (g.app _ e) := by
  have := hq
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨h, rfl, rfl, hh⟩ := hfg
  exact isCoCartesianEdge_app_end hq h e he
    fun k => isCoCartesianEdge_of_isInvertibleEdge hq _ ((isInvertibleEdge_iff_edge _).1 (hh k))

/-- A natural equivalence of the base out of the image of a map lifts. -/
theorem IsCoCartesianFibration.exists_areNaturallyEquivalent_lift (hq : IsCoCartesianFibration q)
    (z : K ⟶ X) {s : K ⟶ S} (hs : AreNaturallyEquivalent (z ≫ q) s) :
    ∃ z' : K ⟶ X, z' ≫ q = s ∧ AreNaturallyEquivalent z z' := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨H, H₀, H₁, hH⟩ := hs
  obtain ⟨G, hG, hG₀, hco⟩ := hq.exists_coCartesian_homotopy z H H₀
  refine ⟨ι₁ ≫ G, by rw [Category.assoc, hG, H₁], G, hG₀, rfl, fun k => ?_⟩
  refine (isInvertibleEdge_iff_edge _).2 ((hco k).isInvertibleEdge_of_base hq.1 (Edge.mk' _) ?_)
  refine cast (congrArg S.IsInvertibleEdge ?_) ((isInvertibleEdge_iff_edge _).1 (hH k))
  change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) =
    q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G))
  rw [← hG, ← SSet.yonedaEquiv_comp, Category.assoc]

/-- For four edges of the shape, “if the first two are coCartesian and the third is Cartesian
then so is the fourth” holds over a diagram of the base as soon as it holds over a naturally
equivalent one. -/
theorem IsCoCartesianFibration.isCartesianEdge_of_base (hq : IsCoCartesianFibration q)
    {z : K ⟶ X} {s : K ⟶ S} (hs : AreNaturallyEquivalent (z ≫ q) s) {a b c d : K _⦋1⦌}
    (H : ∀ z' : K ⟶ X, z' ≫ q = s → IsCoCartesianEdge q (z'.app _ a) →
      IsCoCartesianEdge q (z'.app _ b) → SSet.IsCartesianEdge q (z'.app _ c) →
      SSet.IsCartesianEdge q (z'.app _ d))
    (ha : IsCoCartesianEdge q (z.app _ a)) (hb : IsCoCartesianEdge q (z.app _ b))
    (hc : SSet.IsCartesianEdge q (z.app _ c)) : SSet.IsCartesianEdge q (z.app _ d) := by
  obtain ⟨z', hz', he⟩ := hq.exists_areNaturallyEquivalent_lift z hs
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  exact IsCartesianEdge.of_areNaturallyEquivalent hq.1 he.symm
    (H z' hz' (IsCoCartesianEdge.of_areNaturallyEquivalent hq.1 he ha)
      (IsCoCartesianEdge.of_areNaturallyEquivalent hq.1 he hb)
      (IsCartesianEdge.of_areNaturallyEquivalent hq.1 he hc))

/-- The ends of two homotopies with coCartesian components over one homotopy of the base, with
one start, have the same Cartesian edges. -/
theorem IsCoCartesianFibration.isCartesianEdge_app_end (hq : IsCoCartesianFibration q)
    {h h' : K ⊗ Δ[1] ⟶ X} (hhq : h' ≫ q = h ≫ q) (h₀ : ι₀ ≫ h' = ι₀ ≫ h)
    (hh : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (hh' : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h')))
    {e : K _⦋1⦌} (he : SSet.IsCartesianEdge q ((ι₁ ≫ h).app _ e)) :
    SSet.IsCartesianEdge q ((ι₁ ≫ h').app _ e) := by
  obtain ⟨c, c₀, c₁, -, hc⟩ := hq.exists_invertible_between_ends h h' hhq h₀ hh hh'
  exact IsCartesianEdge.of_areNaturallyEquivalent hq.1 ⟨c, c₀, c₁, hc⟩ he

/-- Two squares over one square, with coCartesian sides out of one edge, have Cartesian fourth
sides together. -/
theorem IsCoCartesianFibration.isCartesianEdge_of_square (hq : IsCoCartesianFibration q)
    {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hz : z' ≫ q = z ≫ q)
    (htop : z'.app _ (unitSquareEdge 0 0 0 1).edge = z.app _ (unitSquareEdge 0 0 0 1).edge)
    (h₀ : IsCoCartesianEdge q (z.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁ : IsCoCartesianEdge q (z.app _ (unitSquareEdge 0 1 1 1).edge))
    (h₀' : IsCoCartesianEdge q (z'.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁' : IsCoCartesianEdge q (z'.app _ (unitSquareEdge 0 1 1 1).edge))
    (he : SSet.IsCartesianEdge q (z.app _ (unitSquareEdge 1 0 1 1).edge)) :
    SSet.IsCartesianEdge q (z'.app _ (unitSquareEdge 1 0 1 1).edge) := by
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have side : ∀ (w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (j : Fin 2),
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫
        squareTransposition ≫ w) = w.app _ (unitSquareEdge 0 j 1 j (Fin.zero_le _) le_rfl).edge := fun w j => by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine congrArg (w.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases j <;> fin_cases l <;> rfl
  have end₁ : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      (ι₁ ≫ squareTransposition ≫ w).app _ e = w.app _ (unitSquareEdge 1 0 1 1).edge := fun w => by
    refine congrArg (w.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl
  have end₀ : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      SSet.yonedaEquiv (ι₀ ≫ squareTransposition ≫ w) =
        w.app _ (unitSquareEdge 0 0 0 1).edge := fun w => by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine congrArg (w.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl
  rw [← end₁]
  refine hq.isCartesianEdge_app_end (h := squareTransposition ≫ z)
    (h' := squareTransposition ≫ z') (by rw [Category.assoc, Category.assoc, hz])
    (SSet.yonedaEquiv.injective ((end₀ z').trans (htop.trans (end₀ z).symm))) ?_ ?_
    ((end₁ z).symm ▸ he) <;>
  · intro j
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    rw [side]
    match j with
    | 0 => assumption
    | 1 => assumption

end InfinityCat
