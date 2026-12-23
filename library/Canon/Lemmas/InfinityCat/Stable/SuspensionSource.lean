import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.Lemmas.InfinityCat.Stable.CofibreExistence
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.FullPart
import Canon.Lemmas.InfinityCat.Stable.ConeConverse
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# The first corner of a suspension square

In a quasicategory with a zero object and colimits of spans, evaluation of suspension squares at
their first corner is a trivial fibration, so an equivalence.  A family of spans with zero ends
extends over any extension of its first corners, zero objects being final, and a family of
pushout squares extends over any extension of its spans.

## Main results

* `InfinityCat.hasLiftingProperty_suspensionFirstCorner`
* `InfinityCat.isEquivalence_suspensionFirstCorner`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {T : SSet.{u}}

/-- The first corner, as a simplicial subset of the span. -/
def spanFirstCorner : (squareSpan.{u} : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x.1.1 l = 0 ∧ stdSimplex.asOrderHom x.1.2 l = 0}
  map φ _ hx := fun l => hx (φ.unop.toOrderHom l)

/-- The span over the first corner is constant there. -/
theorem spanFirstCorner_ι_comp :
    spanFirstCorner.{u}.ι ≫ squareSpan.ι = SSet.const (unitSquareVertex 0 0) := by
  ext d x
  · exact SSet.stdSimplex.ext _ _ fun l => (x.2 l).1
  · exact SSet.stdSimplex.ext _ _ fun l => (x.2 l).2

/-- A family of diagrams on the square, read on the first corner of the span. -/
theorem uncurry_firstCorner {Q : SSet.{u}} (g : Q ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj T) :
    spanFirstCorner.ι ▷ Q ≫ squareSpan.ι ▷ Q ≫ MonoidalClosed.uncurry g =
      snd _ _ ≫ g ≫ evalAt T (unitSquareVertex 0 0) := by
  rw [comp_evalAt, ← comp_whiskerRight_assoc, spanFirstCorner_ι_comp, ← Category.assoc (snd _ _)]
  congr 1

/-- A vertex of the span outside the first corner is one of the two other corners. -/
theorem eq_of_notMem_spanFirstCorner {v : (squareSpan.{u} : SSet.{u}) _⦋0⦌}
    (hv : v ∉ spanFirstCorner.obj (op ⦋0⦌)) :
    v.1 = unitSquareVertex 1 0 ∨ v.1 = unitSquareVertex 0 1 := by
  obtain ⟨⟨a, b⟩, hab⟩ := v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  fin_cases i <;> fin_cases j
  · exact absurd (fun l => ⟨rfl, rfl⟩) hv
  · exact Or.inr rfl
  · exact Or.inl rfl
  · rcases hab with h | h <;> exact absurd (h 0) (show (1 : Fin 2) ≠ 0 by decide)

variable [Quasicategory T]

/-- Families of suspension squares extend over every extension of their first corners. -/
theorem isInitialOver_suspensionFirstCorner (x : (suspensionDiagrams T : SSet.{u}) _⦋0⦌) :
    IsInitialOver ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 0 0)) x := by
  intro n σ t w _
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let σ' := σ ≫ (suspensionDiagrams T).ι
  have hmem : ∀ y : (D : SSet.{u}) _⦋0⦌, σ'.app _ y ∈
      {F | IsCoexactTriangle T F ∧ IsZeroVertex T (squareCorner T F 1 0)} := fun y =>
    (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ y).2
  let S' := spanFirstCorner.{u}
  obtain ⟨f₀, h₀₁, h₀₂⟩ := exists_uncurried_pair (S := S') D
    (σ' ≫ (MonoidalClosed.pre squareSpan.ι).app T)
    (MonoidalClosed.curry (snd (S' : SSet.{u}) Δ[n + 1] ≫ t)) (by
      refine MonoidalClosed.uncurry_injective ?_
      rw [uncurry_comp_pre, uncurry_comp_pre, uncurry_firstCorner,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        whiskerLeft_snd_assoc, ← w, Category.assoc])
  have hD : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ D.obj (op ⦋0⦌) :=
    fun v => by simp [D, boundary_obj_eq_univ]
  obtain ⟨F, hF, -⟩ := SSet.EdgeExtension.exists_lift_of_boundaries
    (stdSimplex.isTerminalObj₀.from T) (A := S'.unionProd D)
    (fun v => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hD _)))
    f₀ (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun m b _ hb a _ ha => by
      obtain ⟨-, hbS⟩ := not_or.1 fun e => hb ((Subcomplex.mem_unionProd_iff S' D b).2 e)
      let e : ⦋0⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)
      let v : (squareSpan.{u} : SSet.{u}) _⦋0⦌ := (squareSpan.{u} : SSet.{u}).map e.op b.1
      let y : (D : SSet.{u}) _⦋0⦌ := ⟨(Δ[n + 1] : SSet.{u}).map e.op b.2, hD _⟩
      have hv : v ∉ S'.obj (op ⦋0⦌) := fun h => hbS fun l =>
        ⟨le_antisymm (((stdSimplex.asOrderHom b.1.1.1).monotone (Fin.le_last l)).trans (h 0).1.le)
          (Fin.zero_le _),
        le_antisymm (((stdSimplex.asOrderHom b.1.1.2).monotone (Fin.le_last l)).trans (h 0).2.le)
          (Fin.zero_le _)⟩
      have hval : a.app _ (boundaryVertex m (Fin.last _)) =
          (homOfVertex (σ'.app _ y)).app _ v.1 := by
        refine (ha _).trans ((congrArg (fun φ => φ.app _ ((v, y) :
          ((squareSpan : SSet.{u}) ⊗ (D : SSet.{u})) _⦋0⦌)) h₀₁).trans ?_)
        rw [uncurry_comp_pre, homOfVertex_app_eq]
        exact congrArg (fun z => (MonoidalClosed.uncurry σ').app _ z)
          (Prod.ext rfl (SSet.const_app_vertex y v.1).symm)
      have hz : IsZeroVertex T (a.app _ (boundaryVertex m (Fin.last _))) := by
        rw [hval]
        rcases eq_of_notMem_spanFirstCorner hv with h | h <;> rw [h]
        · exact (hmem y).2
        · exact (hmem y).1.1
      obtain ⟨τ, hτ⟩ := (isStronglyFinal_iff_isHomTerminal _).2 hz.2 m a rfl
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨e₁, e₂⟩ := lift_of_uncurried_extension h₀₁ h₀₂ hF
  obtain ⟨f, h₁, h₂⟩ := exists_uncurried_pair (S := squareSpan) D σ' (MonoidalClosed.curry F)
    e₁.symm
  obtain ⟨G, hG⟩ := isInitialExtension_iff_unionProd.1
    ((isPushoutSquare_iff_isInitialExtension _).1 (hmem (boundaryVertex n 0)).1.2) n f
    ((homVertexEquiv_symm_app_of_unionProd h₁ _).trans rfl)
  obtain ⟨g₁, g₂⟩ := lift_of_uncurried_extension h₁ h₂ hG
  have hrange : Subcomplex.range (MonoidalClosed.curry G) ≤ suspensionDiagrams T :=
    range_le_fullSubcomplex (P := {F | IsCoexactTriangle T F ∧
        IsZeroVertex T (squareCorner T F 1 0)}) (MonoidalClosed.curry G) fun v => by
      have h := congrArg (fun φ => φ.app _ ⟨v, hD v⟩) g₁
      exact h.symm ▸ hmem ⟨v, hD v⟩
  refine ⟨Subcomplex.lift _ hrange, ?_, ?_⟩
  · rw [← cancel_mono (suspensionDiagrams T).ι, Category.assoc, Subcomplex.lift_ι, g₁]
  · rw [Subcomplex.lift_ι_assoc]
    have hf := congrArg MonoidalClosed.uncurry
      ((congrArg (· ≫ (MonoidalClosed.pre S'.ι).app T) g₂).trans e₂)
    rw [uncurry_comp_pre, uncurry_comp_pre, uncurry_firstCorner,
      MonoidalClosed.uncurry_curry] at hf
    let p : (S' : SSet.{u}) _⦋0⦌ :=
      ⟨⟨unitSquareVertex 0 0, Or.inl fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
    have := congrArg (lift (SSet.const p) (𝟙 Δ[n + 1]) ≫ ·) hf
    exact this

/-- Every vertex is the first corner of a suspension square. -/
theorem exists_suspensionSquare (hz : ∃ z, IsZeroVertex T z)
    (hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) T) (c : T _⦋0⦌) :
    ∃ x : (suspensionDiagrams T : SSet.{u}) _⦋0⦌,
      ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 0 0)).app _ x = c := by
  obtain ⟨v, hv⟩ := id hz
  obtain ⟨g⟩ := ((isStronglyFinal_iff_isHomTerminal v).2 hv.2).nonempty_edge c
  obtain ⟨y'', y, f'', g', f, h, τ₁, τ₂, hy, hpo⟩ :=
    exists_cofiber_of_hasColimitsOfShape hp hz g
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hy', hiff⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  have hg : z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge := by
    rw [← τ₂.d₂, ← h₂]
    exact ((unitSquareTriangle 1 0).map z).d₂.symm
  have hc : z.app _ (unitSquareVertex 0 0) = c :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (T.δ 1) hg).trans g.src_eq)
  have hx : z.app _ (unitSquareVertex 1 0) = v :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (T.δ 0) hg).trans g.tgt_eq)
  have e : homOfVertex (homVertexEquiv _ T z) = z := (homVertexEquiv _ T).symm_apply_apply z
  refine ⟨⟨homVertexEquiv _ T z, (vertex_mem_fullSubcomplex_iff
    (P := {F | IsCoexactTriangle T F ∧ IsZeroVertex T (squareCorner T F 1 0)}) _).2
    ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · rw [squareCorner, e]
    exact hy'.symm ▸ hy
  · rw [e]
    exact hiff.2 hpo
  · rw [squareCorner, e]
    exact hx.symm ▸ hv
  · exact (evalAt_app_diagramVertex z _).trans hc

/-- **Evaluation of suspension squares at the first corner is a trivial fibration.** -/
theorem hasLiftingProperty_suspensionFirstCorner (hz : ∃ z, IsZeroVertex T z)
    (hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) T) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 0 0)) :=
  hasLiftingProperty_boundary_of_isInitialOver isInitialOver_suspensionFirstCorner
    (exists_suspensionSquare hz hp) n

/-- **Evaluation of suspension squares at the first corner is an equivalence.** -/
theorem isEquivalence_suspensionFirstCorner (hz : ∃ z, IsZeroVertex T z)
    (hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) T) :
    IsEquivalence ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 0 0)) :=
  have : Quasicategory (suspensionDiagrams T : SSet.{u}) :=
    quasicategory_fullSubcomplex {F | IsCoexactTriangle T F ∧ IsZeroVertex T (squareCorner T F 1 0)}
  isEquivalence_of_trivialFibration _ (hasLiftingProperty_suspensionFirstCorner hz hp)

end InfinityCat
