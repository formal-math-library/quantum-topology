/-
Colimits of the bar construction of a pair of bimodules of truth values.
-/
import Canon.Lemmas.InfinityCat.TruthValuesBar

/-!
# Colimits of the bar construction of a pair of bimodules of truth values

In a pullback of the symmetric monoidal infinity-category of truth values along the nerve of the
cut functor on the opposite of `Δ`, a monotone predicate on the boxes of `[2]` gives an algebra
over the cellular objects over `[2]`: a pair of bimodules over a common algebra.  We describe
the colimits of the active pushforwards of its two-sided bar construction: a vertex of the
underlying infinity-category is such a colimit exactly when its truth value is the disjunction
of the two bimodules.  We also record what is lost when one of the conditions is dropped: every
vertex implied by the two bimodules is the vertex of a cocone, and a homotopy that is not
coCartesian reaches every true vertex.

## Main results

* `InfinityCat.IsThin.exists_cocone`: cocones in a thin simplicial set.
* `InfinityCat.PropFam.exists_colimit_bar_boxAlg_iff`: the colimits of the bar construction.
* `InfinityCat.PropFam.exists_cocone_bar_boxAlg`: the cocones under the bar construction.
* `InfinityCat.PropFam.exists_homotopy_pullMap`,
  `InfinityCat.PropFam.exists_homotopy_colimit_bar_boxAlg`: homotopies out of the bar
  construction that are not coCartesian.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- In a thin simplicial set whose vertices take all truth values, a diagram `D` has a cocone
with vertex `x` as soon as the value of every vertex of the diagram implies the value of
`x`. -/
theorem IsThin.exists_cocone {K Q : SSet.{u}} {val : Q _⦋0⦌ → Prop}
    (hQ : IsThin Q val fun _ => True) (D : K ⟶ Q) (x : Q _⦋0⦌)
    (hx : ∀ k : K _⦋0⦌, val (D.app _ k) → val x) :
    ∃ h : K ⊗ Δ[1] ⟶ Q, ι₀ ≫ h = D ∧ ι₁ ≫ h = const x := by
  obtain ⟨h, hh⟩ := hQ.2.2.2 (K ⊗ Δ[1])
    (fun v => (stdSimplex.obj₀Equiv v.2 = 0 ∧ val (D.app _ v.1)) ∨
      (stdSimplex.obj₀Equiv v.2 = 1 ∧ val x)) (fun _ => trivial) (by
      intro E
      have hle := stdSimplex_δ_one_le_δ_zero E.2
      have key : ∀ a b : Fin 2, a ≤ b →
          (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by decide
      rintro (⟨ha, hv⟩ | ⟨ha, hv⟩)
      · rcases key _ _ hle with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨ha', -⟩
        · refine Or.inl ⟨hb, ?_⟩
          have := hQ.2.1 (D.app _ E.1)
          rw [← δ_naturality_apply, ← δ_naturality_apply] at this
          exact this hv
        · exact Or.inr ⟨hb, hx _ hv⟩
        · exact absurd (ha.symm.trans ha') (by decide)
      · rcases key _ _ hle with ⟨ha', -⟩ | ⟨ha', -⟩ | ⟨-, hb⟩
        · exact absurd (ha.symm.trans ha') (by decide)
        · exact absurd (ha.symm.trans ha') (by decide)
        · exact Or.inr ⟨hb, hv⟩)
  refine ⟨h, ?_, ?_⟩
  · refine hQ.2.2.1 _ _ _ fun v => (hh _).trans ?_
    constructor
    · rintro (⟨-, hv⟩ | ⟨h', -⟩)
      · exact hv
      · have h'' : (0 : Fin 2) = 1 :=
          (rfl : stdSimplex.obj₀Equiv (ι₀.app (op ⦋0⦌) v).2 = 0).symm.trans h'
        exact absurd h'' (by decide)
    · exact fun hv => Or.inl ⟨rfl, hv⟩
  · refine hQ.2.2.1 _ _ _ fun v => (hh _).trans ?_
    rw [const_app_vertex]
    constructor
    · rintro (⟨h', -⟩ | ⟨-, hv⟩)
      · have h'' : (1 : Fin 2) = 0 :=
          (rfl : stdSimplex.obj₀Equiv (ι₁.app (op ⦋0⦌) v).2 = 1).symm.trans h'
        exact absurd h'' (by decide)
      · exact hv
    · exact fun hv => Or.inr ⟨rfl, hv⟩

namespace PropFam

section Homotopy

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n)) {J : Type u} [Category.{0} J]

/-- A homotopy out of a map given by families of propositions over a functor `W`, along a cocone
from `W` to the corolla, to the constant map at the vertex of a truth value `Q` that is implied
by all members of the families.  Its edges need not be coCartesian: `Q` may be stronger than
the disjunction of the members of a family. -/
theorem exists_homotopy_pullMap (W : J ⥤ (DeltaN.{u} n)ᵒᵖ)
    (fam : ∀ j, Fin ((DeltaN.cut.{u} n).obj (W.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'),
      (DeltaN.cut.{u} n).map (W.map f) a = some a' → fam j a → fam j' a')
    (γ : W ⟶ (Functor.const J).obj (op (DeltaN.corolla.{u} n)))
    (Q : Prop) (hQ : ∀ j a, fam j a → Q) :
    ∃ G : nerve J ⊗ Δ[1] ⟶ C,
      ι₀ ≫ G = pullMap (Φ := DeltaN.cut n) sq W fam hfam ∧
        ι₁ ≫ G =
          const (pullVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla n)) fun _ => Q) := by
  let F₀ : J ⥤ Pair (DeltaN.cut.{u} n) := Pair.lift W fam hfam
  let F₁ : J ⥤ Pair (DeltaN.cut.{u} n) :=
    Pair.lift ((Functor.const J).obj (op (DeltaN.corolla.{u} n))) (fun _ _ => Q)
      fun _ _ _ _ h => h
  let θ : F₀ ⟶ F₁ :=
    { app := fun j => ⟨γ.app j, fun a _ _ h => hQ j a h⟩
      naturality := fun j j' f => Subtype.ext (γ.naturality f) }
  refine ⟨nerveHomotopy θ ≫ pairMap (Φ := DeltaN.cut n) sq, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq)
      (ι₀_nerveHomotopy θ)).trans (nerveMap_lift_comp_pairMap (Φ := DeltaN.cut n) sq W _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq)
      (ι₁_nerveHomotopy θ)).trans ((nerveMap_lift_comp_pairMap (Φ := DeltaN.cut n) sq _ _ _).trans
        (pullMap_const_corolla sq Q)))

end Homotopy

section Bar

variable {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} 1}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} 1))
  {Pval : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two) → Prop}
  (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')

/-- **The tensor product of two truth values over a third.**  For the pair of bimodules given
by a monotone predicate on the boxes of `[2]`, a vertex `x` of the underlying infinity-category
is the vertex of a colimit cocone under an active pushforward of the two-sided bar construction
exactly when its truth value is the disjunction of the values of the predicate at the two
cells of `[2]`, the two bimodules. -/
theorem exists_colimit_bar_boxAlg_iff (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    (∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C)
      (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})),
      IsActivePushforward p G ∧
        ι₀ ≫ G = NDelta.bar ≫ nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
          boxAlg sq DeltaN.two Pval hmono ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧ ι₀ ≫ h = d ∧ IsColimitCocone h x) ↔
      (fibreVal t (op (DeltaN.corolla 1)) x ↔
        Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 0) ∨
          Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 1)) := by
  constructor
  · rintro ⟨d, G, h, hG, hG₀, hG₁, hh, hcol⟩
    exact fibreVal_iff_of_isColimitCocone sq
      (fun k => fibreVal_iff_of_bar_boxAlg sq hmono hG hG₀ hG₁ k) hh hcol
  · intro hx
    obtain ⟨d, G, -, hG, hG₀, hG₁⟩ := exists_bar_boxAlg sq hmono
    have hthin : IsThin (deltaUnderlying 1 p : SSet.{u}) (fibreVal t (op (DeltaN.corolla 1)))
        fun _ => True :=
      isThin_fibre (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) (DeltaN.numCells_corolla.{u} 1)
    obtain ⟨h, hh, hcol⟩ := (hthin.exists_isColimitCocone_iff d x).2 (hx.trans
      ⟨fun hP => ⟨NDelta.corolla 1, (fibreVal_iff_of_bar_boxAlg sq hmono hG hG₀ hG₁ _).2 hP⟩,
        fun ⟨k, hk⟩ => (fibreVal_iff_of_bar_boxAlg sq hmono hG hG₀ hG₁ k).1 hk⟩)
    exact ⟨d, G, h, hG, hG₀, hG₁, hh, hcol⟩

/-- For the pair of bimodules given by a monotone predicate on the boxes of `[2]`, every vertex
of the underlying infinity-category whose truth value is implied by the two bimodules is the
vertex of a cocone under an active pushforward of the two-sided bar construction.  Such a
cocone need not be a colimit cocone. -/
theorem exists_cocone_bar_boxAlg (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (hx : Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 0) ∨
      Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 1) → fibreVal t (op (DeltaN.corolla 1)) x) :
    ∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C)
      (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})),
      IsActivePushforward p G ∧
        ι₀ ≫ G = NDelta.bar ≫ nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
          boxAlg sq DeltaN.two Pval hmono ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧ ι₀ ≫ h = d ∧ ι₁ ≫ h = const x := by
  obtain ⟨d, G, -, hG, hG₀, hG₁⟩ := exists_bar_boxAlg sq hmono
  have hthin : IsThin (deltaUnderlying 1 p : SSet.{u}) (fibreVal t (op (DeltaN.corolla 1)))
      fun _ => True :=
    isThin_fibre (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) (DeltaN.numCells_corolla.{u} 1)
  obtain ⟨h, hh, hcone⟩ := hthin.exists_cocone d x fun k hk =>
    hx ((fibreVal_iff_of_bar_boxAlg sq hmono hG hG₀ hG₁ k).1 hk)
  exact ⟨d, G, h, hG, hG₀, hG₁, hh, hcone⟩

/-- For the pair of bimodules given by a monotone predicate on the boxes of `[2]`, every true
vertex `x` of the underlying infinity-category is the vertex of a colimit cocone under a
simplicial object that is reached from the two-sided bar construction by a homotopy: without
the condition that the edges of the homotopy be coCartesian, the homotopy may end at the
constant simplicial object at a true vertex, whatever the two bimodules are. -/
theorem exists_homotopy_colimit_bar_boxAlg (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (hx : fibreVal t (op (DeltaN.corolla 1)) x) :
    ∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C)
      (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})),
      ι₀ ≫ G = NDelta.bar ≫ nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
          boxAlg sq DeltaN.two Pval hmono ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧ ι₀ ≫ h = d ∧ IsColimitCocone h x := by
  have h₀ : ((DeltaN.cut.{u} 1).obj (op (DeltaN.corolla 1))).card = 1 :=
    DeltaN.numCells_corolla.{u} 1
  obtain ⟨G, hG₀, hG₁⟩ := exists_homotopy_pullMap sq
    ((DeltaN.bar.{u}.op ⋙ (DeltaN.cellular.{u} DeltaN.two).ι.op) ⋙
      (Over.forget (DeltaN.of.{u} DeltaN.two)).op)
    (fun j => boxFam DeltaN.two Pval
      ((DeltaN.bar.{u}.op ⋙ (DeltaN.cellular.{u} DeltaN.two).ι.op).obj j))
    (fun f a a' h => boxFam_mono hmono
      ((DeltaN.bar.{u}.op ⋙ (DeltaN.cellular.{u} DeltaN.two).ι.op).map f) a a' h)
    barEnds.{u} True (fun _ _ _ => trivial)
  have hthin : IsThin (deltaUnderlying 1 p : SSet.{u}) (fibreVal t (op (DeltaN.corolla 1)))
      fun _ => True :=
    isThin_fibre (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) (DeltaN.numCells_corolla.{u} 1)
  have hv : fibreVal t (op (DeltaN.corolla 1))
      (fibreVertex (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) fun _ => True) :=
    (fibreVal_fibreVertex (Φ := DeltaN.cut 1) sq _ _).2
      ⟨⟨0, by rw [h₀]; exact Nat.one_pos⟩, trivial⟩
  obtain ⟨h, hh, hcol⟩ := (hthin.exists_isColimitCocone_iff
    (const (fibreVertex (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) fun _ => True)) x).2
    ⟨fun _ => ⟨NDelta.corolla 1, (iff_of_eq (congrArg (fibreVal t (op (DeltaN.corolla 1)))
      (const_app_vertex _ (NDelta.corolla 1)))).2 hv⟩, fun _ => hx⟩
  refine ⟨const (fibreVertex (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) fun _ => True), G, h,
    ?_, ?_, hh, hcol⟩
  · exact (hG₀.trans (nerveMap_comp_pullMap (Φ := DeltaN.cut 1) sq
      (DeltaN.bar.{u}.op ⋙ (DeltaN.cellular.{u} DeltaN.two).ι.op) _ _ _).symm).trans
      (Category.assoc (nerveMap DeltaN.bar.{u}.op)
        (nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op) (boxAlg sq DeltaN.two Pval hmono))
  · exact hG₁.trans (const_comp (fibreVertex (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1))
      fun _ => True) (deltaUnderlying 1 p).ι).symm

end Bar

end PropFam

end InfinityCat
