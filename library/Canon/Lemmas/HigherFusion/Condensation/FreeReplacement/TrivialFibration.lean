import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Trivial fibrations detected on a base change

A Kan fibration over a Kan complex is a trivial fibration as soon as its base change along a map
that meets every path component of the base is one: a lifting problem against a boundary is
moved along a homotopy of its base simplex to one over the constant simplex at a point of the
image.

## Main results

* `HigherFusion.rlp_monomorphisms_of_baseChange`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat

universe u

namespace HigherFusion

variable {E B A T K : SSet.{u}}

/-- A lifting problem against a monomorphism `j`, seen as a property of its base map `σ`: all
problems over `σ` are solvable. -/
def SolvableOver (p : E ⟶ B) (j : A ⟶ K) (σ : K ⟶ B) : Prop :=
  ∀ a : A ⟶ E, a ≫ p = j ≫ σ → ∃ l : K ⟶ E, j ≫ l = a ∧ l ≫ p = σ

/-- Solvability of lifting problems against a monomorphism moves along homotopies of the base
map. -/
theorem SolvableOver.of_homotopy (p : E ⟶ B) [Fibration p] (j : A ⟶ K) [Mono j]
    (H : K ⊗ Δ[1] ⟶ B) (s t : Fin 2)
    (h : SolvableOver p j
      (lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm s)) ≫ H)) :
    SolvableOver p j (lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm t)) ≫ H) := by
  intro a ha
  let bot : (⊥ : A.Subcomplex).toSSet ⊗ Δ[1] ⟶ E :=
    fst _ _ ≫ SSet.Subcomplex.isInitialBot.to E
  obtain ⟨F, hF, -, hFa⟩ := exists_lift_cylinder_of_mono (⊥ : A.Subcomplex).ι (p := p)
    (j ▷ Δ[1] ≫ H) bot t a (by ext n ⟨⟨_, hx⟩, _⟩; simp at hx)
    (by rw [ha, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id,
      SSet.comp_const])
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨c, hc, hc'⟩ := h (lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm s)) ≫ F)
    (by rw [Category.assoc, hF, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc,
      Category.comp_id, SSet.comp_const])
  obtain ⟨G, hG, hGF, -⟩ := exists_lift_cylinder_of_mono j H F s c hF hc' hc
  refine ⟨lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm t)) ≫ G, ?_, by
    rw [Category.assoc, hG]⟩
  rw [← hFa, ← hGF, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id,
    SSet.comp_const]

/-- The first vertex of a simplex of the base is joined to the simplex by a homotopy. -/
theorem exists_homotopy_from_vertex [SSet.KanComplex B] (n : ℕ) (σ : Δ[n] ⟶ B) :
    ∃ (b : B _⦋0⦌) (H : Δ[n] ⊗ Δ[1] ⟶ B),
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H = SSet.const b ∧
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H = σ := by
  let r : (⦋n + 1⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.σ (0 : Fin (n + 1))
  refine ⟨(SSet.stdSimplex.map r ≫ σ).app _ (SSet.stdSimplex.obj₀Equiv.symm 0),
    simplexCone n ≫ SSet.stdSimplex.map r ≫ σ, ?_, ?_⟩
  · have e : lift (𝟙 Δ[n]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ simplexCone n =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
      have := congrArg (lift (𝟙 _) (𝟙 Δ[n]) ≫ ·) (whiskerLeft_const_zero_simplexCone.{u} n Δ[n])
      simpa using this
    rw [← Category.assoc, e, SSet.const_comp]
  · have e : lift (𝟙 Δ[n]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ simplexCone n =
        SSet.stdSimplex.map (SimplexCategory.δ 0) := by
      have := congrArg (lift (𝟙 _) (𝟙 Δ[n]) ≫ ·) (whiskerLeft_const_one_simplexCone.{u} n Δ[n])
      simpa using this
    have e' : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫ SSet.stdSimplex.map r =
        𝟙 (Δ[n] : SSet.{u}) :=
      (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map
        (SimplexCategory.δ_comp_σ_self (i := (0 : Fin (n + 1))))).trans
          (SSet.stdSimplex.map_id _))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) e').trans (Category.id_comp _))

/-- Joined points give homotopic constant maps. -/
theorem exists_homotopy_of_π₀_mk_eq [SSet.KanComplex B] {x y : B _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    ∃ H : K ⊗ Δ[1] ⟶ B,
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H = SSet.const x ∧
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H = SSet.const y := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq B h
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
  · rw [lift_snd_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from K) _,
      Category.assoc]
    refine (congrArg (_ ≫ ·) (intervalVertex_zero_comp_edge e)).trans ?_
    rw [SSet.comp_const]
  · rw [lift_snd_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from K) _,
      Category.assoc]
    refine (congrArg (_ ≫ ·) (intervalVertex_one_comp_edge e)).trans ?_
    rw [SSet.comp_const]

/-- A Kan fibration over a Kan complex is a trivial fibration if its base change along a map that
meets every path component of the base is one. -/
theorem rlp_monomorphisms_of_baseChange {p : E ⟶ B} [Fibration p] [SSet.KanComplex B]
    {g : T ⟶ B} {P : SSet.{u}} {k : P ⟶ E} {q : P ⟶ T} (sq : IsPullback k q p g)
    (hg : ∀ b : B _⦋0⦌, ∃ a : T _⦋0⦌, SSet.π₀.mk (g.app _ a) = SSet.π₀.mk b)
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  suffices hs : ∀ σ : Δ[n] ⟶ B, SolvableOver p (∂Δ[n] : SSet.Subcomplex Δ[n]).ι σ by
    refine ⟨fun {a σ} w => ?_⟩
    obtain ⟨l, hl, hl'⟩ := hs σ a w.w
    exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hl' }
  intro σ
  obtain ⟨b, H, hH₀, hH₁⟩ := exists_homotopy_from_vertex n σ
  obtain ⟨a, ha⟩ := hg b
  obtain ⟨H', hH'₀, hH'₁⟩ := exists_homotopy_of_π₀_mk_eq (K := (Δ[n] : SSet.{u})) ha
  rw [← hH₁]
  refine SolvableOver.of_homotopy p _ H 0 1 ?_
  rw [hH₀, ← hH'₁]
  refine SolvableOver.of_homotopy p _ H' 0 1 ?_
  rw [hH'₀]
  intro top htop
  have hsolve := hq (∂Δ[n] : SSet.Subcomplex Δ[n]).ι
      (MorphismProperty.monomorphisms.infer_property _)
  have sq' : CommSq (sq.lift top (SSet.const a) (by rw [htop, SSet.comp_const, SSet.const_comp]))
      (∂Δ[n] : SSet.Subcomplex Δ[n]).ι q (SSet.const a) :=
    ⟨by rw [sq.lift_snd, SSet.comp_const]⟩
  refine ⟨sq'.lift ≫ k, ?_, ?_⟩
  · rw [← Category.assoc, sq'.fac_left, sq.lift_fst]
  · rw [Category.assoc, sq.w, ← Category.assoc, sq'.fac_right, SSet.const_comp]

end HigherFusion
