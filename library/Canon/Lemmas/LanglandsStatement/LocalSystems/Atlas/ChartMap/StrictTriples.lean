import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.StrictPullback

/-!
# Compatible points over two maps into the base of two fibrations

For fibrations `a`, `b` of Kan complexes into a common base and two maps `f`, `g` into it, all
mapped to a second such diagram by weak equivalences, points of the second diagram joined over the
base come from strictly compatible points of the first.  For a cone on `a`, `b`, a compatible
pair of points is joined compatibly to the image of a point of its vertex as soon as this holds
in the second diagram.

## Main results

* `SSet.exists_compatible_triple`
* `SSet.exists_compatible_edges_of_cone`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SSet

variable {A₁ A₂ Z A₁' A₂' Z' : SSet.{u}} [KanComplex A₁] [KanComplex A₂] [KanComplex Z]
  [KanComplex A₁'] [KanComplex A₂'] [KanComplex Z']
  {a : A₁ ⟶ Z} {b : A₂ ⟶ Z} {a' : A₁' ⟶ Z'} {b' : A₂' ⟶ Z'}
  [Fibration a] [Fibration b] [Fibration a'] [Fibration b']
  {α₁ : A₁ ⟶ A₁'} {α₂ : A₂ ⟶ A₂'} {γ : Z ⟶ Z'}
  (h₁ : HigherCat.IsWeakEquivalence α₁) (h₂ : HigherCat.IsWeakEquivalence α₂)
  (hγ : HigherCat.IsWeakEquivalence γ) (ha : a ≫ γ = α₁ ≫ a') (hb : b ≫ γ = α₂ ≫ b')

include h₁ h₂ hγ ha hb in
/-- **Strictly compatible points from points joined over the base.** -/
theorem exists_compatible_triple {Y Y' : SSet.{u}} [KanComplex Y] [KanComplex Y'] {β : Y ⟶ Y'}
    (hβ : HigherCat.IsWeakEquivalence β) {f g : Y ⟶ Z} {f' g' : Y' ⟶ Z'}
    (hf : f ≫ γ = β ≫ f') (hg : g ≫ γ = β ≫ g') {y' : Y' _⦋0⦌} {x₁' : A₁' _⦋0⦌} {x₂' : A₂' _⦋0⦌}
    (k₁ : Edge (a'.app _ x₁') (f'.app _ y')) (k₂ : Edge (b'.app _ x₂') (g'.app _ y')) :
    ∃ (y : Y _⦋0⦌) (x₁ : A₁ _⦋0⦌) (x₂ : A₂ _⦋0⦌) (m₁ : A₁' _⦋0⦌) (m₂ : A₂' _⦋0⦌)
      (l₁ : Edge x₁' m₁) (l₂ : Edge x₂' m₂) (e : Edge (β.app _ y) y')
      (e₁ : Edge (α₁.app _ x₁) m₁) (e₂ : Edge (α₂.app _ x₂) m₂),
      (a.app _ x₁ = f.app _ y ∧ b.app _ x₂ = g.app _ y) ∧
        (a'.app _ l₁.edge = k₁.edge ∧ b'.app _ l₂.edge = k₂.edge) ∧
        a'.app _ e₁.edge = f'.app _ e.edge ∧ b'.app _ e₂.edge = g'.app _ e.edge := by
  obtain ⟨m₁, l₁, hm₁, hl₁⟩ := exists_edge_over a' x₁' k₁
  obtain ⟨m₂, l₂, hm₂, hl₂⟩ := exists_edge_over b' x₂' k₂
  have := kanComplex_pullback (f := a) (g := f)
  have := kanComplex_pullback (f := a') (g := f')
  obtain ⟨p', hp₁, hp₂⟩ := exists_simplex_pullback hm₁
  let ω := pullback.map a f a' f' α₁ β γ ha hf
  have hω : HigherCat.IsWeakEquivalence ω :=
    Export.isWeakEquivalence_pullback_map h₁ hβ hγ ha hf
  have hg₂ : (pullback.snd a f ≫ g) ≫ γ = ω ≫ pullback.snd a' f' ≫ g' := by
    rw [Category.assoc, hg, ← Category.assoc, ← Category.assoc ω]
    exact congrArg (· ≫ g') (pullback.lift_snd _ _ _).symm
  have h : b'.app _ m₂ = (pullback.snd a' f' ≫ g').app _ p' :=
    hm₂.trans (congrArg (g'.app _) hp₂).symm
  obtain ⟨x₂, p, e₂, ep, hxp, hep⟩ := exists_compatible_preimage h₂ hω hγ hb hg₂ h
  have q₁ : (pullback.fst a' f').app _ (ω.app _ p) = α₁.app _ ((pullback.fst a f).app _ p) :=
    congrArg (fun m : pullback a f ⟶ A₁' => m.app _ p) (pullback.lift_fst _ _ _)
  have q₂ : (pullback.snd a' f').app _ (ω.app _ p) = β.app _ ((pullback.snd a f).app _ p) :=
    congrArg (fun m : pullback a f ⟶ Y' => m.app _ p) (pullback.lift_snd _ _ _)
  exact ⟨_, _, x₂, m₁, m₂, l₁, l₂, (ep.map (pullback.snd a' f')).ofEq q₂ hp₂,
    (ep.map (pullback.fst a' f')).ofEq q₁ hp₁, e₂, ⟨pullback_condition_apply p, hxp⟩,
    ⟨hl₁, hl₂⟩, pullback_condition_apply ep.edge, hep⟩

omit [Fibration b] [Fibration b'] in
include h₁ h₂ hγ ha hb in
/-- **A pair joined to the image of a point of a cone, compatibly.** -/
theorem exists_compatible_edges_of_cone {L L' : SSet.{u}} {c₁ : L ⟶ A₁} {c₂ : L ⟶ A₂}
    (hc : c₁ ≫ a = c₂ ≫ b) {c₁' : L' ⟶ A₁'} {c₂' : L' ⟶ A₂'} (hc' : c₁' ≫ a' = c₂' ≫ b')
    {σ : L ⟶ L'} (hσ₁ : c₁ ≫ α₁ = σ ≫ c₁') (hσ₂ : c₂ ≫ α₂ = σ ≫ c₂')
    {v : L _⦋0⦌} {m : L' _⦋0⦌} (e : Edge (σ.app _ v) m)
    {x₁ : A₁ _⦋0⦌} {x₂ : A₂ _⦋0⦌} (hx : a.app _ x₁ = b.app _ x₂)
    {m₁ : A₁' _⦋0⦌} {m₂ : A₂' _⦋0⦌}
    (t₁ : Edge (c₁'.app _ m) m₁) (t₂ : Edge (c₂'.app _ m) m₂)
    (ht : a'.app _ t₁.edge = b'.app _ t₂.edge)
    (u₁ : Edge (α₁.app _ x₁) m₁) (u₂ : Edge (α₂.app _ x₂) m₂)
    (hu : a'.app _ u₁.edge = b'.app _ u₂.edge) :
    ∃ (d₁ : Edge (c₁.app _ v) x₁) (d₂ : Edge (c₂.app _ v) x₂),
      a.app _ d₁.edge = b.app _ d₂.edge := by
  have := kanComplex_pullback (f := a) (g := b)
  have := kanComplex_pullback (f := a') (g := b')
  let ω := pullback.map a b a' b' α₁ α₂ γ ha hb
  let l := pullback.lift c₁ c₂ hc
  let l' := pullback.lift c₁' c₂' hc'
  have hl : l ≫ ω = σ ≫ l' := by
    refine pullback.hom_ext ?_ ?_
    · simp only [l, l', ω, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact hσ₁
    · simp only [l, l', ω, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact hσ₂
  obtain ⟨w, hw₁, hw₂⟩ := exists_simplex_pullback hx
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_simplex_pullback ht
  obtain ⟨ν, hν₁, hν₂⟩ := exists_simplex_pullback hu
  have k₁ : ∀ {n : ℕ} (z : L' _⦋n⦌), (pullback.fst a' b').app _ (l'.app _ z) = c₁'.app _ z :=
    fun z => congrArg (fun f : L' ⟶ A₁' => f.app _ z) (pullback.lift_fst _ _ _)
  have k₂ : ∀ {n : ℕ} (z : L' _⦋n⦌), (pullback.snd a' b').app _ (l'.app _ z) = c₂'.app _ z :=
    fun z => congrArg (fun f : L' ⟶ A₂' => f.app _ z) (pullback.lift_snd _ _ _)
  have s₁ : (pullback a' b').δ 1 τ = l'.app _ m :=
    pullback_simplex_ext (by rw [δ_naturality_apply, hτ₁, t₁.src_eq, k₁])
      (by rw [δ_naturality_apply, hτ₂, t₂.src_eq, k₂])
  have t₀ : (pullback a' b').δ 0 τ = (pullback a' b').δ 0 ν :=
    pullback_simplex_ext
      (by rw [δ_naturality_apply, δ_naturality_apply, hτ₁, hν₁, t₁.tgt_eq, u₁.tgt_eq])
      (by rw [δ_naturality_apply, δ_naturality_apply, hτ₂, hν₂, t₂.tgt_eq, u₂.tgt_eq])
  have o₁ : (pullback.fst a' b').app _ (ω.app _ w) = α₁.app _ ((pullback.fst a b).app _ w) :=
    congrArg (fun f : pullback a b ⟶ A₁' => f.app _ w) (pullback.lift_fst _ _ _)
  have o₂ : (pullback.snd a' b').app _ (ω.app _ w) = α₂.app _ ((pullback.snd a b).app _ w) :=
    congrArg (fun f : pullback a b ⟶ A₂' => f.app _ w) (pullback.lift_snd _ _ _)
  have s₂ : (pullback a' b').δ 1 ν = ω.app _ w :=
    pullback_simplex_ext (by rw [δ_naturality_apply, hν₁, u₁.src_eq, o₁, hw₁])
      (by rw [δ_naturality_apply, hν₂, u₂.src_eq, o₂, hw₂])
  have hπ : π₀.mk (ω.app _ (l.app _ v)) = π₀.mk (ω.app _ w) := by
    rw [show ω.app _ (l.app _ v) = l'.app _ (σ.app _ v) from
      congrArg (fun f : L ⟶ pullback a' b' => f.app _ v) hl]
    refine (π₀.sound (e.map l')).trans ((π₀.sound (Edge.mk τ s₁ rfl)).trans ?_)
    rw [t₀]
    exact (π₀.sound (Edge.mk ν s₂ rfl)).symm
  rw [← mapπ₀_mk, ← mapπ₀_mk] at hπ
  obtain ⟨d⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _
    ((Export.isWeakEquivalence_pullback_map h₁ h₂ hγ ha hb).bijective_mapπ₀.1 hπ)
  exact ⟨(d.map (pullback.fst a b)).ofEq
      (congrArg (fun f : L ⟶ A₁ => f.app _ v) (pullback.lift_fst _ _ _)) hw₁,
    (d.map (pullback.snd a b)).ofEq
      (congrArg (fun f : L ⟶ A₂ => f.app _ v) (pullback.lift_snd _ _ _)) hw₂,
    pullback_condition_apply d.edge⟩

end SSet

end
