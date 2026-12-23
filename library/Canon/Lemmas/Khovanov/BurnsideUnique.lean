/-
Uniqueness of the Khovanov functor of a link diagram up to isomorphism.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.Burnside.CubeLaxIso

/-!
# Uniqueness of the Khovanov functor

Two Khovanov functors of an oriented link diagram for the same set of quantum gradings are
isomorphic.  Both have the Khovanov generators over the vertices, the Khovanov differential
along the edges and the ladybug matching on the two-dimensional faces, and a functor on the
cube with values in the Burnside category is determined up to isomorphism by these data
(`Burnside.Cube.exists_laxIso_of_faces`).

* `KhovanovB.exists_laxIso_of_clauses`: the clauses of a Khovanov functor determine it, for any
  condition on the labellings.
* `KhovanovB.nonempty_laxIso_of_isBurnsideFunctor`: two Khovanov functors of a diagram are
  isomorphic.
-/

open CategoryTheory

namespace KhovanovB

open Burnside

/-- **The clauses of a Khovanov functor determine it.**  Two lax functors on the cube with
bijections to the same labellings of the circles, whatever the condition on these, are isomorphic
over the labellings when both satisfy the clauses on the edges and on the ladybug faces. -/
theorem exists_laxIso_of_clauses {D : Diagram.PD} {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
    {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l // P s l}}
    {e' : ∀ s : D.State, (F'.obj ⟨⟨s⟩⟩).carrier ≃ {l // P s l}}
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if differentialCoeff D ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩ = 0 then 0
          else 1)
    (hface : ∀ (s : D.State) (a b : D.Crossing), IsLadybug D s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
        (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂)
    (hedge' : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F'.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F'.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F'.map f).carrier // (F'.map f).source t = x ∧ (F'.map f).target t = y} =
          if differentialCoeff D ⟨Function.update s c true, (e' _ x).1⟩ ⟨s, (e' s y).1⟩ = 0 then 0
          else 1)
    (hface' : ∀ (s : D.State) (a b : D.Crossing), IsLadybug D s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F'.map f₁ ≫ F'.map f₂).carrier) (q : (F'.map g₁ ≫ F'.map g₂).carrier),
        (F'.mapComp f₁ f₂).toEquiv p = (F'.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
          (e' _ ((F'.map f₁).target p.1.2)).1 Z₁ = (e' _ ((F'.map g₁).target q.1.2)).1 Z₂) :
    ∃ Ψ : Burnside.LaxIso F F', ∀ (s : D.State) (x : (F.obj ⟨⟨s⟩⟩).carrier),
      e' s (Ψ.obj ⟨s⟩ x) = e s x := by
  have hex : ∀ ⦃u v : Cube D.numCrossings⦄ (f : u ⟶ v), Cube.IsEdge u v →
      ∃ ψ : (F.map f.toLoc).carrier ≃ (F'.map f.toLoc).carrier, ∀ t : (F.map f.toLoc).carrier,
        e' u.vertex ((F'.map f.toLoc).source (ψ t)) = e u.vertex ((F.map f.toLoc).source t) ∧
          e' v.vertex ((F'.map f.toLoc).target (ψ t)) =
            e v.vertex ((F.map f.toLoc).target t) := by
    intro u v f hf
    obtain ⟨s⟩ := v
    obtain ⟨c, hc, rfl⟩ := hf
    exact exists_edge_equiv_of_edges hedge hedge' hc f.toLoc
  choose ψ₀ hψ₀ using hex
  let φ : ∀ v : Cube D.numCrossings, (F.obj ⟨v⟩).carrier ≃ (F'.obj ⟨v⟩).carrier :=
    fun v => (e v.vertex).trans (e' v.vertex).symm
  let ψ : ∀ ⦃u v : Cube D.numCrossings⦄ (f : u ⟶ v), Cube.IsEdge u v → IsoOver F F' φ f :=
    fun u v f hf =>
      { toEquiv := ψ₀ f hf
        source_comm := fun t => ((e' u.vertex).eq_symm_apply.2 (hψ₀ f hf t).1)
        target_comm := fun t => ((e' v.vertex).eq_symm_apply.2 (hψ₀ f hf t).2) }
  obtain ⟨Ψ, hΨ, -⟩ := Cube.exists_laxIso_of_faces ψ (by
    intro u m m' w f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂ hne d hf hg
    refine IsoOver.comp_eq_comp _ _ _ _ hf hg fun p q hpq => ?_
    subst hf
    have hp : e' u.vertex ((F'.map f₁.toLoc).source ((ψ f₁ hf₁).prod (ψ f₂ hf₂) p).1.2) =
          e u.vertex ((F.map f₁.toLoc).source p.1.2) ∧
        e' m.vertex ((F'.map f₁.toLoc).target ((ψ f₁ hf₁).prod (ψ f₂ hf₂) p).1.2) =
          e m.vertex ((F.map f₁.toLoc).target p.1.2) ∧
        e' w.vertex ((F'.map f₂.toLoc).target ((ψ f₁ hf₁).prod (ψ f₂ hf₂) p).1.1) =
          e w.vertex ((F.map f₂.toLoc).target p.1.1) :=
      ⟨(hψ₀ f₁ hf₁ p.1.2).1, (hψ₀ f₁ hf₁ p.1.2).2, (hψ₀ f₂ hf₂ p.1.1).2⟩
    have hq : e' u.vertex ((F'.map g₁.toLoc).source ((ψ g₁ hg₁).prod (ψ g₂ hg₂) q).1.2) =
          e u.vertex ((F.map g₁.toLoc).source q.1.2) ∧
        e' m'.vertex ((F'.map g₁.toLoc).target ((ψ g₁ hg₁).prod (ψ g₂ hg₂) q).1.2) =
          e m'.vertex ((F.map g₁.toLoc).target q.1.2) ∧
        e' w.vertex ((F'.map g₂.toLoc).target ((ψ g₁ hg₁).prod (ψ g₂ hg₂) q).1.1) =
          e w.vertex ((F.map g₂.toLoc).target q.1.1) :=
      ⟨(hψ₀ g₁ hg₁ q.1.2).1, (hψ₀ g₁ hg₁ q.1.2).2, (hψ₀ g₂ hg₂ q.1.1).2⟩
    generalize (ψ f₁ hf₁).prod (ψ f₂ hf₂) p = p' at hp ⊢
    generalize (ψ g₁ hg₁).prod (ψ g₂ hg₂) q = q' at hq ⊢
    obtain ⟨s⟩ := w
    obtain ⟨a, hsa, rfl⟩ := hf₂
    obtain ⟨b, hsb, rfl⟩ := hg₂
    replace hsa : s a = false := hsa
    replace hsb : s b = false := hsb
    have hab : a ≠ b := by
      rintro rfl
      exact hne rfl
    obtain ⟨c, hc, rfl⟩ := hf₁
    obtain ⟨c', hc', hu⟩ := hg₁
    have hcb : c = b := by
      by_contra hcb
      have h1 := congrFun (congrArg Cube.vertex hu) b
      have hc'b : c' ≠ b := by
        rintro rfl
        rw [show (⟨Function.update s c' true⟩ : Cube D.numCrossings).vertex c' = true from
          Function.update_self c' true s] at hc'
        exact Bool.noConfusion hc'
      change Function.update (Function.update s a true) c true b =
        Function.update (Function.update s b true) c' true b at h1
      rw [Function.update_of_ne (Ne.symm hcb), Function.update_of_ne (Ne.symm hab),
        Function.update_of_ne (Ne.symm hc'b), Function.update_self, hsb] at h1
      exact Bool.noConfusion h1
    subst hcb
    exact (mapComp_eq_iff_mapComp_eq D.isPlanar hedge hface hedge' hface' hab hsa hsb f₁.toLoc
      f₂.toLoc g₁.toLoc g₂.toLoc (p := p) (q := q) (p' := p') (q' := q') hp hq).1 hpq)
  exact ⟨Ψ, fun s x => by rw [hΨ]; exact (e' s).apply_symm_apply _⟩

/-- **The Khovanov functor is unique up to isomorphism.**  Two lax functors on the cube of an
oriented link diagram that are Khovanov functors for the same set of quantum gradings are
isomorphic: there are bijections between their sets at the vertices and between their
correspondences on all morphisms of the cube, which commute with the source and target maps
and with the composition bijections. -/
theorem nonempty_laxIso_of_isBurnsideFunctor {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ}
    {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o J F) (h' : IsBurnsideFunctor D o J F') :
    Nonempty (Burnside.LaxIso F F') := by
  obtain ⟨e, hedge, hface⟩ := h
  obtain ⟨e', hedge', hface'⟩ := h'
  exact ⟨(exists_laxIso_of_clauses hedge hface hedge' hface').choose⟩

end KhovanovB
