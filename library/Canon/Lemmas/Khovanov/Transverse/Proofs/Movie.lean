/-
The isomorphisms of transverse moves are those of movies.
-/
import Canon.Lemmas.Khovanov.Transverse.CurlMap
import Canon.Lemmas.Khovanov.Transverse.StandardMaps
import Canon.Lemmas.Links3.Proofs.Khovanov.MoveExistence
import Canon.Published3.Khovanov.StepMap

/-!
# The isomorphisms of transverse moves are those of movies

The invariance isomorphisms of transverse moves of closed braid diagrams are given by relations
between cycles.  Each of them is induced by a map of complexes: by the chain map of a movie in which
only planar isotopies and Reidemeister moves occur.

## Main definitions

* `KhovanovB.IsIsotopyMovieMap`: the chain maps of such movies.

## Main results

* `KhovanovB.IsTransverseStepMap.exists_isStepMap`: the isomorphism of one move.
* `KhovanovB.IsTransverseInvarianceMap.exists_isIsotopyMovieMap`: the isomorphisms along a sequence
  of moves.
-/

namespace KhovanovB

open Diagram Published3.Khovanov

/-- The oriented diagram `X` with one direction for all components without crossings. -/
def alignLoops (X : Σ D : PD, D.Orientation) : Σ D : PD, D.Orientation :=
  ⟨X.1, { X.2 with loopDir := fun _ => true }⟩

variable {A B C X Y : Σ D : PD, D.Orientation}

/-- A chain map of bidegree `(0, 0)` gives a map of the classes of cycles. -/
theorem cycleClass_map_eq {f : (EnhancedState A.1 → ℤ) →ₗ[ℤ] (EnhancedState B.1 → ℤ)}
    (hf : IsGradedChainMap ℤ A B f) {i j : ℤ} {z z' : shiftedCycles ℤ A.1 A.2 i j}
    (h : cycleClass ℤ A.1 A.2 i j z = cycleClass ℤ A.1 A.2 i j z') :
    cycleClass ℤ B.1 B.2 i j ⟨f z.1, mem_shiftedCycles_of_isGradedChainMap hf z⟩ =
      cycleClass ℤ B.1 B.2 i j ⟨f z'.1, mem_shiftedCycles_of_isGradedChainMap hf z'⟩ := by
  obtain ⟨y, hy⟩ := (cycleClass_eq_iff z z').1 h
  refine (cycleClass_eq_iff _ _).2 ⟨f y, ?_⟩
  exact (congrArg f hy).trans ((map_add f _ _).trans
    (congrArg (f z'.1 + ·) (LinearMap.congr_fun hf.1 y).symm))

/-- The isomorphisms `Φ` of homology are **induced by the chain map** `f`, which commutes with the
differentials and has bidegree `(0, 0)`: the class of a cycle `z` goes to that of `f z`. -/
def IsInducedByMap (f : (EnhancedState A.1 → ℤ) →ₗ[ℤ] (EnhancedState B.1 → ℤ))
    (Φ : HomologyIso A B) : Prop :=
  ∃ hf : IsGradedChainMap ℤ A B f, ∀ (i j : ℤ) (z : shiftedCycles ℤ A.1 A.2 i j),
    Φ i j (cycleClass ℤ A.1 A.2 i j z) =
      cycleClass ℤ B.1 B.2 i j ⟨f z.1, mem_shiftedCycles_of_isGradedChainMap hf z⟩

/-- The composite of two chain maps induces the composite of the isomorphisms. -/
theorem IsInducedByMap.comp {f : (EnhancedState A.1 → ℤ) →ₗ[ℤ] (EnhancedState B.1 → ℤ)}
    {g : (EnhancedState B.1 → ℤ) →ₗ[ℤ] (EnhancedState C.1 → ℤ)} {Φ : HomologyIso A B}
    {Ψ : HomologyIso B C} (hg : IsInducedByMap g Ψ) (hf : IsInducedByMap f Φ) :
    IsInducedByMap (g ∘ₗ f) (Φ.trans Ψ) := by
  obtain ⟨hf, hfΦ⟩ := hf
  obtain ⟨hg, hgΨ⟩ := hg
  exact ⟨hg.comp hf, fun i j z => (congrArg (Ψ i j) (hfΦ i j z)).trans (hgΨ i j ⟨f z.1, _⟩)⟩

/-- The isomorphisms of a planar isotopy and their inverses are induced by its chain maps. -/
theorem IsRelabellingMap.exists_isInducedByMap {Φ : HomologyIso A B} (h : IsRelabellingMap Φ) :
    ∃ φ : CodeIsotopy A.1 B.1, (∀ c k, B.2.out (φ.crossing c, k + φ.turn c) = A.2.out (c, k)) ∧
      IsInducedByMap (isotopyMap ℤ φ) Φ ∧ IsInducedByMap (isotopyMap ℤ φ.symm) Φ.symm := by
  obtain ⟨φ, hφ, hind⟩ := h.exists_isotopyMap
  refine ⟨φ, hφ, ⟨isGradedChainMap_isotopyMap φ hφ, fun i j z => hind i j z _ rfl⟩,
    isGradedChainMap_isotopyMap φ.symm (φ.out_symm hφ), fun i j w => ?_⟩
  refine (LinearEquiv.symm_apply_eq _).2 (hind i j _ w ?_).symm
  obtain ⟨u, hu⟩ := (bijective_isotopyMap (R := ℤ) φ).2 w.1
  exact hu.symm.trans (congrArg _ ((isotopyMap_symm φ u).symm.trans (congrArg _ hu)))

/-- If isomorphisms of homology are given, up to relabellings, by the relation of a Reidemeister
move, then they and their inverses are induced by chain maps of the move and of its inverse. -/
theorem exists_isMoveMap_of_isBetweenRelabellings {μ : HomologyIso X Y} {Φ : HomologyIso A B}
    (hΦ : IsBetweenRelabellings μ Φ) (hA : ∀ l, A.2.loopDir l = true)
    (hB : ∀ l, B.2.loopDir l = true) {σ : (EnhancedState X.1 → ℤ) → (EnhancedState Y.1 → ℤ) → Prop}
    (hσ : IsMove ℤ (alignLoops X) (alignLoops Y) σ)
    (hμ : ∀ (i j : ℤ) (c : homology ℤ X.1 X.2 i j), ∃ (z : shiftedCycles ℤ X.1 X.2 i j)
      (w : shiftedCycles ℤ Y.1 Y.2 i j), σ z.1 w.1 ∧ cycleClass ℤ X.1 X.2 i j z = c ∧
        μ i j c = cycleClass ℤ Y.1 Y.2 i j w) :
    ∃ f g, IsMoveMap ℤ A B f ∧ IsInverseMoveMap ℤ A B g ∧ IsInducedByMap f Φ ∧
      IsInducedByMap g Φ.symm := by
  obtain ⟨ρ, ρ', hρ, hρ', rfl⟩ := hΦ
  obtain ⟨φ, hφ, ⟨hφm, hφρ⟩, hφm', -⟩ := hρ.exists_isInducedByMap
  obtain ⟨ψ, hψ, ⟨hψm, hψρ⟩, -⟩ := hρ'.exists_isInducedByMap
  have hτ : IsMove ℤ A B (Relation.Map σ (isotopyMap ℤ φ.symm) (isotopyMap ℤ ψ)) :=
    .isotopy (X := alignLoops X) (Y := alignLoops Y) φ.symm ψ
      ⟨φ.out_symm hφ, fun _ => hA _⟩ ⟨hψ, fun _ => hB _⟩ hσ
  obtain ⟨f, g, hf, hg, hfg⟩ := hτ.exists_maps
  -- every class is that of a cycle in the relation of the move
  have key : ∀ (i j : ℤ) (c : homology ℤ A.1 A.2 i j), ∃ (z : shiftedCycles ℤ A.1 A.2 i j)
      (w : shiftedCycles ℤ B.1 B.2 i j), cycleClass ℤ A.1 A.2 i j z = c ∧
        (ρ.trans (μ.trans ρ')) i j c = cycleClass ℤ B.1 B.2 i j w ∧
        (∃ y, f z.1 = w.1 + differential ℤ B.1 y) ∧ ∃ x, g w.1 = z.1 + differential ℤ A.1 x := by
    intro i j c
    obtain ⟨z, rfl⟩ : ∃ z, cycleClass ℤ A.1 A.2 i j z = c := Submodule.Quotient.mk_surjective _ c
    obtain ⟨z₁, w₁, h₁, h₂, h₃⟩ := hμ i j (ρ i j (cycleClass ℤ A.1 A.2 i j z))
    have hz := mem_shiftedCycles_of_isGradedChainMap hφm' z₁
    have hw := mem_shiftedCycles_of_isGradedChainMap hψm w₁
    refine ⟨⟨_, hz⟩, ⟨_, hw⟩, ?_, ?_, hfg _ _ ⟨_, _, h₁, rfl, rfl⟩ hz.1 hw.1⟩
    · refine (cycleClass_map_eq hφm' (h₂.trans (hφρ i j z))).trans ?_
      exact congrArg _ (Subtype.ext (isotopyMap_symm φ z.1))
    · exact (congrArg (ρ' i j) h₃).trans (hψρ i j w₁)
  refine ⟨f, g, ⟨hf, _, hτ, fun z w hzw hz hw => (hfg z w hzw hz hw).1⟩,
    ⟨hg, _, hτ, fun z w hzw hz hw => (hfg z w hzw hz hw).2⟩, ⟨hf, fun i j z => ?_⟩,
    hg, fun i j w => ?_⟩
  · obtain ⟨z₀, w₀, h₁, h₂, h₃, -⟩ := key i j (cycleClass ℤ A.1 A.2 i j z)
    have h₄ := (cycleClass_eq_iff ⟨_, mem_shiftedCycles_of_isGradedChainMap hf z₀⟩ w₀).2 h₃
    exact h₂.trans (h₄.symm.trans (cycleClass_map_eq hf h₁))
  · obtain ⟨z₀, w₀, h₁, h₂, -, h₃⟩ :=
      key i j (((ρ.trans (μ.trans ρ')) i j).symm (cycleClass ℤ B.1 B.2 i j w))
    rw [LinearEquiv.apply_symm_apply] at h₂
    have h₄ := (cycleClass_eq_iff ⟨_, mem_shiftedCycles_of_isGradedChainMap hg w₀⟩ z₀).2 h₃
    exact h₁.symm.trans (h₄.symm.trans (cycleClass_map_eq hg h₂.symm))

/-- **The isomorphism of a transverse move is that of a step of a movie.**  It and its inverse are
induced by chain maps of a planar isotopy or of a Reidemeister move. -/
theorem IsTransverseStepMap.exists_isStepMap {Φ : HomologyIso A B} (h : IsTransverseStepMap Φ)
    (hA : ∀ l, A.2.loopDir l = true) (hB : ∀ l, B.2.loopDir l = true) :
    ∃ k f g, (k = .isotopy ∨ k = .reidemeister) ∧ IsStepMap ℤ k A B f ∧ IsStepMap ℤ k B A g ∧
      IsInducedByMap f Φ ∧ IsInducedByMap g Φ.symm := by
  have move : ∀ {X Y : Σ D : PD, D.Orientation} {μ : HomologyIso X Y}
      {S : ℤ → (EnhancedState X.1 → ℤ) → (EnhancedState Y.1 → ℤ) → Prop}
      {σ : (EnhancedState X.1 → ℤ) → (EnhancedState Y.1 → ℤ) → Prop},
      IsBetweenRelabellings μ Φ → IsInducedBy S μ →
      IsStandardMove ℤ (alignLoops X) (alignLoops Y) σ →
      (∀ i j (z : shiftedCycles ℤ X.1 X.2 i j) (w : shiftedCycles ℤ Y.1 Y.2 i j),
        S i z.1 w.1 → σ z.1 w.1) →
      ∃ k f g, (k = .isotopy ∨ k = .reidemeister) ∧ IsStepMap ℤ k A B f ∧ IsStepMap ℤ k B A g ∧
        IsInducedByMap f Φ ∧ IsInducedByMap g Φ.symm := by
    intro X Y μ S σ hΦ hμ hσ hS
    obtain ⟨f, g, hf, hg, hfg⟩ := exists_isMoveMap_of_isBetweenRelabellings hΦ hA hB
      (.standard hσ) fun i j c => by
        obtain ⟨z, w, hzw, hz⟩ := (hμ i j).1 c
        exact ⟨z, w, hS i j z w hzw, hz, hz ▸ (hμ i j).2 z w hzw⟩
    exact ⟨.reidemeister, f, g, Or.inr rfl, .move hf, .inverseMove hg, hfg⟩
  rcases h with h | ⟨D', o', a, o, h, μ, -, hpos, hμ, hΦ⟩ |
    ⟨D', o', a, b, a', o, μ, -, hpos, hμ, hΦ⟩ |
    ⟨D, D', o, o', a, b, c, x, y, z, f, r, Ψ, b₁, a₂, μ, -, hpos, hf, -, hmove, hout, hb₁, ha₂, hμ,
      hΦ⟩
  · obtain ⟨φ, hφ, hind⟩ := h.exists_isInducedByMap
    exact ⟨.isotopy, _, _, Or.inl rfl, .isotopy φ ⟨hφ, fun l => (hB _).trans (hA _).symm⟩,
      .isotopy φ.symm ⟨φ.out_symm hφ, fun l => (hA _).trans (hB _).symm⟩, hind⟩
  · obtain ⟨i, hd, hu, hrel⟩ := exists_curlRelation_iff h hpos.1
    exact move hΦ hμ (.curl (d := (a, i)) hd hu _ _ (fun k r => (hpos.2.2.2 k r).symm)
      fun _ _ _ => rfl) fun i j z w hzw => (hrel _ _ z.2.1 w.2.1).1 hzw
  · refine move hΦ hμ (.bigon hpos.isBigon _ _ (fun k r => ?_) fun _ _ _ => rfl)
      fun i j z w hzw => (bigonRelation_iff hpos.isBigon z w.1).1 hzw
    refine (hpos.2.2.2.2.2.2.2.1 k _ r ?_).symm
    exact (skip_val_of_eq_zero _ _ hpos.2.2.2.2.1).trans
      (congrArg (· + 1) (skip_val_of_eq_zero a' k hpos.2.2.2.2.2.2.1))
  · have hT : IsTriangle D D' a b c x y z f r Ψ :=
      ⟨hmove, hpos.2.2.2.1, hpos.2.2.2.2.1, hpos.2.2.2.2.2.1, hpos.2.2.2.2.2.2.1,
        hpos.2.2.2.2.2.2.2.1, hpos.1, hpos.2.1, hpos.2.2.1, hf⟩
    exact move hΦ hμ (.triangle hT _ _ (fun k i => hout k i) fun _ _ _ => rfl)
      fun i j z w hzw => hzw.exists_eq_triangleMap hpos hb₁ ha₂ hT

/-- The linear map `f` from the Khovanov chains of `X` to those of `Y` is the chain map of a **movie
of planar isotopies and Reidemeister moves**: the composite of the chain maps of its steps. -/
inductive IsIsotopyMovieMap : ∀ X Y : Σ D : PD, D.Orientation,
    ((EnhancedState X.1 → ℤ) →ₗ[ℤ] (EnhancedState Y.1 → ℤ)) → Prop
  /-- A movie without steps. -/
  | refl (X : Σ D : PD, D.Orientation) : IsIsotopyMovieMap X X LinearMap.id
  /-- One step more. -/
  | step {X Y Z : Σ D : PD, D.Orientation} {f g k} (hf : IsIsotopyMovieMap X Y f)
      (hk : k = .isotopy ∨ k = .reidemeister) (hg : IsStepMap ℤ k Y Z g) :
      IsIsotopyMovieMap X Z (g ∘ₗ f)

/-- **Invariance isomorphisms are those of movies.**  The isomorphisms of Khovanov homology along a
sequence of transverse moves of closed braid diagrams are induced by the chain map of a movie of
planar isotopies and Reidemeister moves. -/
theorem IsTransverseInvarianceMap.exists_isIsotopyMovieMap {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (m - 1) × Bool)} {Φ}
    (h : IsTransverseInvarianceMap w w' Φ) :
    ∃ f, IsIsotopyMovieMap ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩
        ⟨Braid.closureDiagram w', Braid.closureOrientation w'⟩ f ∧
      @IsInducedByMap ⟨_, _⟩ ⟨_, _⟩ f Φ := by
  induction h with
  | refl w =>
    refine ⟨_, .refl _, ⟨by rw [LinearMap.comp_id, LinearMap.id_comp], fun i j => ?_⟩,
      fun i j z => rfl⟩
    rw [Submodule.map_id]
  | step _ hg ih =>
    obtain ⟨f, hf, hfΦ⟩ := ih
    rcases hg with hg | hg
    · obtain ⟨k, f', -, hk, hf', -, hfΨ, -⟩ := hg.exists_isStepMap (fun _ => rfl) fun _ => rfl
      exact ⟨_, hf.step hk hf', hfΨ.comp hfΦ⟩
    · obtain ⟨k, -, f', hk, -, hf', -, hfΨ⟩ := hg.exists_isStepMap (fun _ => rfl) fun _ => rfl
      exact ⟨_, hf.step hk hf', hfΨ.comp hfΦ⟩

end KhovanovB
