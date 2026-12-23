import Canon.Lemmas.InfinityCat.Limits.PullbackDiagrams
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams

/-!
# Exchange of the arguments of a diagram of diagrams

The exchange of the two arguments is an isomorphism from `Fun(A, Fun(B, S))` to `Fun(B, Fun(A, S))`.
If `S` has pullbacks and a terminal object, then it restricts to the diagrams that carry given
vertices to terminal objects and given squares to pullback squares in each argument.

## Main definitions

* `InfinityCat.diagramSwap`: the exchange.

## Main results

* `InfinityCat.exists_isIso_pullbackDiagrams`: the restriction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations (map_comp_evalAt)
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

variable {A B S : SSet.{u}}

/-- The exchange of the two arguments of a diagram of diagrams. -/
def diagramSwap (A B S : SSet.{u}) :
    (ihom A).obj ((ihom B).obj S) ⟶ (ihom B).obj ((ihom A).obj S) :=
  curry (curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
    (ihom.ev A).app ((ihom B).obj S)) ≫ (ihom.ev B).app S))

theorem uncurry_uncurry_diagramSwap : uncurry (uncurry (diagramSwap A B S)) =
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
      (ihom.ev A).app ((ihom B).obj S)) ≫ (ihom.ev B).app S := by
  rw [diagramSwap, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]

@[reassoc (attr := simp)]
theorem diagramSwap_comp_diagramSwap : diagramSwap A B S ≫ diagramSwap B A S = 𝟙 _ := by
  have e : A ◁ (B ◁ diagramSwap A B S ≫ (ihom.ev B).app _) ≫ (ihom.ev A).app S = _ :=
    ((congrArg uncurry (MonoidalClosed.uncurry_eq _)).trans
      (MonoidalClosed.uncurry_eq _)).symm.trans uncurry_uncurry_diagramSwap
  refine MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective ?_)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    uncurry_uncurry_diagramSwap, MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.uncurry_eq]
  ext d ⟨b, a, x⟩
  exact congrArg (fun φ : A ⊗ (B ⊗ (ihom A).obj ((ihom B).obj S)) ⟶ S => φ.app d (a, b, x)) e

@[reassoc]
theorem diagramSwap_comp_evalAt (b : B _⦋0⦌) :
    diagramSwap A B S ≫ evalAt _ b = (ihom A).map (evalAt S b) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [comp_evalAt, diagramSwap, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    ← Category.id_comp ((ihom A).map (evalAt S b)), MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_id_eq_ev]
  ext d ⟨a, x⟩
  rfl

theorem diagramSwap_comp_map_evalAt (a : A _⦋0⦌) :
    diagramSwap A B S ≫ (ihom B).map (evalAt S a) = evalAt _ a := by
  rw [← diagramSwap_comp_evalAt, diagramSwap_comp_diagramSwap_assoc]

variable {T : Set (A _⦋0⦌)} {Q : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A)}
  {T' : Set (B _⦋0⦌)} {Q' : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B)} [Quasicategory S]
  (hS : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ S, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ S) (y : S _⦋0⦌),
    ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ z, IsHomTerminal S z)
include hS h₀

/-- Diagrams of diagrams are tested vertex by vertex. -/
theorem mem_pullbackDiagrams_iff_map_evalAt
    (w : ((ihom A).obj (pullbackDiagrams T' Q' S : SSet.{u})) _⦋0⦌) :
    w ∈ (pullbackDiagrams T Q (pullbackDiagrams T' Q' S : SSet.{u})).obj (op ⦋0⦌) ↔
      ∀ b, ((ihom A).map ((pullbackDiagrams T' Q' S).ι ≫ evalAt S b)).app _ w ∈
        (pullbackDiagrams T Q S).obj (op ⦋0⦌) := by
  have h₁ (t : A _⦋0⦌) (b : B _⦋0⦌) :
      ((pullbackDiagrams T' Q' S).ι ≫ evalAt S b).app _ ((evalAt _ t).app _ w) =
        (evalAt S t).app _ (((ihom A).map ((pullbackDiagrams T' Q' S).ι ≫ evalAt S b)).app _ w) :=
    congrArg (fun φ : (ihom A).obj (pullbackDiagrams T' Q' S : SSet.{u}) ⟶ S => φ.app (op ⦋0⦌) w)
      (map_comp_evalAt ((pullbackDiagrams T' Q' S).ι ≫ evalAt S b) t).symm
  refine (vertex_mem_fullSubcomplex_iff _).trans (Iff.trans ?_ (forall_congr' fun b =>
    (vertex_mem_fullSubcomplex_iff _).symm))
  change ((∀ t ∈ T, _) ∧ ∀ q ∈ Q, _) ↔ ∀ b, (∀ t ∈ T, _) ∧ ∀ q ∈ Q, _
  simp only [isPullbackSquare_pullbackDiagrams_iff hS h₀, isHomTerminal_pullbackDiagrams_iff hS h₀,
    h₁]
  exact ⟨fun h b => ⟨fun t ht => h.1 t ht b, fun q hq => h.2 q hq b⟩,
    fun h => ⟨fun t ht b => (h b).1 t ht, fun q hq b => (h b).2 q hq⟩⟩

/-- The exchange restricts to diagrams with both conditions. -/
theorem exists_diagramSwap_pullbackDiagrams :
    ∃ φ : (pullbackDiagrams T Q (pullbackDiagrams T' Q' S : SSet.{u}) : SSet.{u}) ⟶
        (pullbackDiagrams T' Q' (pullbackDiagrams T Q S : SSet.{u}) : SSet.{u}),
      φ ≫ (pullbackDiagrams T' Q' _).ι ≫ (ihom B).map (pullbackDiagrams T Q S).ι =
        (pullbackDiagrams T Q _).ι ≫ (ihom A).map (pullbackDiagrams T' Q' S).ι ≫
          diagramSwap A B S := by
  let f := (pullbackDiagrams T Q (pullbackDiagrams T' Q' S : SSet.{u})).ι ≫
    (ihom A).map (pullbackDiagrams T' Q' S).ι ≫ diagramSwap A B S
  have h₁ (b : B _⦋0⦌) : f ≫ evalAt _ b = (pullbackDiagrams T Q _).ι ≫
      (ihom A).map ((pullbackDiagrams T' Q' S).ι ≫ evalAt S b) := by
    rw [Category.assoc, Category.assoc, diagramSwap_comp_evalAt, Functor.map_comp]
  have h₂ (a : A _⦋0⦌) : f ≫ (ihom B).map (evalAt S a) =
      ((pullbackDiagrams T Q _).ι ≫ evalAt _ a) ≫ (pullbackDiagrams T' Q' S).ι := by
    rw [Category.assoc, Category.assoc, diagramSwap_comp_map_evalAt, Category.assoc,
      map_comp_evalAt]
  have hi := isFullInclusion_pullbackDiagrams (T := T) (Q := Q) (X := S)
  obtain ⟨g, hg⟩ := (hi.ihom B).exists_lift f fun F => hi.exists_ihom_app_eq _ fun b => by
    refine ⟨⟨_, (mem_pullbackDiagrams_iff_map_evalAt hS h₀ _).1 F.2 b⟩,
      (congrArg (fun φ : _ ⟶ (ihom A).obj S => φ.app (op ⦋0⦌) F) (h₁ b)).symm.trans ?_⟩
    exact congrArg (fun x => ((ihom.ev B).app ((ihom A).obj S)).app (op ⦋0⦌) (x, f.app _ F))
      (SSet.const_app_vertex b (f.app _ F))
  obtain ⟨φ, hφ⟩ := (isFullInclusion_pullbackDiagrams (T := T') (Q := Q')
    (X := (pullbackDiagrams T Q S : SSet.{u}))).exists_lift g fun F =>
      ⟨⟨g.app _ F, (mem_pullbackDiagrams_iff_map_evalAt hS h₀ _).2 fun a => by
        have := congrArg (fun φ : _ ⟶ (ihom B).obj S => φ.app (op ⦋0⦌) F) (h₂ a)
        rw [← hg, Category.assoc, ← Functor.map_comp] at this
        exact Set.mem_of_eq_of_mem this (Subtype.prop _)⟩, rfl⟩
  exact ⟨φ, by rw [reassoc_of% hφ, hg]⟩

/-- **Diagrams of diagrams** with both conditions do not depend on the order of the arguments. -/
theorem exists_isIso_pullbackDiagrams :
    ∃ φ : (pullbackDiagrams T Q (pullbackDiagrams T' Q' S : SSet.{u}) : SSet.{u}) ⟶
        (pullbackDiagrams T' Q' (pullbackDiagrams T Q S : SSet.{u}) : SSet.{u}),
      IsIso φ ∧ ∀ b, (φ ≫ (pullbackDiagrams T' Q' _).ι ≫ evalAt _ b) ≫ (pullbackDiagrams T Q S).ι =
        (pullbackDiagrams T Q _).ι ≫ (ihom A).map ((pullbackDiagrams T' Q' S).ι ≫ evalAt S b) := by
  obtain ⟨φ, hφ⟩ :=
    exists_diagramSwap_pullbackDiagrams hS h₀ (T := T) (Q := Q) (T' := T') (Q' := Q')
  obtain ⟨ψ, hψ⟩ :=
    exists_diagramSwap_pullbackDiagrams hS h₀ (T := T') (Q := Q') (T' := T) (Q' := Q)
  have hm (A B : SSet.{u}) {T : Set (A _⦋0⦌)} {Q : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A)}
      {T' : Set (B _⦋0⦌)} {Q' : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B)} :
      Mono ((pullbackDiagrams T Q (pullbackDiagrams T' Q' S : SSet.{u})).ι ≫
        (ihom A).map (pullbackDiagrams T' Q' S).ι) := by
    have := ((isFullInclusion_pullbackDiagrams (T := T') (Q := Q') (X := S)).ihom A).mono
    infer_instance
  refine ⟨φ, ⟨ψ, ?_, ?_⟩, fun b => ?_⟩
  · have := hm A B (T := T) (Q := Q) (T' := T') (Q' := Q')
    rw [← cancel_mono ((pullbackDiagrams T Q (pullbackDiagrams T' Q' S : SSet.{u})).ι ≫
      (ihom A).map (pullbackDiagrams T' Q' S).ι), Category.assoc, hψ, reassoc_of% hφ,
      diagramSwap_comp_diagramSwap, Category.comp_id, Category.id_comp]
  · have := hm B A (T := T') (Q := Q') (T' := T) (Q' := Q)
    rw [← cancel_mono ((pullbackDiagrams T' Q' (pullbackDiagrams T Q S : SSet.{u})).ι ≫
      (ihom B).map (pullbackDiagrams T Q S).ι), Category.assoc, hφ, reassoc_of% hψ,
      diagramSwap_comp_diagramSwap, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, ← map_comp_evalAt, reassoc_of% hφ,
      diagramSwap_comp_evalAt, Functor.map_comp]

end InfinityCat
