import Canon.Lemmas.InfinityCat.AbelianCones.ApexCone
import Canon.Lemmas.InfinityCat.AbelianCones.Simplex
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# Coherent diagrams on the cone on a simplex

A coherent diagram on the vertices of the cone on a simplex is the same as a coherent diagram on
the simplex together with values on the chains of paths from the apex, compatible with the
simplicial operators and with composition.

## Main results

* `CoherentNerve.exists_coneDiagram`: the diagram with given values;
* `CoherentNerve.coneDiagram_functor_ext`: simplicial functors on the cone agree once they agree
  on the simplex and on the chains from the apex.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {n : ℕ}
  {obj : Level.{v} (n + 1) → C}

/-- Pushing a chain of the simplex up and down again. -/
theorem push_belowApex_aboveApex {i j : Level.{v} n} {d : SimplexCategoryᵒᵖ}
    (t : (Chains i j).obj d) :
    (Chains.push (belowApex n) (Chains.push (aboveApex n) t) : (Chains i j).obj d) = t :=
  Chains.ext fun l => by
    change belowApex n '' (aboveApex n '' _) = _
    rw [← Set.image_comp]
    exact Set.image_id _

/-- No chain goes from above the apex to the apex. -/
theorem false_of_chain_to_apex {i : Level.{v} n} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (aboveApex n i) (apex n)).obj d) : False :=
  Fin.succ_ne_zero i.down
    (congrArg ULift.down (le_antisymm (Chains.le_of_chain s) (apex_le _)))

/-- A coherent diagram on the cone with a given diagram on the simplex and given values on the
chains from the apex. -/
theorem exists_coneDiagram (T : Diagram fun i => obj (aboveApex n i))
    (h : ∀ (j : Level.{v} n) (d : SimplexCategoryᵒᵖ),
      (Chains (apex n) (aboveApex n j)).obj d →
        (sHom (obj (apex n)) (obj (aboveApex n j))).obj d)
    (h_map : ∀ (j : Level.{v} n) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
      (s : (Chains (apex n) (aboveApex n j)).obj d),
      h j d' ((Chains _ _).map θ s) = (sHom _ _).map θ (h j d s))
    (h_comp : ∀ (i j : Level.{v} n) (d : SimplexCategoryᵒᵖ)
      (s : (Chains (apex n) (aboveApex n i)).obj d) (t : (Chains i j).obj d),
      h j d (Chains.comp s (Chains.push (aboveApex n) t)) = sComp (h i d s) (T.app i j d t)) :
    ∃ F : Diagram obj, (∀ (i j : Level.{v} n) (d : SimplexCategoryᵒᵖ) (t : (Chains i j).obj d),
        F.app (aboveApex n i) (aboveApex n j) d (Chains.push (aboveApex n) t) = T.app i j d t) ∧
      ∀ (j : Level.{v} n) (d : SimplexCategoryᵒᵖ) (s : (Chains (apex n) (aboveApex n j)).obj d),
        F.app (apex n) (aboveApex n j) d s = h j d s := by
  let F : ∀ a b : Fin (n + 2), ∀ d : SimplexCategoryᵒᵖ,
      (Chains (J := Level.{v} (n + 1)) ⟨a⟩ ⟨b⟩).obj d → (sHom (obj ⟨a⟩) (obj ⟨b⟩)).obj d :=
    Fin.cases
      (Fin.cases (fun d _ => sId (obj (apex n)) d) fun j d s => h ⟨j⟩ d s)
      fun i => Fin.cases (fun _ s => (false_of_chain_to_apex (i := ⟨i⟩) s).elim)
        fun j d s => T.app ⟨i⟩ ⟨j⟩ d (Chains.push (belowApex n) s)
  have F₁ : ∀ (i j : Level.{v} n) (d : SimplexCategoryᵒᵖ) (t : (Chains i j).obj d),
      F (aboveApex n i).down (aboveApex n j).down d (Chains.push (aboveApex n) t) =
        T.app i j d t := fun i j d t =>
    congrArg (T.app i j d) (push_belowApex_aboveApex t)
  refine ⟨
    { app := fun a b d s => F a.down b.down d s
      app_map := ?_
      app_id := ?_
      app_comp := ?_ }, F₁, fun j d s => rfl⟩
  · intro a b d d' θ s
    rcases eq_apex_or_aboveApex a with rfl | ⟨i, rfl⟩
    · rcases eq_apex_or_aboveApex b with rfl | ⟨j, rfl⟩
      · change sId (obj (apex n)) d' = (sHom _ _).map θ (sId (obj (apex n)) d)
        rw [← constSimplex_id, ← constSimplex_id, map_constSimplex]
      · exact h_map ⟨j⟩ θ s
    · rcases eq_apex_or_aboveApex b with rfl | ⟨j, rfl⟩
      · exact (false_of_chain_to_apex s).elim
      · exact (congrArg (T.app ⟨i⟩ ⟨j⟩ d') (Chains.ext fun _ => rfl)).trans
          (T.app_map ⟨i⟩ ⟨j⟩ θ (Chains.push (belowApex n) s))
  · intro a d
    rcases eq_apex_or_aboveApex a with rfl | ⟨i, rfl⟩
    · rfl
    · exact (congrArg (T.app ⟨i⟩ ⟨i⟩ d) (Chains.eq_id _)).trans (T.app_id ⟨i⟩ d)
  · intro a c b d s t
    rcases eq_apex_or_aboveApex c with rfl | ⟨e, rfl⟩
    · rcases eq_apex_or_aboveApex a with rfl | ⟨i, rfl⟩
      · obtain rfl := Chains.eq_id s
        exact (congrArg (F _ _ d) (Chains.id_comp t)).trans (sId_comp _).symm
      · exact (false_of_chain_to_apex s).elim
    · rcases eq_apex_or_aboveApex b with rfl | ⟨j, rfl⟩
      · exact (false_of_chain_to_apex t).elim
      · rw [← push_aboveApex_belowApex t]
        rcases eq_apex_or_aboveApex a with rfl | ⟨i, rfl⟩
        · exact (h_comp ⟨e⟩ ⟨j⟩ d s _).trans (congrArg (sComp _) (F₁ _ _ d _).symm)
        · rw [← push_aboveApex_belowApex s]
          have hu : ∀ (p : (Chains (⟨i⟩ : Level.{v} n) ⟨e⟩).obj d)
              (q : (Chains (⟨e⟩ : Level.{v} n) ⟨j⟩).obj d),
              Chains.comp (Chains.push (aboveApex n) p) (Chains.push (aboveApex n) q) =
                Chains.push (aboveApex n) (Chains.comp p q) := fun p q =>
            Chains.ext fun l => (Set.image_union _ _ _).symm
          exact (congrArg (F _ _ d) (hu _ _)).trans ((F₁ ⟨i⟩ ⟨j⟩ d _).trans
            ((T.app_comp ⟨i⟩ ⟨e⟩ ⟨j⟩ d _ _).trans
              (congrArg₂ sComp (F₁ _ _ d _) (F₁ _ _ d _)).symm))

/-- Simplicial functors on a cone agree once they agree on the simplex and on the chains from the
apex. -/
theorem coneDiagram_functor_ext
    {S S' : EnrichedFunctor SSet.{v} (SimplicialThickening (Level.{v} (n + 1))) C}
    (h₀ : S.obj ⟨apex n⟩ = S'.obj ⟨apex n⟩)
    (h₁ : (SimplicialThickening.functor (aboveApex n)).comp SSet S =
      (SimplicialThickening.functor (aboveApex n)).comp SSet S')
    (h₂ : ∀ (j : Level.{v} n) (d : SimplexCategoryᵒᵖ)
      (s : (Chains (apex n) (aboveApex n j)).obj d),
      (⟨_, _, (S.map ⟨apex n⟩ ⟨aboveApex n j⟩).app d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
        ⟨_, _, (S'.map ⟨apex n⟩ ⟨aboveApex n j⟩).app d s⟩) : S = S' := by
  refine enrichedFunctor_ext_of_sigma fun a b d s => ?_
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rcases eq_apex_or_aboveApex a with rfl | ⟨i, rfl⟩
  · rcases eq_apex_or_aboveApex b with rfl | ⟨j, rfl⟩
    · obtain rfl := Chains.eq_id s
      rw [map_app_chainsId, map_app_chainsId]
      exact congrArg (fun X => (⟨X, X, sId X d⟩ : Σ X Y : C, (sHom X Y).obj d)) h₀
    · exact h₂ ⟨j⟩ d s
  · rcases eq_apex_or_aboveApex b with rfl | ⟨j, rfl⟩
    · exact (false_of_chain_to_apex s).elim
    · rw [← push_aboveApex_belowApex s]
      exact congrArg (fun G : EnrichedFunctor SSet.{v} (SimplicialThickening (Level.{v} n)) C =>
        (⟨_, _, (G.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app d (Chains.push (belowApex n) s)⟩ :
          Σ X Y : C, (sHom X Y).obj d)) h₁

end CoherentNerve
