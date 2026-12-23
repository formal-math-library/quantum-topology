/-
The maps of chains of steps in the local model.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelMatrices

/-!
# The maps of chains

The map of a chain of steps of the model is the composite of their maps.  A chain all of whose
walks go both ways commutes with the steps at the other crossings, and its degree is the sum of
those of its steps.

* `GlFoam.BraidModel.HasDegree`: the degree of a chain.
* `GlFoam.DrawnDiagram.IsBraidWord.chainMap`: the map.
* `GlFoam.DrawnDiagram.IsBraidWord.chainMap_append`: the map of a longer chain.
* `GlFoam.DrawnDiagram.IsBraidWord.chainMap_eq_of_agree`: chains that agree have one map.
* `GlFoam.DrawnDiagram.IsBraidWord.outerMap_chainMap`: naturality.
* `GlFoam.DrawnDiagram.IsBraidWord.chainMap_mem_part`: the degree.
-/

namespace GlFoam

open BraidModel

set_option maxSynthPendingDepth 3

namespace BraidModel

/-- The walk of a step goes along some edge and against one. -/
def Step.GoesBothWays (s : Step) : Prop :=
  (∃ e ∈ s.walk, e.2 = true) ∧ ∃ e ∈ s.walk, e.2 = false

instance (s : Step) : Decidable s.GoesBothWays :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The degrees of the steps of a chain add up to `δ`. -/
def HasDegree (N : ℕ) : List Step → List ℕ → ℤ → Prop
  | [], _, δ => δ = 0
  | s :: P, g, δ => ∃ d, 2 * d = s.cornerWeight g N - 2 * ((s.m : ℤ) * ((N : ℤ) - s.m)) ∧
      HasDegree N P (s.web g) (δ - d)

/-- The first chain fits when the longer one does. -/
theorem chainFits_append : ∀ {P Q : List Step} {g : List ℕ}, chainFits (P ++ Q) g = true →
    chainFits P g = true ∧ chainFits Q (lastWeb P g) = true
  | [], _, _, h => ⟨isWeb_of_chainFits h, h⟩
  | s :: P, Q, g, h => by
    obtain ⟨h₁, h₂⟩ := chainFits_append (P := P) (chainFits_tail (s := s) h)
    exact ⟨by simp [chainFits, h₁, isWeb_of_chainFits h, fits_of_chainFits (s := s) h], h₂⟩

/-- The web at the end of a longer chain. -/
theorem lastWeb_append : ∀ (P Q : List Step) (g : List ℕ),
    lastWeb (P ++ Q) g = lastWeb Q (lastWeb P g)
  | [], _, _ => rfl
  | s :: P, Q, g => lastWeb_append P Q (s.web g)

end BraidModel

namespace DrawnDiagram

namespace IsBraidWord

variable {D : DrawnDiagram} {c : Fin 4 → Fin D.numCrossings} (h : D.IsBraidWord c)
  (hD : D.IsUncoloured) (r : D.State) {N : ℕ}

variable (N)

/-- **The map of a chain.** -/
noncomputable def chainMap (s : Step) (P : List Step) {g : List ℕ}
    (hP : chainFits (s :: P) g = true) :
    StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (h.modelWeb hD r (isWeb_lastWeb hP)) :=
  (h.modelStack hD r s P hP).map (h.isDualWeb_modelWeb hD r _ N) (h.isDualWeb_modelWeb hD r _ N)

variable {N}

/-- A chain of one step. -/
theorem chainMap_singleton (s : Step) {g : List ℕ} (hP : chainFits [s] g = true) :
    h.chainMap hD r N s [] hP =
      haveI := h.neZero_edgeWalk (fits_of_chainFits hP)
      h.stepMap hD r N (isWeb_of_chainFits hP) (fits_of_chainFits hP) (isWeb_lastWeb hP) :=
  rfl

/-- A longer chain. -/
theorem chainMap_cons (s t : Step) (P : List Step) {g : List ℕ}
    (hP : chainFits (s :: t :: P) g = true) :
    h.chainMap hD r N s (t :: P) hP =
      haveI := h.neZero_edgeWalk (fits_of_chainFits hP)
      (h.chainMap hD r N t P (chainFits_tail hP)).comp
        (h.stepMap hD r N (isWeb_of_chainFits hP) (fits_of_chainFits hP)
          (isWeb_of_chainFits (chainFits_tail hP))) :=
  SlabFoam.map_stack _ _ _ _ _

/-- A longer chain, on an element. -/
theorem chainMap_cons_apply (s t : Step) (P : List Step) {g : List ℕ}
    (hP : chainFits (s :: t :: P) g = true)
    (x : StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP))) :
    h.chainMap hD r N s (t :: P) hP x =
      haveI := h.neZero_edgeWalk (fits_of_chainFits hP)
      h.chainMap hD r N t P (chainFits_tail hP)
        (h.stepMap hD r N (isWeb_of_chainFits hP) (fits_of_chainFits hP)
          (isWeb_of_chainFits (chainFits_tail hP)) x) :=
  LinearMap.congr_fun (h.chainMap_cons hD r s t P hP) x

/-- **A chain put after another.** -/
theorem chainMap_append (t : Step) (Q : List Step) : ∀ (s : Step) (P : List Step) {g : List ℕ}
    (hPQ : chainFits (s :: (P ++ t :: Q)) g = true),
    h.chainMap hD r N s (P ++ t :: Q) hPQ =
      (webEquiv (N := N) (h.modelWeb_congr hD r (lastWeb_append (s :: P) (t :: Q) g).symm
        (isWeb_lastWeb (chainFits_append (P := s :: P) hPQ).2) (isWeb_lastWeb hPQ))).toLinearMap ∘ₗ
        h.chainMap hD r N t Q (chainFits_append (P := s :: P) hPQ).2 ∘ₗ
          h.chainMap hD r N s P (chainFits_append (P := s :: P) hPQ).1
  | s, [], _, hPQ => (h.chainMap_cons hD r s t Q hPQ).trans (webEquiv_comp rfl _).symm
  | s, u :: P, _, hPQ => by
    have ih := chainMap_append t Q u P (chainFits_tail hPQ)
    refine (h.chainMap_cons hD r s u (P ++ t :: Q) hPQ).trans ?_
    rw [ih, LinearMap.comp_assoc, LinearMap.comp_assoc]
    exact congrArg (fun f => (webEquiv (N := N) _).toLinearMap ∘ₗ h.chainMap hD r N t Q _ ∘ₗ f)
      (h.chainMap_cons hD r s u P (chainFits_append (P := s :: u :: P) hPQ).1).symm

/-- **Chains that agree have one map.** -/
theorem chainMap_eq_of_agree (s : Step) (P : List Step) (s' : Step) (P' : List Step) {g : List ℕ}
    (hP : chainFits (s :: P) g = true) (hP' : chainFits (s' :: P') g = true)
    (hag : agree g (s :: P) (s' :: P') = true) (he : lastWeb (s' :: P') g = lastWeb (s :: P) g)
    (hb : ∀ t ∈ s :: P, ∃ x ∈ t.walk, x.2 = false)
    (hb' : ∀ t ∈ s' :: P', ∃ x ∈ t.walk, x.2 = false)
    (x : StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP))) :
    h.chainMap hD r N s P hP x =
      webEquiv (N := N) (h.modelWeb_congr hD r he (isWeb_lastWeb hP') (isWeb_lastWeb hP))
        (h.chainMap hD r N s' P' hP' x) := by
  have key : ∀ {Γ Γ' Δ : PlaneWeb} (e : Γ' = Δ) (V : SlabFoam Γ Δ) (W : SlabFoam Γ Γ')
      (i₀ : IsDualWeb N Γ) (i : IsDualWeb N Δ) (i' : IsDualWeb N Γ'),
      SlabFoam.colourMatrix N V = SlabFoam.colourMatrix N (e ▸ W) →
      ∀ x, V.map i₀ i x = webEquiv (N := N) e (W.map i₀ i' x) := by
    intro Γ Γ' Δ e V W i₀ i i' hm x
    subst e
    rw [SlabFoam.map_congr i₀ i (W := V) (W' := W) fun γ γ' _ _ => by rw [hm]]
    rfl
  exact key _ _ _ _ _ _ (h.colourMatrix_modelStack_eq hD r hP hP' hb hb' hag he _) x

variable {r' : D.State} {d : Fin D.numCrossings}

/-- **Chains are natural.** -/
theorem outerMap_chainMap (hd : ∀ i, c i ≠ d) (u : D.IsStepAt d r r') :
    ∀ (s : Step) (P : List Step) {g : List ℕ} (hP : chainFits (s :: P) g = true),
      (∀ t ∈ s :: P, t.GoesBothWays) →
      ∀ x : StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP)),
      h.outerMap hD r N hd u (isWeb_lastWeb hP) (h.chainMap hD r N s P hP x) =
        h.chainMap hD r' N s P hP (h.outerMap hD r N hd u (isWeb_of_chainFits hP) x) := by
  intro s P
  induction P generalizing s with
  | nil =>
    intro g hP hw x
    have := h.neZero_edgeWalk (fits_of_chainFits hP)
    exact h.outerMap_stepMap hD r hd u _ (fits_of_chainFits hP) (isWeb_lastWeb hP)
      (hw s List.mem_cons_self).1 (hw s List.mem_cons_self).2 x
  | cons t P ih =>
    intro g hP hw x
    have := h.neZero_edgeWalk (fits_of_chainFits hP)
    rw [chainMap_cons_apply, chainMap_cons_apply]
    refine (ih t (chainFits_tail hP) (fun v hv => hw v (List.mem_cons_of_mem _ hv)) _).trans ?_
    exact congrArg _ (h.outerMap_stepMap hD r hd u _ (fits_of_chainFits hP) _
      (hw s List.mem_cons_self).1 (hw s List.mem_cons_self).2 x)

/-- **The degree of a chain.** -/
theorem chainMap_mem_part : ∀ (s : Step) (P : List Step) {g : List ℕ}
    (hP : chainFits (s :: P) g = true) {δ : ℤ}, BraidModel.HasDegree N (s :: P) g δ →
    ∀ {j : ℤ} {x : StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP))},
      x ∈ StateSpace.part N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP)) j →
      h.chainMap hD r N s P hP x ∈
        StateSpace.part N ℤ (h.modelWeb hD r (isWeb_lastWeb hP)) (j + δ) := by
  intro s P
  induction P generalizing s with
  | nil =>
    intro g hP δ hδ j x hx
    have := h.neZero_edgeWalk (fits_of_chainFits hP)
    obtain ⟨d, hd, he⟩ := hδ
    obtain rfl : δ = d := sub_eq_zero.1 he
    exact h.stepMap_mem_part hD r _ (fits_of_chainFits hP) (isWeb_lastWeb hP) hd hx
  | cons t P ih =>
    intro g hP δ hδ j x hx
    have := h.neZero_edgeWalk (fits_of_chainFits hP)
    obtain ⟨d, hd, he⟩ := hδ
    rw [chainMap_cons_apply]
    have h₁ := h.stepMap_mem_part hD r (isWeb_of_chainFits hP) (fits_of_chainFits hP)
      (isWeb_of_chainFits (chainFits_tail hP)) hd hx
    rw [show j + δ = j + d + (δ - d) by ring]
    exact ih t (chainFits_tail hP) he h₁

end IsBraidWord

end DrawnDiagram

end GlFoam
