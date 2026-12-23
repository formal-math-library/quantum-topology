/-
Moves of stages forwards, one family of circles at a time.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesJoined
import Canon.Lemmas.Manifold.FamilyInverse

/-!
# Moves forwards

The moves of Heegaard diagrams in a three-manifold are isotopies of the manifold, isotopies and
handleslides of the circles on the Heegaard surface, and stabilisations in bends.  A move
forwards is one of these, never a destabilisation, and of the two families of circles only one
moves.

## Main definitions

* `FurtherProofs.KuperbergFramed.IsFamilyStep`: one family of circles moves.
* `FurtherProofs.KuperbergFramed.IsForwardStep L`: one move forwards, which keeps the set `L`
  if it is an isotopy of the manifold.

## Main results

* `FurtherProofs.KuperbergFramed.reflTransGen_of_systemsJoined`: stages on one surface with
  joined systems of circles are joined by moves of one family at a time.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.MOV.Stage HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M} {L : Set M.carrier}

/-- One family of circles moves by an isotopy or a handleslide on the placed surface, off the
basepoint, and the circles of the other family stay. -/
def IsFamilyStep (A B : Stage M) : Prop :=
  B.side = A.side ∧ ∃ e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B.diagram.Surface,
    B.map ∘ e = A.map ∧ e '' range A.diagram.w = range B.diagram.w ∧
      (range (fun i => range (e ∘ A.diagram.lower i)) = range (range ∘ B.diagram.lower) ∧
          (IsSmoothCircleIsotopy (range B.diagram.w) (fun i => e ∘ A.diagram.upper i)
              B.diagram.upper ∨
            IsSmoothHandleslide (range B.diagram.w) (fun i => e ∘ A.diagram.upper i)
              B.diagram.upper) ∨
        range (fun i => range (e ∘ A.diagram.upper i)) = range (range ∘ B.diagram.upper) ∧
          (IsSmoothCircleIsotopy (range B.diagram.w) (fun i => e ∘ A.diagram.lower i)
              B.diagram.lower ∨
            IsSmoothHandleslide (range B.diagram.w) (fun i => e ∘ A.diagram.lower i)
              B.diagram.lower))

/-- One move forwards: carrying along keeping the set `L`, a move of one family of circles, or a
stabilisation in a bend. -/
def IsForwardStep (L : Set M.carrier) (A B : Stage M) : Prop :=
  IsCarriedKeeping L A B ∨ IsFamilyStep A B ∨ IsBendStep A B

/-- Carrying along keeping a set can be undone. -/
theorem isCarriedKeeping_symm (h : IsCarriedKeeping L A B) : IsCarriedKeeping L B A := by
  obtain ⟨Ψ, φ, hΨ, h0, hL, hφ, hs, he⟩ := h
  refine ⟨fun t => (Ψ t).symm, φ.symm,
    fun p => _root_.Manifold.contMDiffAt_symm_family hΨ BoundarylessManifold.isInteriorPoint,
    fun x => ?_, fun t => ?_, isPointedDiffeomorphism_symm hφ, ?_, funext fun x => ?_⟩
  · exact (congrArg (Ψ 0).symm (h0 x)).symm.trans ((Ψ 0).symm_apply_apply x)
  · conv_lhs => rw [← hL t]
    simp [image_image]
  · rw [← hs]
    simp [image_image]
  · have h := congrFun he (φ.symm x)
    simp only [comp_apply, Diffeomorph.apply_symm_apply] at h
    simp [h]

variable {n : ℕ} {a a' b b' : Fin n → Circle → A.diagram.Surface}

/-- Stages of pairs with one lower system differ by a move of the upper ones. -/
theorem isFamilyStep_upper (h : A.IsSystemPair a b) (h' : A.IsSystemPair a b')
    (hs : IsSmoothCircleIsotopy (range A.diagram.w) b b' ∨
      IsSmoothHandleslide (range A.diagram.w) b b') : IsFamilyStep h.stage h'.stage :=
  ⟨rfl, sameSurface A.diagram, rfl, image_id _, .inl ⟨rfl, hs⟩⟩

/-- Stages of pairs with one upper system differ by a move of the lower ones. -/
theorem isFamilyStep_lower (h : A.IsSystemPair a b) (h' : A.IsSystemPair a' b)
    (hs : IsSmoothCircleIsotopy (range A.diagram.w) a a' ∨
      IsSmoothHandleslide (range A.diagram.w) a a') : IsFamilyStep h.stage h'.stage :=
  ⟨rfl, sameSurface A.diagram, rfl, image_id _, .inr ⟨rfl, hs⟩⟩

/-- **Stages on one surface with joined systems are joined by moves of one family at a time.** -/
theorem reflTransGen_of_systemsJoined (hA : IsSide A.side) (h : A.IsSystemPair a b)
    (h' : A.IsSystemPair a' b') (ha : SystemsJoined (range A.diagram.w) a a')
    (hb : SystemsJoined (range A.diagram.w) b b') :
    Relation.ReflTransGen IsFamilyStep h.stage h'.stage := by
  have hlo : ∀ x, A.map x ∈ closure A.side := fun x => (A.map_mem x).1
  have hup : ∀ x, A.map x ∈ A.sideᶜ := fun x => (A.map_mem x).2
  -- the lower circles move, the isotopy class of the upper ones stays
  have low : ∀ c, SystemsJoined (range A.diagram.w) a c →
      ∃ (b₁ : Fin n → Circle → A.diagram.Surface) (h₁ : A.IsSystemPair c b₁),
        IsSmoothCircleIsotopy (range A.diagram.w) b b₁ ∧
        Relation.ReflTransGen IsFamilyStep h.stage h₁.stage := by
    intro c hc
    induction hc with
    | refl => exact ⟨b, h, h.upper.isSmoothCircleIsotopy rfl, .refl⟩
    | @tail c c' _ hs ih =>
      obtain ⟨b₁, h₁, hiso, hj⟩ := ih
      obtain ⟨b₂, hiso₂, g, g', -, -⟩ := hasPartners_isAdmissible.upper A hA c c' b finite_empty
        h.card_eq (by simpa using h₁.lower) (by simpa using hs.2.1) (by simpa using h.upper)
        h₁.lower_bounds (h₁.lower_bounds.of_isSystemStep hlo hs) h.upper_bounds
      rw [union_empty] at hiso₂
      exact ⟨b₂, g', hiso₂, (hj.tail (isFamilyStep_upper h₁ g (.inl
        (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hiso) hiso₂)))).tail
          (isFamilyStep_lower g g' hs.2.2)⟩
  obtain ⟨b₁, h₁, hiso₁, hj₁⟩ := low a' ha
  -- then the upper circles move, the isotopy class of the lower ones stays
  have up : ∀ c, SystemsJoined (range A.diagram.w) b₁ c →
      ∃ (a₁ : Fin n → Circle → A.diagram.Surface) (g₁ : A.IsSystemPair a₁ c),
        IsSmoothCircleIsotopy (range A.diagram.w) a' a₁ ∧
        Relation.ReflTransGen IsFamilyStep h₁.stage g₁.stage := by
    intro c hc
    induction hc with
    | refl => exact ⟨a', h₁, h₁.lower.isSmoothCircleIsotopy rfl, .refl⟩
    | @tail c c' _ hs ih =>
      obtain ⟨a₁, g₁, hiso, hj⟩ := ih
      obtain ⟨a₂, hiso₂, g, g', -, -⟩ := hasPartners_isAdmissible.lower A hA c c' a' finite_empty
        h.card_eq (by simpa using g₁.upper) (by simpa using hs.2.1) (by simpa using h₁.lower)
        g₁.upper_bounds (g₁.upper_bounds.of_isSystemStep hup hs) h₁.lower_bounds
      rw [union_empty] at hiso₂
      exact ⟨a₂, g', hiso₂, (hj.tail (isFamilyStep_lower g₁ g (.inl
        (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hiso) hiso₂)))).tail
          (isFamilyStep_upper g g' hs.2.2)⟩
  obtain ⟨a₁, g₁, hiso, hj⟩ := up b' ((SystemsJoined.trans
    (Relation.ReflTransGen.single
      ⟨h₁.upper, h.upper, .inl (isSmoothCircleIsotopy_symm hiso₁)⟩) hb))
  exact (hj₁.trans hj).tail (isFamilyStep_lower g₁ h' (.inl (isSmoothCircleIsotopy_symm hiso)))

end FurtherProofs.KuperbergFramed

end
