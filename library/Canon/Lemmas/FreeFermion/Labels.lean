import Canon.Lemmas.FreeFermion.MomentumCube
import Canon.Lemmas.FreeFermion.Descent

/-!
# Cartan labels and the classes by degree

The generators of a Cartan label are those of the class of its degree, so its momentum phases are
phases of a point in the shifted degree.

## Main results

* `FreeFermion.momentumPhases_real`, `FreeFermion.momentumPhases_complex`: the descent to a point.
-/

namespace FreeFermion

open AltlandZirnbauer

variable {G G' : Symm} {L : CartanLabel} {X : Type} [TopologicalSpace X]

/-- A bijection of generators keeping all signs gives an isomorphism of phases. -/
noncomputable def renameEquiv (e : G'.ι ≃ G.ι) (hanti : ∀ k, G.anti (e k) = G'.anti k)
    (hc : ∀ k, G.c (e k) = G'.c k) (hsq : ∀ k, G.sq (e k) = G'.sq k)
    (hrel : ∀ k l, G.rel (e k) (e l) = G'.rel k l) (τ : C(X, X)) (Y : Set X) :
    Phases G (momAct G τ) Y ≃+ Phases G' (momAct G' τ) Y :=
  Change.equiv
    (Change.relabel (G := G) (G' := G') e hanti hsq hrel)
    (Change.relabel (G := G') (G' := G) e.symm
      (fun k => by rw [← hanti, e.apply_symm_apply])
      (fun k => by rw [← hsq, e.apply_symm_apply])
      (fun k l => by rw [← hrel, e.apply_symm_apply, e.apply_symm_apply]))
    (Change.respects_relabel_momAct _ _ _ _ hc τ)
    (Change.respects_relabel_momAct _ _ _ _ (fun k => by rw [← hc, e.apply_symm_apply]) τ)
    (fun R i => congrArg R.U (e.apply_symm_apply i))
    (fun R i => congrArg R.U (e.symm_apply_apply i))

/-- The generator of a class with time reversal alone. -/
def timeGen {a : ℤˣ} (hT : L.timeReversalSquare = some a) (hC : L.particleHoleSquare = none)
    (hL : L ≠ .AIII) : (timeSymm a).ι ≃ (labelSymm L).ι where
  toFun _ := Sum.inl ⟨a, hT⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    rintro (⟨ε, h⟩ | ⟨ε, h⟩ | ⟨h⟩)
    · exact congrArg Sum.inl (Subtype.ext (Option.some_injective _ (hT.symm.trans h)))
    · exact absurd (hC.symm.trans h) (by simp)
    · exact absurd h.down hL

/-- The generator of a class with particle-hole conjugation alone. -/
def chargeGen {b : ℤˣ} (hT : L.timeReversalSquare = none) (hC : L.particleHoleSquare = some b)
    (hL : L ≠ .AIII) : (chargeSymm b).ι ≃ (labelSymm L).ι where
  toFun _ := Sum.inr (Sum.inl ⟨b, hC⟩)
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    rintro (⟨ε, h⟩ | ⟨ε, h⟩ | ⟨h⟩)
    · exact absurd (hT.symm.trans h) (by simp)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Option.some_injective _ (hC.symm.trans h)))
    · exact absurd h.down hL

/-- The generators of a class with both symmetries. -/
def bothGen {a b : ℤˣ} (hT : L.timeReversalSquare = some a) (hC : L.particleHoleSquare = some b)
    (hL : L ≠ .AIII) : (bothSymm a b).ι ≃ (labelSymm L).ι where
  toFun i := bif i then Sum.inl ⟨a, hT⟩ else Sum.inr (Sum.inl ⟨b, hC⟩)
  invFun i := i.elim (fun _ => true) fun _ => false
  left_inv i := by cases i <;> rfl
  right_inv := by
    rintro (⟨ε, h⟩ | ⟨ε, h⟩ | ⟨h⟩)
    · exact congrArg Sum.inl (Subtype.ext (Option.some_injective _ (hT.symm.trans h)))
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Option.some_injective _ (hC.symm.trans h)))
    · exact absurd h.down hL

/-- The phases of a label with time reversal alone. -/
noncomputable def timeLabelEquiv {a : ℤˣ} (hT : L.timeReversalSquare = some a)
    (hC : L.particleHoleSquare = none) (hL : L ≠ .AIII) (τ : C(X, X)) (Y : Set X) :
    Phases (labelSymm L) (momAct _ τ) Y ≃+ Phases (timeSymm a) (momAct _ τ) Y :=
  renameEquiv (timeGen hT hC hL) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) τ Y

/-- The phases of a label with particle-hole conjugation alone. -/
noncomputable def chargeLabelEquiv {b : ℤˣ} (hT : L.timeReversalSquare = none)
    (hC : L.particleHoleSquare = some b) (hL : L ≠ .AIII) (τ : C(X, X)) (Y : Set X) :
    Phases (labelSymm L) (momAct _ τ) Y ≃+ Phases (chargeSymm b) (momAct _ τ) Y :=
  renameEquiv (chargeGen hT hC hL) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    τ Y

/-- The phases of a label with both symmetries. -/
noncomputable def bothLabelEquiv {a b : ℤˣ} (hT : L.timeReversalSquare = some a)
    (hC : L.particleHoleSquare = some b) (hL : L ≠ .AIII) (τ : C(X, X)) (Y : Set X) :
    Phases (labelSymm L) (momAct _ τ) Y ≃+ Phases (bothSymm a b) (momAct _ τ) Y :=
  renameEquiv (bothGen hT hC hL) (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl)
    (fun i => by cases i <;> rfl) (fun _ _ => rfl) τ Y

/-- The phases of a real label are those of the class of its degree. -/
theorem labelPhases_real {s : ZMod 8} (h : L.degree = Sum.inl s) (τ : C(X, X)) (Y : Set X) :
    Nonempty (Phases (labelSymm L) (momAct _ τ) Y ≃+ Phases (realClass s) (momAct _ τ) Y) := by
  rcases L with _ | _ | r
  · cases h
  · cases h
  cases r <;> cases h
  exacts [⟨timeLabelEquiv rfl rfl (by simp) τ Y⟩, ⟨bothLabelEquiv rfl rfl (by simp) τ Y⟩,
    ⟨chargeLabelEquiv rfl rfl (by simp) τ Y⟩, ⟨bothLabelEquiv rfl rfl (by simp) τ Y⟩,
    ⟨timeLabelEquiv rfl rfl (by simp) τ Y⟩, ⟨bothLabelEquiv rfl rfl (by simp) τ Y⟩,
    ⟨chargeLabelEquiv rfl rfl (by simp) τ Y⟩, ⟨bothLabelEquiv rfl rfl (by simp) τ Y⟩]

/-- The phases of a complex label are those of the class of its degree. -/
theorem labelPhases_complex {s : ZMod 2} (h : L.degree = Sum.inr s) (τ : C(X, X)) (Y : Set X) :
    Nonempty (Phases (labelSymm L) (momAct _ τ) Y ≃+ Phases (complexClass s) (momAct _ τ) Y) := by
  rcases L with _ | _ | r
  · cases h
    have none : ∀ i : (labelSymm .A).ι, False := by
      rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
      exacts [Option.some_ne_none _ h.symm, Option.some_ne_none _ h.symm,
        CartanLabel.noConfusion h.down]
    exact ⟨renameEquiv (G' := noSymm)
      ⟨fun i => i.elim, fun i => (none i).elim, fun i => i.elim, fun i => (none i).elim⟩
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) τ Y⟩
  · cases h
    exact ⟨renameEquiv (G' := chiralSymm)
      ⟨fun _ => Sum.inr (Sum.inr ⟨rfl⟩), fun _ => (), fun _ => rfl, fun i => by
          rcases i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h⟩
          · simp [CartanLabel.timeReversalSquare] at h
          · simp [CartanLabel.particleHoleSquare] at h
          · rfl⟩
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) τ Y⟩
  · cases r <;> cases h

/-- The momentum phases of a real label are phases of a point. -/
theorem momentumPhases_real {s : ZMod 8} (h : L.degree = Sum.inl s) (d : ℕ) :
    Nonempty (MomentumPhases L d ≃+ PointPhases (realClass (s - (d : ZMod 8)))) := by
  obtain ⟨f⟩ := labelPhases_real h (cubeNeg d) (cubeBoundary d)
  obtain ⟨g⟩ := cubePhases_realClass s d
  exact ⟨(momentumCubeEquiv L d).trans (f.trans g)⟩

/-- The momentum phases of a complex label are phases of a point. -/
theorem momentumPhases_complex {s : ZMod 2} (h : L.degree = Sum.inr s) (d : ℕ) :
    Nonempty (MomentumPhases L d ≃+ PointPhases (complexClass (s - (d : ZMod 2)))) := by
  obtain ⟨f⟩ := labelPhases_complex h (cubeNeg d) (cubeBoundary d)
  obtain ⟨g⟩ := cubePhases_complexClass s d
  exact ⟨(momentumCubeEquiv L d).trans (f.trans g)⟩

end FreeFermion
