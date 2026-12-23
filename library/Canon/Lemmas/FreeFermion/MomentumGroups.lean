import Canon.Lemmas.FreeFermion.BallCube
import Canon.Lemmas.FreeFermion.RelativeBundlePhases

/-!
# Groups of bundles in negative degrees as phases

`KR^{-q}` and `K^{-q}` of a compact Hausdorff pair are the relative phases of the classes of
degree `q`.  For momentum space and for a point they are phases of a point, in the class of
degree `q - d`.

## Main results

* `FreeFermion.nonempty_higherKR`, `FreeFermion.nonempty_higherK`: compact pairs.
* `FreeFermion.nonempty_momentumKR`, `FreeFermion.nonempty_momentumK`: momentum space.
* `FreeFermion.nonempty_higherKR_point`, `FreeFermion.nonempty_higherK_point`: a point.
-/

namespace FreeFermion

open KTheory

/-- A Real ball is compact. -/
instance (p r : ℕ) : CompactSpace (RealSpace.ball p r).carrier :=
  inferInstanceAs (CompactSpace (UnitBall (Fin p ⊕ Fin r)))

/-- A Real ball is Hausdorff. -/
instance (p r : ℕ) : T2Space (RealSpace.ball p r).carrier :=
  inferInstanceAs (T2Space (UnitBall (Fin p ⊕ Fin r)))

/-- **`KR^{-q}` of a compact pair is the group of phases of the real class of degree `q`.** -/
theorem nonempty_higherKR (X : RealSpace) [CompactSpace X.carrier] [T2Space X.carrier]
    {Y : Set X.carrier} (hY : IsClosed Y) (hYc : Set.MapsTo X.conj Y Y) (q : ℕ) :
    Nonempty (higherKR q X Y hYc ≃+
      Phases (realClass (q : ZMod 8)) (momAct _ X.conj) Y) := by
  have : CompactSpace (X.prod (RealSpace.ball 0 q)).carrier :=
    inferInstanceAs (CompactSpace (X.carrier × (RealSpace.ball 0 q).carrier))
  have : T2Space (X.prod (RealSpace.ball 0 q)).carrier :=
    inferInstanceAs (T2Space (X.carrier × (RealSpace.ball 0 q).carrier))
  have hB : IsClosed (X.suspensionBoundary q Y) :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const).union (hY.preimage continuous_fst)
  obtain ⟨a⟩ := RealPhases.nonempty_relEquiv _ hB (X.mapsTo_suspensionBoundary q Y hYc)
  obtain ⟨b⟩ := nonempty_ballBaseEquiv (G := timeSymm 1)
    (finSumFinEquiv.symm : Fin (0 + q) ≃ Fin 0 ⊕ Fin q) (fun _ => 1) (RealSpace.ball 0 q).conj
    (fun v j => by
      rcases j with j | j
      · exact j.elim0
      · exact (RealSpace.ball_conj_inr 0 q v j).trans (by simp))
    X.conj (Y := Y) (Z := X.suspensionBoundary q Y) fun _ => Iff.rfl
  obtain ⟨c⟩ := descend_realClass X.conj_conj Y
    ((fun _ => (1 : ℤˣ)) ∘ (finSumFinEquiv.symm : Fin (0 + q) ≃ Fin 0 ⊕ Fin q)) 0
  exact ⟨a.symm.trans (b.trans (c.trans (congrSymm (congrArg realClass (by simp)) X.conj Y)))⟩

/-- **`K^{-q}` of a compact pair is the group of phases of the complex class of degree `q`.** -/
theorem nonempty_higherK (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] {Y : Set X}
    (hY : IsClosed Y) (q : ℕ) :
    Nonempty (higherK q X Y ≃+
      Phases (complexClass (q : ZMod 2)) (momAct _ (ContinuousMap.id X)) Y) := by
  have hB : IsClosed {z : X × UnitBall (Fin q) | ‖z.2.1‖ = 1 ∨ z.1 ∈ Y} :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const).union (hY.preimage continuous_fst)
  obtain ⟨a⟩ := ComplexPhases.nonempty_relEquiv (X × UnitBall (Fin q)) hB
  obtain ⟨b⟩ := nonempty_ballBaseEquiv (G := noSymm) (Equiv.refl (Fin q)) (fun _ => 1)
    (ContinuousMap.id _) (fun v j => by simp) (ContinuousMap.id X) (Y := Y)
    (Z := {z : X × UnitBall (Fin q) | ‖z.2.1‖ = 1 ∨ z.1 ∈ Y}) fun _ => Iff.rfl
  obtain ⟨c⟩ := descend_complexClass (ContinuousMap.id X) Y
    ((fun _ => (1 : ℤˣ)) ∘ Equiv.refl (Fin q)) 0
  exact ⟨a.symm.trans (b.trans (c.trans (congrSymm (congrArg complexClass (by simp)) _ Y)))⟩

/-- The Real groups of momentum space. -/
theorem nonempty_momentumKR (q d : ℕ) :
    Nonempty (momentumKR q d ≃+ PointPhases (realClass ((q : ZMod 8) - d))) := by
  obtain ⟨a⟩ := nonempty_higherKR (RealSpace.ball d 0) (Y := RealSpace.sphere d 0)
    (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const)
    (RealSpace.mapsTo_sphere d 0) q
  obtain ⟨b⟩ := nonempty_ballEquiv (G := realClass (q : ZMod 8)) (Equiv.sumEmpty _ _).symm
    (fun _ => -1) (RealSpace.ball d 0).conj
    (fun v j => by
      rcases j with j | j
      · exact (RealSpace.ball_conj_inl d 0 v j).trans (by simp)
      · exact j.elim0)
    (Z := RealSpace.sphere d 0) fun _ => Iff.rfl
  obtain ⟨c⟩ := flipPhases_realClass
    ((fun _ => (-1 : ℤˣ)) ∘ (Equiv.sumEmpty (Fin d) (Fin 0)).symm) (q : ZMod 8)
  exact ⟨a.trans (b.trans (c.trans (congrPoint (congrArg realClass
    (by simp [sub_eq_add_neg])))))⟩

/-- The complex groups of momentum space. -/
theorem nonempty_momentumK (q d : ℕ) :
    Nonempty (momentumK q d ≃+ PointPhases (complexClass ((q : ZMod 2) - d))) := by
  obtain ⟨a⟩ := nonempty_higherK (UnitBall (Fin d))
    (Y := {v : UnitBall (Fin d) | ‖v.1‖ = 1})
    (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const) q
  obtain ⟨b⟩ := nonempty_ballEquiv (G := complexClass (q : ZMod 2)) (Equiv.refl (Fin d))
    (fun _ => 1) (ContinuousMap.id _) (fun v j => by simp)
    (Z := {v : UnitBall (Fin d) | ‖v.1‖ = 1}) fun _ => Iff.rfl
  obtain ⟨c⟩ := flipPhases_complexClass ((fun _ => (1 : ℤˣ)) ∘ Equiv.refl (Fin d)) (q : ZMod 2)
  exact ⟨a.trans (b.trans (c.trans (congrPoint (congrArg complexClass
    (by simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two])))))⟩

/-- The groups `KR^{-q}` of a point. -/
theorem nonempty_higherKR_point (q : ℕ) :
    Nonempty (higherKR q RealSpace.point ∅ (Set.mapsTo_empty _ _) ≃+
      PointPhases (realClass (q : ZMod 8))) := by
  have : CompactSpace RealSpace.point.carrier := inferInstanceAs (CompactSpace PUnit.{1})
  have : T2Space RealSpace.point.carrier := inferInstanceAs (T2Space PUnit.{1})
  exact (nonempty_higherKR RealSpace.point isClosed_empty (Set.mapsTo_empty _ _) q).map fun a =>
    a.trans (congrAct (momAct_point _) ∅)

/-- The groups `K^{-q}` of a point. -/
theorem nonempty_higherK_point (q : ℕ) :
    Nonempty (higherK q PUnit.{1} ∅ ≃+ PointPhases (complexClass (q : ZMod 2))) :=
  (nonempty_higherK PUnit.{1} isClosed_empty q).map fun a =>
    a.trans (congrAct (momAct_point _) ∅)

end FreeFermion
