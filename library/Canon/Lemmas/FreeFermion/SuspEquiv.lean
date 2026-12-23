import Canon.Lemmas.FreeFermion.AlphaBeta
import Canon.Lemmas.FreeFermion.DoubleLoop

/-!
# The suspension isomorphism

The suspension is an isomorphism with the loop as inverse. Injectivity of the loop follows by
suspending once more in a second coordinate of equal signs and turning the square of the two.
-/

namespace FreeFermion

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X}
  {e : G.ι → ℤˣ}

/-- The identity between two names of the doubly extended action on a suspension. -/
lemma isMap_addTwo (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (Z : Set (X × SI)) :
    Data.IsMap
      (extAct (extSign (G.refl e) e) (suspAct (extAct (G.refl e) τ) (extSign (G.refl e) e))) Z
      (extAct (extSign (G.refl e) e) (extAct (G.refl e) (suspAct τ e))) Z
      (ContinuousMap.id _) :=
  ⟨fun i p => by
    rcases i with _ | i
    · rfl
    · exact (extAct_suspAct τ (G.refl e) e i p).symm, fun _ h => h⟩

/-- The identity between the names in the other direction. -/
lemma isMap_addTwo' (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (Z : Set (X × SI)) :
    Data.IsMap
      (extAct (extSign (G.refl e) e) (extAct (G.refl e) (suspAct τ e))) Z
      (extAct (extSign (G.refl e) e) (suspAct (extAct (G.refl e) τ) (extSign (G.refl e) e))) Z
      (ContinuousMap.id _) :=
  ⟨fun i p => by
    rcases i with _ | i
    · rfl
    · exact extAct_suspAct τ (G.refl e) e i p, fun _ h => h⟩

/-- The loop is injective. -/
theorem alpha_injective [CompactSpace X] (G : Symm) (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ)
    (Y : Set X) : Function.Injective (alpha G τ e Y) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  set f := extSign (G.refl e) e with hf
  set τ' := extAct (G.refl e) τ with hτ'
  set v := addTwo G (suspAct τ e) e (suspSet Y) u with hv
  set v₁ := Phases.map (ContinuousMap.id _) (isMap_addTwo τ e (suspSet Y)) v with hv₁
  have h₀ : Phases.map (ContinuousMap.id _) (isMap_suspExt τ' f f (suspSet Y)) v₁ =
      Phases.map (ContinuousMap.id _) (isMap_suspExtTwo τ e Y) v :=
    Phases.map_map _ _ _ _ _ v
  have hflipIn : Data.IsMap (extAct f (suspAct τ' f)) (suspSet Y) (extAct f (suspAct τ' f))
      (suspSet Y) (flipInner X) :=
    ⟨fun i p => by
      cases i
      · rfl
      · exact (isMap_flipInner τ' f Y).comm _ p, (isMap_flipInner τ' f Y).mapsTo⟩
  have hflip : Data.IsMap (suspAct (suspAct τ' f) f) (suspSet (suspSet Y))
      (suspAct (suspAct τ' f) f) (suspSet (suspSet Y))
      ((flipInner X).prodMap (ContinuousMap.id SI)) :=
    ⟨fun i p => Prod.ext ((isMap_flipInner τ' f Y).comm i p.1) rfl,
      fun p hp => hp.imp (fun h => (isMap_flipInner τ' f Y).mapsTo h) id⟩
  have h₁ : alpha (G.ext (G.refl e)) (suspAct τ' f) f (suspSet Y)
      (Phases.map (swapSquare X) (isMap_swapSquare τ' f f Y)
        (beta (G.ext (G.refl e)) (suspAct τ' f) f (suspSet Y) v₁)) = 0 := by
    rw [alpha_swap_beta, h₀, alpha_addTwo, hu, map_zero, map_zero, map_zero]
  rw [map_swapSquare τ' f Y hflip, map_beta _ hflipIn hflip, ← AddMonoidHom.comp_apply,
    alpha_comp_beta, AddMonoidHom.id_apply] at h₁
  have h₂ : v₁ = 0 := by
    have h := congrArg (Phases.map (flipInner X) hflipIn) h₁
    rw [map_zero, Phases.map_map _ _ _ _
      ⟨fun i p => by
          show flipInner X (flipInner X _) = _
          rw [flipInner_flipInner, ContinuousMap.comp_apply, flipInner_flipInner],
        fun p hp => hflipIn.mapsTo (hflipIn.mapsTo hp)⟩,
      Phases.map_id _ _ fun p => flipInner_flipInner p] at h
    exact h
  have h₃ : v = 0 := by
    have h := congrArg (Phases.map (ContinuousMap.id _) (isMap_addTwo' τ e (suspSet Y))) h₂
    rw [map_zero] at h
    have h' := Phases.map_map (ContinuousMap.id _) (ContinuousMap.id _)
      (isMap_addTwo τ e (suspSet Y)) (isMap_addTwo' τ e (suspSet Y))
      ⟨fun _ _ => rfl, fun _ hp => hp⟩ v
    exact (Phases.map_id _ _ (fun _ => rfl) v).symm.trans (h'.symm.trans h)
  exact (addTwo G (suspAct τ e) e (suspSet Y)).map_eq_zero_iff.1 h₃

/-- The suspension isomorphism. -/
noncomputable def suspEquiv [CompactSpace X] (G : Symm) (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ)
    (Y : Set X) : Phases (G.ext e) (extAct e τ) Y ≃+ Phases G (suspAct τ e) (suspSet Y) :=
  AddMonoidHom.toAddEquiv (beta G τ e Y) (alpha G τ e Y) alpha_comp_beta
    (AddMonoidHom.ext fun u => alpha_injective G τ e Y
      (DFunLike.congr_fun alpha_comp_beta (alpha G τ e Y u)))

end FreeFermion
