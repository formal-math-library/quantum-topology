/-
The map of homology of resolving a positive crossing.
-/
import Canon.Khovanov.Saddle
import Canon.Lemmas.Braid.ClosureDiagram.Skein
import Canon.Lemmas.Khovanov.SaddleMap
import Canon.Lemmas.Khovanov.Transverse.CarriedCycle

/-!
# Resolving a positive crossing

The chains with the `1`-smoothing at a crossing form a subcomplex, so taking the part with the
`0`-smoothing is a chain map onto the complex of the smoothed diagram.  At a positive crossing it
keeps the homological degree and lowers the quantum degree by one.

## Main results

* `FurtherTheory.KhovanovCycleClass.resolvePart_differential`: the chain map.
* `FurtherTheory.KhovanovCycleClass.exists_resolutionMap`: the map of homology.
* `FurtherTheory.KhovanovCycleClass.exists_letterResolutionMap`: the case of a letter of a braid
  word, followed by the relabelling onto the closure of the shorter word.
-/

namespace FurtherTheory.KhovanovCycleClass

open Diagram KhovanovB

universe u

variable (R : Type u) [CommRing R] {D : PD} (c : D.Crossing)

/-- The part with the `0`-smoothing at a crossing commutes with the differentials. -/
theorem resolvePart_differential (z : EnhancedState D → R) :
    differential R (D.resolve c false) (resolvePart R D c false z) =
      resolvePart R D c false (differential R D z) := by
  funext x
  rw [resolvePart_apply, differential_apply, differential_apply]
  have h : ∀ S : EnhancedState D, z S * (incidence D S x.lift : R) =
      if S.state c = false then z S * (incidence D S x.lift : R) else 0 := fun S => by
    cases hS : S.state c
    · simp
    · rw [incidence_eq_zero_of_state c hS x.lift_state_self]
      simp
  rw [Finset.sum_congr rfl fun S _ => h S,
    sum_ite_state_eq (fun S => z S * (incidence D S x.lift : R))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [resolvePart_apply, y.isResolveLift_lift.incidence_eq (isMergeSplit_of_isPlanar D.isPlanar) 1
    (fun k => if_neg fun h => Bool.false_ne_true h.1) x.isResolveLift_lift]
  simp

/-- The part with the `0`-smoothing keeps height and degree. -/
theorem resolvePart_mem_bracketPiece {z : EnhancedState D → R} {i j : ℤ}
    (hz : z ∈ bracketPiece R D i j) :
    resolvePart R D c false z ∈ bracketPiece R (D.resolve c false) i j := fun x hx => by
  rw [resolvePart_apply] at hx
  simpa [x.height_lift, x.qDegree_lift] using hz _ hx

/-- The signs of the crossings of a smoothed diagram, with directions kept. -/
theorem card_filter_sign_resolve {o : D.Orientation} {e : Bool}
    {o₀ : (D.resolve c e).Orientation} (ho : ∀ k r, o₀.out (k, r) = o.out (PD.skip c k, r))
    (hsc : D.sign o c = 1) (ε : ℤ) :
    (Finset.univ.filter fun d => D.sign o d = ε).card =
      (Finset.univ.filter fun k => (D.resolve c e).sign o₀ k = ε).card +
        if ε = 1 then 1 else 0 := by
  have hs : ∀ k, (D.resolve c e).sign o₀ k = D.sign o (PD.skip c k) := fun k => by
    simp only [PD.sign, ho]
    rfl
  have h : ((Finset.univ.filter fun d => D.sign o d = ε).erase c).card =
      (Finset.univ.filter fun k => (D.resolve c e).sign o₀ k = ε).card := by
    let f : (D.resolve c e).Crossing → D.Crossing := PD.skip c
    have hf : Function.Injective f := PD.skip_injective c
    rw [← Finset.card_image_of_injective _ hf]
    congr 1
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hne, hd⟩
      obtain ⟨k, hk⟩ := PD.exists_skip_eq c d hne
      exact ⟨k, (hs k).trans ((congrArg _ hk).trans hd), hk⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨PD.skip_ne c k, (hs k).symm.trans hk⟩
  rw [← h, Finset.card_erase_eq_ite]
  by_cases hε : ε = 1
  · subst hε
    have hc : c ∈ Finset.univ.filter fun d => D.sign o d = 1 := by simp [hsc]
    rw [if_pos hc, if_pos rfl]
    exact (Nat.sub_add_cancel (Finset.card_pos.2 ⟨c, hc⟩)).symm
  · rw [if_neg hε, if_neg (by simp [hsc, Ne.symm hε]), add_zero]

/-- **The map of a positive resolution.**  The class of a cycle goes to the class of its part with
the `0`-smoothing at the crossing, one quantum degree lower. -/
theorem exists_resolutionMap (o : D.Orientation) (o₀ : (D.resolve c false).Orientation)
    (ho : ∀ k r, o₀.out (k, r) = o.out (PD.skip c k, r)) (hsc : D.sign o c = 1) (i j : ℤ) :
    ∃ F : homology R D o i j →ₗ[R] homology R (D.resolve c false) o₀ i (j - 1),
      ∀ z : shiftedCycles R D o i j, ∃ z₀ : shiftedCycles R (D.resolve c false) o₀ i (j - 1),
        z₀.1 = resolvePart R D c false z.1 ∧
          F (cycleClass R D o i j z) = cycleClass R (D.resolve c false) o₀ i (j - 1) z₀ := by
  have hp := card_filter_sign_resolve c ho hsc 1
  have hn := card_filter_sign_resolve c ho hsc (-1)
  rw [if_pos rfl] at hp
  rw [if_neg (by decide), add_zero] at hn
  have key : ∀ I J I' J' : ℤ, I' = I → J' = J →
      ∃ F : bracketHomology R D I J →ₗ[R] bracketHomology R (D.resolve c false) I' J',
        ∀ z : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D I J),
          ∃ z₀ : ↥(LinearMap.ker (differential R (D.resolve c false)) ⊓
              bracketPiece R (D.resolve c false) I' J'),
            z₀.1 = resolvePart R D c false z.1 ∧
              F (Submodule.Quotient.mk z) = Submodule.Quotient.mk z₀ := by
    rintro I J I' J' rfl rfl
    refine ⟨Submodule.mapQ _ _ (LinearMap.restrict (resolvePart R D c false)
      (p := LinearMap.ker (differential R D) ⊓ bracketPiece R D I' J')
      (q := LinearMap.ker (differential R (D.resolve c false)) ⊓
        bracketPiece R (D.resolve c false) I' J') fun z hz => ⟨?_, resolvePart_mem_bracketPiece R c
          hz.2⟩) ?_, fun z => ⟨_, rfl, rfl⟩⟩
    · show differential R _ (resolvePart R D c false z) = 0
      rw [resolvePart_differential, LinearMap.mem_ker.1 hz.1, map_zero]
    · rintro z hz
      obtain ⟨y, hy, hdy⟩ := Submodule.mem_map.1 hz
      refine Submodule.mem_map.2 ⟨resolvePart R D c false y,
        resolvePart_mem_bracketPiece R c hy, ?_⟩
      rw [resolvePart_differential, hdy]
      rfl
  exact key _ _ _ _ (by rw [hn]) (by rw [hn, hp]; push_cast; ring)

/-- A relabelling that keeps the order of the crossings has sign `1` on every state. -/
theorem reorderSign_of_strictMono {n m : ℕ} (π : Fin n ≃ Fin m) (hπ : StrictMono π)
    (s : Fin n → Bool) : CubeRelabel.reorderSign π s = 1 := by
  unfold CubeRelabel.reorderSign CubeRelabel.inversions
  rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h => ?_), pow_zero]
  exact absurd (hπ h.1) (not_lt.2 h.2.2.2.le)

/-- **Resolving a positive letter of a braid word.**  There is a map from the homology of the
closure of `u ++ (k, true) :: t` to that of `u ++ t`, of quantum degree `-1`, that sends the class
of a cycle to the class of its part with the `0`-smoothing at the letter, and the class of the
all-`x` oriented resolution to that class. -/
theorem exists_letterResolutionMap {n : ℕ} (u t : List (Fin (n - 1) × Bool)) (k : Fin (n - 1))
    (i j : ℤ) :
    ∃ F : homology R (Braid.closureDiagram (u ++ (k, true) :: t)) (Braid.closureOrientation _) i j
        →ₗ[R] homology R (Braid.closureDiagram (u ++ t)) (Braid.closureOrientation _) i (j - 1),
      (∀ z, ∃ z', (∀ S, z'.1 (EnhancedState.isoEquiv (Braid.isIsoVia_resolve_mid u t k true) S) =
          resolvePart R (Braid.closureDiagram (u ++ (k, true) :: t))
            (Braid.midLetter u (k, true) t) false z.1 S) ∧
        F (cycleClass R _ _ i j z) = cycleClass R _ _ i (j - 1) z') ∧
      ∀ z z', z.1 = Pi.single ⟨(Braid.closureDiagram (u ++ (k, true) :: t)).seifertResolution
          (Braid.closureOrientation _), fun _ => true⟩ 1 →
        z'.1 = Pi.single ⟨(Braid.closureDiagram (u ++ t)).seifertResolution
          (Braid.closureOrientation _), fun _ => true⟩ 1 →
        F (cycleClass R _ _ i j z) = cycleClass R _ _ i (j - 1) z' := by
  set w := u ++ (k, true) :: t
  set D := Braid.closureDiagram w
  set o := Braid.closureOrientation w
  set c : D.Crossing := Braid.midLetter u (k, true) t
  have hsc : D.sign o c = 1 := by
    rw [Braid.sign_closureOrientation_eq_one_iff]
    exact congrArg Prod.snd (Braid.get_midLetter u (k, true) t)
  have hex := D.exists_isInduced o c
  rw [Braid.orientedState_midLetter] at hex
  obtain ⟨o₀, ho₀⟩ := hex
  have ho : ∀ m r, o₀.out (m, r) = o.out (PD.skip c m, r) := fun m r => ho₀.1 (m, r)
  set h := Braid.isIsoVia_resolve_mid u t k true
  have hout : ∀ d, (Braid.closureOrientation (u ++ t)).out d = (h.mapOrientation o₀).out d := by
    intro d
    obtain ⟨⟨m, r⟩, rfl⟩ := h.dartEquiv.surjective d
    rw [h.mapOrientation_out, PD.IsIsoVia.dartEquiv_apply, ho]
    show decide (r + 0 = 0 ∨ r + 0 = 3) = decide (r = 0 ∨ r = 3)
    rw [add_zero]
  obtain ⟨F₀, hF₀⟩ := exists_resolutionMap R c o o₀ ho hsc i j
  obtain ⟨g, hg⟩ := exists_homologyEquiv_of_isIsoVia R h o₀ (Braid.closureOrientation (u ++ t))
    hout i (j - 1)
  have hmono : StrictMono (finCongr (show w.length - 1 = (u ++ t).length by simp [w])) :=
    fun a b hab => hab
  have hnat : ∀ z : shiftedCycles R D o i j, ∃ z', (∀ S, z'.1 (EnhancedState.isoEquiv h S) =
      resolvePart R D c false z.1 S) ∧
      (g.toLinearMap.comp F₀) (cycleClass R D o i j z) =
        cycleClass R _ (Braid.closureOrientation (u ++ t)) i (j - 1) z' := fun z => by
    obtain ⟨z₀, hz₀, hF⟩ := hF₀ z
    obtain ⟨z', hz'⟩ := exists_shiftedCycles_carried h o₀ _ hout z₀
    refine ⟨z', fun S => ?_, ?_⟩
    · rw [hz']
      erw [reorderSign_of_strictMono _ hmono, Int.cast_one, one_mul]
      rw [← hz₀]
    · show g (F₀ _) = _
      rw [hF]
      exact hg z₀ z' hz'
  refine ⟨g.toLinearMap.comp F₀, hnat, fun z z' hz hz' => ?_⟩
  obtain ⟨z'', hz'', hF⟩ := hnat z
  refine hF.trans (congrArg _ (Subtype.ext (funext fun S' => ?_)))
  obtain ⟨S, rfl⟩ := (EnhancedState.isoEquiv h).surjective S'
  rw [hz'', hz', hz, resolvePart_apply,
    ← isoEquiv_allX_seifertResolution h o₀ (Braid.closureOrientation (u ++ t)) hout]
  have hc0 : D.seifertResolution o c = false := by simp [PD.seifertResolution, hsc]
  have hrest : (⟨D.seifertResolution o, fun _ => true⟩ : EnhancedState D).restrict c false =
      ⟨(D.resolve c false).seifertResolution o₀, fun _ => true⟩ := by
    have hs : (D.resolve c false).seifertResolution o₀ =
        fun m : (D.resolve c false).Crossing => D.seifertResolution o (PD.skip c m) :=
      funext fun m => by
      simp only [PD.seifertResolution, PD.sign, ho]
      rfl
    rw [hs]
    rfl
  by_cases hS : S = ⟨(D.resolve c false).seifertResolution o₀, fun _ => true⟩
  · subst hS
    erw [← hrest, EnhancedState.lift_restrict _ hc0, Pi.single_eq_same, Pi.single_eq_same]
  · refine (Pi.single_eq_of_ne (fun h' => hS ?_) _).trans
      (Pi.single_eq_of_ne (M := fun _ => R)
        (fun h' => hS ((EnhancedState.isoEquiv h).injective h')) (1 : R)).symm
    rw [← S.restrict_lift, h']
    exact hrest

end FurtherTheory.KhovanovCycleClass
