/-
A loop that keeps every crossing and every pigment is the identity.
-/
import Canon.Lemmas.FloerLinks.Monochrome.Cycle
import Canon.Lemmas.FloerLinks.Sweep.DiagramSlides
import Canon.Lemmas.FloerLinks.Sweep.DotScalar

/-!
# The value of a loop

A chain endomorphism of degree zero that is monotone at every crossing and carries the dot of
every piece to itself is diagonal on coloured resolutions.  At each resolution it is an integer
when the lattices are cyclic on classes that connect the colourings, steps with an entry keep the
integer, and the root value at the oriented resolution makes it one.

* `FloerLinks.Sweep.pigments_eq_of_dotValue`: dots tell pigments apart.
* `FloerLinks.Sweep.IsStepConnected`: the coloured resolutions are joined by steps.
* `FloerLinks.Sweep.exists_toFun_eq_zsmul`: a diagonal loop is one integer.
* `FloerLinks.Sweep.toFun_eq_id`: the map is the identity.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat FloerLinks.RootValue
open FloerLinks.Monochrome FloerLinks.ClassCyclic FloerLinks.Window

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D : DrawnDiagram} {d : ℤ}

/-- Equal dots come from equal pigments. -/
theorem pigments_eq_of_dotValue {x y : Coloured N D} {p q : D.Piece}
    (h : dotValue x p = dotValue y q) : pigments x p = pigments y q :=
  sum_X_injective (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) h)

/-- **The loop is diagonal.** -/
theorem eq_of_componentEntries_ne_zero {F : GradedChainMap N D D d}
    (hmark : ∀ c, IsMonotone (crossingDegree D c) (crossingDegree D c) F.component)
    (hdots : ∀ x y, componentEntries F x y ≠ 0 → ∀ p, dotValue x p = dotValue y p)
    {x y : Coloured N D} (h : componentEntries F x y ≠ 0) : x = y := by
  refine coloured_ext (by_contra fun hne => component_ne_zero h
    (eq_zero_of_ne hmark (stateDegree_of_componentEntries h) hne)) ?_
  exact funext fun p => pigments_eq_of_dotValue (hdots x y h p)

/-- A diagonal loop multiplies the vector of a class by its diagonal. -/
theorem stateVector_component {F : GradedChainMap N D D d}
    (hdiag : ∀ x y, componentEntries F x y ≠ 0 → x = y) (r : D.State)
    (v : StateSpace N ℤ (D.resolution r)) (γ : {γ // γ ∈ (D.resolution r).colourings N}) :
    stateVector N D r (F.component r r v) γ.1 =
      stateVector N D r v γ.1 * componentEntries F ⟨r, γ⟩ ⟨r, γ⟩ := by
  rw [stateVector_map, Finset.sum_eq_single γ (fun δ _ hδ => ?_) (by simp)]
  · rfl
  · rw [show mapEntries (F.component r r) δ γ = componentEntries F ⟨r, δ⟩ ⟨r, γ⟩ from rfl,
      show componentEntries F ⟨r, δ⟩ ⟨r, γ⟩ = 0 from by_contra fun hne =>
        hδ (eq_of_heq (Sigma.mk.inj (hdiag _ _ hne)).2), mul_zero]

/-- **At each resolution a diagonal loop of degree zero is an integer.** -/
theorem exists_int_component {F : GradedChainMap N D D 0}
    (hdiag : ∀ x y, componentEntries F x y ≠ 0 → x = y) (r : D.State)
    (hc : IsClassCyclic N (D.resolution r)) (hk : HasConnectedClasses N (D.resolution r)) :
    ∃ z : ℤ, F.component r r = z • LinearMap.id := by
  classical
  refine exists_int_eq_smul (D.hasIntegralSplitting_resolution N r) hc hk
    separatesColourings_univ (fun e _ => LinearMap.ext fun v => stateVector_injective
      (funext fun γ => ?_)) fun j x hx => ?_
  · by_cases hγ : (D.resolution r).IsColouring γ
    · have hdot : ∀ (w : StateSpace N ℤ (D.resolution r)) δ,
          stateVector N D r (dotMap (D.hasIntegralSplitting_resolution N r).covectorsSeparate e w)
            δ = stateVector N D r w δ *
              algebraMap _ _ (∑ i ∈ δ e, (MvPolynomial.X i : MvPolynomial (Fin N) ℤ)) := by
        intro w δ
        obtain ⟨u, rfl⟩ := classOfVector_surjective w
        rw [dotMap, StateSpace.matrixMap_classOfVector, stateVector_classOfVector,
          stateVector_classOfVector]
        exact Matrix.vecMul_diagonal _ _ _
      let g : {γ // γ ∈ (D.resolution r).colourings N} :=
        ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hdot,
        stateVector_component hdiag r _ g, stateVector_component hdiag r v g, hdot]
      exact mul_right_comm _ _ _
    · rw [eq_zero_of_mem_colourLattice (stateVector_mem _) hγ,
        eq_zero_of_mem_colourLattice (stateVector_mem _) hγ]
  · rw [component_apply F (rfl : D.stateDegree r = _) rfl]
    have hy : Pi.single (M := fun s : {s : D.State // D.stateDegree s = D.stateDegree r} =>
        StateSpace N ℤ (D.resolution s.1)) ⟨r, rfl⟩ x ∈
          D.chainPart N ℤ (D.stateDegree r) (j + D.stateShift N r) := by
      intro s _
      by_cases hs : s = ⟨r, rfl⟩
      · subst hs
        rw [Pi.single_eq_same]
        simpa using hx
      · rw [Pi.single_eq_of_ne hs]
        exact Submodule.zero_mem _
    simpa using F.shifts _ _ _ hy ⟨r, rfl⟩ (Set.mem_univ _)

/-- Some step with an entry leads from the one resolution to the other, or back. -/
def IsJoined (N : ℕ) (D : DrawnDiagram) (r r' : D.State) : Prop :=
  ∃ c, ∃ x y : Coloured N D, stepEntries N D c x y ≠ 0 ∧
    (x.1 = r ∧ y.1 = r' ∨ x.1 = r' ∧ y.1 = r)

/-- Every resolution with a colouring is joined to the oriented one. -/
def IsStepConnected (N : ℕ) (D : DrawnDiagram) : Prop :=
  ∀ x : Coloured N D, Relation.ReflTransGen (IsJoined N D) (orientedState D) x.1

/-- A diagonal that commutes with the steps agrees at the two ends of each. -/
theorem entries_eq_of_step (hD : D.IsUncoloured) {F : GradedChainMap N D D d}
    (hdiag : ∀ x y, componentEntries F x y ≠ 0 → x = y) {c : Fin D.numCrossings}
    {x y : Coloured N D} (h : stepEntries N D c x y ≠ 0) :
    componentEntries F x x = componentEntries F y y := by
  classical
  have e := congrFun (congrFun (componentEntries_comm F) x) y
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single x (fun w _ hw => by
      rw [show componentEntries F x w = 0 from by_contra fun hne => hw (hdiag _ _ hne).symm,
        zero_mul]) (by simp),
    Finset.sum_eq_single y (fun w _ hw => by
      rw [show componentEntries F w y = 0 from by_contra fun hne => hw (hdiag _ _ hne),
        mul_zero]) (by simp)] at e
  have hsum : (∑ e, stepEntries N D e) x y = stepEntries N D c x y := by
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_single c (fun e _ he => by_contra fun hne => ?_) (by simp)
    have h₁ := ((stepEntries_ne_zero_iff hD).1 h).1
    have h₂ := ((stepEntries_ne_zero_iff hD).1 hne).1
    rcases choices_of_step hD h₁ with h₀ | h₀ <;>
      have := congrArg Fin.val (h₂.1 c he.symm) <;> omega
  rw [hsum, mul_comm] at e
  exact mul_left_cancel₀ h e

/-- **A diagonal loop is one integer**, its root value. -/
theorem exists_toFun_eq_zsmul (hD : D.IsUncoloured) {F : GradedChainMap N D D 0}
    (hdiag : ∀ x y, componentEntries F x y ≠ 0 → x = y)
    (hc : ∀ r, IsClassCyclic N (D.resolution r))
    (hk : ∀ r, HasConnectedClasses N (D.resolution r)) (hconn : IsStepConnected N D) :
    ∃ z : ℤ, (∀ i, F.toFun i = z • LinearMap.id) ∧
      ∀ a, monochromeValue hD a (F.toFun 0) = z := by
  classical
  choose z hz using fun r => exists_int_component hdiag r (hc r) (hk r)
  have hentry : ∀ x : Coloured N D, componentEntries F x x = z x.1 := fun x => by
    show mapEntries (F.component x.1 x.1) x.2 x.2 = _
    rw [hz, mapEntries_zsmul, mapEntries_id]
    simp
  have hz₀ : ∀ x : Coloured N D, z x.1 = z (orientedState D) := fun x => by
    suffices hh : ∀ r, Relation.ReflTransGen (IsJoined N D) (orientedState D) r →
        z r = z (orientedState D) from hh _ (hconn x)
    intro r hr
    induction hr with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨c, u, w, hne, h'⟩ := h
      have e := entries_eq_of_step hD hdiag hne
      rw [hentry, hentry, Int.cast_inj] at e
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e.symm.trans ih
      · exact e.trans ih
  have key : ∀ r r' : D.State, ∀ v : StateSpace N ℤ (D.resolution r), F.component r r' v =
      z (orientedState D) • if h : r = r' then h ▸ v else 0 := by
    intro r r' v
    refine stateVector_injective (funext fun γ => ?_)
    by_cases hγ : (D.resolution r').IsColouring γ
    · let g : {γ // γ ∈ (D.resolution r').colourings N} :=
        ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
      by_cases hr : r = r'
      · subst hr
        rw [dif_pos rfl, map_zsmul, Pi.smul_apply, zsmul_eq_mul,
          stateVector_component hdiag r v g, hentry, hz₀ ⟨r, g⟩, mul_comm]
      · rw [dif_neg hr, stateVector_map _ v g, smul_zero, map_zero, Pi.zero_apply]
        refine Finset.sum_eq_zero fun δ _ => ?_
        rw [show mapEntries (F.component r r') δ g = componentEntries F ⟨r, δ⟩ ⟨r', g⟩ from rfl,
          show componentEntries F ⟨r, δ⟩ ⟨r', g⟩ = 0 from by_contra fun hne =>
            hr (congrArg Sigma.fst (hdiag _ _ hne)), mul_zero]
    · rw [eq_zero_of_mem_colourLattice (stateVector_mem _) hγ,
        eq_zero_of_mem_colourLattice (stateVector_mem _) hγ]
  have hF : ∀ i, F.toFun i = z (orientedState D) • LinearMap.id := fun i =>
    LinearMap.ext fun y => funext fun r' => by
      rw [toFun_apply_eq_sum, Finset.sum_eq_single r' (fun r _ hr => by
        rw [key, dif_neg fun e => hr (Subtype.ext e), smul_zero]) (by simp), key, dif_pos rfl]
      rfl
  refine ⟨z (orientedState D), hF, fun a => ?_⟩
  have e : ∀ w : ExtendedChain (N := N) (RatFunInt N) D 0,
      (z (orientedState D) • LinearMap.id : D.Chain N ℤ 0 →ₗ[SymPoly N ℤ] _).baseChange
        (RatFunInt N) w = z (orientedState D) • w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact (zsmul_zero _).symm
    | add u v hu hv => rw [map_add, hu, hv]; exact (zsmul_add u v _).symm
    | tmul b x =>
      rw [LinearMap.baseChange_tmul]
      exact map_zsmul (TensorProduct.mk (SymPoly N ℤ) (RatFunInt N) _ b) _ x
  rw [hF 0, monochromeValue, extendedMap, e, map_zsmul, monochromeFunctional_monochromeCycle,
    zsmul_eq_mul, mul_one]

/-- **The loop is the identity.**  A chain endomorphism of degree zero that is monotone at every
crossing, carries every dot to itself and has root value one at some pigment. -/
theorem toFun_eq_id (hD : D.IsUncoloured) {F : GradedChainMap N D D 0}
    (hmark : ∀ c, IsMonotone (crossingDegree D c) (crossingDegree D c) F.component)
    (hdots : ∀ x y, componentEntries F x y ≠ 0 → ∀ p, dotValue x p = dotValue y p)
    (hc : ∀ r, IsClassCyclic N (D.resolution r))
    (hk : ∀ r, HasConnectedClasses N (D.resolution r)) (hconn : IsStepConnected N D) (a : Fin N)
    (hroot : monochromeValue hD a (F.toFun 0) = 1) (i : ℤ) : F.toFun i = LinearMap.id := by
  obtain ⟨z, hF, hz⟩ := exists_toFun_eq_zsmul hD
    (fun x y h => eq_of_componentEntries_ne_zero hmark hdots h) hc hk hconn
  rw [hz] at hroot
  rw [hF i, show z = 1 by exact_mod_cast hroot, one_smul]

end FloerLinks.Sweep
