/-
The factors by which the maps of moves, flat pieces and isotopies multiply root values.
-/
import Canon.Lemmas.FloerLinks.Monochrome.Transport
import Canon.Lemmas.FloerLinks.RootValue.Entries
import Canon.Lemmas.FloerLinks.RootValue.Unit
import Canon.Lemmas.FloerLinks.RootValue.Values
import Canon.Lemmas.FoamCategories.Reidemeister.NormalizedMaps

/-!
# Root values after elementary maps

A map made of pieces in a disc in which its source has no crossing joins no resolution but the
oriented one to the oriented resolution of its target.  So the root value after it is the root
value before it times a power of the value of a sphere, for a normalised move, for a flat piece
and for the trace of an isotopy.  An integer by which two such maps differ up to homotopy is
therefore one.

## Main results

* `FloerLinks.RootValue.component_eq_zero_of_source`,
  `FloerLinks.RootValue.component_eq_zero_of_target`: no other component at the oriented
  resolutions.
* `FloerLinks.RootValue.rootRatio_toFun_of_foam`: one foam without decorations.
* `FloerLinks.RootValue.rootRatio_toFun_of_isTracingMap`: isotopies of the plane.
* `FloerLinks.RootValue.eq_one_of_rootRatio`: the integer is one.
-/

namespace FloerLinks.RootValue

open GlFoam GlFoam.Triangulation FoamCat LinkPoly.FoamEvaluation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {m : ℕ} {f : GradedChainMap N D D' d}
  {U : Set (ℝ × ℝ)}

/-- The oriented resolutions agree at the crossings outside. -/
theorem sameOuter_orientedState :
    SameOuter D D' m (orientedState D) (orientedState D') :=
  fun _ _ _ _ => rfl

/-- The oriented resolution is oriented inside a disc. -/
theorem innerState_orientedState (i : ℕ) : innerState D m (orientedState D) i = 0 := by
  simp [innerState, orientedState]

/-- Without crossings inside the source, nothing but the oriented resolution reaches the oriented
resolution. -/
theorem component_eq_zero_of_source
    (hloc : ∀ r r', ¬SameOuter D D' m r r' → f.component r r' = 0) (hm : D.numCrossings = m)
    (hle : m ≤ D'.numCrossings) {r : D.State} (hr : r ≠ orientedState D) :
    f.component r (orientedState D') = 0 := by
  refine hloc _ _ fun h => hr (funext fun c => Fin.ext ?_)
  exact h c ⟨c, by omega⟩ rfl (by omega)

/-- Without crossings inside the target, the oriented resolution reaches nothing but the oriented
resolution. -/
theorem component_eq_zero_of_target
    (hloc : ∀ r r', ¬SameOuter D D' m r r' → f.component r r' = 0) (hm : D'.numCrossings = m)
    (hle : m ≤ D.numCrossings) {r' : D'.State} (hr : r' ≠ orientedState D') :
    f.component (orientedState D) r' = 0 := by
  refine hloc _ _ fun h => hr (funext fun c => Fin.ext ?_)
  exact (h ⟨c, by omega⟩ c rfl (show (c : ℕ) < m by omega)).symm

/-- A map made of pieces in a disc has this shape. -/
theorem component_eq_zero_of_isLocalMapWith
    {terms : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (h : IsLocalMapWith U m terms f) :
    ∀ r r', ¬SameOuter D D' m r r' → f.component r r' = 0 :=
  fun r r' => (h r r').1

/-- The foam between the oriented resolutions of a normalised map. -/
theorem exists_foam_of_isNormalized {through : Prop} (h : IsNormalized U m through f) :
    ∃ (T : LocalTerm N)
      (W : FoamBetween (D.resolution (orientedState D)) (D'.resolution (orientedState D'))),
      T.IsDiscs through ∧ T.IsRealizedBy U W ∧
        f.component (orientedState D) (orientedState D') = StateSpace.foamMap N ℤ W := by
  obtain ⟨T, hT, h⟩ := h
  exact ⟨T, (h _ _ innerState_orientedState innerState_orientedState sameOuter_orientedState).imp
    fun W hW => ⟨hT, hW⟩⟩

/-- Without dots there are no decorations. -/
theorem decoration_eq_one_of_hasDots {Γ Γ' : PlaneWeb} {W : FoamBetween Γ Γ'}
    {dots : List (((ℝ × ℝ) × ℝ) × ℕ)} (h : HasDots W dots) (hd : dots = [])
    (g : Facet W.vertex) : W.decoration g = 1 := by
  obtain ⟨site, -, hdec⟩ := h
  subst hd
  refine Subtype.ext ((hdec g).trans ?_)
  simp

variable {W : FoamBetween (D.resolution (orientedState D)) (D'.resolution (orientedState D'))}

/-- **One foam without decorations.**  When no other resolution reaches the oriented one and every
facet of the foam reaches the top, the ratio is multiplied by a power of the value of a sphere. -/
theorem rootRatio_toFun_of_foam (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (hloc : ∀ r r', ¬SameOuter D D' m r r' → f.component r r' = 0) (hm : D.numCrossings = m)
    (hle : m ≤ D'.numCrossings)
    (hcomp : f.component (orientedState D) (orientedState D') = StateSpace.foamMap N ℤ W)
    (hW : ∀ g, W.thickness g = 1) (htop : ∀ g, ∃ e, W.toFoam.facet (W.topSide e).1 = g)
    (hd : ∀ g, W.decoration g = 1) (a : Fin N) (x : D.Chain N ℤ 0) :
    rootRatio D' a (f.toFun 0 x) =
      sphereRoot a ^ ((eulerChar W.vertex Finset.univ +
        (D'.resolution (orientedState D')).circlesOf Finset.univ -
        (D.resolution (orientedState D)).circlesOf Finset.univ) / 2) * rootRatio D a x := by
  rw [← foamRoot_of_undecorated W hW hd]
  refine rootRatio_toFun_of_top a (fun r _ hr v => ?_) (fun v => ?_) x
  · rw [component_eq_zero_of_source hloc hm hle hr, LinearMap.zero_apply, map_zero]
    rfl
  · rw [hcomp]
    exact stateVector_foamMap_of_top hD hD' hW htop a v

/-- **Isotopies of the plane.**  The sign of a renumbering is one at the oriented resolution. -/
theorem rootRatio_toFun_of_isTracingMap {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {f : GradedChainMap N D D' 0}
    (h : IsTracingMap ψ σ f) : ∃ W : FoamBetween (D.resolution (orientedState D))
        (D'.resolution (orientedState D')), IsTraceFoam ψ W ∧
      ∀ (hW : ∀ g, W.thickness g = 1), (∀ g, ∃ e, W.toFoam.facet (W.topSide e).1 = g) →
        ∀ (a : Fin N) (x : D.Chain N ℤ 0),
          rootRatio D' a (f.toFun 0 x) = foamRoot W hW a * rootRatio D a x := by
  obtain ⟨hD, hD', -, hc⟩ := h
  obtain ⟨W, htr, hcomp⟩ := (hc (orientedState D) (orientedState D')).2 fun _ => rfl
  have hsign : renumberSign σ (orientedState D) = 1 := by
    simp [renumberSign, orientedState]
  rw [hsign, one_smul] at hcomp
  refine ⟨W, htr, fun hW htop a x => rootRatio_toFun_of_top a (fun r _ hr v => ?_) (fun v => ?_) x⟩
  · obtain ⟨c, hne⟩ : ∃ c, r c ≠ 0 := Function.ne_iff.1 hr
    rw [(hc r (orientedState D')).1 ⟨c, fun e => hne (Fin.ext e)⟩, LinearMap.zero_apply, map_zero]
    rfl
  · rw [hcomp]
    exact stateVector_foamMap_of_top hD hD' hW htop a v

/-- **The integer is one.**  For two or more pigments, if a map is homotopic in degree zero to an
integer multiple of another and both multiply the ratio at a cycle on which it is not zero by
powers of the value of a sphere, the integer is one and so are the powers one. -/
theorem eq_one_of_rootRatio (hN : 2 ≤ N) (hD' : D'.IsUncoloured) {u p q : ℤ}
    {F G : D.Chain N ℤ 0 →ₗ[SymPoly N ℤ] D'.Chain N ℤ 0}
    (h : Monochrome.HomotopicInZero F ((u : SymPoly N ℤ) • G)) (a : Fin N) {x : D.Chain N ℤ 0}
    (hx : D.differential N ℤ 0 1 x = 0) (hne : rootRatio D a x ≠ 0)
    (hF : rootRatio D' a (F x) = sphereRoot a ^ p * rootRatio D a x)
    (hG : rootRatio D' a (G x) = sphereRoot a ^ q * rootRatio D a x) : u = 1 ∧ q = p := by
  obtain ⟨H, H', e⟩ := h
  have key : F x - (u : SymPoly N ℤ) • G x = D'.differential N ℤ (-1) 0 (H x) := by
    have e₀ := LinearMap.congr_fun e x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.comp_apply] at e₀
    rw [e₀, hx, map_zero, add_zero]
  have e' := congrArg (rootRatio D' a) key
  rw [rootRatio_differential hD', map_sub, map_smul, sub_eq_zero, hF, hG, Algebra.smul_def,
    map_intCast, ← mul_assoc] at e'
  exact eq_one_of_mul_sphereRoot_zpow hN a (mul_right_cancel₀ hne e').symm

end FloerLinks.RootValue
