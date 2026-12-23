/-
Goldman's bracket on pairs of closed curves that cross each other transversally.
-/
import Canon.Lemmas.Goldman.Loops.LieAlgebra
import Canon.Lemmas.Goldman.Loops.TransverseRep

/-!
# The bracket of transversal pairs

Goldman's sum over the crossings of two closed curves, the second one immersed, computes the
bracket of their classes as soon as the curves cross each other transversally.  Self-crossings, multiple points
and points on the boundary do not matter.

* `Goldman.loopBracket_eq_classPairing`: the bracket of a transversal pair.
* `Goldman.loopBracket_eq_of_transverse`: transversal pairs in the same classes have the same
  bracket.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

/-- On a connected surface without boundary the bracket of a transversal pair, the second curve
immersed, is that of the two classes. -/
theorem loopBracket_eq_classPairing_of_connected {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hβ : ∀ z, circleVelocity β z ≠ 0) (h : AreTransverse α β) :
    loopBracket o α β =
      classPairing o (Finsupp.single (curveClass α) 1) (Finsupp.single (curveClass β) 1) := by
  obtain ⟨c, hc, hcc⟩ := exists_isDiagram_curveClass o ![curveClass α, curveClass β]
  obtain ⟨α', hα'c, hα'i, hα't⟩ := exists_transverse_rep o ![β, c 1] (curveClass α)
  have hc0 : curveClass (c 0) = curveClass α := hcc 0
  have hc1 : curveClass (c 1) = curveClass β := hcc 1
  have hβ' : AreTransverse α' β := hα't 0
  have hγ' : AreTransverse α' (c 1) := hα't 1
  -- the bracket with a fixed curve only depends on the class of the other one
  have e1 : loopBracket o α β = loopBracket o α' β := by
    rw [← classBracket_mk_eq_loopBracket o hβ h, ← classBracket_mk_eq_loopBracket o hβ hβ']
    exact congrArg (classBracket o β) hα'c.symm
  have e2 : loopBracket o β α' = loopBracket o (c 1) α' := by
    rw [← classBracket_mk_eq_loopBracket o hα'i hβ'.symm,
      ← classBracket_mk_eq_loopBracket o hα'i hγ'.symm]
    exact congrArg (classBracket o α') hc1.symm
  have e3 : loopBracket o α' (c 1) = loopBracket o (c 0) (c 1) := by
    rw [← classBracket_mk_eq_loopBracket o (hc.circleVelocity_ne_zero 1) hγ',
      ← classBracket_mk_eq_loopBracket o (hc.circleVelocity_ne_zero 1)
        (hc.areTransverse Fin.zero_ne_one)]
    exact congrArg (classBracket o (c 1)) (hα'c.trans hc0.symm)
  rw [e1, loopBracket_swap o β α', e2, ← loopBracket_swap o (c 1) α', e3,
    ← (hasWellDefinedBracket_of_connected o).classPairing_eq (hc.isGenericPair Fin.zero_ne_one),
    hc0, hc1]

section General

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {T : Type*} [TopologicalSpace T] [ChartedSpace H' T]

/-- A map with injective differentials keeps and reflects the independence of the velocities of
two curves through one point. -/
theorem linearIndependent_circleVelocity_comp_iff {f : C^∞⟮J, S; J', T⟯}
    (hd : ∀ x, Function.Injective (mfderiv J J' f x)) {α β : C^∞⟮𝓡 1, Circle; J, S⟯}
    {s t : Circle} (h : α s = β t) :
    LinearIndependent ℝ ![circleVelocity (f.comp α) s, circleVelocity (f.comp β) t] ↔
      LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t] := by
  rw [circleVelocity_comp, circleVelocity_comp, h]
  set L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv J J' f (β t)).toLinearMap
  have e : ![L (circleVelocity α s), L (circleVelocity β t)] =
      L ∘ ![circleVelocity α s, circleVelocity β t] := by
    funext i
    fin_cases i <;> rfl
  change LinearIndependent ℝ ![L _, L _] ↔ _
  rw [e, L.linearIndependent_iff (LinearMap.ker_eq_bot.2 (hd _))]

variable [IsManifold J ∞ S] [T2Space S]

/-- **The bracket of a transversal pair.**  If an immersed closed curve is crossed transversally
by a second one, Goldman's sum over their crossings is the bracket of their classes. -/
theorem loopBracket_eq_classPairing (o : Manifold.Orientation J S)
    {α β : C^∞⟮𝓡 1, Circle; J, S⟯} (hβ : ∀ z, circleVelocity β z ≠ 0)
    (h : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) :
    loopBracket o α β =
      classPairing o (Finsupp.single (curveClass α) 1) (Finsupp.single (curveClass β) 1) := by
  obtain ⟨f, hinj, hor, hK, G, -⟩ := Manifold.exists_orientedPush o
    ((isCompact_range α.contMDiff.continuous).union (isCompact_range β.contMDiff.continuous))
  have hd : ∀ x, Function.Injective (mfderiv J J f x) := fun x => by
    obtain ⟨A, hA, -⟩ := hor x
    intro v w hvw
    exact A.injective ((hA v).trans (hvw.trans (hA w).symm))
  have hid : FreeLoopClass.map (⟨f, f.contMDiff.continuous⟩ : C(S, S)) = id :=
    FreeLoopClass.map_eq_id ⟨G.symm⟩
  have cα : curveClass (f.comp α) = curveClass α := congrFun hid (curveClass α)
  have cβ : curveClass (f.comp β) = curveClass β := congrFun hid (curveClass β)
  have hb : loopBracket o (f.comp α) (f.comp β) = loopBracket o α β := by
    rw [loopBracket_comp o o f hinj hor, hid, Finsupp.mapDomain_id]
  rw [← hb, ← cα, ← cβ]
  have hvel : ∀ z, circleVelocity (f.comp β) z ≠ 0 := fun z h0 => hβ z (by
    rw [circleVelocity_comp] at h0
    exact (map_eq_zero_iff _ (hd (β z))).1 h0)
  have htr : ∀ s t, f.comp α s = f.comp β t →
      LinearIndependent ℝ ![circleVelocity (f.comp α) s, circleVelocity (f.comp β) t] :=
    fun s t e => (linearIndependent_circleVelocity_comp_iff hd (hinj e)).2 (h s t (hinj e))
  have hα₁ : ∀ z, J.IsInteriorPoint (f.comp α z) := fun z => hK _ (Or.inl (mem_range_self z))
  have hβ₁ : ∀ z, J.IsInteriorPoint (f.comp β z) := fun z => hK _ (Or.inr (mem_range_self z))
  by_cases hcomp : (curveClass (f.comp α)).component = (curveClass (f.comp β)).component
  · obtain ⟨x₀, hx₀, c1⟩ : ∃ x₀, J.IsInteriorPoint x₀ ∧
        (curveClass (f.comp α)).component = ZerothHomotopy.mk x₀ :=
      ⟨f.comp α 1, hα₁ 1, component_curveClass (f.comp α) 1⟩
    have := pathConnectedSpace_componentSurface hx₀
    obtain ⟨a, ha⟩ := exists_componentMap_comp_of_component (f.comp α) hα₁ c1
    obtain ⟨b, hb'⟩ :=
      exists_componentMap_comp_of_component (x₀ := x₀) (f.comp β) hβ₁ (hcomp.symm.trans c1)
    rw [← ha, ← hb'] at htr ⊢
    have hι := injective_mfderiv_componentMap o x₀
    rw [loopBracket_comp (componentOrientation o x₀) o _ (componentMap_injective J x₀)
        (componentMap_preservesAt o x₀),
      loopBracket_eq_classPairing_of_connected (componentOrientation o x₀)
        (fun z h0 => hvel z (by rw [← hb', circleVelocity_comp, h0, map_zero]))
        (fun s t e => (linearIndependent_circleVelocity_comp_iff hι e).1
          (htr s t (congrArg (componentMap J x₀) e))),
      ← classPairing_mapDomain_component, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      map_curveClass, map_curveClass]
  · rw [loopBracket_eq_zero_of_component_ne o hcomp]
    by_contra hne
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 (Ne.symm hne)
    exact hcomp (component_of_classPairing_ne_zero o hx).1

/-- **Independence of the transversal pair.**  Two transversal pairs of closed curves in the same
classes, the second curves immersed, have the same bracket. -/
theorem loopBracket_eq_of_transverse (o : Manifold.Orientation J S)
    {α β α' β' : C^∞⟮𝓡 1, Circle; J, S⟯} (hβ : ∀ z, circleVelocity β z ≠ 0)
    (hβ' : ∀ z, circleVelocity β' z ≠ 0)
    (h : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t])
    (h' : ∀ s t, α' s = β' t →
      LinearIndependent ℝ ![circleVelocity α' s, circleVelocity β' t])
    (ha : curveClass α = curveClass α') (hb : curveClass β = curveClass β') :
    loopBracket o α β = loopBracket o α' β' := by
  rw [loopBracket_eq_classPairing o hβ h, loopBracket_eq_classPairing o hβ' h', ha, hb]

end General

end Goldman

end
