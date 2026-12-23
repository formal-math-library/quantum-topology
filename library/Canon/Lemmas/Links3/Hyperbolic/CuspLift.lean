/-
Compact sets and lifts of maps at a rank two cusp of a complete hyperbolic 3-manifold.
-/
import Canon.Lemmas.Hyperbolic.HorotorusDisc
import Canon.Lemmas.Hyperbolic.StructureHausdorff

/-!
# Lifts at a cusp

Let the closed horoball with the coordinate `g` cover a rank two cusp of a complete hyperbolic
3-manifold.

* `Hyperbolic.CompleteStructure.exists_disjoint_closure_of_isCuspHoroball`: a compact set does not
  meet small neighbourhoods of the cusp.
* `Hyperbolic.CompleteStructure.exists_mem_eq_shift_of_isCuspHoroball`,
  `Hyperbolic.CompleteStructure.exists_eq_shift_of_isCuspHoroball`: two lifts of a map that are high
  up at the same point differ by a translation, which belongs to the group of the structure.
-/

open Set Topology

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}

/-- A compact set does not meet the closures of small horoball neighbourhoods of a cusp. -/
theorem exists_disjoint_closure_of_isCuspHoroball (hg : S.IsCuspHoroball g) {K : Set X}
    (hK : IsCompact K) : ∃ T : ℝ,
      Disjoint K (closure (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | T < p.t}))) := by
  have := (t2Space_and_secondCountableTopology S).1
  obtain ⟨E, hE, hlev⟩ := S.exists_isClosedEmbedding_of_isCuspHoroball hg
  obtain ⟨b, hb⟩ := ((hE.isCompact_preimage hK).image
    (continuous_subtype_val.comp continuous_snd)).bddAbove
  set T := max b 1 + 1
  have hcl : IsClosed (E '' {q | (q.2 : ℝ) ∈ Ici T}) :=
    hE.isClosedMap _ (isClosed_Ici.preimage (continuous_subtype_val.comp continuous_snd))
  have hsub : S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | T < p.t}) ⊆
      E '' {q | (q.2 : ℝ) ∈ Ici T} := by
    rw [hlev]
    refine image_mono (image_mono fun p (hp : T < p.t) => ⟨?_, hp.le⟩)
    linarith [le_max_right b 1]
  refine ⟨T, disjoint_left.2 fun x hx hx' => ?_⟩
  obtain ⟨q, hq, rfl⟩ := closure_minimal hsub hcl hx'
  have h1 : (q.2 : ℝ) ≤ b := hb ⟨q, hx, rfl⟩
  have h2 : T ≤ (q.2 : ℝ) := hq
  linarith [le_max_left b 1]

/-- Two lifts of a map to hyperbolic space, in the coordinate `g`, that both lie in the closed
horoball of height one at some point, differ by a horizontal translation in the group of the
structure. -/
theorem exists_mem_eq_shift_of_isCuspHoroball (hg : S.IsCuspHoroball g) {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A] {F G : A → UpperHalfSpace} (hF : Continuous F)
    (hG : Continuous G) (hFG : ∀ a, S.proj (g • F a) = S.proj (g • G a)) {a : A}
    (hFa : 1 ≤ (F a).t) (hGa : 1 ≤ (G a).t) : ∃ γ ∈ S.Γ, ∃ w : ℂ,
      (∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) ∧ ∀ a, G a = UpperHalfSpace.shift w (F a) := by
  obtain ⟨hinv, γ₁, γ₂, w₁, w₂, h₁, h₂, -, hstab⟩ := hg
  obtain ⟨γ, hγ, hγa⟩ := S.proj_eq_iff_exists_mem.1 (hFG a)
  have hfix : γ '' closedHoroball g = closedHoroball g :=
    (hinv γ hγ).resolve_right fun h =>
      disjoint_left.1 h ⟨_, ⟨F a, hFa, rfl⟩, hγa⟩ ⟨G a, hGa, rfl⟩
  obtain ⟨m, n, hmn⟩ := (mem_closure_pair_iff_of_translation h₁ h₂).1 ((hstab γ).1 ⟨hγ, hfix⟩)
  have h := S.proj_isCoveringMap.eq_of_comp_eq
    (γ.continuous.comp ((continuous_const_smul g).comp hF)) ((continuous_const_smul g).comp hG)
    (funext fun b => (S.proj_apply_of_mem hγ _).trans (hFG b)) a hγa
  exact ⟨γ, hγ, m * w₁ + n * w₂, hmn,
    fun b => MulAction.injective g ((congrFun h b).symm.trans (hmn (F b)))⟩

/-- Two lifts of a map to hyperbolic space, in the coordinate `g`, that both lie in the closed
horoball of height one at some point, differ by a horizontal translation. -/
theorem exists_eq_shift_of_isCuspHoroball (hg : S.IsCuspHoroball g) {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {F G : A → UpperHalfSpace} (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ a, S.proj (g • F a) = S.proj (g • G a)) {a : A} (hFa : 1 ≤ (F a).t)
    (hGa : 1 ≤ (G a).t) : ∃ w : ℂ, ∀ a, G a = UpperHalfSpace.shift w (F a) :=
  have ⟨_, _, w, _, hw⟩ := exists_mem_eq_shift_of_isCuspHoroball hg hF hG hFG hFa hGa
  ⟨w, hw⟩

end Hyperbolic.CompleteStructure
