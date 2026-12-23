/-
Sections and deformations of the domain in the chart of the residues.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.DomainSmoothings
import Canon.Lemmas.GromovWitten.BehrendFantechi.VertexVectors

/-!
# Sections and deformations of the domain in the chart of the residues

The deformations in the chart of the residues at a fixed stable map `f` from a curve `C` to the
sphere are vectors at the vertices.  They are the sum of the power series of sections of `f^*T` and
of the smoothings of the nodes of `C`.  So there is an exact sequence

`0 → Aut C → H⁰(C, f^*T) → N → Def C → 0`.

## Main definitions

* `GromovWitten.FixedMaps.sectionVectors`: the deformations that belong to sections.
* `GromovWitten.FixedMaps.domainVectors`: the deformations of the domain.

## Main results

* `GromovWitten.FixedMaps.exact_sectionVectors`, `GromovWitten.FixedMaps.exact_domainVectors`,
  `GromovWitten.FixedMaps.surjective_domainVectors`: the sequence is exact.
-/

open Filter Function Topology StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten

open CurveBundle

namespace IsJetSequence

variable {g n L : ℕ} {ι κ : Type} {w : ι → ℕ} {V : CurveBundle g n w} {μ k : Fin L → ℕ} {r : ℕ}
  {S : κ → CurveBundle g n fun _ : Unit => 1} {e : κ → ℕ}
  {A : ∀ C, (Fin L → ℕ → ℂ) →ₗ[ℂ] V.fibre C} {U : ∀ C, V.fibre C →ₗ[ℂ] ∀ j, (S j).fibre C}
  (H : IsJetSequence V μ k r S e A U) {C : StableNodalCurve g n}
include H

/-- The smoothings may be multiplied by a number. -/
theorem smul {c : ℂ} (hc : c ≠ 0) : IsJetSequence V μ k r S e A fun C => c • U C where
  __ := H
  exists_jet_eq_iff := H.exists_jet_eq_iff.trans (smul_eq_zero_iff_right hc).symm
  surjective_smoothing C u := (H.surjective_smoothing C (c⁻¹ • u)).imp fun y hy => by
    rw [LinearMap.smul_apply, hy, smul_inv_smul₀ hc]
  smoothing_dilate C t y j := by
    simp only [LinearMap.smul_apply, Pi.smul_apply, H.smoothing_dilate, smul_comm c]
  smoothing_map f hf y j := by
    simp only [LinearMap.smul_apply, Pi.smul_apply, H.smoothing_map, map_smul]
  tendsto_smoothing h0 _ _ hy j := (H.tendsto_smoothing h0 hy j).const_smul c

/-- The vectors of power series smooth no node. -/
theorem smoothing_jet {x : Fin L → ℕ → ℂ} (hx : ∀ i j, x i 0 = x j 0) : U C (A C x) = 0 :=
  H.exists_jet_eq_iff.1 ⟨x, hx, rfl⟩

variable [Fintype ι] (m : ℤ)

/-- The torus acts on power series by weights. -/
theorem generator_jet (x : Fin L → ℕ → ℂ) : (TorusAction.dilation V m).generator C (A C x) =
    A C fun i l => m * (k i * (μ i - l) : ℕ) * x i l := by
  have h0 (x : Fin L → ℕ → ℂ) :
      A C x = ∑ i, ∑ l ∈ Finset.range (μ i), x i l • A C (Pi.single i (Pi.single l 1)) := by
    simp only [← map_smul, ← map_sum]
    refine H.jet_congr fun i l hl => ?_
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i, Finset.sum_apply,
      Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      simp [hl'.symm]
    · exact fun h => absurd (Finset.mem_range.2 hl) h
    · intro i' _ hi'
      simp [Finset.sum_apply, hi'.symm]
    · exact fun h => absurd (Finset.mem_univ i) h
  have h1 (i : Fin L) (l : ℕ) :
      (TorusAction.dilation V m).generator C (A C (Pi.single i (Pi.single l 1))) =
        ((m : ℂ) * (k i * (μ i - l) : ℕ)) • A C (Pi.single i (Pi.single l 1)) := by
    refine generator_dilation fun t => (H.jet_dilate C t _).trans ?_
    rw [← map_smul]
    refine congrArg (A C) (funext₂ fun i' l' => ?_)
    by_cases hi : i' = i
    · subst hi
      by_cases hl : l' = l
      · subst hl
        simp
      · simp [hl]
    · simp [hi]
  rw [h0 x, h0, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, h1, smul_smul, mul_comm]

/-- The torus acts on the smoothings by weights. -/
theorem smoothing_generator (y : V.fibre C) (j : κ) :
    U C ((TorusAction.dilation V m).generator C y) j = ((m : ℂ) * e j) • U C y j := by
  refine (TorusAction.map_generator (f := LinearMap.proj j ∘ₗ U C)
    (A' := .character (S j) (m * e j)) (fun t x => ?_) y).trans
      ((TorusAction.generator_of_act fun _ => rfl).trans ?_)
  · refine (H.smoothing_dilate C _ x j).trans ?_
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    rfl
  · push_cast
    rfl

end IsJetSequence

namespace FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {ι : Fin a ⊕ Fin b → Type}
  [∀ v, Fintype (ι v)] {w : ∀ v, ι v → ℕ}
  {V : ∀ v, CurveBundle (Γ.genus v) (numPoints Γ ![] v) (w v)}
  {A : ∀ v C, (Fin (slots Γ ![] v).length → ℕ → ℂ) →ₗ[ℂ] (V v).fibre C}
  {U : ∀ v C, (V v).fibre C →ₗ[ℂ] ∀ j : VertexNode Γ v, (nodeLine Γ v j).fibre C}
  (H : ∀ v, IsJetSequence (V v) (fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i)
    (fun i => d ! / placeDegree Γ v i) (freeOrder Γ v) (nodeLine Γ v) (nodeExponent Γ v) (A v)
    (U v))

variable (V) in
/-- The action of the scalars on the vectors at a vertex. -/
abbrev vertexDilation (v : Fin a ⊕ Fin b) :=
  TorusAction.dilation (V v) (if v.isRight then -1 else 1)

/-- **The deformations that belong to sections** of the tangent bundle. -/
def sectionVectors : (NaturalRepresentation.sections Γ ![] (d ! : ℕ) (d ! : ℕ) 2).Hom
    (vertexVectors (vertexDilation V)) where
  toFun D := .pi fun v => A v (D.part v) ∘ₗ D.isAssembly.sectionJets v
  isHom := {
    action := fun D σ => funext fun v => by
      refine ((H v).jet_congr fun p l hl => ?_).trans
        ((H v).generator_jet _ _).symm
      refine (D.isAssembly.sectionJets_sectionAction (D.isTorusField _) σ v p hl).trans ?_
      have h0 : (placeDegree Γ v p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (placeDegree_pos _).ne'
      rw [Nat.cast_mul, Nat.cast_sub hl.le,
        Nat.cast_div (placeDegree_dvd (degree_dvd_factorial Γ) _) h0, mul_div_right_comm]
      push_cast
      rfl
    map := fun {D D'} I σ => funext fun v => (congrArg (A v (D'.part v))
      (D'.isAssembly.sectionJets_pullSections D.isAssembly I.symm.isIso I.symm.domain_cover σ
        v)).trans ((H v).jet_map _ _ _).symm
    tendsTo := fun h0 _ _ hx v => (H v).tendsto_jet (h0 v) (tendsto_sectionJets hx v) }

/-- **The power series of the differential** of a map `f`: no other section deforms `f` by zero. -/
theorem exact_sectionVectors (hd : 0 < d) (D : AssembledMap Γ ![]) : Exact (mapDifferential
    D.map.mdifferentiable (branches_subset_specialSet D.map.curve)) (sectionVectors H D) := by
  refine fun σ => Iff.trans ?_ (D.isAssembly.sectionJets_eq_zero_iff hd)
  exact funext_iff.trans (forall_congr' fun v => (H v).jet_eq_zero_iff fun p q =>
    (D.isAssembly.sectionJets_zero σ v p).trans (D.isAssembly.sectionJets_zero σ v q).symm)

/-- **The deformations of the domain** that belong to vectors at the vertices. -/
def domainVectors : (vertexVectors (vertexDilation V)).Hom
    (.movingDeformations Γ ![] (d ! : ℕ)) where
  toFun D := (smoothingEquiv D).symm.toLinearMap ∘ₗ .pi fun v => U v (D.part v) ∘ₗ .proj v
  isHom := by
    have h D (y : ∀ v, (V v).fibre (D.part v)) v j : smoothingEquiv D
        ((smoothingEquiv D).symm fun v => U v (D.part v) (y v)) v j = U v (D.part v) (y v) j :=
      congrFun (congrFun (LinearEquiv.apply_symm_apply _ _) v) j
    refine ⟨fun D y => (LinearEquiv.symm_apply_eq _).2 (funext₂ fun v j => ?_),
      fun {D D'} I y => (LinearEquiv.symm_apply_eq _).2 (funext₂ fun v j => ?_),
      fun h0 x x₀ hx => (tendsTo_iff_smoothingEquiv h0 _ _).2 fun v j => ?_⟩
    · refine Eq.trans ?_ ((smoothingEquiv_action D _ v j).trans (congrArg _ (h D y v j))).symm
      refine ((H v).smoothing_generator _ (y v) j).trans ?_
      push_cast
      rfl
    · exact ((H v).smoothing_map _ _ _ _).trans ((congrArg _ (h D y v j).symm).trans
        (smoothingEquiv_map I _ v j).symm)
    · exact (Iff.of_eq (congrArg₂ ((nodeLine Γ v j).TendsToVector _)
        (funext fun k => h _ (x k) v j) (h _ x₀ v j))).2 ((H v).tendsto_smoothing (h0 v) (hx v) j)

/-- A vector belongs to a section if it does not deform the domain. -/
theorem exact_domainVectors (D : AssembledMap Γ ![]) :
    Exact (sectionVectors H D) (domainVectors H D) := by
  refine fun y => (smoothingEquiv D).symm.map_eq_zero_iff.trans (funext_iff.trans
    ⟨fun h => ?_, ?_⟩)
  · choose x hx hx' using fun v => (H v).exists_jet_eq_iff.2 (h v)
    obtain ⟨σ, hσ⟩ := D.isAssembly.exists_sectionJets_eq x hx
    exact ⟨σ, funext fun v => ((H v).jet_congr (hσ v)).trans (hx' v)⟩
  · rintro ⟨σ, rfl⟩ v
    exact (H v).smoothing_jet fun p q =>
      (D.isAssembly.sectionJets_zero σ v p).trans (D.isAssembly.sectionJets_zero σ v q).symm

theorem surjective_domainVectors (D : AssembledMap Γ ![]) : Surjective (domainVectors H D) := by
  intro x
  choose y hy using fun v => (H v).surjective_smoothing (D.part v) (smoothingEquiv D x v)
  exact ⟨y, (LinearEquiv.symm_apply_eq _).2 (funext hy)⟩

end FixedMaps

end GromovWitten
