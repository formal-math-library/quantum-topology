/-
The index of a complex linear operator, and of the connections of the flat three-torus, is even.
-/
import Canon.Lemmas.GaugeAnalysis.AdmissibleLinear
import Canon.Lemmas.GaugeAnalysis.FramingIndex
import Canon.Lemmas.GaugeAnalysis.TorusTurn
import Canon.Lemmas.GaugeAnalysis.TwistedTorusStabiliser
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators
import Mathlib.LinearAlgebra.Determinant

/-!
# The index of the connections of the flat three-torus

An operator which commutes with complex structures has even index.  On the flat torus with a
constant unit field the extended Hessian of any connection on any bundle is a Dirac operator with
coefficients in the bundle, so it commutes with the complex structure of the field and every end
operator without perturbation has even index, whatever the marking.

## Main results

* `GaugeAnalysis.TorusParity.even_index_of_commute`: a complex linear operator has even index.
* `GaugeAnalysis.TorusParity.even_index_torus`: every connection of the flat torus has even index.
-/

open scoped Manifold ContDiff Topology
open Set Module
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.Official (isFraming_endOperator_iff)
open SingularInstanton (Border IsLinearOn)

noncomputable section

namespace GaugeAnalysis.TorusParity

section Algebra

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {b : Border U T}

/-- An operator that is linear for complex structures of source and target has even index. -/
theorem even_index_of_commute (hD : IsLinearOn D U0 T0)
    (hb : b.IsFraming D U0 T0 Q0) (J : U →ₗ[ℝ] U) (K : T →ₗ[ℝ] T)
    (hJ : MapsTo J U0 U0) (hJ2 : ∀ u ∈ U0, J (J u) = -u)
    (hK : MapsTo K T0 T0) (hK2 : ∀ v ∈ T0, K (K v) = -v)
    (hc : ∀ u ∈ U0, D (J u) = K (D u)) : Even ((b.n : ℤ) - b.m) := by
  obtain ⟨⟨E, rfl, hlin⟩, F, rfl⟩ := hD
  let f : E →ₗ[ℝ] T := IsLinearMap.mk' _ hlin
  obtain ⟨W, hfin, hn, ⟨e⟩⟩ := finrank_ker_add f (fun _ => rfl) b hb
  let JE : E →ₗ[ℝ] E := J.restrict hJ
  have hcJ : ∀ u : E, f (JE u) = K (f u) := fun u => hc u u.2
  let Jk : LinearMap.ker f →ₗ[ℝ] LinearMap.ker f := JE.restrict fun u hu => by
    simp [LinearMap.mem_ker, hcJ, LinearMap.mem_ker.1 hu]
  have hker : Even (finrank ℝ (LinearMap.ker f)) :=
    even_finrank Jk fun u => Subtype.ext (Subtype.ext (hJ2 _ u.1.2))
  let R := (LinearMap.range f).comap F.subtype
  let Kc : (↥F ⧸ R) →ₗ[ℝ] (↥F ⧸ R) := Submodule.mapQ R R (K.restrict hK) fun t ht => by
    obtain ⟨u, hu⟩ := LinearMap.mem_range.1 ht
    exact LinearMap.mem_range.2 ⟨JE u, (hcJ u).trans (congrArg K hu)⟩
  have : FiniteDimensional ℝ (↥F ⧸ R) := e.finiteDimensional
  have hcok : Even (finrank ℝ (↥F ⧸ R)) := even_finrank Kc fun q => by
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective R q
    show Kc (Kc (Submodule.Quotient.mk t)) = -Submodule.Quotient.mk t
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_neg]
    exact congrArg _ (Subtype.ext (hK2 _ t.2))
  have hq := W.finrank_quotient_add_finrank
  rw [e.finrank_eq, finrank_fin_fun] at hq
  obtain ⟨k, hk⟩ := hker
  obtain ⟨l, hl⟩ := hcok
  have hl : finrank ℝ (↥F ⧸ (LinearMap.range f).comap F.subtype) = l + l := hl
  exact ⟨k - l, by omega⟩

end Algebra

section Torus

open InstantonFloer.Admissible.TorusModel
variable {w : Set Torus} {P : BifoldBundle atlas}

theorem turn_mem {u : FramePairPath atlas} (hu : u ∈ weightedSections P) :
    turn u ∈ weightedSections P := by
  obtain ⟨hform, hsm, ⟨δ, hδ, hdec⟩, hgr⟩ := hu
  refine ⟨fun t => ?_, fun i => ?_, ⟨δ, hδ, fun i C hC hCi k => ?_⟩, fun η hη i C hC hCi k => ?_⟩
  · obtain ⟨⟨zc, z0, zs, ze⟩, oc, o0, os, oe⟩ := hform t
    have oe' : ∀ i j U ψ, atlas.IsLift i j U ψ → ∀ r ∈ U, ∀ μ,
        (u t).2 j (ψ r) μ * P.transition i j r (ψ r) =
          P.transition i j r (ψ r) * (u t).2 i r μ := fun i j U ψ hl r hr μ => by
      simpa [jacobian_lift hl hr, Matrix.one_apply, Fin.sum_univ_three,
        zero_smul_end] using oe i j U ψ hl r hr (isFree_empty r) μ
    simp only [turn_apply, pairI_axisField]
    refine ⟨⟨fun i => (oc i 0).neg, fun i x hx => by simp [o0 i x hx],
      fun i x => star_neg_of_skew (os i x 0), fun i j U ψ hl r hr _ => ?_⟩,
      fun i μ => ?_, fun i x hx => ?_, fun i x μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
    · simp [neg_mul_of_end, mul_neg_of_end, oe' i j U ψ hl r hr 0]
    · fin_cases μ
      · exact zc i
      · exact (oc i 2).neg
      · exact oc i 1
    · funext μ
      fin_cases μ <;> simp [o0 i x hx, z0 i x hx]
    · fin_cases μ
      · exact zs i x
      · exact star_neg_of_skew (os i x 2)
      · exact os i x 1
    · fin_cases μ <;> simp [jacobian_lift hl hr, Matrix.one_apply, zero_smul_end, neg_mul_of_end,
        mul_neg_of_end, ze i j U ψ hl r hr (isFree_empty r), oe' i j U ψ hl r hr]
  · simp only [turn_apply, pairI_axisField]
    refine ⟨((hsm i).2 0).neg, fun μ => ?_⟩
    fin_cases μ
    · exact (hsm i).1
    · exact ((hsm i).2 2).neg
    · exact (hsm i).2 1
  · obtain ⟨c, hc⟩ := hdec i C hC hCi k
    refine ⟨c, fun t ht x hx => ?_⟩
    simp only [turn_apply, pairI_axisField]
    refine ⟨?_, fun μ => ?_⟩
    · simpa [norm_iteratedFDeriv_neg] using (hc t ht x hx).2 0
    fin_cases μ
    · simpa using (hc t ht x hx).1
    · simpa [norm_iteratedFDeriv_neg] using (hc t ht x hx).2 2
    · simpa using (hc t ht x hx).2 1
  · obtain ⟨c, hc⟩ := hgr η hη i C hC hCi k
    refine ⟨c, fun t ht x hx => ?_⟩
    simp only [turn_apply, pairI_axisField]
    refine ⟨?_, fun μ => ?_⟩
    · simpa [norm_iteratedFDeriv_neg] using (hc t ht x hx).2 0
    fin_cases μ
    · simpa using (hc t ht x hx).1
    · simpa [norm_iteratedFDeriv_neg] using (hc t ht x hx).2 2
    · simpa using (hc t ht x hx).2 1

variable (L : SpinLift P (univ \ (∅ ∪ w))) (B : FrameOneForm atlas)

/-- The deformed Hessian of a connection commutes with the complex structure. -/
theorem deformedHessian_pairI (s : ℝ) (u : FramePair atlas) :
    deformedHessian axisField ([] : Perturbation atlas univ w) L s B
        (axisField.pairI u) =
      axisField.pairI
        (deformedHessian axisField ([] : Perturbation atlas univ w) L s B u) := by
  have hsub : ∀ v v' : FramePair atlas,
      axisField.pairI (v - v') = axisField.pairI v - axisField.pairI v' :=
    fun v v' => eq_sub_of_add_eq (by rw [← pairI_add, sub_add_cancel])
  simp only [deformedHessian, extendedHessian_pairI, hsub, pairI_add, pairI_smul]

/-- Restriction to the domains of the charts commutes with the complex structure. -/
theorem restrictPair_pairI (v : FramePair atlas) :
    restrictPair (axisField.pairI v) = axisField.pairI (restrictPair v) := by
  simp only [restrictPair, pairI_axisField]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  all_goals by_cases hx : x ∈ atlas.domain i
  · simp [hx]
  · simp [hx]
  · fin_cases μ <;> simp [hx]
  · fin_cases μ <;> simp [hx]

/-- The operator of a connection commutes with the complex structure. -/
theorem endOperator_turn (u : FramePairPath atlas) :
    endOperator axisField ([] : Perturbation atlas univ w) L B (turn u) =
      turn (endOperator axisField ([] : Perturbation atlas univ w) L B u) := by
  funext t
  have htime : timeDeriv (turn u) t = axisField.pairI (timeDeriv u t) := by
    simp only [timeDeriv, turn_apply, pairI_axisField]
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_)
    · simp
    · fin_cases μ <;> simp
  show restrictPair _ = axisField.pairI (restrictPair _)
  rw [← restrictPair_pairI, pairI_add, htime]
  exact congrArg restrictPair (congrArg _ (deformedHessian_pairI L B _ _))

/-- **Every connection of the flat torus has even index**, on every bundle. -/
theorem even_index_torus (hB : P.IsConnection B)
    {b : Border (FramePairPath atlas) (FramePairPath atlas)}
    (hb : IsFraming P (endOperator axisField ([] : Perturbation atlas univ w) L B) b) :
    Even ((b.n : ℤ) - b.m) :=
  even_index_of_commute (isLinearOn_endOperator L axisField B)
    ((isFraming_endOperator_iff (I := 𝓡 3) GaugeAnalysis.TwistedTorus.isOriented_atlas
      (fun _ => convex_ball _ _) axisField hB).1 hb).2 turn turn (fun _ => turn_mem)
    (fun u _ => turn_turn u) (fun _ => turn_mem) (fun u _ => turn_turn u)
    fun u _ => endOperator_turn L B u

/-- The flat torus is connected. -/
theorem connectedSpace_torus : ConnectedSpace Torus :=
  inferInstanceAs (ConnectedSpace (Fin 3 → UnitAddCircle))

end Torus

end GaugeAnalysis.TorusParity

end
