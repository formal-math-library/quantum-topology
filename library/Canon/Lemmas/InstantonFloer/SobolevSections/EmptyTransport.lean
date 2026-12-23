/-
The transport of framings along operators over the empty part of the cylinder.
-/
import Canon.Lemmas.InstantonFloer.ComplexFraming
import Canon.Lemmas.InstantonFloer.EmptyComplement
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.InstantonFloer.SobolevSections.Comparison
import Canon.Lemmas.InstantonFloer.SobolevSections.EmptyPart
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# Transport over the empty part of the cylinder

Over the empty part there is one section, zero, and each operator is bijective.  So the border
without unknowns and equations is a framing of each operator, transport carries it to itself, and a
complex framing gives the same orientation.

## Main results

* `SingularInstanton.SobolevData.isEquivalent_empty`: the spaces over the empty part do not depend
  on the norms.
* `SingularInstanton.SobolevData.IsEquivalent.isTransportSign_empty`: transport carries the border
  without unknowns and equations to a complex framing with the sign `1`.
-/

open scoped Quaternion Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

namespace Border

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {b e : Border U T}

/-- A border without unknowns and equations is a framing of the map between zero spaces. -/
theorem isFraming_zero_of_level_zero (he : e.m = 0 ∧ e.n = 0) :
    e.IsFraming (fun _ => 0) {0} {0} {fun _ => 0} := by
  have h := isFraming_of_level_zero (U := U) (T := T) (D := fun _ => 0) rfl he
  exact ⟨h.1, fun i => absurd i.2 (by omega), h.2.2⟩

/-- Between zero spaces a complex framing gives the orientation of a border without unknowns and
equations. -/
theorem IsComplexFraming.relSign_zero {J : U → U} {JT : T → T}
    (hb : b.IsComplexFraming (fun _ => 0) J JT {0} {0} {fun _ => 0}) (he : e.m = 0 ∧ e.n = 0) :
    relSign (fun _ => 0) {0} {0} {fun _ => 0} e b = 1 := by
  obtain ⟨k, l, ψ, Q, M, rfl, -, hf⟩ := hb
  have hψ : ∀ j : Fin (k * 2), (if (j.modNat : ℕ) = 0 then ψ j.divNat else JT (ψ j.divNat)) = 0 :=
    hf.1
  have hQ : ∀ i : Fin (l * 2), (fun u => if (i.modNat : ℕ) = 0 then (Q u i.divNat).re
      else (Q u i.divNat).im) = fun _ => 0 := hf.2.1
  have hc : ofComplex JT k l ψ Q M = ofComplex (fun _ => 0) k l ψ Q M := by
    have h : (fun j : Fin (k * 2) => if (j.modNat : ℕ) = 0 then ψ j.divNat else JT (ψ j.divNat)) =
        fun j => if (j.modNat : ℕ) = 0 then ψ j.divNat else 0 := funext fun j => by
      split_ifs with hj
      exacts [rfl, (if_neg hj).symm.trans (hψ j)]
    rw [ofComplex, ofComplex, h]
  have hQ0 : ∀ i, Q 0 i = 0 := fun i => by
    have e : ∀ a : Fin 2, (finProdFinEquiv (i, a)).divNat = i ∧
        (finProdFinEquiv (i, a)).modNat = a := fun a =>
      Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (i, a))
    have h0 := congrFun (hQ (finProdFinEquiv (i, 0))) 0
    have h1 := congrFun (hQ (finProdFinEquiv (i, 1))) 0
    simp only [(e 0).1, (e 0).2, (e 1).1, (e 1).2] at h0 h1
    exact Complex.ext (by simpa using h0) (by simpa using h1)
  have hD : IsLinearMap ℝ fun _ : (⊥ : Submodule ℝ U) => (0 : T) :=
    ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
  rw [hc] at hf ⊢
  have h := relSign_ofComplex_of_bijOn (U0 := (⊥ : Submodule ℝ U)) (T0 := (⊥ : Submodule ℝ T))
    (J := fun _ => 0) hD (fun _ _ => Submodule.zero_mem _) (fun _ _ => rfl)
    (by simp [Set.BijOn, Set.MapsTo, Set.SurjOn]) (fun u hu i => by
      rw [(Submodule.mem_bot ℝ).1 hu, hQ0, mul_zero]) hf (isFraming_zero_of_level_zero he) he
  exact (relSign_comm (U0 := (⊥ : Submodule ℝ U)) hD).trans h

end Border

namespace SobolevData

variable {S S' : SobolevData}

/-- Over the empty part the pointwise norms do not matter. -/
theorem isEquivalent_empty (h : ∀ t, S.slice t = ∅) (h' : ∀ t, S'.slice t = ∅)
    (h0 : ∀ u p, valueAt u p = 0 → S.energy S.norm u p = 0 ∧ S.energy S.valueNorm u p = 0)
    (h0' : ∀ u p, valueAt u p = 0 → S'.energy S'.norm u p = 0 ∧ S'.energy S'.valueNorm u p = 0) :
    S.IsEquivalent S' where
  slice_eq := funext fun t => (h t).trans (h' t).symm
  norm_le := ⟨0, fun u p hp => by
    have hu : valueAt u p = 0 := hp.resolve_left (by simp [h])
    simp [h0 u p hu, h0' u p hu]⟩
  valueNorm_le := ⟨0, fun u p hp => by
    have hu : valueAt u p = 0 := hp.resolve_left (by simp [h])
    simp [h0 u p hu, h0' u p hu]⟩

namespace IsEquivalent

variable {G : Gram} (h : S.IsEquivalent (cylinderData ∅ G)) {D₁ J JT : PairPath → PairPath}
  {b f : Border PairPath PairPath}
include h

/-- Over the empty part the spaces are zero. -/
theorem spaces_empty (h0 : D₁ 0 = 0) (ε : ℝ) : S.extend D₁ ε = (fun _ => 0) ∧
    S.domain D₁ ε = {0} ∧ S.values ε = {0} ∧ S.forms = {fun _ => 0} := by
  have hz : ∀ φ ∈ S.testSections, ∀ p,
      toQuaternion p.2 ∉ S.slice p.1 → valueAt (D₁ φ) p = 0 := fun φ hφ p _ => by
    rw [h.testSections_eq, testSections_empty] at hφ
    rw [hφ, h0, valueAt_zero, Pi.zero_apply]
  exact ⟨(h.extend_eq (fun _ _ => rfl) hz ε).trans (extend_empty h0 ε),
    (h.domain_eq (fun _ _ => rfl) hz ε).trans (domain_empty h0 ε),
    (h.values_eq ε).trans (squareIntegrable_empty G ε), h.forms_eq.trans (forms_empty G)⟩

/-- A border without unknowns and equations is a complex framing of each operator. -/
theorem isComplexFraming_empty (h0 : D₁ 0 = 0) (hb : b.m = 0 ∧ b.n = 0) :
    S.IsComplexFraming D₁ J JT b := by
  refine ⟨⟨fun j => absurd j.2 (by omega), fun i => absurd i.2 (by omega)⟩,
    Eventually.of_forall fun ε => ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0,
      Border.eq_of_level_zero hb ⟨rfl, rfl⟩, fun _ _ i => i.elim0, ?_⟩⟩
  rw [(h.spaces_empty h0 ε).1, (h.spaces_empty h0 ε).2.1, (h.spaces_empty h0 ε).2.2.1,
    (h.spaces_empty h0 ε).2.2.2]
  exact Border.isFraming_zero_of_level_zero hb

/-- **Transport over the empty part.**  A border without unknowns and equations goes to a complex
framing of some operator with the sign `1`, along every family of operators. -/
theorem isTransportSign_empty {D : ℝ → ℝ → PairPath → PairPath} (hD : ∀ T r, D T r 0 = 0)
    (hD₁ : D₁ 0 = 0) (hf : S.IsComplexFraming D₁ J JT f) {b b' : ℝ → Border PairPath PairPath}
    (hb : ∀ T, (b T).m = 0 ∧ (b T).n = 0) (hb' : ∀ T, b' T = f) : S.IsTransportSign D b b' 1 := by
  filter_upwards [hf.2] with ε hε
  refine ⟨0, fun T _ => ?_⟩
  have e := fun r => h.spaces_empty (hD T r) ε
  obtain ⟨e1, e2, hv, hF⟩ := h.spaces_empty hD₁ ε
  rw [e1, e2, hv, hF] at hε
  have hi : ⋂ r ∈ Set.Icc (0 : ℝ) 1, S.domain (D T r) ε = {0} := by
    simp only [(e _).2.1]
    exact Set.biInter_const (Set.nonempty_Icc.2 zero_le_one) _
  simp only [hi, hv, hF, (e _).1, hb' T]
  have hfr := Border.isFraming_zero_of_level_zero (U := SectionClass) (T := SectionClass)
    (e := classBorder (b T)) (hb T)
  refine ⟨fun r _ => ⟨⟨⊥, Submodule.bot_coe, fun _ _ => (add_zero _).symm,
      fun _ _ => (smul_zero _).symm⟩, ⊥, Submodule.bot_coe⟩, 0, ![0, 1],
    fun _ => classBorder (b T), rfl, rfl, Fin.strictMono_iff_lt_succ.2 fun i => ?_,
    fun _ _ _ => hfr, fun i w hw y => ⟨?_, fun q hq => ?_⟩, ?_⟩
  · fin_cases i
    simp
  · have : Subsingleton (Fin (classBorder (b T)).m → ℝ) := by
      rw [show (classBorder (b T)).m = 0 from (hb T).1]
      infer_instance
    exact (continuousOn_const (c := 0)).congr fun _ _ => Subsingleton.elim _ _
  · rw [Set.mem_singleton_iff.1 hq]
    exact continuousOn_const
  · rw [hε.relSign_zero (hb T), relSign_self hfr rfl rfl rfl]
    simp

end IsEquivalent

end SobolevData

end SingularInstanton
