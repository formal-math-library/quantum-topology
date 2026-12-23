/-
Fibres of a family of collars over a common image.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Twists of collars

Finitely many collars `Circle × ℝ → X` whose levels in `[-1, 1]` are injective and have one common
image are straightened by level-keeping homeomorphisms of the collars: along them the point of the
image does not move.

## Main results

* `FarFloer.Sutured.exists_collarTwist`: the homeomorphisms.
-/

open Set Function Topology

noncomputable section

namespace FarFloer.Sutured

/-- **Straightened collars.**  Collars whose levels have one image are twisted to be constant. -/
theorem exists_collarTwist {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (g : Fin n → Circle × ℝ → X) (hg : ∀ i, ContinuousOn (g i) (univ ×ˢ Icc (-1) 1))
    (hinj : ∀ t ∈ Icc (-1 : ℝ) 1, Injective fun p : Fin n × Circle => g p.1 (p.2, t))
    (hrange : ∀ t ∈ Icc (-1 : ℝ) 1, (range fun p : Fin n × Circle => g p.1 (p.2, t)) =
      range fun p : Fin n × Circle => g p.1 (p.2, 0)) :
    ∃ φ : Fin n → Circle × ℝ ≃ₜ Circle × ℝ, (∀ i p, (φ i p).2 = p.2) ∧
      ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, g i (φ i (z, t)) = g i (z, 0) := by
  let G : Fin n × Circle → Icc (-1 : ℝ) 1 → X := fun p t => g p.1 (p.2, t)
  let F : (Fin n × Circle) × Icc (-1 : ℝ) 1 → X × Icc (-1 : ℝ) 1 := fun a => (G a.1 a.2, a.2)
  have hGc : Continuous fun a : (Fin n × Circle) × Icc (-1 : ℝ) 1 => G a.1 a.2 := by
    have h : Continuous fun a : Fin n × Circle × Icc (-1 : ℝ) 1 => g a.1 (a.2.1, a.2.2) :=
      continuous_prod_of_discrete_left.2 fun i =>
        (hg i).comp_continuous (by fun_prop) fun a => ⟨mem_univ _, a.2.2⟩
    exact h.comp (Homeomorph.prodAssoc _ _ _).continuous
  have hF : Continuous F := hGc.prodMk continuous_snd
  have hFi : Injective F := fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [F] at h1 h2
    exact Prod.ext (hinj _ b.2.2 (h2 ▸ h1)) h2
  let e := (hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  have hmem : ∀ (s t : Icc (-1 : ℝ) 1) p, (G p t, s) ∈ range F := fun s t p => by
    obtain ⟨q, hq⟩ :=
      ((hrange _ t.2).trans (hrange _ s.2).symm).subset (mem_range_self p : G p t ∈ _)
    exact ⟨(q, s), Prod.ext hq rfl⟩
  -- the point of one level over a point of another
  let T : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 → Fin n × Circle → Fin n × Circle :=
    fun s t p => (e.symm ⟨(G p t, s), hmem s t p⟩).1
  have hT : ∀ s t p, G (T s t p) s = G p t := fun s t p => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (congrArg Subtype.val (e.apply_symm_apply ⟨(G p t, s), hmem s t p⟩))
    exact ((congrArg (G (T s t p)) h2).symm).trans h1
  have hTc : Continuous fun a : (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × (Fin n × Circle) =>
      T a.1.1 a.1.2 a.2 :=
    continuous_fst.comp (e.symm.continuous.comp (Continuous.subtype_mk
      ((hGc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).prodMk
        (continuous_fst.comp continuous_fst)) _))
  have hTi : ∀ s t p, (T s t p).1 = p.1 := fun s t p => by
    have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc (by norm_num))
    refine (((IsLocallyConstant.iff_continuous _).2 (continuous_fst.comp (hTc.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd) :
        Continuous fun a : (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Circle => (a.1, (p.1, a.2)))))
      ).apply_eq_of_preconnectedSpace ((s, t), p.2) ((t, t), p.2)).trans ?_
    exact congrArg Prod.fst (hinj _ t.2 (hT t t p))
  have hTT : ∀ s t p, T s t (T t s p) = p := fun s t p =>
    hinj _ s.2 ((hT s t _).trans (hT t s p))
  -- clamped beyond the interval
  let c : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  let z : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hcancel : ∀ (i : Fin n) (w : Circle) s t, (T s t (i, (T t s (i, w)).2)).2 = w :=
    fun i w s t => by
      rw [show ((i, (T t s (i, w)).2) : Fin n × Circle) = T t s (i, w) from
        Prod.ext (hTi t s (i, w)).symm rfl, hTT]
  have hc : Continuous c := continuous_projIcc
  refine ⟨fun i =>
    { toFun := fun p => ((T (c p.2) z (i, p.1)).2, p.2)
      invFun := fun p => ((T z (c p.2) (i, p.1)).2, p.2)
      left_inv := fun p => Prod.ext (hcancel i p.1 _ _) rfl
      right_inv := fun p => Prod.ext (hcancel i p.1 _ _) rfl
      continuous_toFun := (continuous_snd.comp (hTc.comp
        (((hc.comp continuous_snd).prodMk continuous_const).prodMk
          (continuous_const.prodMk continuous_fst)))).prodMk continuous_snd
      continuous_invFun := (continuous_snd.comp (hTc.comp
        ((continuous_const.prodMk (hc.comp continuous_snd)).prodMk
          (continuous_const.prodMk continuous_fst)))).prodMk continuous_snd },
    fun _ _ => rfl, fun i w t ht => ?_⟩
  show g i ((T (c t) z (i, w)).2, t) = g i (w, 0)
  rw [show c t = ⟨t, ht⟩ from projIcc_of_mem _ ht]
  have h := hT ⟨t, ht⟩ z (i, w)
  simpa only [G, z, hTi] using h

end FarFloer.Sutured

end
