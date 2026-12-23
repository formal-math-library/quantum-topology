/-
The almost complex structure of a cobordism as a self-dual two-form over the four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StaticForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.EndReading
import Canon.Lemmas.FurtherProofs.SingularCobordism.StructureBounds
import Canon.Lemmas.FurtherProofs.SingularForms.ComplexStructure
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismForms

/-!
# The two-form of a cobordism

The almost complex structure of a cobordism is a self-dual two-form of length one over the
four-orbifold.  Its derivative is bounded near the surface, and far out on the ends it does not
depend on the time.  So it has complex structures of the forms.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.exists_twoForm`: **the two-form with its operators**.
-/

open scoped Manifold ContDiff Matrix NNReal Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (fieldForm)
open OrbifoldSpace

set_option maxSynthPendingDepth 3

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The complement on an end. -/
private theorem QuaternionBundle.Ends.IsReadAt.mem_iff {κ : Type*} {N : κ → SliceDatum (𝓡 3)}
    {ς : κ → ℝ} {W : F.Ends N ς} {k : κ} {V : ℝ → Set ℍ[ℝ]} {R : Gram4} {r : M → ℝ × ℍ[ℝ]}
    {V' : Set ℍ[ℝ]} {R' : Gram} {r' : (N k).Slice → ℍ[ℝ]} {c : ℝ}
    (h : W.IsReadAt k V R r V' R' r' c) {p : ℝ × (N k).Slice} (hp : 0 < ς k * p.1) :
    (r ((W.endAt k).map p)).2 ∈ V (r ((W.endAt k).map p)).1 ↔ r' p.2 ∈ V' := by
  rw [h.map_eq p hp, h.slice_eq _ hp]

end Ends

/-- On an end the two-form is that of the vector field of the link. -/
theorem structureForm_eq_readField {X N : Type*} {G R J : Gram4} {G' R' : Gram}
    {r : X → ℝ × ℍ[ℝ]} {r' : N → ℍ[ℝ]} {w : Fin 3 → ℍ[ℝ] → ℝ} {x : X} {y : N} {t : ℝ}
    (hr : r x = (t, r' y)) (hR : R t (r' y) = productGram (R' (r' y)))
    (hG : G t (r' y) = productGram (G' (r' y))) (hJ : ∀ (u : Pair) k,
      (applyMatrix (fun z => -(J t z)ᵀ) u).2 k (r' y) = (complexStructure G' w u).2 k (r' y)) :
    structureForm G R J r x = -readField G' R' r' w y := by
  have h1 (k : Fin 3) : J t (r' y) 0 k.succ = -∑ d, G' (r' y) k d * w d (r' y) := by
    have h2 := congrArg QuaternionAlgebra.re (hJ (fun _ => 1, 0) k)
    simp [applyMatrix, complexStructure, starTwo] at h2
    linarith
  ext i
  simp [structureForm, readField, hr, hR, hG, productGram, Matrix.mul_apply,
    Fin.sum_univ_succ (n := 3), h1, mul_comm]

attribute [local instance] fact_finrank_four

variable {S : Set (ℝ × ℍ[ℝ])} {G R J : Gram4} {V : ℝ → Set ℍ[ℝ]} {A₀ : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)]
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {N₁ N₀ : SliceDatum (𝓡 3)} {Z : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ R₁ R₀ : Gram} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}

/-- **The almost complex structure of a cobordism** is a self-dual two-form over the orbifold. -/
theorem IsStructureOf.exists_twoForm (hD : IsStructureOf D S G)
    (h : IsCobordism V G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hV : ∀ t, ∀ x ∈ V t, (t, x) ∉ S) (hJ : IsOrbifoldComplex S J)
    (ho : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (J t x)ᵀ * G t x * J t x = G t x) {c₁ c₀ : ℝ}
    (hc : c₁ ≤ c₀) (hk₁ : QuaternionBundle.Ends.IsReadAt Z (.inl 0) V R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) V₁ R₁ r₁ c₁)
    (hk₀ : QuaternionBundle.Ends.IsReadAt Z (.inr 0) V R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) V₀ R₀ r₀ c₀)
    (hG₁ : ∀ t < c₁, ∀ x ∈ V₁, G t x = productGram (G₁ x))
    (hG₀ : ∀ t > c₀, ∀ x ∈ V₀, G t x = productGram (G₀ x)) {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm}
    {w₁ w₀ : Fin 3 → ℍ[ℝ] → ℝ} (hv₁ : ∀ x, r₁ x ∈ V₁ → v₁.toFun x = -readField G₁ R₁ r₁ w₁ x)
    (hv₀ : ∀ x, r₀ x ∈ V₀ → v₀.toFun x = -readField G₀ R₀ r₀ w₀ x)
    (hJ₁ : ∀ t < c₁ - 1, ∀ x ∈ V₁, ∀ u : Pair,
      (applyMatrix (fun y => -(J t y)ᵀ) u).1 x = (complexStructure G₁ w₁ u).1 x ∧
        ∀ k, (applyMatrix (fun y => -(J t y)ᵀ) u).2 k x = (complexStructure G₁ w₁ u).2 k x)
    (hJ₀ : ∀ t > c₀ + 1, ∀ x ∈ V₀, ∀ u : Pair,
      (applyMatrix (fun y => -(J t y)ᵀ) u).1 x = (complexStructure G₀ w₀ u).1 x ∧
        ∀ k, (applyMatrix (fun y => -(J t y)ᵀ) u).2 k x = (complexStructure G₀ w₀ u).2 k x) :
    ∃ w : F.TwoForm, w.IsOf V G R (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) J ∧
      QuaternionBundle.Ends.IsAtEnds Z (fun | .inl _ => v₁ | .inr _ => v₀) w ∧
      T.IsFormOver sphereFrame.cylinder
        (fun p => G p.1 (toQuaternion p.2) * J p.1 (toQuaternion p.2)) (fun p => p) w.toFun
        {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion p.2 ∈ V p.1} := by
  classical
  let r (q : ConeManifold D) : ℝ × ℍ[ℝ] := (q.1, toQuaternion q.2)
  let w (q : ConeManifold D) : PiLp 2 fun _ : Fin 3 => ℝ :=
    if toQuaternion q.2 ∈ V q.1 then structureForm G R J r q else
      if q.1 < c₁ then v₁.toFun ((Z.endAt (.inl 0)).map.symm q).2 else
        v₀.toFun ((Z.endAt (.inr 0)).map.symm q).2
  have hw {q : ConeManifold D} (hq : toQuaternion q.2 ∈ V q.1) : w q = structureForm G R J r q :=
    if_pos hq
  have h1 {q : ConeManifold D} (hq : toQuaternion q.2 ∈ V q.1) :
      ‖structureForm G R J r q‖ = 1 ∧ ∀ u : PairPath,
        InstantonKnot.readPath R r (oneFormStructure J u) q = -InstantonKnot.formProduct ℍ[ℝ]
            (fieldForm (structureForm G R J r q)) (InstantonKnot.readPath R r u q) ∧
          InstantonKnot.readValue R r (valueStructure G J u) q = -InstantonKnot.formProduct ℍ[ℝ]
            (fieldForm (structureForm G R J r q)) (InstantonKnot.readValue R r u q) := by
    have h' : IsCobordism V G A₀ R F r := h
    have e1 : r (proj (lift q : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) _)) = r q :=
      congrArg r (proj_lift q)
    have h2 := structureForm_eq (J := J) (y := lift q) h'.isReading
    simp only [structureForm, InstantonKnot.readPath, InstantonKnot.readValue, Function.comp_apply,
      e1] at h2
    have h3 : ‖toQuaternion q.2‖ = 1 := h'.norm_eq_one q
    exact h2 hq (hJ.mul_self _ _ h3) (hJ.isPositive _ _ h3 (hV _ _ hq)) (ho _ _ h3 (hV _ _ hq))
  have hn (q : ConeManifold D) : ‖w q‖ = 1 := by
    by_cases hq : toQuaternion q.2 ∈ V q.1
    · rw [hw hq]
      exact (h1 hq).1
    · simp only [w, if_neg hq]
      split_ifs
      exacts [v₁.norm_eq_one _, v₀.norm_eq_one _]
  have he₁ (p : ℝ × N₁.Slice) (hp1 : 1 < -1 * p.1) :
      w ((Z.endAt (.inl 0)).map p) = v₁.toFun p.2 := by
    have hp : 0 < -1 * p.1 := one_pos.trans hp1
    have e1 : r ((Z.endAt (.inl 0)).map p) = (p.1 + c₁, r₁ p.2) := hk₁.map_eq p hp
    by_cases hq : r₁ p.2 ∈ V₁
    · rw [hw ((hk₁.mem_iff hp).2 hq), hv₁ _ hq]
      exact structureForm_eq_readField e1 (hk₁.frame_eq p.1 hp hq) (hG₁ _ (by linarith) _ hq)
        fun u k => (hJ₁ _ (by linarith) _ hq u).2 k
    · refine (if_neg fun h => hq ((hk₁.mem_iff hp).1 h)).trans ((if_pos ?_).trans
        (congrArg (fun q => v₁.toFun q.2) ((Z.endAt (.inl 0)).map.left_inv
          (((Z.endAt (.inl 0)).mem_source_map p).2 hp))))
      change (r _).1 < c₁
      rw [e1]
      linarith
  have he₀ (p : ℝ × N₀.Slice) (hp1 : 1 < 1 * p.1) :
      w ((Z.endAt (.inr 0)).map p) = v₀.toFun p.2 := by
    have hp : 0 < 1 * p.1 := one_pos.trans hp1
    have e1 : r ((Z.endAt (.inr 0)).map p) = (p.1 + c₀, r₀ p.2) := hk₀.map_eq p hp
    by_cases hq : r₀ p.2 ∈ V₀
    · rw [hw ((hk₀.mem_iff hp).2 hq), hv₀ _ hq]
      exact structureForm_eq_readField e1 (hk₀.frame_eq p.1 hp hq) (hG₀ _ (by linarith) _ hq)
        fun u k => (hJ₀ _ (by linarith) _ hq u).2 k
    · refine (if_neg fun h => hq ((hk₀.mem_iff hp).1 h)).trans ((if_neg ?_).trans
        (congrArg (fun q => v₀.toFun q.2) ((Z.endAt (.inr 0)).map.left_inv
          (((Z.endAt (.inr 0)).mem_source_map p).2 hp))))
      change ¬ (r _).1 < c₁
      rw [e1]
      linarith
  have hU : IsOpen {q : ConeManifold D | toQuaternion q.2 ∈ V q.1} := by
    have h' : IsCobordism V G A₀ R F r := h
    convert h'.isReading.isOpen.preimage h'.continuous using 1
    ext q
    have e1 : ‖toQuaternion q.2‖ = 1 := h'.norm_eq_one q
    simp [r, e1]
  obtain ⟨C, hC⟩ : ∃ C, T.IsRoughTwoForm {q : ConeManifold D | toQuaternion q.2 ∉ V q.1} C w := by
    refine Z.exists_isRoughTwoForm (R := 1) (fun k y s t hs ht => ?_)
      (fun k y s t hs ht h => ?_) fun x => ?_
    · rcases k with i | i <;> obtain rfl := Subsingleton.elim i 0
      · exact (he₁ (s, y) hs).trans (he₁ (t, y) ht).symm
      · exact (he₀ (s, y) hs).trans (he₀ (t, y) ht).symm
    · rcases k with i | i <;> obtain rfl := Subsingleton.elim i 0
      · exact fun h' => h ((hk₁.mem_iff (p := (s, y)) (one_pos.trans hs)).2
          ((hk₁.mem_iff (p := (t, y)) (one_pos.trans ht)).1 h'))
      · exact fun h' => h ((hk₀.mem_iff (p := (s, y)) (one_pos.trans hs)).2
          ((hk₀.mem_iff (p := (t, y)) (one_pos.trans ht)).1 h'))
    · obtain ⟨C, hC⟩ := hD.exists_norm_gradient_le h hV hJ ho x
      refine ⟨C, hC.mono fun z hz hzV => ?_⟩
      have e1 : (fun q => fieldForm (w q)) =ᶠ[𝓝 z]
          fun q => fieldForm (structureForm G R J r q) := by
        filter_upwards [hU.mem_nhds (not_not.1 hzV)] with q hq using congrArg fieldForm (hw hq)
      obtain ⟨h2, h3⟩ := hz (not_not.1 hzV)
      exact ⟨h2.congr_of_eventuallyEq e1, (congrArg norm (PiLp.ext fun i =>
        MetricBundle.deriv_congr_of_eventuallyEq e1 i)).trans_le h3⟩
  obtain ⟨u, hu⟩ := QuaternionBundle.exists_twoForm (F := F) (fun _ => h.isThin) hC hn
  refine ⟨u, ⟨fun μ ν => (hJ.contDiffOn μ ν).mono fun q hq => ⟨fun h0 => ?_, hV _ _ hq⟩,
    fun a x hx => ?_, fun a x hx => ?_⟩, ⟨1, fun k p hp => ?_⟩, fun y hy hyV => ?_⟩
  · obtain ⟨x, hx⟩ := h.mem_range hq
    have h2 := (congrArg (fun z : ℝ × ℍ[ℝ] => ‖z.2‖) hx).symm.trans (h.norm_eq_one x)
    simp [h0] at h2
  · rw [hu, hw hx]
    exact ((h1 hx).2 a).1
  · rw [hu, hw hx]
    exact ((h1 hx).2 a).2
  · rw [hu]
    rcases k with i | i <;> obtain rfl := Subsingleton.elim i 0
    · exact he₁ p hp
    · exact he₀ p hp
  · rw [hu, hw hyV]
    exact h.isFormOver_structureForm hV hJ ho y hy hyV

end FurtherProofs.Orbifold
