/-
Transported signs over a cobordism along gauge transformations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.TransportAppend
import Canon.Lemmas.InstantonFloer.CobordismEnds
import Canon.Lemmas.InstantonFloer.OrthogonalStructure
import Canon.Lemmas.FurtherNotions.MovingGauge.Covariance
import Canon.Lemmas.FurtherProofs.SingularCobordism.Frame
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear

/-!
# Transported signs along gauge transformations

Let a gauge transformation over a cobordism carry a connection to another one, and let it be
constant in the time on both ends.  Then transport along the operators of the second connection
carries framings of the ends to each other with the same sign as for the first one, when the
framings are carried along the gauge transformations of the ends.

## Main results

* `SingularInstanton.CobordismData.isCovariantTerm`: the perturbations are carried along.
* `SingularInstanton.CobordismData.hasTransportSign_of_gauge`: **the signs agree**.
-/

open scoped ContDiff Quaternion Topology
open Filter Set FurtherNotions.MovingGauge
open Metric (sphere)
open GaugeAnalysis.InstantonChain (extendOne extendOne_of_mem inv_eq_star)
open FurtherProofs.InstantonKnot (IsSmoothOver component)

noncomputable section

namespace SingularInstanton

section Norms

variable (G : Gram4)

private theorem conj_value {q : ℍ[ℝ]} {u w : PairPath} {p : ℝ × EuclideanSpace ℝ (Fin 4)}
    (h : valueAt w p = conjValue q (valueAt u p)) :
    (w p.1).1 (toQuaternion p.2) = star q * (u p.1).1 (toQuaternion p.2) * q ∧
      ∀ a, (w p.1).2 a (toQuaternion p.2) = star q * (u p.1).2 a (toQuaternion p.2) * q :=
  ⟨congrArg Prod.fst h, fun a => congrFun (congrArg Prod.snd h) a⟩

theorem isConjInvariant_formNorm : IsConjInvariant (formNorm G) := fun q u w p hq h => by
  have h1 := SingularInstanton.inner_conj hq
  simp only [inv_eq_star hq] at h1
  simp [formNorm, conj_value h, h1, hq]

theorem isConjInvariant_selfDualNorm : IsConjInvariant (selfDualNorm G) := fun q u w p hq h => by
  have h1 := SingularInstanton.inner_conj hq
  simp only [inv_eq_star hq] at h1
  simp [selfDualNorm, conj_value h, h1, hq]

end Norms

section Structures

variable {S : SobolevData} (m : Move S)

/-- Fields of matrices which act on the components of sections commute with moves that do so on
paths. -/
private theorem mapClass_cls (K : Gram4)
    (h : ∀ u : PairPath, (fun t => applyMatrix (K t) (m.path u t)) =
      m.path fun t => applyMatrix (K t) (u t)) (u : SectionClass) :
    mapClass (fun u t => applyMatrix (K t) (u t)) (m.cls u) =
      m.cls (mapClass (fun u t => applyMatrix (K t) (u t)) u) := by
  rw [mapClass, mapClass, ← m.toClass_path, ← h]
  refine toClass_congr ((m.valueAt_ofClass_cls u).mono fun p hp => ?_)
  exact congrArg (fun v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) =>
    (K p.1 (toQuaternion p.2) 0 0 • v.1 + ∑ l : Fin 3, K p.1 (toQuaternion p.2) 0 l.succ • v.2 l,
      fun k : Fin 3 => K p.1 (toQuaternion p.2) k.succ 0 • v.1 +
        ∑ l : Fin 3, K p.1 (toQuaternion p.2) k.succ l.succ • v.2 l)) hp

end Structures

section Borders

variable {V : Set ℍ[ℝ]} {G : Gram} {b : Border PairPath PairPath}

/-- **Borders which are moved far out** are carried along a gauge transformation over a cobordism
and along its limit to the same borders. -/
private theorem eventually_transport_pathConj (hb : (cylinderData V G).IsTestBorder b)
    {k : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hk : ∀ t x, ‖k t x‖ = 1) {v : ℍ[ℝ] → ℍ[ℝ]} {l : Filter ℝ} {τ : ℝ → ℝ}
    (h : ∀ C, ∀ᶠ i in l, ∀ t, |t| ≤ C → EqOn (k (t + τ i)) v V) :
    ∀ᶠ i in l, (b.transport (shift (τ i)) (shift (-τ i))).transport (pathConj k)
      (pathConj fun t x => star (k t x)) =
        (b.transport (gaugeConj v) (gaugeConj v⁻¹)).transport (shift (τ i)) (shift (-τ i)) := by
  have key {φ : PairPath} (hφ : φ ∈ (cylinderData V G).testSections) : ∀ᶠ i in l, ∀ t x,
      ((φ t).1 x = 0 ∧ ∀ a, (φ t).2 a x = 0) ∨ k (t + τ i) x = v x := by
    obtain ⟨-, -, -, K, hK, hKV, h0⟩ := hφ
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
    filter_upwards [h C] with i hi t x
    by_cases hp : (t, x) ∈ K
    · exact .inr (hi t (hC _ hp) (hKV _ hp))
    · exact .inl (h0 t x hp)
  choose η hη hη' using hb.2
  filter_upwards [eventually_all.2 fun j => key (hb.1 j), eventually_all.2 fun j => key (hη j)]
    with i h1 h2
  refine congrArg₂ (fun ψ Q => (⟨b.m, b.n, ψ, Q, b.M⟩ : Border PairPath PairPath))
    (funext fun j => funext fun s => ?_) (funext fun u => funext fun j => ?_)
  · have h3 (x : ℍ[ℝ]) := h1 j (s - τ i) x
    simp only [sub_add_cancel] at h3
    change pathConj k (shift (τ i) (b.ψ j)) s = shift (τ i) (gaugeConj v (b.ψ j)) s
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      rcases h3 x with h4 | h4 <;> simp [pathConj, gaugeConj, shift, h4]
  · refine (congrFun (hη' j) _).symm.trans (Eq.trans ?_ (congrFun (hη' j) _))
    refine MeasureTheory.integral_congr_ae (.of_forall fun p => ?_)
    rcases h2 j p.1 (toQuaternion p.2) with h4 | h4
    · simp [valueAt, h4]
    · have h5 := hk (p.1 + τ i) (toQuaternion p.2)
      have h6 := inv_eq_star h5
      rw [h4] at h5 h6
      simp [valueAt, pathConj, gaugeConj, shift, h4, ← h6]

end Borders

section Move

variable {W : ℝ → Set ℍ[ℝ]} {G J : Gram4} {P : ℝ → Form → Form} {A A' : PairPath}
  {b₁ b₁' : ℝ → Border PairPath PairPath} {b₀ b₀' : Border PairPath PairPath} {σ : ℤ}

/-- **Transported signs** of connections whose operators correspond under a move. -/
private theorem hasTransportSign_of_move (m : Move (cobordismSpaces W G))
    (hm : ∀ s, m.Intertwines (deformedOperator W G P J A s) (deformedOperator W G P J A' s))
    (hI : ∀ u, mapClass (oneFormStructure J) (m.cls u) = m.cls (mapClass (oneFormStructure J) u))
    (hI' : ∀ u, mapClass (valueStructure G J) (m.cls u) =
      m.cls (mapClass (valueStructure G J) u))
    (h₁ : ∀ᶠ T in atTop, (cobordismSpaces W G).IsTestBorder (b₁ T) ∧
      (b₁ T).transport m.path m.path.symm = b₁' T)
    (h₀ : ∀ᶠ T in atTop, (cobordismSpaces W G).IsTestBorder (b₀.transport (shift T) (shift (-T))) ∧
      (b₀.transport (shift T) (shift (-T))).transport m.path m.path.symm =
        b₀'.transport (shift T) (shift (-T)))
    (h : HasTransportSign W G P J b₁ b₀ A σ) : HasTransportSign W G P J b₁' b₀' A' σ := by
  obtain ⟨hσ, ⟨f, hf⟩, h⟩ := h
  refine ⟨hσ, ⟨_, (hm _).isComplexFraming hI hI' hf⟩, fun f' hf' => ?_⟩
  have hs {F : SectionClass → SectionClass} (hF : ∀ u, F (m.cls u) = m.cls (F u))
      (u : SectionClass) : F (m.symm.cls u) = m.symm.cls (F u) :=
    (m.cls.symm_apply_eq.2 (by rw [← hF]; exact congrArg F (m.cls.apply_symm_apply u).symm)).symm
  have h3 := (hm _).symm.isComplexFraming (hs hI) (hs hI') hf'
  have h4 : (f'.transport m.symm.path m.symm.path.symm).transport m.path m.path.symm = f' :=
    congrArg₂ (fun ψ Q => (⟨f'.m, f'.n, ψ, Q, f'.M⟩ : Border PairPath PairPath))
      (funext fun j => m.path.apply_symm_apply (f'.ψ j))
        (funext fun u => congrArg f'.Q (m.path.apply_symm_apply u))
  filter_upwards [h _ h3] with ε ⟨T₀, hT₀⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (h₁.and h₀)
  refine ⟨max T₀ T₁, fun T hT => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hT₁ T ((le_max_right _ _).trans hT)
  have h5 := m.transportSign_push (fun r => hm (gluingCutoff T r))
    (hT₀ T ((le_max_left _ _).trans hT))
  have h6 (c d : Border SectionClass SectionClass) :
      m.push (c.append d) = (m.push c).append (m.push d) :=
    FloerAnalysis.Orientation.transport_append m.cls m.cls.symm c d
  rwa [← m.classBorder_transport e1, e2, classBorder_append, h6, ← m.classBorder_transport e3, e4,
    ← m.classBorder_transport h3.1, h4, ← classBorder_append] at h5

end Move

/-- The term of a perturbation on an end is carried along by gauge transformations. -/
private theorem starTwo_variation_conj {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    {f : Form → ℝ} (hf : IsHolonomyPerturbation Γ.complement a.metric M f) {k : ℍ[ℝ] → ℍ[ℝ]}
    (hk : k ∈ gaugeGroup Γ.complement) {B B' : Form}
    (h : ∀ i, ∀ x ∈ Γ.complement, B' i x = gaugeTransform k B i x) (p q : ℝ) (i : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) :
    starTwo a.metric (p • variation Γ.complement a.perturbation B' +
        q • variation Γ.complement f B') i x =
      star (k x) * starTwo a.metric (p • variation Γ.complement a.perturbation B +
        q • variation Γ.complement f B) i x * k x := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  rw [← inv_eq_star (hk.2 x hx)]
  refine GaugeAnalysis.InstantonChain.starTwo_conj a.metric k i fun d => ?_
  rw [GaugeAnalysis.InstantonChain.variation_eq_conj hU hV a.isAdmissible.2.2.2.1 hk h,
    GaugeAnalysis.InstantonChain.variation_eq_conj hU hV hf hk h, inv_eq_star (hk.2 x hx)]
  simp [mul_add, add_mul]

namespace CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)

/-- **The perturbation of a cobordism** is carried along by gauge transformations. -/
theorem isCovariantTerm : IsCovariantTerm c.complement c.perturbation := by
  intro t k hk B B' h a x hx
  simp only [perturbation, endPerturbation]
  split_ifs with h1 h2
  · rw [c.complement_of_nonpos h1] at hk h hx
    exact starTwo_variation_conj a₁ c.isHolonomyPerturbation₁ hk h _ _ a hx
  · rw [c.complement_of_one_le h2] at hk h hx
    exact starTwo_variation_conj a₀ c.isHolonomyPerturbation₀ hk h _ _ a hx
  · simp

/-- **Transported signs** do not change along a gauge transformation over a cobordism which is
constant in the time on both ends, when the framings of the ends are carried along. -/
theorem hasTransportSign_of_gauge {J : Gram4}
    (hJ : ∀ μ ν, IsSmoothOver c.complement fun t x => J t x μ ν)
    {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hg : IsSmoothOver c.complement g)
    (h1 : ∀ t, ∀ x ∈ c.complement t, ‖g t x‖ = 1) {v₁ v₀ : ℍ[ℝ] → ℍ[ℝ]} {m : ℝ}
    (hv₁ : ∀ t ≤ -m, EqOn (g t) v₁ Γ₁.complement) (hv₀ : ∀ t ≥ m, EqOn (g t) v₀ Γ₀.complement)
    {A A' : PairPath} (hA : ∀ t, ∀ x ∈ c.complement t, (A' t).1 x = (g t x)⁻¹ * (A t).1 x * g t x +
      (g t x)⁻¹ * deriv (fun s => g s x) t ∧ ∀ a, (A' t).2 a x = gaugeTransform (g t) (A t).2 a x)
    {b₁ b₀ : Border PairPath PairPath}
    (hb₁ : (cylinderData Γ₁.complement a₁.metric).IsTestBorder b₁)
    (hb₀ : (cylinderData Γ₀.complement a₀.metric).IsTestBorder b₀) {σ : ℤ}
    (h : HasTransportSign c.complement c.metric c.perturbation J
      (fun T => b₁.transport (shift (-T)) (shift T)) b₀ A σ) :
    HasTransportSign c.complement c.metric c.perturbation J
      (fun T => (b₁.transport (gaugeConj v₁) (gaugeConj v₁⁻¹)).transport (shift (-T)) (shift T))
      (b₀.transport (gaugeConj v₀) (gaugeConj v₀⁻¹)) A' σ := by
  have hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} :=
    have h := FurtherProofs.Orbifold.isClosedEmbedding_cylinderPoint.continuous
    FurtherProofs.Orbifold.isOpen_sliceComplement (c.isSurface.isClosed.preimage h)
      (c.isSheet.1.preimage h)
  have hW1 : ∀ t, ∀ x ∈ c.complement t, ‖x‖ = 1 := fun _ _ hx => hx.1
  set k : ℝ → ℍ[ℝ] → ℍ[ℝ] := fun t => extendOne (c.complement t) (g t)
  have hk : IsGaugePath c.complement k := isGaugePath_extendOne hg h1
  let μ : Move (cobordismSpaces c.complement c.metric) := IsGaugePath.moveOver hW hW1
    (isConjInvariant_formNorm _) (isConjInvariant_selfDualNorm _) hk
  have e {u : PairPath} (hu : ∀ t, ∀ x ∉ c.complement t, (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0) :
      pathConj k u = pathConj g u := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      by_cases hx : x ∈ c.complement t <;>
        simp [pathConj, gaugeConj, k, extendOne_of_mem, hx, hu t x]
  have hK (K : Gram4) (u : PairPath) : (fun t => applyMatrix (K t) (μ.path u t)) =
      μ.path fun t => applyMatrix (K t) (u t) := funext fun t => applyMatrix_conjPair _ (k t) (u t)
  refine hasTransportSign_of_move μ (fun s φ hφ => ?_) (mapClass_cls μ _ (hK _))
    (mapClass_cls μ _ (hK _)) ?_ ?_ h
  · have hs (ν : Fin 4) : IsSmoothOver c.complement (component φ ν) := by
      have hne : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} ⊆ {p | p.2 ≠ 0} :=
        fun p hp h => by simpa [h] using hW1 _ _ hp
      exact ν.cases (hφ.1.mono hne) fun a => (hφ.2.1 a).mono hne
    have hsJ (ν : Fin 4) : IsSmoothOver c.complement (component (oneFormStructure J φ) ν) := by
      have h2 : component (oneFormStructure J φ) ν = fun t x =>
          ∑ κ, -J t x κ ν • component φ κ t x := by
        funext t x
        rw [Fin.sum_univ_succ]
        exact ν.cases rfl fun a => rfl
      rw [h2]
      exact ContDiffOn.sum fun κ _ => (hJ κ ν).neg.smul (hs κ)
    change deformedOperator _ _ _ _ _ _ (pathConj k φ) = pathConj k _
    rw [e fun t x hx => ?_, e fun t x hx => ?_]
    · exact deformedOperator_pathConj hW hW1
        (fun _ _ => c.isOrbifoldMetricAlong.isSmoothOver _ _)
        (fun t x hx => (c.isOrbifoldMetricAlong.posDef hx.1 hx.2.1).det_pos) c.isCovariantTerm hg h1
          hA hs hsJ s
    · constructor <;>
        simp [deformedOperator, valueStructure, applyMatrix, cobordismOperator, restrict, hx]
    · obtain ⟨-, -, -, K, -, hK, h0⟩ := hφ
      exact h0 t x fun h => hx (hK _ h)
  · have hc (C : ℝ) : ∀ᶠ T in atTop, ∀ t, |t| ≤ C → t + -T ≤ 0 ∧ t + -T ≤ -m := by
      filter_upwards [eventually_ge_atTop (C + |m|)] with T hT t ht
      constructor <;> linarith [le_abs_self t, le_abs_self m, abs_nonneg m]
    filter_upwards [hb₁.eventually_transport (S' := cobordismSpaces c.complement c.metric)
      (τ := fun T => -T) (fun _ => rfl) fun C => (hc C).mono fun T hT t ht =>
        c.complement_of_nonpos (hT t ht).1, eventually_transport_pathConj hb₁ hk.norm_eq_one
          (τ := fun T => -T) (v := v₁) fun C => (hc C).mono fun T hT t ht x hx =>
            (extendOne_of_mem ((c.complement_of_nonpos (hT t ht).1).ge hx)).trans
              (hv₁ _ (hT t ht).2 hx)] with T h2 h3
    simp only [neg_neg] at h2 h3
    exact ⟨h2, h3⟩
  · have hc (C : ℝ) : ∀ᶠ T in atTop, ∀ t, |t| ≤ C → 1 ≤ t + T ∧ m ≤ t + T := by
      filter_upwards [eventually_ge_atTop (C + |m| + 1)] with T hT t ht
      constructor <;> linarith [neg_abs_le t, le_abs_self m, abs_nonneg m]
    filter_upwards [hb₀.eventually_transport (S' := cobordismSpaces c.complement c.metric)
      (τ := fun T => T) (fun _ => rfl) fun C => (hc C).mono fun T hT t ht =>
        c.complement_of_one_le (hT t ht).1, eventually_transport_pathConj hb₀ hk.norm_eq_one
          (τ := fun T => T) (v := v₀) fun C => (hc C).mono fun T hT t ht x hx =>
            (extendOne_of_mem ((c.complement_of_one_le (hT t ht).1).ge hx)).trans
              (hv₀ _ (hT t ht).2 hx)] with T h2 h3
    exact ⟨h2, h3⟩

end CobordismData

end SingularInstanton
