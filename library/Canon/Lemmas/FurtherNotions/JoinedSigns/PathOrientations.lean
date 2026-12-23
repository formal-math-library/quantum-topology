/-
The orientation of a path of singular connections which orientations of its two ends give.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.FramingClasses
import Canon.Lemmas.FurtherNotions.JoinedSigns.PathSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.Oriented

/-!
# Orientations of paths

Orientations of two singular connections give one orientation of the path that joins them.  For
coherent signs over the cylinder its sign is the product of the signs of the two ends.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.isLine_endPath`: the linearised operator of the
  path.
* `SingularInstanton.AuxData.IsReadOver.isPathOrientation_iff`: **the orientation of the path.**
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold.WeightedSpaces.IsReadBy

set_option maxSynthPendingDepth 3

section Path

variable {N : SliceDatum (𝓡 3)} [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {V : Set ℍ[ℝ]}
  {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]} {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ}
  {v : N.UnitForm} {𝒮 : WeightedSpaces N V G} {θ β : Form} {K : ℝ →ᵇ N.ZeroTerm}

/-- The path over the orbifold. -/
theorem isConnectionPath_endPath (h : IsSphere V G A₀ R N.bundle r)
    (hθ : θ ∈ configurationSpace V G A₀) (hβ : β ∈ configurationSpace V G A₀)
    (hK : N.term.AreJoinedTerms (h.isConnection_toForm hβ) (h.isConnection_toForm hθ) K) :
    ∃ hc : N.bundle.IsConnectionPath fun t =>
        toForm V R r N.bundle (endPath θ β endTransition t - A₀),
      ∀ t, K t = N.term.limitTerm (hc.isConnection t) := by
  have h1 (g : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hg : g = fun t =>
      toForm V R r N.bundle (β - A₀) + endTransition t •
        (toForm V R r N.bundle (θ - A₀) - toForm V R r N.bundle (β - A₀))) :
      ∃ hc : N.bundle.IsConnectionPath g, ∀ t, K t = N.term.limitTerm (hc.isConnection t) := by
    subst hg
    exact ⟨hK.isConnectionPath, hK.apply_eq⟩
  exact h1 _ (funext (h.toForm_endPath hθ hβ endTransition))

/-- **The linearised operator of the path** that joins two connections. -/
theorem isLine_endPath (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    (hθ : θ ∈ configurationSpace V G A₀) (hβ : β ∈ configurationSpace V G A₀)
    (hK : N.term.AreJoinedTerms (h.isConnection_toForm hβ) (h.isConnection_toForm hθ) K) :
    𝒮.IsLine (linearizedOperator V G f (endPath θ β endTransition)) K := by
  obtain ⟨hc, hc'⟩ := isConnectionPath_endPath h hθ hβ hK
  have h1 := h𝒮.isLine_transitionOperator h hf hw hv (h.endPath_mem hθ hβ endTransition) hc
    (continuous_const (y := 0)) (c := K) fun t => by simp [hc' t]
  have e : transitionOperator V G f w (endPath θ β endTransition) (fun _ => 0) =
      linearizedOperator V G f (endPath θ β endTransition) := by
    funext u t
    simp [transitionOperator, linearizedOperator]
  rwa [e] at h1

end Path

end FurtherProofs.Orbifold.WeightedSpaces.IsReadBy

namespace SingularInstanton.AuxData

open FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- The auxiliary data `a` of a link with an arc are read over the orbifold of the slice `N`, on the
weighted spaces `𝒮`, and the vector field `J` as the two-form `v`. -/
structure IsReadOver (a : AuxData Γ M) (J : TangentField Γ.link) (N : SliceDatum (𝓡 3)) (R : Gram)
    (r : N.Slice → ℍ[ℝ]) (v : N.UnitForm) (𝒮 : WeightedSpaces N Γ.complement a.metric) : Prop where
  isSphere : IsSphere Γ.complement a.metric M R N.bundle r
  isTermOf : IsTermOf Γ.complement R r a.metric M a.perturbation N.term
  toFun_eq : ∀ x, r x ∈ Γ.complement →
    v.toFun x = -readField a.metric R r (unitField a.metric J.toFun) x
  isReadBy : 𝒮.IsReadBy R r

namespace IsReadOver

variable {a : AuxData Γ M} {J : TangentField Γ.link} {N : SliceDatum (𝓡 3)}
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {R : Gram} {r : N.Slice → ℍ[ℝ]}
  {v : N.UnitForm} {𝒮 : WeightedSpaces N Γ.complement a.metric} {β : Form} {K : ℝ →ᵇ N.ZeroTerm}
  {ι : Type*} {x : ι → N.ZeroTerm} {ε₀ : ℝ} {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns} {i j : ι}

variable (h : a.IsReadOver J N R r v 𝒮)
  (hβ : β ∈ configurationSpace Γ.complement a.metric M) (hς : SliceDatum.AreLimitSigns v x ε₀ ς)
  (hj : N.term.limitTerm (h.isSphere.isConnection_toForm hβ) = x j)
include h hβ hς hj

/-- **Signs of the framings of a connection.** -/
theorem areSigns_endOperator : (cylinderData Γ.complement a.metric).AreSigns (endOperator
    Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β)
      (𝒮.HasSign (v.switch (x j)) (ς (.inl j) (.inr j))) := by
  have h1 := h.isReadBy.isLine_endOperator h.isSphere h.isTermOf
    (h.isSphere.isReading.smoothOn_unitField
      (fun q hq => (h.isSphere.eq_inter_sphere.le hq).2) J) h.toFun_eq hβ
      (h.isSphere.isConnection_toForm hβ) rfl
  rw [hj] at h1
  have hl := SliceDatum.tendsto_switch v (x j)
  exact h1.areSigns (hς.areSmallSigns (.inr j) (.inl j)) hl.1 hl.2

variable (hθ : a.basepoint ∈ configurationSpace Γ.complement a.metric M)
  (hi : N.term.limitTerm (h.isSphere.isConnection_toForm hθ) = x i)
  (hK : N.term.AreJoinedTerms (h.isSphere.isConnection_toForm hβ)
    (h.isSphere.isConnection_toForm hθ) K)
include hθ hi hK

/-- **Signs of the framings of a path** from the base point. -/
theorem areSigns_endPath : (cylinderData Γ.complement a.metric).AreSigns (linearizedOperator
    Γ.complement a.metric a.perturbation (endPath a.basepoint β endTransition))
      (𝒮.HasSign K (ς (.inl j) (.inl i))) := by
  have h1 := h.isReadBy.isLine_endPath h.isSphere h.isTermOf
    (h.isSphere.isReading.smoothOn_unitField
      (fun q hq => (h.isSphere.eq_inter_sphere.le hq).2) J) h.toFun_eq hθ hβ hK
  have h₀ : Tendsto K atBot (𝓝 (x i)) := hi ▸ hK.tendsto_atBot
  have h₁ : Tendsto K atTop (𝓝 (x j)) := hj ▸ hK.tendsto_atTop
  exact h1.areSigns (hς.areSmallSigns (.inl i) (.inl j)) h₀ h₁

/-- The transported sign along the path. -/
private theorem isTransportSign_iff :
    (∃ c, (cylinderData Γ.complement a.metric).IsComplexFraming (transitionOperator Γ.complement
        a.metric a.perturbation (unitField a.metric J.toFun) (endPath a.basepoint β endTransition)
          fun _ => 1) (fun u t => complexStructure a.metric (unitField a.metric J.toFun) (u t))
            (fun u t => complexStructure a.metric (unitField a.metric J.toFun) (u t)) c) ∧
    ∀ c, (cylinderData Γ.complement a.metric).IsComplexFraming (transitionOperator Γ.complement
        a.metric a.perturbation (unitField a.metric J.toFun) (endPath a.basepoint β endTransition)
          fun _ => 1) (fun u t => complexStructure a.metric (unitField a.metric J.toFun) (u t))
            (fun u t => complexStructure a.metric (unitField a.metric J.toFun) (u t)) c →
    ∀ {k p q : Border PairPath PairPath} {sk sp sq τ : ℤ},
      (cylinderData Γ.complement a.metric).IsTestBorder k →
      (cylinderData Γ.complement a.metric).IsTestBorder p →
      (cylinderData Γ.complement a.metric).IsTestBorder q →
      𝒮.HasSign K (ς (.inl j) (.inl i)) k sk →
      𝒮.HasSign (v.switch (x i)) (ς (.inl i) (.inr i)) p sp →
      𝒮.HasSign (v.switch (x j)) (ς (.inl j) (.inr j)) q sq →
      ((cylinderData Γ.complement a.metric).IsTransportSign
        (fun T r => transitionOperator Γ.complement a.metric a.perturbation
          (unitField a.metric J.toFun) (endPath a.basepoint β (gluingCutoff T (1 - r)))
            (gluingCutoff T r))
        (fun T => (k.transport (shift T) (shift (-T))).append (p.transport (shift (-T)) (shift T)))
        (fun T => (c.transport (shift (-T)) (shift T)).append (q.transport (shift T) (shift (-T))))
        τ ↔ τ = k.productSign p * (sk * sp * sq)) := by
  obtain ⟨hc, hc'⟩ := WeightedSpaces.IsReadBy.isConnectionPath_endPath h.isSphere hθ hβ hK
  have e (T s : ℝ) : endPath a.basepoint β (gluingCutoff T (1 - s)) =
      fun t => endPath a.basepoint β endTransition (t - T + 2 * s * T) :=
    funext fun t => congrArg (fun u => β + endTransition u • (a.basepoint - β)) (by ring)
  simp only [e]
  have h₀ : Tendsto K atBot (𝓝 (x i)) := hi ▸ hK.tendsto_atBot
  have h₁ : Tendsto K atTop (𝓝 (x j)) := hj ▸ hK.tendsto_atTop
  exact h.isReadBy.isTransportSign_path_iff h.isSphere h.isTermOf
    (h.isSphere.isReading.smoothOn_unitField
      (fun q hq => (h.isSphere.eq_inter_sphere.le hq).2) J) h.toFun_eq
      (h.isSphere.endPath_mem hθ hβ endTransition) hc hc' h₀ h₁ hς

/-- **The orientation of a path** that orientations of its two ends give. -/
theorem isPathOrientation_iff {p q : ℤ} (hp : IsUnit p) (hq : IsUnit q)
    {κ : Set (Border PairPath PairPath)} : a.IsPathOrientation J β
      ((cylinderData Γ.complement a.metric).signClass (endOperator Γ.complement a.metric
          a.perturbation (unitField a.metric J.toFun) a.basepoint)
        (𝒮.HasSign (v.switch (x i)) (ς (.inl i) (.inr i))) p,
      (cylinderData Γ.complement a.metric).signClass (endOperator Γ.complement a.metric
          a.perturbation (unitField a.metric J.toFun) β)
        (𝒮.HasSign (v.switch (x j)) (ς (.inl j) (.inr j))) q) κ ↔
    κ = (cylinderData Γ.complement a.metric).signClass (linearizedOperator Γ.complement a.metric
        a.perturbation (endPath a.basepoint β endTransition))
      (𝒮.HasSign K (ς (.inl j) (.inl i))) (p * q) := by
  have aK := h.areSigns_endPath hβ hς hj hθ hi hK
  have aθ := h.areSigns_endOperator hθ hς hi
  have aβ := h.areSigns_endOperator hβ hς hj
  obtain ⟨⟨c, hc₁⟩, h2⟩ := h.isTransportSign_iff hβ hς hj hθ hi hK
  obtain ⟨b₁, hb₁⟩ := aθ.exists_isFraming hp
  obtain ⟨b₀, hb₀⟩ := aβ.exists_isFraming hq
  constructor
  · rintro ⟨hκ, c, hc, h3⟩
    obtain ⟨s, hs, rfl⟩ := aK.mem_orientations_iff.1 hκ
    obtain ⟨k, hk⟩ := aK.exists_isFraming hs
    have h4 := (h2 c hc hk.1.1 hb₁.1.1 hb₀.1.1 hk.2 hb₁.2 hb₀.2).1 (h3 k hk b₁ hb₁ b₀ hb₀)
    have h5 := (mul_eq_left₀ (pow_ne_zero _ (by decide))).1 h4.symm
    obtain rfl : s = p * q := by
      linear_combination p * q * h5 - s * q * q * Int.isUnit_mul_self hp -
        s * Int.isUnit_mul_self hq
    rfl
  · rintro rfl
    refine ⟨aK.signClass_mem (hp.mul hq), c, hc₁, fun k hk b hb b' hb' => ?_⟩
    refine (h2 c hc₁ hk.1.1 hb.1.1 hb'.1.1 hk.2 hb.2 hb'.2).2 ?_
    linear_combination (-k.productSign b) *
      (q * q * Int.isUnit_mul_self hp + Int.isUnit_mul_self hq)

end IsReadOver

end SingularInstanton.AuxData
