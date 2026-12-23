/-
The signs of the orientations of paths for framings of the two ends.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Signs

/-!
# The two ends of an orientation of paths

An orientation of the paths between two singular connections and framings of the operators of the
two connections are compared by a sign.  It is the product of their three signs.

## Main result

* `SingularInstanton.AuxData.IsReadOver.hasEnds_iff`: **the sign of an orientation of paths** for
  framings of its two ends.
-/

open scoped Manifold Quaternion
open SingularInstanton
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton.AuxData.IsReadOver

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} {J : TangentField Γ.link} {N : SliceDatum (𝓡 3)}
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {R : Gram} {r : N.Slice → ℍ[ℝ]}
  {v : N.UnitForm} {𝒮 : WeightedSpaces N Γ.complement a.metric} {α β : Form} {ι : Type*}
  {x : ι → N.ZeroTerm} {ε₀ : ℝ} {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns} {i j : ι}

/-- **The sign of an orientation of paths** for framings of its two ends. -/
theorem hasEnds_iff (h : a.IsReadOver J N R r v 𝒮)
    (hα : α ∈ configurationSpace Γ.complement a.metric M)
    (hβ : β ∈ configurationSpace Γ.complement a.metric M) (hς : SliceDatum.AreLimitSigns v x ε₀ ς)
    (hi : N.term.limitTerm (h.isSphere.isConnection_toForm hα) = x i)
    (hj : N.term.limitTerm (h.isSphere.isConnection_toForm hβ) = x j)
    {κ : a.PathOrientation α β} {s : ℤ} (hs : IsUnit s) (hκ : ∀ A, κ.orientation A =
      (cylinderData Γ.complement a.metric).signClass
        (linearizedOperator Γ.complement a.metric a.perturbation A)
          (𝒮.HasSign (h.pathTerm hα hβ A) (ς (.inl j) (.inl i))) s)
    {p q : Border PairPath PairPath} {sp sq τ : ℤ}
    (hp : (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric J.toFun) α) p)
    (hq : (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric J.toFun) β) q)
    (hp' : 𝒮.HasSign (v.switch (x i)) (ς (.inl i) (.inr i)) p sp)
    (hq' : 𝒮.HasSign (v.switch (x j)) (ς (.inl j) (.inr j)) q sq) :
    κ.HasEnds J p q τ ↔ τ = s * sp * sq := by
  have hσ : N.AreSmallSigns (N.term.limitTerm (h.isSphere.isConnection_toForm hα))
      (N.term.limitTerm (h.isSphere.isConnection_toForm hβ)) (ς (.inl j) (.inl i)) := by
    rw [hi, hj]
    exact hς.areSmallSigns (.inl i) (.inl j)
  have key (A : a.paths α β) := h.isReadBy.isTransportSign_path_iff h.isSphere h.isTermOf
    (h.isSphere.isReading.smoothOn_unitField
      (fun q hq => (h.isSphere.eq_inter_sphere.le hq).2) J) h.toFun_eq (h.isPathOver hα hβ A).mem
      (h.isPathOver hα hβ A).isEndedPath.isConnectionPath (a := h.pathTerm hα hβ A) (fun _ => rfl)
      (hi ▸ (h.tendsto_pathTerm hα hβ A).1) (hj ▸ (h.tendsto_pathTerm hα hβ A).2) hς
  constructor
  · rintro ⟨-, -, h1⟩
    let A : a.paths α β := ⟨_, a.endPath_mem_paths hα hβ⟩
    obtain ⟨c, hc, h2⟩ := h1 A
    obtain ⟨k, hk, hk'⟩ := (h.areSigns hα hβ hσ A).exists_isFraming hs
    exact mul_left_cancel₀ (pow_ne_zero _ (by decide))
      (((key A).2 c hc hk.1 hp.1 hq.1 hk' hp' hq').1 (h2 k (hκ A ▸ ⟨hk, hk'⟩)))
  · rintro rfl
    refine ⟨hp, hq, fun A => ?_⟩
    obtain ⟨⟨c, hc⟩, h2⟩ := key A
    refine ⟨c, hc, fun k hk => ?_⟩
    rw [hκ A] at hk
    exact (h2 c hc hk.1.1 hp.1 hq.1 hk.2 hp' hq').2 rfl

end SingularInstanton.AuxData.IsReadOver
