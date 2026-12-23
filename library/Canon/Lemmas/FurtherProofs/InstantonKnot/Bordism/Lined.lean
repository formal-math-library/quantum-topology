/-
Bordisms whose bundles are given by a line on a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NormalLine

/-!
# Bordisms in four-manifolds with a line

A field of complex lines on an oriented four-manifold with ends gives a bundle.  If the lines do not
depend on the time at the ends, the result is a bordism.  It is determined up to isomorphism, so its
values are numbers which belong to the manifold with its ends and its line.  If the manifold is cut
along slices on which the line does not depend on the time, they are those of a composite.

## Main definitions

* `FurtherProofs.InstantonKnot.FloerSlice.turn N L`: the fibres of the bundle of a slice.
* `FurtherProofs.InstantonKnot.IsLineMark T P K c`: pieces of a cylinder.
* `FurtherProofs.InstantonKnot.Bordism.IsLined X T P U e e'`: the bordism of a part of a
  four-manifold with a line.
* `FurtherProofs.InstantonKnot.IsLineSpace T P e e'`: four-manifolds with a line and ends.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsLined.isIsomorphism`: the bordism is unique.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

namespace FloerSlice

variable (N : FloerSlice) {L : N.Space → Matrix (Fin 2) (Fin 2) ℂ}

open Classical in
/-- The fibres of the bundle of the slice `N`, identified with the quaternions by means of the
line `L`. -/
def turn (L : N.Space → Matrix (Fin 2) (Fin 2) ℂ) : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  if h : ∃ U, N.bundle.IsLineBy L U then h.choose else fun _ => .refl ℝ ℍ[ℝ]

variable {N} in
theorem isLineBy_turn (h : N.bundle.IsOfLine L) : N.bundle.IsLineBy L (N.turn L) := by
  rw [turn, dif_pos h.exists_isLineBy]
  exact h.exists_isLineBy.choose_spec

end FloerSlice

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {P : M → Matrix (Fin 2) (Fin 2) ℂ} {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The bordism `X` is the part `U` of an oriented four-manifold with the line `P`.  From the time
one on its ends are `e` and `e'`, and its fibres there are identified by means of the line. -/
structure Bordism.IsLined (X : Bordism N N') (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4)
    (P : M → Matrix (Fin 2) (Fin 2) ℂ) (U : Set M) (e : ∀ i, ℝ × (N i).Space → M)
    (e' : ∀ k, ℝ × (N' k).Space → M) (a : OpenPartialHomeomorph X.Space M)
    (R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  source_eq : a.source = univ
  target_eq : a.target = U
  isPositive : X.frame.IsPositive T a
  isLineBy : X.bundle.IsLineBy (fun x => P (a x)) R
  incoming (i : ι) (p : ℝ × (N i).Space) : p.1 < -1 → a (X.incoming i p) = e i p
  outgoing (k : κ) (p : ℝ × (N' k).Space) : 1 < p.1 → a (X.outgoing k p) = e' k p
  turn_incoming (i : ι) (p : ℝ × (N i).Space) : p.1 < -1 →
    R (X.incoming i p) = (N i).turn (fun y => P (e i (p.1, y))) p.2
  turn_outgoing (k : κ) (p : ℝ × (N' k).Space) : 1 < p.1 →
    R (X.outgoing k p) = (N' k).turn (fun y => P (e' k (p.1, y))) p.2

namespace Bordism.IsLined

variable {X X' : Bordism N N'} {U : Set M} {e : ∀ i, ℝ × (N i).Space → M}
  {e' : ∀ k, ℝ × (N' k).Space → M} {a : OpenPartialHomeomorph X.Space M}
  {a' : OpenPartialHomeomorph X'.Space M} {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {R' : X'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Uniqueness**: the bordism is determined by the part of the manifold, its ends and the line. -/
theorem isIsomorphism (h : X.IsLined T P U e e' a R) (h' : X'.IsLined T P U e e' a' R') :
    X.IsIsomorphism X' (a.trans a'.symm) fun x => (R x).symm.trans (R' (a'.symm (a x))) := by
  have hx (x : X.Space) : x ∈ a.source := h.source_eq ▸ mem_univ x
  have hx' (x : X'.Space) : x ∈ a'.source := h'.source_eq ▸ mem_univ x
  have hax (x : X.Space) : a x ∈ a'.target := by
    rw [h'.target_eq, ← h.target_eq]
    exact a.map_source (hx x)
  have hj := h.isPositive.trans h'.isPositive.symm
  have hin (i : ι) (p : ℝ × (N i).Space) (hp : p.1 < -1) :
      a'.symm (a (X.incoming i p)) = X'.incoming i p := by
    rw [h.incoming i p hp, ← h'.incoming i p hp, a'.left_inv (hx' _)]
  have hout (k : κ) (p : ℝ × (N' k).Space) (hp : 1 < p.1) :
      a'.symm (a (X.outgoing k p)) = X'.outgoing k p := by
    rw [h.outgoing k p hp, ← h'.outgoing k p hp, a'.left_inv (hx' _)]
  refine ⟨eq_univ_of_forall fun x => ⟨hx x, hax x⟩, eq_univ_of_forall fun x => ⟨?_, ?_⟩, hj,
    fun x p q => ?_, h.isLineBy.isCovered h'.isLineBy hj.contMDiffOn fun x _ => ?_,
    fun i => ⟨1, fun p hp => ⟨hin i p hp, ?_⟩⟩, fun k => ⟨1, fun p hp => ⟨hout k p hp, ?_⟩⟩⟩
  · exact hx' x
  · show a' x ∈ a.target
    rw [h.target_eq, ← h'.target_eq]
    exact a'.map_source (hx' x)
  · obtain ⟨p, rfl⟩ := (R x).surjective p
    obtain ⟨q, rfl⟩ := (R x).surjective q
    simp only [← h.isLineBy.map_mul, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, h'.isLineBy.map_mul]
  · exact congrArg P (a'.right_inv (hax x)).symm
  · rw [hin i p hp, h.turn_incoming i p hp, h'.turn_incoming i p hp,
      LinearIsometryEquiv.symm_trans_self]
  · rw [hout k p hp, h.turn_outgoing k p hp, h'.turn_outgoing k p hp,
      LinearIsometryEquiv.symm_trans_self]

/-- The manifold may be replaced by another one which contains the part. -/
theorem trans {M' : Type} [TopologicalSpace M']
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M']
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M'] {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4}
    {P' : M' → Matrix (Fin 2) (Fin 2) ℂ} (h : X.IsLined T P U e e' a R)
    {b : OpenPartialHomeomorph M M'} (hb : T.IsPositive T' b) (hU : U ⊆ b.source)
    (hP : ∀ x ∈ U, P' (b x) = P x) :
    X.IsLined T' P' (b '' U) (fun i p => b (e i p)) (fun k p => b (e' k p)) (a.trans b) R := by
  have hx (x : X.Space) : a x ∈ U := h.target_eq ▸ a.map_source (h.source_eq ▸ mem_univ x)
  refine ⟨eq_univ_of_forall fun x => ⟨(h.source_eq ▸ mem_univ x : x ∈ a.source), hU (hx x)⟩, ?_,
    h.isPositive.trans hb, ?_, fun i p hp => congrArg b (h.incoming i p hp),
    fun k p hp => congrArg b (h.outgoing k p hp), fun i p hp => ?_, fun k p hp => ?_⟩
  · ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨b.symm z, h.target_eq ▸ h2, b.right_inv h1⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨b.map_source (hU hx), ?_⟩
      show b.symm (b x) ∈ a.target
      rwa [b.left_inv (hU hx), h.target_eq]
  · have h1 := h.isLineBy
    rwa [show (fun x => P (a x)) = fun x => P' (a.trans b x) from
      funext fun x => (hP _ (hx x)).symm] at h1
  · rw [h.turn_incoming i p hp]
    congr 2
    funext y
    rw [hP]
    rw [← h.incoming i (p.1, y) hp]
    exact hx _
  · rw [h.turn_outgoing k p hp]
    congr 2
    funext y
    rw [hP]
    rw [← h.outgoing k (p.1, y) hp]
    exact hx _

end Bordism.IsLined

/-! ### Existence -/

/-- The piece `c` of the cylinder over the slice `K` in an oriented four-manifold with the line `P`,
which does not depend on the time there. -/
structure IsLineMark (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (P : M → Matrix (Fin 2) (Fin 2) ℂ)
    (K : FloerSlice) (c : OpenPartialHomeomorph (ℝ × K.Space) M) : Prop where
  isPositive : K.frame.cylinder.IsPositive T c
  exists_isOfLine : ∃ L, K.bundle.IsOfLine L ∧ ∀ p ∈ c.source, P (c p) = L p.2

/-- The fibres over finitely many disjoint pieces of cylinders may be identified by means of the
line. -/
theorem IsLineField.exists_bundle [T2Space M] [SigmaCompactSpace M]
    (h : IsLineField (𝓘(ℝ, ℝ).prod (𝓡 3)) P) (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) {η : Type}
    [Finite η] {K : η → FloerSlice} {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M}
    (hc : ∀ k, IsLineMark T P (K k) (c k))
    (hd : Pairwise (onFun Disjoint fun k => (c k).target)) :
    ∃ (T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (F : QuaternionBundle T₁)
      (R : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), T₁.IsPositive T (.refl M) ∧ F.IsLineBy P R ∧
        ∀ k, (K k).bundle.cylinder.AgreesAlong F.toMetricBundle (c k) ∧
          ∀ t, (∀ y, (t, y) ∈ (c k).source) → ∀ y,
            R (c k (t, y)) = (K k).turn (fun y => P (c k (t, y))) y := by
  choose L hL hP using fun k => (hc k).exists_isOfLine
  obtain ⟨T₁, F, R, hT, hF, hR⟩ := h.exists_isLineBy T (fun k => (hc k).isPositive) hd
    (fun k => (FloerSlice.isLineBy_turn (hL k)).cylinder) fun k x hx => (hP k x hx).symm
  refine ⟨T₁, F, R, hT.symm, hF, fun k => ⟨?_, fun t ht y => ?_⟩⟩
  · have h1 := (hc k).isPositive.trans hT
    rw [OpenPartialHomeomorph.trans_refl] at h1
    exact (FloerSlice.isLineBy_turn (hL k)).cylinder.agreesAlong hF h1
      (fun x hx => (hP k x hx).symm) fun x hx => (hR k x hx).symm
  · rw [hR k _ (ht y), show (fun y => P (c k (t, y))) = L k from funext fun y => hP k _ (ht y)]

end FurtherProofs.InstantonKnot
