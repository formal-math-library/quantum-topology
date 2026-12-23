/-
States that are admissible at two nodes, and unitaries that spoil one node each.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.HalfSpaceNode
import Canon.Lemmas.HigherFusion.WalkerWang.VolumeAverage
import Canon.Lemmas.Quantum.Lattice.ProductState

/-!
# Spoiled states on the half space

For two first nodes far apart there is a state with value one on both vertex terms, and a
unitary at each node that brings the value of its term to zero.

## Main results

* `HigherFusion.WalkerWang.disjoint_nodeSites`: nodes far apart share no site.
* `HigherFusion.WalkerWang.exists_spoiled_states`: the state and the two unitaries.
* `HigherFusion.WalkerWang.exists_split_state`: a state that a vertex term splits.
-/

open Quantum.Lattice

namespace HigherFusion.WalkerWang

variable (S : HalfSpaceLattice) {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M)

omit [Fintype M] [DecidableEq M] in
/-- Nodes whose vertices differ by more than two along the first axis share no site. -/
theorem disjoint_nodeSites (x y : Node) (h : 2 < |x.1.1 - y.1.1|) :
    Disjoint (nodeSites S x) (nodeSites S y) := by
  refine Finset.disjoint_left.2 fun s hx hy => ?_
  obtain ⟨hx, -⟩ := sitePoint_nodeSites S x hx
  obtain ⟨hy, -⟩ := sitePoint_nodeSites S y hy
  rw [abs_le] at hx hy
  rw [lt_abs] at h
  omega

/-- The sites based in a finite set of points are finitely many. -/
theorem exists_sitesOver (P : Finset Point) : ∃ Λ : Finset Site, ∀ s, s ∈ Λ ↔ sitePoint s ∈ P := by
  refine ⟨(P ×ˢ Finset.univ).image (fun e => Sum.inl (Sum.inl e)) ∪
    (P.sigma fun _ => Finset.univ).image (fun e => Sum.inl (Sum.inr e)) ∪
    (P.sigma fun _ => Finset.univ).image Sum.inr, ?_⟩
  rintro ((⟨p, i⟩ | ⟨p, i⟩) | ⟨p, i⟩) <;> simp [sitePoint]

/-- No site has a space of dimension zero. -/
theorem one_le_localDim (s : Site) : 1 ≤ localDim T s := by
  have : Nonempty (SiteState T s) := by
    cases s with
    | inl e => exact ⟨T.one⟩
    | inr x => exact ⟨⟨T.one, T.one, T.one, T.unitL T.one⟩⟩
  exact Fintype.card_pos

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}

/-- The image of a unitary of a volume is unitary. -/
theorem apply_mem_unitary {X : Finset Site} {u : VolumeOp (localDim T) X}
    (hu : u ∈ unitary (VolumeOp (localDim T) X)) : ι X u ∈ unitary A :=
  ⟨by rw [← map_star, ← map_mul, hu.1, map_one], by rw [← map_star, ← map_mul, hu.2, map_one]⟩

/-- A unitary that commutes with a conjugated operator drops out of the conjugation. -/
theorem star_mul_mul_mul_of_commute {a b x : A} (hb : b ∈ unitary A)
    (h : Commute b (star a * x * a)) : star (a * b) * x * (a * b) = star a * x * a := by
  rw [star_mul, show star b * star a * x * (a * b) = star b * (star a * x * a * b) by
    simp only [mul_assoc], ← h.eq, ← mul_assoc, hb.1, one_mul]

variable [∀ a b c, Subsingleton (T.V a b c)] [Nontrivial (Σ a b c, T.V a b c)]

/-- A state with value one at the first nodes of two distant vertices, and unitaries of the two
nodes that each bring the value of the term at their node to zero. -/
theorem exists_spoiled_states (hι : IsQuasiLocalAlgebra (localDim T) ι) {p q : Point}
    (h : 2 < |p.1 - q.1|) :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧
      ∃ u ∈ unitary (VolumeOp (localDim T) (nodeSites S (firstNode p))),
      ∃ v ∈ unitary (VolumeOp (localDim T) (nodeSites S (firstNode q))),
        ω (ι _ (vertexTerm S T (firstNode p))) = 1 ∧
        ω (ι _ (vertexTerm S T (firstNode q))) = 1 ∧
        ω (ι _ (star u * vertexTerm S T (firstNode p) * u)) = 0 ∧
        ω (ι _ (star v * vertexTerm S T (firstNode q) * v)) = 0 := by
  set x := firstNode p
  set y := firstNode q
  have hd : Disjoint (nodeSites S x) (nodeSites S y) := disjoint_nodeSites S x y h
  set P := ι _ (vertexTerm S T x)
  set Q := ι _ (vertexTerm S T y)
  have hP : IsStarProjection P := (isStarProjection_vertexTerm S T x).map (ι _)
  have hQ : IsStarProjection Q := (isStarProjection_vertexTerm S T y).map (ι _)
  have hc : Commute P Q := hι.commute_apply hd _ _
  have hne : P * Q ≠ 0 := fun h0 => vertexTerm_ne_zero S T x <| hι.injective _ <| by
    rw [map_zero]
    exact IsQuasiLocalAlgebra.eq_zero_of_mul_apply_eq_zero (vertexTerm_ne_zero S T y)
      (fun b => hι.commute_apply hd _ b) h0
  obtain ⟨ω, hω, h1⟩ := exists_isState_apply_eq_one (hP.mul hQ hc) hne
  have hPv : ω P = 1 := by
    rw [← (hω.apply_compress (hP.mul hQ hc) h1 P).2, ← mul_assoc, hP.isIdempotentElem.eq, h1]
  have hQv : ω Q = 1 := by
    rw [← (hω.apply_compress (hP.mul hQ hc) h1 Q).1, mul_assoc, hQ.isIdempotentElem.eq, h1]
  obtain ⟨u, hu, hu0⟩ := exists_unitary_mul_vertexTerm_eq_zero S T p
  obtain ⟨v, hv, hv0⟩ := exists_unitary_mul_vertexTerm_eq_zero S T q
  refine ⟨ω, hω, u, hu, v, hv, hPv, hQv, ?_, ?_⟩
  · rw [← (hω.apply_compress hP hPv _).1, ← map_mul, hu0, map_zero, map_zero]
  · rw [← (hω.apply_compress hQ hQv _).1, ← map_mul, hv0, map_zero, map_zero]

/-- A state that is maximally mixed on a volume holding the first node of `p`: after the vertex
term there, every operator of the volume has a nonzero operator of the volume that sees the
state but annihilates what it leaves. -/
theorem exists_split_state (hι : IsQuasiLocalAlgebra (localDim T) ι) (p : Point) {Λ : Finset Site}
    (hsub : nodeSites S (firstNode p) ⊆ Λ) :
    ∃ ψ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ψ ∧ ψ (ι _ (vertexTerm S T (firstNode p))) ≠ 0 ∧
      ∀ Y ⊆ Λ, ∀ b : VolumeOp (localDim T) Y, ∃ z : VolumeOp (localDim T) Λ,
        ψ (ι Λ z) ≠ 0 ∧ ι Λ z * (ι Y b * ι _ (vertexTerm S T (firstNode p))) = 0 := by
  classical
  have : Nonempty (∀ s : Λ, Fin (localDim T s)) := ⟨fun s => ⟨0, one_le_localDim T s⟩⟩
  obtain ⟨φ, hφ, -⟩ := exists_spoiled_states S T hι (p := p) (q := (p.1 + 3, p.2)) (by simp)
  obtain ⟨ψ, hψ, htr⟩ := exists_isState_maximallyMixed ι Λ hφ
  have htr' : ∀ {z : VolumeOp (localDim T) Λ}, IsStarProjection z → z ≠ 0 → ψ (ι Λ z) ≠ 0 :=
    fun hz hne => by
      rw [htr]
      exact div_ne_zero (sum_opMatrix_ne_zero hz hne) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  set V := vertexTerm S T (firstNode p)
  have hinj : ∀ w, includeOp hsub w = 0 → w = 0 := fun w h0 => hι.injective _ <| by
    rw [map_zero, ← hι.apply_includeOp hsub, h0, map_zero]
  have ha : IsStarProjection (includeOp hsub V) := by
    rw [← includeHom_apply]
    exact (isStarProjection_vertexTerm S T _).map (includeHom hsub)
  refine ⟨ψ, hψ, ?_, fun Y hY b => ?_⟩
  · rw [← hι.apply_includeOp hsub]
    exact htr' ha fun h0 => vertexTerm_ne_zero S T _ (hinj _ h0)
  obtain ⟨u, hu, hu0⟩ := exists_unitary_mul_vertexTerm_eq_zero S T p
  obtain ⟨ξ, hξ⟩ : ∃ ξ, includeOp hsub (star u * V * u) ξ ≠ 0 := by
    by_contra h'
    push Not at h'
    refine vertexTerm_ne_zero S T (firstNode p) ?_
    calc V = u * star u * V * (u * star u) := by rw [hu.2, one_mul, mul_one]
      _ = u * (star u * V * u) * star u := by simp only [mul_assoc]
      _ = 0 := by rw [hinj _ (ContinuousLinearMap.ext h'), mul_zero, zero_mul]
  have hv : includeOp hsub V (includeOp hsub (star u * V * u) ξ) = 0 := by
    have h := congrArg (includeHom (d := localDim T) hsub) hu0
    rw [map_mul, map_zero, includeHom_apply, includeHom_apply] at h
    have h' := DFunLike.congr_fun h ξ
    rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, zero_apply] at h'
  obtain ⟨z, hz, hz0, hzc⟩ := exists_projection_mul_eq_zero
    (a := includeOp hY b * includeOp hsub V) hξ
    (by rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_zero])
  exact ⟨z, htr' hz hz0, by
    rw [← hι.apply_includeOp hY, ← hι.apply_includeOp hsub, ← map_mul, ← map_mul, hzc, map_zero]⟩

end HigherFusion.WalkerWang
