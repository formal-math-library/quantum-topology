/-
Closed sets of a surface that diffeomorphisms carry close to a part of them.
-/
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems

/-!
# Sets that shrink

A set on a surface shrinks to a part of it when diffeomorphisms that move only points near the set
carry it into every neighbourhood of the part.  Systems of circles that miss a set which shrinks to
a point are joined by isotopies and handleslides off the set as soon as they are joined off the
point, and the set does not disconnect what is near it.

## Main definitions

* `FurtherProofs.ContactClass.ShrinksTo K L`: the set `K` shrinks to `L`.

## Main results

* `FurtherProofs.ContactClass.ShrinksTo.systemsJoined`: systems off the set.
* `FurtherProofs.ContactClass.ShrinksTo.isPreconnected_sdiff`: the complement of the set.
-/

open Set Function Topology Relation FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {K L N : Set S}

/-- The set `K` *shrinks* to `L`: diffeomorphisms that move only points of a given neighbourhood of
`K` carry it into a given neighbourhood of `L`. -/
def ShrinksTo (K L : Set S) : Prop :=
  ∀ V, IsOpen V → K ⊆ V → ∀ U, IsOpen U → L ⊆ U →
    ∃ φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, (∀ x ∉ V, φ x = x) ∧ φ '' K ⊆ U

/-- A set that shrinks to a part which shrinks further shrinks further. -/
theorem ShrinksTo.trans (h : ShrinksTo K L) (h' : ShrinksTo L N) (hL : L ⊆ K) : ShrinksTo K N := by
  intro V hV hK U hU hN
  obtain ⟨φ, hφ, hφL⟩ := h' V hV (hL.trans hK) U hU hN
  obtain ⟨ψ, hψ, hψK⟩ := h V hV hK (φ ⁻¹' U) (hU.preimage φ.continuous) (image_subset_iff.1 hφL)
  refine ⟨ψ.trans φ, fun x hx => ?_, ?_⟩
  · rw [Diffeomorph.coe_trans, comp_apply, hψ x hx, hφ x hx]
  · rw [Diffeomorph.coe_trans, image_comp]
    exact image_subset_iff.2 hψK

section Systems

variable [T2Space S] {n : ℕ} {γ γ' : Fin n → Circle → S}

/-- A system off a set is one off a neighbourhood of it. -/
theorem exists_isOpen_isSystem (h : IsSystem K γ) : ∃ U, IsOpen U ∧ K ⊆ U ∧ IsSystem U γ := by
  have hc : IsClosed (⋃ i, range (γ i)) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (h.isSmoothEmbedding i).isEmbedding.continuous).isClosed
  refine ⟨_, hc.isOpen_compl, fun x hx hm => ?_, h.isSmoothEmbedding, h.disjoint, fun i =>
    disjoint_compl_right.mono_left (subset_iUnion (fun i => range (γ i)) i), h.isPreconnected_compl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  exact disjoint_left.1 (h.disjoint_avoid i) hi hx

/-- A handleslide off a set is one off a neighbourhood of it. -/
theorem exists_isOpen_isSmoothHandleslide (h : IsSmoothHandleslide K γ γ') :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ IsSmoothHandleslide U γ γ' := by
  obtain ⟨σ, i, j, hij, hl, W, P, hW, hsub, hinj, hP, hd, hK, hP', hb⟩ := h
  have hc : IsClosed (P '' Manifold3.discWithHoles 2) := ((Manifold3.isCompact_discWithHoles
    2).image_of_continuousOn (hP.continuousOn.mono hsub)).isClosed
  exact ⟨_, hc.isOpen_compl, fun x hx hm => disjoint_left.1 hK hm hx, σ, i, j, hij, hl, W, P, hW,
    hsub, hinj, hP, hd, disjoint_compl_right, hP', hb⟩

/-- Systems joined off a set are joined off a neighbourhood of it. -/
theorem exists_isOpen_systemsJoined (h : SystemsJoined K γ γ') :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ SystemsJoined U γ γ' := by
  induction h with
  | refl => exact ⟨univ, isOpen_univ, subset_univ K, .refl _ _⟩
  | @tail β δ _ hs ih =>
    obtain ⟨U, hU, hKU, hj⟩ := ih
    obtain ⟨h₁, h₂, h₃⟩ := hs
    obtain ⟨U₁, hU₁, hK₁, h₁⟩ := exists_isOpen_isSystem h₁
    obtain ⟨U₂, hU₂, hK₂, h₂⟩ := exists_isOpen_isSystem h₂
    obtain ⟨U₃, hU₃, hK₃, h₃⟩ : ∃ U, IsOpen U ∧ K ⊆ U ∧
        (IsSmoothCircleIsotopy U β δ ∨ IsSmoothHandleslide U β δ) := by
      rcases h₃ with h | h
      · exact (Isotopy.exists_isOpen_isotopy h).imp fun U h => ⟨h.1, h.2.1, .inl h.2.2⟩
      · exact (exists_isOpen_isSmoothHandleslide h).imp fun U h => ⟨h.1, h.2.1, .inr h.2.2⟩
    have hs : IsSystemStep (U₁ ∩ U₂ ∩ U₃) β δ := by
      refine ⟨h₁.mono (inter_subset_left.trans inter_subset_left),
        h₂.mono (inter_subset_left.trans inter_subset_right), h₃.imp ?_ ?_⟩
      · exact fun h => Isotopy.isSmoothCircleIsotopy_mono h inter_subset_right
      · rintro ⟨σ, i, j, hij, hσ, W, Q, hW, hQW, hQi, hQc, hQd, hQa, hQ⟩
        exact ⟨σ, i, j, hij, hσ, W, Q, hW, hQW, hQi, hQc, hQd, hQa.mono_right inter_subset_right,
          hQ⟩
    exact ⟨U ∩ (U₁ ∩ U₂ ∩ U₃), hU.inter ((hU₁.inter hU₂).inter hU₃),
      subset_inter hKU (subset_inter (subset_inter hK₁ hK₂) hK₃),
      (hj.mono inter_subset_left).tail (hs.mono inter_subset_right)⟩

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] {w : S}

/-- **Systems off a set that shrinks** are joined off it when they are joined off the set to which
it shrinks. -/
theorem ShrinksTo.systemsJoined (h : ShrinksTo K L) (hγ : IsSystem K γ) (hγ' : IsSystem K γ')
    (hj : SystemsJoined L γ γ') : SystemsJoined K γ γ' := by
  obtain ⟨U, hU, hLU, hj⟩ := exists_isOpen_systemsJoined hj
  obtain ⟨V, hV, hKV, hγ⟩ := exists_isOpen_isSystem hγ
  obtain ⟨V', hV', hKV', hγ'⟩ := exists_isOpen_isSystem hγ'
  obtain ⟨φ, hφ, hφK⟩ := h (V ∩ V') (hV.inter hV') (subset_inter hKV hKV') U hU hLU
  have hfix : ∀ x ∉ V ∩ V', φ.symm x = x := fun x hx =>
    φ.toEquiv.symm_apply_eq.2 (hφ x hx).symm
  have hj' := hj.map φ.symm
  rw [show (fun i => φ.symm ∘ γ i) = γ from funext₂ fun i u => hfix _ fun h =>
      disjoint_left.1 (hγ.disjoint_avoid i) (mem_range_self u) h.1,
    show (fun i => φ.symm ∘ γ' i) = γ' from funext₂ fun i u => hfix _ fun h =>
      disjoint_left.1 (hγ'.disjoint_avoid i) (mem_range_self u) h.2] at hj'
  exact hj'.mono fun x hx => ⟨φ x, hφK (mem_image_of_mem φ hx), φ.symm_apply_apply x⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- **A set that shrinks to one of its points** does not disconnect an open set about it. -/
theorem ShrinksTo.isPreconnected_sdiff (h : ShrinksTo K {w}) (hw : w ∈ K) {O : Set S}
    (hO : IsOpen O) (hOc : IsPreconnected O) (hK : K ⊆ O) : IsPreconnected (O \ K) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hne : ∀ z ∈ O \ K, z ∈ O \ {w} := fun z hz => ⟨hz.1, fun h => hz.2 (h ▸ hw)⟩
  have hpath : IsPathConnected (O \ {w}) :=
    (hO.sdiff isClosed_singleton).isConnected_iff_isPathConnected.1 ⟨⟨x, hne x hx⟩,
      Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank hO hOc
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton w)⟩
  obtain ⟨p, hp⟩ := hpath.joinedIn x (hne x hx) y (hne y hy)
  obtain ⟨φ, hφ, hφK⟩ := h (O \ {x, y}) (hO.sdiff (toFinite _).isClosed) (fun z hz =>
    ⟨hK hz, by rintro (rfl | rfl); exacts [hx.2 hz, hy.2 hz]⟩) (range p)ᶜ
      (isCompact_range p.continuous).isClosed.isOpen_compl
      (singleton_subset_iff.2 fun ⟨t, ht⟩ => (hp t).2 ht)
  have hfix : ∀ z ∉ O \ {x, y}, φ.symm z = z := fun z hz =>
    φ.toEquiv.symm_apply_eq.2 (hφ z hz).symm
  refine ⟨φ.symm '' range p, ?_, ⟨x, ⟨0, p.source⟩, hfix x fun h => h.2 (by simp)⟩,
    ⟨y, ⟨1, p.target⟩, hfix y fun h => h.2 (by simp)⟩,
    (isPreconnected_range p.continuous).image _ φ.symm.continuous.continuousOn⟩
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  refine ⟨by_contra fun hm => ?_, fun hm => ?_⟩
  · have h1 := hφ _ fun h => hm h.1
    rw [φ.apply_symm_apply] at h1
    exact hm (h1 ▸ (hp t).1)
  · exact hφK ⟨_, hm, φ.apply_symm_apply _⟩ (mem_range_self t)

end Systems

end FurtherProofs.ContactClass
