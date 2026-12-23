/-
Quotients by a free involution.
-/
import Canon.Lemmas.Manifold.QuotientManifold

/-!
# Quotients by a free involution

Let `τ` be a continuous involution without fixed points of a Hausdorff space `C`.  The quotient of
`C` in which every point is identified with its image is Hausdorff, and the quotient map is a local
homeomorphism.  If `C` is a smooth manifold and `τ` is smooth, the quotient is a smooth manifold and
the quotient map is a local diffeomorphism.

## Main results

* `Published2.InvolutionQuotient.mk_eq_mk_iff`: two points have the same class exactly when they are
  equal or exchanged by `τ`.
* `Published2.InvolutionQuotient.isOpenQuotientMap_mk`,
  `Published2.InvolutionQuotient.isLocalHomeomorph_mk`, `Published2.InvolutionQuotient.t2Space`.
* `Published2.InvolutionQuotient.isManifold`, `Published2.InvolutionQuotient.isLocalDiffeomorph_mk`.
-/

open Function Set Topology
open scoped Manifold ContDiff

namespace Published2.InvolutionQuotient

variable {C : Type*} {τ : C → C}

/-- Two points have the same class exactly when they are equal or exchanged by the involution. -/
theorem mk_eq_mk_iff (hτ : Involutive τ) {a b : C} :
    Quot.mk (fun p q => q = τ p) a = Quot.mk (fun p q => q = τ p) b ↔ b = a ∨ b = τ a := by
  constructor
  · intro h
    have hlift : ∀ p q : C, q = τ p → (p = a ∨ p = τ a) = (q = a ∨ q = τ a) := by
      rintro p _ rfl
      rw [hτ.eq_iff, hτ.injective.eq_iff, or_comm]
    exact (congrArg (Quot.lift (fun c => c = a ∨ c = τ a) hlift) h).mp (Or.inl rfl)
  · rintro (rfl | rfl)
    · rfl
    · exact Quot.sound rfl

variable [TopologicalSpace C]

/-- The quotient map is open. -/
theorem isOpenQuotientMap_mk (hτ : Involutive τ) (hc : Continuous τ) :
    IsOpenQuotientMap (Quot.mk fun p q => q = τ p) := by
  refine ⟨Quot.mk_surjective, continuous_quot_mk, fun U hU => ?_⟩
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  have h : Quot.mk (fun p q => q = τ p) ⁻¹' (Quot.mk (fun p q => q = τ p) '' U) =
      U ∪ τ ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases (mk_eq_mk_iff hτ).1 hxy with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr (by rwa [mem_preimage, hτ y])
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨τ x, hx, (mk_eq_mk_iff hτ).2 (Or.inr (hτ x).symm)⟩
  rw [h]
  exact hU.union (hU.preimage hc)

variable [T2Space C]

/-- The quotient by a continuous involution is Hausdorff. -/
theorem t2Space (hτ : Involutive τ) (hc : Continuous τ) :
    T2Space (Quot fun p q => q = τ p) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk hτ hc)]
  have h : {q : C × C | Quot.mk (fun p q => q = τ p) q.1 = Quot.mk (fun p q => q = τ p) q.2} =
      {q | q.2 = q.1} ∪ {q | q.2 = τ q.1} := by
    ext q
    exact mk_eq_mk_iff hτ
  rw [h]
  exact (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd (hc.comp continuous_fst))

/-- The quotient map of a free involution is a local homeomorphism. -/
theorem isLocalHomeomorph_mk (hτ : Involutive τ) (hc : Continuous τ) (hf : ∀ x, τ x ≠ x) :
    IsLocalHomeomorph (Quot.mk fun p q => q = τ p) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation (hf x).symm
  have hW : IsOpen (U ∩ τ ⁻¹' V) := hU.inter (hV.preimage hc)
  refine ⟨U ∩ τ ⁻¹' V, hW.mem_nhds ⟨hxU, hxV⟩, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp continuous_subtype_val) ?_
    ((isOpenQuotientMap_mk hτ hc).isOpenMap.comp hW.isOpenMap_subtype_val)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  rcases (mk_eq_mk_iff hτ).1 hab with rfl | rfl
  · rfl
  · exact (Set.disjoint_left.1 hUV hb.1 ha.2).elim

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : WithTop ℕ∞} [ChartedSpace H C] [IsManifold I n C]

omit [T2Space C] [IsManifold I n C] in
private theorem exists_deck (hτ : Involutive τ) (hs : ContMDiff I I n τ) (x y : C)
    (h : Quot.mk (fun p q => q = τ p) x = Quot.mk (fun p q => q = τ p) y) :
    ∃ φ : C → C, ContMDiffAt I I n φ x ∧ φ x = y ∧
      ∀ᶠ z in 𝓝 x, Quot.mk (fun p q => q = τ p) (φ z) = Quot.mk (fun p q => q = τ p) z := by
  rcases (mk_eq_mk_iff hτ).1 h with rfl | rfl
  · exact ⟨id, contMDiffAt_id, rfl, Filter.Eventually.of_forall fun _ => rfl⟩
  · exact ⟨τ, hs x, rfl, Filter.Eventually.of_forall fun z =>
      (mk_eq_mk_iff hτ).2 (Or.inr (hτ z).symm)⟩

/-- The quotient of a smooth manifold by a free smooth involution is a smooth manifold. -/
theorem isManifold (hτ : Involutive τ) (hs : ContMDiff I I n τ) (hf : ∀ x, τ x ≠ x) :
    @IsManifold 𝕜 _ E _ _ H _ I n (Quot fun p q => q = τ p) _
      ((isLocalHomeomorph_mk hτ hs.continuous hf).chartedSpace Quot.mk_surjective) :=
  (isLocalHomeomorph_mk hτ hs.continuous hf).isManifold_chartedSpaceOfRightInverse _
    (exists_deck hτ hs)

/-- The quotient map of a free smooth involution is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk (hτ : Involutive τ) (hs : ContMDiff I I n τ) (hf : ∀ x, τ x ≠ x) :
    @IsLocalDiffeomorph 𝕜 _ E _ _ E _ _ H _ H _ I I C _ _ (Quot fun p q => q = τ p) _
      ((isLocalHomeomorph_mk hτ hs.continuous hf).chartedSpace Quot.mk_surjective) n
      (Quot.mk fun p q => q = τ p) :=
  let _ : ChartedSpace H (Quot fun p q => q = τ p) :=
    (isLocalHomeomorph_mk hτ hs.continuous hf).chartedSpace Quot.mk_surjective
  (isLocalHomeomorph_mk hτ hs.continuous hf).isLocalDiffeomorph_of_chartedSpaceOfRightInverse _ rfl
    (exists_deck hτ hs)

end Manifold

end Published2.InvolutionQuotient
