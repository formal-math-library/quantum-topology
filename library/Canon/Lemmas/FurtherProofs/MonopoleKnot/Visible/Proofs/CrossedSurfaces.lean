/-
The genus of a surface which two surfaces make in a crosswise gluing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.FibreType
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Lemmas.Surface.TypeEuler

/-!
# Surfaces in a crosswise gluing

A space which is cut along the middle of a collar and glued again keeps its Euler characteristic,
and so does each part of it which is a product along the collar.  So two surfaces which meet the
collars of a crosswise gluing in annuli make a surface of genus one less than the sum of theirs.

## Main results

* `InstantonKnot.IsReglued.eulerCharacteristic_eq`: regluing keeps the Euler characteristic.
* `InstantonKnot.IsReglued.genus_fibre`: the genus of the surface in a crosswise gluing.
-/

noncomputable section

open Set Function Topology AlgebraicTopology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP (IsCircleMap)

section Restrict

variable {S Y Z S' Y' Z' : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace S'] [TopologicalSpace Y'] [TopologicalSpace Z'] {i : S' → S} {j : Y' → Y}
  {k : Z' → Z} {u : S × ℝ → Y} {v : S × ℝ → Z} {u' : S' × ℝ → Y'}

/-- The collar of a part which is a product along the collar, and the maps of such parts. -/
private theorem isOpenEmbedding_and_continuousAt (h : IsOpenEmbedding u) (hi : IsEmbedding i)
    (hj : IsEmbedding j) (hk : IsEmbedding k) (hu : ∀ q, j (u' q) = u (i q.1, q.2))
    (hu' : ∀ y p, j y = u p → p.1 ∈ range i) {f : Y → Z} {f' : Y' → Z'}
    (hf : ∀ y ∉ range fun p => u (p, 0), ContinuousAt f y) (hf' : ∀ y, k (f' y) = f (j y)) :
    IsOpenEmbedding u' ∧ ∀ y ∉ range fun p => u' (p, 0), ContinuousAt f' y := by
  have h1 : IsEmbedding (j ∘ u') := (funext hu : j ∘ u' = u ∘ Prod.map i id) ▸
    h.isEmbedding.comp (hi.prodMap .id)
  refine ⟨⟨.of_comp (hj.continuous_iff.2 h1.continuous) hj.continuous h1, ?_⟩, fun y hy => ?_⟩
  · convert h.isOpen_range.preimage hj.continuous
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨_, (hu q).symm⟩) ?_
    rintro y ⟨⟨p, t⟩, hy⟩
    obtain ⟨p, rfl⟩ := hu' y _ hy.symm
    exact ⟨(p, t), hj.injective ((hu _).trans hy)⟩
  · rw [hk.continuousAt_iff, show k ∘ f' = f ∘ j from funext hf']
    refine (hf _ ?_).comp hj.continuous.continuousAt
    rintro ⟨p, hp⟩
    obtain ⟨p, rfl⟩ := hu' y _ hp.symm
    exact hy ⟨p, hj.injective ((hu (p, 0)).trans hp)⟩

/-- **Regluing a part.**  A part of a space which is a product along the collar is cut and glued
again too. -/
theorem IsReglued.exists_restrict {φ : S ≃ₜ S} {Ψ : Y ≃ Z} (h : IsReglued u v φ Ψ)
    (hi : IsEmbedding i) (hj : IsEmbedding j) (hk : IsEmbedding k) {φ' : S' ≃ₜ S'} {Ψ' : Y' ≃ Z'}
    (hu : ∀ q, j (u' q) = u (i q.1, q.2)) (hu' : ∀ y p, j y = u p → p.1 ∈ range i)
    (hφ : ∀ p, i (φ' p) = φ (i p)) (hΨ : ∀ y, k (Ψ' y) = Ψ (j y)) :
    ∃ v', IsReglued u' v' φ' Ψ' := by
  let v' (q : S' × ℝ) : Z' := Ψ' (u' (if q.2 ≤ 0 then q.1 else φ'.symm q.1, q.2))
  have hv (q) : k (v' q) = v (i q.1, q.2) := by
    obtain ⟨p, t⟩ := q
    obtain ht | ht := le_or_gt t 0
    · simp [v', hΨ, hu, ht, h.apply_of_nonpos]
    · simp [v', hΨ, hu, ht, ht.not_ge, h.apply_of_pos, ← hφ]
  have hv' (z) (p) (hp : k z = v p) : p.1 ∈ range i := by
    obtain ⟨y, rfl⟩ := Ψ'.surjective z
    obtain ⟨p, t⟩ := p
    obtain ht | ht := le_or_gt t 0
    · exact hu' y (p, t) (Ψ.injective (by rw [← hΨ, hp, h.apply_of_nonpos _ t ht]))
    · obtain ⟨p, rfl⟩ := φ.surjective p
      obtain ⟨p', rfl⟩ := hu' y (p, t) (Ψ.injective (by rw [← hΨ, hp, h.apply_of_pos _ t ht]))
      exact ⟨φ' p', hφ p'⟩
  obtain ⟨h1, h2⟩ := isOpenEmbedding_and_continuousAt h.isOpenEmbedding_source hi hj hk hu hu'
    h.continuousAt hΨ
  obtain ⟨h3, h4⟩ := isOpenEmbedding_and_continuousAt h.isOpenEmbedding_target hi hk hj hv hv'
    h.continuousAt_symm (f' := Ψ'.symm) fun z => by
      rw [Equiv.eq_symm_apply, ← hΨ, Equiv.apply_symm_apply]
  exact ⟨v', h1, h3, fun p t ht => by simp [v', ht], fun p t ht => by simp [v', ht.not_ge], h2, h4⟩

end Restrict

/-- The collar without its middle is two copies of the product of the surface and a half-line. -/
private theorem isHomologyFinite_sides {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {u : S × ℝ → Y} (hu : IsOpenEmbedding u) {N : ℕ} (hS : IsHomologyFinite S N) :
    IsHomologyFinite ↥((range fun p => u (p, 0))ᶜ ∩ range u) (N + 1) ∧
      eulerCharacteristic ↥((range fun p => u (p, 0))ᶜ ∩ range u) =
        eulerCharacteristic S + eulerCharacteristic S := by
  have h1 {T : Set ℝ} (hT : Convex ℝ T) (h0 : T.Nonempty) :
      IsHomologyFinite ↥(u '' (Prod.snd ⁻¹' T)) N ∧
        eulerCharacteristic ↥(u '' (Prod.snd ⁻¹' T)) = eulerCharacteristic S := by
    have := hT.contractibleSpace h0
    let e := (hu.isEmbedding.homeomorphImage (Prod.snd ⁻¹' T)).symm.trans
      (sndPreimageHomeomorph S T)
    obtain ⟨h2, h3⟩ := hS.prod_of_contractibleSpace (Y := T)
    exact ⟨h2.of_homeomorph e.symm, (eulerCharacteristic_eq_of_homeomorph e).trans h3⟩
  have h2 : (range fun p => u (p, 0))ᶜ ∩ range u =
      u '' (Prod.snd ⁻¹' Iio 0) ∪ u '' (Prod.snd ⁻¹' Ioi 0) := by
    rw [← image_union, ← preimage_union, Iio_union_Ioi]
    ext y
    constructor
    · rintro ⟨hy, ⟨p, t⟩, rfl⟩
      exact ⟨(p, t), fun h => hy ⟨p, by rw [← show t = 0 from h]⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨fun ⟨p, hp⟩ => hq (hu.injective hp ▸ rfl), q, rfl⟩
  have : IsEmpty ↥(u '' (Prod.snd ⁻¹' Iio 0) ∩ u '' (Prod.snd ⁻¹' Ioi 0)) := by
    rw [← image_inter hu.injective, ← preimage_inter, Iio_inter_Ioi, Ioo_self]
    simp
  obtain ⟨h3, h4⟩ := h1 (convex_Iio 0) ⟨-1, by simp⟩
  obtain ⟨h5, h6⟩ := h1 (convex_Ioi 0) ⟨1, by simp⟩
  rw [h2]
  obtain ⟨h7, h8⟩ := h3.union_of_isOpen (hu.isOpenMap _ (isOpen_Iio.preimage continuous_snd))
    (hu.isOpenMap _ (isOpen_Ioi.preimage continuous_snd)) h5
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le N))
  exact ⟨h7, by rw [h8, h4, h6, sub_eq_self, eulerCharacteristic_of_isEmpty]⟩

/-- The Euler characteristic of a space which is cut along the middle of a collar. -/
private theorem exists_isHomologyFinite_cut {S Y : Type} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Y] [T2Space Y] {u : S × ℝ → Y} (hu : IsOpenEmbedding u) {N : ℕ}
    (hS : IsHomologyFinite S N) :
    (∀ M, IsHomologyFinite Y M → ∃ M, IsHomologyFinite ↥(range fun p => u (p, 0))ᶜ M) ∧
      ∀ M, IsHomologyFinite ↥(range fun p => u (p, 0))ᶜ M →
        eulerCharacteristic Y =
          eulerCharacteristic ↥(range fun p => u (p, 0))ᶜ - eulerCharacteristic S := by
  have hm : IsClosed (range fun p => u (p, 0)) :=
    (isCompact_range (hu.continuous.comp (by fun_prop))).isClosed
  have hcov : interior (range fun p => u (p, 0))ᶜ ∪ interior (range u) = univ := by
    rw [hm.isOpen_compl.interior_eq, hu.isOpen_range.interior_eq]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ range u
    · exact .inr hy
    · exact .inl fun ⟨p, hp⟩ => hy ⟨_, hp⟩
  obtain ⟨h1, h2⟩ := isHomologyFinite_sides hu hS
  refine ⟨fun M hM => ⟨_, (hM.mono (le_max_left M (N + 1))).left_of_cover hcov
    (h1.mono (le_max_right M (N + 1)))⟩, fun M hM => ?_⟩
  obtain ⟨h3, h4⟩ := hS.prod_of_contractibleSpace (Y := ℝ)
  have e := hu.isEmbedding.toHomeomorph
  rw [((hM.mono (le_max_left M (N + 1))).of_cover _ _ hcov
    ((h3.of_homeomorph e).mono ((Nat.le_succ N).trans (le_max_right M _)))
    (h1.mono (le_max_right M _))).2, h2, ← eulerCharacteristic_eq_of_homeomorph e, h4]
  ring

/-- **Regluing keeps the Euler characteristic.** -/
theorem IsReglued.eulerCharacteristic_eq {S Y Z : Type} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {u : S × ℝ → Y}
    {v : S × ℝ → Z} {φ : S ≃ₜ S} {Ψ : Y ≃ Z} (h : IsReglued u v φ Ψ) {N M : ℕ}
    (hS : IsHomologyFinite S N) (hY : IsHomologyFinite Y M) :
    eulerCharacteristic Z = eulerCharacteristic Y := by
  let e : ↥(range fun p => u (p, 0))ᶜ ≃ₜ ↥(range fun p => v (p, 0))ᶜ :=
    { Ψ.subtypeEquiv fun y => (h.apply_mem_iff y).not.symm with
      continuous_toFun := continuous_iff_continuousAt.2 fun y =>
        IsEmbedding.subtypeVal.continuousAt_iff.2
          ((h.continuousAt y y.2).comp continuousAt_subtype_val)
      continuous_invFun := continuous_iff_continuousAt.2 fun z =>
        IsEmbedding.subtypeVal.continuousAt_iff.2
          ((h.continuousAt_symm z z.2).comp continuousAt_subtype_val) }
  obtain ⟨h1, h2⟩ := exists_isHomologyFinite_cut h.isOpenEmbedding_source hS
  obtain ⟨K, hK⟩ := h1 M hY
  rw [h2 K hK, (exists_isHomologyFinite_cut h.isOpenEmbedding_target hS).2 K (hK.of_homeomorph e),
    eulerCharacteristic_eq_of_homeomorph e]

/-- **The genus of a surface in a crosswise gluing.**  Two surfaces which meet the collars in the
same annulus make a surface, whose genus is one less than the sum of theirs. -/
theorem IsReglued.genus_fibre {S Y₁ Y₂ Z : Type} [TopologicalSpace S] [TopologicalSpace Y₁]
    [T2Space Y₁] [TopologicalSpace Y₂] [T2Space Y₂] [TopologicalSpace Z] [T2Space Z]
    {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z} {Ψ : Y₁ ⊕ Y₂ ≃ Z}
    (X : IsReglued
      (fun q : (S ⊕ S) × ℝ => Sum.map (fun p => u₁ (p, q.2)) (fun p => u₂ (p, q.2)) q.1)
      (fun q => Sum.elim (fun p => v₁ (p, q.2)) (fun p => v₂ (p, q.2)) q.1)
      (Homeomorph.sumComm S S) Ψ) {A : Set Y₁} {B : Set Y₂} {c : Circle → S} (hc : IsEmbedding c)
    (h₁ : ∀ p, u₁ p ∈ A ↔ p.1 ∈ range c) (h₂ : ∀ p, u₂ p ∈ B ↔ p.1 ∈ range c) {a b n : ℕ}
    (hA : Surface.IsOfType A a 0 0) (hB : Surface.IsOfType B b 0 0)
    (hn : Surface.IsOfType {z | Sum.elim (· ∈ A) (· ∈ B) (Ψ.symm z)} n 0 0) : n + 1 = a + b := by
  have hu₁ : IsOpenEmbedding u₁ := .of_comp _ .inl
    (X.isOpenEmbedding_source.comp (IsOpenEmbedding.inl.prodMap .id))
  have : T2Space S := (hu₁.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).t2Space
  have := hA.compactSpace
  have := hB.compactSpace
  let e : A ⊕ B ≃ {z | Sum.elim (· ∈ A) (· ∈ B) (Ψ.symm z)} :=
    (Equiv.subtypeSum (p := Sum.elim (· ∈ A) (· ∈ B))).symm.trans (Ψ.subtypeEquiv fun y => by simp)
  obtain ⟨v, hv⟩ := X.exists_restrict (i := Sum.map c c)
    (j := (Sum.map Subtype.val Subtype.val : A ⊕ B → Y₁ ⊕ Y₂))
    (u' := fun q : (Circle ⊕ Circle) × ℝ => Sum.map (fun p => ⟨u₁ (c p, q.2), (h₁ _).2 ⟨p, rfl⟩⟩)
      (fun p => ⟨u₂ (c p, q.2), (h₂ _).2 ⟨p, rfl⟩⟩) q.1)
    (φ' := Homeomorph.sumComm Circle Circle)
    (Ψ' := e)
    ((hc.continuous.sumMap hc.continuous).isClosedEmbedding
      (hc.injective.sumMap hc.injective)).isEmbedding
    ((continuous_subtype_val.sumMap continuous_subtype_val).isClosedEmbedding
      (Subtype.val_injective.sumMap Subtype.val_injective)).isEmbedding
    .subtypeVal (by rintro ⟨p | p, t⟩ <;> rfl) (by
      rintro (y | y) ⟨p | p, t⟩ h
      · have h' : (y : Y₁) = u₁ (p, t) := Sum.inl_injective h
        exact ((h₁ (p, t)).1 (h' ▸ y.2)).imp' .inl fun _ => congrArg _
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl h).elim
      · have h' : (y : Y₂) = u₂ (p, t) := Sum.inr_injective h
        exact ((h₂ (p, t)).1 (h' ▸ y.2)).imp' .inr fun _ => congrArg _)
    (by rintro (p | p) <;> rfl) (by rintro (y | y) <;> rfl)
  obtain ⟨⟨_, fA⟩, eA⟩ := hA.eulerCharacteristic_eq_of_compact
  obtain ⟨⟨_, fB⟩, eB⟩ := hB.eulerCharacteristic_eq_of_compact
  have fC := (isHomologyFinite_sphere 1).of_homeomorph Circle.homeomorphEuclideanSphere.symm
  have h := hv.eulerCharacteristic_eq (fC.sum fC).1
    ((fA.mono (le_max_left _ _)).sum (fB.mono (le_max_right _ _))).1
  rw [((fA.mono (le_max_left _ _)).sum (fB.mono (le_max_right _ _))).2, eA, eB,
    hn.eulerCharacteristic_eq_of_compact.2] at h
  push_cast at h
  omega

end FurtherProofs.InstantonKnot
