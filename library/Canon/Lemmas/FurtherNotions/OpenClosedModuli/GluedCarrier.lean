/-
The surface glued from two others along the outer parts of their collars.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Neck
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Finiteness
import Canon.Lemmas.StatementNotions.OpenModuli.OpenGluingExists

/-!
# The surface glued from two others

At a fixed parameter, the last outgoing parts of the collars of a surface and the first incoming
ones of another one are glued by a homothety.  The result is a Hausdorff surface.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_gluing`
-/

open Set Filter Topology Function Manifold TopologicalSpace StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

section Manifolds

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} {M N : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I n M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I n N]

/-- Two manifolds can be glued along open pieces of both, which may have different shapes. -/
theorem exists_openGluing [T2Space M] [T2Space N] {κ : Type*} {P : κ → Type*}
    [∀ k, TopologicalSpace (P k)] [∀ k, ChartedSpace H (P k)] {a : ∀ k, P k → M} {b : ∀ k, P k → N}
    (ha : ∀ k, IsLocalDiffeomorph I I n (a k)) (hb : ∀ k, IsLocalDiffeomorph I I n (b k))
    (hai : Injective fun q : Σ k, P k => a q.1 q.2) (hbi : Injective fun q : Σ k, P k => b q.1 q.2)
    (hsep : ∀ x y, (∀ k p, a k p ≠ x) → (∀ k p, b k p ≠ y) → ∃ (A : Set M) (B : Set N),
      IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧ ∀ k p, a k p ∈ A → b k p ∉ B) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace H W) (_ : IsManifold I n W)
      (_ : T2Space W) (f : M → W) (g : N → W), IsLocalDiffeomorph I I n f ∧ Injective f ∧
        IsLocalDiffeomorph I I n g ∧ Injective g ∧ (∀ w, w ∈ range f ∨ w ∈ range g) ∧
        ∀ x y, f x = g y ↔ ∃ k p, a k p = x ∧ b k p = y := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨N, _, _, ‹_›, ‹_›, isEmptyElim, id, fun x => isEmptyElim x, fun x => isEmptyElim x,
      (Diffeomorph.refl I N n).isLocalDiffeomorph, injective_id, fun w => .inr ⟨w, rfl⟩,
      fun x => isEmptyElim x⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨M, _, _, ‹_›, ‹_›, id, isEmptyElim, (Diffeomorph.refl I M n).isLocalDiffeomorph,
      injective_id, fun x => isEmptyElim x, fun x => isEmptyElim x, fun w => .inl ⟨w, rfl⟩,
      fun _ y => isEmptyElim y⟩
  classical
  let σ : M → N := fun x => if h : ∃ q : Σ k, P k, a q.1 q.2 = x then b h.choose.1 h.choose.2 else
    Classical.arbitrary N
  have hσ : ∀ k p, σ (a k p) = b k p := fun k p => by
    have h : ∃ q : Σ k, P k, a q.1 q.2 = a k p := ⟨⟨k, p⟩, rfl⟩
    have h' : h.choose = ⟨k, p⟩ := hai h.choose_spec
    show dite _ _ _ = _
    rw [dif_pos h, h']
  let U : Opens M := ⟨⋃ k, range (a k), isOpen_iUnion fun k => (ha k).isOpenMap.isOpen_range⟩
  have hU : ∀ x, x ∈ U ↔ ∃ k p, a k p = x := fun x => mem_iUnion
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt (I := I) (n := n) U σ
    (fun x hx y hy e => by
      obtain ⟨k, p, rfl⟩ := (hU x).1 hx
      obtain ⟨k', p', rfl⟩ := (hU y).1 hy
      rw [hσ, hσ] at e
      exact congrArg (fun q : Σ k, P k => a q.1 q.2) (hbi (a₁ := ⟨k, p⟩) (a₂ := ⟨k', p'⟩) e))
    fun x hx => by
      obtain ⟨k, p, rfl⟩ := (hU x).1 hx
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (ha k p) (hb k p) (.of_forall (hσ k))
  have hT2 : T2Space D.Space := by
    refine D.t2Space fun x y hx hy => ?_
    rw [hDU, hU] at hx
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := hsep x y (fun k p e => hx ⟨k, p, e⟩) fun k p e =>
      hy (hDV.ge ⟨a k p, (hU _).2 ⟨k, p, rfl⟩, (hσ k p).trans e⟩)
    refine ⟨A, B, hA, hB, hxA, hyB, fun x' hx' hxU => ?_⟩
    rw [hDU, hU] at hxU
    obtain ⟨k, p, rfl⟩ := hxU
    rw [hDσ, hσ]
    exact hAB k p hx'
  refine ⟨D.Space, _, _, OpenGluing.isManifold hD, hT2, D.inl, D.inr,
    OpenGluing.isLocalDiffeomorphAt_inl hD, D.inl_injective, OpenGluing.isLocalDiffeomorphAt_inr hD,
    D.inr_injective, fun w => ?_, fun x y => ?_⟩
  · obtain ⟨x | y, rfl⟩ := D.surjective_proj w
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, rfl⟩
  · rw [D.inl_eq_inr_iff, hDU, hDσ, hU]
    exact ⟨fun ⟨⟨k, p, e⟩, h⟩ => ⟨k, p, e, by rw [← hσ, e, h]⟩,
      fun ⟨k, p, e, h⟩ => ⟨⟨k, p, e⟩, by rw [← e, hσ, h]⟩⟩

end Manifolds

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- Points of two surfaces that are not glued along the outer parts of their collars have
neighbourhoods that are not. -/
theorem exists_separation (X : OpenClosedFamily α β n) (Y : OpenClosedFamily β γ n)
    (b : ExtendedSimplex n) {x : X.carrier}
    (hx : ∀ k z, 4 < collarRadius k z.1 → X.outgoing k b z ≠ x) (y : Y.carrier) :
    ∃ (A : Set X.carrier) (B : Set Y.carrier), IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
      ∀ k z w, collarRadius k z.1 = 4 * collarRadius k w.1 → X.outgoing k b z ∈ A →
        Y.incoming k b w ∉ B := by
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨K', hK', hyK'⟩ := exists_compact_mem_nhds y
  have h1 : ∀ k, ∃ s < 8, ∀ z, s < collarRadius k z.1 → X.outgoing k b z ∉ K := fun k => by
    obtain ⟨T, hT, hTK⟩ := (X.tendsto_outgoing k b).eventually hK.compl_mem_cocompact
    obtain ⟨s, hs, hsT⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hT
    exact ⟨s, hs, fun z hz => hTK (hsT ⟨hz, z.2.2⟩)⟩
  have h2 : ∀ k, ∃ r > 1, ∀ w, collarRadius k w.1 < r → Y.incoming k b w ∉ K' := fun k => by
    obtain ⟨T, hT, hTK⟩ := (Y.tendsto_incoming k b).eventually hK'.compl_mem_cocompact
    obtain ⟨r, hr, hrT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT
    exact ⟨r, hr, fun w hw => hTK (hrT ⟨w.2.1, hw⟩)⟩
  choose s hs hsK using h1
  choose r hr hrK using h2
  let C : Fin β.numClosed ⊕ Fin β.numOpen → Set X.carrier := fun k =>
    X.outgoing k b '' {z | 4 * r k ≤ collarRadius k z.1 ∧ collarRadius k z.1 ≤ s k}
  have hC : ∀ k, IsClosed (C k) := fun k =>
    ((isCompact_collarRadius_mem_Icc k (by linarith [hr k]) (hs k)).image
      ((X.isCollar_outgoing k).1.isOpenEmbedding b).continuous).isClosed
  refine ⟨interior K ∩ ⋂ k, (C k)ᶜ, interior K', isOpen_interior.inter
    (isOpen_iInter_of_finite fun k => (hC k).isOpen_compl), isOpen_interior,
    ⟨mem_interior_iff_mem_nhds.2 hxK, mem_iInter.2 fun k => ?_⟩, mem_interior_iff_mem_nhds.2 hyK',
    fun k z w hzw hz hw => ?_⟩
  · rintro ⟨z, hz, e⟩
    exact hx k z (by linarith [hr k, hz.1]) e
  · refine mem_iInter.1 hz.2 k ⟨z, ⟨?_, ?_⟩, rfl⟩
    · rw [hzw]
      linarith [not_lt.1 fun h => hrK k w h (interior_subset hw)]
    · exact not_lt.1 fun h => hsK k z h (interior_subset hz.1)

/-- The radius of a point of a collar that is moved away from the centre. -/
theorem collarRadius_eq_four_mul {c o : ℕ} {k : Fin c ⊕ Fin o} {z w : collar k}
    (h : z.1.1 - collarCentre k = (4 : ℝ) • (w.1.1 - collarCentre k)) :
    collarRadius k z.1 = 4 * collarRadius k w.1 := by
  rw [collarRadius_eq, collarRadius_eq, h, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Two surfaces can be glued along the outer parts of their collars. -/
theorem exists_gluing (X : OpenClosedFamily α β n) (Y : OpenClosedFamily β γ n)
    (b : ExtendedSimplex n) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 2) W)
      (_ : IsManifold (𝓡∂ 2) ∞ W) (_ : T2Space W) (f : X.carrier → W) (g : Y.carrier → W),
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f ∧ Injective f ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g ∧
      Injective g ∧ (∀ w, w ∈ range f ∨ w ∈ range g) ∧ ∀ x y, f x = g y ↔
        ∃ k, ∃ z w : collar k, z.1.1 - collarCentre k = (4 : ℝ) • (w.1.1 - collarCentre k) ∧
          X.outgoing k b z = x ∧ Y.incoming k b w = y := by
  choose p q hp hpi hq hqi _ _ _ hpq using
    fun k : Fin β.numClosed ⊕ Fin β.numOpen => exists_neck k
  let P : ∀ k : Fin β.numClosed ⊕ Fin β.numOpen, Opens (collar k) := fun k =>
    ⟨p k ⁻¹' range (q k), (hq k).isOpenMap.isOpen_range.preimage (hp k).contMDiff.continuous⟩
  choose t ht using fun (k) (z : P k) => z.2
  have hpP : ∀ k, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun z : P k => p k z := fun k z =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val (P k) z) (hp k _)
  have htl : ∀ k, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (t k) := fun k z =>
    isLocalDiffeomorphAt_of_comp_left (hqi k) (hq k _) (by
      rw [show q k ∘ t k = fun z : P k => p k z from funext (ht k)]
      exact hpP k z)
  have ht4 : ∀ k z, z.1.1.1 - collarCentre k = (4 : ℝ) • ((t k z).1.1 - collarCentre k) :=
    fun k z => (hpq k _ _).1 (ht k z).symm
  have hP : ∀ k, ∀ z : collar k, 4 < collarRadius k z.1 → z ∈ P k := fun k z hz => by
    have hz8 : collarRadius k z.1 < 8 := z.2.2
    rw [collarRadius_eq] at hz hz8
    have hn : ‖(1 / 4 : ℝ) • (z.1.1 - collarCentre k)‖ = 1 / 4 * ‖z.1.1 - collarCentre k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h0 : 0 ≤ (collarCentre k + (1 / 4 : ℝ) • (z.1.1 - collarCentre k)) 0 := by
      refine zero_le_add_smul (r := 4) (by rw [hn]; linarith) (by norm_num) ?_
      rw [smul_smul]
      norm_num
      exact z.1.2
    have h1 : 1 < collarRadius k ⟨_, h0⟩ ∧ collarRadius k ⟨_, h0⟩ < 8 := by
      rw [collarRadius_eq, add_sub_cancel_left, hn]
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨⟨_, h0⟩, h1⟩, ((hpq k _ _).2 ?_).symm⟩
    rw [add_sub_cancel_left, smul_smul]
    norm_num
  have hX := fun k => (X.isCollar_outgoing k).1
  have hY := fun k => (Y.isCollar_incoming k).1
  have hti : ∀ k, Injective (t k) := fun k z z' h =>
    Subtype.ext (hpi k (by rw [← ht, ← ht, h]))
  obtain ⟨W, w1, w2, w3, w4, f, g, hf, hfi, hg, hgi, hfg, h⟩ :=
    exists_openGluing (I := 𝓡∂ 2) (n := ∞) (κ := Fin β.numClosed ⊕ Fin β.numOpen)
      (P := fun k => P k) (a := fun k z => X.outgoing k b z) (b := fun k z => Y.incoming k b (t k z))
      (fun k z => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val (P k) z)
        ((hX k).isLocalDiffeomorph_apply b _))
      (fun k z => IsLocalDiffeomorphAt.comp _ _ (htl k z) ((hY k).isLocalDiffeomorph_apply b _))
      (fun ⟨k, z⟩ ⟨k', z'⟩ e => by
        obtain rfl : k = k' := by_contra fun hk => X.outgoing_ne k k' hk b _ _ e
        exact congrArg (Sigma.mk k) (Subtype.ext ((hX k).injective b e)))
      (fun ⟨k, z⟩ ⟨k', z'⟩ e => by
        obtain rfl : k = k' := by_contra fun hk => Y.incoming_ne k k' hk b _ _ e
        exact congrArg (Sigma.mk k) (hti k ((hY k).injective b e)))
      fun x y hx _ => by
        obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := exists_separation X Y b
          (fun k z hz => hx k ⟨z, hP k z hz⟩) y
        exact ⟨A, B, hA, hB, hxA, hyB, fun k z => hAB k z (t k z)
          (collarRadius_eq_four_mul (ht4 k z))⟩
  refine ⟨W, w1, w2, w3, w4, f, g, hf, hfi, hg, hgi, hfg, fun x y => (h x y).trans
    (exists_congr fun k => ⟨fun ⟨z, hx, hy⟩ => ⟨z, t k z, ht4 k z, hx, hy⟩,
      fun ⟨z, w, e, hx, hy⟩ => ?_⟩)⟩
  have hz : z ∈ P k := ⟨w, ((hpq k z w).2 e).symm⟩
  exact ⟨⟨z, hz⟩, hx, by rw [← hy, hqi k ((ht k ⟨z, hz⟩).trans ((hpq k z w).2 e))]⟩

end FurtherNotions.OpenClosedModuli

end
