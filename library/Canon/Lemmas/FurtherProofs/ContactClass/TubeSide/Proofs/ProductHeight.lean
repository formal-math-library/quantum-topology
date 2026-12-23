/-
A shell that is a product has a height without critical points.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Basic

/-!
# A height on a shell that is a product

Between the edge `k = 0` of a tube and the surface `h = 0` about it lies the shell `0 ≤ k`, `0 ≤ h`.
If it is a product, with the two edges as its ends, then it is homeomorphic to a collar
`0 ≤ k ≤ δ` of the edge of the tube.  Sides with smooth bicollars that are homeomorphic have a map
between them that is regular at all points, and this map carries the height `k` of the collar to a
function on the shell without critical points.  On the two edges the function takes its least and
its greatest value, different ones at opposite ends, so up to its sign it rises from the tube to
the surface.

## Main results

* `FurtherProofs.ContactClass.exists_isLowHeight_of_product`: a shell that is a product has a low
  height, one without critical points.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

open Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {g : M → ℝ}

/-- A regular level surface has a tube, in which the function is the height. -/
private theorem exists_levelTube (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
      (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S) (δ : ℝ) (T : S × ℝ → M), 0 < δ ∧
        Continuous T ∧
        (∀ q, |q.2| < δ → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T q) ∧
        InjOn T {q | |q.2| < δ} ∧ (∀ x, |g x| < δ → ∃ q, |q.2| < δ ∧ T q = x) ∧
        ∀ q, |q.2| < δ → g (T q) = q.2 := by
  have h : Manifold.IsRegularZeroSet (𝓡 3) 2 fun _ : Fin 1 => g := by
    refine ⟨fun _ => hg, fun _ _ => BoundarylessManifold.isInteriorPoint,
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace (𝓡 3) x, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) g x v) ≠ 0 := by
      by_contra! h0
      exact hreg x (hx 0) (ContinuousLinearMap.ext h0)
    refine ⟨(w 0 * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) g x v)⁻¹) • v, fun l => ?_⟩
    rw [map_smul, Subsingleton.elim l 0]
    exact inv_mul_cancel_right₀ hv (w 0)
  have hK : IsCompact {x | ∀ _ : Fin 1, |g x| ≤ 1} := by
    simp only [ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le hg.continuous.abs continuous_const).isCompact
  let _ := h.chartedSpace
  obtain ⟨δ, T, hδ, -, hT, -, hTd, hTi, hTr, hgT⟩ :=
    h.exists_tube one_pos hK fun x _ => BoundarylessManifold.isInteriorPoint
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let Φ := (Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) (Manifold.zeroSet fun _ : Fin 1 => g) ℝ ∞).trans
    (e.toDiffeomorph.prodCongr (Diffeomorph.refl (𝓡 2) (Manifold.zeroSet fun _ : Fin 1 => g) ∞))
  have hΦ {q : (Manifold.zeroSet fun _ : Fin 1 => g) × ℝ} (hq : |q.2| < δ) :
    ∀ l, |(Φ q).1 l| < δ := fun _ => hq
  refine ⟨Manifold.zeroSet fun _ : Fin 1 => g, inferInstance,
    isCompact_iff_compactSpace.1 h.isClosed.isCompact, inferInstance, h.chartedSpace, h.isManifold,
    δ, T ∘ Φ, hδ, hT.continuous.comp Φ.continuous, fun q hq => ?_, fun p hp q hq hpq => ?_,
    fun x hx => ?_, fun q hq => ?_⟩
  · exact (Φ.isLocalDiffeomorph q).comp (𝓡 3) M (hTd _ (hΦ hq))
  · exact Φ.injective (hTi (hΦ hp) (hΦ hq) hpq)
  · obtain ⟨q, hq, rfl⟩ := hTr.ge (show x ∈ {x | ∀ _ : Fin 1, |g x| < δ} from fun _ => hx)
    exact ⟨Φ.symm q, hq 0, congrArg T (Φ.apply_symm_apply q)⟩
  · exact hgT _ (hΦ hq) 0

/-- A regular superlevel has a smooth bicollar. -/
private theorem exists_isSideBicollar (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
      (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S) (u : S × ℝ → M),
        Bridge.IsSideBicollar {x | 0 ≤ g x} u ∧ frontier {x | 0 ≤ g x} = {x | g x = 0} := by
  obtain ⟨S, _, _, _, _, _, δ, T, hδ, hT, hTd, hTi, hTr, hgT⟩ := exists_levelTube hg hreg
  obtain ⟨q, hq, hqi, hq0, hqδ, hqs⟩ := Bridge.exists_squash hδ
  let n := (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph
  have hnδ (t : ℝ) : |n (q t)| < δ := (abs_neg (q t)).trans_lt (hqδ t)
  have hr : range (fun p => T (p, n (q 0))) = {x | g x = 0} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      rw [mem_ofPred_eq, hgT _ (hnδ 0), hq0]
      exact neg_zero
    · intro hx
      obtain ⟨⟨p, t⟩, ht, rfl⟩ := hTr x (by rw [show g x = 0 from hx, abs_zero]; exact hδ)
      refine ⟨p, congrArg (fun t => T (p, t)) ?_⟩
      rw [hq0]
      exact neg_zero.trans (hx.symm.trans (hgT _ ht))
  have hu : Bridge.IsSideBicollar {x | 0 ≤ g x} fun z : S × ℝ => T (z.1, n (q z.2)) := by
    refine .of_interior (isClosed_le continuous_const hg.continuous) (fun z => ?_)
      (fun z w hzw => ?_) (fun p t => ?_) fun x hx => ?_
    · exact (((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph.prodMap hq z).comp
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)
          (((Diffeomorph.refl (𝓡 2) S ∞).prodCongr n).isLocalDiffeomorph _)).comp (𝓡 3) M
            (hTd _ (hnδ z.2))
    · have h := hTi (hnδ z.2) (hnδ w.2) hzw
      rw [Prod.mk.injEq] at h
      exact Prod.ext h.1 (hqi (n.injective h.2))
    · rw [mem_ofPred_eq, hgT _ (hnδ t), ← hqs]
      exact neg_nonneg
    · have hx0 : g x ≠ 0 := fun h => hx.2 (hr.ge h)
      exact mem_interior.2 ⟨{x | 0 < g x}, fun y (hy : 0 < g y) => hy.le,
        isOpen_lt continuous_const hg.continuous, lt_of_le_of_ne hx.1 hx0.symm⟩
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, hu,
    hu.frontier_eq.trans hr⟩

/-- A homeomorphism of sides with smooth bicollars can be replaced by a map that is regular at all
points of the first side. -/
private theorem exists_regular_of_sides {S S' : Type} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [CompactSpace S']
    [T2Space S'] [ChartedSpace E2 S'] [IsManifold (𝓡 2) ∞ S'] {A A' : Set M} {u : S × ℝ → M}
    {u' : S' × ℝ → M} (hu : Bridge.IsSideBicollar A u) (hu' : Bridge.IsSideBicollar A' u')
    (hA : A.Nonempty) (e : A ≃ₜ A')
    (he : ∀ x : A, (x : M) ∈ frontier A ↔ (e x : M) ∈ frontier A') :
    ∃ f : M → M, (∀ x ∈ A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) ∧
      (∀ x ∈ A, f x ∈ A') ∧ ∀ x ∈ frontier A, f x ∈ frontier A' := by
  obtain ⟨F, hF⟩ := Bridge.exists_homeomorph_neighbourhoods hu hu' hA e he
  have hAW : A ⊆ hu.nhd := subset_union_left
  have hC : IsCompact (Subtype.val ⁻¹' A : Set hu.nhd) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, inter_eq_left.2]
    · exact hu.isClosed.isCompact
    · exact fun x hx => ⟨⟨x, hAW hx⟩, rfl⟩
  obtain ⟨F', hF', hreg⟩ := Bridge.exists_homeomorph_regular_of_sides
    (hu.restrict hu.nhd fun z => .inr (mem_range_self z))
    (hu'.restrict hu'.nhd fun z => .inr (mem_range_self z)) F (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hF x).1 hx
      · exact fun hy => ⟨F.symm y, (hF _).2 (by rwa [F.apply_symm_apply]), F.apply_symm_apply y⟩) hC
  set f : M → M := extend Subtype.val (fun x : hu.nhd => (F' x : M)) id
  have hf (x : hu.nhd) : f x = F' x := Subtype.val_injective.extend_apply _ _ x
  refine ⟨f, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ Subtype.val) (⟨x, hAW hx⟩ : hu.nhd) := by
      rw [show f ∘ Subtype.val = fun x : hu.nhd => (F' x : M) from funext hf]
      exact (hreg hx).comp (𝓡 3) M (hu'.nhd.isLocalDiffeomorph_val _)
    exact (hu.nhd.isLocalDiffeomorph_val _).of_comp_right h1
  · rw [hf ⟨x, hAW hx⟩]
    exact hF'.le (mem_image_of_mem F' hx)
  · rw [hf ⟨x, hAW (hu.isClosed.frontier_subset hx)⟩]
    have h1 := F'.image_frontier (Subtype.val ⁻¹' A)
    have hfr (U : TopologicalSpace.Opens M) (B : Set M) :=
      U.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage continuous_subtype_val B
    rw [hF', ← hfr, ← hfr] at h1
    exact h1.le (mem_image_of_mem F' hx)

variable {k h : M → ℝ} {F : Type} [TopologicalSpace F]

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- A shell that is a product is homeomorphic to a collar of its lower edge. -/
private theorem exists_homeomorph_collar (hk : Continuous k) (hh : Continuous h)
    (hkh : ∀ x, k x ≤ 0 → 0 < h x) {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {T : S × ℝ → M} {δ δ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < δ₁) (hT : Continuous T)
    (hTi : InjOn T {q | |q.2| < δ₁}) (hTr : ∀ x, |k x| < δ₁ → ∃ q, |q.2| < δ₁ ∧ T q = x)
    (hkT : ∀ q, |q.2| < δ₁ → k (T q) = q.2) (e : F × unitInterval ≃ₜ {x | 0 ≤ k x ∧ 0 ≤ h x})
    (he0 : ∀ p, k (e p) = 0 ↔ p.2 = 0) :
    ∃ φ : {x | 0 ≤ k x ∧ 0 ≤ h x} ≃ₜ {x | 0 ≤ k x ∧ k x ≤ δ},
      ∀ p, k (φ (e p)) = δ * (p.2 : ℝ) := by
  have h0 (z : S) : |((z, 0) : S × ℝ).2| < δ₁ := by rw [abs_zero]; exact hδ.trans hδ₁
  have hs (t : unitInterval) : |δ * (t : ℝ)| < δ₁ := by
    rw [abs_of_nonneg (mul_nonneg hδ.le t.2.1)]
    exact (mul_le_of_le_one_right hδ.le t.2.2).trans_lt hδ₁
  have hb (p : F) : ∃ z : S, T (z, 0) = e (p, 0) := by
    have hp := (he0 (p, 0)).2 rfl
    obtain ⟨⟨z, t⟩, ht, hz⟩ := hTr (e (p, 0)) (by rw [hp, abs_zero]; exact hδ.trans hδ₁)
    refine ⟨z, ?_⟩
    rw [← hz, ← show t = 0 from (hkT _ ht).symm.trans ((congrArg k hz).trans hp)]
  choose b hb using hb
  have hemb : IsEmbedding fun z : S => T (z, 0) :=
    (Continuous.isClosedEmbedding (by fun_prop) fun z w hzw =>
      congrArg Prod.fst (hTi (h0 z) (h0 w) hzw)).isEmbedding
  have hbc : Continuous b := by
    rw [hemb.continuous_iff]
    exact (show Continuous fun p => (e (p, 0) : M) by fun_prop).congr fun p => (hb p).symm
  have hmem (p : F × unitInterval) : k (T (b p.1, δ * (p.2 : ℝ))) = δ * (p.2 : ℝ) := hkT _ (hs p.2)
  let Φ (p : F × unitInterval) : {x | 0 ≤ k x ∧ k x ≤ δ} := ⟨T (b p.1, δ * (p.2 : ℝ)), by
    rw [mem_ofPred_eq, hmem]
    exact ⟨mul_nonneg hδ.le p.2.2.1, mul_le_of_le_one_right hδ.le p.2.2.2⟩⟩
  have hΦ : Continuous Φ := by fun_prop
  have hΦb : Bijective Φ := by
    refine ⟨fun p q hpq => ?_, fun ⟨y, hy0, hyδ⟩ => ?_⟩
    · have h1 := hTi (hs p.2) (hs q.2) (congrArg Subtype.val hpq)
      rw [Prod.mk.injEq] at h1
      have h2 : e (p.1, 0) = e (q.1, 0) := Subtype.ext (by rw [← hb, ← hb, h1.1])
      exact Prod.ext (Prod.mk.inj (e.injective h2)).1
        (Subtype.ext (mul_left_cancel₀ hδ.ne' h1.2))
    · obtain ⟨⟨z, t⟩, ht, rfl⟩ := hTr y (by rw [abs_of_nonneg hy0]; exact hyδ.trans_lt hδ₁)
      rw [hkT _ ht] at hy0 hyδ
      have hz := hkT _ (h0 z)
      obtain ⟨⟨p, s⟩, hp⟩ := e.surjective ⟨T (z, 0), hz.ge, (hkh _ hz.le).le⟩
      obtain rfl : s = 0 := (he0 (p, s)).1 (by rw [hp]; exact hz)
      have hpz : b p = z := congrArg Prod.fst (hTi (h0 _) (h0 _) (by rw [hb, hp]))
      refine ⟨(p, ⟨t / δ, div_nonneg hy0 hδ.le, div_le_one_of_le₀ hyδ hδ.le⟩), Subtype.ext ?_⟩
      show T (b p, δ * (t / δ)) = T (z, t)
      rw [hpz, mul_div_cancel₀ _ hδ.ne']
  have : CompactSpace {x | 0 ≤ k x ∧ 0 ≤ h x} := isCompact_iff_compactSpace.1
    ((isClosed_le continuous_const hk).inter (isClosed_le continuous_const hh)).isCompact
  have : CompactSpace (F × unitInterval) := e.symm.compactSpace
  let ψ : F × unitInterval ≃ₜ {x | 0 ≤ k x ∧ k x ≤ δ} :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦb) hΦ
  refine ⟨e.symm.trans ψ, fun p => ?_⟩
  rw [Homeomorph.trans_apply, e.symm_apply_apply]
  exact hmem p

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- At a zero of one factor a product is regular if this factor is. -/
private theorem mfderiv_mul_ne_zero {a b : M → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) {x : M} (ha0 : a x = 0) (hb0 : b x ≠ 0)
    (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a x ≠ 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (a * b) x ≠ 0 := fun h0 => by
  have key := ((ha.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (hb.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv (x := x)
  refine h (ContinuousLinearMap.ext fun v => ?_)
  have h1 : a x * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x v) +
    b x * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a x v) = 0 := DFunLike.congr_fun (key.symm.trans h0) v
  rw [ha0, zero_mul, zero_add] at h1
  exact (mul_eq_zero.1 h1).resolve_left hb0

/-- A shell that is a product has a regular function with constant values on the edges. -/
private theorem exists_shellFunction (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hkreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hkh : ∀ x, k x ≤ 0 → 0 < h x) (e : F × unitInterval ≃ₜ {x | 0 ≤ k x ∧ 0 ≤ h x})
    (he0 : ∀ p, k (e p) = 0 ↔ p.2 = 0) (he1 : ∀ p, h (e p) = 0 ↔ p.2 = 1) :
    ∃ (δ : ℝ) (g : M → ℝ), 0 < δ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ x, 0 ≤ k x → 0 ≤ h x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 ∧ 0 ≤ g x ∧ g x ≤ δ ∧
        (k x = 0 ∨ h x = 0 → g x = 0 ∨ g x = δ) := by
  rcases {x | 0 ≤ k x ∧ 0 ≤ h x}.eq_empty_or_nonempty with hA | hne
  · exact ⟨1, 0, one_pos, contMDiff_const, fun x h1 h2 => (hA.le ⟨h1, h2⟩).elim⟩
  obtain ⟨S, _, _, _, _, _, u, hu, hfr⟩ := exists_isSideBicollar (hk.mul hh) fun x hx => by
    rcases mul_eq_zero.1 hx with h0 | h0
    · exact mfderiv_mul_ne_zero hk hh h0 (hkh x h0.le).ne' (hkreg x h0)
    · rw [mul_comm]
      exact mfderiv_mul_ne_zero hh hk h0 (fun h1 => (hkh x h1.le).ne' h0) (hreg x h0)
  obtain ⟨Z, _, _, _, _, _, δ₁, T, hδ₁, hT, -, hTi, hTr, hkT⟩ := exists_levelTube hk hkreg
  obtain ⟨δ₂, hδ₂, -, hreg₂⟩ := Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero hk one_pos
    (isClosed_Icc.preimage hk.continuous).isCompact hkreg
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₁ hδ₂)
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => δ - k x := contMDiff_const.sub hk
  obtain ⟨S', _, _, _, _, _, u', hu', hfr'⟩ := exists_isSideBicollar (hk.mul hc) fun x hx => by
    rcases mul_eq_zero.1 hx with h0 | h0
    · exact mfderiv_mul_ne_zero hk hc h0 (by rw [h0, sub_zero]; exact hδ.ne') (hkreg x h0)
    · rw [mul_comm]
      have h1 : δ = k x := sub_eq_zero.1 h0
      refine mfderiv_mul_ne_zero hc hk h0 (by rw [← h1]; exact hδ.ne') fun h2 => ?_
      refine hreg₂ x ?_ (ContinuousLinearMap.ext fun v => ?_)
      · rw [sub_zero, ← h1, abs_of_pos hδ]
        exact (hδ'.trans_le (min_le_right _ _)).le
      · have h4 := (hasMFDerivAt_const δ x).sub (hk.mdifferentiableAt (by simp)).hasMFDerivAt
        have h3 : (0 : ℝ) - (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v) = 0 :=
          DFunLike.congr_fun (h4.mfderiv.symm.trans h2) v
        exact (sub_eq_zero.1 h3).symm
  have hA : {x | 0 ≤ (k * h) x} = {x | 0 ≤ k x ∧ 0 ≤ h x} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => mul_nonneg hx.1 hx.2⟩
    have hx' : 0 ≤ k x * h x := hx
    have h1 : 0 ≤ k x := by
      by_contra! h1
      exact (mul_neg_of_neg_of_pos h1 (hkh x h1.le)).not_ge hx'
    refine ⟨h1, ?_⟩
    by_contra! h2
    rcases h1.eq_or_lt with h1 | h1
    · exact (hkh x h1.ge).not_gt h2
    · exact (mul_neg_of_pos_of_neg h1 h2).not_ge hx'
  have hA' : {x | 0 ≤ (k * fun x => δ - k x) x} = {x | 0 ≤ k x ∧ k x ≤ δ} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => mul_nonneg hx.1 (sub_nonneg.2 hx.2)⟩
    have hx' : 0 ≤ k x * (δ - k x) := hx
    constructor <;> nlinarith
  rw [hA] at hu hfr
  rw [hA'] at hu' hfr'
  obtain ⟨φ, hφ⟩ := exists_homeomorph_collar hk.continuous hh.continuous hkh hδ
    (hδ'.trans_le (min_le_left _ _)) hT hTi hTr hkT e he0
  obtain ⟨f, hf, hfA, hfr''⟩ := exists_regular_of_sides hu hu' hne φ fun x => by
    obtain ⟨p, rfl⟩ := e.surjective x
    rw [hfr, hfr']
    show k (e p) * h (e p) = 0 ↔ k (φ (e p)) * (δ - k (φ (e p))) = 0
    rw [mul_eq_zero, mul_eq_zero, he0, he1, hφ, mul_eq_zero, or_iff_right hδ.ne',
      Set.Icc.coe_eq_zero, sub_eq_zero, eq_comm (a := δ), mul_eq_left₀ hδ.ne',
      Set.Icc.coe_eq_one]
  have hR : IsOpen {x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x} := isOpen_iff_mem_nhds.2
    fun x ⟨Φ, hx, hΦ⟩ => mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hR.isClosed_compl hu.isClosed (disjoint_compl_left_iff_subset.2 hf)
  have hχ (x) (hx : x ∈ {x | 0 ≤ k x ∧ 0 ≤ h x}) : (fun y => χ y * k (f y)) =ᶠ[𝓝 x] k ∘ f :=
    (hχ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by
      simp only [hy, one_mul, comp_apply]
  refine ⟨δ, fun x => χ x * k (f x), hδ, fun x => ?_, fun x h1 h2 => ?_⟩
  · by_cases hx : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x
    · exact χ.contMDiff.contMDiffAt.mul (hk.contMDiffAt.comp x hx.contMDiffAt)
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hχ0.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp only [hy, zero_mul])
  have h0 : χ x * k (f x) = k (f x) := (hχ x ⟨h1, h2⟩).eq_of_nhds
  beta_reduce
  rw [h0]
  refine ⟨fun h3 => ?_, (hfA x ⟨h1, h2⟩).1, (hfA x ⟨h1, h2⟩).2, fun h3 => ?_⟩
  · rw [(hχ x ⟨h1, h2⟩).mfderiv_eq] at h3
    refine hreg₂ (f x) ?_ (ContinuousLinearMap.ext fun v => ?_)
    · rw [sub_zero, abs_of_nonneg (hfA x ⟨h1, h2⟩).1]
      exact (hfA x ⟨h1, h2⟩).2.trans (hδ'.trans_le (min_le_right _ _)).le
    · obtain ⟨w, rfl⟩ := ((hf x ⟨h1, h2⟩).mfderivToContinuousLinearEquiv (by simp)).surjective v
      exact DFunLike.congr_fun ((mfderiv_comp x (hk.mdifferentiableAt (by simp))
        ((hf x ⟨h1, h2⟩).mdifferentiableAt (by simp))).symm.trans h3) w
  · have h4 : k (f x) * (δ - k (f x)) = 0 :=
      hfr'.le (hfr'' x (hfr.ge (show k x * h x = 0 from mul_eq_zero.2 h3)))
    exact (mul_eq_zero.1 h4).imp_right fun h5 => (sub_eq_zero.1 h5).symm

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The straight curves in a chart compute the differential. -/
private theorem exists_curve (x : M) (v : E3) : ∃ γ : ℝ → M, γ 0 = x ∧ Tendsto γ (𝓝 0) (𝓝 x) ∧
    ∀ c : M → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) c x →
      HasDerivAt (fun t => c (γ t)) (differential (𝓡 3) 𝓘(ℝ, ℝ) c x v) 0 := by
  have h0 : (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x + (0 : ℝ) • v) = x := by
    rw [zero_smul, add_zero, extChartAt_to_inv]
  refine ⟨fun t => (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x + t • v), h0, ?_, fun c hc => ?_⟩
  · have h1 : ContinuousAt (fun t : ℝ => extChartAt (𝓡 3) x x + t • v) 0 := by fun_prop
    have h2 := (continuousAt_extChartAt_symm (I := 𝓡 3) x).comp_of_eq h1 (by simp)
    rwa [ContinuousAt, comp_apply, h0] at h2
  · have h1 := hc.hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at h1
    exact (hasFDerivWithinAt_univ.1 h1).hasLineDerivAt v

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- If near a point on the edge of `0 ≤ a` the function `b` is least there, both rise in some
direction. -/
private theorem exists_differential_pos {a b : M → ℝ} {x : M}
    (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) a x) (hb : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) b x)
    (ha0 : a x = 0) (ha' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a x ≠ 0) (hb' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x ≠ 0)
    (hab : ∀ᶠ y in 𝓝 x, 0 ≤ a y → b x ≤ b y) :
    ∃ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) a x v ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) b x v := by
  have hpos {c : M → ℝ} (hc : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) c x ≠ 0) :
      ∃ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) c x v := by
    by_contra! h0
    exact hc (ContinuousLinearMap.ext fun v => (h0 v).antisymm (neg_nonpos.1
      ((map_neg (differential (𝓡 3) 𝓘(ℝ, ℝ) c x) v).symm.trans_le (h0 (-v)))))
  have hle (v : E3) (hv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) a x v) :
      0 ≤ differential (𝓡 3) 𝓘(ℝ, ℝ) b x v := by
    by_contra! hv'
    obtain ⟨γ, h0, hγ, hd⟩ := exists_curve x v
    have h1 := eventually_nhdsWithin_sign_eq_of_deriv_pos ((hd a ha).deriv.symm ▸ hv) (by
      rw [h0, ha0])
    have h2 := eventually_nhdsWithin_sign_eq_of_deriv_pos
      (((hd b hb).const_sub (b x)).deriv.symm ▸ neg_pos.2 hv') (by rw [h0, sub_self])
    obtain ⟨t, ⟨h3, h4, h5⟩, ht⟩ := (((h1.and (h2.and (hγ.eventually hab))).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), _).exists
    rw [sub_zero, sign_pos ht, sign_eq_one_iff] at h3 h4
    exact (sub_pos.1 h4).not_ge (h5 h3.le)
  obtain ⟨v, hv⟩ := hpos ha'
  obtain ⟨u, hu⟩ := hpos hb'
  have hc : 0 < (|differential (𝓡 3) 𝓘(ℝ, ℝ) a x u| + 1) / differential (𝓡 3) 𝓘(ℝ, ℝ) a x v := by
    positivity
  refine ⟨((|differential (𝓡 3) 𝓘(ℝ, ℝ) a x u| + 1) / differential (𝓡 3) 𝓘(ℝ, ℝ) a x v) • v + u,
    ?_, ?_⟩
  · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv.ne']
    linarith [neg_abs_le (differential (𝓡 3) 𝓘(ℝ, ℝ) a x u)]
  · rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hle v hv)) hu

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A regular function on a shell that is a product has different values at opposite ends if on
the edges it takes only its extreme values. -/
private theorem ne_of_regular (hk : Continuous k) (hh : Continuous h)
    (e : F × unitInterval ≃ₜ {x | 0 ≤ k x ∧ 0 ≤ h x}) (he0 : ∀ p, k (e p) = 0 ↔ p.2 = 0)
    (he1 : ∀ p, h (e p) = 0 ↔ p.2 = 1) {δ : ℝ} (hδ : 0 < δ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgA : ∀ x, 0 ≤ k x → 0 ≤ h x → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 ∧ 0 ≤ g x ∧ g x ≤ δ ∧
      (k x = 0 ∨ h x = 0 → g x = 0 ∨ g x = δ)) (p : F) : g (e (p, 1)) ≠ g (e (p, 0)) := fun hp => by
  have hA (q) := hgA (e q) (e q).2.1 (e q).2.2
  have hend₀ (q : F) := (hA (q, 0)).2.2.2 (.inl ((he0 _).2 rfl))
  have hend₁ (q : F) := (hA (q, 1)).2.2.2 (.inr ((he1 _).2 rfl))
  have : CompactSpace {x | 0 ≤ k x ∧ 0 ≤ h x} := isCompact_iff_compactSpace.1
    ((isClosed_le continuous_const hk).inter (isClosed_le continuous_const hh)).isCompact
  have : CompactSpace (F × unitInterval) := e.symm.compactSpace
  have hgc := hg.continuous
  have h0c : Continuous fun q : F × unitInterval => g (e (q.1, 0)) := by fun_prop
  have h1c : Continuous fun q : F × unitInterval => g (e (q.1, 1)) := by fun_prop
  set c := g (e (p, 0)) with hc
  let C : Set (F × unitInterval) := {q | g (e (q.1, 0)) = c ∧ g (e (q.1, 1)) = c}
  have hCc : IsClosed C :=
    (isClosed_eq h0c continuous_const).inter (isClosed_eq h1c continuous_const)
  have hv {x : ℝ} (hx : x = 0 ∨ x = δ) : |x - c| < δ ↔ x = c := by
    rcases hx with rfl | rfl <;> rcases hend₀ p with h0 | h0 <;> rw [← hc] at h0 <;>
      simp [h0, abs_of_pos hδ, hδ.ne, hδ.ne', hδ]
  have hCo : IsOpen C := by
    have h1 : C = {q | |g (e (q.1, 0)) - c| < δ ∧ |g (e (q.1, 1)) - c| < δ} := by
      ext q
      exact and_congr (hv (hend₀ q.1)).symm (hv (hend₁ q.1)).symm
    rw [h1]
    exact (isOpen_lt (h0c.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (h1c.sub continuous_const).abs continuous_const)
  let m : F × unitInterval := (p, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hm : m ∈ C := ⟨rfl, hp⟩
  obtain ⟨q, ⟨hq, hq0, hq1⟩, hmax⟩ : ∃ q, (q ∈ C ∧ q.2 ≠ 0 ∧ q.2 ≠ 1) ∧
      ∀ r ∈ C, |g (e r) - c| ≤ |g (e q) - c| := by
    obtain ⟨q, hq, hmax⟩ := hCc.isCompact.exists_isMaxOn ⟨m, hm⟩
      (f := fun r => |g (e r) - c|) (by fun_prop)
    by_cases h : q.2 ≠ 0 ∧ q.2 ≠ 1
    · exact ⟨q, ⟨hq, h⟩, hmax⟩
    · have h0 : g (e q) = c := by
        rcases not_and_or.1 h with h | h <;> rw [not_not] at h
        · rw [← hq.1, ← h]
        · rw [← hq.2, ← h]
      refine ⟨m, ⟨hm, ?_, ?_⟩, fun r hr => (hmax hr).trans ?_⟩
      · exact fun h => by norm_num [m, Subtype.ext_iff] at h
      · exact fun h => by norm_num [m, Subtype.ext_iff] at h
      · simp only [h0, sub_self, abs_zero, abs_nonneg]
  have hx : {x | 0 ≤ k x ∧ 0 ≤ h x} ∈ 𝓝 (e q : M) := by
    filter_upwards [hk.continuousAt.eventually_const_lt
      ((e q).2.1.lt_of_ne fun h => hq0 ((he0 q).1 h.symm)), hh.continuousAt.eventually_const_lt
        ((e q).2.2.lt_of_ne fun h => hq1 ((he1 q).1 h.symm))] with y h1 h2 using ⟨h1.le, h2.le⟩
  have hev : ∀ᶠ y in 𝓝 (e q : M), |g y - c| ≤ |g (e q) - c| ∧ 0 ≤ g y ∧ g y ≤ δ := by
    rw [← map_nhds_subtype_coe_eq_nhds (e q).2 hx, Subtype.coe_eta, ← e.map_nhds_eq, map_map,
      eventually_map]
    exact mem_of_superset (hCo.mem_nhds hq) fun r hr => ⟨hmax r hr, (hA r).2.1, (hA r).2.2.1⟩
  have hex : IsLocalExtr g (e q) → False := fun hex => by
    refine (hA q).1 (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨γ, h0, hγ, hd⟩ := exists_curve (e q : M) v
    have h1 : IsLocalExtr (fun t => g (γ t)) 0 := by
      rw [← h0] at hex hγ
      exact IsExtrFilter.comp_tendsto hex hγ
    exact h1.hasDerivAt_eq_zero (hd g (hg.mdifferentiableAt (by simp)))
  rcases hend₀ p with h0 | h0 <;> rw [← hc] at h0
  · refine hex (.inr (hev.mono fun y hy => ?_))
    simpa [h0, abs_of_nonneg hy.2.1, abs_of_nonneg (hA q).2.1] using hy.1
  · refine hex (.inl (hev.mono fun y hy => ?_))
    have h1 := hy.1
    rw [h0, abs_of_nonpos (sub_nonpos.2 hy.2.2), abs_of_nonpos (sub_nonpos.2 (hA q).2.2.1)] at h1
    linarith

/-- A shell that is a product has a height without critical points. -/
theorem exists_isLowHeight_of_product (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hkreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hkh : ∀ x, k x ≤ 0 → 0 < h x) {F : Type} [TopologicalSpace F]
    (e : F × unitInterval ≃ₜ {x | 0 ≤ k x ∧ 0 ≤ h x})
    (he0 : ∀ p, k (e p) = 0 ↔ p.2 = 0) (he1 : ∀ p, h (e p) = 0 ↔ p.2 = 1) :
    ∃ f, IsLowHeight k h f := by
  obtain ⟨δ, g, hδ, hg, hgA⟩ := exists_shellFunction hk hkreg hh hreg hkh e he0 he1
  have hopp := ne_of_regular hk.continuous hh.continuous e he0 he1 hδ hg hgA
  have hend₀ (q : F) := (hgA _ (e (q, 0)).2.1 (e (q, 0)).2.2).2.2.2 (.inl ((he0 _).2 rfl))
  have hend₁ (q : F) := (hgA _ (e (q, 1)).2.1 (e (q, 1)).2.2).2.2.2 (.inr ((he1 _).2 rfl))
  have : CompactSpace {x | 0 ≤ k x ∧ 0 ≤ h x} := isCompact_iff_compactSpace.1
    ((isClosed_le continuous_const hk.continuous).inter
      (isClosed_le continuous_const hh.continuous)).isCompact
  have : CompactSpace (F × unitInterval) := e.symm.compactSpace
  have hgc := hg.continuous
  have h0c : Continuous fun q : F × unitInterval => g (e (q.1, 0)) := by fun_prop
  have hcl (c : ℝ) : IsClosed ((fun q => (e q : M)) '' {q | g (e (q.1, 0)) = c}) :=
    ((isClosed_eq h0c continuous_const).isCompact.image (by fun_prop)).isClosed
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤) (hcl 0)
    (hcl δ) (disjoint_left.2 fun _ ⟨q, hq, hqx⟩ ⟨r, hr, hrx⟩ => by
      obtain rfl := e.injective (Subtype.ext (hqx.trans hrx.symm))
      exact hδ.ne (hq.symm.trans hr))
  let f (x : M) : ℝ := (1 - 2 * χ x) * g x
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f :=
    (contMDiff_const.sub (contMDiff_const.mul χ.contMDiff)).mul hg
  have hloc (q) : g (e (q.1, 0)) = 0 ∧ (∀ᶠ y in 𝓝 (e q : M), f y = g y) ∨
      g (e (q.1, 0)) = δ ∧ ∀ᶠ y in 𝓝 (e q : M), f y = -g y := by
    have hm {c : ℝ} (h0 : g (e (q.1, 0)) = c) : 𝓝 (e q : M) ≤
      𝓝ˢ ((fun q => (e q : M)) '' {q | g (e (q.1, 0)) = c}) := nhds_le_nhdsSet ⟨q, h0, rfl⟩
    refine (hend₀ q.1).imp (fun h0 => ⟨h0, (hχ0.filter_mono (hm h0)).mono fun y hy => ?_⟩)
      fun h0 => ⟨h0, (hχ1.filter_mono (hm h0)).mono fun y hy => ?_⟩
    · simp [f, hy]
    · norm_num [f, hy]
  have hfreg (q) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e q) ≠ 0 := fun h0 => by
    refine (hgA _ (e q).2.1 (e q).2.2).1 ?_
    rcases hloc q with ⟨-, h1⟩ | ⟨-, h1⟩
    · rwa [← EventuallyEq.mfderiv_eq h1]
    · exact neg_eq_zero.1 (mfderiv_neg.symm.trans ((EventuallyEq.mfderiv_eq h1).symm.trans h0))
  have hfd (x) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  refine ⟨f, hf, fun x hx => ?_, fun x hx => ?_, fun x h1 h2 h3 => ?_⟩
  · obtain ⟨⟨p, s⟩, hp⟩ := e.surjective ⟨x, hx.ge, (hkh x hx.le).le⟩
    obtain rfl : e (p, s) = x := congrArg Subtype.val hp
    obtain rfl : s = 0 := (he0 _).1 hx
    refine exists_differential_pos (hk.mdifferentiableAt (by simp)) (hfd _) hx (hkreg _ hx)
      (hfreg _) ?_
    have h1 := hh.continuous.continuousAt.eventually_const_lt (hkh _ hx.le)
    rcases hloc (p, 0) with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · filter_upwards [h1, h2] with y h1 h3 h4
      rw [h2.self_of_nhds, h3, h0]
      exact (hgA y h4 h1.le).2.1
    · filter_upwards [h1, h2] with y h1 h3 h4
      rw [h2.self_of_nhds, h3, h0]
      exact neg_le_neg (hgA y h4 h1.le).2.2.1
  · have hx' : 0 < k x := by
      by_contra! h0
      exact (hkh x h0).ne' hx
    obtain ⟨⟨p, s⟩, hp⟩ := e.surjective ⟨x, hx'.le, hx.ge⟩
    obtain rfl : e (p, s) = x := congrArg Subtype.val hp
    obtain rfl : s = 1 := (he1 _).1 hx
    have hneg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-f) (e (p, 1)) = -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e (p, 1)) :=
      mfderiv_neg
    obtain ⟨v, hv, hv'⟩ := exists_differential_pos (b := -f) (hh.mdifferentiableAt (by simp))
      (hfd _).neg hx (hreg _ hx) (fun h0 => hfreg _ (neg_eq_zero.1 (hneg.symm.trans h0))) (by
        have h1 := hk.continuous.continuousAt.eventually_const_lt hx'
        rcases hloc (p, 1) with ⟨h0, h2⟩ | ⟨h0, h2⟩
        · have h5 := (hend₁ p).resolve_left fun h5 => hopp p (h5.trans h0.symm)
          filter_upwards [h1, h2] with y h1 h3 h4
          rw [Pi.neg_apply, Pi.neg_apply, h2.self_of_nhds, h3, h5]
          exact neg_le_neg (hgA y h1.le h4).2.2.1
        · have h5 := (hend₁ p).resolve_right fun h5 => hopp p (h5.trans h0.symm)
          filter_upwards [h1, h2] with y h1 h3 h4
          rw [Pi.neg_apply, Pi.neg_apply, h2.self_of_nhds, h3, h5, neg_neg, neg_neg]
          exact (hgA y h1.le h4).2.1)
    refine ⟨-v, ?_, ?_⟩
    · exact (map_neg (differential (𝓡 3) 𝓘(ℝ, ℝ) h (e (p, 1))) v).trans_lt (neg_neg_of_pos hv)
    · exact hv'.trans_eq ((DFunLike.congr_fun hneg v).trans
        (map_neg (differential (𝓡 3) 𝓘(ℝ, ℝ) f (e (p, 1))) v).symm)
  · obtain ⟨q, hq⟩ := e.surjective ⟨x, h1.le, h2.le⟩
    obtain rfl : e q = x := congrArg Subtype.val hq
    exact (hfreg q h3.2).elim

end FurtherProofs.ContactClass

end
