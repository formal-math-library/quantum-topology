/-
The manifold with both circles.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.HandleCalculus.Proofs.Wall.ExchangeComm
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Surgery on two disjoint spheres at once

Two sphere tubes with disjoint ranges in `M` can be surgered together: the result `W` is the
surgery of either surgered manifold along the image of the other sphere, and contains both
circles.  It is glued from the two surgered manifolds less the other sphere.

## Main results

* `HandleCalculus.Wall.IsExchange.exists_inverse`: the inverse of an exchange off the sphere.
* `HandleCalculus.Wall.IsExchange.exists_doubled`: the manifold with both circles.
-/

open Set Function Filter Topology Metric
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z Z' M : ClosedFour} {T : CircleModel → Z.carrier} {T' : CircleModel → Z'.carrier}
  {F F' : SphereModel → M.carrier} {h : Z.carrier → M.carrier} {h' : Z'.carrier → M.carrier}

/-- The inverse of an exchange off the sphere. -/
theorem IsExchange.exists_inverse (e : IsExchange Z M T F h) [Nonempty Z.carrier] :
    ∃ k : M.carrier → Z.carrier, (∀ y ∉ sphereCore F, k y ∉ circleCore T ∧ h (k y) = y ∧
        IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k y ∧
        M.orientation.PreservesAt Z.orientation k y) ∧
      ∀ z ∉ circleCore T, k (h z) = z := by
  let k := invFunOn h (circleCore T)ᶜ
  have hk : ∀ y ∉ sphereCore F, k y ∉ circleCore T ∧ h (k y) = y := fun y hy => by
    have hy' : y ∈ h '' (circleCore T)ᶜ := by rwa [e.image_eq]
    exact ⟨invFunOn_mem hy', invFunOn_eq hy'⟩
  have hkh : ∀ z ∉ circleCore T, k (h z) = z := fun z hz =>
    e.injOn.leftInvOn_invFunOn hz
  refine ⟨k, fun y hy => ?_, hkh⟩
  obtain ⟨h1, h2⟩ := hk y hy
  have hd := e.isLocalDiffeomorphAt _ h1
  have hev : k ∘ h =ᶠ[𝓝 (k y)] id :=
    eventually_of_mem (e.circleTube.isClosed_core.isOpen_compl.mem_nhds h1) fun z hz => hkh z hz
  have hkd : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k y := by
    have := Manifold.isLocalDiffeomorphAt_of_comp_right hd
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞).isLocalDiffeomorph (k y)) hev.symm)
    rwa [h2] at this
  refine ⟨h1, h2, hkd, ?_⟩
  have := Manifold.Orientation.PreservesAt.of_comp_right (e.preservesAt _ h1)
    ((Z.orientation.preservesAt_id (k y)).congr_of_eventuallyEq hev.symm)
    (by rw [h2]; exact hkd.contMDiffAt.mdifferentiableAt (by simp))
    (hd.contMDiffAt.mdifferentiableAt (by simp))
  rwa [h2] at this

/-- The coordinates of a meridian. -/
private theorem norm_smul_circleVector (r : ℝ) (θ : Circle) : ‖r • circleVector θ‖ = |r| := by
  rw [norm_smul, norm_circleVector, mul_one, Real.norm_eq_abs]

/-- The manifold glued from the two surgered ones less the other sphere. -/
private theorem exists_doubled_aux (e : IsExchange Z M T F h) (e' : IsExchange Z' M T' F' h')
    {G : SphereModel → Z.carrier} {G' : SphereModel → Z'.carrier}
    (hG : ∀ q, G q ∉ circleCore T ∧ h (G q) = F' q)
    (hG' : ∀ q, G' q ∉ circleCore T' ∧ h' (G' q) = F q)
    (hGT : IsSphereTube Z G) (hG'T : IsSphereTube Z' G') (hd : Disjoint (range F) (range F')) :
    ∃ (W : ClosedFour) (V' : CircleModel → W.carrier) (i : Z.carrier → W.carrier)
      (i' : Z'.carrier → W.carrier),
      (∀ p, V' p = i' (T' p)) ∧ IsCircleTube W V' ∧
      (∀ x ∉ sphereCore G, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ i x ∧
        Z.orientation.PreservesAt W.orientation i x) ∧
      InjOn i (sphereCore G)ᶜ ∧ InjOn i' (sphereCore G')ᶜ ∧
      (∀ y ∉ sphereCore G', IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ i' y ∧
        Z'.orientation.PreservesAt W.orientation i' y) ∧
      (∀ w, (∃ x ∉ sphereCore G, i x = w) ∨ ∃ y ∉ sphereCore G', i' y = w) ∧
      ∀ x ∉ sphereCore G, ∀ y ∉ sphereCore G', i x = i' y ↔
        x ∉ circleCore T ∧ y ∉ circleCore T' ∧ h x = h' y := by
  have : Nonempty Z'.carrier := ⟨T' (0, 1)⟩
  obtain ⟨k', hk', hk'h⟩ := e'.exists_inverse
  let A : TopologicalSpace.Opens Z.carrier := ⟨(sphereCore G)ᶜ, hGT.isClosed_core.isOpen_compl⟩
  let A' : TopologicalSpace.Opens Z'.carrier :=
    ⟨(sphereCore G')ᶜ, hG'T.isClosed_core.isOpen_compl⟩
  let U : TopologicalSpace.Opens A :=
    ⟨Subtype.val ⁻¹' (circleCore T)ᶜ,
      e.circleTube.isClosed_core.isOpen_compl.preimage continuous_subtype_val⟩
  have hF' : ∀ x : A, x.1 ∉ circleCore T → h x ∉ sphereCore F' := fun x hx => by
    rintro ⟨q, hq, hqe⟩
    exact x.2 ⟨q, hq, e.injOn (hG q).1 hx ((hG q).2.trans hqe)⟩
  have hk'A : ∀ x : A, x.1 ∉ circleCore T → k' (h x) ∈ A' := fun x hx => by
    rintro ⟨q, hq, hqe⟩
    refine e.apply_notMem hx ⟨q, hq, ?_⟩
    rw [← (hG' q).2, hqe]
    exact (hk' _ (hF' x hx)).2.1
  have hT'A : ∀ p, T' p ∈ A' := fun p => by
    rintro ⟨⟨s, v⟩, -, hq⟩
    have hp : p.1 ≠ 0 := fun h0 => (hG' (s, v)).1 (hq ▸ e'.circleTube.mem_core_iff.2 h0)
    have := e'.map_tube p.1 hp p.2
    rw [Prod.mk.eta, ← hq, (hG' _).2] at this
    exact disjoint_left.1 hd ⟨_, this⟩ (mem_range_self _)
  have : Nonempty A' := ⟨⟨T' (0, 1), hT'A _⟩⟩
  have : Nonempty A := ⟨⟨T (0, 1), fun ⟨q, _, hq⟩ =>
    (hG q).1 (hq ▸ e.circleTube.mem_core_iff.2 rfl)⟩⟩
  classical
  let σ : A → A' := fun x =>
    if hx : x.1 ∉ circleCore T then ⟨k' (h x), hk'A x hx⟩ else Classical.arbitrary A'
  have hσv : ∀ x : A, x ∈ U → (σ x : Z'.carrier) = k' (h x) := fun x hx =>
    congrArg Subtype.val (dif_pos hx)
  have hσd : ∀ x : A, x ∈ U → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ σ x := fun x hx => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val A' (σ x))
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_
        (eventually_of_mem (U.isOpen.mem_nhds hx) fun z hz => (hσv z hz).symm))
    exact IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_subtype_val A x)
      (IsLocalDiffeomorphAt.comp _ _ (e.isLocalDiffeomorphAt _ hx) (hk' _ (hF' x hx)).2.2.1)
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U σ
    (fun x hx y hy hxy => Subtype.ext (e.injOn hx hy (by
      have := congrArg h' ((hσv x hx).symm.trans ((congrArg Subtype.val hxy).trans (hσv y hy)))
      rwa [(hk' _ (hF' x hx)).2.1, (hk' _ (hF' y hy)).2.1] at this))) hσd
  have hmemV : ∀ y : A', y.1 ∉ circleCore T' → y ∈ D.V := fun y hy => by
    have hyF : h' y ∉ sphereCore F := by
      rintro ⟨q, hq, hqe⟩
      exact y.2 ⟨q, hq, e'.injOn (hG' q).1 hy ((hG' q).2.trans hqe)⟩
    obtain ⟨z, hz, hzy⟩ := e.exists_apply_eq hyF
    have hzA : z ∈ A := by
      rintro ⟨q, hq, rfl⟩
      exact e'.apply_notMem hy ⟨q, hq, (hG q).2.symm.trans hzy⟩
    refine (hDV.symm.subset : _ ⊆ (D.V : Set A')) ⟨⟨z, hzA⟩, hz, Subtype.ext ?_⟩
    rw [hσv _ hz, hzy, hk'h _ hy]
  have hV : ∀ y : A', y ∈ D.V → y.1 ∉ circleCore T' := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hDV.subset hy
    rw [hσv x hx]
    exact (hk' _ (hF' x hx)).1
  have hD1 : D.IsSmooth (𝓡∂ 4) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have := Manifold.OpenGluing.isManifold hD
  have : IsManifold (𝓡∂ 4) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  -- the two tubes separate the two circles
  have : T2Space D.Space := D.t2Space fun x y hx hy => by
    have hxc : x.1 ∈ circleCore T := of_not_not fun hn => hx (hDU ▸ hn)
    have hyc : y.1 ∈ circleCore T' := of_not_not fun hn => hy (hmemV y hn)
    refine ⟨Subtype.val ⁻¹' range T, Subtype.val ⁻¹' range T',
      e.circleTube.isOpen_range.preimage continuous_subtype_val,
      e'.circleTube.isOpen_range.preimage continuous_subtype_val, image_subset_range _ _ hxc,
      image_subset_range _ _ hyc, ?_⟩
    rintro x' ⟨⟨a, θ⟩, hp⟩ hx' ⟨⟨b, φ⟩, hp'⟩
    have hx'' : x'.1 ∉ circleCore T := by rw [hDU] at hx'; exact hx'
    have ha : a ≠ 0 := fun h0 => hx'' (hp ▸ e.circleTube.mem_core_iff.2 h0)
    rw [hDσ, hσv x' hx''] at hp'
    have hb : b ≠ 0 := fun h0 =>
      (hk' _ (hF' x' hx'')).1 (hp' ▸ e'.circleTube.mem_core_iff.2 h0)
    have := congrArg h' hp'
    rw [(hk' _ (hF' x' hx'')).2.1, ← hp, e.map_tube a ha θ, e'.map_tube b hb φ] at this
    exact disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, this⟩
  -- compactness
  have hlt : IsOpen {q : SphereModel | ‖q.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have : CompactSpace D.Space := by
    refine D.compactSpace (K₁ := Subtype.val ⁻¹' (G '' {q | ‖q.2‖ < 1})ᶜ)
      (K₂ := Subtype.val ⁻¹' (G' '' {q | ‖q.2‖ < 1})ᶜ) ?_ ?_ (fun x => ?_) fun y => ?_
    · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact (hGT.isOpenEmbedding.isOpenMap _ hlt).isClosed_compl.isCompact
      · exact fun z hz => ⟨⟨z, fun ⟨q, (hq : q.2 = 0), hqe⟩ => hz ⟨q, by simp [hq], hqe⟩⟩, rfl⟩
    · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact (hG'T.isOpenEmbedding.isOpenMap _ hlt).isClosed_compl.isCompact
      · exact fun z hz => ⟨⟨z, fun ⟨q, (hq : q.2 = 0), hqe⟩ => hz ⟨q, by simp [hq], hqe⟩⟩, rfl⟩
    · by_cases hx : x.1 ∈ G '' {q | ‖q.2‖ < 1}
      · obtain ⟨q, -, hq⟩ := hx
        have hxc : x.1 ∉ circleCore T := hq ▸ (hG q).1
        refine Or.inr ⟨hDU ▸ hxc, fun hn => ?_⟩
        rw [hDσ, hσv x hxc, ← hq, (hG q).2] at hn
        obtain ⟨q', -, hq'⟩ := hn
        have := congrArg h' hq'
        rw [(hG' q').2, (hk' _ fun hc => hF' x hxc (by rw [← hq, (hG q).2]; exact hc)).2.1] at this
        exact disjoint_left.1 hd ⟨_, this⟩ (mem_range_self _)
      · exact Or.inl hx
    · by_cases hy : y.1 ∈ G' '' {q | ‖q.2‖ < 1}
      · obtain ⟨q, -, hq⟩ := hy
        have hyc : y.1 ∉ circleCore T' := hq ▸ (hG' q).1
        have hyV := hmemV y hyc
        refine Or.inr ⟨hyV, fun hn => ?_⟩
        obtain ⟨q', -, hq'⟩ := hn
        have hτ := D.τ_mem y hyV
        rw [hDU] at hτ
        have := congrArg Subtype.val (D.σ_τ y hyV)
        rw [hDσ, hσv _ hτ, ← hq', (hG q').2] at this
        have h2 := congrArg h' this
        rw [← hq, (hG' q).2, (hk' _ fun hc => hF' _ hτ
          (by rw [← hq', (hG q').2]; exact hc)).2.1] at h2
        exact disjoint_left.1 hd ⟨_, h2.symm⟩ (mem_range_self _)
      · exact Or.inl hy
  obtain ⟨oW, hol, hor⟩ := Manifold.OpenGluing.exists_orientation hD1
    (Z.orientation.restrictOpens A) (Z'.orientation.restrictOpens A') fun x hx => by
      rw [hDU] at hx
      rw [hDσ]
      have hk := hk' _ (hF' x hx)
      have hd1 := e.isLocalDiffeomorphAt _ hx
      have hdv : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (Subtype.val : A → Z.carrier) x :=
        Manifold.isLocalDiffeomorph_subtype_val A x
      refine Manifold.Orientation.PreservesAt.of_comp_left
        (g := (Subtype.val : A' → Z'.carrier)) (Z'.orientation.restrictOpens_preserves A' (σ x)) ?_
        ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A' (σ x)).mdifferentiableAt (by simp))
        ((hσd x hx).mdifferentiableAt (by simp))
      refine (Manifold.Orientation.PreservesAt.comp (g := k' ∘ h)
        (f := (Subtype.val : A → Z.carrier))
        (Manifold.Orientation.PreservesAt.comp hk.2.2.2 (e.preservesAt _ hx)
          (hk.2.2.1.mdifferentiableAt (by simp)) (hd1.mdifferentiableAt (by simp)))
        (Z.orientation.restrictOpens_preserves A x)
        ((IsLocalDiffeomorphAt.comp _ _ hd1 hk.2.2.1).mdifferentiableAt (by simp))
        (hdv.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
      exact eventually_of_mem (U.isOpen.mem_nhds hx) fun z hz => (hσv z hz).symm
  have hA : ∀ x : A, x ∉ (𝓡∂ 4).boundary A := fun x hx =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1
      (((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A x).isInteriorPoint_iff (by simp)).2
        BoundarylessManifold.isInteriorPoint) hx
  have hA' : ∀ x : A', x ∉ (𝓡∂ 4).boundary A' := fun x hx =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1
      (((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A' x).isInteriorPoint_iff (by simp)).2
        BoundarylessManifold.isInteriorPoint) hx
  have : BoundarylessManifold (𝓡∂ 4) D.Space := ⟨fun w => by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hw => ?_
    have hw' : w ∈ (𝓡∂ 4).boundary D.Space := hw
    rw [Manifold.OpenGluing.boundary_eq hD (by simp)] at hw'
    rcases hw' with ⟨x, hx, -⟩ | ⟨x, hx, -⟩
    exacts [hA x hx, hA' x hx]⟩
  let W : ClosedFour := BordismB.ofClosed D.Space oW
  let i : Z.carrier → W.carrier :=
    extend (Subtype.val : A → Z.carrier) D.inl fun _ => D.inl (Classical.arbitrary A)
  let i' : Z'.carrier → W.carrier :=
    extend (Subtype.val : A' → Z'.carrier) D.inr fun _ => D.inl (Classical.arbitrary A)
  have hi : ∀ x : A, i x = D.inl x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hi' : ∀ y : A', i' y = D.inr y := fun y => Subtype.val_injective.extend_apply _ _ y
  have hid : ∀ x ∉ sphereCore G, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ i x ∧
      Z.orientation.PreservesAt W.orientation i x := fun x hx => by
    have hdi : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ i x :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (j := (Subtype.val : A → Z.carrier)) (w := ⟨x, hx⟩)
        (Manifold.isLocalDiffeomorph_subtype_val A _)
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _) (Eventually.of_forall hi)
    exact ⟨hdi, Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : A → Z.carrier))
      (w := ⟨x, hx⟩) (Z.orientation.restrictOpens_preserves A _)
      (by rw [show i ∘ Subtype.val = D.inl from funext hi]; exact hol _)
      (hdi.mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A _).mdifferentiableAt (by simp))⟩
  have hid' : ∀ x ∉ sphereCore G', IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ i' x ∧
      Z'.orientation.PreservesAt W.orientation i' x := fun x hx => by
    have hdi : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ i' x :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (j := (Subtype.val : A' → Z'.carrier)) (w := ⟨x, hx⟩)
        (Manifold.isLocalDiffeomorph_subtype_val A' _)
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _) (Eventually.of_forall hi')
    exact ⟨hdi, Manifold.Orientation.PreservesAt.of_comp_right
      (j := (Subtype.val : A' → Z'.carrier))
      (w := ⟨x, hx⟩) (Z'.orientation.restrictOpens_preserves A' _)
      (by rw [show i' ∘ Subtype.val = D.inr from funext hi']; exact hor _)
      (hdi.mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A' _).mdifferentiableAt (by simp))⟩
  refine ⟨W, fun p => i' (T' p), i, i', fun p => rfl,
    e'.circleTube.comp (fun p => (hid' _ (hT'A p)).1) (fun p => (hid' _ (hT'A p)).2)
      fun x hx y hy hxy => ?_, hid, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, hid',
    fun w => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact congrArg Subtype.val (D.inr_injective (a₁ := ⟨_, hT'A p⟩) (a₂ := ⟨_, hT'A q⟩)
      (by rw [← hi', ← hi']; exact hxy))
  · exact congrArg Subtype.val (D.inl_injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (by rw [← hi, ← hi]; exact hxy))
  · exact congrArg Subtype.val (D.inr_injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (by rw [← hi', ← hi']; exact hxy))
  · obtain ⟨x | y, rfl⟩ := D.surjective_proj w
    exacts [Or.inl ⟨x, x.2, hi x⟩, Or.inr ⟨y, y.2, hi' y⟩]
  · rw [hi ⟨x, hx⟩, hi' ⟨y, hy⟩]
    refine D.inl_eq_inr_iff.trans ?_
    rw [hDU, hDσ]
    constructor
    · rintro ⟨hxc, hxy⟩
      have := congrArg Subtype.val hxy
      rw [hσv _ hxc] at this
      change k' (h x) = y at this
      refine ⟨hxc, this ▸ (hk' _ (hF' ⟨x, hx⟩ hxc)).1, ?_⟩
      rw [← this]
      exact (hk' _ (hF' ⟨x, hx⟩ hxc)).2.1.symm
    · rintro ⟨hxc, hyc, hxy⟩
      refine ⟨hxc, Subtype.ext ?_⟩
      rw [hσv ⟨x, hx⟩ hxc]
      show k' (h x) = y
      rw [hxy, hk'h y hyc]

/-- The exchange of the glued manifold with the first of the two surgered ones. -/
private theorem isExchange_doubled {W : ClosedFour} (e : IsExchange Z M T F h)
    (e' : IsExchange Z' M T' F' h') {G : SphereModel → Z.carrier} {G' : SphereModel → Z'.carrier}
    (hG : ∀ q, G q ∉ circleCore T ∧ h (G q) = F' q) (hGT : IsSphereTube Z G)
    (hG' : ∀ q, G' q ∉ circleCore T' ∧ h' (G' q) = F q)
    {V' : CircleModel → W.carrier} {i : Z.carrier → W.carrier} {i' : Z'.carrier → W.carrier}
    (hV' : ∀ p, V' p = i' (T' p)) (hV : IsCircleTube W V')
    (hid : ∀ x ∉ sphereCore G, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ i x ∧
      Z.orientation.PreservesAt W.orientation i x)
    (hinj : InjOn i (sphereCore G)ᶜ)
    (hT' : ∀ p, T' p ∉ sphereCore G')
    (hcov : ∀ w, (∃ x ∉ sphereCore G, i x = w) ∨ ∃ y ∉ sphereCore G', i' y = w)
    (hiff : ∀ x ∉ sphereCore G, ∀ y ∉ sphereCore G', i x = i' y ↔
      x ∉ circleCore T ∧ y ∉ circleCore T' ∧ h x = h' y) :
    ∃ g : W.carrier → Z.carrier, IsExchange W Z V' G g ∧ ∀ x ∉ sphereCore G, g (i x) = x := by
  have : Nonempty Z.carrier := ⟨T (0, 1)⟩
  let g := invFunOn i (sphereCore G)ᶜ
  have hgi : ∀ x ∉ sphereCore G, g (i x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hrange : i '' (sphereCore G)ᶜ = (circleCore V')ᶜ := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨p, hp, hpe⟩
      rw [hV'] at hpe
      exact ((hiff x hx _ (hT' p)).1 hpe.symm).2.1 ⟨p, hp, rfl⟩
    · intro hw
      rcases hcov w with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨x, hx, rfl⟩
      have hyc : y ∉ circleCore T' := fun ⟨p, hp, hpe⟩ =>
        hw ⟨p, hp, (hV' p).trans (congrArg i' hpe)⟩
      have hyF : h' y ∉ sphereCore F := fun ⟨q, hq, hqe⟩ =>
        hy ⟨q, hq, e'.injOn (hG' q).1 hyc ((hG' q).2.trans hqe)⟩
      obtain ⟨x, hx, hxe⟩ := e.exists_apply_eq hyF
      have hxG : x ∉ sphereCore G := by
        rintro ⟨q, hq, rfl⟩
        exact e'.apply_notMem hyc ⟨q, hq, (hG q).2.symm.trans hxe⟩
      exact ⟨x, hxG, (hiff x hxG y hy).2 ⟨hx, hyc, hxe⟩⟩
  have hg : ∀ w ∉ circleCore V', g w ∉ sphereCore G ∧ i (g w) = w := fun w hw => by
    have : w ∈ i '' (sphereCore G)ᶜ := by rwa [hrange]
    exact ⟨invFunOn_mem this, invFunOn_eq this⟩
  have hgd : ∀ w ∉ circleCore V', IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g w ∧
      W.orientation.PreservesAt Z.orientation g w := fun w hw => by
    obtain ⟨h1, h2⟩ := hg w hw
    have hev : g ∘ i =ᶠ[𝓝 (g w)] id :=
      eventually_of_mem (hGT.isClosed_core.isOpen_compl.mem_nhds h1) fun z hz => hgi z hz
    have hd := Manifold.isLocalDiffeomorphAt_of_comp_right (hid _ h1).1
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞).isLocalDiffeomorph (g w)) hev.symm)
    have ho := Manifold.Orientation.PreservesAt.of_comp_right (hid _ h1).2
      ((Z.orientation.preservesAt_id (g w)).congr_of_eventuallyEq hev.symm)
      (hd.contMDiffAt.mdifferentiableAt (by simp))
      ((hid _ h1).1.contMDiffAt.mdifferentiableAt (by simp))
    rw [h2] at hd ho
    exact ⟨hd, ho⟩
  refine ⟨g, ⟨hV, hGT, fun w hw => (hgd w hw).1, fun w hw => (hgd w hw).2, ?_, ?_,
    fun a ha θ => ?_⟩, hgi⟩
  · exact fun v hv w hw hvw => (hg v hv).2.symm.trans ((congrArg i hvw).trans (hg w hw).2)
  · rw [← hrange, image_image]
    exact (image_congr fun x hx => hgi x hx).trans (image_id _)
  · set q : SphereModel := (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)
    have hq : G q ∉ sphereCore G := fun hc => ha <| norm_eq_zero.1 <| by
      have h0 : ‖a‖ • circleVector θ = 0 := hGT.mem_core_iff.1 hc
      have := norm_smul_circleVector ‖a‖ θ
      rwa [h0, norm_zero, abs_norm, eq_comm] at this
    have hc : T' (a, θ) ∉ circleCore T' := fun hc => ha (e'.circleTube.mem_core_iff.1 hc)
    have : i (G q) = i' (T' (a, θ)) :=
      (hiff _ hq _ (hT' _)).2 ⟨(hG q).1, hc, (hG q).2.trans (e'.map_tube a ha θ).symm⟩
    rw [hV', ← this]
    exact hgi _ hq

/-- The sphere tube of one exchange read through the other. -/
private theorem exists_transported (e : IsExchange Z M T F h) (hF' : IsSphereTube M F')
    (hd : Disjoint (range F) (range F')) :
    ∃ G, IsSphereTube Z G ∧ ∀ q, G q ∉ circleCore T ∧ h (G q) = F' q := by
  have : Nonempty Z.carrier := ⟨T (0, 1)⟩
  obtain ⟨k, hk, -⟩ := e.exists_inverse
  have hF : ∀ q, F' q ∉ sphereCore F := fun q hq =>
    disjoint_left.1 hd (image_subset_range _ _ hq) (mem_range_self q)
  exact ⟨k ∘ F', hF'.comp (fun q => (hk _ (hF q)).2.2.1) (fun q => (hk _ (hF q)).2.2.2)
    (by rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq; rw [← (hk _ (hF p)).2.1, hpq, (hk _ (hF q)).2.1]),
    fun q => ⟨(hk _ (hF q)).1, (hk _ (hF q)).2.1⟩⟩

/-- **Surgery on both spheres.**  For sphere tubes with disjoint ranges there is a manifold with
two circle tubes which is exchanged with each surgered manifold along the other sphere. -/
theorem IsExchange.exists_doubled (e : IsExchange Z M T F h) (e' : IsExchange Z' M T' F' h')
    (hd : Disjoint (range F) (range F')) :
    ∃ (W : ClosedFour) (V V' : CircleModel → W.carrier) (G : SphereModel → Z.carrier)
      (G' : SphereModel → Z'.carrier) (g : W.carrier → Z.carrier) (g' : W.carrier → Z'.carrier),
      IsExchange W Z V' G g ∧ IsExchange W Z' V G' g' ∧ Disjoint (range V) (range V') ∧
      (∀ p, g (V p) = T p) ∧ (∀ p, g' (V' p) = T' p) ∧
      (∀ w, w ∉ circleCore V → w ∉ circleCore V' → h (g w) = h' (g' w)) := by
  obtain ⟨G, hGT, hG⟩ := exists_transported e e'.sphereTube hd
  obtain ⟨G', hG'T, hG'⟩ := exists_transported e' e.sphereTube hd.symm
  obtain ⟨W, V', i, i', hV', hVt, hid, hinj, hinj', hid', hcov, hiff⟩ :=
    exists_doubled_aux e e' hG hG' hGT hG'T hd
  have hTG : ∀ p, T p ∉ sphereCore G := by
    rintro p ⟨q, -, hq⟩
    have hp : p.1 ≠ 0 := fun h0 => (hG q).1 (hq ▸ e.circleTube.mem_core_iff.2 h0)
    have := e.map_tube p.1 hp p.2
    rw [Prod.mk.eta, ← hq, (hG q).2] at this
    exact disjoint_left.1 hd ⟨_, this.symm⟩ (mem_range_self _)
  have hTG' : ∀ p, T' p ∉ sphereCore G' := by
    rintro p ⟨q, -, hq⟩
    have hp : p.1 ≠ 0 := fun h0 => (hG' q).1 (hq ▸ e'.circleTube.mem_core_iff.2 h0)
    have := e'.map_tube p.1 hp p.2
    rw [Prod.mk.eta, ← hq, (hG' q).2] at this
    exact disjoint_left.1 hd (mem_range_self _) ⟨_, this.symm⟩
  obtain ⟨g, hg, hgi⟩ := isExchange_doubled e e' hG hGT hG' hV' hVt hid hinj hTG' hcov hiff
  let V : CircleModel → W.carrier := fun p => i (T p)
  have hVc : IsCircleTube W V := e.circleTube.comp (fun p => (hid _ (hTG p)).1)
    (fun p => (hid _ (hTG p)).2) (hinj.mono (range_subset_iff.2 fun p => hTG p))
  obtain ⟨g', hg', hgi'⟩ := isExchange_doubled e' e hG' hG'T hG (V' := V) (fun p => rfl) hVc hid'
    hinj' hTG (fun w => (hcov w).symm) fun y hy x hx => by
      rw [eq_comm, hiff x hx y hy]
      exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩
  refine ⟨W, V, V', G, G', g, g', hg, hg', disjoint_left.2 ?_, fun p => hgi _ (hTG p),
    fun p => (congrArg g' (hV' p)).trans (hgi' _ (hTG' p)), fun w hw hw' => ?_⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    rw [hV'] at hq
    obtain ⟨h1, h2, h3⟩ := (hiff _ (hTG p) _ (hTG' q)).1 hq.symm
    have hp : p.1 ≠ 0 := fun h0 => h1 (e.circleTube.mem_core_iff.2 h0)
    have hq' : q.1 ≠ 0 := fun h0 => h2 (e'.circleTube.mem_core_iff.2 h0)
    rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), e.map_tube _ hp, e'.map_tube _ hq'] at h3
    exact disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, h3.symm⟩
  · rcases hcov w with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · have hxc : x ∉ circleCore T := fun ⟨p, hp, hpx⟩ => hw ⟨p, hp, congrArg i hpx⟩
      obtain ⟨y, hyc, hxy⟩ := e'.exists_apply_eq (y := h x) fun ⟨q, hq, hqe⟩ =>
        hx ⟨q, hq, e.injOn (hG q).1 hxc ((hG q).2.trans hqe)⟩
      have hy : y ∉ sphereCore G' := by
        rintro ⟨q, hq, rfl⟩
        exact e.apply_notMem hxc ⟨q, hq, (hG' q).2.symm.trans hxy⟩
      rw [hgi x hx, (hiff x hx y hy).2 ⟨hxc, hyc, hxy.symm⟩, hgi' y hy, hxy]
    · have hyc : y ∉ circleCore T' := fun ⟨p, hp, hpy⟩ =>
        hw' ⟨p, hp, (hV' p).trans (congrArg i' hpy)⟩
      obtain ⟨x, hxc, hxy⟩ := e.exists_apply_eq (y := h' y) fun ⟨q, hq, hqe⟩ =>
        hy ⟨q, hq, e'.injOn (hG' q).1 hyc ((hG' q).2.trans hqe)⟩
      have hx : x ∉ sphereCore G := by
        rintro ⟨q, hq, rfl⟩
        exact e'.apply_notMem hyc ⟨q, hq, (hG q).2.symm.trans hxy⟩
      rw [hgi' y hy, ← (hiff x hx y hy).2 ⟨hxc, hyc, hxy⟩, hgi x hx, hxy]

end HandleCalculus.Wall

end
