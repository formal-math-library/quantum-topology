/-
Images of tracks under isomorphisms of G-graphs.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement

/-!
# Images of tracks

An isomorphism of `G`-graphs carries the points closely above a stratum to points above the image of
the stratum.  So every track has an image, and only one.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.Iso.eventually_mem_above`: the image of what is above a stratum.
* `FurtherTheory.GraphHQFT.GGraph.Iso.exists_mapsTrack`, `mapsTrack_unique`: images of tracks.
-/

open Set Filter Topology CategoryTheory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- A map that is flat on a part of the plane and rises along the third coordinate carries points
above this part to points above the plane. -/
theorem eventually_pos {ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {a : ℝ × ℝ × ℝ}
    (ha : a.2.2 = 0) (hψ : HasStrictFDerivAt ψ D a) (hD : 0 < (D (0, 0, 1)).2.2)
    {s : Set (ℝ × ℝ × ℝ)} (hs : ∀ᶠ p in 𝓝 a, p ∈ s → (ψ p).2.2 = 0) :
    ∀ᶠ p in 𝓝 a, (p.1, p.2.1, (0 : ℝ)) ∈ s → 0 < p.2.2 → 0 < (ψ p).2.2 := by
  have hc : Tendsto (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (0 : ℝ))) (𝓝 a) (𝓝 a) := by
    refine (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (0 : ℝ))).tendsto' _ _ ?_
    rw [← ha]
  have h := (hψ.isLittleO.comp_tendsto (tendsto_id.prodMk_nhds hc)).def (half_pos hD)
  filter_upwards [h, hc.eventually hs] with p hp hps hs' h0
  have h₁ : p - (p.1, p.2.1, 0) = p.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  have h₂ := (norm_snd_le _).trans ((norm_snd_le _).trans hp)
  have h₃ : ‖((0, 0, 1) : ℝ × ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  simp only [Function.comp_apply, id_eq, h₁, map_smul, norm_smul, h₃, mul_one, Prod.snd_sub,
    Prod.smul_snd, hps hs', Real.norm_eq_abs, abs_of_pos h0, smul_eq_mul, sub_zero] at h₂
  have h₄ := (abs_le.1 h₂).1
  nlinarith

theorem sameRay_congr {E : Type*} [AddCommMonoid E] [Module ℝ E] {u v u' v' : E} (hu : u = u')
    (hv : v = v') (h : SameRay ℝ u v) : SameRay ℝ u' v' :=
  hu ▸ hv ▸ h

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {V : Type*} [TopologicalSpace V] [ChartedSpace H V]

theorem mfderiv_line {φ : ℝ × ℝ × ℝ → W} {b : ℝ × ℝ × ℝ} (hb : b.2.2 = 0)
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) J φ b) :
    (mfderiv 𝓘(ℝ, ℝ) J (fun z => φ (b.1, b.2.1, z)) 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J φ b (0, 0, 1) : E) := by
  obtain ⟨b₁, b₂, b₃⟩ := b
  obtain rfl : b₃ = 0 := hb
  have hl : HasFDerivAt (fun z : ℝ => (b₁, b₂, z))
      (ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 1) : ℝ × ℝ × ℝ)) 0 :=
    ((hasDerivAt_const (0 : ℝ) b₁).prodMk ((hasDerivAt_const (0 : ℝ) b₂).prodMk
      (hasDerivAt_id (0 : ℝ)))).hasFDerivAt
  have h := (HasMFDerivAt.comp (0 : ℝ) (g := φ) hφ.hasMFDerivAt hl.hasMFDerivAt).mfderiv
  exact (congrArg (fun D : ℝ →L[ℝ] E => D 1) h).trans
    (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J φ (b₁, b₂, 0) : ℝ × ℝ × ℝ →L[ℝ] E)
      (ContinuousLinearMap.toSpanSingleton_apply_one ℝ ((0, 0, 1) : ℝ × ℝ × ℝ)))

/-- Let `f` carry the point at the place `a` of the embedded box `T` to that at the place `q` of the
box `T'`, the direction of the third coordinate to its direction, and a part `s` of the plane into
the plane.  Then it carries the points closely above this part to points above the plane. -/
theorem eventually_exists_above {T : ℝ × ℝ × ℝ → W} {T' : ℝ × ℝ × ℝ → V} {f : W → V}
    {a q : ℝ × ℝ × ℝ} (ha : a.2.2 = 0) (hq : q.2.2 = 0)
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ T a)
    (hT' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ T' q)
    (hf : IsLocalDiffeomorphAt J J ∞ f (T a)) (h : f (T a) = T' q)
    (hr : SameRay ℝ (mfderiv 𝓘(ℝ, ℝ) J (fun z => f (T (a.1, a.2.1, z))) 0 1 : E)
      (mfderiv 𝓘(ℝ, ℝ) J (fun z => T' (q.1, q.2.1, z)) 0 1 : E))
    {s N₀ : Set (ℝ × ℝ × ℝ)} (hN₀ : N₀ ∈ 𝓝 q)
    (hs : ∀ p ∈ s, ∀ p' ∈ N₀, f (T p) = T' p' → p'.2.2 = 0) {N : Set (ℝ × ℝ × ℝ)} (hN : N ∈ 𝓝 q) :
    ∀ᶠ p in 𝓝 a, (p.1, p.2.1, (0 : ℝ)) ∈ s → 0 < p.2.2 →
      ∃ p' ∈ N, 0 < p'.2.2 ∧ f (T p) = T' p' := by
  let g := hT'.localInverse
  let ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => g (f (T p))
  have hfT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (f ∘ T) a := hT.comp J V hf
  have hg : IsLocalDiffeomorphAt J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g (f (T a)) :=
    h ▸ hT'.localInverse_isLocalDiffeomorphAt
  have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ψ a :=
    hfT.comp 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) hg
  have hψa : ψ a = q := by
    simp only [ψ, h]
    exact hT'.localInverse_left_inv hT'.localInverse_mem_target
  have hD : HasStrictFDerivAt ψ (fderiv ℝ ψ a) a :=
    (contMDiffAt_iff_contDiffAt.1 hψ.contMDiffAt).hasStrictFDerivAt (by simp)
  have hpos : 0 < (fderiv ℝ ψ a (0, 0, 1)).2.2 := by
    let L : E →L[ℝ] ℝ × ℝ × ℝ := mfderiv J 𝓘(ℝ, ℝ × ℝ × ℝ) g (f (T a))
    let A : ℝ × ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J (f ∘ T) a
    let B : ℝ × ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J T' q
    have h₁ : L.comp A = fderiv ℝ ψ a := by
      rw [← mfderiv_eq_fderiv]
      exact (mfderiv_comp (I' := J) a (hg.mdifferentiableAt (by simp))
        (hfT.mdifferentiableAt (by simp))).symm
    have h₂ : L.comp B = .id ℝ (ℝ × ℝ × ℝ) := by
      have h₆ := mfderiv_comp (I' := J) q (g := g) (h ▸ hg.mdifferentiableAt (by simp))
        (hT'.mdifferentiableAt (by simp))
      rw [(hT'.localInverse_eventuallyEq_left).mfderiv_eq, mfderiv_id, ← h] at h₆
      exact h₆.symm
    have h₃ : SameRay ℝ (A (0, 0, 1)) (B (0, 0, 1)) := sameRay_congr
      (mfderiv_line (J := J) ha (hfT.mdifferentiableAt (by simp)))
      (mfderiv_line (J := J) hq (hT'.mdifferentiableAt (by simp))) hr
    have h₄ : SameRay ℝ (fderiv ℝ ψ a (0, 0, 1)) (0, 0, 1) := sameRay_congr
      (congrArg (fun D : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => D (0, 0, 1)) h₁)
      (congrArg (fun D : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => D (0, 0, 1)) h₂) (h₃.map L.toLinearMap)
    have h₅ : fderiv ℝ ψ a (0, 0, 1) ≠ 0 := by
      intro h0
      have h₆ : ((0, 0, 1) : ℝ × ℝ × ℝ) = 0 :=
        (hψ.mfderivToContinuousLinearEquiv (by simp)).injective
          ((congrArg (fun D : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => D (0, 0, 1)) mfderiv_eq_fderiv).trans
            (h0.trans (map_zero _).symm))
      simp at h₆
    obtain ⟨r, hr, h⟩ := h₄.exists_pos_left h₅ (by simp)
    have h := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
    simp only [Prod.smul_snd, smul_eq_mul] at h
    exact (pos_iff_pos_of_mul_pos (one_pos.trans_eq h.symm)).1 hr
  have hev : ∀ᶠ p in 𝓝 a, f (T p) = T' (ψ p) := by
    have h₁ : Tendsto (f ∘ T) (𝓝 a) (𝓝 (T' q)) := h ▸ hfT.contMDiffAt.continuousAt
    filter_upwards [h₁.eventually (hT'.localInverse.open_source.mem_nhds
      hT'.localInverse_mem_source)] with p hp
    exact (hT'.localInverse_right_inv hp).symm
  have hcont : Tendsto ψ (𝓝 a) (𝓝 q) := hψa ▸ hψ.contMDiffAt.continuousAt
  have h₀ : ∀ᶠ p in 𝓝 a, p ∈ s → (ψ p).2.2 = 0 := by
    filter_upwards [hev, hcont.eventually hN₀] with p hp hp' hps using hs p hps _ hp' hp
  filter_upwards [eventually_pos ha hD hpos h₀, hev, hcont.eventually hN] with p hp hp' hpN hps hz
  exact ⟨ψ p, hpN, hp hps hz, hp'⟩

end Local

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The places above a stratum in its box. -/
def upper : Set (ℝ × ℝ × ℝ) :=
  {p ∈ box | 0 < p.2.2}

theorem convex_upper : Convex ℝ upper :=
  convex_box.inter ((convex_Ioi (0 : ℝ)).linear_preimage
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem isCompact_box : IsCompact box :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

section Convex

variable {T : ℝ × ℝ × ℝ → W.W} {B K : Set (ℝ × ℝ × ℝ)} {x y : ↥Γ.supportᶜ}

/-- Points off the graph in the image of a convex set are joined in this image. -/
theorem exists_path_of_convex (hT : ContinuousOn T K) (hK : Convex ℝ K)
    (hS : ∀ p ∈ K, T p ∈ Γ.supportᶜ) (hx : (x : W.W) ∈ T '' K) (hy : (y : W.W) ∈ T '' K) :
    ∃ ρ : Path x y, ∀ s, (ρ s : W.W) ∈ T '' K := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqy⟩ := hy
  have hl : ∀ s : I, AffineMap.lineMap p q (s : ℝ) ∈ K := fun s => hK.lineMap_mem hp hq s.2
  exact ⟨⟨⟨fun s => ⟨T (AffineMap.lineMap p q (s : ℝ)), hS _ (hl s)⟩,
    (hT.comp_continuous (by fun_prop) hl).subtype_mk _⟩, Subtype.ext (by simpa using hpx),
    Subtype.ext (by simpa using hqy)⟩, fun s => ⟨_, hl s, rfl⟩⟩

/-- Paths in the embedded image of a convex set with the same ends are homotopic off the graph. -/
theorem homotopic_of_convex (hB : IsCompact B) (hT : ContinuousOn T B) (hi : InjOn T B)
    (hK : Convex ℝ K) (hKB : K ⊆ B) (hS : ∀ p ∈ K, T p ∈ Γ.supportᶜ) (α β : Path x y)
    (hα : ∀ s, (α s : W.W) ∈ T '' K) (hβ : ∀ s, (β s : W.W) ∈ T '' K) : α.Homotopic β := by
  let l : K → ↥Γ.supportᶜ := fun p => ⟨T p, hS p p.2⟩
  have hj : IsEmbedding l := by
    have hc : CompactSpace B := isCompact_iff_compactSpace.1 hB
    have h : IsClosedEmbedding fun p : B => T p :=
      (continuousOn_iff_continuous_domRestrict.1 hT).isClosedEmbedding (injOn_iff_injective.1 hi)
    exact (h.isEmbedding.comp (IsEmbedding.inclusion hKB)).codRestrict _ _
  have hl : ∀ γ : Path x y, (∀ s, (γ s : W.W) ∈ T '' K) → ∃ γ' : C(I, K), ∀ s, l (γ' s) = γ s := by
    intro γ hγ
    choose p hp hpγ using hγ
    refine ⟨⟨fun s => ⟨p s, hp s⟩, hj.continuous_iff.2 ?_⟩, fun s => Subtype.ext (hpγ s)⟩
    exact γ.continuous.congr fun s => (Subtype.ext (hpγ s)).symm
  obtain ⟨α', hα'⟩ := hl α hα
  obtain ⟨β', hβ'⟩ := hl β hβ
  have h₀ : β' 0 = α' 0 := hj.injective (by rw [hα', hβ', α.source, β.source])
  have h₁ : β' 1 = α' 1 := hj.injective (by rw [hα', hβ', α.target, β.target])
  have : ContractibleSpace K := hK.contractibleSpace ⟨α' 0, (α' 0).2⟩
  have h : (⟨α', rfl, rfl⟩ : Path (α' 0) (α' 1)).Homotopic ⟨β', h₀, h₁⟩ :=
    SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨H⟩ := h.map ⟨l, hj.continuous⟩
  exact ⟨ContinuousMap.HomotopyRel.cast H (ContinuousMap.ext hα') (ContinuousMap.ext hβ')⟩

end Convex

/-- Two paths above a stratum with the same ends are homotopic off the graph. -/
theorem homotopic_of_above (e : Γ.Stratum) {x y : ↥Γ.supportᶜ} (α β : Path x y)
    (hα : ∀ s, (α s : W.W) ∈ Γ.above e) (hβ : ∀ s, (β s : W.W) ∈ Γ.above e) : α.Homotopic β :=
  Γ.homotopic_of_convex isCompact_box (Γ.continuousOn_thick e) (Γ.injOn_thick e) convex_upper
    (fun _ hp => hp.1) (fun _ hp => Γ.thick_notMem e hp.1 hp.2.ne') α β hα hβ

/-- Points above a stratum are joined above it. -/
theorem exists_path_above (e : Γ.Stratum) {x y : ↥Γ.supportᶜ} (hx : (x : W.W) ∈ Γ.above e)
    (hy : (y : W.W) ∈ Γ.above e) : ∃ ρ : Path x y, ∀ s, (ρ s : W.W) ∈ Γ.above e :=
  Γ.exists_path_of_convex ((Γ.continuousOn_thick e).mono fun _ hp => hp.1) convex_upper
    (fun _ hp => Γ.thick_notMem e hp.1 hp.2.ne') hx hy

theorem trans_mem_above {S : Set W.W} {x y z : ↥Γ.supportᶜ} {α : Path x y} {β : Path y z}
    (hα : ∀ s, (α s : W.W) ∈ S) (hβ : ∀ s, (β s : W.W) ∈ S) (s : I) :
    ((α.trans β) s : W.W) ∈ S := by
  rw [Path.trans_apply]
  split_ifs
  · exact hα _
  · exact hβ _

theorem copy_mem_above (e : Γ.Stratum) : (Γ.copy e : W.W) ∈ Γ.above e :=
  ⟨(1 / 2, 1 / 2, 1), ⟨⟨by norm_num, by norm_num, by norm_num⟩, one_pos⟩, rfl⟩

/-- A point of the graph is on an arc or on a coupon. -/
theorem mem_support_iff {w : W.W} :
    w ∈ Γ.support ↔ ∃ e, ∃ p ∈ Γ.face e, Γ.rise e p 0 = w := by
  constructor
  · rintro (h | h)
    · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 h
      exact ⟨.inr c, (s, t), ⟨hs, ht⟩, rfl⟩
    · obtain ⟨r, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 h
      exact ⟨.inl r, (s, t), ⟨hs, ht⟩, rfl⟩
  · rintro ⟨r | c, p, hp, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨r, (p.1, p.2, 0), ⟨hp.1, hp.2, rfl⟩, rfl⟩)
    · exact .inl (mem_iUnion.2 ⟨c, (p.1, p.2, 0), ⟨hp.1, hp.2, rfl⟩, rfl⟩)

theorem face_subset (e : Γ.Stratum) {p : ℝ × ℝ} (hp : p ∈ Γ.face e) {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) : (p.1, p.2, z) ∈ box := by
  cases e with
  | inl r =>
    obtain ⟨h₁, h⟩ := hp
    exact ⟨by rw [show p.1 = 1 / 2 from h₁]; norm_num, h, hz⟩
  | inr c => exact ⟨hp.1, hp.2, hz⟩

/-- The middle of a stratum. -/
theorem centre_mem_face (e : Γ.Stratum) : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ Γ.face e := by
  cases e <;> exact ⟨by norm_num, by norm_num⟩

theorem rise_notMem (e : Γ.Stratum) {p : ℝ × ℝ} (hp : p ∈ Γ.face e) {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 1) : Γ.rise e p z ∈ Γ.supportᶜ :=
  Γ.thick_notMem e (Γ.face_subset e hp ⟨by linarith [hz.1], hz.2⟩) hz.1.ne'

theorem rise_mem_above (e : Γ.Stratum) {p : ℝ × ℝ} (hp : p ∈ Γ.face e) {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 1) : Γ.rise e p z ∈ Γ.above e :=
  ⟨_, ⟨Γ.face_subset e hp ⟨by linarith [hz.1], hz.2⟩, hz.1⟩, rfl⟩

/-- A thickened stratum is a local diffeomorphism off the boundary. -/
theorem isLocalDiffeomorphAt {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (h : IsThick W F f)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (hF : ∀ e ∈ F, q.2.1 ≠ level e) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f q := by
  obtain ⟨U, hU, hbU, hs, -, H⟩ := h
  have hc : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := by fun_prop
  have hw : within F ∈ 𝓝 q := by
    refine inter_mem (s := {p : ℝ × ℝ × ℝ | false ∈ F → 0 ≤ p.2.1})
      (t := {p : ℝ × ℝ × ℝ | true ∈ F → p.2.1 ≤ 1}) ?_ ?_
    · by_cases hf : false ∈ F
      · have h0 : 0 < q.2.1 := lt_of_le_of_ne hq.2.1.1 (hF _ hf).symm
        exact mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds h0) fun p hp _ => le_of_lt hp
      · exact mem_of_superset univ_mem fun p _ h => absurd h hf
    · by_cases hf : true ∈ F
      · have h1 : q.2.1 < 1 := lt_of_le_of_ne hq.2.1.2 (hF _ hf)
        exact mem_of_superset ((isOpen_Iio.preimage hc).mem_nhds h1) fun p hp _ => le_of_lt hp
      · exact mem_of_superset univ_mem fun p _ h => absurd h hf
  have hN : U ∩ within F ∈ 𝓝 q := inter_mem (hU.mem_nhds (hbU hq)) hw
  obtain ⟨-, hb, ho⟩ := H q (mem_of_mem_nhds hN)
  have hi : f q ∈ (𝓡∂ (2 + 1)).interior W.W := by
    rw [← ModelWithCorners.compl_boundary]
    intro h
    obtain ⟨e, he, hqe⟩ := hb.1 h
    exact hF e he hqe
  exact (ho hi).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (interior_mem_nhds.2 hN) fun z hz =>
      hs.contMDiffAt (mem_interior_iff_mem_nhds.1 hz))

/-- The box of an arc, continued beyond the end `b`. -/
def long (b : Bool) (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc ((level b - 1) * ε) (1 + level b * ε) ×ˢ Icc (-1) 1

theorem convex_long (b : Bool) (ε : ℝ) : Convex ℝ (long b ε) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

theorem isCompact_long (b : Bool) (ε : ℝ) : IsCompact (long b ε) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem long_mem_nhds (b : Bool) {ε : ℝ} (hε : 0 < ε) : long b ε ∈ 𝓝 (1 / 2, level b, 0) := by
  refine prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    (prod_mem_nhds (Icc_mem_nhds ?_ ?_) (Icc_mem_nhds (by norm_num) (by norm_num)))
  · cases b <;> simp [level, hε]
  · cases b <;> simp [level, hε]

theorem mem_box_or (b : Bool) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ × ℝ} (hp : p ∈ long b ε) :
    p ∈ box ∨ |p.2.1 - level b| ≤ ε ∧ 0 ≤ (level b - 1 / 2) * (p.2.1 - level b) := by
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := hp
  by_cases h : p.2.1 ∈ Icc (0 : ℝ) 1
  · exact .inl ⟨h₁, h, h₄⟩
  refine .inr ?_
  cases b
  · simp only [level, Bool.false_eq_true, if_false] at h₂ h₃ ⊢
    have : p.2.1 < 0 := by
      by_contra! h'
      exact h ⟨h', by linarith⟩
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by nlinarith⟩
  · simp only [level, if_true] at h₂ h₃ ⊢
    have : 1 < p.2.1 := by
      by_contra! h'
      exact h ⟨by linarith, h'⟩
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by nlinarith⟩

theorem joint_mem_box {n : ℕ} (i : Fin n) {b top : Bool} {s t z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : |t| ≤ 1 / 3) (ht' : 0 ≤ (level b - 1 / 2) * t) (hz : z ∈ Icc (-1 : ℝ) 1) :
    joint n i b top s t z ∈ box := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  unfold joint
  split_ifs with h
  · refine ⟨portPlace_mem i ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, hz⟩
    subst h
    cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true] at ht' ⊢ <;>
      constructor <;> linarith
  · refine ⟨portPlace_mem i hs, ?_, hz⟩
    obtain rfl : top = !b := by cases b <;> cases top <;> simp_all
    cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true, Bool.not_true,
      Bool.not_false] at ht' ⊢ <;> constructor <;> linarith

/-- Beyond an attached end the box of an arc continues inside the coupon. -/
theorem exists_long {c : Fin Γ.coupons} {top b : Bool} {r : Fin Γ.arcs}
    (i : Fin (Γ.legs c top).length) (hi : (Γ.legs c top).get i = (r, b)) :
    ∃ ε ∈ Ioc (0 : ℝ) (1 / 3), ContinuousOn (Γ.arc r) (long b ε) ∧ InjOn (Γ.arc r) (long b ε) ∧
      ∀ p ∈ long b ε, |p.2.1 - level b| ≤ ε → Γ.arc r p =
        Γ.coupon c (joint (Γ.legs c top).length i b top p.1 (p.2.1 - level b) p.2.2) := by
  obtain ⟨U, hU, hbU, hs, hinj, -⟩ := Γ.isThick_arc r
  obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top i
  rw [hi] at H
  obtain ⟨δ', hδ', hδU⟩ := isCompact_box.exists_cthickening_subset_open hU hbU
  set ε := min δ' (min (δ / 2) (1 / 3))
  have hε : 0 < ε := lt_min hδ' (lt_min (half_pos hδ) (by norm_num))
  have hsub : long b ε ⊆ U ∩ within {e | ∀ c top, (r, e) ∉ Γ.legs c top} := by
    intro p hp
    have hb : b ∉ {e | ∀ c top, (r, e) ∉ Γ.legs c top} := fun h => h c top (hi ▸ List.get_mem _ i)
    refine ⟨?_, ?_⟩
    · rcases mem_box_or b hε hp with h | ⟨h, -⟩
      · exact hbU h
      · refine hδU (Metric.mem_cthickening_of_dist_le p (p.1, level b, p.2.2) _ _
          ⟨hp.1, level_mem b, hp.2.2⟩ ?_)
        rw [Prod.dist_eq, Prod.dist_eq]
        simpa [Real.dist_eq, hδ'.le] using h.trans (min_le_left _ _)
    · cases b
      · exact ⟨fun h => absurd h hb, fun _ => by simpa [level] using hp.2.1.2⟩
      · exact ⟨fun _ => by simpa [level] using hp.2.1.1, fun h => absurd h hb⟩
  refine ⟨ε, ⟨hε, (min_le_right _ _).trans (min_le_right _ _)⟩, hs.continuousOn.mono hsub,
    hinj.mono hsub, fun p hp h => ?_⟩
  have := H p.1 hp.1 p.2.2 hp.2.2 (p.2.1 - level b)
    (h.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)))
  rwa [add_sub_cancel] at this

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x}

namespace GGraph.Iso

variable (f : P.Iso Q)

/-- An isomorphism carries the points closely above a stratum, about a point that it carries to an
inner point of the stratum, to points above the stratum. -/
theorem eventually_mem_above (e : P.graph.Stratum) {a b : ℝ × ℝ} (ha : a ∈ P.graph.face e)
    (hb : b ∈ Q.graph.face (e.map f.arc f.coupon)) (hb₁ : b.1 ∈ Ioo (0 : ℝ) 1)
    (hb₂ : b.2 ∈ Ioo (0 : ℝ) 1) (h : f.toDiffeomorph (P.graph.rise e a 0) =
      Q.graph.rise (e.map f.arc f.coupon) b 0) :
    ∀ᶠ p in 𝓝 ((a.1, a.2, 0) : ℝ × ℝ × ℝ), (p.1, p.2.1) ∈ P.graph.face e → 0 < p.2.2 →
      f.toDiffeomorph (P.graph.thick e p) ∈ Q.graph.above (e.map f.arc f.coupon) := by
  obtain ⟨hlev, hray⟩ := f.framing_eq e a ha b hb h
  have hbl : ∀ l, b.2 ≠ level l := by
    rintro (_ | _) h
    · exact hb₂.1.ne' h
    · exact hb₂.2.ne h
  obtain ⟨F, hF⟩ := P.graph.exists_isThick e
  obtain ⟨F', hF'⟩ := Q.graph.exists_isThick (e.map f.arc f.coupon)
  have hN : box ∈ 𝓝 ((b.1, b.2, 0) : ℝ × ℝ × ℝ) :=
    prod_mem_nhds (Icc_mem_nhds hb₁.1 hb₁.2) (prod_mem_nhds (Icc_mem_nhds hb₂.1 hb₂.2)
      (Icc_mem_nhds (by norm_num) (by norm_num)))
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine (eventually_exists_above (T := P.graph.thick e) (a := (a.1, a.2, 0)) (q := (b.1, b.2, 0))
    (s := {p | (p.1, p.2.1) ∈ P.graph.face e ∧ p.2.2 = 0}) rfl rfl
    (RibbonGraph.isLocalDiffeomorphAt hF (P.graph.face_subset e ha h0) fun l _ hl =>
      hbl l ((hlev l).1 hl))
    (RibbonGraph.isLocalDiffeomorphAt hF' (Q.graph.face_subset _ hb h0) fun l _ => hbl l)
    (f.toDiffeomorph.isLocalDiffeomorph _) h hray hN ?_ hN).mono ?_
  · rintro p ⟨hp, hp0⟩ p' hp' hpp
    obtain ⟨q, hq, hqp⟩ : f.toDiffeomorph (P.graph.thick e p) ∈
        (Q.graph.rise (e.map f.arc f.coupon) · 0) '' Q.graph.face (e.map f.arc f.coupon) := by
      rw [← f.image_face]
      exact ⟨_, ⟨_, hp, rfl⟩,
        congrArg (fun z => f.toDiffeomorph (P.graph.thick e (p.1, p.2.1, z))) hp0.symm⟩
    exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (Q.graph.injOn_thick _
      (Q.graph.face_subset _ hq h0) hp' (hqp.trans hpp))).symm
  · intro p hp hps hp0
    obtain ⟨p', hp', h0', h⟩ := hp ⟨hps, rfl⟩ hp0
    exact ⟨p', ⟨hp', h0'⟩, h.symm⟩

/-- An isomorphism carries the graph onto the graph. -/
theorem mem_support_iff {w : P.space.W} :
    f.toDiffeomorph w ∈ Q.graph.support ↔ w ∈ P.graph.support := by
  rw [RibbonGraph.mem_support_iff, RibbonGraph.mem_support_iff]
  constructor
  · rintro ⟨e', q, hq, h⟩
    obtain ⟨e, rfl⟩ := (Equiv.sumCongr f.arc f.coupon).surjective e'
    have h' : f.toDiffeomorph w ∈ f.toDiffeomorph '' ((P.graph.rise e · 0) '' P.graph.face e) := by
      rw [f.image_face]
      exact ⟨q, hq, h⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, h'⟩ := h'
    exact ⟨e, p, hp, f.toDiffeomorph.injective h'⟩
  · rintro ⟨e, p, hp, rfl⟩
    have h' : f.toDiffeomorph (P.graph.rise e p 0) ∈
        f.toDiffeomorph '' ((P.graph.rise e · 0) '' P.graph.face e) := ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [f.image_face] at h'
    obtain ⟨q, hq, h⟩ := h'
    exact ⟨_, q, hq, h⟩

/-- The map of the points off the graph. -/
def mapCompl : C(↥P.graph.supportᶜ, ↥Q.graph.supportᶜ) :=
  ⟨fun w => ⟨f.toDiffeomorph w, fun h => w.2 (f.mem_support_iff.1 h)⟩,
    (f.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Paths to a point close above a stratum have images with which tracks have images. -/
theorem exists_close (e : P.graph.Stratum) : ∃ (w : ↥P.graph.supportᶜ)
    (ρ : Path w (P.graph.copy e)) (ρ' : Path (f.mapCompl w) (Q.graph.copy (e.map f.arc f.coupon))),
      ∀ {p : P.Point} {q : Q.Point} (hpq : q.1 = f.mapCompl p.1) (δ : Path p.1 w),
        f.MapsTrack (p := p) (q := q) (.mk (δ.trans ρ))
          (.mk (((δ.map f.mapCompl.continuous).cast hpq rfl).trans ρ')) := by
  have hc := Q.graph.centre_mem_face (e.map f.arc f.coupon)
  obtain ⟨_, ⟨a, ha, rfl⟩, hac⟩ : Q.graph.rise (e.map f.arc f.coupon) (1 / 2, 1 / 2) 0 ∈
      f.toDiffeomorph '' ((P.graph.rise e · 0) '' P.graph.face e) := by
    rw [f.image_face]
    exact ⟨_, hc, rfl⟩
  have hz : Tendsto (fun z : ℝ => (a.1, a.2, z)) (𝓝 0) (𝓝 (a.1, a.2, 0)) :=
    (by fun_prop : Continuous fun z : ℝ => (a.1, a.2, z)).tendsto 0
  obtain ⟨h, hh, H⟩ : ∃ h ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Ioc 0 h,
      f.toDiffeomorph (P.graph.rise e a z) ∈ Q.graph.above (e.map f.arc f.coupon) := by
    obtain ⟨h, h0, H⟩ := Metric.eventually_nhds_iff.1 (hz.eventually (f.eventually_mem_above e ha hc
      (by norm_num) (by norm_num) hac))
    refine ⟨min (h / 2) 1, ⟨lt_min (half_pos h0) one_pos, min_le_right _ _⟩, fun z hz => ?_⟩
    refine H ?_ ha hz.1
    rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]
    exact (hz.2.trans (min_le_left _ _)).trans_lt (half_lt_self h0)
  let w : ↥P.graph.supportᶜ := ⟨P.graph.rise e a h, P.graph.rise_notMem e ha hh⟩
  obtain ⟨ρ, hρ⟩ := P.graph.exists_path_above e (x := w) (P.graph.rise_mem_above e ha hh)
    (P.graph.copy_mem_above e)
  obtain ⟨ρ', hρ'⟩ := Q.graph.exists_path_above _ (x := f.mapCompl w) (H h ⟨hh.1, le_rfl⟩)
    (Q.graph.copy_mem_above (e.map f.arc f.coupon))
  exact ⟨w, ρ, ρ', fun hpq δ => ⟨w, f.mapCompl w, δ, _, ρ, ρ', rfl, rfl, fun _ => rfl,
    fun s => ⟨hρ s, hρ' s⟩, a, ha, h, hh, hac, rfl, H⟩⟩

/-- **Every track has an image.** -/
theorem exists_mapsTrack {p : P.Point} {q : Q.Point} (hpq : q.1 = f.mapCompl p.1)
    {e : P.graph.Stratum} (γ : P.Track p e) :
    ∃ γ' : Q.Track q (e.map f.arc f.coupon), f.MapsTrack γ γ' := by
  obtain ⟨w, ρ, ρ', H⟩ := f.exists_close e
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have h := H hpq (γ.trans ρ.symm)
  have e : Path.Homotopic.Quotient.mk ((γ.trans ρ.symm).trans ρ) = .mk γ := by
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
  exact ⟨_, e ▸ h⟩

/-- **The image of a track is unique.** -/
theorem mapsTrack_unique {p : P.Point} {q : Q.Point} {e : P.graph.Stratum} {e' : Q.graph.Stratum}
    {γ : P.Track p e} {γ' γ'' : Q.Track q e'} (h : f.MapsTrack γ γ') (h' : f.MapsTrack γ γ'') :
    γ' = γ'' := by
  obtain ⟨w₁, w₁', δ₁, δ₁', ρ₁, ρ₁', hγ, rfl, hδ₁, hρ₁, a, ha, h₁, hh₁, hc₁, hw₁, H₁⟩ := h
  obtain ⟨w₂, w₂', δ₂, δ₂', ρ₂, ρ₂', rfl, rfl, hδ₂, hρ₂, a₂, ha₂, h₂, hh₂, hc₂, hw₂, H₂⟩ := h'
  obtain ⟨q, hq⟩ := q
  obtain rfl : q = f.mapCompl p.1 :=
    Subtype.ext (by have := hδ₁ 0; rwa [Path.source, Path.source] at this)
  obtain rfl : w₁' = f.mapCompl w₁ :=
    Subtype.ext (by have := hδ₁ 1; rwa [Path.target, Path.target] at this)
  obtain rfl : w₂' = f.mapCompl w₂ :=
    Subtype.ext (by have := hδ₂ 1; rwa [Path.target, Path.target] at this)
  obtain rfl : δ₁' = δ₁.map f.mapCompl.continuous := Path.ext (funext fun s => Subtype.ext (hδ₁ s))
  obtain rfl : δ₂' = δ₂.map f.mapCompl.continuous := Path.ext (funext fun s => Subtype.ext (hδ₂ s))
  obtain rfl : a₂ = a := by
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have := P.graph.injOn_thick e (P.graph.face_subset e ha₂ h0) (P.graph.face_subset e ha h0)
      (f.toDiffeomorph.injective (hc₂.trans hc₁.symm))
    exact Prod.ext (congrArg (·.1) this) (congrArg (·.2.1) this)
  have hI : ∀ s : I, AffineMap.lineMap h₁ h₂ (s : ℝ) ∈ Ioc 0 (max h₁ h₂) := fun s =>
    (convex_Ioc _ _).lineMap_mem ⟨hh₁.1, le_max_left _ _⟩ ⟨hh₂.1, le_max_right _ _⟩ s.2
  have hI' : ∀ s : I, AffineMap.lineMap h₁ h₂ (s : ℝ) ∈ Ioc (0 : ℝ) 1 := fun s =>
    ⟨(hI s).1, (hI s).2.trans (max_le hh₁.2 hh₂.2)⟩
  let τ : Path w₁ w₂ :=
    { toFun := fun s => ⟨P.graph.rise e a₂ (AffineMap.lineMap h₁ h₂ (s : ℝ)),
        P.graph.rise_notMem e ha (hI' s)⟩
      continuous_toFun := Continuous.subtype_mk ((P.graph.continuousOn_thick e).comp_continuous
        (f := fun s : I => (a₂.1, a₂.2, AffineMap.lineMap h₁ h₂ (s : ℝ))) (by fun_prop)
        fun s => P.graph.face_subset e ha ⟨by linarith [(hI' s).1], (hI' s).2⟩) _
      source' := Subtype.ext (by simp [hw₁])
      target' := Subtype.ext (by simp [hw₂]) }
  have hτ : Path.Homotopic.Quotient.mk ρ₁ = .trans (.mk τ) (.mk ρ₂) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.2 (P.graph.homotopic_of_above e _ _ (fun s => (hρ₁ s).1)
      (P.graph.trans_mem_above (fun s => P.graph.rise_mem_above e ha (hI' s)) fun s => (hρ₂ s).1))
  have hτ' : Path.Homotopic.Quotient.mk ρ₁' =
      .trans (.mk (τ.map f.mapCompl.continuous)) (.mk ρ₂') := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 (Q.graph.homotopic_of_above e' _ _ (fun s => (hρ₁ s).2)
      (Q.graph.trans_mem_above (fun s => ?_) fun s => (hρ₂ s).2))
    rcases le_total h₁ h₂ with h | h
    · exact H₂ _ (by simpa [h] using hI s)
    · exact H₁ _ (by simpa [h] using hI s)
  have hδ : δ₂.Homotopic (δ₁.trans τ) := by
    rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans]
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hτ,
      ← Path.Homotopic.Quotient.trans_assoc] at hγ
    have := congrArg (fun γ => Path.Homotopic.Quotient.trans γ (.symm (.mk ρ₂))) hγ
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] using this.symm
  have hδ' := Path.Homotopic.Quotient.eq.2 (hδ.map f.mapCompl)
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at hδ'
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hτ', hδ',
    Path.Homotopic.Quotient.trans_assoc]

end GGraph.Iso

end FurtherTheory.GraphHQFT
