/-
States with a diagram drawn in the collar of a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CurveTails
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPieces
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ReplacedArc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CollaredGraph
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Turnback

/-!
# Diagrams drawn at a coloured point

The curves of a state of a banded graph follow the collar of the handlebody near the rim, and pass
straight through the strip of a coloured point.  If a diagram is drawn at their ends there, in the
collar over the point, the new curves are a state with this diagram on the strip.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_mem_openStrip`: near the rim the curves of
  a state run in the strips of the coloured points.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_isTangleState_of_isDrawnOver`: the new
  state.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter Skein Skein.StripGraph TemperleyLiebB
open Canon (PlanarMatching)
open Canon.Skein (IsPlanarTangle)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The strands of the cables of a graph keep a distance from the sides of the bands. -/
theorem exists_lt_one_abs_cableCentre_le {nE : ℕ} (σ : Fin nE → ℕ) {η : ℝ} (hη : η < 1) :
    ∃ t < (1 : ℝ), η ≤ t ∧ ∀ e, ∀ k : Fin (σ e), |cableCentre (σ e) k| ≤ t := by
  have h1 : ∀ {a : ℝ}, a < 1 → ∀ᶠ t in 𝓝[<] (1 : ℝ), a ≤ t := fun {a} ha =>
    eventually_nhdsWithin_of_eventually_nhds ((eventually_gt_nhds ha).mono fun _ => le_of_lt)
  have h2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ e, ∀ k : Fin (σ e), |cableCentre (σ e) k| ≤ t :=
    eventually_all.2 fun e => eventually_all.2 fun k => h1 (abs_lt.2 (cableCentre_mem_Ioo k))
  obtain ⟨t, ⟨h3, h4⟩, h5⟩ := (((h1 hη).and h2).and self_mem_nhdsWithin).exists
  exact ⟨t, h5, h3, h4⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {S E : ExtendedSurface} {P : BandedPoints S}
  {H : ExtendedBordismB E S} {G : StripGraph F nV nE} {κ : H.toBordismB.carrier → F × ℝ}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {σ : Fin nE → ℕ}
  {D : ∀ e, Diagram (σ e) (σ e)} {C C' : Set F}

namespace IsFlatPresentation

variable (hκ : IsFlatPresentation G o point P H κ)

include hκ

/-- **Near the rim the curves of a state which follow the collar run in the strips of the coloured
points.** -/
theorem exists_mem_openStrip (hC : G.IsTangleState σ D C) :
    ∃ δ > 0, ∀ y ∈ levelZero H κ, shadow H κ 0 y ∈ C → ∃ h ∈ G.pointEnds, ∃ k,
      shadow H κ 0 y = G.endPoint σ h.1 h.2 k ∧
        ∀ r ∈ Ioo 0 δ, shadow H κ r y ∈ G.strip h.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1) := by
  have hc := H.toBordismB.isCollarMap_outCollar
  obtain ⟨t₀, ht₀, -, hσ⟩ := exists_lt_one_abs_cableCentre_le σ zero_lt_one
  choose h hh _ ε hε hi using hκ.ends
  choose δ hδ hstrip using fun i => hκ.exists_collar_mem_strip (hh i) (hε i) (hi i) ht₀
  obtain ⟨δ₀, hδ₀, hδi⟩ : ∃ δ₀ > 0, ∀ i, δ₀ ≤ δ i := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t ≤ δ i := eventually_all.2 fun i =>
      eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds (hδ i)).mono fun _ => le_of_lt)
    obtain ⟨t, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, h3, h2⟩
  refine ⟨δ₀, hδ₀, fun y hy hyC => ?_⟩
  obtain ⟨z, hz, hb⟩ := hκ.inside _ (hC.1 hyC)
  obtain rfl : z = H.toBordismB.outCollar (Manifold.halfLineMk 0, y) :=
    hκ.injective (hz.trans (Prod.ext rfl hy.symm))
  obtain ⟨i, t, ht, hit⟩ := hb ((hc.mem_boundary_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  obtain rfl : P.interval i t = y := congrArg Prod.snd (hc.injective hit)
  have h1 := congrArg Prod.fst (hi i t ht)
  obtain ⟨k, hk⟩ := (hC.2.1 (h i).1 (h i).2).subset
    ⟨hyC, ε i * t, sign_mul_mem (hε i) ht, h1.symm⟩
  refine ⟨h i, hh i, k, hk.symm, fun r hr => ?_⟩
  have h2 : ε i * t = cableCentre (σ (h i).1) k :=
    (eq_of_strip_end_eq G (h := h i) (h' := h i) (sign_mul_mem (hε i) ht)
      (Ioo_subset_Icc_self (cableCentre_mem_Ioo k)) (h1.symm.trans hk.symm)).2
  have h3 : |t| ≤ t₀ := by
    have h4 := hσ _ k
    rwa [← h2, abs_mul, show |ε i| = 1 by rcases hε i with h | h <;> simp [h], one_mul] at h4
  exact (hstrip i r ⟨hr.1, hr.2.trans_le (hδi i)⟩ t (abs_le.1 h3)).1

omit [T2Space F] in
/-- The lines of a collar which is horizontal over the rim are disjoint there. -/
theorem shadow_injective {d : ℝ} (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < d →
        ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ)) {y y' : S.surface.carrier}
    (hy : y ∈ levelZero H κ) (hy' : y' ∈ levelZero H κ) {r r' : ℝ} (hr : r ∈ Ico 0 d)
    (hr' : r' ∈ Ico 0 d) (h : shadow H κ r y = shadow H κ r' y') : r = r' ∧ y = y' := by
  have key : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 d,
      (κ (H.toBordismB.outCollar (Manifold.halfLineMk r, y))).2 = 0 := fun y hy r hr =>
    (hlev (Manifold.halfLineMk r, y)
      ((Manifold.halfLineCoord_mk_of_nonneg hr.1).trans_lt hr.2)).2 hy
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (H.toBordismB.isCollarMap_outCollar.injective (hκ.injective
    (Prod.ext h ((key y hy r hr).trans (key y' hy' r' hr').symm))))
  refine ⟨?_, h2⟩
  have h3 := congrArg Manifold.halfLineCoord h1
  rwa [Manifold.halfLineCoord_mk_of_nonneg hr.1, Manifold.halfLineCoord_mk_of_nonneg hr'.1] at h3

/-- The part of the surface below the depth `d` is closed. -/
theorem exists_isClosed_depth {d₀ : ℝ}
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d₀ →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ)) {d : ℝ} (hd : d ≤ d₀) :
    ∃ Z : Set F, IsClosed Z ∧ ∀ w, (κ w).2 = 0 → ((κ w).1 ∈ Z ↔
      ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 d, shadow H κ r y ≠ (κ w).1) := by
  have hc := H.toBordismB.isCollarMap_outCollar
  have hκc := hκ.contMDiff.continuous
  have hT : IsOpen (H.toBordismB.outCollar '' {q | Manifold.halfLineCoord q.1 < d}) :=
    hc.isOpenMap _ (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const)
  refine ⟨(fun w => (κ w).1) '' ({w | (κ w).2 = 0} \ _),
    (((isClosed_eq (continuous_snd.comp hκc) continuous_const).sdiff hT).isCompact.image
      (continuous_fst.comp hκc)).isClosed, fun w hw => ⟨?_, fun h => ⟨w, ⟨hw, ?_⟩, rfl⟩⟩⟩
  · rintro ⟨w', ⟨hw', hw''⟩, he⟩ y hy r hr h
    obtain rfl := hκ.injective (Prod.ext he (Eq.trans hw' hw.symm))
    refine hw'' ⟨(Manifold.halfLineMk r, y), ?_, hκ.injective (Prod.ext h ?_)⟩
    · exact (Manifold.halfLineCoord_mk_of_nonneg hr.1).trans_lt hr.2
    · exact ((hlev (Manifold.halfLineMk r, y) ((Manifold.halfLineCoord_mk_of_nonneg hr.1).trans_lt
        (hr.2.trans_le hd))).2 hy).trans hw.symm
  · rintro ⟨q, hq, rfl⟩
    refine h q.2 ((hlev q (lt_of_lt_of_le hq hd)).1 hw) (Manifold.halfLineCoord q.1)
      ⟨Manifold.halfLineCoord_nonneg _, hq⟩ ?_
    rw [shadow, Manifold.halfLineMk_coord]

/-- **A diagram drawn at a coloured point.**  The curves `C` are a state with the identity on the
strip which ends at the coloured point `i`.  If the matching `M` is drawn at their ends there, in
the collar over the middle part of the point, the new curves are a state with this matching on the
strip.  As the point may run along the end of the strip in both directions, the strands are
numbered by `τ`. -/
theorem exists_isTangleState_of_isDrawnOver {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d₀ →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    {h : Fin nE × Bool} (hh : h ∈ G.pointEnds) (hh' : (h.1, !h.2) ∉ G.pointEnds) {i : Fin P.count}
    (hi : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip h.1 (if h.2 then 1 else 0, 0), 0))
    (hC : G.IsTangleState σ D C) (hCc : IsCompact C) (hD : D h.1 = Diagram.id _) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hv : IsVertical H κ ε₁ C) {η : ℝ} (hη : η < 1) :
    ∃ τ : Fin (σ h.1) → Fin (σ h.1), (τ = id ∨ τ = Fin.rev) ∧ ∃ ε₀ > 0,
      ∀ (M : PlanarMatching (σ h.1) (σ h.1)) (d : ℝ) (Y : Set (ℝ × ℝ)) (C' : Set F)
        (E' : Diagram (σ h.1) (σ h.1)), 0 < d → d < ε₀ → (∀ z ∈ Y, |z.1| ≤ η) →
        IsPlanarTangle (cableCentre (σ h.1)) (cableCentre (σ h.1)) 0 d Y M 0 →
        IsDrawnOver H κ (P.interval i) d Y C C' →
        (∀ x, E'.1 ((bif h.2 then Sum.swap else id) (Sum.map τ τ x)) =
          (bif h.2 then Sum.swap else id) (Sum.map τ τ (M.partner x))) →
        G.IsTangleState σ (update D h.1 E') C' := by
  obtain ⟨ε, hε, hiε⟩ := hκ.exists_sign hh hi
  obtain ⟨τ, hτ, hτc⟩ : ∃ τ : Fin (σ h.1) → Fin (σ h.1), (τ = id ∨ τ = Fin.rev) ∧
      ∀ k, cableCentre (σ h.1) (τ k) = ε * cableCentre (σ h.1) k := by
    rcases hε with rfl | rfl
    · exact ⟨id, Or.inl rfl, fun k => by simp⟩
    · exact ⟨Fin.rev, Or.inr rfl, fun k => by rw [cableCentre_rev, neg_one_mul]⟩
  have hττ : ∀ k, τ (τ k) = k := fun k => by
    rcases hτ with rfl | rfl
    exacts [rfl, Fin.rev_rev k]
  -- near the rim everything runs in the strips
  obtain ⟨t₀, ht₀, hηt, hσt⟩ := exists_lt_one_abs_cableCentre_le σ hη
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hκ.exists_mem_openStrip hC
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := hκ.exists_collar_mem_strip hh hε hiε ht₀
  refine ⟨τ, hτ, min (min d₀ ε₁) (min δ₁ δ₂), lt_min (lt_min hd₀ hε₁) (lt_min hδ₁ hδ₂), ?_⟩
  intro M d Y C' E' hd hdε hYη hYM hdraw hE'
  obtain ⟨⟨hdd, hdε₁⟩, hdδ₁, hdδ₂⟩ : (d < d₀ ∧ d < ε₁) ∧ d < δ₁ ∧ d < δ₂ := by
    simpa only [lt_min_iff] using hdε
  set A := G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) with hA
  set A' := G.strip h.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1) with hA'
  set ξ := P.interval i with hξ
  -- the interval
  have hξl : ∀ t ∈ Icc (-1 : ℝ) 1, ξ t ∈ levelZero H κ := fun t ht => congrArg Prod.snd (hiε t ht)
  have hξ0 : ∀ t ∈ Icc (-1 : ℝ) 1, shadow H κ 0 (ξ t) = G.strip h.1 (if h.2 then 1 else 0, ε * t) :=
    fun t ht => congrArg Prod.fst (hiε t ht)
  have hξi : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ξ t = ξ t' → t = t' :=
    fun t ht t' ht' h => (P.interval_injective _ _ t ht t' ht' h).2
  have hcI : ∀ k, cableCentre (σ h.1) k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hcI' : ∀ e, ∀ k : Fin (σ e), cableCentre (σ e) k ∈ Icc (-1 : ℝ) 1 := fun e k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hmem : ∀ (b : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
      ((if b then 1 else 0, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun b t ht => ⟨by cases b <;> simp, ht⟩
  have hIoo : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hu : ∀ k, shadow H κ 0 (ξ (cableCentre (σ h.1) k)) = G.endPoint σ h.1 h.2 (τ k) := by
    intro k
    rw [hξ0 _ (hcI k), ← hτc]
    rfl
  have hopen : ∀ t ∈ Icc (-t₀) t₀, ∀ r ∈ Ioc 0 d, shadow H κ r (ξ t) ∈ A' := fun t ht r hr =>
    (hδ₂' r ⟨hr.1, hr.2.trans_lt hdδ₂⟩ t ht).1
  have hinj : ∀ {y y'}, y ∈ levelZero H κ → y' ∈ levelZero H κ → ∀ {r r'}, r ∈ Icc 0 d →
      r' ∈ Icc 0 d → shadow H κ r y = shadow H κ r' y' → r = r' ∧ y = y' :=
    fun hy hy' r r' hr hr' => hκ.shadow_injective hlev hy hy' ⟨hr.1, hr.2.trans_lt hdd⟩
      ⟨hr'.1, hr'.2.trans_lt hdd⟩
  -- the curves of the state in the collar of the strip
  have hstrand : ∀ y ∈ levelZero H κ, ∀ r ∈ Icc 0 d, shadow H κ r y ∈ C → shadow H κ r y ∈ A →
      ∃ k, y = ξ (cableCentre (σ h.1) k) := fun y hy r hr hrC hrA => by
    have hr1 := hr.2.trans_lt hdε₁
    have h1 := (hv y hy r ⟨hr.1, hr1⟩).1 hrC
    obtain ⟨h₁, hh₁, k, hk, hrk⟩ := hδ₁' y hy h1
    obtain ⟨q, hq, hqr⟩ := hrA
    have h2 : h.1 = h₁.1 := by
      rcases hr.1.eq_or_lt with rfl | hr0
      · exact (G.strip_injective _ _ q hq _ (hmem _ _ (hcI' _ k)) (hqr.trans hk)).1
      · obtain ⟨q', hq', hqr'⟩ := hrk r ⟨hr0, hr.2.trans_lt hdδ₁⟩
        exact (G.strip_injective _ _ q hq q' (hIoo hq')
          (hqr.trans hqr'.symm)).1
    obtain rfl : h = h₁ := by
      refine Prod.ext h2 (by_contra fun h3 => hh' ?_)
      rwa [show (h.1, !h.2) = h₁ from Prod.ext h2 (Bool.eq_not_of_ne (Ne.symm h3)).symm]
    refine ⟨τ k, (hinj hy (hξl _ (hcI _)) ⟨le_rfl, hd.le⟩ ⟨le_rfl, hd.le⟩ ?_).2⟩
    rw [hu, hττ, hk]
  -- the new curves are the old ones outside the strip
  have hsC : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc 0 d, shadow H κ r (ξ s) ∈ C →
      ∃ k, s = cableCentre (σ h.1) k := fun s hs r hr hrC => by
    obtain ⟨k, hk⟩ := hstrand (ξ s) (hξl s hs) 0 ⟨le_rfl, hd.le⟩
      ((hv _ (hξl s hs) r ⟨hr.1, hr.2.trans_lt hdε₁⟩).1 hrC)
      (hξ0 s hs ▸ ⟨_, hmem _ _ (sign_mul_mem hε hs), rfl⟩)
    exact ⟨k, hξi s hs _ (hcI k) hk⟩
  obtain ⟨K, O, hYK, hK, -, hKK, -, -⟩ := hYM.exists_pieces
  replace hYK : Y = ⋃ z, K z := by rw [hYK, iUnion_of_empty O, union_empty]
  have hKe : ∀ z, ∀ w ∈ K z, (w.2 = 0 → ∃ k, w = (cableCentre (σ h.1) k, 0) ∧
        (.inl k = z ∨ .inl k = M.partner z)) ∧
      (w.2 = d → ∃ k, w = (cableCentre (σ h.1) k, d) ∧ (.inr k = z ∨ .inr k = M.partner z)) := by
    intro z w hw
    have key : ∀ z', w = Canon.Skein.stripEnd (cableCentre (σ h.1)) (cableCentre (σ h.1)) 0 d z' →
        (w.2 = 0 → ∃ k, w = (cableCentre (σ h.1) k, 0) ∧ .inl k = z') ∧
        (w.2 = d → ∃ k, w = (cableCentre (σ h.1) k, d) ∧ .inr k = z') := by
      rintro (k | k) rfl
      · exact ⟨fun _ => ⟨k, rfl, rfl⟩, fun h1 => (hd.ne h1).elim⟩
      · exact ⟨fun h1 => (hd.ne' h1).elim, fun _ => ⟨k, rfl, rfl⟩⟩
    constructor
    · intro h1
      rcases ((hK z).2.2.2.2 w hw).2 (Or.inl h1) with h2 | h2
      · exact ((key _ h2).1 h1).imp fun k => And.imp_right Or.inl
      · exact ((key _ h2).1 h1).imp fun k => And.imp_right Or.inr
    · intro h1
      rcases ((hK z).2.2.2.2 w hw).2 (Or.inr h1) with h2 | h2
      · exact ((key _ h2).2 h1).imp fun k => And.imp_right Or.inl
      · exact ((key _ h2).2 h1).imp fun k => And.imp_right Or.inr
  have hYd : ∀ z ∈ Y, z.2 ∈ Icc 0 d ∧ z.1 ∈ Icc (-t₀) t₀ := fun z hz => by
    obtain ⟨w, hw⟩ := mem_iUnion.1 (hYK ▸ hz)
    exact ⟨((hK w).2.2.2.2 z hw).1, abs_le.1 ((hYη z hz).trans hηt)⟩
  have hYu : ∀ k, (cableCentre (σ h.1) k, 0) ∈ Y := fun k =>
    hYK ▸ mem_iUnion.2 ⟨.inl k, (hK (.inl k)).2.2.1⟩
  have hI : ∀ s ∈ Icc (-t₀) t₀, s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    Icc_subset_Icc (neg_le_neg ht₀.le) ht₀.le hs
  have hout : ∀ x ∉ A', (x ∈ C' ↔ x ∈ C) := fun x hx => by
    by_cases hxd : ∃ y ∈ levelZero H κ, ∃ r ∈ Ico 0 d, shadow H κ r y = x
    · obtain ⟨y, hy, r, hr, rfl⟩ := hxd
      have hvr := hv y hy r ⟨hr.1, hr.2.trans hdε₁⟩
      rw [hdraw.mem_iff y hy r (Ico_subset_Icc_self hr)]
      by_cases hyξ : y ∈ ξ '' Icc (-1) 1
      · obtain ⟨s, hs, rfl⟩ := hyξ
        have hr0 : s ∈ Icc (-t₀) t₀ → r = 0 := fun h1 => by
          by_contra h2
          exact hx (hopen s h1 r ⟨hr.1.lt_of_ne' h2, hr.2.le⟩)
        constructor
        · rintro (⟨z, hz, hzr, hzs⟩ | h1)
          · obtain rfl : z.1 = s := hξi _ (hI _ (hYd z hz).2) s hs hzs
            obtain rfl := hr0 (hYd z hz).2
            obtain ⟨w, hw⟩ := mem_iUnion.1 (hYK ▸ hz)
            obtain ⟨k, rfl, -⟩ := (hKe w z hw).1 hzr
            rw [hu]
            exact ((hC.2.1 h.1 h.2).superset ⟨_, rfl⟩).1
          · exact (h1.2 ⟨s, hs, rfl⟩).elim
        · intro h1
          obtain ⟨k, rfl⟩ := hsC s hs r (Ico_subset_Icc_self hr) h1
          exact Or.inl ⟨_, hYu k, (hr0 (abs_le.1 (hσt _ k))).symm, rfl⟩
      · constructor
        · rintro (⟨z, hz, -, hzs⟩ | h1)
          · exact (hyξ ⟨z.1, hI _ (hYd z hz).2, hzs⟩).elim
          · exact hvr.2 h1.1
        · exact fun h1 => Or.inr ⟨hvr.1 h1, hyξ⟩
    · push Not at hxd
      exact hdraw.off x hxd
  have hinter : ∀ Q : Set F, Disjoint Q A' → C' ∩ Q = C ∩ Q := fun Q hQ => by
    ext x
    exact and_congr_left fun hx => hout x (disjoint_left.1 hQ hx)
  have hends : ∀ e (b : Bool),
      Disjoint ((fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1) A' := fun e b => by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨q, hq, hqs⟩
    have h1 := congrArg Prod.fst (G.strip_injective _ _ q (hIoo hq) _ (hmem b s hs) hqs).2
    have h2 := hq.1
    rw [h1] at h2
    cases b <;> simp at h2
  have hdiscs : ∀ v, Disjoint (G.disc v) A' := fun v => by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨b, -, hb⟩ := (G.strip_inter_disc h.1 v).subset
      ⟨image_mono hIoo hx', hx⟩
    exact disjoint_left.1 (hends h.1 b) hb hx'
  refine ⟨fun x hx => ?_, fun e b => ?_, fun e => ?_, fun v hv => ?_⟩
  · by_cases hxA : x ∈ A'
    · exact Or.inr (mem_iUnion.2 ⟨h.1, image_mono hIoo hxA⟩)
    · exact hC.1 ((hout x hxA).1 hx)
  · rw [hinter _ (hends e b)]
    exact hC.2.1 e b
  · rcases eq_or_ne e h.1 with rfl | he
    · let sw : Fin (σ h.1) ⊕ Fin (σ h.1) → Fin (σ h.1) ⊕ Fin (σ h.1) := fun z =>
        (bif h.2 then Sum.swap else id) (Sum.map τ τ z)
      have hsw : ∀ z, sw (sw z) = z := fun z => by
        rcases z with k | k <;> cases h2 : h.2 <;> simp [sw, h2, hττ]
      have hsws : ∀ z, sw z.swap = (sw z).swap := fun z => by
        rcases z with k | k <;> cases h2 : h.2 <;> simp [sw, h2]
      let pt : Fin (σ h.1) ⊕ Fin (σ h.1) → F := fun z => G.diagramPoint σ h.1 (sw z)
      have hpti : Injective pt :=
        (G.diagramPoint_injective σ h.1).comp (LeftInverse.injective (g := sw) hsw)
      have hptr : range (G.diagramPoint σ h.1) = range pt :=
        ((LeftInverse.surjective (f := sw) hsw).range_comp _).symm
      have hpt1 : ∀ k, pt (.inl k) = shadow H κ 0 (ξ (cableCentre (σ h.1) k)) := fun k => by
        rw [hu, ← diagramPoint_sidePoint]
        cases h2 : h.2 <;> simp [pt, sw, h2, sidePoint]
      have hpt2 : ∀ k, pt (.inr k) = G.endPoint σ h.1 (!h.2) (τ k) := fun k => by
        rw [← diagramPoint_sidePoint]
        cases h2 : h.2 <;> simp [pt, sw, h2, sidePoint]
      have hptC : ∀ z, pt z ∈ C ∩ A := fun z => by
        rcases z with k | k
        · rw [hpt1, hu]
          exact endPoint_mem hC _ _ _
        · rw [hpt2]
          exact endPoint_mem hC _ _ _
      -- the curves of the state in the strip
      have hcomp : ∀ x ∈ C ∩ A, ∃ k,
          connectedComponentIn (C ∩ A) x = connectedComponentIn (C ∩ A) (pt (.inl k)) ∧
            connectedComponentIn (C ∩ A) x ∩ range pt = {pt (.inl k), pt (.inr k)} := by
        intro x hx
        obtain ⟨a, ha⟩ := hC.2.2.1 h.1 x hx
        rw [hptr, hD, show (Diagram.id (σ h.1)).1 a = a.swap from rfl] at ha
        have h1 : G.diagramPoint σ h.1 a = pt (sw a) := congrArg _ (hsw a).symm
        have h2 : G.diagramPoint σ h.1 a.swap = pt (sw a).swap := by
          rw [← hsws]
          exact congrArg _ (hsw _).symm
        rw [h1, h2] at ha
        rcases h3 : sw a with k | k <;> rw [h3] at ha
        · exact ⟨k, connectedComponentIn_eq (ha.superset (Or.inl rfl)).1, ha⟩
        · exact ⟨k, connectedComponentIn_eq (ha.superset (Or.inr rfl)).1, ha.trans (pair_comm _ _)⟩
      let Γ : Fin (σ h.1) → Set F := fun k => connectedComponentIn (C ∩ A) (pt (.inl k))
      have hΓr : ∀ k, Γ k ∩ range pt = {pt (.inl k), pt (.inr k)} := fun k => by
        obtain ⟨k', -, hk'⟩ := hcomp _ (hptC (.inl k))
        have h1 : pt (.inl k) ∈ Γ k ∩ range pt := ⟨mem_connectedComponentIn (hptC _), _, rfl⟩
        rcases hk'.subset h1 with h2 | h2
        · obtain rfl := Sum.inl.inj (hpti h2)
          exact hk'
        · exact (Sum.inl_ne_inr (hpti h2)).elim
      have hΓi : ∀ {k k' x}, x ∈ Γ k → x ∈ Γ k' → k = k' := fun {k k' x} hx hx' => by
        have h1 : Γ k = Γ k' :=
          (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
        rcases ((hΓr k).symm.trans (h1 ▸ hΓr k')).subset (Or.inl rfl) with h2 | h2
        · exact Sum.inl.inj (hpti h2)
        · exact (Sum.inl_ne_inr (hpti h2)).elim
      have hΓ : ∀ x ∈ C ∩ A, ∃ k, x ∈ Γ k := fun x hx => by
        obtain ⟨k, hk, -⟩ := hcomp x hx
        exact ⟨k, hk.subset (mem_connectedComponentIn hx)⟩
      have hcontp : ContinuousOn (fun w : ℝ × ℝ => shadow H κ w.2 (ξ w.1)) (Icc (-1) 1 ×ˢ univ) :=
        (continuous_fst.comp (hκ.contMDiff.continuous.comp
          (continuous_outCollar_mk H))).comp_continuousOn (continuousOn_snd.prodMk
            ((P.contMDiffOn_interval i).continuousOn.comp continuousOn_fst fun w hw => hw.1))
      let V : Fin (σ h.1) → Set F := fun k =>
        (fun r => shadow H κ r (ξ (cableCentre (σ h.1) k))) '' Icc 0 d
      have hVp : ∀ k, IsPreconnected (V k) := fun k => isPreconnected_Icc.image _
        (hcontp.comp (f := fun r => (cableCentre (σ h.1) k, r)) (by fun_prop)
          fun r _ => ⟨hcI k, mem_univ _⟩)
      have hVΓ : ∀ k, V k ⊆ Γ k := fun k => by
        refine (hVp k).subset_connectedComponentIn ⟨0, ⟨le_rfl, hd.le⟩, (hpt1 k).symm⟩ ?_
        rintro _ ⟨r, hr, rfl⟩
        refine ⟨(hv _ (hξl _ (hcI k)) r ⟨hr.1, hr.2.trans_lt hdε₁⟩).2
          (hpt1 k ▸ (hptC (.inl k)).1), ?_⟩
        rcases hr.1.eq_or_lt with rfl | hr0
        · show shadow H κ 0 _ ∈ A
          rw [← hpt1]
          exact (hptC (.inl k)).2
        · exact image_mono hIoo (hopen _ (abs_le.1 (hσt _ k)) r ⟨hr0, hr.2⟩)
      -- their parts below the drawing
      obtain ⟨Z, hZ, hZd⟩ := hκ.exists_isClosed_depth hlev hdd.le
      replace hZd : ∀ x ∈ A, (x ∈ Z ↔ ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 d, shadow H κ r y ≠ x) :=
        fun x hx => by
          obtain ⟨w, hw, -⟩ := hκ.inside x (Or.inr (mem_iUnion.2 ⟨h.1, hx⟩))
          have h1 := hZd w (congrArg Prod.snd hw)
          rwa [hw] at h1
      have hΓA : ∀ k, Γ k ⊆ C ∩ A := fun k => connectedComponentIn_subset _ _
      let p : Fin (σ h.1) → F := fun k => shadow H κ d (ξ (cableCentre (σ h.1) k))
      have hpΓ : ∀ k, p k ∈ Γ k := fun k => hVΓ k ⟨d, ⟨hd.le, le_rfl⟩, rfl⟩
      have hpZ : ∀ k, p k ∈ Z := fun k => (hZd _ (hΓA k (hpΓ k)).2).2 fun y hy r hr h1 =>
        hr.2.ne (hinj hy (hξl _ (hcI k)) (Ico_subset_Icc_self hr) ⟨hd.le, le_rfl⟩ h1).1
      have hUV : ∀ k, Γ k ∩ Z ∩ V k = {p k} := fun k => by
        refine Subset.antisymm ?_ (singleton_subset_iff.2
          ⟨⟨hpΓ k, hpZ k⟩, d, ⟨hd.le, le_rfl⟩, rfl⟩)
        rintro _ ⟨⟨h1, h2⟩, r, hr, rfl⟩
        rcases hr.2.eq_or_lt with rfl | hrd
        · rfl
        · exact ((hZd _ (hΓA k h1).2).1 h2 _ (hξl _ (hcI k)) r ⟨hr.1, hrd⟩ rfl).elim
      have hΓU : ∀ k, Γ k ∩ Z ∪ V k = Γ k := fun k => by
        refine Subset.antisymm (union_subset inter_subset_left (hVΓ k)) fun x hx => ?_
        by_cases hxZ : x ∈ Z
        · exact Or.inl ⟨hx, hxZ⟩
        · rw [hZd _ (hΓA k hx).2] at hxZ
          push Not at hxZ
          obtain ⟨y, hy, r, hr, rfl⟩ := hxZ
          obtain ⟨k', rfl⟩ := hstrand y hy r (Ico_subset_Icc_self hr) (hΓA k hx).1 (hΓA k hx).2
          have h1 : shadow H κ r (ξ (cableCentre (σ h.1) k')) ∈ V k' :=
            ⟨r, Ico_subset_Icc_self hr, rfl⟩
          obtain rfl := hΓi hx (hVΓ k' h1)
          exact Or.inr h1
      have hΓc : ∀ k, IsClosed (Γ k) := fun k =>
        isClosed_connectedComponentIn_of_isClosed
          (hCc.isClosed.inter (isCompact_strip G h.1).isClosed) _
      have hU : ∀ k, IsClosed (Γ k ∩ Z) ∧ IsPreconnected (Γ k ∩ Z) := fun k => by
        have hVc : IsClosed (V k) := (isCompact_Icc.image_of_continuousOn
          (hcontp.comp (f := fun r => (cableCentre (σ h.1) k, r)) (by fun_prop)
            fun r _ => ⟨hcI k, mem_univ _⟩)).isClosed
        refine ⟨(hΓc k).inter hZ, isPreconnected_of_inter_eq_singleton ((hΓc k).inter hZ) hVc ?_
          (hUV k)⟩
        rw [hΓU]
        exact isPreconnected_connectedComponentIn
      -- the drawing
      let pict : ℝ × ℝ → F := fun w => shadow H κ w.2 (ξ w.1)
      have hKY : ∀ z, K z ⊆ Y := fun z => hYK ▸ subset_iUnion K z
      have hpicti : ∀ w ∈ Y, ∀ w' ∈ Y, pict w = pict w' → w = w' := fun w hw w' hw' h1 => by
        obtain ⟨h2, h3⟩ := hinj (hξl _ (hI _ (hYd w hw).2)) (hξl _ (hI _ (hYd w' hw').2))
          (hYd w hw).1 (hYd w' hw').1 h1
        exact Prod.ext (hξi _ (hI _ (hYd w hw).2) _ (hI _ (hYd w' hw').2) h3) h2
      have hpK : ∀ z, IsClosed (pict '' K z) ∧ IsPreconnected (pict '' K z) := fun z => by
        have h1 : ContinuousOn pict (K z) := hcontp.mono fun w hw =>
          ⟨hI _ (hYd w (hKY z hw)).2, mem_univ _⟩
        exact ⟨((hK z).1.image_of_continuousOn h1).isClosed, (hK z).2.1.isPreconnected.image _ h1⟩
      have hpKK : ∀ z w, pict '' K z = pict '' K w ∨ Disjoint (pict '' K z) (pict '' K w) := by
        intro z w
        by_cases h1 : w = z
        · exact Or.inl (by rw [h1])
        by_cases h2 : w = M.partner z
        · exact Or.inl (by rw [h2, (hK z).2.2.2.1])
        · refine Or.inr (Set.disjoint_left.2 ?_)
          rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h3⟩
          obtain rfl := hpicti u' (hKY w hu') u (hKY z hu) h3
          exact disjoint_left.1 (hKK z w h1 h2) hu hu'
      have hpm : ∀ z k, p k ∈ pict '' K z ↔ .inr k = z ∨ .inr k = M.partner z := fun z k => by
        have h1 : ∀ k, (cableCentre (σ h.1) k, d) ∈ K (.inr k) := fun k => (hK (.inr k)).2.2.1
        constructor
        · rintro ⟨w, hw, hwk⟩
          obtain rfl := hpicti w (hKY z hw) _ (hKY _ (h1 k)) hwk
          obtain ⟨k', hk', h2⟩ := (hKe z _ hw).2 rfl
          obtain rfl : k = k' := hΓi (hpΓ k) (by
            rw [show p k = p k' from congrArg pict hk']
            exact hpΓ k')
          exact h2
        · rintro (rfl | h2)
          · exact ⟨_, h1 k, rfl⟩
          · exact ⟨_, (hK z).2.2.2.1 ▸ h2 ▸ h1 k, rfl⟩
      have hKU : ∀ j, Γ j ∩ Z ∩ ⋃ z, pict '' K z = {p j} := fun j => by
        refine Subset.antisymm ?_ (singleton_subset_iff.2
          ⟨⟨hpΓ j, hpZ j⟩, mem_iUnion.2 ⟨.inr j, (hpm _ j).2 (Or.inl rfl)⟩⟩)
        rintro x ⟨⟨hx, hxZ⟩, hx'⟩
        obtain ⟨z, w, hw, rfl⟩ := mem_iUnion.1 hx'
        have h1 := hYd w (hKY z hw)
        rcases h1.1.2.eq_or_lt with h2 | h2
        · obtain ⟨k, rfl, -⟩ := (hKe z w hw).2 h2
          obtain rfl := hΓi hx (hpΓ k)
          rfl
        · exact ((hZd _ (hΓA j hx).2).1 hxZ _ (hξl _ (hI _ h1.2)) _ ⟨h1.1.1, h2⟩ rfl).elim
      have hun : C' ∩ A = (⋃ z, pict '' K z) ∪ ⋃ k, Γ k ∩ Z := by
        refine Subset.antisymm (fun x hx => ?_)
          (union_subset (iUnion_subset fun z => ?_) (iUnion_subset fun k x hx => ?_))
        · by_cases hxZ : x ∈ Z
          · obtain ⟨k, hk⟩ := hΓ x ⟨(hdraw.off x ((hZd x hx.2).1 hxZ)).1 hx.1, hx.2⟩
            exact Or.inr (mem_iUnion.2 ⟨k, hk, hxZ⟩)
          · rw [hZd x hx.2] at hxZ
            push Not at hxZ
            obtain ⟨y, hy, r, hr, rfl⟩ := hxZ
            rcases (hdraw.mem_iff y hy r (Ico_subset_Icc_self hr)).1 hx.1 with
              ⟨w, hw, rfl, rfl⟩ | ⟨h1, h2⟩
            · obtain ⟨z, hz⟩ := mem_iUnion.1 (hYK ▸ hw)
              exact Or.inl (mem_iUnion.2 ⟨z, w, hz, rfl⟩)
            · obtain ⟨k, rfl⟩ := hstrand y hy r (Ico_subset_Icc_self hr)
                ((hv y hy r ⟨hr.1, hr.2.trans hdε₁⟩).2 h1) hx.2
              exact (h2 ⟨_, hcI k, rfl⟩).elim
        · rintro _ ⟨w, hw, rfl⟩
          have h1 := hYd w (hKY z hw)
          refine ⟨(hdraw.mem_iff _ (hξl _ (hI _ h1.2)) _ h1.1).2
            (Or.inl ⟨w, hKY z hw, rfl, rfl⟩), ?_⟩
          rcases h1.1.1.eq_or_lt with h2 | h2
          · show shadow H κ w.2 _ ∈ A
            rw [← h2, hξ0 _ (hI _ h1.2)]
            exact ⟨_, hmem _ _ (sign_mul_mem hε (hI _ h1.2)), rfl⟩
          · exact image_mono hIoo (hopen _ h1.2 _ ⟨h2, h1.1.2⟩)
        · have h1 := hΓA k hx.1
          exact ⟨(hdraw.off x ((hZd x h1.2).1 hx.2)).2 h1.1, h1.2⟩
      intro x hx
      obtain ⟨z, hz⟩ : ∃ z, x ∈ pict '' K z ∪
          ⋃ k ∈ {k | (pict '' K z ∩ (Γ k ∩ Z)).Nonempty}, Γ k ∩ Z := by
        rcases hun.subset hx with hx | hx
        · exact (mem_iUnion.1 hx).imp fun z => Or.inl
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
          exact ⟨.inr k, Or.inr (mem_iUnion₂.2
            ⟨k, ⟨p k, (hpm _ k).2 (Or.inl rfl), hpΓ k, hpZ k⟩, hk⟩)⟩
      have key : ∀ w, pt w ∈ pict '' K z ∪
          ⋃ k ∈ {k | (pict '' K z ∩ (Γ k ∩ Z)).Nonempty}, Γ k ∩ Z ↔ w = z ∨ w = M.partner z := by
        have hopen' : ∀ k, pt (.inr k) ∉ A' := fun k => disjoint_left.1 (hends h.1 !h.2) (by
          rw [hpt2]
          exact ((hC.2.1 h.1 !h.2).superset ⟨_, rfl⟩).2)
        rintro (k | k)
        · have h1 : pt (.inl k) = pict (cableCentre (σ h.1) k, 0) := hpt1 k
          constructor
          · rintro (⟨w, hw, hwk⟩ | hx)
            · obtain rfl := hpicti w (hKY z hw) _ (hYu k) (hwk.trans h1)
              obtain ⟨k', hk', h2⟩ := (hKe z _ hw).1 rfl
              obtain rfl := Sum.inl.inj (hpti (h1.trans ((congrArg pict hk').trans (hpt1 k').symm)))
              exact h2
            · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hx
              rw [hpt1 k] at hj
              exact ((hZd _ (hΓA j hj.1).2).1 hj.2 _ (hξl _ (hcI k)) 0 ⟨le_rfl, hd⟩ rfl).elim
          · intro h2
            refine Or.inl ⟨(cableCentre (σ h.1) k, 0), ?_, h1.symm⟩
            have h3 : (cableCentre (σ h.1) k, 0) ∈ K (.inl k) := (hK (.inl k)).2.2.1
            rcases h2 with rfl | h2
            exacts [h3, (hK z).2.2.2.1 ▸ h2 ▸ h3]
        · constructor
          · rintro (⟨w, hw, hwk⟩ | hx)
            · exfalso
              have h1 := hYd w (hKY z hw)
              rcases h1.1.1.eq_or_lt with h2 | h2
              · obtain ⟨j, rfl, -⟩ := (hKe z w hw).1 h2.symm
                exact Sum.inl_ne_inr (hpti ((hpt1 j).trans hwk))
              · exact hopen' k (hwk ▸ hopen _ h1.2 _ ⟨h2, h1.1.2⟩)
            · obtain ⟨j, ⟨q, hq, hq'⟩, hj⟩ := mem_iUnion₂.1 hx
              obtain rfl := (hKU j).subset ⟨hq', mem_iUnion.2 ⟨z, hq⟩⟩
              rcases (hΓr j).subset ⟨hj.1, _, rfl⟩ with h1 | h1
              · exact (Sum.inl_ne_inr (hpti h1).symm).elim
              · obtain rfl := Sum.inr.inj (hpti h1)
                exact (hpm z k).1 hq
          · intro h2
            refine Or.inr (mem_iUnion₂.2 ⟨k, ⟨p k, (hpm z k).2 h2, hpΓ k, hpZ k⟩,
              ((hΓr k).superset (Or.inr rfl)).1, (hZd _ (hptC _).2).2 fun y hy r hr h3 => ?_⟩)
            obtain ⟨j, rfl⟩ := hstrand y hy r (Ico_subset_Icc_self hr) (h3 ▸ (hptC _).1)
              (h3 ▸ (hptC _).2)
            rcases hr.1.eq_or_lt with rfl | hr0
            · exact Sum.inl_ne_inr (hpti ((hpt1 j).trans h3))
            · exact hopen' k (h3 ▸ hopen _ (abs_le.1 (hσt _ j)) r ⟨hr0, hr.2.le⟩)
      refine ⟨sw z, ?_⟩
      rw [hun, connectedComponentIn_union_tails hpK hpKK hU (fun j j' h1 => disjoint_left.2
        fun x hx hx' => h1 (hΓi hx.1 hx'.1)) (fun j => ⟨p j, hKU j⟩) hz, hptr, update_self,
        show G.diagramPoint σ h.1 (E'.1 (sw z)) = pt (M.partner z) from congrArg _ (hE' z)]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hy, w, rfl⟩
        rcases (key w).1 hy with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · rintro _ (rfl | rfl)
        exacts [⟨(key _).2 (Or.inl rfl), _, rfl⟩, ⟨(key _).2 (Or.inr rfl), _, rfl⟩]
    · rw [hinter, update_of_ne he]
      · exact hC.2.2.1 e
      · exact (disjoint_strip_strip G he).mono_right
          (image_mono hIoo)
  · rw [hinter _ (hdiscs v)]
    exact hC.2.2.2 v hv

end IsFlatPresentation

end FurtherTheorems.GraphLikeBasis
