/-
Dual loops of an open book near a page of another one are isotopic to loops threaded through it.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.FlatStar
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopLevels
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.FreeLegs
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LegsThreaded
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedBook
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedStrips
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PageLoops
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.LoopChange

/-!
# Loops near a page are threaded

The dual loops of an open book that lie near a page of another one, in general position, are laid
into this page near their common point, and then they are threaded through the book.  Some of the
loops may run over the skeleton of this page; they stay where they are.

## Main results

* `FurtherProofs.ContactClass.exists_isThreadedLoops_of_isLegFlow`: the isotopy to the threaded
  loops, with a given leg flow.
* `FurtherProofs.ContactClass.exists_isThreadedLoops`: the isotopy to the threaded loops.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open FarFloer.Contact FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A function and a vector are moved by a diffeomorphism. -/
theorem rate_comp_symm {f : M → ℝ} (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {x : M}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (v : TangentSpace (𝓡 3) x) :
    rate (f ∘ Φ.symm) (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x v) = rate f x v := by
  have h1 : (f ∘ Φ.symm) ∘ Φ = f := funext fun y => congrArg f (Φ.symm_apply_apply y)
  have h2 := mfderiv_comp_apply x (g := f ∘ Φ.symm) (I'' := 𝓘(ℝ, ℝ))
    (MDifferentiableAt.comp (g := f) (Φ x) (by rwa [Φ.symm_apply_apply])
      (Φ.symm.contMDiff.mdifferentiable (by simp) _)) (Φ.contMDiff.mdifferentiable (by simp) x) v
  rw [h1] at h2
  exact h2.symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- Thinner tubes lie in the tubes. -/
theorem closedTube_subset_of_apply_eq {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T T' : Knot.Tube L} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : ∀ i s z, T' i (s, z) = T i (s, ρ * z)) :
    T'.closedTube ⊆ T.closedTube := fun x hx => by
  obtain ⟨i, ⟨s, z⟩, ⟨-, hz⟩, rfl⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨i, (s, ρ * z), ⟨mem_univ _, ?_⟩, (h i s z).symm⟩
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ]
  exact mul_le_one₀ hρ1 (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)

/-- Curves at positive heights over a closed set, but for their ends, stay at some distance. -/
theorem exists_pos_forall_mem_of_abs_lt {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {q : ι → ℝ → X} (hq : ∀ i, Continuous (q i)) {t : ι → ℝ → ℝ} (ht : ∀ i, Continuous (t i))
    {G : Set X} (hG : IsClosed G)
    (hend : ∀ i, ∀ᶠ u in 𝓝[>] (0 : ℝ), q i u ∉ G ∧ q i (1 - u) ∉ G)
    (h0 : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, q i u ∈ G → t i u ≠ 0) :
    ∃ μ > 0, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, q i u ∈ G → |t i u| < μ → u = 0 ∨ u = 1 := by
  have key : ∀ i, ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      ∀ u ∈ Icc (0 : ℝ) 1, q i u ∈ G → |t i u| < μ → u = 0 ∨ u = 1 := fun i => by
    obtain ⟨ε, hε, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hend i)
    rw [mem_Ioi] at hε
    obtain ⟨a, ha, h2⟩ := (isCompact_Icc.inter_right (hG.preimage (hq i))).exists_forall_le'
      (ht i).abs.continuousOn (a := 0) fun u (hu : u ∈ Icc ε (1 - ε) ∩ q i ⁻¹' G) =>
        abs_pos.2 (h0 i u ⟨hε.trans_le hu.1.1, by linarith [hu.1.2]⟩ hu.2)
    filter_upwards [Ioo_mem_nhdsGT ha] with μ hμ u hu hm h3
    by_contra! h4
    have h5 : 0 < u := hu.1.lt_of_ne' h4.1
    have h6 : u < 1 := hu.2.lt_of_ne h4.2
    rcases lt_or_ge u ε with h7 | h7
    · exact (h1 ⟨h5, h7⟩).1 hm
    rcases lt_or_ge (1 - u) ε with h8 | h8
    · exact (h1 ⟨sub_pos.2 h6, h8⟩).2 (by rwa [sub_sub_cancel])
    · exact (h2 u ⟨⟨h7, by linarith⟩, hm⟩).not_gt (h3.trans hμ.2)
  obtain ⟨μ, h1, h2⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨μ, h2, h1⟩

variable [T2Space M] [CompactSpace M] {n n' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {L' : Knot.Link (𝓡 3) M n'}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [CompactSpace P]
  [Nonempty P] {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π π' : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {w : M} {κ : Type} [Finite κ] {F : κ → ℝ × ℝ → M} {g : κ → ℝ → M}

omit [CompactSpace P] in
/-- **Dual loops of a second open book are threaded through a first one**, with legs along a given
flow, and those that run over the skeleton of its page rest. -/
theorem exists_isThreadedLoops_of_isLegFlow (h : IsBookPage o π T H j B lam φ)
    (hg : IsDualLoops π' L' F w g) {ι : Type} {f : ι → κ} (hf : Injective f) (hπw : π w = -1)
    {C η : ℝ} (hC : 0 < C) (hη : 0 < η) (hslab : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      g (f i) u ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
        |seamAngle (-1) (π (g (f i) u))| < 1 / 4)
    (hsys : IsGenericSystem B lam C η (fun i u => pageCoord π H j φ (-1) (g (f i) u))
      (fun i u => seamAngle (-1) (π (g (f i) u))) 0 1)
    (hS : ∀ k ∉ range f, ∀ u ∈ Icc (0 : ℝ) 1,
      g k u ∉ T.closedTube ∧ ∃ p, j p = g k u ∧ φ p ∈ B.skeleton)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M}
    {N : Set M} {r c : ℝ} (hΦ : IsLegFlow π (T.scale ρ hρ.ne') j B lam φ V Φ N r c) {E U C' : Set M}
    (hE : IsClosed E) (hEL : (E ∩ ⋃ i, range (L i)).Finite) (hC' : IsClosed C')
    (hCE : Disjoint C' E) (hUC : ∀ x ∈ U, ∀ s, 0 ≤ s → Φ s x ∈ C')
    (hU : ∀ i, ∀ᶠ u in 𝓝[≥] (0 : ℝ), ∀ p, φ p = pageCoord π H j φ (-1) (g (f i) u) ∨
      φ p = pageCoord π H j φ (-1) (g (f i) (1 - u)) → j p ∈ U)
    (hK : ∀ i, ∀ k ∉ range f, ∀ᶠ u in 𝓝[>] (0 : ℝ),
      pageCoord π H j φ (-1) (g (f i) u) ∉ B.skeleton ∧
        pageCoord π H j φ (-1) (g (f i) (1 - u)) ∉ B.skeleton)
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsTurningField L.carrier π v)
    (hHv : ∀ x, IsMIntegralCurve (fun t => H t x) v) (hvw : dC π' w (v w) ≠ 0) {m : M → ℝ}
    (hm : ∀ᶠ x in 𝓝ˢ (⋃ k, g k '' Icc 0 1), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ m x)
    (hmv : ∀ x ∈ ⋃ k, g k '' Icc 0 1, 0 < rate m x (v x)) :
    ∃ (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (a b : ι → ℝ) (θ : M → ℝ) (Z : Finset ℤ)
      (c : ℤ → ℝ → M) (τ : ℤ → ℝ) (X : (x : M) → TangentSpace (𝓡 3) x),
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ψ t w = w) ∧
      (∀ k ∉ range f, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (g k u) = g k u ∧ X (g k u) = v (g k u)) ∧
      IsThreadedLoops L.carrier π v w (fun i u => ψ 1 (g (f i) u)) a b θ Z c τ ∧
      IsForward o L.carrier π (⋃ i, (fun u => ψ 1 (g (f i) u)) '' Icc 0 1) θ X ∧
      (∀ x ∈ ⋃ k, (fun u => ψ 1 (g k u)) '' Icc 0 1, 0 < rate (m ∘ (ψ 1).symm) x (X x)) ∧
      (∀ i, ∀ u ∈ Icc 0 (a i) ∪ Icc (b i) 1, ψ 1 (g (f i) u) ∉ E) ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (g (f i) u) ∈ L.carrier → ψ 1 (g (f i) u) ∉ E := by
  have : Finite ι := Finite.of_injective f hf
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine ⟨fun _ => Diffeomorph.refl (𝓡 3) M ∞, 0, 0, 0, ∅, fun _ _ => w, 0, v,
      ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, fun _ => rfl,
      fun _ _ _ _ => ⟨rfl, rfl⟩, ⟨?_, by simp, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
        isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩,
      ⟨hv.contMDiff, by simp, by simp⟩, hmv, isEmptyElim, isEmptyElim⟩
    simp only [iUnion_of_empty]
    constructor <;> simp [IsUnfolded, positivePart]
  have : Nonempty ι := ⟨i₀⟩
  have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have h' := h.scale hρ hρ1
  -- the loops in the page
  obtain ⟨q, t, hq, ht, ht4, hqt, hqT, hsys', hq'⟩ := exists_pageLoops h
    (fun i => hg.contMDiff (f i))
    (fun i u _ h0 => hg.mfderiv_ne_zero (f i) u (by rw [h0]; rfl)) hslab hC hsys
  have hqs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (j ∘ q i) := fun i => h.contMDiff_page.comp (hq i)
  have hqB : ∀ i u, j (q i u) ∉ (⋃ i, range (L i)) ∧ π (j (q i u)) = -1 := fun i u =>
    ⟨notMem_binding (hqT i u).1, (hqT i u).2⟩
  have hw : w ∉ (⋃ i, range (L i)) ∧ π w = -1 :=
    ⟨hg.apply_zero (f i₀) ▸ notMem_binding (hslab i₀ 0 h01).1, hπw⟩
  have hqc : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, φ (q i u) = pageCoord π H j φ (-1) (g (f i) u) :=
    fun i u hu => by
    obtain ⟨h2, h3⟩ := (hqt i).self_of_nhdsSet u hu
    refine (h.pageCoord_eq ?_).symm
    rw [← h2, ← h3, ← h.turn_add, neg_add_cancel, h.turn_zero]
  have hend : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, g (f i) u = w → j (q i u) = w ∧ t i u = 0 :=
    fun i u hu h1 => by
    obtain ⟨h2, h3⟩ := (hqt i).self_of_nhdsSet u hu
    rw [h1, hw.2] at h2
    rw [h2, h1] at h3
    simp only [seamAngle, neg_mul, one_mul, neg_neg, sub_self] at h2 h3
    exact ⟨(h.turn_zero _).symm.trans h3, h2⟩
  have h0 := fun i => hend i 0 h01 (hg.apply_zero (f i))
  have h1 := fun i => hend i 1 h11 (hg.apply_one (f i))
  -- the loops at rest
  let G : Set M := ⋃ k ∈ (range f)ᶜ, g k '' Icc 0 1
  have hG : IsClosed G := (toFinite _).isClosed_biUnion fun k _ =>
    (isCompact_Icc.image (hg.contMDiff k).continuous).isClosed
  have hGS : ∀ x ∈ G, x ∉ T.closedTube ∧ ∃ p, j p = x ∧ φ p ∈ B.skeleton := fun x hx => by
    obtain ⟨k, hk, u, hu, rfl⟩ := mem_iUnion₂.1 hx
    exact hS k hk u hu
  have hGπ : ∀ x ∈ G, x ∉ (⋃ i, range (L i)) ∧ π x = -1 := fun x hx => by
    obtain ⟨h2, p, rfl, -⟩ := hGS x hx
    have h3 : j p ∉ ⋃ i, range (L i) := fun hb => h2 (by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hb
      exact mem_iUnion.2 ⟨i, (s, 0), ⟨mem_univ _, by simp⟩, (T.core i s).trans hs⟩)
    exact ⟨h3, (h.range_page.subset (mem_range_self p)).resolve_left h3⟩
  have hGN : ∀ x ∈ G, x ∈ N := fun x hx => hΦ.mem_of_notMem x (fun h2 => (hGS x hx).1
    (closedTube_subset_of_apply_eq (T' := (T.scale ρ hρ.ne').scale (1 / 2) (by norm_num))
      (ρ := ρ / 2) (by positivity) (by linarith) (fun i s z => by
        simp only [Knot.Tube.scale_apply]
        congr 2
        push_cast
        ring) h2)) (hGπ x hx).2
  have hGq : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, j (q i u) ∈ G → ∃ k ∉ range f,
      (∃ u' ∈ Icc (0 : ℝ) 1, g k u' = j (q i u)) ∧
        pageCoord π H j φ (-1) (g (f i) u) ∈ B.skeleton := fun i u hu h2 => by
    obtain ⟨k, hk, h3⟩ := mem_iUnion₂.1 h2
    obtain ⟨-, p, hp, hpB⟩ := hGS _ h2
    exact ⟨k, hk, h3, hqc i u hu ▸ h.injective_page hp ▸ hpB⟩
  obtain ⟨μ, hμ, hGμ⟩ := exists_pos_forall_mem_of_abs_lt (fun i => (hqs i).continuous)
    (fun i => (ht i).continuous) hG (fun i => by
      filter_upwards [eventually_all.2 fun k => eventually_imp_distrib_left.2 (hK i k),
        Ioo_mem_nhdsGT one_pos] with u h2 hu
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · obtain ⟨k, hk, -, h4⟩ := hGq i u (Ioo_subset_Icc_self hu) h3
        exact (h2 k hk).1 h4
      · obtain ⟨k, hk, -, h4⟩ := hGq i (1 - u) ⟨sub_nonneg.2 hu.2.le, sub_le_self _ hu.1.le⟩ h3
        exact (h2 k hk).2 h4) fun i u hu h2 h3 => by
      obtain ⟨k, hk, ⟨u', hu', h4⟩, -⟩ := hGq i u (Ioo_subset_Icc_self hu) h2
      have h5 := ((hqt i).self_of_nhdsSet u (Ioo_subset_Icc_self hu)).2
      rw [h3, h.turn_zero] at h5
      exact hk ⟨i, (hg.eq_of_eq (f i) k u hu u' hu' (h5.symm.trans h4.symm)).1⟩
  -- levels for all ways to lay the ends of the loops into the page
  obtain ⟨n₀, l, δ, s₀, ε, hδ, -, hε, hlev⟩ := hΦ.exists_isLoopLegs h' hC hη hq hsys'
    (fun i u _ => ⟨hΦ.mem_of_notMem _ (fun h2 => (hqT i u).1
      (closedTube_subset_of_apply_eq (T' := (T.scale ρ hρ.ne').scale (1 / 2) (by norm_num))
        hρ.le hρ1 (fun i s z => by
          simp only [Knot.Tube.scale_apply]
          congr 2
          ring) h2)) (hqT i u).2, (hqT i u).2⟩) hq' h0 h1
    (fun i => by
      filter_upwards [hU i, Icc_mem_nhdsGE one_pos] with u h2 hu
      exact ⟨h2 _ (.inl (hqc i u hu)),
        h2 _ (.inr (hqc i _ ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩))⟩)
    (fun x hx => (hGS x hx).2.imp fun p hp => ⟨hp.1, hGN x hx, hp.2⟩) hμ hGμ
  -- all loops leave the point along the rays of a surface
  obtain ⟨χ, a₀, hχ, hχd, hχπ, -, -, hga⟩ := hg.exists_star
  have hχ0 : χ 0 = w := by
    have h1 := (hga (f i₀)).self_of_nhds.1
    rwa [Complex.ofReal_zero, zero_mul, hg.apply_zero, eq_comm] at h1
  have hχv : ∀ (z : ℂ) (c : ℝ), (show Space3 from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 z) =
      c • (show Space3 from v (χ 0)) → z = 0 ∧ c = 0 := fun z c hz => by
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) π' (χ 0) := by
      by_contra h3
      rw [hχ0] at h3
      exact hvw (by rw [dC, mfderiv_zero_of_not_mdifferentiableAt h3]; rfl)
    have h3 := mfderiv_comp_apply (0 : ℂ) (I := 𝓘(ℝ, ℂ)) h2
      (hχ.self_of_nhds.mdifferentiableAt (by simp)) z
    have h4 : π' ∘ χ =ᶠ[𝓝 0] fun _ => -1 := hχπ
    rw [h4.mfderiv_eq, mfderiv_const] at h3
    have h5 : ∀ {x : M}, x = w → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π' x
        (c • (show Space3 from v x))) = 0 → c = 0 := by
      rintro x rfl h5
      exact (smul_eq_zero.1 ((map_smul (show Space3 →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π' x) c
        (show Space3 from v x)).symm.trans h5)).resolve_right hvw
    obtain rfl := h5 hχ0 ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π' (χ 0)) hz).symm.trans h3.symm)
    rw [zero_smul] at hz
    exact ⟨hχd (hz.trans (map_zero _).symm), rfl⟩
  let f' : ι ⊕ {k // k ∉ range f} → κ := Sum.elim f Subtype.val
  let q' : ι ⊕ {k // k ∉ range f} → ℝ → M := Sum.elim (fun i => j ∘ q i) fun k => g k
  let t₁ : ι ⊕ {k // k ∉ range f} → ℝ → ℝ := Sum.elim t fun _ _ => 0
  have hgq : ∀ k, ∀ᶠ u in 𝓝ˢ (Icc (0 : ℝ) 1), H (t₁ k u) (q' k u) = g (f' k) u := by
    rintro (i | k)
    · exact (hqt i).mono fun u h2 => h2.2
    · exact .of_forall fun u => h.turn_zero _
  obtain ⟨Ψ₁, t', hΨ₁, hΨ₁w, -, ht's, ht'0, ht't, hΨ₁q, hΨ₁v⟩ := exists_isotopy_flat_star
    h.contMDiff_turn h.turn_zero hHv h.turn_add hχ hχv hv L.isClosed_carrier hw hχ0 (q := q')
    (t := t₁) (by
      rintro (i | k) u -
      · exact (hqs i).contMDiffAt
      · exact (hg.contMDiff k).contMDiffAt) (by
      rintro (i | k) u hu
      · exact hqB i u
      · exact hGπ _ (mem_iUnion₂.2 ⟨k, k.2, u, hu, rfl⟩)) (by
      rintro (i | k) u -
      · exact (ht i).contDiffAt
      · exact contDiffAt_const) (by
      rintro (i | k)
      · exact ⟨(h0 i).2, (h1 i).2⟩
      · exact ⟨rfl, rfl⟩) (fun k u hu h2 => hu.1.ne' (hg.eq_of_eq (f' k) (f' k) u hu 0 h01
      (((hgq k).self_of_nhdsSet u (Ioo_subset_Icc_self hu)).symm.trans
        (h2.trans (hg.apply_zero _).symm))).2) (a := fun p => a₀ (f' p.1, p.2)) (fun k => by
      have h2 : Tendsto (fun u : ℝ => 1 - u) (𝓝 0) (𝓝 1) := by
        simpa using (continuous_sub_left (1 : ℝ)).tendsto 0
      filter_upwards [hga (f' k), (hgq k).filter_mono (nhds_le_nhdsSet h01),
        h2.eventually ((hgq k).filter_mono (nhds_le_nhdsSet h11))] with u h3 h4 h5
      exact ⟨h4.trans h3.1, h5.trans h3.2⟩) univ_mem hε
  obtain ⟨hlegs, hlegsG, hlegs'⟩ := hlev (fun i => t' (.inl i))
    (fun i u _ => (ht's (.inl i)).contDiffAt) fun i => ht't (.inl i)
  obtain ⟨Ψ₂, a, b, θ, Z, c, τ, X, hΨ₂, hΨ₂G, hΨ₂w, hthr, hfor, hXv, hX, hroot, hbind⟩ :=
    hlegs.exists_isThreadedLoops h' hΦ hδ hqs hqB (fun i => ht's (.inl i)) (fun i u hu => by
      have h2 := abs_sub_left_of_mem_uIcc (ht't (.inl i) u hu).1
      rw [sub_zero, sub_zero] at h2
      exact h2.trans_lt (ht4 i u)) (fun i => ht'0 (.inl i)) (fun i => (hlegs' i).1) hC' hE hEL hCE
      hUC (fun i => (hlegs' i).2) hHv hG (fun x hx => (hGπ x hx).2)
      (fun i p hp => hΦ.lt_norm i p (hGN _ hp))
      fun i hi h2 k u hu h3 s => hlegsG i hi h2 k u hu s h3
  -- both isotopies together
  have hψg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      Ψ₂ 1 (Ψ₁ 1 (g (f i) u)) = Ψ₂ 1 (H (t' (.inl i) u) (j (q i u))) := fun i u hu => by
    rw [← ((hqt i).self_of_nhdsSet u hu).2]
    exact congrArg (Ψ₂ 1) (hΨ₁q (.inl i) u hu)
  have hrest : ∀ k ∉ range f, ∀ u ∈ Icc (0 : ℝ) 1,
      Ψ₁ 1 (g k u) = g k u ∧ Ψ₂ 1 =ᶠ[𝓝 (g k u)] id ∧ X (g k u) = v (g k u) := fun k hk u hu => by
    have hx : g k u ∈ G := mem_iUnion₂.2 ⟨k, hk, u, hu, rfl⟩
    have h2 := hΨ₁q (.inr ⟨k, hk⟩) u hu
    rw [show t' (.inr ⟨k, hk⟩) u = 0 by simpa [t₁] using (ht't (.inr ⟨k, hk⟩) u hu).1] at h2
    refine ⟨((congrArg (Ψ₁ 1) (h.turn_zero _)).symm.trans h2).trans (h.turn_zero _),
      (hΨ₂G.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => hy 1, hXv _ fun h3 => (hGS _ hx).1
        (closedTube_subset_of_apply_eq hρ.le hρ1 (fun i s z => T.scale_apply ρ hρ.ne' i s z) h3)⟩
  have hΓ : ⋃ i, (fun u => Ψ₂ 1 (Ψ₁ 1 (g (f i) u))) '' Icc 0 1 =
      ⋃ i, (fun u => Ψ₂ 1 (H (t' (.inl i) u) (j (q i u)))) '' Icc 0 1 :=
    iUnion_congr fun i => image_congr (hψg i)
  have hab : ∀ i, ∀ u ∈ Icc 0 (a i) ∪ Icc (b i) 1, u ∈ Icc (0 : ℝ) 1 := fun i u hu => by
    obtain ⟨h2, h3, h4⟩ := hthr.lt i
    exact hu.elim (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨by linarith [h.1], h.2⟩
  have hg' := hg.mapDiffeo ((Ψ₁ 1).trans (Ψ₂ 1))
  refine ⟨fun s => (Ψ₁ s).trans (Ψ₂ s), a, b, θ, Z, c, τ, X, isotopy_trans hΨ₁ hΨ₂,
    fun s => (congrArg (Ψ₂ s) (hΨ₁w s)).trans (hΨ₂w s), fun k hk u hu => ?_,
    hthr.congr (fun i => hg'.contMDiff (f i)) (fun i u _ h2 => hg'.mfderiv_ne_zero (f i) u
      (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) h2)) hψg,
    hΓ ▸ hfor, fun x hx => ?_, fun i u hu => ?_, fun i u hu hB => ?_⟩
  · obtain ⟨h2, h3, h4⟩ := hrest k hk u hu
    exact ⟨(congrArg (Ψ₂ 1) h2).trans h3.self_of_nhds, h4⟩
  · obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
    have hx₀ : g k u ∈ ⋃ i, g i '' Icc 0 1 := mem_iUnion.2 ⟨k, u, hu, rfl⟩
    have h3 : mfderiv (𝓡 3) (𝓡 3) (Ψ₂ 1) (Ψ₁ 1 (g k u)) (v (Ψ₁ 1 (g k u))) =
        (show Space3 from X (Ψ₂ 1 (Ψ₁ 1 (g k u)))) := by
      by_cases hk : k ∈ range f
      · obtain ⟨i, rfl⟩ := hk
        have h2 : Ψ₁ 1 (g (f i) u) = H (t' (.inl i) u) ((j ∘ q i) u) :=
          (Ψ₂ 1).injective (hψg i u hu)
        rw [h2]
        exact hX i u hu
      · obtain ⟨h2, h3, h4⟩ := hrest k hk u hu
        rw [h2, h3.mfderiv_eq, mfderiv_id, h3.self_of_nhds]
        exact h4.symm
    obtain ⟨c₁, hc₁, h4⟩ := hΨ₁v (g k u)
    have h5 := rate_comp_symm ((Ψ₁ 1).trans (Ψ₂ 1))
      ((hm.self_of_nhdsSet _ hx₀).mdifferentiableAt (by simp)) (v (g k u))
    have h6 := mfderiv_comp_apply (g k u) ((Ψ₂ 1).mdifferentiable (by simp) (Ψ₁ 1 (g k u)))
      ((Ψ₁ 1).mdifferentiable (by simp) (g k u)) (v (g k u))
    rw [h4] at h6
    have h7 : (show Space3 from mfderiv (𝓡 3) (𝓡 3) ((Ψ₁ 1).trans (Ψ₂ 1)) (g k u) (v (g k u))) =
        c₁ • (show Space3 from X (Ψ₂ 1 (Ψ₁ 1 (g k u)))) :=
      h6.trans ((map_smul (show Space3 →L[ℝ] Space3 from mfderiv (𝓡 3) (𝓡 3) (Ψ₂ 1)
        (Ψ₁ 1 (g k u))) c₁ (show Space3 from v (Ψ₁ 1 (g k u)))).trans (congrArg (c₁ • ·) h3))
    let A : Space3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (m ∘ ((Ψ₁ 1).trans (Ψ₂ 1)).symm)
      (Ψ₂ 1 (Ψ₁ 1 (g k u)))
    have h8 : 0 < A (c₁ • (show Space3 from X (Ψ₂ 1 (Ψ₁ 1 (g k u))))) :=
      (hmv _ hx₀).trans_eq (h5.symm.trans (congrArg A h7))
    rw [map_smul] at h8
    exact (mul_pos_iff_of_pos_left hc₁).1 h8
  · exact (hψg i u (hab i u hu)).symm ▸ hroot i u hu
  · exact (hψg i u hu).symm ▸ hbind i u hu ((hψg i u hu) ▸ hB)

/-- **Dual loops of a second open book are threaded through a first one.** -/
theorem exists_isThreadedLoops [Nonempty κ] (h : IsBookPage o π T H j B lam φ)
    (hg : IsDualLoops π' L' F w g) {C η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hslab : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, g i u ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
      |seamAngle (-1) (π (g i u))| < 1 / 4)
    (hsys : IsGenericSystem B lam C η (fun i u => pageCoord π H j φ (-1) (g i u))
      (fun i u => seamAngle (-1) (π (g i u))) 0 1)
    {p : P} {y v₀ : ℝ} (hp : j p = w) (hpy : HasDirection B (φ p) y v₀)
    (hy : ∀ k : ℕ, (y : Real.Angle) ≠ (Real.pi * k / d : ℝ)) {E : Set M} (hE : IsClosed E)
    (hEL : (E ∩ ⋃ i, range (L i)).Finite)
    (hEw : ∀ p' y' v', HasDirection B (φ p') y' v' → (y' : Real.Angle) = y → v₀ ≤ v' → j p' ∉ E)
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsTurningField L.carrier π v)
    (hHv : ∀ x, IsMIntegralCurve (fun t => H t x) v) (hvw : dC π' w (v w) ≠ 0) {f : M → ℝ}
    (hf : ∀ᶠ x in 𝓝ˢ (⋃ i, g i '' Icc 0 1), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hfv : ∀ x ∈ ⋃ i, g i '' Icc 0 1, 0 < rate f x (v x)) :
    ∃ (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (a b : κ → ℝ) (θ : M → ℝ) (S : Finset ℤ)
      (c : ℤ → ℝ → M) (τ : ℤ → ℝ) (N : (x : M) → TangentSpace (𝓡 3) x),
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ψ t w = w) ∧
      IsThreadedLoops L.carrier π v w (fun i u => ψ 1 (g i u)) a b θ S c τ ∧
      IsForward o L.carrier π (⋃ i, (fun u => ψ 1 (g i u)) '' Icc 0 1) θ N ∧
      (∀ x ∈ ⋃ i, (fun u => ψ 1 (g i u)) '' Icc 0 1, 0 < rate (f ∘ (ψ 1).symm) x (N x)) ∧
      (∀ i, ∀ u ∈ Icc 0 (a i) ∪ Icc (b i) 1, ψ 1 (g i u) ∉ E) ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (g i u) ∈ L.carrier → ψ 1 (g i u) ∉ E := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hwT := (hslab i₀ 0 ⟨le_rfl, zero_le_one⟩).1
  rw [hg.apply_zero] at hwT
  have hπw : π w = -1 := (h.range_page.subset ⟨p, hp⟩).resolve_left (notMem_binding hwT)
  -- free legs near the point
  obtain ⟨ρ, hρ, hρ1, V, Φ, S, r, c, hΦ, U, hU, C', hC', hCE, hUC⟩ := exists_isLegFlow_of_notMem h
    (hp ▸ hwT) hpy hy hE hEw
  have hUw : ∀ᶠ x in 𝓝 w, ∀ p', φ p' = pageCoord π H j φ (-1) x → j p' ∈ U := by
    have h2 : ContinuousAt (fun x => H (-seamAngle (-1) (π x)) x) w :=
      ContinuousAt.comp (g := fun q : ℝ × M => H q.1 q.2) h.contMDiff_turn.continuous.continuousAt
        ((ContinuousAt.comp (f := π) (contDiffAt_seamAngle (by simp [hπw])).continuousAt
          (h.isOpenBook.1 _ (notMem_binding hwT)).1.continuousAt).neg.prodMk continuousAt_id)
    filter_upwards [h2.eventually_mem (by simpa [hπw, seamAngle, h.turn_zero] using hp ▸ hU),
      L.isClosed_carrier.isOpen_compl.mem_nhds (notMem_binding hwT)] with x hx hxL p' hp'
    obtain ⟨p₁, h3⟩ := h.exists_apply_eq (c := -1) (by simp) hxL
    rwa [h.injective_coord (hp'.trans (h.pageCoord_eq h3)), h3]
  have hUg : ∀ i, ∀ᶠ u in 𝓝[≥] (0 : ℝ), ∀ p', φ p' = pageCoord π H j φ (-1) (g i u) ∨
      φ p' = pageCoord π H j φ (-1) (g i (1 - u)) → j p' ∈ U := fun i => by
    have hc := (hg.contMDiff i).continuous
    filter_upwards [((hc.tendsto' 0 w (hg.apply_zero i)).eventually hUw).filter_mono
        nhdsWithin_le_nhds, (((hc.comp (continuous_sub_left 1)).tendsto' 0 w
          (by simpa using hg.apply_one i)).eventually hUw).filter_mono nhdsWithin_le_nhds]
      with u h2 h3 p' h4 using h4.elim (h2 p') (h3 p')
  have hid : ∀ {k : κ}, k ∉ range (id : κ → κ) → False := fun hk => hk ⟨_, rfl⟩
  obtain ⟨ψ, a, b, θ, Z, c, τ, N, hψ, hψw, -, h1⟩ := exists_isThreadedLoops_of_isLegFlow h hg
    injective_id hπw hC hη hslab hsys (fun _ hk => (hid hk).elim) hρ hρ1 hΦ hE hEL hC' hCE hUC hUg
    (fun _ _ hk => (hid hk).elim) hv hHv hvw hf hfv
  exact ⟨ψ, a, b, θ, Z, c, τ, N, hψ, hψw, h1⟩

end FurtherProofs.ContactClass
