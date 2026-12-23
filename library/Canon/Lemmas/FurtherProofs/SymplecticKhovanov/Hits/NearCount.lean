/-
Discs near hits are counted by the hits.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Basic
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Convergence

/-!
# Counting discs near hits

The discs with a small residue converge off a point, when the residue tends to zero, to discs that
meet the zeros of a function there.  If one disc is near each of these hits, then the signed number
of the discs is that of the hits.

## Main results

* `SeidelSmith.TendstoOff.unique`, `SeidelSmith.TendstoOff.tendsto`: limits off two points.
* `SeidelSmith.eventually_cutCount_eq_finsum`: the signed number of discs near places of others.
* `SeidelSmith.eventually_cutCount_eq_hitCount`: the same for the zeros on a fixed segment.
-/

open Set Metric Filter Function HeegaardFloer FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace SeidelSmith

section Convergence

variable {X : Type*} [TopologicalSpace X] {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
  {v v' : C(closedBall (0 : ℂ) 1, X)} {b b' : closedBall (0 : ℂ) 1}

/-- Discs that converge off two points converge. -/
theorem TendstoOff.tendsto (h : TendstoOff u v b) (h' : TendstoOff u v b') (hb : b ≠ b') :
    Tendsto u atTop (𝓝 v) := by
  obtain ⟨U, V, hU, hV, hbU, hbV, hUV⟩ := t2_separation hb
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK W hW hKW => ?_
  filter_upwards [h.eventually_mapsTo (hK.diff hU) (fun h => h.2 hbU) hW (hKW.mono_left sdiff_le),
    h'.eventually_mapsTo (hK.diff hV) (fun h => h.2 hbV) hW (hKW.mono_left sdiff_le)]
    with n h1 h2 z hz
  by_cases hzU : z ∈ U
  exacts [h2 ⟨hz, fun h => disjoint_left.1 hUV hzU h⟩, h1 ⟨hz, hzU⟩]

/-- The limit of discs off a point is unique, whatever the point is. -/
theorem TendstoOff.unique [T2Space X] (h : TendstoOff u v b) (h' : TendstoOff u v' b') :
    v = v' := by
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall _ _).isConnected ⟨0, by simp⟩)
  have : Nontrivial (closedBall (0 : ℂ) 1) :=
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  have ht : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {c z}, TendstoOff u w c → z ≠ c →
      Tendsto (fun n => u n z) atTop (𝓝 (w z)) := fun {w c z} hw hz =>
    ((continuous_eval_const (⟨z, rfl⟩ : ({z} : Set _))).tendsto _).comp
      (hw {z} isCompact_singleton (Ne.symm hz))
  exact DFunLike.coe_injective (v.continuous.ext_on
    ((dense_compl_singleton b).sdiff_singleton b') v'.continuous fun z hz =>
      tendsto_nhds_unique (ht h hz.1) (ht h' hz.2))

end Convergence

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : ↥(Tα ∩ Tβ)}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)} {E : X → ℂ}

/-- A sum over discs and finitely many places of them. -/
theorem finsum_places {ι Q : Type*} [Finite ι] {φ : ι → WhitneyClass Tα Tβ (x : X) y}
    {u : ι → C(closedBall (0 : ℂ) 1, X)} {q : ι → Q} {L : C(closedBall (0 : ℂ) 1, X) → Set Q}
    (ν : WhitneyClass Tα Tβ (x : X) y → C(closedBall (0 : ℂ) 1, X) → Q → ℤ)
    (hu : Injective fun i => (u i, q i))
    (h : ∀ i, u i ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y (φ i) ∧ q i ∈ L (u i))
    (h' : ∀ ψ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y ψ, ∀ b ∈ L w,
      ∃ i, (u i, q i) = (w, b)) :
    ∑ᶠ ψ, ∑ᶠ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y ψ, ∑ᶠ b ∈ L w, ν ψ w b =
      ∑ᶠ i, ν (φ i) (u i) (q i) := by
  let f := fun t : WhitneyClass Tα Tβ (x : X) y × C(closedBall (0 : ℂ) 1, X) × Q =>
    ν t.1 t.2.1 t.2.2
  let c := fun i => (φ i, u i, q i)
  let A := {t : WhitneyClass Tα Tβ (x : X) y × C(closedBall (0 : ℂ) 1, X) × Q |
    t.2.1 ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y t.1 ∧ t.2.2 ∈ L t.2.1}
  have hA : A = range c := by
    refine Subset.antisymm (fun ⟨ψ, w, b⟩ hw => ?_) (range_subset_iff.2 h)
    obtain ⟨i, hi⟩ := h' _ _ hw.1 _ hw.2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    obtain ⟨-, _, h1, -⟩ := (h i).1.2
    obtain ⟨-, _, h2, -⟩ := hw.1.2
    exact ⟨i, Prod.ext (h1.symm.trans h2) rfl⟩
  refine Eq.trans ?_ (finsum_mem_range (f := f) (g := c) fun i j h => hu (congrArg Prod.snd h))
  rw [← hA, finsum_mem_def,
    finsum_curry₃ _ ((hA ▸ finite_range _).subset support_indicator_subset)]
  refine finsum_congr fun ψ => (finsum_mem_def _ _).trans (finsum_congr fun w => ?_)
  by_cases hw : w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y ψ
  · rw [indicator_of_mem hw, finsum_mem_def]
    refine finsum_congr fun b => ?_
    by_cases hb : b ∈ L w
    · exact (indicator_of_mem hb _).trans
        (indicator_of_mem (show (ψ, w, b) ∈ A from ⟨hw, hb⟩) f).symm
    · exact (indicator_of_notMem hb _).trans (indicator_of_notMem (fun h => hb h.2) f).symm
  · exact (indicator_of_notMem hw _).trans (finsum_eq_zero_of_forall_eq_zero fun b =>
      indicator_of_notMem (fun h => hw h.1) _).symm

/-- **Counting discs near places.**  Let `S' δ` be sets of discs that, as `δ` tends to zero,
converge to discs `v` of `S` off one of the places `L v`.  If near each of these finitely many
places there is one disc of `S' δ`, with the sign `ν` of the place, then for small `δ` the signed
number of the discs is that of the places. -/
theorem eventually_cutCount_eq_finsum [T2Space X] {S' : ℝ → Set C(closedBall (0 : ℂ) 1, X)}
    {L : C(closedBall (0 : ℂ) 1, X) → Set (ℝ × I)}
    {ν : WhitneyClass Tα Tβ (x : X) y → C(closedBall (0 : ℂ) 1, X) → ℝ × I → ℤ}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hfin : {b : C(closedBall (0 : ℂ) 1, X) × ℝ × I | b.1 ∈ S ∧
      IsDiscBetween Tα Tβ J (x : X) y b.1 ∧ b.2 ∈ L b.1}.Finite)
    (hnear : ∀ v ∈ S, IsDiscBetween Tα Tβ J (x : X) y v → ∀ q ∈ L v,
      (∀ᶠ u in 𝓝 v, ∀ δ, u ∉ S' δ) ∧ ∃ D : ℝ → C(closedBall (0 : ℂ) 1, X),
        (∀ φ, v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ → ∀ᶠ δ in 𝓝[>] 0, ∃ φ',
          D δ ∈ S' δ ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ' ∧
            cutSign o J φ' G (D δ) = ν φ v q) ∧
        (∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) →
          TendstoOff (fun n => D (δ n)) v (StripPath.stripPoint q)) ∧
        ∀ (δ : ℕ → ℝ) (u : ℕ → C(closedBall (0 : ℂ) 1, X)), Tendsto δ atTop (𝓝[>] 0) →
          (∀ n, u n ∈ S' (δ n) ∧ IsDiscBetween Tα Tβ J (x : X) y (u n)) →
          TendstoOff u v (StripPath.stripPoint q) → ∀ᶠ n in atTop, u n = D (δ n))
    (hlim : ∀ (δ : ℕ → ℝ) (u : ℕ → C(closedBall (0 : ℂ) 1, X)), Tendsto δ atTop (𝓝[>] 0) →
      (∀ n, u n ∈ S' (δ n) ∧ IsDiscBetween Tα Tβ J (x : X) y (u n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ S, IsDiscBetween Tα Tβ J (x : X) y v ∧
        ∃ q ∈ L v, TendstoOff (u ∘ φ) v (StripPath.stripPoint q)) :
    ∀ᶠ δ in 𝓝[>] 0, cutCount o J G (S' δ) x y =
      ∑ᶠ φ, ∑ᶠ v ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, ∑ᶠ q ∈ L v, ν φ v q := by
  set H := {b : C(closedBall (0 : ℂ) 1, X) × ℝ × I | b.1 ∈ S ∧
    IsDiscBetween Tα Tβ J (x : X) y b.1 ∧ b.2 ∈ L b.1}
  have := hfin.to_subtype
  choose h1 D hD hDt hDu using fun b : H => hnear b.1.1 b.2.1 b.2.2.1 b.1.2 b.2.2.2
  have hcl : ∀ b : H, ∃ φ, b.1.1 ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ := fun b =>
    ⟨_, hJ, b.2.2.1.isWhitneyDisk, rfl, b.2.2.1.isHolomorphicDisk⟩
  choose φ hφ using hcl
  -- the discs near different places are different
  have hinj : ∀ b b' : H, b ≠ b' → ∀ᶠ δ in 𝓝[>] 0, D b δ ≠ D b' δ := fun b b' hb => by
    by_contra h
    obtain ⟨δ, hδ, h3⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 h).and_eventually (hD b _ (hφ b)))
    have h4 := hDt b δ hδ
    have h5 := hDt b' δ hδ
    rw [← funext fun n => not_not.1 (h3 n).1] at h5
    have h6 := h4.unique h5
    have h7 := h4.tendsto (h6 ▸ h5) fun h =>
      hb (Subtype.ext (Prod.ext h6 (StripPath.stripPoint_injective h)))
    obtain ⟨n, hn⟩ := (h7.eventually (h1 b)).exists
    obtain ⟨_, h8, -⟩ := (h3 n).2
    exact hn _ h8.1
  -- there are no others
  have hall : ∀ᶠ δ in 𝓝[>] 0, ∀ u ∈ S' δ, IsDiscBetween Tα Tβ J (x : X) y u → ∃ b, D b δ = u := by
    by_contra h
    obtain ⟨δ, hδ, h3⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
    push Not at h3
    choose u hu hd hne using h3
    obtain ⟨j, hj, v, hv, hvd, q, hq, h4⟩ := hlim δ u hδ fun n => ⟨hu n, hd n⟩
    obtain ⟨n, hn⟩ := (hDu ⟨(v, q), hv, hvd, hq⟩ (δ ∘ j) (u ∘ j) (hδ.comp hj.tendsto_atTop)
      (fun n => ⟨hu _, hd _⟩) h4).exists
    exact hne _ _ hn.symm
  filter_upwards [eventually_all.2 fun b => hD b _ (hφ b), eventually_all.2 fun b =>
    eventually_all.2 fun b' => eventually_imp_distrib_left.2 (hinj b b'), hall] with δ h3 h4 h5
  choose φ' hφ' hsign using h3
  have hdisc : ∀ {ψ w}, w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y ψ →
      IsDiscBetween Tα Tβ J (x : X) y w := fun hw => ⟨x.2, y.2, hw.2.1, hw.2.2.2⟩
  rw [finsum_places ν (φ := φ) (u := fun b : H => b.1.1) (q := fun b => b.1.2)
    Subtype.val_injective (fun b => ⟨⟨b.2.1, hφ b⟩, b.2.2.2⟩)
    fun ψ w hw b hb => ⟨⟨(w, b), hw.1, hdisc hw.2, hb⟩, rfl⟩, ← finsum_congr hsign]
  have h6 := finsum_places (fun ψ w (_ : Unit) => cutSign o J ψ G w) (φ := φ')
    (u := fun b => D b δ) (q := fun _ => ()) (L := fun _ => univ)
    (fun b b' h => not_imp_not.1 (h4 b b') (congrArg Prod.fst h)) (fun b => ⟨hφ' b, trivial⟩)
    fun ψ w hw _ _ => (h5 w hw.1 (hdisc hw.2)).imp fun b hb => Prod.ext hb rfl
  simpa only [cutCount, finsum_unique, mem_univ, finsum_true] using h6

/-- **Counting discs near hits.**  Let `S' δ` be sets of discs that, as `δ` tends to zero, converge
off a point of a segment to discs of `S` that meet the zeros of `E` there.  If near each of the
finitely many hits there is one disc of `S' δ`, with the sign of the hit, then for small `δ` the
signed number of the discs is that of the hits. -/
theorem eventually_cutCount_eq_hitCount [T2Space X] {k' : ℕ} {s₀ s₁ τ : ℝ}
    {G' : C(closedBall (0 : ℂ) 1, X) → Fin k' → ℝ} {S' : ℝ → Set C(closedBall (0 : ℂ) 1, X)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hs₀ : 0 ≤ s₀) (hs₁ : s₁ ≤ 1)
    (hfin : {b : C(closedBall (0 : ℂ) 1, X) × I | b.1 ∈ S ∧ (b.2 : ℝ) ∈ Icc s₀ s₁ ∧
      IsDiscBetween Tα Tβ J (x : X) y b.1 ∧ E (stripForm b.1 (b.2, τ)) = 0}.Finite)
    (hnear : ∀ v ∈ S, ∀ t : I, (t : ℝ) ∈ Icc s₀ s₁ → IsDiscBetween Tα Tβ J (x : X) y v →
      E (stripForm v (t, τ)) = 0 → (∀ᶠ u in 𝓝 v, ∀ δ, u ∉ S' δ) ∧
      ∃ D : ℝ → C(closedBall (0 : ℂ) 1, X),
        (∀ φ, v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ → ∀ᶠ δ in 𝓝[>] 0, ∃ φ',
          D δ ∈ S' δ ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ' ∧
            cutSign o J φ' G' (D δ) = hitSign o J φ G E ⟨t, τ⟩ v) ∧
        (∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) →
          TendstoOff (fun n => D (δ n)) v (StripPath.stripPoint (τ, t))) ∧
        ∀ (δ : ℕ → ℝ) (u : ℕ → C(closedBall (0 : ℂ) 1, X)), Tendsto δ atTop (𝓝[>] 0) →
          (∀ n, u n ∈ S' (δ n) ∧ IsDiscBetween Tα Tβ J (x : X) y (u n)) →
          TendstoOff u v (StripPath.stripPoint (τ, t)) → ∀ᶠ n in atTop, u n = D (δ n))
    (hlim : ∀ (δ : ℕ → ℝ) (u : ℕ → C(closedBall (0 : ℂ) 1, X)), Tendsto δ atTop (𝓝[>] 0) →
      (∀ n, u n ∈ S' (δ n) ∧ IsDiscBetween Tα Tβ J (x : X) y (u n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ S, ∃ t : I, (t : ℝ) ∈ Icc s₀ s₁ ∧
        IsDiscBetween Tα Tβ J (x : X) y v ∧ E (stripForm v (t, τ)) = 0 ∧
          TendstoOff (u ∘ φ) v (StripPath.stripPoint (τ, t))) :
    ∀ᶠ δ in 𝓝[>] 0,
      cutCount o J G' (S' δ) x y = hitCount o J G S E (Icc s₀ s₁ ×ℂ {τ}) x y := by
  let L : C(closedBall (0 : ℂ) 1, X) → Set (ℝ × I) := fun v =>
    {q | (q.2 : ℝ) ∈ Icc s₀ s₁ ∧ q.1 = τ ∧ E (stripForm v (q.2, q.1)) = 0}
  refine (eventually_cutCount_eq_finsum (L := L) (S := S)
    (ν := fun φ v q => hitSign o J φ G E ⟨q.2, q.1⟩ v) hJ ?_ ?_ ?_).mono fun δ h => h.trans ?_
  · refine (hfin.image fun b => (b.1, τ, b.2)).subset ?_
    rintro ⟨v, _, t⟩ ⟨hv, hd, ht, rfl, h0⟩
    exact ⟨(v, t), ⟨hv, ht, hd, h0⟩, rfl⟩
  · rintro v hv hd ⟨_, t⟩ ⟨ht, rfl, h0⟩
    exact hnear v hv t ht hd h0
  · intro δ u hδ hu
    obtain ⟨j, hj, v, hv, t, ht, hd, h0, h1⟩ := hlim δ u hδ hu
    exact ⟨j, hj, v, hv, hd, (τ, t), ⟨ht, rfl, h0⟩, h1⟩
  · refine finsum_congr fun φ => finsum_mem_congr rfl fun v _ => ?_
    have himg : (fun q : ℝ × I => (⟨q.2, q.1⟩ : ℂ)) '' L v =
        {a ∈ Icc s₀ s₁ ×ℂ {τ} | planeForm E (stripForm v) a = 0} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨s, t⟩ ⟨⟨h1, h2⟩, h3⟩
        exact ⟨(t, ⟨s, hs₀.trans h1.1, h1.2.trans hs₁⟩), ⟨h1, h2, h3⟩, rfl⟩
    rw [← himg, finsum_mem_image fun q _ q' _ h => ?_]
    exact Prod.ext (congrArg Complex.im h) (Subtype.ext (congrArg Complex.re h))

end SeidelSmith
