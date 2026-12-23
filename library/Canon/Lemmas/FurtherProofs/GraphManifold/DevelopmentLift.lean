/-
Leaves of the universal cover: they are simply connected, and no upward path returns to a leaf.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.DevelopmentExtension

/-!
# Lifting homotopies to developments

Every homotopy of paths from a fixed point lifts to a suitable development of the foliation.  If the
loops that bound in their leaves form a closed set, then it follows that a loop in a leaf bounds in
this leaf if it bounds in the space, and that no upward path is homotopic to a path in a leaf.

## Main results

* `exists_isDevelopment_lift`: the lifts of a homotopy.
* `IsUpPath.not_homotopic`: upward paths are not homotopic to paths in leaves.
* `isLeafHomotopic_refl_of_homotopic`: the leaves of the universal cover are simply connected.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [FirstCountableTopology Y]
  {F : CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)}

/-- A strip in a foliated space that is covered by boxes lifts to a larger development. -/
theorem IsDevelopment.exists_lift_strip (hS : IsCoorientation F S) (hF : NullLoopsClosed F)
    {H : C(I × I, Y)} {N : Set I} (hN : IsPreconnected N) (hNc : IsClosed N) {s₀ : I} (hs₀ : s₀ ∈ N)
    {t : ℕ → I} (ht0 : t 0 = 0) (ht : Monotone t)
    (hc : ∀ n, ∃ β, IsBox S β ∧ N ×ˢ Icc (t n) (t (n + 1)) ⊆ H ⁻¹' range β) {E : Type u}
    [TopologicalSpace E] [T2Space E] {p : E → Y} (hp : IsDevelopment F S p) {e : E}
    (he : ∀ s, H (s, 0) = p e) (n : ℕ) :
    ∃ (E' : Type u) (_ : TopologicalSpace E') (_ : T2Space E') (p' : E' → Y) (i : E → E')
      (g : I × I → E'), IsDevelopment F S p' ∧ Continuous i ∧ (∀ x, p' (i x) = p x) ∧
        ContinuousOn g (N ×ˢ Icc 0 (t n)) ∧ (∀ z ∈ N ×ˢ Icc 0 (t n), p' (g z) = H z) ∧
          ∀ s ∈ N, g (s, 0) = i e := by
  induction n with
  | zero =>
    refine ⟨E, inferInstance, inferInstance, p, id, fun _ => e, hp, continuous_id, fun x => rfl,
      continuousOn_const, ?_, fun s _ => rfl⟩
    rintro ⟨s, r⟩ ⟨-, hr⟩
    rw [ht0, Icc_self] at hr
    obtain rfl : r = 0 := hr
    exact (he s).symm
  | succ n ih =>
    obtain ⟨E₁, _, _, p₁, i₁, g₁, hp₁, hi₁, hpi₁, hg₁, hgH₁, hge₁⟩ := ih
    obtain ⟨β, hβ, hβH⟩ := hc n
    have hn : t n ∈ Icc 0 (t n) := ⟨ht0 ▸ ht n.zero_le, le_rfl⟩
    have hn' : t n ∈ Icc (t n) (t (n + 1)) := ⟨le_rfl, ht n.le_succ⟩
    obtain ⟨z, hz⟩ := hβH (mk_mem_prod hs₀ hn')
    obtain ⟨E₂, _, _, p₂, i₂, B, hp₂, hi₂, hpi₂, hB, hpB, hBz⟩ :=
      hp₁.exists_extension hS hF hβ (g₁ (s₀, t n)) z (hz.trans (hgH₁ _ ⟨hs₀, hn⟩).symm)
    let χ := (hβ.isOpenEmbedding.toOpenPartialHomeomorph β).symm
    have hχ : ContinuousOn χ (range β) := by
      simpa [χ] using (hβ.isOpenEmbedding.toOpenPartialHomeomorph β).continuousOn_symm
    have hβχ : ∀ y ∈ range β, β (χ y) = y := by
      rintro _ ⟨w, rfl⟩
      exact congrArg β ((hβ.isOpenEmbedding.toOpenPartialHomeomorph β).left_inv (by simp))
    have hBχ : ContinuousOn (fun x => B (χ (H x))) (N ×ˢ Icc (t n) (t (n + 1))) :=
      hB.comp_continuousOn (hχ.comp H.continuous.continuousOn hβH)
    have hedge : EqOn (fun s => i₂ (g₁ (s, t n))) (fun s => B (χ (H (s, t n)))) N := by
      refine (T2Space.isSeparatedMap p₂).eqOn_of_comp_eqOn hp₂.isLocalHomeomorph.isLocallyInjective
        hN ?_ ?_ (fun s hs => ?_) hs₀ ?_
      · exact hi₂.comp_continuousOn (hg₁.comp (by fun_prop) fun s hs => ⟨hs, hn⟩)
      · exact hBχ.comp (f := fun s => (s, t n)) (by fun_prop) fun s hs => ⟨hs, hn'⟩
      · show p₂ (i₂ _) = p₂ (B _)
        rw [hpi₂, hpB, hgH₁ _ ⟨hs, hn⟩, hβχ _ (hβH ⟨hs, hn'⟩)]
      · show i₂ _ = B _
        rw [← hBz, ← hz]
        exact congrArg B ((hβ.isOpenEmbedding.toOpenPartialHomeomorph β).left_inv (by simp)).symm
    classical
    let g₂ : I × I → E₂ := fun x => if x.2 ≤ t n then i₂ (g₁ x) else B (χ (H x))
    have h1 : EqOn g₂ (fun x => i₂ (g₁ x)) (N ×ˢ Icc 0 (t n)) := fun x hx => if_pos hx.2.2
    have h2 : EqOn g₂ (fun x => B (χ (H x))) (N ×ˢ Icc (t n) (t (n + 1))) := by
      rintro ⟨s, r⟩ ⟨hs, hr⟩
      by_cases h : r ≤ t n
      · obtain rfl : r = t n := h.antisymm hr.1
        exact (if_pos h).trans (hedge hs)
      · exact if_neg h
    have hU : N ×ˢ Icc 0 (t (n + 1)) = N ×ˢ Icc 0 (t n) ∪ N ×ˢ Icc (t n) (t (n + 1)) := by
      rw [← prod_union, Icc_union_Icc_eq_Icc hn.1 hn'.2]
    refine ⟨E₂, inferInstance, inferInstance, p₂, i₂ ∘ i₁, g₂, hp₂, hi₂.comp hi₁,
      fun x => (hpi₂ _).trans (hpi₁ x), ?_, ?_, fun s hs => ?_⟩
    · rw [hU]
      exact ((hi₂.comp_continuousOn hg₁).congr h1).union_of_isClosed (hBχ.congr h2)
        (hNc.prod isClosed_Icc) (hNc.prod isClosed_Icc)
    · rw [hU]
      rintro x (hx | hx)
      · rw [h1 hx, hpi₂, hgH₁ x hx]
      · rw [h2 hx, hpB, hβχ _ (hβH hx)]
    · exact (h1 ⟨hs, le_rfl, hn.1⟩).trans (congrArg i₂ (hge₁ s hs))

/-- **Lifting homotopies.**  The paths of a homotopy with a fixed first point lift to a suitable
development, all from one point. -/
theorem exists_isDevelopment_lift (hS : IsCoorientation F S) (hF : NullLoopsClosed F)
    (H : C(I × I, Y)) {a : Y} (ha : ∀ s, H (s, 0) = a) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : T2Space E) (p : E → Y) (e : E),
      IsDevelopment F S p ∧ p e = a ∧ ∀ s, ∃ c : C(I, E), c 0 = e ∧ ∀ r, p (c r) = H (s, r) := by
  obtain ⟨t, ht0, ht, ⟨m, hm⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (c := fun β : {β // IsBox S β} => H ⁻¹' range β.1)
    (fun β => β.2.isOpenEmbedding.isOpen_range.preimage H.continuous) fun x _ => by
      obtain ⟨β, hβ, hx, -⟩ := hS.exists_isBox (H x) univ_mem
      exact mem_iUnion.2 ⟨⟨β, hβ⟩, hx⟩
  have key : ∀ j, ∃ (E : Type u) (_ : TopologicalSpace E) (_ : T2Space E) (p : E → Y) (e : E),
      IsDevelopment F S p ∧ p e = a ∧ ∀ i < j, ∀ s ∈ Icc (t i) (t (i + 1)), ∃ c : C(I, E),
        c 0 = e ∧ ∀ r, p (c r) = H (s, r) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨β, hβ, ⟨z, hz⟩, -⟩ := hS.exists_isBox a univ_mem
      obtain ⟨D, _, _, q, h, B, hq, -, hqB⟩ := hβ.exists_isFan hS hF
      exact ⟨D, inferInstance, inferInstance, q, B z, hq.isDevelopment, (hqB z).trans hz,
        fun i hi => absurd hi i.not_lt_zero⟩
    | succ j ih =>
      obtain ⟨E, _, _, p, e, hp, rfl, hc⟩ := ih
      obtain ⟨E', _, _, p', i, g, hp', hi, hpi, hg, hgH, hge⟩ := hp.exists_lift_strip hS hF
        (N := Icc (t j) (t (j + 1))) isPreconnected_Icc isClosed_Icc ⟨le_rfl, ht j.le_succ⟩ ht0 ht
        (fun n => let ⟨β, h⟩ := htc j n; ⟨β.1, β.2, h⟩) ha m
      refine ⟨E', inferInstance, inferInstance, p', i e, hp', hpi e, fun k hk s hs => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨c, rfl, hcH⟩ := hc k hk s hs
        exact ⟨(⟨i, hi⟩ : C(E, E')).comp c, rfl, fun r => (hpi _).trans (hcH r)⟩
      · have hI : ∀ r : I, (s, r) ∈ Icc (t k) (t (k + 1)) ×ˢ Icc 0 (t m) := fun r =>
          ⟨hs, r.2.1, (hm m le_rfl).symm ▸ r.2.2⟩
        exact ⟨⟨fun r => g (s, r), hg.comp_continuous (by fun_prop) hI⟩, hge s hs,
          fun r => hgH _ (hI r)⟩
  obtain ⟨E, _, _, p, e, hp, he, hc⟩ := key m
  refine ⟨E, inferInstance, inferInstance, p, e, hp, he, fun s => ?_⟩
  classical
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
    zero_ne_one (ht0.symm.trans (hm 0 h.le))
  have hs : ∃ k, s ≤ t (k + 1) := ⟨m, (hm _ le_rfl).symm ▸ s.2.2⟩
  refine hc (Nat.find hs) (Nat.lt_succ_of_le (Nat.find_min' hs ((hm _ le_rfl).symm ▸ s.2.2))) s
    ⟨?_, Nat.find_spec hs⟩
  rcases h : Nat.find hs with _ | k
  · exact ht0 ▸ s.2.1
  · exact (not_le.1 (Nat.find_min hs (h ▸ k.lt_succ_self))).le

/-- The lifts of homotopic paths to a suitable development have the same ends. -/
theorem exists_isDevelopment_of_homotopic (hS : IsCoorientation F S) (hF : NullLoopsClosed F)
    {a b : Y} {t d : Path a b} (h : t.Homotopic d) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : T2Space E) (p : E → Y) (c c' : C(I, E)),
      IsDevelopment F S p ∧ (∀ r, p (c r) = t r) ∧ (∀ r, p (c' r) = d r) ∧ c 0 = c' 0 ∧
        c 1 = c' 1 := by
  obtain ⟨H⟩ := h
  obtain ⟨E, _, _, p, e, hp, he, hc⟩ := exists_isDevelopment_lift hS hF H.toContinuousMap H.source
  choose c hc0 hcH using hc
  refine ⟨E, inferInstance, inferInstance, p, c 0, c 1, hp,
    fun r => (hcH 0 r).trans (H.apply_zero r), fun r => (hcH 1 r).trans (H.apply_one r), (hc0 0).trans (hc0 1).symm, ?_⟩
  exact (hp.isLocalHomeomorph.monodromy_theorem (T2Space.isSeparatedMap p) H c hcH
    (fun s => (hc0 s).trans (hc0 0).symm) 1).symm

/-- **No upward path returns to a leaf** of the universal cover. -/
theorem IsUpPath.not_homotopic (hS : IsCoorientation F S) (hF : NullLoopsClosed F) {a b : Y}
    {t d : Path a b} (ht : IsUpPath S t) (hd : IsLeafMap F d) : ¬ t.Homotopic d := fun h => by
  obtain ⟨E, _, _, p, c, c', hp, hc, hc', h0, h1⟩ := exists_isDevelopment_of_homotopic hS hF h
  obtain ⟨g, hg⟩ := hp.exists_isHeightAt
  have hlt := apply_zero_lt_of_sameOrder (g := fun r => g (c r)) fun s =>
    hS.sameOrder_of_isHeightAt (f := t) ?_ (isUpPath_iff.1 ht s)
  · rw [h0, h1] at hlt
    exact hlt.ne (hS.apply_eq_of_isLeafMap hg hp.isLocalHomeomorph.continuous
      (by rwa [funext hc']) 0 1)
  · rw [← funext hc]
    exact (hg (c s)).comp c.continuous.continuousAt

/-- **The leaves of the universal cover are simply connected**: a loop in a leaf bounds in the leaf
if it bounds in the space. -/
theorem isLeafHomotopic_refl_of_homotopic (hS : IsCoorientation F S) (hF : NullLoopsClosed F)
    {a : Y} {d : Path a a} (hd : IsLeafMap F d) (h : d.Homotopic (.refl a)) :
    IsLeafHomotopic F d (.refl a) := by
  obtain ⟨E, _, _, p, c, c', hp, hc, hc', h0, h1⟩ := exists_isDevelopment_of_homotopic hS hF h
  exact hp.isLeafHomotopic_of_lift hd (.refl F a) hc hc' h0 h1

end FurtherProofs.GraphManifold
