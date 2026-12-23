/-
Bordisms whose ends begin later.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Restrict

/-!
# Ends which begin later

The cylindrical ends of a bordism may begin at a later time.  The bordism with later ends is
diffeomorphic to the given one: the ends are compressed.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.later X hr`: the bordism with later ends.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.exists_isPositive_later`: the ends are compressed.
* `FurtherProofs.MonopoleKnot.Bordism.exists_isIso_refl_of_time_lt`: spin-c structures do not
  change along the ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : Type*} {Z : κ → FramedSlice} {ε : κ → ℝ}
  {e : ∀ k, (Z k).EndOf T (ε k)} {s : ℝ}

/-- The inverse of an increasing diffeomorphism of the line. -/
private theorem deriv_symm_pos {θ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hθ : ∀ t, 0 < deriv θ t) (t : ℝ) :
    0 < deriv θ.symm t := by
  have h1 := ((θ.contMDiff_toFun.contDiff.differentiable (by simp)) (θ.symm t)).hasDerivAt
  have h2 := ((θ.contMDiff_invFun.contDiff.differentiable (by simp)) t).hasDerivAt
  have h3 : deriv θ (θ.symm t) * deriv θ.symm t = 1 := by
    refine (h1.comp t h2).unique ((hasDerivAt_id t).congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact θ.apply_symm_apply s
  exact pos_of_mul_pos_right (h3.symm ▸ one_pos) (hθ _).le

/-- A diffeomorphism from a map which is one near each point and an inverse. -/
private theorem exists_isPositive {f g : M → M} (hfg : LeftInverse g f) (hgf : RightInverse g f)
    (hf : ∀ x, ∃ φ : OpenPartialHomeomorph M M, x ∈ φ.source ∧ EqOn φ f φ.source ∧
      T.IsPositive T φ)
    (hg : ∀ x, ∃ φ : OpenPartialHomeomorph M M, x ∈ φ.source ∧ EqOn φ g φ.source ∧
      T.IsPositive T φ) : ∃ j : OpenPartialHomeomorph M M, j.source = univ ∧ j.target = univ ∧
        T.IsPositive T j ∧ ⇑j = f := by
  have h1 {f : M → M} (hf : ∀ x, ∃ φ : OpenPartialHomeomorph M M, x ∈ φ.source ∧ EqOn φ f φ.source ∧
      T.IsPositive T φ) : ContMDiff I I ∞ f := fun x => by
    obtain ⟨φ, hx, h2, h3⟩ := hf x
    exact (h3.contMDiffAt hx).congr_of_eventuallyEq
      (h2.symm.eventuallyEq_of_mem (φ.open_source.mem_nhds hx))
  let j : OpenPartialHomeomorph M M := (Homeomorph.mk ⟨f, g, hfg, hgf⟩ (h1 hf).continuous
    (h1 hg).continuous).toOpenPartialHomeomorph
  refine ⟨j, rfl, rfl, .of_forall (h1 hf).contMDiffOn (h1 hg).contMDiffOn fun x _ => ?_, rfl⟩
  obtain ⟨φ, hx, h2, h3⟩ := hf x
  exact ⟨φ, hx, h2.eventuallyEq_of_mem (φ.open_source.mem_nhds hx), h3⟩

/-- **Changes of the time on the ends** are diffeomorphisms. -/
theorem exists_isPositive_changeOfTime (hε : ∀ k, ε k * ε k = 1)
    (he : Pairwise (onFun Disjoint fun k => (e k).map.target)) (hs : 0 < s)
    (hc : IsClosed (latePart e s)) {θ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hθ : ∀ t, 0 < deriv θ t)
    (h0 : ∀ t ≤ s, θ t = t) : ∃ j : OpenPartialHomeomorph M M, j.source = univ ∧ j.target = univ ∧
      T.IsPositive T j ∧ (∀ x ∉ latePart e s, j x = x) ∧
      ∀ k t y, 0 < t → j ((e k).map (ε k * t, y)) = (e k).map (ε k * θ t, y) := by
  have h0' (t : ℝ) (ht : t ≤ s) : θ.symm t = t :=
    θ.injective ((θ.apply_symm_apply t).trans (h0 t ht).symm)
  obtain ⟨f, hf, hf1, hf2⟩ := exists_changeOfTime hε he hs hc θ.contMDiff_toFun.contDiff hθ h0
  obtain ⟨g, hg, hg1, hg2⟩ := exists_changeOfTime hε he hs hc θ.contMDiff_invFun.contDiff
    (deriv_symm_pos hθ) h0'
  have h1 (x : M) : g (f x) = x ∧ f (g x) = x := by
    by_cases hx : x ∈ latePart e s
    · obtain ⟨k, t, y, ht, rfl⟩ := hx
      obtain ⟨h2, h3⟩ := hf1 k t y (hs.trans_le ht)
      obtain ⟨h4, h5⟩ := hg1 k t y (hs.trans_le ht)
      refine ⟨?_, ?_⟩
      · rw [h3, (hg1 k _ y h2).2]
        exact congrArg (fun t => (e k).map (ε k * t, y)) (θ.symm_apply_apply t)
      · rw [h5, (hf1 k _ y h4).2]
        exact congrArg (fun t => (e k).map (ε k * t, y)) (θ.apply_symm_apply t)
    · rw [hf x hx, hg x hx]
      exact ⟨rfl, hf x hx⟩
  obtain ⟨j, h2, h3, h4, rfl⟩ := exists_isPositive (fun x => (h1 x).1) (fun x => (h1 x).2) hf2 hg2
  exact ⟨j, h2, h3, h4, hf, fun k t y ht => (hf1 k t y ht).2⟩

/-- The end `e` from the time `r` on. -/
def FramedSlice.EndOf.later {Y : FramedSlice} {a : ℝ} (e : Y.EndOf T a) (ha : a * a = 1) {r : ℝ}
    (hr : 0 ≤ r) : Y.EndOf T a where
  map := ((translate Y.Slice (a * r)).trans e.map).restrOpen {p | 0 < a * p.1}
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  mem_source_map p := by
    refine ⟨fun h => h.2, fun h => ⟨⟨trivial, (e.mem_source_map _).2 ?_⟩, h⟩⟩
    show 0 < a * (p.1 + a * r)
    rw [mul_add, ← mul_assoc, ha, one_mul]
    exact add_pos_of_pos_of_nonneg h hr
  isIdentification := (((Y.metric.isIdentification_translate (a * r)).trivial (V := ℝ)).trans
    (e.isIdentification.trivial (V := ℝ)) |>.restrOpen _).toIsIdentification

variable (hε : ∀ k, ε k * ε k = 1) {τ : M → ℝ}

/-- The late parts of the ends are those where the time is late. -/
private theorem latePart_eq (h : IsEndSystem τ fun k => (e k).toEnd (hε k)) (hs : 0 < s) :
    latePart e s = {x | s ≤ τ x} := by
  ext x
  constructor
  · rintro ⟨k, t, y, ht, rfl⟩
    have h1 : τ ((e k).map (ε k * t, y)) = ε k * (ε k * t) :=
      h.apply_map k _ ((map_mem_source_iff hε).2 (hs.trans_le ht))
    rw [mem_ofPred_eq, h1, ← mul_assoc, hε, one_mul]
    exact ht
  · intro hx
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (hs.trans_le hx)
    exact (map_mem_latePart_iff hε h.disjoint hs hp).2 (hx.trans_eq (h.apply_map k p hp))

/-- Ends which begin later. -/
private theorem isEndSystem_later (h : IsEndSystem τ fun k => (e k).toEnd (hε k)) {r : ℝ}
    (hr : 0 ≤ r) :
    IsEndSystem (fun x => τ x - r) fun k => ((e k).later (hε k) hr).toEnd (hε k) := by
  have h1 (k : κ) (t : ℝ) : ε k * (t + ε k * r) = ε k * t + r := by
    rw [mul_add, ← mul_assoc, hε, one_mul]
  have h2 {k : κ} {p : ℝ × (Z k).Slice} (hp : p ∈ ((e k).later (hε k) hr).map.source) :
      τ (((e k).later (hε k) hr).map p) = ε k * p.1 + r :=
    (h.apply_map k _ hp.1.2).trans (h1 k p.1)
  refine ⟨h.contMDiff.sub contMDiff_const, fun R => ?_, fun k p hp => sub_eq_of_eq_add (h2 hp), ?_,
    fun k l hkl => (h.disjoint hkl).mono (fun _ hx => hx.1.1) fun _ hx => hx.1.1⟩
  · simpa only [sub_le_iff_le_add] using h.isCompact_le (R + r)
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hx⟩
      obtain ⟨p, hp, rfl⟩ := ((e k).later (hε k) hr).map.image_source_eq_target.symm ▸ hx
      have h3 := (((e k).later (hε k) hr).mem_source_map p).1 hp
      exact sub_pos.2 ((lt_add_of_pos_left r h3).trans_eq (h2 hp).symm)
    · intro hx
      have hx : r < τ x := sub_pos.1 hx
      obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (hr.trans_lt hx)
      have h3 : τ ((e k).map p) = ε k * p.1 := h.apply_map k p hp
      have h4 : 0 < ε k * (p.1 - ε k * r) := by
        have h4 := h1 k (p.1 - ε k * r)
        rw [sub_add_cancel] at h4
        linarith [show r < τ ((e k).map p) from hx]
      refine ⟨k, ?_⟩
      have h5 := ((e k).later (hε k) hr).map.map_source
        ((((e k).later (hε k) hr).mem_source_map (p.1 - ε k * r, p.2)).2 h4)
      rwa [show ((e k).later (hε k) hr).map (p.1 - ε k * r, p.2) =
        (e k).map (p.1 - ε k * r + ε k * r, p.2) from rfl, sub_add_cancel] at h5

end Time

namespace Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} (X : Bordism Y Y')

/-- All ends of a bordism. -/
private def allEnds : ∀ k : Fin m ⊕ Fin n, (Sum.elim Y Y' k).EndOf X.frame
    (Sum.elim (fun _ => -1) (fun _ => 1) k) := Sum.rec X.incoming X.outgoing

private theorem sign_mul_self (k : Fin m ⊕ Fin n) :
    (Sum.elim (fun _ => -1) (fun _ => 1) k : ℝ) * Sum.elim (fun _ => -1) (fun _ => 1) k = 1 := by
  rcases k with i | i <;> norm_num

private theorem isEndSystem_allEnds :
    IsEndSystem X.time fun k => (X.allEnds k).toEnd (sign_mul_self k) := by
  convert X.isEndSystem using 2 with k
  rcases k with i | i <;> rfl

/-- **Ends which begin later**: the bordism `X` with its ends from the time `r` on. -/
def later {r : ℝ} (hr : 0 ≤ r) : Bordism Y Y' where
  Space := X.Space
  frame := X.frame
  incoming i := (X.incoming i).later (by norm_num) hr
  outgoing i := (X.outgoing i).later (by norm_num) hr
  time x := X.time x - r
  isEndSystem := by
    convert isEndSystem_later sign_mul_self X.isEndSystem_allEnds hr using 2 with k
    rcases k with i | i <;> rfl
  exists_pos x := by
    obtain ⟨y, hy, hy0⟩ := X.exists_pos x
    obtain ⟨k, p, hp, rfl⟩ := X.isEndSystem_allEnds.exists_map_eq hy0
    let a : ℝ := Sum.elim (fun _ => -1) (fun _ => 1) k
    have ha (t : ℝ) : a * (p.1 + a * t) = a * p.1 + t := by
      rw [mul_add, ← mul_assoc, sign_mul_self, one_mul]
    have h1 {t : ℝ} (ht : 0 ≤ t) : (p.1 + a * t, p.2) ∈ (X.allEnds k).map.source := by
      refine ((X.allEnds k).mem_source_map _).2 (lt_of_lt_of_eq ?_ (ha t).symm)
      exact add_pos_of_pos_of_nonneg (((X.allEnds k).mem_source_map p).1 hp) ht
    have h2 : IsPreconnected ((fun t => (X.allEnds k).map (p.1 + a * t, p.2)) '' Ici 0) :=
      isPreconnected_Ici.image _ ((X.allEnds k).map.continuousOn.comp (by fun_prop)
        fun t ht => h1 ht)
    have h3 : (fun t => (X.allEnds k).map (p.1 + a * t, p.2)) '' Ici 0 ⊆
        connectedComponent ((X.allEnds k).map p) :=
      h2.subset_connectedComponent ⟨0, self_mem_Ici,
        congrArg (X.allEnds k).map (Prod.ext (by simp) rfl)⟩
    have hr1 : 0 ≤ r + 1 := by positivity
    refine ⟨_, (connectedComponent_eq hy).ge (h3 ⟨r + 1, hr1, rfl⟩), ?_⟩
    have h4 : X.time ((X.allEnds k).map (p.1 + a * (r + 1), p.2)) = a * (p.1 + a * (r + 1)) :=
      X.isEndSystem_allEnds.apply_map k _ (h1 hr1)
    have h5 := ((X.allEnds k).mem_source_map p).1 hp
    rw [h4, ha]
    linarith

/-- **The ends are compressed.**  The bordism with later ends is diffeomorphic to `X`, and nothing
changes where the time is small. -/
theorem exists_isPositive_later {r : ℝ} (hr : 0 ≤ r) :
    ∃ j : OpenPartialHomeomorph (X.later hr).Space X.Space, j.source = univ ∧ j.target = univ ∧
      (X.later hr).frame.IsPositive X.frame j ∧ (∀ x, X.time x < 1 / 2 → j x = x) ∧
      (∀ i p, p.1 < -1 → j (((X.later hr).incoming i).map p) = (X.incoming i).map p) ∧
      ∀ i p, 1 < p.1 → j (((X.later hr).outgoing i).map p) = (X.outgoing i).map p := by
  obtain ⟨θ, -, hθ, h0, h1, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := 1 / 2)
    (b := r + 1) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -r) (by linarith) one_pos one_pos
      (by linarith)
  have h2 := latePart_eq sign_mul_self X.isEndSystem_allEnds (s := 1 / 2) (by norm_num)
  have hc : IsClosed (latePart X.allEnds (1 / 2)) :=
    h2 ▸ isClosed_le continuous_const X.isEndSystem.contMDiff.continuous
  obtain ⟨j, hs, ht, hj, h3, h4⟩ := exists_isPositive_changeOfTime sign_mul_self
    X.isEndSystem_allEnds.disjoint (by norm_num) hc hθ fun t ht => by simpa using h0 t ht
  refine ⟨j, hs, ht, hj, fun x hx => h3 x fun h => ?_, fun i p hp => ?_, fun i p hp => ?_⟩
  · exact hx.not_ge (h2.le h)
  · refine Eq.trans (congrArg (fun t => j ((X.incoming i).map (t, p.2))) ?_)
      ((h4 (.inl i) (-p.1 + r) p.2 (by linarith)).trans
        (congrArg (fun t => (X.incoming i).map (t, p.2)) ?_))
    · show p.1 + -1 * r = -1 * (-p.1 + r)
      ring
    · show -1 * θ (-p.1 + r) = p.1
      rw [h1 _ (by linarith)]
      ring
  · refine Eq.trans (congrArg (fun t => j ((X.outgoing i).map (t, p.2))) ?_)
      ((h4 (.inr i) (p.1 + r) p.2 (by linarith)).trans
        (congrArg (fun t => (X.outgoing i).map (t, p.2)) ?_))
    · show p.1 + 1 * r = 1 * (p.1 + r)
      ring
    · show 1 * θ (p.1 + r) = p.1
      rw [h1 _ (by linarith)]
      ring

/-- **Structures which are isomorphic where the time is small** are isomorphic. -/
theorem exists_isIso_refl_of_time_lt {S S' : SpincStructure X.frame} {r : ℝ} (hr : 0 < r)
    {f : X.Space → ℂ} (h : S.bundle.IsIso S'.bundle (.ofSet {x | X.time x < r}
      (isOpen_lt X.isEndSystem.contMDiff.continuous continuous_const)) f) :
    ∃ g, S.bundle.IsIso S'.bundle (.refl X.Space) g := by
  have h1 := latePart_eq sign_mul_self X.isEndSystem_allEnds hr
  refine exists_isIso_refl_of_ends sign_mul_self X.isEndSystem_allEnds.disjoint hr ?_ h
    (.of_isIdentification (S'.bundle.plus.isIdentification_ofSet _))
  rw [h1]
  exact ext fun x => (not_le (a := r) (b := X.time x)).symm

end Bordism

end FurtherProofs.MonopoleKnot
