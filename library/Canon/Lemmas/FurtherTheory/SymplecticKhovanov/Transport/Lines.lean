import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Evolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Tangent

/-!
# Transport lines of a tame family

The lines of symplectic parallel transport along a path in the base of a tame family are the
orbits of its evolutions.  If the path leaves the base at its end, each line towards the end
extends back to all earlier times, so that the relative vanishing cycles of a set are carried into
each other.

## Main results

* `SeidelSmith.Transport.IsTameFamily.isTransportLine_iff`
* `SeidelSmith.Transport.IsEvolution.image_vanishingSet`
-/

open Function Set Filter Topology EmbeddedKahler
open scoped ContDiff InnerProductSpace

namespace SeidelSmith.Transport

variable {B E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {G : B × E → W} {β : ℝ → B} {σ : ℝ} {u : ℝ → E} {I : Set ℝ}

theorem IsLine.mono (h : IsLine G β σ u I) {J : Set ℝ} (hJ : J ⊆ I) : IsLine G β σ u J :=
  fun s hs => by
    obtain ⟨h1, V, hV, ho⟩ := h s (hJ hs)
    exact ⟨h1, V, hV.mono hJ, ho⟩

theorem IsLine.congr (h : IsLine G β σ u I) {u' : ℝ → E} (hu : EqOn u' u I) :
    IsLine G β σ u' I := fun s hs => by
  obtain ⟨h1, V, hV, ho⟩ := h s hs
  rw [hu hs]
  exact ⟨h1, V, hV.congr hu (hu hs), ho⟩

/-- Without rescaling the lines do not depend on the speed and the direction of the path. -/
theorem IsLine.comp (h : IsLine G β 0 u I) {a : ℝ → ℝ} (ha : Differentiable ℝ a) {J : Set ℝ}
    (hJ : MapsTo a J I) : IsLine G (fun s => β (a s)) 0 (fun s => u (a s)) J := fun s hs => by
  obtain ⟨h1, V, hV, ho⟩ := h (a s) (hJ hs)
  refine ⟨h1, deriv a s • V, hV.scomp s (ha s).hasDerivAt.hasDerivWithinAt hJ, fun v hv => ?_⟩
  have h2 := ho v hv
  simp only [zero_div, Complex.ofReal_zero, zero_smul, add_zero] at h2 ⊢
  rw [← Complex.coe_smul, inner_smul_left, h2, mul_zero]

section Evolution

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : Q × ℝ → B} {τ : Q → ℝ}
  {S : Set Q} {J : Set ℝ} {φ : Q → ℝ → ℝ → E → E} {q : Q} {r s : ℝ} {y : E}

/-- The orbits of an evolution are lines. -/
theorem IsEvolution.isLine (h : IsEvolution G b τ S J φ) (hq : q ∈ S) (hr : r ∈ J)
    (hy : y ∈ level G (b (q, r))) : IsLine G (fun t => b (q, t)) (τ q) (fun t => φ q r t y) J :=
  fun s hs => by
    obtain ⟨V, hV, ho⟩ := h.velocity q hq r hr s hs y hy
    exact ⟨h.mem q hq r hr s hs y hy, V, hV.hasDerivWithinAt, ho⟩

/-- Evolutions along the same path agree. -/
theorem IsEvolution.eq_of_eqOn (h : IsEvolution G b τ S J φ) {Q' : Type*} [NormedAddCommGroup Q']
    [NormedSpace ℝ Q'] {b' : Q' × ℝ → B} {τ' : Q' → ℝ} {S' : Set Q'} {J' : Set ℝ}
    {φ' : Q' → ℝ → ℝ → E → E} (h' : IsEvolution G b' τ' S' J' φ') (hq : q ∈ S) {q' : Q'}
    (hq' : q' ∈ S') (hJ : uIcc r s ⊆ J) (hJ' : uIcc r s ⊆ J') (hτ : τ q = τ' q')
    (hb : ∀ t ∈ uIcc r s, b (q, t) = b' (q', t)) (hy : y ∈ level G (b (q, r))) :
    φ q r s y = φ' q' r s y := by
  -- forwards both are the line from the point
  have key : ∀ {r s : ℝ} {y : E}, r ≤ s → Icc r s ⊆ J → Icc r s ⊆ J' →
      (∀ t ∈ Icc r s, b (q, t) = b' (q', t)) → y ∈ level G (b (q, r)) →
        φ q r s y = φ' q' r s y := fun {r s y} hrs hJ hJ' hb hy => by
    have h1 := h.unique q hq r s hJ (fun t => φ' q' r t y) (fun t ht => by
      beta_reduce
      rw [hτ, hb t ht]
      exact (h'.isLine hq' (hJ' (left_mem_Icc.2 hrs))
        (hb r (left_mem_Icc.2 hrs) ▸ hy)).mono hJ' t ht) s (right_mem_Icc.2 hrs)
    rw [h1, h'.self]
  rcases le_total r s with hrs | hrs
  · rw [uIcc_of_le hrs] at hJ hJ' hb
    exact key hrs hJ hJ' hb hy
  · rw [uIcc_of_ge hrs] at hJ hJ' hb
    have hr := right_mem_Icc.2 hrs
    have hs := left_mem_Icc.2 hrs
    have h1 := key hrs hJ hJ' hb (h.mem q hq r (hJ hr) s (hJ hs) y hy)
    rw [h.comp, h.self] at h1
    have h2 := congrArg (φ' q' r s) h1
    rw [h'.comp, h'.self] at h2
    exact h2.symm

end Evolution

variable [NormedAddCommGroup B] [NormedSpace ℝ B] {O : Set B}

/-- The members of a tame family are regular fibres. -/
theorem IsTameFamily.isRegularFibre (h : IsTameFamily G O) {b : B} (hb : b ∈ O) :
    IsRegularFibre (fun y => G (b, y)) (level G b) :=
  ⟨h.contDiff.comp (contDiff_const.prodMk contDiff_id), h.differentiable b, h.surjective b hb,
    fun _ => Iff.rfl⟩

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]

namespace IsTameFamily

variable (h : IsTameFamily G O)
include h

/-- The tangent spaces of the members. -/
theorem mem_tangent_iff {b : B} (hb : b ∈ O) {y : E} (hy : y ∈ level G b) (v : E) :
    v ∈ tangent (level G b) y ↔ slope G (b, y) v = 0 :=
  (h.isRegularFibre hb).mem_tangent_iff hy

/-- The integral curves of parallel transport are lines of the family. -/
theorem isTransportLine_iff (hO : ∀ s ∈ I, β s ∈ O) :
    IsTransportLine (fun s => level G (β s)) σ u I ↔ IsLine G β σ u I := by
  refine forall₂_congr fun s hs => and_congr_right fun hu => exists_congr fun V =>
    and_congr_right fun _ => forall_congr' fun v => ?_
  rw [h.mem_tangent_iff (hO s hs) hu]

/-- Integral curves of the Liouville field of a member are lines with rescaling `-1`. -/
theorem isLine_of_isLiouvilleLine {b : B} (hb : b ∈ O) (hu : IsLiouvilleLine (level G b) u I) :
    IsLine G (fun _ => b) (-1) u I := fun s hs => by
  obtain ⟨h1, V, -, hV, ho⟩ := hu s hs
  refine ⟨h1, V, hV, fun v hv => ?_⟩
  have h2 := ho v ((h.mem_tangent_iff hb h1 v).2 hv)
  have h3 : ((-1 / 2 : ℝ) : ℂ) = -((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rwa [h3, neg_smul, ← sub_eq_add_neg]

variable [FiniteDimensional ℝ B]

/-- Lines towards the end of a path extend back to earlier times. -/
theorem exists_isLine_extension (hβ : ContDiff ℝ ∞ β) {r s e : ℝ} (hrs : r ≤ s) (hse : s < e)
    (hO : ∀ t ∈ Ico r e, β t ∈ O) (hu : IsLine G β σ u (Ico s e)) :
    ∃ u', IsLine G β σ u' (Ico r e) ∧ EqOn u' u (Ico s e) := by
  have hex : ∀ t : ℝ, ∃ φ, t < e → IsEvolution G (fun p : ℝ × ℝ => β p.2) (fun _ => σ) univ
      (Icc r t) φ := fun t => by
    by_cases ht : t < e
    · obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
        (image_subset_iff.2 fun x hx => hO x ⟨hx.1, hx.2.trans_lt ht⟩) (Q := ℝ)
        (b := fun p => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ) contDiff_const (S := univ)
        (J := Icc r t) ordConnected_Icc fun q _ x hx => mem_image_of_mem β hx
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ _ _ => id, fun h => absurd h ht⟩
  choose φ hφ using hex
  have hs := (hu s ⟨le_rfl, hse⟩).1
  -- the orbit of the point at the time `s`, by an evolution up to any later time
  have key : ∀ t x, s ≤ t → t < e → x ∈ Icc r t → φ (max x s) 0 s x (u s) = φ t 0 s x (u s) :=
      fun t x hst hte hx => by
    have hm : max x s ≤ t := max_le hx.2 hst
    refine (hφ _ (hm.trans_lt hte)).eq_of_eqOn (hφ t hte) trivial trivial (fun z hz => ?_)
      (fun z hz => ?_) rfl (fun _ _ => rfl) hs
    · rw [uIcc_comm] at hz
      exact ⟨(le_min hx.1 hrs).trans hz.1, hz.2⟩
    · exact ⟨(le_min hrs hx.1).trans hz.1, hz.2.trans (max_le hst hx.2)⟩
  refine ⟨fun x => φ (max x s) 0 s x (u s), fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨t, ht, hte⟩ := exists_between (max_lt hx.2 hse)
    have hst := ((le_max_right x s).trans_lt ht).le
    have hxt := (le_max_left x s).trans_lt ht
    have h1 : IsLine G β σ (fun x => φ (max x s) 0 s x (u s)) (Icc r t) :=
      ((hφ t hte).isLine (q := 0) trivial ⟨hrs, hst⟩ hs).congr fun x hx => key t x hst hte hx
    obtain ⟨h2, V, hV, ho⟩ := h1 x ⟨hx.1, hxt.le⟩
    exact ⟨h2, V, hV.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio t, isOpen_Iio, hxt,
      fun z hz => ⟨hz.2.1, hz.1.le⟩⟩), ho⟩
  · have h1 := (hφ x hx.2).unique 0 trivial s x (Icc_subset_Icc_left hrs) u
      (hu.mono fun z hz => ⟨hz.1, hz.2.trans_lt hx.2⟩) x ⟨hx.1, le_rfl⟩
    beta_reduce
    rw [h1, max_eq_left hx.1]

/-- Each line from a point into a set at the end of the path extends back to earlier times. -/
theorem exists_isTransportLine_of_mem_vanishingSet (hβ : ContDiff ℝ ∞ β) {r s : ℝ} (hrs : r ≤ s)
    (hO : ∀ t ∈ Ico r 1, β t ∈ O) (hs : s < 1) {K : Set E} {y : E}
    (hy : y ∈ vanishingSet (fun s => level G (β s)) K s) :
    ∃ u : ℝ → E, u s = y ∧ IsTransportLine (fun s => level G (β s)) 0 u (Icc r s) ∧
      u r ∈ vanishingSet (fun s => level G (β s)) K r := by
  obtain ⟨u, rfl, hu, k, hk, hlim⟩ := hy
  rw [h.isTransportLine_iff fun t ht => hO t ⟨hrs.trans ht.1, ht.2⟩] at hu
  obtain ⟨u', hu', heq⟩ := h.exists_isLine_extension hβ hrs hs hO hu
  refine ⟨u', heq ⟨le_rfl, hs⟩, ?_, u', rfl, (h.isTransportLine_iff hO).2 hu', k, hk, ?_⟩
  · exact (h.isTransportLine_iff fun t ht => hO t ⟨ht.1, ht.2.trans_lt hs⟩).2
      (hu'.mono fun t ht => ⟨ht.1, ht.2.trans_lt hs⟩)
  · refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hs] with t ht
    exact (heq ht).symm

end IsTameFamily

/-- **The relative vanishing cycles of a set are carried into each other.** -/
theorem IsEvolution.image_vanishingSet {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ B] (h : IsTameFamily G O) {b : Q × ℝ → B} {τ : Q → ℝ} {S : Set Q}
    {J : Set ℝ} {φ : Q → ℝ → ℝ → E → E} (hφ : IsEvolution G b τ S J φ) {q : Q} (hq : q ∈ S)
    (hτ : τ q = 0) (hb : ContDiff ℝ ∞ fun s => b (q, s)) {r s : ℝ} (hrs : r ≤ s) (hs : s < 1)
    (hJ : Icc r s ⊆ J) (hO : ∀ t ∈ Ico r 1, b (q, t) ∈ O) (K : Set E) :
    φ q r s '' vanishingSet (fun s => level G (b (q, s))) K r =
      vanishingSet (fun s => level G (b (q, s))) K s := by
  have hOs : ∀ t ∈ Icc r s, b (q, t) ∈ O := fun t ht => hO t ⟨ht.1, ht.2.trans_lt hs⟩
  have key : ∀ u, IsLine G (fun s => b (q, s)) 0 u (Icc r s) → φ q r s (u r) = u s := fun u hu =>
    (hφ.unique q hq r s hJ u (hτ ▸ hu) s ⟨hrs, le_rfl⟩).symm
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨u, rfl, hu, hk⟩, rfl⟩
    have hl := (h.isTransportLine_iff hO).1 hu
    rw [key u (hl.mono fun t ht => ⟨ht.1, ht.2.trans_lt hs⟩)]
    exact ⟨u, rfl, (h.isTransportLine_iff fun t ht => hO t ⟨hrs.trans ht.1, ht.2⟩).2
      (hl.mono (Ico_subset_Ico_left hrs)), hk⟩
  · obtain ⟨u, hu, hl, hr⟩ := h.exists_isTransportLine_of_mem_vanishingSet hb hrs hO hs hy
    exact ⟨u r, hr, (key u ((h.isTransportLine_iff hOs).1 hl)).trans hu⟩

end SeidelSmith.Transport
