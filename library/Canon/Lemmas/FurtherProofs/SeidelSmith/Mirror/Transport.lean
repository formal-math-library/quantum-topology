import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Rescaled
import Canon.Lemmas.FurtherProofs.SeidelSmith.MirrorLagrangian

/-!
# The mirror image of transports

Transport along a path of submanifolds of the slice that are their own mirror images commutes with
the mirror image.  So the points that are their own mirror images are carried to such points.

## Main results

* `SeidelSmith.Transport.IsEvolution.mirror_apply`
* `SeidelSmith.Transport.IsTameFamily.mem_image_of_mirror_eq`
-/

open EmbeddedKahler Function Set FurtherTheory.SymplecticKhovanov SymplecticKhovanov
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace SeidelSmith.Transport

variable {n : ℕ} {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × Slice n → W} {O : Set B}

/-- The mirror image of a line is a line. -/
theorem IsTameFamily.isLine_mirror (h : IsTameFamily G O) {β : ℝ → B} {σ : ℝ} {u : ℝ → Slice n}
    {I : Set ℝ} (hO : ∀ s ∈ I, β s ∈ O)
    (hm : ∀ s ∈ I, ∀ y ∈ level G (β s), mirror n y ∈ level G (β s)) (hu : IsLine G β σ u I) :
    IsLine G β σ (fun s => mirror n (u s)) I := fun s hs => by
  obtain ⟨h1, V, hV, ho⟩ := hu s hs
  let M : Slice n →L[ℝ] Slice n :=
    (AddMonoidHomClass.toAddMonoidHom (mirror n)).toRealLinearMap (mirror n).continuous
  refine ⟨hm s hs _ h1, mirror n V, M.hasFDerivAt.comp_hasDerivWithinAt s hV, fun v hv => ?_⟩
  have h2 := h.isRegularFibre (hO s hs)
  have h3 := h2.fderiv_map_eq_zero h2 (F := M) M.differentiableAt
    (eventually_nhdsWithin_of_forall fun z hz => hm s hs z hz) (hm s hs _ h1) hv
  rw [M.fderiv] at h3
  change slope G (β s, mirror n (mirror n (u s))) (mirror n v) = 0 at h3
  rw [mirror_mirror] at h3
  have h4 := congrArg conj (ho _ h3)
  rw [← inner_mirror, mirror_mirror, map_zero, map_add, map_smulₛₗ, Complex.conj_ofReal] at h4
  exact h4

/-- **Transport commutes with the mirror image.** -/
theorem IsEvolution.mirror_apply (h : IsTameFamily G O) {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {b : Q × ℝ → B} {τ : Q → ℝ} {S : Set Q} {J : Set ℝ}
    {φ : Q → ℝ → ℝ → Slice n → Slice n} (hφ : IsEvolution G b τ S J φ) {q : Q} (hq : q ∈ S)
    {r s : ℝ} (hJ : uIcc r s ⊆ J) (hO : ∀ t ∈ uIcc r s, b (q, t) ∈ O)
    (hm : ∀ t ∈ uIcc r s, ∀ y ∈ level G (b (q, t)), mirror n y ∈ level G (b (q, t)))
    {y : Slice n} (hy : y ∈ level G (b (q, r))) : mirror n (φ q r s y) = φ q r s (mirror n y) := by
  -- forwards both are the line from the mirror image
  have key : ∀ {r s : ℝ} {y : Slice n}, r ≤ s → Icc r s ⊆ J → (∀ t ∈ Icc r s, b (q, t) ∈ O) →
      (∀ t ∈ Icc r s, ∀ y ∈ level G (b (q, t)), mirror n y ∈ level G (b (q, t))) →
        y ∈ level G (b (q, r)) → mirror n (φ q r s y) = φ q r s (mirror n y) :=
      fun {r s y} hrs hJ hO hm hy => by
    have h1 := hφ.unique q hq r s hJ _ (h.isLine_mirror hO hm
      ((hφ.isLine hq (hJ (left_mem_Icc.2 hrs)) hy).mono hJ)) s (right_mem_Icc.2 hrs)
    beta_reduce at h1
    rwa [hφ.self] at h1
  rcases le_total r s with hrs | hrs
  · rw [uIcc_of_le hrs] at hJ hO hm
    exact key hrs hJ hO hm hy
  · rw [uIcc_of_ge hrs] at hJ hO hm
    have h1 := key hrs hJ hO hm (hφ.mem q hq r (hJ (right_mem_Icc.2 hrs)) s
      (hJ (left_mem_Icc.2 hrs)) y hy)
    rw [hφ.comp, hφ.self] at h1
    rw [h1, hφ.comp, hφ.self]

/-- A line from a point that is its own mirror image stays in such points. -/
theorem IsTameFamily.mirror_eq_of_isLine [FiniteDimensional ℝ B] (h : IsTameFamily G O)
    {β : ℝ → B} (hβ : ContDiff ℝ ∞ β) {r s : ℝ} (hrs : r ≤ s) (hO : ∀ t ∈ Icc r s, β t ∈ O)
    (hm : ∀ t ∈ Icc r s, ∀ y ∈ level G (β t), mirror n y ∈ level G (β t)) {σ : ℝ}
    {u : ℝ → Slice n} (hu : IsLine G β σ u (Icc r s)) (hr : mirror n (u r) = u r) :
    mirror n (u s) = u s := by
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hO) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd)
    (σ := fun _ => σ) contDiff_const (S := univ) ordConnected_Icc
    fun _ _ s hs => mem_image_of_mem β hs
  have h1 := fun u hu => hφ.unique 0 trivial r s Subset.rfl u hu s (right_mem_Icc.2 hrs)
  have h2 := h1 _ (h.isLine_mirror hO hm hu)
  beta_reduce at h2
  rw [h2, hr, ← h1 u hu]

/-- **Rescaled transport of the points that are their own mirror images** reaches all such
points. -/
theorem IsTameFamily.mem_image_of_mirror_eq [FiniteDimensional ℝ B] (h : IsTameFamily G O)
    {β : ℝ → B} (hβ : ContDiff ℝ ∞ β) (hO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (β s), mirror n y ∈ level G (β s)) {c σ : ℝ}
    {A : Set (Slice n)} {U : Slice n → ℝ → Slice n}
    (hU : IsRescaledTransport (fun s => level G (β s)) c σ U) (hc : ∀ y ∈ A, ‖y‖ ^ 2 / 4 ≤ c)
    (hA : ∀ y ∈ level G (β 0), mirror n y = y → y ∈ A) {y : Slice n} (hy : y ∈ level G (β 1))
    (hy' : mirror n y = y) : y ∈ (fun z => U z (1 + σ)) '' A := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hO) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd)
    (σ := fun _ => σ) contDiff_const (S := univ) ordConnected_Icc
    fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := β 1))
    (singleton_subset_iff.2 (hO 1 h1)) (b := fun _ : ℝ × ℝ => β 1) contDiff_const (σ := fun _ => -1)
    contDiff_const (S := univ) (ordConnected_univ (α := ℝ)) fun _ _ _ _ => rfl
  let x := l 0 (1 + σ) 1 y
  have hx : x ∈ level G (β 1) := hl.mem 0 trivial _ trivial 1 trivial y hy
  have hx' : mirror n x = x := by
    have h2 := hl.mirror_apply h (q := 0) trivial (r := 1 + σ) (s := 1) (subset_univ _)
      (fun _ _ => hO 1 h1) (fun _ _ => hm 1 h1) hy
    rwa [hy'] at h2
  have hz : φ 0 1 0 x ∈ level G (β 0) := hφ.mem 0 trivial 1 h1 0 h0 x hx
  have hz' : mirror n (φ 0 1 0 x) = φ 0 1 0 x := by
    have h3 : uIcc (1 : ℝ) 0 = Icc 0 1 := uIcc_of_ge zero_le_one
    have h2 := hφ.mirror_apply h (q := 0) trivial (r := 1) (s := 0) h3.subset
      (fun t ht => hO t (h3 ▸ ht)) (fun t ht => hm t (h3 ▸ ht)) hx
    rwa [hx'] at h2
  refine ⟨φ 0 1 0 x, hA _ hz hz', ?_⟩
  have h2 := h.eq_of_isRescaledTransport hφ hl (q := 0) trivial hO rfl hU hz (hc _ (hA _ hz hz'))
  beta_reduce at h2 ⊢
  rw [h2, hφ.comp, hφ.self, hl.comp, hl.self]

end SeidelSmith.Transport
