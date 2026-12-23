/-
Slit functions of open books with a given slit.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.BookSlit

/-!
# Slit functions of open books

Let `A` be a closed part of the open page of angle `π` of an open book, and let `m` be a smooth
function near `A` which on the page is at least `1` exactly on `A` and regular at the value `1`.  If
the rest of the page is joined to the binding off `A`, the book function times a positive smooth
function, plus `1`, is a slit function with slit `A`.  Near `A` it is known from `m` and the turn of
the pages.

## Main results

* `FurtherProofs.ContactClass.IsSmoothTurn.exists_isSlitFunction`: the slit function.
-/

noncomputable section

open Set Function Filter ContactClass Canon Topology
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- A function that is `R` near `{R ≤ 0}` and positive beyond is there at least the product of `R`
with a positive smooth function of its square that is `1` near `0`. -/
private theorem exists_profile {X : Type} [TopologicalSpace X] [CompactSpace X] {R μ : X → ℝ}
    (hR : Continuous R) (hμ : Continuous μ) (h0 : ∀ p, R p ≤ 0 → μ =ᶠ[𝓝 p] R)
    (hpos : ∀ p, 0 < R p → 0 < μ p) :
    ∃ ℓ : ℝ → ℝ, ContDiff ℝ ∞ ℓ ∧ (∀ u, 0 < ℓ u) ∧
      (∃ ε > 0, (∀ u < ε, ℓ u = 1) ∧ ∀ p, 0 < R p → R p ^ 2 < ε → μ p = R p) ∧
      ∀ p, 0 < R p → ℓ (R p ^ 2) * R p ≤ μ p := by
  have hO : IsOpen {p | μ =ᶠ[𝓝 p] R} := isOpen_setOfPred_eventually_nhds
  have hpos' : ∀ p ∈ {p | μ =ᶠ[𝓝 p] R}ᶜ, 0 < R p := fun p hp => not_le.1 fun h => hp (h0 p h)
  obtain ⟨ρ, hρ, hρR⟩ := hO.isClosed_compl.isCompact.exists_forall_le' hR.continuousOn hpos'
  obtain ⟨c, hc, hcR⟩ := hO.isClosed_compl.isCompact.exists_forall_le' (f := fun p => μ p / R p)
    (hμ.continuousOn.div hR.continuousOn fun p hp => (hpos' p hp).ne')
    fun p hp => div_pos (hpos p (hpos' p hp)) (hpos' p hp)
  set d := min c 1
  have hd : 0 < d := lt_min hc one_pos
  refine ⟨fun u => 1 - (1 - d) * Real.smoothTransition (2 * u / ρ ^ 2 - 1), ?_, fun u => ?_,
    ⟨ρ ^ 2 / 2, by positivity, fun u hu => ?_, fun p hp hpρ => ?_⟩, fun p hp => ?_⟩
  · exact contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)))
  · have h1 := Real.smoothTransition.le_one (2 * u / ρ ^ 2 - 1)
    have h2 := Real.smoothTransition.nonneg (2 * u / ρ ^ 2 - 1)
    have h3 : d ≤ 1 := min_le_right _ _
    nlinarith
  · have h1 : 2 * u / ρ ^ 2 - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by positivity)]
      linarith
    simp only [Real.smoothTransition.zero_of_nonpos h1, mul_zero, sub_zero]
  · by_contra h
    have h1 := hρR p fun he => h he.self_of_nhds
    nlinarith
  · by_cases hpO : p ∈ {p | μ =ᶠ[𝓝 p] R}
    · rw [(show μ =ᶠ[𝓝 p] R from hpO).eq_of_nhds]
      have h2 := Real.smoothTransition.nonneg (2 * R p ^ 2 / ρ ^ 2 - 1)
      have h3 : d ≤ 1 := min_le_right _ _
      have h4 := mul_nonneg (sub_nonneg.2 h3) h2
      nlinarith
    · have h1 := hρR p hpO
      have h2 : 1 ≤ 2 * R p ^ 2 / ρ ^ 2 - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        nlinarith
      have h3 := (le_div_iff₀ hp).1 (hcR p hpO)
      have h4 : d ≤ c := min_le_left _ _
      simp only [Real.smoothTransition.one_of_one_le h2]
      nlinarith

/-- A component of an open set is near a point outside the set in each connected set that leads from
the component out of the open set. -/
private theorem exists_mem_closure_notMem {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {S T : Set X} (hS : IsOpen S) (hT : IsPreconnected T) {p : X} (hpS : p ∈ S) (hpT : p ∈ T)
    (hTS : ¬T ⊆ S) : ∃ y ∈ closure (connectedComponentIn S p), y ∈ T ∧ y ∉ S := by
  by_contra! h0
  refine hTS ((IsPreconnected.subset_left_of_subset_union hS.connectedComponentIn
    isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure)
    (fun q hq => ?_) ⟨p, hpT, mem_connectedComponentIn hpS⟩ hT).trans
      (connectedComponentIn_subset S p))
  by_contra! hqK
  rw [mem_union, not_or, mem_compl_iff, not_not] at hqK
  have hqS : q ∈ S := h0 q hqK.2 hq
  obtain ⟨y, hyq, hyp⟩ := mem_closure_iff.1 hqK.2 _ hS.connectedComponentIn
    (mem_connectedComponentIn hqS)
  refine hqK.1 ?_
  rw [connectedComponentIn_eq hyp, ← connectedComponentIn_eq hyq]
  exact mem_connectedComponentIn hqS

/-- A plane in the kernel of a linear map that does not vanish is the kernel. -/
private theorem ker_eq_range {A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ} (hA : Injective A) (hAB : ∀ v, B (A v) = 0)
    (hB : B ≠ 0) : LinearMap.range A = LinearMap.ker B := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact hAB v
  · have h1 := Submodule.finrank_lt (s := LinearMap.ker B) fun h => hB (LinearMap.ker_eq_top.1 h)
    rw [finrank_euclideanSpace_fin] at h1
    rw [LinearMap.finrank_range_of_inj hA, finrank_euclideanSpace_fin]
    omega

/-- A linear map that vanishes on a plane has no full rank. -/
private theorem not_surjective {A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ} (hA : Injective A) (hAB : ∀ v, B (A v) = 0) :
    ¬Surjective B := fun hB => by
  have h1 := B.finrank_range_add_finrank_ker
  rw [← ker_eq_range hA hAB fun h0 => by
    obtain ⟨v, hv⟩ := hB 1
    simp [h0] at hv, LinearMap.finrank_range_of_inj hA, LinearMap.range_eq_top.2 hB, finrank_top,
    Complex.finrank_real_complex, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
  omega

section Surface

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {ι : X → M}
  (hι : IsDoublePage L π ι) (h : IsSmoothTurn π T H)
include hι h

/-- The values of the book function on the closed surface. -/
private theorem bookFunction_cases (p : X) :
    bookFunction π T (ι p) = ((bookFunction π T (ι p)).re : ℂ) ∧
      (ι p ∈ ⋃ i, range (L i) ∧ ι p ∉ openPage L π ∧ -(bookFunction π T (ι p)).re = 0 ∨
        ι p ∉ ⋃ i, range (L i) ∧ ι p ∉ openPage L π ∧ -(bookFunction π T (ι p)).re < 0 ∨
        ι p ∉ ⋃ i, range (L i) ∧ ι p ∈ openPage L π ∧ 0 < -(bookFunction π T (ι p)).re ∧
          -(bookFunction π T (ι p)).re = ‖bookFunction π T (ι p)‖) := by
  by_cases hp : ι p ∈ ⋃ i, range (L i)
  · have h1 : ι p ∉ openPage L π := fun h1 => h1.2 hp
    simp [h.bookFunction_eq_zero_iff.2 hp, hp, h1]
  obtain ⟨h1, h2⟩ := h.bookFunction_eq hp
  have h3 := norm_pos_iff.2 h2
  generalize ‖bookFunction π T (ι p)‖ = r at *
  rcases (hι.range_eq.subset (mem_range_self p)).resolve_left hp with h4 | h4
  · have h5 : ι p ∉ openPage L π := fun h5 => by
      have := h5.1.symm.trans h4
      norm_num at this
    rw [h4, mul_one] at h1
    rw [h1]
    exact ⟨by simp, .inr (.inl ⟨hp, h5, by simpa using h3⟩)⟩
  · rw [h4, mul_neg_one] at h1
    rw [h1]
    exact ⟨by simp, .inr (.inr ⟨hp, ⟨h4, hp⟩, by simpa using h3, by simp⟩)⟩

/-- On the binding the book function of the closed surface is regular. -/
private theorem mfderiv_re_ne_zero [T2Space M] {p : X} (hp : ι p ∈ ⋃ i, range (L i)) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => -(bookFunction π T (ι q)).re) p ≠ 0 := fun h0 => by
  have hF := (h.contMDiff_bookFunction (ι p)).mdifferentiableAt (by simp)
  have hι' := (hι.contMDiff p).mdifferentiableAt (by simp)
  have h1 : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bookFunction π T) (ι p) (mfderiv (𝓡 2) (𝓡 3) ι p v) = 0 :=
    fun v => by
      have hR : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun q => -(bookFunction π T (ι q)).re) p :=
        (Complex.reCLM.differentiableAt.mdifferentiableAt.comp p (hF.comp p hι')).neg
      have he : bookFunction π T ∘ ι =
          (-Complex.ofRealCLM) ∘ fun q => -(bookFunction π T (ι q)).re := funext fun q => by
        simpa using (bookFunction_cases hι h q).1
      refine (mfderiv_comp_apply p hF hι' v).symm.trans ?_
      rw [he]
      refine (mfderiv_comp_apply p (-Complex.ofRealCLM).differentiableAt.mdifferentiableAt hR
        v).trans ?_
      rw [h0]
      exact map_zero _
  exact not_surjective (A := (mfderiv (𝓡 2) (𝓡 3) ι p).toLinearMap)
    (B := (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bookFunction π T) (ι p)).toLinearMap) (hι.injective_mfderiv p) h1
    (h.surjective_mfderiv_bookFunction hp)

/-- The directions in which the angle does not change are tangent to the page. -/
theorem IsDoublePage.exists_mfderiv_eq [T2Space M] {p : X} (hp : ι p ∈ openPage L π)
    {v : TangentSpace (𝓡 3) (ι p)} (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (ι p) v = 0) :
    ∃ w, mfderiv (𝓡 2) (𝓡 3) ι p w = v := by
  have h1 : ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (ι p) (mfderiv (𝓡 2) (𝓡 3) ι p w) = 0 := fun w => by
    refine (mfderiv_comp_apply p ((h.angle _ hp.2).1.mdifferentiableAt (by simp))
      ((hι.contMDiff p).mdifferentiableAt (by simp)) w).symm.trans ?_
    have he : π ∘ ι =ᶠ[𝓝 p] fun _ => -1 := (hι.eventually_page h hp).mono fun q hq => hq.1
    rw [he.mfderiv_eq, mfderiv_const]
    rfl
  have h2 := ker_eq_range (A := (mfderiv (𝓡 2) (𝓡 3) ι p).toLinearMap)
    (B := (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (ι p)).toLinearMap) (hι.injective_mfderiv p) h1
    fun h0 => (h.angle _ hp.2).2.2 (ContinuousLinearMap.coe_injective h0)
  exact h2.ge hv

/-- In a connected manifold the page is connected. -/
private theorem isPreconnected_page [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hn : 0 < n) : IsPreconnected (ι ⁻¹' openPage L π) := by
  have h1 := (FarFloer.Contact.isPathConnected_page hn h.angle h.angle_tube (-1)).isConnected
  refine hι.isEmbedding.isInducing.isPreconnected_image.1 ?_
  rw [image_preimage_eq_of_subset fun x hx => hι.range_eq.superset (.inr (.inr hx.1))]
  simpa [openPage] using h1.isPreconnected

end Surface

/-- **The slit function of an open book** with a given slit in a page and a given germ there. -/
theorem IsSmoothTurn.exists_isSlitFunction [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (h : IsSmoothTurn π T H) (o : Manifold.Orientation (𝓡 3) M) {A U : Set M}
    {m : M → ℝ} (hA : IsClosed A) (hne : A.Nonempty) (hAP : A ⊆ openPage L π) (hU : IsOpen U)
    (hAU : A ⊆ U) (hm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ m U)
    (hmA : ∀ x ∈ U ∩ openPage L π, x ∈ A ↔ 1 ≤ m x)
    (hm1 : ∀ x ∈ A, m x = 1 → ∃ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) m x v ≠ 0)
    (hlow : ∀ x ∈ openPage L π \ A, ∃ S ⊆ ((⋃ i, range (L i)) ∪ {q | π q = -1}) \ A,
      IsPreconnected S ∧ x ∈ S ∧ (S ∩ ⋃ i, range (L i)).Nonempty) :
    ∃ k : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧ (∀ x, 0 < k x) ∧
      IsSlitFunction (fun x => 1 + k x • bookFunction π T x) ∧
      (∀ x, 1 + k x • bookFunction π T x ∈ Complex.slitPlane ↔ x ∉ A) ∧
      ∀ᶠ q in 𝓝ˢ A, q ∈ openPage L π → ∀ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        1 + k (H t q) • bookFunction π T (H t q) = 1 - m q * Complex.exp (t * Complex.I) := by
  obtain ⟨X, _, _, _, _, _, ι, hι⟩ := exists_isDoublePage o h
  have hpage : ∀ {x}, x ∈ openPage L π → ∃ p, ι p = x := fun hx =>
    hι.range_eq.superset (.inr (.inr hx.1))
  have : Nonempty X := by
    obtain ⟨x, hx⟩ := hne
    exact (hpage (hAP hx)).nonempty
  have hιc := hι.contMDiff.continuous
  -- the negative book function on the closed surface
  set R : X → ℝ := fun p => -(bookFunction π T (ι p)).re with hR
  have hRs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ R :=
    (Complex.reCLM.contMDiff.comp (h.contMDiff_bookFunction.comp hι.contMDiff)).neg
  have hRpos : ∀ {p}, 0 < R p ↔ ι p ∈ openPage L π := fun {p} => by
    rcases (bookFunction_cases hι h p).2 with h1 | h1 | h1
    · exact iff_of_false h1.2.2.not_gt h1.2.1
    · exact iff_of_false h1.2.2.not_gt h1.2.1
    · exact iff_of_true h1.2.2.1 h1.2.1
  have hRzero : ∀ {p}, R p = 0 ↔ ι p ∈ ⋃ i, range (L i) := fun {p} => by
    rcases (bookFunction_cases hι h p).2 with h1 | h1 | h1
    · exact iff_of_true h1.2.2 h1.1
    · exact iff_of_false h1.2.2.ne h1.1
    · exact iff_of_false h1.2.2.1.ne' h1.1
  have hRnorm : ∀ {p}, ι p ∈ openPage L π → ‖bookFunction π T (ι p)‖ = R p := fun {p} hp => by
    rcases (bookFunction_cases hι h p).2 with h1 | h1 | h1
    · exact absurd hp h1.2.1
    · exact absurd hp h1.2.1
    · exact h1.2.2.2.symm
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hS : IsOpen ({p | 0 < R p} \ ι ⁻¹' A) :=
    (isOpen_lt continuous_const hRs.continuous).sdiff (hA.preimage hιc)
  have hbind : ∀ p, 0 < R p → p ∉ ι ⁻¹' A →
      ∃ y ∈ closure (connectedComponentIn ({p | 0 < R p} \ ι ⁻¹' A) p), R y = 0 :=
    fun p hp hpA => by
      obtain ⟨S, hSA, hSc, hpS, b, hbS, hb⟩ := hlow (ι p) ⟨hRpos.1 hp, hpA⟩
      have hSι : S ⊆ range ι := fun x hx =>
        hι.range_eq.superset ((hSA hx).1.imp_right .inr)
      obtain ⟨b, rfl⟩ := hSι hbS
      obtain ⟨y, hy, hyS, hyn⟩ := exists_mem_closure_notMem hS (T := ι ⁻¹' S)
        (hι.isEmbedding.isInducing.isPreconnected_image.1
          (by rwa [image_preimage_eq_of_subset hSι])) ⟨hp, hpA⟩ hpS
        fun h => (h hbS).1.ne' (hRzero.2 hb)
      exact ⟨y, hy, hRzero.2 <| by_contra fun h =>
        hyn ⟨hRpos.2 ⟨(hSA hyS).1.resolve_left h, h⟩, (hSA hyS).2⟩⟩
  have hpiece : ∀ p, 0 < R p → p ∉ ι ⁻¹' A →
      ∃ y ∈ closure (connectedComponentIn ({p | 0 < R p} \ ι ⁻¹' A) p), y ∈ ι ⁻¹' A :=
    fun p hp hpA => by
      obtain ⟨-, -, -, -, b, -, hb⟩ := hlow (ι p) ⟨hRpos.1 hp, hpA⟩
      obtain ⟨a, ha⟩ := hne
      obtain ⟨a, rfl⟩ := hpage (hAP ha)
      obtain ⟨y, hy, hyP, hyn⟩ := exists_mem_closure_notMem hS
        (isPreconnected_page hι h (mem_iUnion.1 hb).choose.pos) ⟨hp, hpA⟩ (hRpos.1 hp)
        fun h => (h (hAP ha)).2 ha
      exact ⟨y, hy, by_contra fun h => hyn ⟨hRpos.2 hyP, h⟩⟩
  have hmι : ∀ p ∈ ι ⁻¹' A, (m ∘ ι) p = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (m ∘ ι) p ≠ 0 :=
    fun p hp hp1 h0 => by
      obtain ⟨v, hv, hmv⟩ := hm1 (ι p) hp hp1
      obtain ⟨w, rfl⟩ := hι.exists_mfderiv_eq h (hAP hp) hv
      refine hmv ((mfderiv_comp_apply p ((hm.contMDiffAt (hU.mem_nhds (hAU hp))).mdifferentiableAt
        (by simp)) ((hι.contMDiff p).mdifferentiableAt (by simp)) w).symm.trans ?_)
      rw [h0]
      rfl
  obtain ⟨μ, hμ, hμm, hμR, hμI, hμs⟩ := exists_saddleFunction (C := ι ⁻¹' A)
    (U := ι ⁻¹' U ∩ {p | 0 < R p}) (m := m ∘ ι) hRs
    (fun p hp => mfderiv_re_ne_zero hι h (hRzero.1 hp)) (hA.preimage hιc)
    (fun p hp => hRpos.2 (hAP hp))
    ((hU.preimage hιc).inter (isOpen_lt continuous_const hRs.continuous))
    (fun p hp => ⟨hAU hp, hRpos.2 (hAP hp)⟩)
    (hm.comp hι.contMDiff.contMDiffOn fun p hp => hp.1)
    (fun p hp => hmA (ι p) ⟨hp.1, hRpos.1 hp.2⟩) hmι hbind hpiece
  have hμA : ∀ {p}, ι p ∈ A → 1 ≤ μ p := fun {p} hp => by
    rw [(hμm p hp).eq_of_nhds]
    exact (hmA _ ⟨hAU hp, hAP hp⟩).1 hp
  have hμ0 : ∀ p, 0 < R p → 0 < μ p := fun p hp => by
    by_cases hpA : p ∈ ι ⁻¹' A
    · exact one_pos.trans_le (hμA hpA)
    · exact (hμI p hp hpA).1
  obtain ⟨ℓ, hℓ, hℓ0, ⟨ε, hε, hε1, hε2⟩, hℓμ⟩ :=
    exists_profile hRs.continuous hμ.continuous hμR hμ0
  have hP : IsPageProfile π T ι μ ℓ :=
    { contMDiff := hμ
      contDiff := hℓ
      pos := hℓ0
      exists_eq := ⟨ε, hε, hε1, fun p hp => by
        rw [hRnorm hp]
        exact hε2 p (hRpos.2 hp)⟩
      le := fun p hp => by
        rw [hRnorm hp]
        exact hℓμ p (hRpos.2 hp) }
  refine ⟨slitFactor π T H ι μ ℓ, hP.contMDiff_slitFactor hι h, hP.slitFactor_pos hι h,
    hP.isSlitFunction hι h (fun p hp hp1 => ?_) (fun p hp hp1 => ?_), fun x => ⟨fun hx hxA => ?_,
    fun hxA => ?_⟩, ?_⟩
  · have hpA : p ∈ ι ⁻¹' A := by_contra fun hpA => (hμI p (hRpos.2 hp) hpA).2.ne hp1
    rw [(hμm p hpA).mfderiv_eq]
    exact hmι p hpA ((hμm p hpA).eq_of_nhds.symm.trans hp1)
  · exact hμs p (hRpos.2 hp) fun hpA => hp1.not_ge (hμA hpA)
  · obtain ⟨p, rfl⟩ := hpage (hAP hxA)
    have h1 := bookSlit_page (μ := μ) (ℓ := ℓ) hι h (hAP hxA)
    rw [← bookSlit, h1, Complex.ofReal_mem_slitPlane] at hx
    linarith [hμA hxA]
  · by_contra hx
    obtain ⟨p, hp, rfl, hp1⟩ := hP.exists_of_notMem_slitPlane hι h hx
    exact hp1.not_gt (hμI p (hRpos.2 hp) hxA).2
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    obtain ⟨p, rfl⟩ := hpage (hAP hx)
    have h1 := hμm p hx
    rw [EventuallyEq, hι.isEmbedding.nhds_eq_comap, eventually_comap] at h1
    filter_upwards [h1] with q hq hqP t ht
    obtain ⟨p, rfl⟩ := hpage hqP
    refine (bookSlit_turn_of_nonneg hι h hqP ⟨by linarith [ht.1, Real.pi_pos],
      by linarith [ht.2, Real.pi_pos]⟩ (Real.cos_nonneg_of_mem_Icc ht)).trans ?_
    rw [hq p rfl]
    rfl

end FurtherProofs.ContactClass
