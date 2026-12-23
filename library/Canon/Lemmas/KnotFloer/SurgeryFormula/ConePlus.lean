/-
The surgery cones as plus complexes with finite windows.
-/
import Canon.Lemmas.FloerAnalysis.ALG.ConeTails
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeBasics
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipChange
import Canon.Lemmas.KnotFloer.SurgeryFormula.PlusWindow

/-!
# Finite windows of the surgery cones

A surgery cone with any grading that shifts the Maslov grading on each label and lowers by one
along `v` and `h` is a plus complex.  Outside a window of finitely many labels it is acyclic, so
its homology and those of the kernels of the powers of `U` are those of the window, whose homology
has the type of `HF⁺`.

## Main results

* `SurgeryFormula.isPlusComplex_cone`: the cone is a plus complex.
* `SurgeryFormula.hasPlusWindow_cone`: the window, for a step of either sign.
* `SurgeryFormula.isPlusType_cone`: the homology of the cone has the type of `HF⁺`.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.ConeTails

namespace KnotFloer.SurgeryFormula

variable {G : Type*} (C : KnotComplex G) (hC : HasFlipEquivalence C) (s : ℤ → ℤ) (step : ℤ)
  (sh : ℤ → ℤ)

/-- The grading of a cone that adds `sh n` to the Maslov grading on the label `n`, one less on
the copies of `B⁺`.  For `sh` the constants of the cone it is the grading of the cone. -/
def shiftGrading : ConeBasis C s → ℤ :=
  Sum.elim (fun p => (aComplex C (s p.1)).grading p.2 + sh p.1)
    fun p => (bComplex C).grading p.2 + sh p.1 - 1

/-- For a non-negative step the grading of a cone is of this form. -/
theorem shiftGrading_coneShift (hs : 0 ≤ step) :
    shiftGrading C s (coneShift s step) = coneGrading C s step := by
  funext b
  rcases b with p | p <;>
    simp only [shiftGrading, coneGrading, Sum.elim_inl, Sum.elim_inr, if_neg (not_lt.2 hs), add_zero]

variable {C s step sh}

/-- The differential lowers such a grading by one. -/
theorem isHomogeneous_shiftGrading (hsh : ∀ n, sh (n + step) = sh n + 2 * s n) :
    IsHomogeneous (shiftGrading C s sh) (shiftGrading C s sh) (-1)
      (coneDifferential C hC s step) := by
  classical
  rintro (⟨n, p⟩ | ⟨n, p⟩) r hr
  · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) =
      coneInclA C s n (single p 1) by simp [coneInclA],
      KnotFloer.SurgeryFormula.coneDifferential_inclA] at hr
    rcases Finset.mem_union.1 (support_add hr) with h | h
    · rcases Finset.mem_union.1 (support_add h) with h' | h'
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h')
        have h1 := (aComplex C (s n)).differential_homogeneous p q hq
        simp only [shiftGrading, Sum.elim_inl] at h1 ⊢
        omega
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h')
        have h1 := (verticalMap C (s n)).2.2.2 p q hq
        simp only [shiftGrading, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
        omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      have h1 := (horizontalMap C (s n) hC).2.2.2 p q hq
      simp only [shiftGrading, Sum.elim_inl, Sum.elim_inr, hsh] at h1 ⊢
      omega
  · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) =
      coneInclB C s n (single p 1) by simp [coneInclB],
      KnotFloer.SurgeryFormula.coneDifferential_inclB] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
    have h1 := (bComplex C).differential_homogeneous p q hq
    simp only [shiftGrading, Sum.elim_inr] at h1 ⊢
    omega

/-- The variable lowers it by two. -/
theorem isHomogeneous_shiftGrading_coneU :
    IsHomogeneous (shiftGrading C s sh) (shiftGrading C s sh) (-2) (coneU C s) := by
  classical
  rintro (⟨n, p⟩ | ⟨n, p⟩) r hr
  · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) =
      coneInclA C s n (single p 1) by simp [coneInclA], coneU_inclA] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
    have h1 := (aComplex C (s n)).U_homogeneous p q hq
    simp only [shiftGrading, Sum.elim_inl] at h1 ⊢
    omega
  · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) =
      coneInclB C s n (single p 1) by simp [coneInclB], coneU_inclB] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
    have h1 := (bComplex C).U_homogeneous p q hq
    simp only [shiftGrading, Sum.elim_inr] at h1 ⊢
    omega

/-- On a quotient complex `U` carries `[x, a + 1]` to `[x, a]`. -/
theorem region_U_single {S : Set (ℤ × ℤ)} (hS : IsUpperSet S) {p q : regionBasis C.alexander S}
    (h : q.1 = (p.1.1, p.1.2 + 1)) :
    (region C S hS.ordConnected).U (single q 1) = single p 1 := by
  ext r
  rw [projection_apply_single]
  simp only [infinityShift, lmapDomain_apply, mapDomain_single, h, add_sub_cancel_right]
  exact single_apply_left Subtype.val_injective p r 1

/-- The place above a basis element is again in the region. -/
theorem regionBasis_succ {S : Set (ℤ × ℤ)} (hS : IsUpperSet S) (p : regionBasis C.alexander S) :
    (p.1.1, p.1.2 + 1) ∈ regionBasis C.alexander S :=
  hS (show (p.1.2, p.1.2 + C.alexander p.1.1) ≤
    (p.1.2 + 1, p.1.2 + 1 + C.alexander p.1.1) by simp only [Prod.mk_le_mk]; omega) p.2

/-- The element above a basis element of the cone, which `U` carries to it. -/
def coneUp : ConeBasis C s → ConeBasis C s
  | Sum.inl ⟨n, p⟩ => Sum.inl ⟨n, ⟨_, regionBasis_succ (isUpperSet_aRegion (s n)) p⟩⟩
  | Sum.inr (n, p) => Sum.inr (n, ⟨_, regionBasis_succ isUpperSet_bRegion p⟩)

/-- `U` carries the element above to the element. -/
theorem coneU_coneUp (b : ConeBasis C s) : coneU C s (single (coneUp b) 1) = single b 1 := by
  rcases b with ⟨n, p⟩ | ⟨n, p⟩ <;> simp only [coneUp, coneU, linearCombination_single,
    one_smul, Sum.elim_inl, Sum.elim_inr]
  · rw [region_U_single (isUpperSet_aRegion (s n)) (p := p) rfl]
    simp [coneInclA]
  · rw [region_U_single isUpperSet_bRegion (p := p) rfl]
    simp [coneInclB]

/-- The variable of the cone is onto. -/
theorem surjective_coneU : Function.Surjective (coneU C s) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩
  | single b r => exact ⟨r • single (coneUp b) 1, by rw [map_smul, coneU_coneUp, smul_single_one]⟩

/-- **The cone is a plus complex.** -/
theorem isPlusComplex_cone (hsh : ∀ n, sh (n + step) = sh n + 2 * s n) :
    IsPlusComplex (coneU C s) (coneDifferential C hC s step) (shiftGrading C s sh) :=
  ⟨commute_coneU_coneDifferential C hC s step,
    coneDifferential_coneDifferential C hC s step, surjective_coneU,
    isHomogeneous_shiftGrading hC hsh, isHomogeneous_shiftGrading_coneU⟩

/-- `U` stays in one copy. -/
theorem isClosedUnder_coneU {W : Set (ConeBasis C s)}
    (hA : ∀ n p q, (Sum.inl ⟨n, p⟩ : ConeBasis C s) ∈ W → (Sum.inl ⟨n, q⟩ : ConeBasis C s) ∈ W)
    (hB : ∀ n p q, (Sum.inr (n, p) : ConeBasis C s) ∈ W → (Sum.inr (n, q) : ConeBasis C s) ∈ W) :
    IsClosedUnder (coneU C s) W := by
  classical
  rintro (⟨n, p⟩ | ⟨n, p⟩) hx y hy <;> refine by_contra fun hne => hy ?_
  · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) =
      coneInclA C s n (single p 1) by simp [coneInclA], coneU_inclA, ← Ne, ← mem_support_iff] at hne
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hne)
    exact hA n p q hx
  · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) =
      coneInclB C s n (single p 1) by simp [coneInclB], coneU_inclB, ← Ne, ← mem_support_iff] at hne
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hne)
    exact hB n p q hx

variable {M N : ℤ}

/-- **The window of a cone.**  When the labels are large above `N` and small below `M`, the cone
has its window as plus window, whatever the sign of the step. -/
theorem hasPlusWindow_cone (hsh : ∀ n, sh (n + step) = sh n + 2 * s n) (h₁ : M + step ≤ N)
    (hMN : M ≤ N) (hup : ∀ n, N ≤ n → (∀ x, C.alexander x ≤ s n) ∧ 1 ≤ s n)
    (hdown : ∀ n, n < M → (∀ x, s n ≤ C.alexander x) ∧ s n ≤ -1) :
    HasPlusWindow (isPlusComplex_cone hC hsh) (window C s step M N) := by
  have hT := mem_tailSet_iff (C := C) (s := s) (step := step) hMN
  have hU : IsClosedUnder (coneU C s) (window C s step M N)ᶜ :=
    isClosedUnder_coneU (fun _ _ _ h => h) fun _ _ _ h => h
  have hac : ∀ z : ConeBasis C s →₀ ZMod 2, (∀ x ∈ window C s step M N, z x = 0) →
      (∀ x ∉ window C s step M N, coneDifferential C hC s step z x = 0) →
      ∃ t : ConeBasis C s →₀ ZMod 2, (∀ x ∈ window C s step M N, t x = 0) ∧
        ∀ x ∉ window C s step M N, coneDifferential C hC s step t x = z x := fun z hz hdz => by
    obtain ⟨t, ht, ht'⟩ := exists_tail_boundary (hC := hC) h₁ hup hdown (z := z)
      (fun b hb => hz b (not_not.1 fun h => hb ((hT b).2 h)))
      fun b hb => hdz b ((hT b).1 hb)
    exact ⟨t, fun x hx => ht x fun h => (hT x).1 h hx, fun x hx => ht' x ((hT x).2 hx)⟩
  rcases le_total 0 step with hs | hs
  · refine plusWindow_of_quotient _ hU (fun x hx y hy => by_contra fun hne => ?_) hac
    obtain ⟨hA, hB⟩ := coneDifferential_support hne
    have hy' := not_not.1 hy
    rcases x with ⟨n, p⟩ | ⟨n, p⟩
    · have hx' : ¬ (M ≤ n ∧ n < N) := hx
      rcases hA n p rfl with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact hx' hy'
      · have hy'' : M + step ≤ n ∧ n < N := hy'
        omega
      · have hy'' : M + step ≤ n + step ∧ n + step < N := hy'
        omega
    · obtain ⟨q, rfl⟩ := hB n p rfl
      exact hx hy'
  · refine plusWindow_of_subcomplex _ hU (isClosedUnder_coneU (fun _ _ _ h => h) fun _ _ _ h => h)
      (fun x hx y hy => by_contra fun hne => hy ?_) hac
    obtain ⟨hA, hB⟩ := coneDifferential_support hne
    rcases x with ⟨n, p⟩ | ⟨n, p⟩
    · have hx' : M ≤ n ∧ n < N := hx
      rcases hA n p rfl with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact hx
      · exact (show M + step ≤ n ∧ n < N by omega)
      · exact (show M + step ≤ n + step ∧ n + step < N by omega)
    · obtain ⟨q, rfl⟩ := hB n p rfl
      exact hx

/-- The homology of a window has the type of `HF⁺`: the window has finitely many labels. -/
theorem isPlusType_window (P : IsPlusComplex (windowEnd (coneU C s) (window C s step M N))
      (windowEnd (coneDifferential C hC s step) (window C s step M N))
      fun x : window C s step M N => shiftGrading C s sh x) :
    IsPlusType (homologyPiece (windowEnd (coneU C s) (window C s step M N))
      (windowEnd (coneDifferential C hC s step) (window C s step M N))
      fun x : window C s step M N => shiftGrading C s sh x) := by
  classical
  have : Finite G := C.finite_generator
  let lab : Set ℤ := Set.Icc (min M (M + step)) N
  have hlab : lab.Finite := Set.finite_Icc _ _
  let dA : ℤ × G → ℤ := fun p =>
    C.maslov p.2 + 2 * min 0 (s p.1 - C.alexander p.2) + sh p.1
  let dB : ℤ × G → ℤ := fun p => C.maslov p.2 + sh p.1 - 1
  have hfin : (lab ×ˢ (Set.univ : Set G)).Finite := hlab.prod Set.finite_univ
  obtain ⟨m, hm⟩ := ((hfin.image dA).union (hfin.image dB)).bddBelow
  obtain ⟨ℓ, hℓ⟩ := ((hfin.image dA).union (hfin.image dB)).bddAbove
  refine isPlusType_of_bounded P (m := m) (ℓ := ℓ + 1) ?_ ?_
  · rintro ⟨⟨n, ⟨⟨x, a⟩, hp⟩⟩ | ⟨n, ⟨⟨x, a⟩, hp⟩⟩, hb⟩
    · have hb' : M ≤ n ∧ n < N := hb
      have h1 := hm (Or.inl ⟨(n, x), ⟨⟨by omega, by omega⟩, Set.mem_univ _⟩, rfl⟩)
      simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff] at hp
      simp only [dA, shiftGrading, infinityGrading, Sum.elim_inl] at h1 ⊢
      omega
    · have hb' : M + step ≤ n ∧ n < N := hb
      have h1 := hm (Or.inr ⟨(n, x), ⟨⟨by omega, by omega⟩, Set.mem_univ _⟩, rfl⟩)
      simp only [regionBasis, bRegion, Set.mem_ofPred_eq] at hp
      simp only [dB, shiftGrading, infinityGrading, Sum.elim_inr] at h1 ⊢
      omega
  intro k hk v hv hUv
  refine Finsupp.ext fun ⟨b, hb⟩ => by_contra fun hne => ?_
  have hdeg : shiftGrading C s sh b = k := (mem_supported _ _).1 hv (mem_support_iff.2 hne)
  -- a basis element of that degree is the one above another, at which `U v` is its coefficient
  have key : ∃ b₀ ∈ window C s step M N, coneUp b₀ = b := by
    rcases b with ⟨n, ⟨⟨x, a⟩, hp⟩⟩ | ⟨n, ⟨⟨x, a⟩, hp⟩⟩
    · have hb' : M ≤ n ∧ n < N := hb
      have h1 := hℓ (Or.inl ⟨(n, x), ⟨⟨by omega, by omega⟩, Set.mem_univ _⟩, rfl⟩)
      simp only [dA, shiftGrading, infinityGrading, Sum.elim_inl] at h1 hdeg
      refine ⟨Sum.inl ⟨n, ⟨(x, a - 1), ?_⟩⟩, hb, ?_⟩
      · simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff] at hp ⊢
        omega
      · simp [coneUp]
    · have hb' : M + step ≤ n ∧ n < N := hb
      have h1 := hℓ (Or.inr ⟨(n, x), ⟨⟨by omega, by omega⟩, Set.mem_univ _⟩, rfl⟩)
      simp only [dB, shiftGrading, infinityGrading, Sum.elim_inr] at h1 hdeg
      refine ⟨Sum.inr (n, ⟨(x, a - 1), ?_⟩), hb, ?_⟩
      · simp only [regionBasis, bRegion, Set.mem_ofPred_eq] at hp ⊢
        omega
      · simp [coneUp]
  obtain ⟨b₀, hb₀, rfl⟩ := key
  refine hne (Eq.trans ?_ (DFunLike.congr_fun hUv ⟨b₀, hb₀⟩))
  suffices h : ∀ w : ConeBasis C s →₀ ZMod 2, coneU C s w b₀ = w (coneUp b₀) by
    exact (mapDomain_apply Subtype.val_injective v ⟨coneUp b₀, hb⟩).symm.trans
      (h (mapDomain Subtype.val v)).symm
  intro w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hf, hg]
  | single y c =>
    rw [← smul_single_one y c, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    congr 1
    rcases y with ⟨n, ⟨⟨x, a⟩, hp⟩⟩ | ⟨n, ⟨⟨x, a⟩, hp⟩⟩ <;>
      rcases b₀ with ⟨k, ⟨⟨y, i⟩, hq⟩⟩ | ⟨k, ⟨⟨y, i⟩, hq⟩⟩ <;>
      simp only [coneU, linearCombination_single, one_smul, Sum.elim_inl, Sum.elim_inr, coneUp]
    · by_cases hnk : n = k
      · subst hnk
        refine (mapDomain_apply (f := fun q => (Sum.inl ⟨n, q⟩ : ConeBasis C s))
          (Sum.inl_injective.comp sigma_mk_injective) _ _).trans ?_
        rw [projection_apply_single]
        simp [infinityShift, single_apply, Prod.mk.injEq, sub_eq_iff_eq_add]
      · rw [coneInclA, lmapDomain_apply, mapDomain_of_notMem_range _ _ (by
          rintro ⟨q, hq⟩
          exact hnk (congrArg Sigma.fst (Sum.inl_injective hq))),
          single_eq_of_ne fun h => hnk (congrArg Sigma.fst (Sum.inl_injective h)).symm]
    · rw [coneInclA, lmapDomain_apply, mapDomain_of_notMem_range _ _ (by
        rintro ⟨q, hq⟩; exact Sum.inl_ne_inr hq), single_eq_of_ne Sum.inr_ne_inl]
    · rw [coneInclB, lmapDomain_apply, mapDomain_of_notMem_range _ _ (by
        rintro ⟨q, hq⟩; exact Sum.inr_ne_inl hq), single_eq_of_ne Sum.inl_ne_inr]
    · by_cases hnk : n = k
      · subst hnk
        refine (mapDomain_apply (f := fun q => (Sum.inr (n, q) : ConeBasis C s))
          (Sum.inr_injective.comp (Prod.mk_right_injective n)) _ _).trans ?_
        rw [projection_apply_single]
        simp [infinityShift, single_apply, Prod.mk.injEq, sub_eq_iff_eq_add]
      · rw [coneInclB, lmapDomain_apply, mapDomain_of_notMem_range _ _ (by
          rintro ⟨q, hq⟩
          exact hnk (congrArg Prod.fst (Sum.inr_injective hq))),
          single_eq_of_ne fun h => hnk (congrArg Prod.fst (Sum.inr_injective h)).symm]

/-- **The homology of a cone has the type of `HF⁺`** when its labels are large far above and small
far below. -/
theorem isPlusType_cone (hsh : ∀ n, sh (n + step) = sh n + 2 * s n) (h₁ : M + step ≤ N)
    (hMN : M ≤ N) (hup : ∀ n, N ≤ n → (∀ x, C.alexander x ≤ s n) ∧ 1 ≤ s n)
    (hdown : ∀ n, n < M → (∀ x, s n ≤ C.alexander x) ∧ s n ≤ -1) :
    IsPlusType (homologyPiece (coneU C s) (coneDifferential C hC s step) (shiftGrading C s sh)) := by
  obtain ⟨PW, ⟨φ, hφ⟩, -⟩ := hasPlusWindow_cone hC hsh h₁ hMN hup hdown
  exact (isPlusType_window hC PW).of_equiv (isPlusComplex_cone hC hsh).isInternal
    (hasRelativelyGradedEquiv_symm ⟨φ, 0, by simpa only [add_zero] using hφ⟩)

end KnotFloer.SurgeryFormula
