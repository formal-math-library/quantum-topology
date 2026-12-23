/-
A filtered cube over the top algebras of a strand code as an edge system.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CubeEdges
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.EdgeRank
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FilteredPage

/-!
# A filtered cube over the top algebras

Let a square zero matrix lie over the states of a strand code and never lower a state.  Suppose
that the homology over every state is cyclic, with the preimage of the top ideal as annihilator
where the meetings are on different circles and zero elsewhere, and that above all states of the
earlier crossings a null homotopy multiplies by a preimage of the sum of the two segments of a
crossing up to a nonzero factor.  Then the values of the edges are an edge system, and the
homology of the matrix has at most the top dimension of the code.

## Main results

* `FloerLinks.GrigsbyNi.Cube.exists_isEdgeSystem`.
* `FloerLinks.GrigsbyNi.Cube.finrank_homology_le_topDim`.
-/

open Finset Function Matrix MvPolynomial Module
open FloerLinks.GrigsbyNi.Seam FloerLinks.GrigsbyNi.Seam.StrandCode

namespace FloerLinks.GrigsbyNi.Cube

section Blocks

variable {R σ : Type*} [CommRing R] [Fintype σ] {L : ℕ} {vertex : σ → Fin L → Bool}
  {M : Matrix σ σ R}

/-- The number of ones of the state of an index. -/
def onesCount (vertex : σ → Fin L → Bool) (x : σ) : ℕ :=
  (univ.filter fun c => vertex x c = true).card

/-- The components over one state. -/
noncomputable def atState (vertex : σ → Fin L → Bool) (s : Fin L → Bool) :
    (σ → R) →ₗ[R] ({x // vertex x = s} → R) :=
  LinearMap.funLeft R R Subtype.val

/-- The components over a state of the image under a level. -/
theorem atState_vecMul_levelPart (v : σ → R) (t : Fin L → Bool) (r : ℕ) :
    atState vertex t (v ᵥ* levelPart (onesCount vertex) r M) = ∑ s : Fin L → Bool,
      if (univ.filter fun c => t c = true).card = (univ.filter fun c => s c = true).card + r
        then atState vertex s v ᵥ* block vertex M s t else 0 := by
  funext y
  show ∑ x, v x * levelPart (onesCount vertex) r M x y.1 = _
  rw [← Fintype.sum_fiberwise vertex, Finset.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · refine sum_congr rfl fun x _ => ?_
    rw [levelPart_apply, onesCount, onesCount, x.2, y.2, if_pos h]
    rfl
  · refine sum_eq_zero fun x _ => ?_
    rw [levelPart_apply, onesCount, onesCount, x.2, y.2, if_neg h, mul_zero]

variable (hM : ∀ x y, M x y ≠ 0 → vertex x ≤ vertex y)
include hM

omit [Fintype σ] in
/-- Between states that are not comparable the block is zero. -/
theorem block_eq_zero {s t : Fin L → Bool} (h : ¬ s ≤ t) : block vertex M s t = 0 :=
  Matrix.ext fun x y => by_contra fun hne => h (x.2 ▸ y.2 ▸ hM x.1 y.1 hne)

omit [Fintype σ] in
/-- The matrix does not lower the number of ones. -/
theorem onesCount_le {x y : σ} (h : M x y ≠ 0) : onesCount vertex x ≤ onesCount vertex y :=
  card_le_card fun c hc =>
    mem_filter.2 ⟨mem_univ c, hM x y h c (mem_filter.1 hc).2⟩

/-- The part of level zero at a state is its differential. -/
theorem atState_vecMul_levelPart_zero (v : σ → R) (t : Fin L → Bool) :
    atState vertex t (v ᵥ* levelPart (onesCount vertex) 0 M) =
      atState vertex t v ᵥ* block vertex M t t := by
  rw [atState_vecMul_levelPart, Fintype.sum_eq_single t fun s hs => ?_, if_pos (Nat.add_zero _).symm]
  split_ifs with h
  · rw [block_eq_zero hM fun hle => hs ?_, Matrix.vecMul_zero]
    have hsub : (univ.filter fun c => s c = true) ⊆ univ.filter fun c => t c = true := fun c hc =>
      mem_filter.2 ⟨mem_univ c, hle c (mem_filter.1 hc).2⟩
    have heq := eq_of_subset_of_card_le hsub (by rw [h]; omega)
    exact funext fun c => Bool.eq_iff_iff.2 (by simpa using Finset.ext_iff.1 heq c)
  · rfl

/-- The part of level one at a state comes along the edges. -/
theorem atState_vecMul_levelPart_one (v : σ → R) (t : Fin L → Bool) :
    atState vertex t (v ᵥ* levelPart (onesCount vertex) 1 M) =
      ∑ c ∈ univ.filter (fun c => t c = true),
        atState vertex (update t c false) v ᵥ* block vertex M (update t c false) t := by
  rw [atState_vecMul_levelPart]
  have hone : ∀ c, t c = true → (univ.filter fun d => t d = true) =
      insert c (univ.filter fun d => update t c false d = true) := fun c hc => by
    ext d
    rcases eq_or_ne d c with rfl | hd <;> simp [*]
  refine (sum_subset (subset_univ
    ((univ.filter fun c => t c = true).image fun c => update t c false))
      fun s _ hs => ?_).symm.trans ?_
  · split_ifs with h
    · rw [block_eq_zero hM fun hle => hs ?_, Matrix.vecMul_zero]
      have hsub : (univ.filter fun c => s c = true) ⊆ univ.filter fun c => t c = true := fun c hc =>
        mem_filter.2 ⟨mem_univ c, hle c (mem_filter.1 hc).2⟩
      obtain ⟨c, hc⟩ := card_eq_one.1 (show ((univ.filter fun c => t c = true) \
        univ.filter fun c => s c = true).card = 1 by rw [card_sdiff_of_subset hsub]; omega)
      have hmem : ∀ j, (t j = true ∧ s j = false) ↔ j = c := fun j => by
        simpa using Finset.ext_iff.1 hc j
      obtain ⟨htc, hsc⟩ := (hmem c).2 rfl
      refine mem_image.2 ⟨c, by simp [htc], funext fun j => ?_⟩
      rcases eq_or_ne j c with rfl | hj
      · rw [update_self, hsc]
      · rw [update_of_ne hj]
        cases hsj : s j with
        | true => exact Bool.eq_true_of_true_le (hsj ▸ hle j)
        | false => exact Bool.eq_false_iff.2 fun htj => hj ((hmem j).1 ⟨htj, hsj⟩)
    · rfl
  · rw [sum_image fun c hc c' hc' h => ?_]
    · refine sum_congr rfl fun c hc => if_pos ?_
      rw [hone c (mem_filter.1 hc).2, card_insert_of_notMem (by simp)]
    · by_contra hne
      have h' := congrFun h c
      simp only [update_self, update_of_ne hne] at h'
      simp [← h'] at hc

end Blocks

section System

variable {K : Type*} [Field K] {R σ : Type*} [CommRing R] [Algebra K R] [Fintype σ]
  {n L : ℕ} {S : StrandCode n L} (φ : R →ₐ[K] MvPolynomial (Node n L) K)
  {vertex : σ → Fin L → Bool} {M : Matrix σ σ R}

open scoped Classical in
/-- The polynomials whose reading over a state vanishes. -/
noncomputable def topAnnihilator (S : StrandCode n L) (φ : R →ₐ[K] MvPolynomial (Node n L) K)
    (s : Fin L → Bool) : Ideal R :=
  if S.IsTopState s then (S.topIdeal K s).comap φ else ⊤

variable {φ} (hS : S.IsBounded)
include hS

/-- Membership in the annihilator is the vanishing of the reading. -/
theorem mem_topAnnihilator_iff {s : Fin L → Bool} {r : R} :
    r ∈ topAnnihilator S φ s ↔ S.topPoly K s (φ r) = 0 := by
  unfold topAnnihilator
  split_ifs with hs
  · rw [Ideal.mem_comap, ← Submodule.restrictScalars_mem K, ← ker_topPoly hS hs,
      LinearMap.mem_ker]
  · simp [topPoly_eq_zero hS hs]

omit hS in
/-- Over a state with the meetings apart it is the preimage of the top ideal. -/
theorem mem_topAnnihilator {s : Fin L → Bool} (hs : S.IsTopState s) {r : R} :
    r ∈ topAnnihilator S φ s ↔ φ r ∈ S.topIdeal K s := by
  rw [topAnnihilator, if_pos hs, Ideal.mem_comap]

/-- A linear reading of the cycles over a state. -/
theorem exists_stateReading {s : Fin L → Bool} {z : {x // vertex x = s} → R}
    (hc : LinearMap.IsCyclicHomology (block vertex M s s).vecMulLinear ⊥
      (topAnnihilator S φ s) z) :
    ∃ Ψ : ({x // vertex x = s} → R) →ₗ[K] (S.TopGen → K),
      ∀ r b, Ψ (r • z + b ᵥ* block vertex M s s) = S.topPoly K s (φ r) := by
  let Λ : R × ({x // vertex x = s} → R) →ₗ[K] ({x // vertex x = s} → R) :=
    ((LinearMap.toSpanSingleton R _ z).coprod
      (block vertex M s s).vecMulLinear).restrictScalars K
  let g : R × ({x // vertex x = s} → R) →ₗ[K] (S.TopGen → K) :=
    S.topPoly K s ∘ₗ φ.toLinearMap ∘ₗ LinearMap.fst K R _
  have hker : ∀ p, Λ p = 0 → g p = 0 := by
    rintro ⟨r, b⟩ (h : r • z + b ᵥ* block vertex M s s = 0)
    refine (mem_topAnnihilator_iff hS).1 ((hc.smul_mem_iff r).1 (Submodule.mem_sup_left ⟨-b, ?_⟩))
    rw [Matrix.vecMulLinear_apply, neg_vecMul, eq_neg_of_add_eq_zero_left h]
  obtain ⟨sec, hsec⟩ := Λ.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 Λ.surjective_rangeRestrict)
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend (g ∘ₗ sec)
  refine ⟨Ψ, fun r b => ?_⟩
  have h1 := LinearMap.congr_fun hΨ ⟨Λ (r, b), ⟨(r, b), rfl⟩⟩
  have h2 := hker (sec ⟨Λ (r, b), ⟨(r, b), rfl⟩⟩ - (r, b)) (by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hsec ⟨Λ (r, b), ⟨(r, b), rfl⟩⟩))
  rw [map_sub, sub_eq_zero] at h2
  exact h1.trans h2

variable (hM : ∀ x y, M x y ≠ 0 → vertex x ≤ vertex y) (hMM : M * M = 0)
  (hφ : Surjective φ)
  (z : ∀ s, {x // vertex x = s} → R)
  (hc : ∀ s, LinearMap.IsCyclicHomology (block vertex M s s).vecMulLinear ⊥
    (topAnnihilator S φ s) (z s))
  (hms : ∀ s c, s c = false → S.IsMergeOrSplit s c)
  (hlast : ∀ s c, S.IsTopState s → s c = !S.oriented c →
    (∀ j, c < j → s j = S.oriented j) → S.IsTopState (update s c (S.oriented c)))
  (ρ : Fin L → R) (κ : Fin L → K) (hκ : ∀ c, κ c ≠ 0)
  (hρ : ∀ s c, S.IsTopState s → φ (ρ c) - C (κ c) * S.segSum K c ∈ S.topIdeal K s)
  (hH : ∀ j, ∃ H : Matrix σ σ R,
    (∀ x y, H x y ≠ 0 → (∀ i, j < i → vertex x i = S.oriented i) ∧
      (∀ i, j < i → vertex y i = S.oriented i) ∧ ∀ i, i ≠ j → vertex x i ≤ vertex y i) ∧
    ∀ x y, (∀ i, j < i → vertex x i = S.oriented i) →
      (∀ i, j < i → vertex y i = S.oriented i) →
      (M * H + H * M) x y = @ite R (x = y) (Classical.propDecidable _) (ρ j) 0)

omit hS in
include hM hMM hφ hc hms hlast hκ hρ hH in
/-- **The values of the edges form an edge system.** -/
theorem exists_isEdgeSystem :
    ∃ (u : (Fin L → Bool) → Fin L → R)
      (z' : (Fin L → Bool) → Fin L → MvPolynomial (Node n L) K),
      (∀ s c, s c = false → HasValue vertex M z s (update s c true)
        (block vertex M s (update s c true)) (u s c)) ∧
      S.IsEdgeSystem (fun s c => φ (u s c)) z' κ := by
  classical
  have hu : ∀ s c, ∃ a, s c = false → HasValue vertex M z s (update s c true)
      (block vertex M s (update s c true)) a := fun s c =>
    if h : s c = false then (exists_hasValue hc (edge_anticomm hM hMM s c h)).imp fun _ ha _ => ha
    else ⟨0, fun h' => absurd h' h⟩
  choose u hu using hu
  have hback : ∀ j, ∃ u' : (Fin L → Bool) → R, ∀ t, t j = true →
      (∀ i, j < i → t i = S.oriented i) →
      (∀ r ∈ topAnnihilator S φ t, r * u' t ∈ topAnnihilator S φ (update t j false)) ∧
      u (update t j false) j * u' t - ρ j ∈ topAnnihilator S φ (update t j false) ∧
      u' t * u (update t j false) j - ρ j ∈ topAnnihilator S φ t ∧
      ∀ d, d < j → t d = false → u t d * u' (update t d true) + u' t * u (update t j false) d ∈
        topAnnihilator S φ (update (update t j false) d true) := fun j => by
    refine exists_backValue hc hM hMM j S.oriented (ρ j) ?_ u hu
    obtain ⟨H, hH1, hH2⟩ := hH j
    exact ⟨H, hH1, fun x y hx hy => (hH2 x y hx hy).trans (by congr)⟩
  choose u' hu' using hback
  refine ⟨u, fun t c => φ (u' c t), hu,
    { mergeOrSplit := fun s c hsc _ _ => hms s c hsc
      map_mem := fun s c hsc hs ht f hf => ?_
      back_mem := fun s c hsc hup hs ht f hf => ?_
      composite := fun s c hsc hup hs ht => ?_
      scalar_ne_zero := hκ
      square := fun s c d hdc hsc hsd hup hs ht ht' he => ?_
      mixed := fun s c d hdc hsc hsd hup hs ht ht' he => ?_
      last_turned := hlast }⟩
  · obtain ⟨r, rfl⟩ := hφ f
    rw [← map_mul, ← mem_topAnnihilator ht]
    exact (hu s c hsc).annihilator_mem hc (edge_anticomm hM hMM s c hsc)
      ((mem_topAnnihilator hs).2 hf)
  all_goals
    have hts : update (update s c true) c false = s := by
      rw [update_idem, ← hsc, update_eq_self]
    have hupt : ∀ i, c < i → update s c true i = S.oriented i := fun i hi => by
      rw [update_of_ne hi.ne', hup i hi]
    obtain ⟨h1, h2, h3, h4⟩ := hu' c (update s c true) (update_self ..) hupt
    rw [hts] at h1 h2 h3 h4
  · obtain ⟨r, rfl⟩ := hφ f
    rw [← map_mul, ← mem_topAnnihilator hs]
    exact h1 r ((mem_topAnnihilator ht).2 hf)
  · have e : ∀ a : R, φ a - C (κ c) * S.segSum K c =
        φ (a - ρ c) + (φ (ρ c) - C (κ c) * S.segSum K c) := fun a => by
      rw [map_sub]; abel
    rw [← map_mul, e]
    refine ⟨add_mem ((mem_topAnnihilator hs).1 h2) (hρ s c hs),
      add_mem ((mem_topAnnihilator ht).1 ?_) (hρ _ c ht)⟩
    rwa [mul_comm]
  · rw [← map_mul, ← map_mul, ← map_add, ← mem_topAnnihilator he]
    have hcomm : update (update s d true) c true = update (update s c true) d true :=
      update_comm hdc.ne _ _ _
    refine mul_add_mul_mem hc hM hMM s c d hdc.ne' hsc hsd (hu s c hsc)
      (hu _ d (by rw [update_of_ne hdc.ne, hsd])) (hu s d hsd) ?_
    have := hu (update s d true) c (by rw [update_of_ne hdc.ne', hsc])
    rwa [hcomm] at this
  · rw [← map_mul, ← map_mul, ← map_add, ← mem_topAnnihilator ht']
    exact h4 d hdc (by rw [update_of_ne hdc.ne, hsd])

include hM hMM hφ hc hms hlast hκ hρ hH in
/-- **The homology of the matrix has at most the top dimension.** -/
theorem finrank_homology_le_topDim :
    FiniteDimensional K (↥(LinearMap.ker (M.vecMulLinear.restrictScalars K)) ⧸
        (LinearMap.range (M.vecMulLinear.restrictScalars K)).comap
          (LinearMap.ker (M.vecMulLinear.restrictScalars K)).subtype) ∧
      finrank K (↥(LinearMap.ker (M.vecMulLinear.restrictScalars K)) ⧸
        (LinearMap.range (M.vecMulLinear.restrictScalars K)).comap
          (LinearMap.ker (M.vecMulLinear.restrictScalars K)).subtype) ≤ S.topDim K := by
  classical
  obtain ⟨u, z', hu, hsys⟩ := exists_isEdgeSystem hM hMM hφ z hc hms hlast ρ κ hκ hρ hH
  obtain ⟨d, hd⟩ := hsys.exists_differential hS
  choose Ψ hΨ using fun s => exists_stateReading hS (hc s)
  let Φ : (σ → R) →ₗ[K] (S.TopGen → K) :=
    ∑ s, Ψ s ∘ₗ (atState vertex s).restrictScalars K
  have hΦ : ∀ v, Φ v = ∑ s, Ψ s (atState vertex s v) := fun v => LinearMap.sum_apply ..
  -- the coefficient of a cycle over each state
  have hcyc : ∀ v : σ → R, v ᵥ* levelPart (onesCount vertex) 0 M = 0 → ∀ s, ∃ r b,
      atState vertex s v = r • z s + b ᵥ* block vertex M s s := fun v hv s => by
    have h0 : atState vertex s v ᵥ* block vertex M s s = 0 := by
      rw [← atState_vecMul_levelPart_zero hM, hv, map_zero]
    obtain ⟨r, hr⟩ := (hc s).exists_smul (atState vertex s v) (by simpa using h0)
    rw [sup_bot_eq] at hr
    obtain ⟨b, hb⟩ := hr
    exact ⟨r, b, by rw [← Matrix.vecMulLinear_apply, hb]; abel⟩
  have hglue : ∀ v : ∀ s, {x // vertex x = s} → R,
      ∃ a : σ → R, ∀ s, atState vertex s a = v s := fun v =>
    ⟨fun x => v (vertex x) ⟨x, rfl⟩, fun s => funext fun ⟨x, hx⟩ => by subst hx; rfl⟩
  have hext : ∀ v v' : σ → R, (∀ s, atState vertex s v = atState vertex s v') → v = v' :=
    fun v v' h => funext fun x => congrFun (h (vertex x)) ⟨x, rfl⟩
  let H := ↥(LinearMap.ker (M.vecMulLinear.restrictScalars K)) ⧸
    (LinearMap.range (M.vecMulLinear.restrictScalars K)).comap
      (LinearMap.ker (M.vecMulLinear.restrictScalars K)).subtype
  suffices hpage : FiniteDimensional K H ∧
      finrank K H + 2 * finrank K (LinearMap.range d) ≤ finrank K (S.TopGen → K) by
    refine ⟨hpage.1, show finrank K H ≤ _ from ?_⟩
    have hrank := hsys.rank_topMatrix_le hS d hd
    have hle := hpage.2
    rw [finrank_fintype_fun_eq_card] at hle
    unfold StrandCode.topDim
    omega
  refine finrank_homology_add_le_firstPage (η := onesCount vertex)
    (fun x y h => onesCount_le hM h) hMM Φ d (fun e => ?_) (fun v hv => ?_) (fun v hv => ?_)
  · have hr : ∀ s, ∃ r, S.topPoly K s (φ r) = fun x => if x.1.1 = s then e x else 0 := fun s => by
      have : (fun x => if x.1.1 = s then e x else 0) ∈
          (LinearMap.range (S.topPoly K s) : Set (S.TopGen → K)) := by
        rw [range_topPoly]
        exact fun x hx => if_neg hx
      obtain ⟨f, hf⟩ := this
      obtain ⟨r, rfl⟩ := hφ f
      exact ⟨r, hf⟩
    choose r hr using hr
    obtain ⟨v, hv⟩ := hglue fun s => r s • z s
    refine ⟨v, hext _ _ fun s => ?_, ?_⟩
    · rw [atState_vecMul_levelPart_zero hM, hv, map_zero, smul_vecMul, vecMul_gen hc, smul_zero]
    · rw [hΦ]
      funext x
      rw [Finset.sum_apply]
      have hs : ∀ s, Ψ s (atState vertex s v) x = if x.1.1 = s then e x else 0 := fun s => by
        rw [hv, show r s • z s = r s • z s + 0 ᵥ* block vertex M s s by
          rw [zero_vecMul, add_zero], hΨ, hr]
      simp [hs]
  · choose r b hrb using hcyc v hv
    have hval : ∀ s, Ψ s (atState vertex s v) = S.topPoly K s (φ (r s)) := fun s => by
      rw [hrb, hΨ]
    constructor
    · intro h0
      have hmem : ∀ s, r s ∈ topAnnihilator S φ s := fun s => (mem_topAnnihilator_iff hS).2 <|
        funext fun x => by
          by_cases hx : x.1.1 = s
          · have := congrFun h0 x
            rw [hΦ, Finset.sum_apply, Fintype.sum_eq_single s fun t ht => ?_, hval] at this
            · exact this
            · rw [hval]
              exact topPoly_eq_zero_of_ne (hx ▸ ht.symm) _
          · exact topPoly_eq_zero_of_ne hx _
      choose b' hb' using fun s => (smul_mem_range_iff hc s (r s)).2 (hmem s)
      obtain ⟨a, ha⟩ := hglue fun s => b' s + b s
      refine ⟨a, hext _ _ fun s => ?_⟩
      rw [atState_vecMul_levelPart_zero hM, ha, add_vecMul, hrb s, ← Matrix.vecMulLinear_apply,
        hb']
    · rintro ⟨a, rfl⟩
      rw [hΦ]
      refine sum_eq_zero fun s _ => ?_
      rw [atState_vecMul_levelPart_zero hM, show atState vertex s a ᵥ* block vertex M s s =
        (0 : R) • z s + atState vertex s a ᵥ* block vertex M s s by rw [zero_smul, zero_add], hΨ,
        map_zero, map_zero]
  · choose r b hrb using hcyc v hv
    have hedge : ∀ s c, s c = false →
        Ψ (update s c true) (atState vertex s v ᵥ* block vertex M s (update s c true)) =
          S.topPoly K (update s c true) (φ (r s) * φ (u s c)) := fun s c hsc => by
      obtain ⟨a, ha⟩ := hu s c hsc
      rw [Matrix.vecMulLinear_apply] at ha
      have hanti := eq_neg_of_add_eq_zero_left (edge_anticomm hM hMM s c hsc)
      have : atState vertex s v ᵥ* block vertex M s (update s c true) =
          (r s * u s c) • z (update s c true) + (r s • a - b s ᵥ* block vertex M s (update s c true))
            ᵥ* block vertex M (update s c true) (update s c true) := by
        rw [hrb, add_vecMul, smul_vecMul, vecMul_vecMul, hanti, vecMul_neg, ← vecMul_vecMul,
          sub_vecMul, smul_vecMul, ha, smul_sub, mul_smul]
        abel
      rw [this, hΨ, map_mul]
    rw [hΦ, hΦ, map_sum]
    simp only [atState_vecMul_levelPart_one hM, map_sum]
    rw [Finset.sum_comm' (t' := univ) (s' := fun c => univ.filter fun t : Fin L → Bool => t c = true)
      (by simp)]
    have hre : ∀ c, ∑ t ∈ univ.filter (fun t : Fin L → Bool => t c = true),
        Ψ t (atState vertex (update t c false) v ᵥ* block vertex M (update t c false) t) =
        ∑ s ∈ univ.filter (fun s : Fin L → Bool => s c = false),
          S.topPoly K (update s c true) (φ (r s) * φ (u s c)) := fun c => by
      refine sum_nbij' (fun t => update t c false) (fun s => update s c true) ?_ ?_ ?_ ?_ ?_
      · intro t _; simp
      · intro s _; simp
      · intro t ht
        simp [← (show t c = true by simpa using ht)]
      · intro s hs
        simp [← (show s c = false by simpa using hs)]
      · intro t ht
        rw [mem_filter] at ht
        have he : update (update t c false) c true = t := by simp [← ht.2]
        have := hedge (update t c false) c (update_self ..)
        rw [he] at this ⊢
        exact this
    simp only [hre]
    rw [Finset.sum_comm' (t' := univ) (s' := fun s : Fin L → Bool => univ.filter fun c => s c = false)
      (by simp)]
    refine sum_congr rfl fun s _ => ?_
    rw [hrb, hΨ]
    by_cases hs : S.IsTopState s
    · rw [hd s hs, IsEdgeSystem.edgeImage]
      refine (sum_subset (fun c hc' => ?_) fun c hc' hn => ?_).symm
      · exact mem_filter.2 ⟨mem_univ c, (mem_filter.1 hc').2.1⟩
      · exact topPoly_eq_zero hS (fun ht => hn (mem_filter.2
          ⟨mem_univ c, (mem_filter.1 hc').2, ht⟩)) _
    · rw [topPoly_eq_zero hS hs, map_zero]
      refine sum_eq_zero fun c hc' => ?_
      rw [← map_mul, ← mem_topAnnihilator_iff hS]
      refine (hu s c (mem_filter.1 hc').2).annihilator_mem hc
        (edge_anticomm hM hMM s c (mem_filter.1 hc').2) ?_
      rw [topAnnihilator, if_neg hs]
      trivial

end System

end FloerLinks.GrigsbyNi.Cube
