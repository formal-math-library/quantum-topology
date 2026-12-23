import Canon.Lemmas.FreeFermion.LocalizerClass

/-!
# The localizer homomorphism

The stable value of the spectral localizer is a homomorphism from the phases of `X × S¹` relative
to `Y × S¹` to the phases of `X` relative to `Y` for the data with one generator more.
-/

namespace FreeFermion

open Matrix Finset Filter Topology
open scoped unitInterval Kronecker

variable {G : Symm} {X : Type} [TopologicalSpace X] [CompactSpace X] {τ : G.ι → C(X, X)}
  {e : G.ι → ℤˣ} {Y : Set X} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Two degrees and scales which are large give the same class. -/
lemma exists_locVal_const (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) :
    ∃ N₀ : ℕ, ∀ K : ℕ, ∃ μ₀ > (0 : ℝ), ∀ N ≥ N₀, ∀ N' ≥ N₀, N ≤ K → N' ≤ K → ∀ μ ≥ μ₀, ∀ μ' ≥ μ₀, ∀ M : ℕ,
      μ + K ≤ M → μ' + K ≤ M → Ready d N μ M ∧ locVal d N μ M = locVal d N' μ' M := by
  obtain ⟨m, hm, C, hC, N₁, h₁⟩ := exists_uniform_gap d.ham
  obtain ⟨m', hm', C', hC', N₂, h₂⟩ := exists_uniform_gap d.ham₀
  refine ⟨max N₁ N₂, fun K => ?_⟩
  obtain ⟨μ₁, hμ₁⟩ := eventually_atTop.1 ((eventually_isUnit n K hm hC).and
    ((eventually_isUnit n K hm' hC').and (eventually_gt_atTop (0 : ℝ))))
  refine ⟨max μ₁ 1, lt_max_of_lt_right one_pos, fun N hN N' hN' hK hK' μ hμ μ' hμ' M hM hM' => ?_⟩
  have hN₁ : N₁ ≤ N ∧ N₁ ≤ N' := ⟨le_of_max_le_left hN, le_of_max_le_left hN'⟩
  have hN₂ : N₂ ≤ N ∧ N₂ ≤ N' := ⟨le_of_max_le_right hN, le_of_max_le_right hN'⟩
  set μt : X × I → ℝ := fun p => (1 - p.2) * μ + p.2 * μ'
  have hμt : ∀ p, μ₁ ≤ μt p ∧ 0 < μt p ∧ μt p + K ≤ M := fun p => by
    have ht := p.2.2
    have a1 := le_of_max_le_left hμ; have a2 := le_of_max_le_left hμ'
    have b1 := le_of_max_le_right hμ; have b2 := le_of_max_le_right hμ'
    refine ⟨?_, ?_, ?_⟩ <;> simp only [μt] <;> nlinarith [ht.1, ht.2]
  set w : X × I → Site M → Site M → ℝ := fun p => stdWeight (μt p)
  set δ : X × I → Site M → ℝ := fun p => prof (μt p)
  have hμc : Continuous μt := by simp only [μt]; fun_prop
  have hprof : ∀ i : Site M, Continuous fun p => prof (μt p) i := fun i =>
    continuous_const.div hμc fun p => (hμt p).2.1.ne'
  have hs : IsShape (cylinderAct τ) w δ :=
    ⟨fun i l => (Real.continuous_sqrt.comp (continuous_cut.comp (hprof i))).mul
      (Real.continuous_sqrt.comp (continuous_cut.comp (hprof l))), hprof,
      fun p => isWeight_stdWeight _, fun p => prof_siteAct _, fun _ _ => rfl, fun _ _ => rfl⟩
  let seg : (X × Circle → Matrix n n ℂ) → ℤ → X × I → Matrix n n ℂ := fun F k p =>
    ((1 - p.2 : ℝ) : ℂ) • coef N F k p.1 + ((p.2 : ℝ) : ℂ) • coef N' F k p.1
  have hseg : ∀ {F}, IsHam d.rep (loopAct τ e) F →
      IsCoef d.rep (cylinderAct τ) e K (seg F) := by
    intro F hF
    have c₁ := (isCoef_coef hF N).mono hK
    have c₂ := (isCoef_coef hF N').mono hK'
    refine ⟨fun k => ?_, fun k p hk => by simp [seg, c₁.band k p.1 hk, c₂.band k p.1 hk],
      fun k p => by simp [seg, c₁.herm, c₂.herm], fun i k p => ?_⟩
    · exact ((Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_snd))).smul
          ((c₁.continuous k).comp continuous_fst)).add
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).smul
          ((c₂.continuous k).comp continuous_fst))
    · have ha := c₁.equiv i k p.1
      have hb := c₂.equiv i k p.1
      simp only [EquivAt, seg, cylinderAct] at ha hb ⊢
      rw [cj_add, cj_real_smul, cj_real_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ha,
        hb]
      simp only [ContinuousMap.prodMap_apply, Prod.map_fst, Prod.map_snd, ContinuousMap.id_apply,
        Matrix.add_mul, Matrix.smul_mul]
      module
  have hu : ∀ p, IsUnit (localizer (seg d.H) w δ p) := fun p =>
    (hμ₁ _ (hμt p).1).1 M (hμt p).2.2 (hseg d.ham) p
      (h₁ N hN₁.1 N' hN₁.2 K hK hK' p.1 p.2).1 (h₁ N hN₁.1 N' hN₁.2 K hK hK' p.1 p.2).2
  have hu₀ : ∀ p, IsUnit (localizer (seg d.H₀) w δ p) := fun p =>
    (hμ₁ _ (hμt p).1).2.1 M (hμt p).2.2 (hseg d.ham₀) p
      (h₂ N hN₂.1 N' hN₂.2 K hK hK' p.1 p.2).1 (h₂ N hN₂.1 N' hN₂.2 K hK hK' p.1 p.2).2
  have h0 : ∀ F x, localizer (seg F) w δ (x, (0 : I)) =
      localizer (coef N F) (fun _ => stdWeight (M := M) μ) (fun _ => prof μ) x := fun F x => by
    have hz : μt (x, (0 : I)) = μ := by simp [μt]
    ext p q; rcases p with p | p <;> rcases q with q | q <;>
      simp [localizer, w, δ, hz, seg, locMat]
  have h1 : ∀ F x, localizer (seg F) w δ (x, (1 : I)) =
      localizer (coef N' F) (fun _ => stdWeight (M := M) μ') (fun _ => prof μ') x := fun F x => by
    have hz : μt (x, (1 : I)) = μ' := by simp [μt]
    ext p q; rcases p with p | p <;> rcases q with q | q <;>
      simp [localizer, w, δ, hz, seg, locMat]
  have r0 : Ready d N μ M :=
    ⟨fun x => h0 d.H x ▸ hu (x, 0), fun x => h0 d.H₀ x ▸ hu₀ (x, 0)⟩
  have r1 : Ready d N' μ' M :=
    ⟨fun x => h1 d.H x ▸ hu (x, 1), fun x => h1 d.H₀ x ▸ hu₀ (x, 1)⟩
  refine ⟨r0, ?_⟩
  rw [locVal_eq r0, locVal_eq r1]
  exact cls_localizer_homotopy d.rep (hseg d.ham) (hseg d.ham₀)
    (fun k p hp => by
      simp only [seg]
      rw [coef_congr N k fun z => d.eqOn (x := (p.1, z)) ⟨hp.1, trivial⟩,
        coef_congr N' k fun z => d.eqOn (x := (p.1, z)) ⟨hp.1, trivial⟩]) hs hu hu₀ _ _ rfl rfl
    (fun x => (h0 d.H x).symm) (fun x => (h0 d.H₀ x).symm) (fun x => (h1 d.H x).symm)
    (fun x => (h1 d.H₀ x).symm)

/-- The value of the localizer is eventually constant. -/
lemma exists_stable (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) :
    ∃ v, ∀ᶠ N : ℕ in atTop, ∀ᶠ μ : ℝ in atTop, ∀ M : ℕ, μ + N ≤ M →
      Ready d N μ M ∧ locVal d N μ M = v := by
  obtain ⟨N₀, h⟩ := exists_locVal_const d
  obtain ⟨μ₁, hμ₁, h₁⟩ := h N₀
  refine ⟨locVal d N₀ μ₁ (⌈μ₁⌉₊ + N₀), eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩⟩
  obtain ⟨μ₂, hμ₂, h₂⟩ := h N
  filter_upwards [eventually_ge_atTop (max μ₁ μ₂)] with μ hμ M hM
  have hμ' := max_le_iff.1 hμ
  have hNr : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  set M₁ := ⌈μ₁⌉₊ + N₀
  have hM₁ : μ₁ + N₀ ≤ (M₁ : ℝ) := by simp [M₁, Nat.le_ceil]
  set M' := max M M₁
  have hMr : (M : ℝ) ≤ M' := by exact_mod_cast le_max_left M M₁
  have hM₁r : (M₁ : ℝ) ≤ M' := by exact_mod_cast le_max_right M M₁
  obtain ⟨r, -⟩ := h₂ N hN N hN le_rfl le_rfl μ hμ'.2 μ hμ'.2 M hM hM
  refine ⟨r, ?_⟩
  obtain ⟨r', e₁⟩ := h₂ N hN N₀ le_rfl le_rfl hN μ hμ'.2 μ hμ'.2 M' (by linarith) (by linarith)
  obtain ⟨-, e₂⟩ :=
    h₁ N₀ le_rfl N₀ le_rfl le_rfl le_rfl μ hμ'.1 μ₁ le_rfl M' (by linarith) (by linarith)
  obtain ⟨r₁, -⟩ := h₁ N₀ le_rfl N₀ le_rfl le_rfl le_rfl μ₁ le_rfl μ₁ le_rfl M₁ hM₁ hM₁
  obtain ⟨r₁', -⟩ := h₁ N₀ le_rfl N₀ le_rfl le_rfl le_rfl μ₁ le_rfl μ₁ le_rfl M' (by linarith)
    (by linarith)
  rw [← locVal_padding d (hμ₂.trans_le hμ'.2) hM (le_max_left M M₁) r r', e₁, e₂,
    locVal_padding d hμ₁ hM₁ (le_max_right M M₁) r₁ r₁']

/-- The stable class of the localizers. -/
noncomputable def locClass (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) :
    Phases (G.ext e) (extAct e τ) Y :=
  (exists_stable d).choose

/-- The localizers at large parameters are invertible and have the stable class. -/
lemma locClass_spec (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ μ : ℝ in atTop, ∀ M : ℕ, μ + N ≤ M →
      Ready d N μ M ∧ locVal d N μ M = locClass d :=
  (exists_stable d).choose_spec

/-- A value taken at arbitrarily large parameters is the stable class. -/
lemma locClass_eq {d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n} {v : Phases (G.ext e) (extAct e τ) Y}
    (h : ∀ᶠ N : ℕ in atTop, ∀ᶠ μ : ℝ in atTop, ∀ M : ℕ, μ + N ≤ M → Ready d N μ M →
      locVal d N μ M = v) : locClass d = v := by
  obtain ⟨N, hN, hN'⟩ := ((locClass_spec d).and h).exists
  obtain ⟨μ, hμ, hμ'⟩ := (hN.and hN').exists
  obtain ⟨r, hr⟩ := hμ (⌈μ⌉₊ + N) (by simp [Nat.le_ceil])
  rw [← hr]
  exact hμ' _ (by simp [Nat.le_ceil]) r

/-- Smoothing commutes with an intertwining matrix. -/
lemma mul_coef {F : X × Circle → Matrix n n ℂ} {F' : X × Circle → Matrix m m ℂ}
    {W : Matrix n m ℂ} (h : ∀ p, W * F' p = F p * W) (N : ℕ) (k : ℤ) (x : X) :
    W * coef N F' k x = coef N F k x * W := by
  simp [coef, Matrix.mul_sum, Matrix.sum_mul, h]

/-- An isomorphism of pairs gives an isomorphism of their localizers. -/
lemma isIso_locPair {d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n}
    {d' : Data G (loopAct τ e) (Y ×ˢ Set.univ) m} {W : Matrix n m ℂ} (h : Data.IsIso d d' W)
    {N : ℕ} {μ : ℝ} {M : ℕ} (r : Ready d N μ M) (r' : Ready d' N μ M) :
    Data.IsIso (locPair d N μ M r) (locPair d' N μ M r')
      (fromBlocks (W ⊗ₖ (1 : Matrix (Site M) (Site M) ℂ)) 0 0
        (W ⊗ₖ (1 : Matrix (Site M) (Site M) ℂ))) := by
  have hk : ∀ {a : ℤ → X → Matrix n n ℂ} {a' : ℤ → X → Matrix m m ℂ}
      (w : Site M → Site M → ℝ) x, (∀ k, W * a' k x = a k x * W) →
      (W ⊗ₖ (1 : Matrix (Site M) (Site M) ℂ)) * locMat a' w x =
        locMat a w x * (W ⊗ₖ (1 : Matrix (Site M) (Site M) ℂ)) := by
    intro a a' w x hh
    ext ⟨s, i⟩ ⟨t, j⟩
    have := congrFun (congrFun (hh (i.pos - j.pos)) s) t
    simp only [mul_apply] at this
    simp only [mul_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, if_true, locMat, of_apply]
    calc ∑ b, W s b * ((w i j : ℂ) * a' (i.pos - j.pos) x b t)
        = (w i j : ℂ) * ∑ b, W s b * a' (i.pos - j.pos) x b t := by
          rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
      _ = _ := by rw [this, mul_sum]; exact sum_congr rfl fun b _ => by ring
  have hp : ∀ δ : Site M → ℝ, (W ⊗ₖ (1 : Matrix (Site M) (Site M) ℂ)) * posMat m δ =
      posMat n δ * (W ⊗ₖ (1 : Matrix (Site M) (Site M) ℂ)) := fun δ => by
    ext ⟨s, i⟩ ⟨t, j⟩
    simp only [posMat, mul_diagonal, diagonal_mul, kroneckerMap_apply, one_apply]
    rcases eq_or_ne i j with rfl | hij
    · ring
    · simp [hij]
  refine ⟨?_, ?_, fun g => ?_, fun x => ?_, fun x => ?_⟩
  · simp [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_kronecker,
      ← mul_kronecker_mul, h.isometry]
  · simp [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_kronecker,
      ← mul_kronecker_mul, h.coisometry]
  · cases g with
    | none => simp [locPair, localizerPair, Rep.double, fromBlocks_multiply, cj_fromBlocks]
    | some g =>
      simp [locPair, localizerPair, Rep.double, Rep.onSites, fromBlocks_multiply, cj_fromBlocks,
        cj_kronecker, ← mul_kronecker_mul, h.rep g]
  · simp [locPair, localizerPair, localizer, fromBlocks_multiply, hp,
      hk (stdWeight μ) x fun k => mul_coef h.ham N k x]
  · simp [locPair, localizerPair, localizer, fromBlocks_multiply, hp,
      hk (stdWeight μ) x fun k => mul_coef h.ham₀ N k x]

/-- The index set of the localizer of a sum. -/
def locSumEquiv (n m : Type) (M : ℕ) :
    ((n × Site M) ⊕ (n × Site M)) ⊕ ((m × Site M) ⊕ (m × Site M)) ≃
      ((n ⊕ m) × Site M) ⊕ ((n ⊕ m) × Site M) :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (Equiv.sumProdDistrib n m (Site M)).symm
      (Equiv.sumProdDistrib n m (Site M)).symm)

/-- The localizers of a sum form the sum of the localizers. -/
lemma locVal_sum (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n)
    (d' : Data G (loopAct τ e) (Y ×ˢ Set.univ) m) {N : ℕ} {μ : ℝ} {M : ℕ} (r : Ready d N μ M)
    (r' : Ready d' N μ M) (rs : Ready (d.sum d') N μ M) :
    locVal (d.sum d') N μ M = locVal d N μ M + locVal d' N μ M := by
  rw [locVal_eq r, locVal_eq r', locVal_eq rs, ← Phases.cls_sum,
    ← Phases.cls_reindex _ (locSumEquiv n m M)]
  have hH : ∀ {F : X × Circle → Matrix n n ℂ} {F' : X × Circle → Matrix m m ℂ} (k : ℤ) (x : X),
      coef N (fun p => fromBlocks (F p) 0 0 (F' p)) k x =
        fromBlocks (coef N F k x) 0 0 (coef N F' k x) := fun k x => by
    simp only [coef, fromBlocks_smul, smul_zero]
    ext (a | a) (b | b) <;> simp [Matrix.sum_apply]
  refine Phases.cls_iso (W := 1) ⟨by simp, by simp, fun g => ?_, fun x => ?_, fun x => ?_⟩
  all_goals simp only [cj_one, Matrix.one_mul, Matrix.mul_one]
  · cases g <;> ext ((⟨a, i⟩ | ⟨a, i⟩) | (⟨a, i⟩ | ⟨a, i⟩))
      ((⟨b, j⟩ | ⟨b, j⟩) | (⟨b, j⟩ | ⟨b, j⟩)) <;>
      simp [locPair, localizerPair, Data.reindex, Data.sum, Rep.reindex, Rep.sum, Rep.double,
        Rep.onSites, locSumEquiv, one_apply]
  · ext ((⟨a, i⟩ | ⟨a, i⟩) | (⟨a, i⟩ | ⟨a, i⟩)) ((⟨b, j⟩ | ⟨b, j⟩) | (⟨b, j⟩ | ⟨b, j⟩)) <;>
      simp [locPair, localizerPair, localizer, Data.reindex, Data.sum, locSumEquiv, locMat, posMat,
        diagonal_apply, hH]
  · ext ((⟨a, i⟩ | ⟨a, i⟩) | (⟨a, i⟩ | ⟨a, i⟩)) ((⟨b, j⟩ | ⟨b, j⟩) | (⟨b, j⟩ | ⟨b, j⟩)) <;>
      simp [locPair, localizerPair, localizer, Data.reindex, Data.sum, locSumEquiv, locMat, posMat,
        diagonal_apply, hH]

/-- Exchanging the circle and the interval. -/
def loopCylinder : C((X × I) × Circle, (X × Circle) × I) where
  toFun p := ((p.1.1, p.2), p.1.2)
  continuous_toFun := by fun_prop

/-- The localizers along a homotopy form a homotopy. -/
lemma locClass_homotopy
    (P : Data G (cylinderAct (loopAct τ e)) ((Y ×ˢ Set.univ) ×ˢ Set.univ) n) :
    locClass (P.comap (cylinderSection 0) (isMap_cylinderSection 0)) =
      locClass (P.comap (cylinderSection 1) (isMap_cylinderSection 1)) := by
  let Q : Data G (loopAct (cylinderAct τ) e) ((Y ×ˢ Set.univ) ×ˢ Set.univ) n :=
    P.comap loopCylinder ⟨fun _ _ => rfl, fun _ hp => ⟨⟨hp.1.1, trivial⟩, trivial⟩⟩
  have hend : ∀ t : I, ∀ N μ M, Ready Q N μ M →
      Ready (P.comap (cylinderSection t) (isMap_cylinderSection t)) N μ M :=
    fun t N μ M h => ⟨fun x => h.1 (x, t), fun x => h.2 (x, t)⟩
  set a := P.comap (cylinderSection 0) (isMap_cylinderSection 0)
  set b := P.comap (cylinderSection 1) (isMap_cylinderSection 1)
  refine locClass_eq ?_
  filter_upwards [locClass_spec Q, locClass_spec b] with N hQ hb
  filter_upwards [hQ, hb] with μ hQ hb M hM _
  obtain ⟨rQ, -⟩ := hQ M hM
  obtain ⟨rb, eb⟩ := hb M hM
  have ra := hend 0 N μ M rQ
  rw [← eb, locVal_eq ra, locVal_eq rb]
  have hact : extAct e (cylinderAct τ) = cylinderAct (extAct e τ) := by
    funext i; cases i <;> ext p <;> rfl
  let P' : Data (G.ext e) (cylinderAct (extAct e τ)) (Y ×ˢ Set.univ)
      ((n × Site M) ⊕ (n × Site M)) :=
    ⟨(locPair Q N μ M rQ).rep, (locPair Q N μ M rQ).H, (locPair Q N μ M rQ).H₀,
      hact ▸ (locPair Q N μ M rQ).ham, hact ▸ (locPair Q N μ M rQ).ham₀,
      (locPair Q N μ M rQ).eqOn⟩
  exact Phases.cls_homotopy P'

/-- The localizer homomorphism. -/
noncomputable def loc (G : Symm) (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (Y : Set X) :
    Phases G (loopAct τ e) (Y ×ˢ Set.univ) →+ Phases (G.ext e) (extAct e τ) Y :=
  Phases.lift (fun d => locClass d)
    (fun {k l} _ _ _ _ {d d'} W h => by
      refine locClass_eq ?_
      filter_upwards [locClass_spec d'] with N hN
      filter_upwards [hN] with μ hμ M hM r
      obtain ⟨r', hr'⟩ := hμ M hM
      rw [← hr', locVal_eq r, locVal_eq r']
      exact Phases.cls_iso (isIso_locPair h r r'))
    (fun d h => locClass_eq <| Eventually.of_forall fun N => Eventually.of_forall fun μ M _ r => by
      rw [locVal_eq r]
      exact Phases.cls_eq_zero _ (by simp [locPair, localizerPair, h]))
    (fun d d' => by
      refine locClass_eq ?_
      filter_upwards [locClass_spec d, locClass_spec d'] with N h h'
      filter_upwards [h, h'] with μ h h' M hM rs
      obtain ⟨r, hr⟩ := h M hM
      obtain ⟨r', hr'⟩ := h' M hM
      rw [locVal_sum d d' r r' rs, hr, hr'])
    (fun P => locClass_homotopy P)

/-- The localizer homomorphism on a class. -/
lemma loc_cls (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) :
    loc G τ e Y (Phases.cls d) = locClass d :=
  Phases.lift_cls _ _ _ _ _ d

end FreeFermion
