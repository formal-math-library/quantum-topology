import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Generation

/-!
# Simple horizontal roots do not cross

Two simple horizontal roots `e`, `f` with `E e f < 0 < E f e` have product at most `-2`. Otherwise
they have a common zero coordinate in some rotation, where the roots in their plane have
coefficients of one sign and compatible decompositions stay in the plane; a root of the open cone
nearest to `e` then gives a root with coefficients of both signs.

* `GarsideBaxter.IsSimpleHorizontal.cartanForm_le_of_crossing`: the bound.
-/

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  {e f r R : B → ℝ}

/-- A combination of two obtuse positive roots that is nonnegative and obtuse to both has
nonnegative coefficients. -/
theorem coeff_nonneg_of_pair (he : IsRoot M e) (hep : 0 ≤ e) (hf : IsRoot M f) (hfp : 0 ≤ f)
    (hA : cartanForm M e f ≤ 0) {a b : ℝ} (h : a • e + b • f = R) (hR : 0 ≤ R)
    (hRe : cartanForm M e R ≤ 0) (hRf : cartanForm M f R ≤ 0) : 0 ≤ a ∧ 0 ≤ b := by
  have key : ∀ {e f : B → ℝ}, IsRoot M e → 0 ≤ e → IsRoot M f → 0 ≤ f → cartanForm M e f ≤ 0 →
      ∀ {a b : ℝ}, a • e + b • f = R → cartanForm M f R ≤ 0 → 0 ≤ a := by
    intro e f he hep hf hfp hA a b h hRf
    by_contra ha
    push Not at ha
    rcases le_or_gt b 0 with hb | hb
    · refine he.not_nonpos hep fun s => ?_
      have h1 : (0 : ℝ) ≤ R s := hR s
      rw [← h, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h1
      change e s ≤ 0
      nlinarith [hfp s, show (0 : ℝ) ≤ e s from hep s, mul_nonpos_of_nonpos_of_nonneg hb (hfp s)]
    · rw [← h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf.cartanForm_self,
        cartanForm_comm M f e] at hRf
      nlinarith [mul_nonneg_of_nonpos_of_nonpos ha.le hA]
  exact ⟨key he hep hf hfp hA h hRf,
    key hf hfp he hep (by rwa [cartanForm_comm]) ((add_comm _ _).trans h) hRe⟩

/-- A combination of two obtuse positive roots determines its coefficients. -/
theorem coeff_eq_of_pair (he : IsRoot M e) (hep : 0 ≤ e) (hf : IsRoot M f) (hfp : 0 ≤ f)
    (hA : cartanForm M e f ≤ 0) {a b a' b' : ℝ} (h : a • e + b • f = a' • e + b' • f) :
    a = a' ∧ b = b' := by
  have h1 := coeff_nonneg_of_pair he hep hf hfp hA (a := a - a') (b := b - b') (R := 0)
    (by linear_combination (norm := module) h) le_rfl (by simp) (by simp)
  have h2 := coeff_nonneg_of_pair he hep hf hfp hA (a := a' - a) (b := b' - b) (R := 0)
    (by linear_combination (norm := module) -h) le_rfl (by simp) (by simp)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- A horizontal root is a nonnegative combination of two given simple ones and a nonnegative
vector obtuse to both. -/
theorem IsHorizontalRoot.exists_pair_rest (hr : IsHorizontalRoot M l r)
    (he : IsSimpleHorizontal M l e) (hf : IsSimpleHorizontal M l f) (hne : e ≠ f) :
    ∃ (a b : ℝ) (R : B → ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ R ∧ cartanForm M e R ≤ 0 ∧
      cartanForm M f R ≤ 0 ∧ r = a • e + b • f + R := by
  classical
  obtain ⟨G, hG, hgen⟩ := exists_simples hM hl hmem
  obtain ⟨c, hc, h⟩ := hgen r hr
  set G' := (G.erase e).erase f
  have hG' : ∀ g ∈ G', IsSimpleHorizontal M l g ∧ g ≠ f ∧ g ≠ e := fun g hg => by
    simp only [G', Finset.mem_erase] at hg
    exact ⟨(hG g).1 hg.2.2, hg.1, hg.2.1⟩
  refine ⟨c e, c f, ∑ g ∈ G', c g • g, hc e, hc f,
    Finset.sum_nonneg fun g hg => smul_nonneg (hc g) (hG' g hg).1.1.2.1, ?_, ?_, ?_⟩
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonpos fun g hg => mul_nonpos_of_nonneg_of_nonpos (hc g)
      (he.cartanForm_nonpos (hG' g hg).1 (hG' g hg).2.2.symm)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonpos fun g hg => mul_nonpos_of_nonneg_of_nonpos (hc g)
      (hf.cartanForm_nonpos (hG' g hg).1 (hG' g hg).2.1.symm)
  · rw [add_assoc, Finset.add_sum_erase _ (fun g => c g • g)
      (Finset.mem_erase.2 ⟨hne.symm, (hG f).2 hf⟩),
      Finset.add_sum_erase _ (fun g => c g • g) ((hG e).2 he), h]

include hM hl hmem in
/-- The coefficients of a horizontal root in the plane of two simple ones are nonnegative. -/
theorem IsHorizontalRoot.coeff_nonneg_of_eq (hr : IsHorizontalRoot M l r)
    (he : IsSimpleHorizontal M l e) (hf : IsSimpleHorizontal M l f) (hne : e ≠ f) {a b : ℝ}
    (h : r = a • e + b • f) : 0 ≤ a ∧ 0 ≤ b := by
  obtain ⟨a', b', R, ha', hb', hR, hRe, hRf, hr'⟩ := hr.exists_pair_rest hM hl hmem he hf hne
  have := coeff_nonneg_of_pair he.1.1 he.1.2.1 hf.1.1 hf.1.2.1 (he.cartanForm_nonpos hf hne)
    (a := a - a') (b := b - b') (R := R)
    (by linear_combination (norm := module) h.symm.trans hr') hR hRe hRf
  constructor <;> linarith [this.1, this.2]

include hM hl hmem in
/-- At a common zero coordinate a nonnegative combination of two simple horizontal roots
decomposes compatibly into roots of their plane. -/
theorem exists_plane_decomposition (he : IsSimpleHorizontal M l e)
    (hf : IsSimpleHorizontal M l f) (hne : e ≠ f) {s : B} (hes : e s = 0) (hfs : f s = 0)
    {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) :
    ∃ (S : Finset (B → ℝ)) (w a b : (B → ℝ) → ℝ),
      (∀ r ∈ S, IsHorizontalRoot M l r ∧ r s = 0 ∧ 0 < w r ∧ 0 ≤ a r ∧ 0 ≤ b r ∧
        r = a r • e + b r • f) ∧
      (∀ r ∈ S, ∀ r' ∈ S, 0 ≤ eulerForm M l r r') ∧
      ∑ r ∈ S, w r * a r = a₀ ∧ ∑ r ∈ S, w r * b r = b₀ := by
  set x := a₀ • e + b₀ • f
  have hx : IsPeriodicPos M l x := ⟨by simp [x, he.1.2.2, hf.1.2.2], fun n => by
    simp only [x, map_add, map_smul]
    exact add_nonneg (smul_nonneg ha₀ (he.1.apply_coxeter_pow hM hl hmem n).2.1)
      (smul_nonneg hb₀ (hf.1.apply_coxeter_pow hM hl hmem n).2.1)⟩
  have hxs : x s = 0 := by simp [x, hes, hfs]
  obtain ⟨S, w, hroot, hcompat, hpos, hsum⟩ := exists_compatible_decomposition hM hl hmem
    (show 0 ≤ x by simpa using hx.2 0) hxs
  have hhor : ∀ r ∈ S, IsHorizontalRoot M l r := fun r hr => ⟨(hroot r hr).1, (hroot r hr).2.1,
    nullForm_eq_zero_of_compatible hM hl hmem (fun g hg => ⟨(hroot g hg).1, (hroot g hg).2.1⟩)
      hcompat hpos (hsum ▸ hx) hr⟩
  choose! a b R ha hb hR hRe hRf heq using fun r hr =>
    (hhor r hr).exists_pair_rest hM hl hmem he hf hne
  set T := ∑ r ∈ S, w r • R r with hT
  have hsplit : (a₀ - ∑ r ∈ S, w r * a r) • e + (b₀ - ∑ r ∈ S, w r * b r) • f = T := by
    have : x = (∑ r ∈ S, w r * a r) • e + (∑ r ∈ S, w r * b r) • f + T := by
      rw [← hsum, hT, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      conv_lhs => arg 2; rw [heq r hr]
      rw [smul_add, smul_add, ← mul_smul, ← mul_smul]
    linear_combination (norm := module) this
  have hTp : 0 ≤ T := Finset.sum_nonneg fun r hr => smul_nonneg (hpos r hr).le (hR r hr)
  have hTs : T s = 0 := by simpa [hes, hfs] using (congrFun hsplit s).symm
  have hTe : cartanForm M e T ≤ 0 := by
    simp only [T, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonpos fun r hr => mul_nonpos_of_nonneg_of_nonpos (hpos r hr).le (hRe r hr)
  have hTf : cartanForm M f T ≤ 0 := by
    simp only [T, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonpos fun r hr => mul_nonpos_of_nonneg_of_nonpos (hpos r hr).le (hRf r hr)
  have hA := he.cartanForm_nonpos hf hne
  obtain ⟨h1, h2⟩ := coeff_nonneg_of_pair he.1.1 he.1.2.1 hf.1.1 hf.1.2.1 hA hsplit hTp hTe hTf
  have hT0 : T = 0 := by
    refine eq_zero_of_cartanForm_self_eq_zero hM (le_antisymm ?_ (cartanForm_self_nonneg hM T)) hTs
    calc cartanForm M T T = cartanForm M ((a₀ - ∑ r ∈ S, w r * a r) • e +
          (b₀ - ∑ r ∈ S, w r * b r) • f) T := by rw [hsplit]
      _ ≤ 0 := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        nlinarith
  have hplane : ∀ r ∈ S, r = a r • e + b r • f := fun r hr => by
    have := (smul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun g hg => smul_nonneg (hpos g hg).le (hR g hg)).1 hT0 r hr)).resolve_left (hpos r hr).ne'
    conv_lhs => rw [heq r hr, this, add_zero]
  obtain ⟨h3, h4⟩ := coeff_eq_of_pair he.1.1 he.1.2.1 hf.1.1 hf.1.2.1 hA
    (a' := (0 : ℝ)) (b' := (0 : ℝ)) (by simpa [hT0] using hsplit)
  exact ⟨S, w, a, b, fun r hr => ⟨hhor r hr, (hroot r hr).2.2, hpos r hr, ha r hr, hb r hr,
    hplane r hr⟩, hcompat, by linarith, by linarith⟩

include hM hl hmem in
/-- Simple horizontal roots with a common zero coordinate and crossing signs have product at most
`-2`. -/
theorem IsSimpleHorizontal.cartanForm_le_of_crossing_of_eq_zero (he : IsSimpleHorizontal M l e)
    (hf : IsSimpleHorizontal M l f) {s : B} (hes : e s = 0) (hfs : f s = 0)
    (h1 : eulerForm M l e f < 0) (h2 : 0 < eulerForm M l f e) : cartanForm M e f ≤ -2 := by
  exfalso
  have hee := he.1.1.eulerForm_self M hmem (l := l)
  have hne : e ≠ f := fun h => by rw [← h, hee] at h1; linarith
  have hA := he.cartanForm_nonpos hf hne
  have huniq := fun {a b a' b' : ℝ} (h : a • e + b • f = a' • e + b' • f) =>
    coeff_eq_of_pair he.1.1 he.1.2.1 hf.1.1 hf.1.2.1 hA h
  have hinj : Function.Injective fun p : ℝ × ℝ => p.1 • e + p.2 • f := fun p q h =>
    Prod.ext (huniq h).1 (huniq h).2
  set P := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ IsRoot M (p.1 • e + p.2 • f)}
  have hPfin : P.Finite := by
    refine ((finite_setOf_isRoot_supported hM (T := ({s}ᶜ : Set B))
      ((Set.ne_univ_iff_exists_notMem _).2 ⟨s, by simp⟩)).preimage hinj.injOn).subset ?_
    intro p hp
    refine ⟨hp.2.2, fun t ht => ?_⟩
    rw [show t = s by simpa using ht]
    simp [hes, hfs]
  obtain ⟨S, w, a, b, hS, hcompat, hwa, hwb⟩ :=
    exists_plane_decomposition hM hl hmem he hf hne hes hfs zero_le_one zero_le_one
  have hPne : P.Nonempty := by
    by_contra hP
    -- a root of the plane outside the open cone is `e` or `f`, and these do not occur together
    have hor : ∀ r ∈ S, r = e ∨ r = f := fun r hr => by
      obtain ⟨hh, -, -, har, hbr, hreq⟩ := hS r hr
      rcases har.eq_or_lt with h0 | h0
      · exact Or.inr (eq_of_eq_smul_of_nonneg hf.1.1 hf.1.2.1 hh.1 hh.2.1
          (by rwa [← h0, zero_smul, zero_add] at hreq))
      rcases hbr.eq_or_lt with h0' | h0'
      · exact Or.inl (eq_of_eq_smul_of_nonneg he.1.1 he.1.2.1 hh.1 hh.2.1
          (by rwa [← h0', zero_smul, add_zero] at hreq))
      exact absurd ⟨(a r, b r), h0, h0', hreq ▸ hh.1⟩ hP
    have hmem_e : e ∈ S := by
      by_contra hnot
      refine one_ne_zero (hwa.symm.trans (Finset.sum_eq_zero fun r hr => ?_))
      have hr' : r = f := (hor r hr).resolve_left fun h => hnot (h ▸ hr)
      have := (huniq (a' := 0) (b' := 1) (by rw [← (hS r hr).2.2.2.2.2, hr']; simp)).1
      simp [this]
    have hmem_f : f ∈ S := by
      by_contra hnot
      refine one_ne_zero (hwb.symm.trans (Finset.sum_eq_zero fun r hr => ?_))
      have hr' : r = e := (hor r hr).resolve_right fun h => hnot (h ▸ hr)
      have := (huniq (a' := 1) (b' := 0) (by rw [← (hS r hr).2.2.2.2.2, hr']; simp)).2
      simp [this]
    linarith [hcompat e hmem_e f hmem_f]
  -- a root of the open cone nearest to `e`
  obtain ⟨⟨a₁, b₁⟩, hp, hmax⟩ := Set.exists_max_image P (fun p => p.1 / p.2) hPfin hPne
  obtain ⟨S', w', a', b', hS', hcompat', hwa', hwb'⟩ := exists_plane_decomposition hM hl hmem he
    hf hne hes hfs (a₀ := 1 + a₁) (by linarith [hp.1]) hp.2.1.le
  have hmem_e : e ∈ S' := by
    by_contra hnot
    have hle : ∀ r ∈ S', w' r * a' r ≤ a₁ / b₁ * (w' r * b' r) := fun r hr => by
      obtain ⟨hh, -, hw, har, hbr, hreq⟩ := hS' r hr
      rcases hbr.eq_or_lt with h0 | h0
      · exact absurd (eq_of_eq_smul_of_nonneg he.1.1 he.1.2.1 hh.1 hh.2.1
          (by rwa [← h0, zero_smul, add_zero] at hreq)) fun h => hnot (h ▸ hr)
      rcases har.eq_or_lt with h0' | h0'
      · rw [← h0', mul_zero]
        have := hp.1
        have := hp.2.1
        positivity
      have := hmax (a' r, b' r) ⟨h0', h0, hreq ▸ hh.1⟩
      rw [div_le_iff₀ h0] at this
      calc w' r * a' r ≤ w' r * (a₁ / b₁ * b' r) := mul_le_mul_of_nonneg_left this hw.le
        _ = _ := by ring
    have := Finset.sum_le_sum hle
    rw [← Finset.mul_sum, hwa', hwb', div_mul_cancel₀ _ hp.2.1.ne'] at this
    linarith
  obtain ⟨r, hr, hbpos⟩ : ∃ r ∈ S', 0 < b' r := by
    by_contra hnone
    push Not at hnone
    exact hp.2.1.ne' (hwb'.symm.trans (Finset.sum_eq_zero fun r hr => by
      rw [le_antisymm (hnone r hr) (hS' r hr).2.2.2.2.1, mul_zero]))
  obtain ⟨hh, -, -, har, hbr, hreq⟩ := hS' r hr
  have hcomp : 0 ≤ a' r + b' r * eulerForm M l e f := by
    have := hcompat' e hmem_e r hr
    rwa [hreq, map_add, map_smul, map_smul, hee, smul_eq_mul, smul_eq_mul, mul_one] at this
  -- its reflection in `e` has coefficients of both signs
  have hγroot := hh.1.apply (reflectionOf M e)
  rw [titsRepresentation_reflectionOf he.1.1, rootReflection_apply] at hγroot
  set γ := r - cartanForm M e r • e
  set α := a' r - cartanForm M e r
  have hγeq : γ = α • e + b' r • f := by
    simp only [γ, α]
    linear_combination (norm := module) hreq
  have hAr : cartanForm M e r = 2 * a' r + b' r * cartanForm M e f := by
    conv_lhs => rw [hreq]
    simp [he.1.1.cartanForm_self]
    ring
  have hneg : α < 0 := by
    have := eulerForm_add_flip M hmem (l := l) e f
    nlinarith [mul_pos hbpos h2]
  rcases hγroot.isHorizontalRoot_or_neg (l := l)
    (by simp [γ, hh.2.2, he.1.2.2]) with hh' | hh'
  · linarith [(hh'.coeff_nonneg_of_eq hM hl hmem he hf hne hγeq).1]
  · linarith [(hh'.coeff_nonneg_of_eq hM hl hmem he hf hne (a := -α) (b := -b' r)
      (by rw [hγeq]; module)).2]

include hM hl hmem in
/-- **Simple horizontal roots do not cross**: with signs `E e f < 0 < E f e` their product is at
most `-2`. -/
theorem IsSimpleHorizontal.cartanForm_le_of_crossing (he : IsSimpleHorizontal M l e)
    (hf : IsSimpleHorizontal M l f) (h1 : eulerForm M l e f < 0) (h2 : 0 < eulerForm M l f e) :
    cartanForm M e f ≤ -2 := by
  set c := M.toCoxeterSystem.wordProd l
  have hne : e ≠ f := fun h => by
    rw [← h, he.1.1.eulerForm_self M hmem] at h1
    linarith
  have hA := he.cartanForm_nonpos hf hne
  have hper : IsPeriodicPos M l (e + f) := ⟨by simp [he.1.2.2, hf.1.2.2], fun n => by
    rw [map_add]
    exact add_nonneg (he.1.apply_coxeter_pow hM hl hmem n).2.1
      (hf.1.apply_coxeter_pow hM hl hmem n).2.1⟩
  obtain ⟨m, n, s, S, w, hm, hat, hS, heq⟩ := hper.exists_eq_smul_add hM hl hmem
  rcases hm.eq_or_lt with rfl | hm0
  · -- a common zero: rotate to it
    rw [zero_mul, map_add, Pi.add_apply] at hat
    have hes := (he.1.apply_coxeter_pow hM hl hmem n).2.1 s
    have hfs := (hf.1.apply_coxeter_pow hM hl hmem n).2.1 s
    rw [Pi.zero_apply] at hes hfs
    rw [← cartanForm_titsRepresentation M (c ^ n)]
    refine IsSimpleHorizontal.cartanForm_le_of_crossing_of_eq_zero hM hl hmem
      (he.apply_coxeter_pow hM hl hmem n) (hf.apply_coxeter_pow hM hl hmem n) (s := s)
      (by linarith) (by linarith) ?_ ?_ <;> rwa [eulerForm_coxeter_zpow hl hmem]
  · by_contra hlt
    push Not at hlt
    choose! a b R ha hb hR hRe hRf hr using fun g hg =>
      (hS g hg).1.exists_pair_rest hM hl hmem he hf hne
    set T := m • nullVector M + ∑ g ∈ S, w g • R g with hT
    set x := 1 - ∑ g ∈ S, w g * a g
    set y := 1 - ∑ g ∈ S, w g * b g
    have hsplit : x • e + y • f = T := by
      have : ∑ g ∈ S, w g • g =
          (∑ g ∈ S, w g * a g) • e + (∑ g ∈ S, w g * b g) • f + ∑ g ∈ S, w g • R g := by
        rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g hg => ?_
        conv_lhs => arg 2; rw [hr g hg]
        rw [smul_add, smul_add, ← mul_smul, ← mul_smul]
      rw [this] at heq
      simp only [x, y, hT]
      linear_combination (norm := module) heq
    have hTle : ∀ t, m * nullVector M t ≤ T t := fun t => by
      simp only [hT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun g hg =>
        mul_nonneg (hS g hg).2.1.le (hR g hg t))
    have hTp : 0 ≤ T := fun t => (mul_nonneg hm (nullVector_pos hM t).le).trans (hTle t)
    have hTe : cartanForm M e T ≤ 0 := by
      simp only [hT, map_add, map_sum, map_smul, smul_eq_mul, cartanForm_nullVector_right,
        mul_zero, zero_add]
      exact Finset.sum_nonpos fun g hg => mul_nonpos_of_nonneg_of_nonpos (hS g hg).2.1.le
        (hRe g hg)
    have hTf : cartanForm M f T ≤ 0 := by
      simp only [hT, map_add, map_sum, map_smul, smul_eq_mul, cartanForm_nullVector_right,
        mul_zero, zero_add]
      exact Finset.sum_nonpos fun g hg => mul_nonpos_of_nonneg_of_nonpos (hS g hg).2.1.le
        (hRf g hg)
    obtain ⟨hx, hy⟩ := coeff_nonneg_of_pair he.1.1 he.1.2.1 hf.1.1 hf.1.2.1 hA hsplit hTp hTe hTf
    have hTs : 0 < x * e s + y * f s :=
      (mul_pos hm0 (nullVector_pos hM s)).trans_le ((hTle s).trans_eq (congrFun hsplit s).symm)
    have hxy : 0 < x + y := by
      by_contra hle
      rw [show x = 0 by linarith, show y = 0 by linarith] at hTs
      simp at hTs
    rw [← hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      he.1.1.cartanForm_self] at hTe
    rw [← hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf.1.1.cartanForm_self,
      cartanForm_comm M f e] at hTf
    nlinarith [mul_pos hxy (by linarith : 0 < 2 + cartanForm M e f)]

end GarsideBaxter
