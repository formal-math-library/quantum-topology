/-
The pages of the Lee spectral sequence of a diagram, read off the end of a scan.
-/
import Canon.Lemmas.Khovanov.ColourScan.Final
import Canon.Lemmas.Khovanov.ColourScan.Initial
import Canon.Lemmas.Homology.PageComputation
import Canon.Lemmas.Homology.PageHomology

/-!
# Pages of the Lee spectral sequence at the end of a scan

A position `(h, p)` of a filtered complex is spanned by a chain `v` on the page of index `r` when
every chain there with boundary `r` steps later is a multiple of `v` up to a boundary and a later
step.  This passes along splittings and from complex to rational coefficients, and decides whether
a page of the Lee spectral sequence is zero or a line.

* `FurtherTheory.SpannedBy`: the property.
* `FurtherTheory.SpannedBy.of_isSplit`: it passes along a splitting.
* `FurtherTheory.SpannedBy.toStage`: it passes from the first stage of a scan to Lee's complex.
* `FurtherTheory.subsingleton_leePage_of_spannedBy`: a position spanned by `0` gives a zero space.
* `FurtherTheory.finrank_leePage_eq_one`: a position spanned by a class that is no boundary gives
  a line.
-/

noncomputable section

namespace FurtherTheory

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle Diagram Finset

variable {K M M' : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']

/-- Every chain of the position `(h, p)` with boundary in the step `p + r` is a multiple of `v`,
modulo the step `p + 1` and boundaries from the step `p - r + 1`. -/
def SpannedBy (d : M →ₗ[K] M) (F : ℤ → ℤ → Submodule K M) (h p r : ℤ) (v : M) : Prop :=
  ∀ z ∈ F h p, d z ∈ F (h + 1) (p + r) →
    ∃ c : K, ∃ b ∈ F (h - 1) (p - r + 1), z - c • v - d b ∈ F h (p + 1)

/-- Being spanned passes from the part that a splitting keeps to the whole complex. -/
theorem SpannedBy.of_isSplit {d : M →ₗ[K] M} {F : ℤ → ℤ → Submodule K M} {d' : M' →ₗ[K] M'}
    {F' : ℤ → ℤ → Submodule K M'} {ι : M' →ₗ[K] M} (hd' : IsFiltered d' F')
    (hι : IsSplit d F d' F' ι) (hanti : ∀ h p q, p ≤ q → F h q ≤ F h p)
    (hdd : ∀ h p v, v ∈ F h p → d (d v) = 0) {h p r : ℤ} (hr : 1 ≤ r) {v₀ : M'}
    (hs : SpannedBy d' F' h p r v₀) :
    SpannedBy d F h p r (ι v₀) := by
  intro z hz hdz
  obtain ⟨S, hS, hSa, hsurj, hinj⟩ := hι.exists_space
  obtain ⟨v, hv, a, ha, b, hb, rfl⟩ := hsurj h p z hz
  obtain ⟨w, hw, a', ha', b', hb', hdec⟩ := hsurj (h + 1) (p + r) _ hdz
  rw [map_add, map_add, hι.chain h p v hv, hdd _ _ b (hS _ _ hb), add_zero] at hdec
  rw [add_sub_cancel_right] at hb'
  have hle : p ≤ p + r := by omega
  obtain ⟨hvw, -, hab⟩ := hinj (h + 1) p (d' v - w) (0 - a') (a - b')
    (Submodule.sub_mem _ (hd'.map_mem h p v hv) (hd'.anti _ _ _ hle hw))
    (Submodule.sub_mem _ (Submodule.zero_mem _) (hSa _ _ _ hle ha'))
    (by rw [add_sub_cancel_right]; exact Submodule.sub_mem _ ha (hSa _ _ _ hle hb'))
    (by
      refine Eq.trans ?_ (sub_eq_zero.2 hdec)
      simp only [map_sub, zero_sub]
      abel)
  obtain ⟨c, b₀, hb₀, hmem⟩ := hs v hv (by rwa [sub_eq_zero.1 hvw])
  refine ⟨c, b + ι b₀, Submodule.add_mem _ (hanti _ _ _ (by omega) (hS _ _ hb))
    (hι.map_mem _ _ _ hb₀), ?_⟩
  have e : ι v + a + d b - c • ι v₀ - d (b + ι b₀) = ι (v - c • v₀ - d' b₀) + a := by
    rw [map_add, hι.chain _ _ _ hb₀, map_sub, map_sub, map_smul]
    abel
  rw [e, sub_eq_zero.1 hab]
  exact Submodule.add_mem _ (hι.map_mem _ _ _ hmem)
    (hanti _ _ _ (by omega) (hS _ _ hb'))

section Colour

variable {D : PD} {N : ℕ} [NeZero N] {Q : Points D (Fin N)} {o : D.Orientation}

/-- Being spanned passes from the first stage of a scan to Lee's complex in colour coordinates. -/
theorem SpannedBy.toStage (ha : ∀ c, Q.a c = point N (2 * c))
    (hb : ∀ c, Q.b c = point N (2 * c + 1)) {h p h' p' r : ℤ}
    (hh : h + ((univ.filter fun c => D.sign o c = -1).card : ℤ) = h')
    (hp : p - ((univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ) = p')
    {z₀ : D.State → (Fin N → Bool) → ℂ}
    (hs : SpannedBy (initialStage.diff D.numCrossings)
      (initialStage.complex D.numCrossings (statePerm Q)) h' p' r (ColourScan.toStage z₀)) :
    SpannedBy (colourDiff Q) (colourFil Q o) h p r z₀ := by
  intro z hz hdz
  rw [← toStage_mem_iff (h' := h' + 1) (p' := p' + r) (by omega) (by omega),
    ← initialStage_diff_toStage ha hb] at hdz
  obtain ⟨c, w, hw, hsub⟩ := hs _ ((toStage_mem_iff hh hp).2 hz) hdz
  obtain ⟨b, hbm, rfl⟩ := exists_toStage_eq (o := o) (h := h - 1) (p := p - r + 1) (by omega)
    (by omega) hw
  rw [initialStage_diff_toStage ha hb, ← map_smul, ← map_sub, ← map_sub,
    toStage_mem_iff hh (p := p + 1) (by omega)] at hsub
  exact ⟨c, b, hbm, hsub⟩

variable (hl : D.loops = 0)
include hl

omit [NeZero N] in
/-- A rational functional of a complex boundary of a page is a boundary of the rational page. -/
theorem comp_mem_boundaries {k : ℕ} {h p : ℤ} {f bc : EnhancedState D → ℂ}
    (φ : ℂ →ₗ[ℚ] ℚ)
    (hf : (fun x => φ (f x)) ∈ FilteredComplex.cycles (leeDifferential D)
      (qFiltrationDegree D o h) (qFiltrationDegree D o (h + 1)) (4 * (k : ℤ)) p)
    (hbc : ∀ x, bc x ≠ 0 → InFil o (h - 1) (p - 4 * k + 1) x)
    (hsub : decode Q hl (f - complexLee D bc) ∈ colourFil Q o h (p + 1)) :
    (fun x => φ (f x)) ∈ FilteredComplex.boundaries (leeDifferential D) (leeDifferential D)
      (qFiltrationDegree D o (h - 1)) (qFiltrationDegree D o h) (qFiltrationDegree D o (h + 1))
      (4 * (k : ℤ)) p := by
  obtain ⟨hf1, hf2⟩ := FilteredComplex.mem_cycles.1 hf
  set a : EnhancedState D → ℚ := fun x => φ (bc x) with ha
  have hu : (fun x => φ (f x)) - leeDifferential D a ∈ qFiltrationDegree D o h (p + 1) := by
    refine mem_qFiltrationDegree_iff_inFil.2 fun x hx =>
      inFil_of_decode_mem_colourFil hl hsub x fun h0 => hx ?_
    rw [Pi.sub_apply, ha, ← map_complexLee, ← map_sub, ← Pi.sub_apply, h0, map_zero]
  have hanti : qFiltrationDegree D o h (p + 1) ≤ qFiltrationDegree D o h p := fun g hg =>
    mem_qFiltrationDegree_iff_inFil.2 fun x hx => by
      obtain ⟨h1, h2⟩ := mem_qFiltrationDegree_iff_inFil.1 hg x hx
      exact ⟨h1, by omega⟩
  refine FilteredComplex.mem_boundaries.2 ⟨_, a, hu, ?_,
    mem_qFiltrationDegree_iff_inFil.2 fun x hx => hbc x fun h0 => hx (by simp [ha, h0]), ?_,
    (sub_add_cancel _ _).symm⟩
  · rw [map_sub, ← LinearMap.comp_apply (leeDifferential D) (leeDifferential D),
      leeDifferential_comp_leeDifferential, LinearMap.zero_apply, sub_zero]
    exact hf2
  · rw [show leeDifferential D a = (fun x => φ (f x)) - ((fun x => φ (f x)) - leeDifferential D a)
      from (sub_sub_cancel _ _).symm]
    exact Submodule.sub_mem _ hf1 (hanti hu)

omit [NeZero N] in
/-- The complex chain of a cycle of a rational page has boundary in the later step. -/
theorem decode_cast_mem {k : ℕ} {h p : ℤ}
    (g : ↥(FilteredComplex.cycles (leeDifferential D) (qFiltrationDegree D o h)
      (qFiltrationDegree D o (h + 1)) (4 * (k : ℤ)) p)) :
    decode Q hl (fun x => (g.1 x : ℂ)) ∈ colourFil Q o h p ∧
      colourDiff Q (decode Q hl fun x => (g.1 x : ℂ)) ∈ colourFil Q o (h + 1) (p + 4 * k) := by
  obtain ⟨h1, h2⟩ := FilteredComplex.mem_cycles.1 g.2
  refine ⟨decode_mem_colourFil hl fun x hx =>
    mem_qFiltrationDegree_iff_inFil.1 h1 x fun h0 => hx (by simp [h0]), ?_⟩
  rw [colourDiff_decode hl, complexLee_cast]
  exact decode_mem_colourFil hl fun x hx =>
    mem_qFiltrationDegree_iff_inFil.1 h2 x fun h0 => hx (by simp [h0])

omit [NeZero N] in
/-- A position spanned by `0` gives a zero space of the page. -/
theorem subsingleton_leePage_of_spannedBy {k : ℕ} {h p : ℤ}
    (hs : SpannedBy (colourDiff Q) (colourFil Q o) h p (4 * (k : ℤ)) 0) :
    Subsingleton (leePage D o k h p) := by
  obtain ⟨φ, hφ⟩ := exists_functional_one
  unfold leePage
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro g -
  obtain ⟨hz, hdz⟩ := decode_cast_mem hl g
  obtain ⟨c, b, hb, hsub⟩ := hs _ hz hdz
  obtain ⟨bc, rfl, hbc⟩ := exists_decode_eq_of_mem_colourFil hl hb
  rw [smul_zero, sub_zero, colourDiff_decode hl, ← map_sub] at hsub
  have hφq : (fun x => φ (g.1 x : ℂ)) = g.1 := funext fun x => by
    rw [← mul_one (g.1 x : ℂ), ← Rat.smul_def, map_smul, hφ, smul_eq_mul, mul_one]
  have := comp_mem_boundaries hl φ (f := fun x => (g.1 x : ℂ)) (by rw [hφq]; exact g.2) hbc hsub
  rwa [hφq] at this

omit [NeZero N] in
/-- A position spanned by a chain that is no boundary of its page gives a line. -/
theorem finrank_leePage_eq_one {k : ℕ} {h p : ℤ} {v : D.State → (Fin N → Bool) → ℂ}
    (hv : v ∈ colourFil Q o h p) (hdv : colourDiff Q v ∈ colourFil Q o (h + 1) (p + 4 * k))
    (hnot : ∀ b ∈ colourFil Q o (h - 1) (p - 4 * k + 1),
      v - colourDiff Q b ∉ colourFil Q o h (p + 1))
    (hs : SpannedBy (colourDiff Q) (colourFil Q o) h p (4 * (k : ℤ)) v) :
    Module.finrank ℚ (leePage D o k h p) = 1 := by
  classical
  obtain ⟨f, rfl, hf⟩ := exists_decode_eq_of_mem_colourFil hl hv
  rw [colourDiff_decode hl] at hdv
  let B := Module.Free.chooseBasis ℚ ℂ
  let φ : Module.Free.ChooseBasisIndex ℚ ℂ → ℂ →ₗ[ℚ] ℚ :=
    fun i => Finsupp.lapply i ∘ₗ B.repr.toLinearMap
  have hcyc : ∀ i, (fun x => φ i (f x)) ∈ FilteredComplex.cycles (leeDifferential D)
      (qFiltrationDegree D o h) (qFiltrationDegree D o (h + 1)) (4 * (k : ℤ)) p := fun i => by
    refine FilteredComplex.mem_cycles.2
      ⟨mem_qFiltrationDegree_iff_inFil.2 fun x hx => hf x fun h0 => hx (by simp [h0]), ?_⟩
    rw [← map_complexLee]
    exact mem_qFiltrationDegree_iff_inFil.2 fun y hy =>
      inFil_of_decode_mem_colourFil hl hdv y fun h0 => hy (by simp [h0])
  -- some component of `v` is no boundary
  obtain ⟨i₀, hi₀⟩ : ∃ i, (fun x => φ i (f x)) ∉ FilteredComplex.boundaries (leeDifferential D)
      (leeDifferential D) (qFiltrationDegree D o (h - 1)) (qFiltrationDegree D o h)
      (qFiltrationDegree D o (h + 1)) (4 * (k : ℤ)) p := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    choose u a hu hdu ha hda hua using fun i => FilteredComplex.mem_boundaries.1 (hall i)
    obtain ⟨t, ht⟩ := exists_eq_sum_repr B f
    let bc : EnhancedState D → ℂ := fun x => ∑ i ∈ t, B i * (a i x : ℂ)
    have hbc : ∀ x, bc x ≠ 0 → InFil o (h - 1) (p - 4 * k + 1) x := fun x hx => by
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hx
      exact mem_qFiltrationDegree_iff_inFil.1 (ha i) x fun h0 =>
        hi (by rw [h0, Rat.cast_zero, mul_zero])
    refine hnot _ (decode_mem_colourFil hl hbc) ?_
    rw [colourDiff_decode hl, ← map_sub]
    refine decode_mem_colourFil hl fun y hy => ?_
    have e : f y - complexLee D bc y = ∑ i ∈ t, B i * (u i y : ℂ) := by
      rw [← ht y, complexLee_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : (B.repr (f y) i : ℚ) = u i y + leeDifferential D (a i) y := congrFun (hua i) y
      rw [this]
      push_cast
      ring
    rw [Pi.sub_apply, e] at hy
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hy
    exact mem_qFiltrationDegree_iff_inFil.1 (hu i) y fun h0 =>
      hi (by rw [h0, Rat.cast_zero, mul_zero])
  let g₀ : ↥(FilteredComplex.cycles (leeDifferential D)
      (qFiltrationDegree D o h) (qFiltrationDegree D o (h + 1)) (4 * (k : ℤ)) p) := ⟨_, hcyc i₀⟩
  unfold leePage
  let L := LinearMap.toSpanSingleton ℚ _ (Submodule.Quotient.mk g₀ :
    FilteredComplex.page (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o (h - 1))
      (qFiltrationDegree D o h) (qFiltrationDegree D o (h + 1)) (4 * (k : ℤ)) p)
  have hne : (Submodule.Quotient.mk g₀ : FilteredComplex.page (leeDifferential D)
      (leeDifferential D) (qFiltrationDegree D o (h - 1)) (qFiltrationDegree D o h)
      (qFiltrationDegree D o (h + 1)) (4 * (k : ℤ)) p) ≠ 0 :=
    fun h0 => hi₀ (FilteredComplex.page_mk_eq_zero.1 h0)
  suffices hspan : ∀ y, ∃ c : ℚ, L c = y by
    refine (LinearEquiv.ofBijective L
      ⟨(injective_iff_map_eq_zero L).2 fun c hc => by_contra fun hc0 => hne ?_,
        hspan⟩).finrank_eq.symm.trans (Module.finrank_self ℚ)
    rw [← inv_smul_smul₀ hc0 (Submodule.Quotient.mk g₀)]
    exact (congrArg (c⁻¹ • ·) hc).trans (smul_zero _)
  intro y
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨φ₁, hφ₁⟩ := exists_functional_one
  obtain ⟨hz₀, hdz₀⟩ := decode_cast_mem hl g₀
  obtain ⟨hz, hdz⟩ := decode_cast_mem hl g
  obtain ⟨c₀, b₀, hb₀, hsub₀⟩ := hs _ hz₀ hdz₀
  obtain ⟨c, b, hb, hsub⟩ := hs _ hz hdz
  obtain ⟨bc₀, rfl, hbc₀⟩ := exists_decode_eq_of_mem_colourFil hl hb₀
  obtain ⟨bc, rfl, hbc⟩ := exists_decode_eq_of_mem_colourFil hl hb
  have hφq : ∀ g' : EnhancedState D → ℚ, (fun x => φ₁ (g' x : ℂ)) = g' := fun g' =>
    funext fun x => by
      rw [← mul_one (g' x : ℂ), ← Rat.smul_def, map_smul, hφ₁, smul_eq_mul, mul_one]
  rw [colourDiff_decode hl, ← map_smul, ← map_sub, ← map_sub] at hsub₀ hsub
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_zero] at hsub₀
    refine hi₀ ?_
    have := comp_mem_boundaries hl φ₁ (f := fun x => (g₀.1 x : ℂ))
      (by rw [hφq]; exact g₀.2) hbc₀ hsub₀
    rwa [hφq] at this
  -- the combination of the two classes without a part at `v`
  set q : ℂ := c / c₀ with hq
  set e : EnhancedState D → ℂ := (fun x => (g.1 x : ℂ)) - q • fun x => (g₀.1 x : ℂ) with he
  have hφe : (fun x => φ₁ (e x)) = g.1 - φ₁ q • g₀.1 := funext fun x => by
    have h1 : q * (g₀.1 x : ℂ) = (g₀.1 x) • q := by rw [Rat.smul_def, mul_comm]
    rw [he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, h1, map_smul,
      congrFun (hφq g.1) x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm (g₀.1 x) (φ₁ q)]
  have hbound := comp_mem_boundaries hl φ₁ (f := e)
    (by rw [hφe]; exact Submodule.sub_mem _ g.2 (Submodule.smul_mem _ _ g₀.2))
    (bc := bc - q • bc₀) (fun x hx => by
      by_cases h0 : bc x = 0
      · exact hbc₀ x fun h1 => hx (by simp [h0, h1])
      · exact hbc x h0) (by
    have e1 : e - complexLee D (bc - q • bc₀) =
        ((fun x => (g.1 x : ℂ)) - c • f - complexLee D bc) -
          q • ((fun x => (g₀.1 x : ℂ)) - c₀ • f - complexLee D bc₀) := by
      have hc : q * c₀ = c := div_mul_cancel₀ c hc₀
      rw [he, map_sub, map_smul, smul_sub, smul_sub, smul_smul, hc]
      abel
    rw [e1, LinearMap.map_sub (decode Q hl), LinearMap.map_smul (decode Q hl)]
    exact Submodule.sub_mem _ hsub (Submodule.smul_mem _ _ hsub₀))
  rw [hφe] at hbound
  refine ⟨φ₁ q, ?_⟩
  rw [LinearMap.toSpanSingleton_apply]
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
  exact hbound

end Colour

end FurtherTheory

end
