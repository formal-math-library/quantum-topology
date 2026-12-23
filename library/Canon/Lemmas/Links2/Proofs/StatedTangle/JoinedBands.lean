/-
Isotopies of boundary tangles as families of germs between given parametrisations.
-/
import Canon.Lemmas.Skein.BigonBracket
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.JoinBands
import Canon.Lemmas.Skein.Wall.ThinIsotopic

/-!
# Isotopic bands are joined by germs

Let two boundary tangles be given by parametrisations of their bands.  They are isotopic exactly
when a family of germs of tangles leads from the bands of the first to the bands of the second,
renumbered and some of them run backwards, so that the labels of the ends correspond.

## Main definitions and results

* `Published2.Links.StatedTangle.turnLoops`, `Published2.Links.StatedTangle.turnArcs`: bands
  renumbered and run backwards.
* `Published2.Links.StatedTangle.exists_family_of_isotopicB`: the family of an isotopy.
* `Published2.Links.StatedTangle.isotopicB_of_family`: the isotopy of a family.
-/

noncomputable section

open Set Function Skein Skein.KRel
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

section Turn

variable {M : Type*} {n n' m m' : ℕ}

/-- The closed bands `c (π i)`, run backwards when `ε i` holds. -/
def turnLoops (c : Fin n' → ℝ × ℝ → M) (π : Fin n → Fin n') (ε : Fin n → Bool) (i : Fin n)
    (p : ℝ × ℝ) : M :=
  c (π i) (if ε i then -p.1 else p.1, p.2)

/-- The bands with ends `a (τ j)`, run backwards when `η j` holds. -/
def turnArcs (a : Fin m' → ℝ × ℝ → M) (τ : Fin m → Fin m') (η : Fin m → Bool) (j : Fin m)
    (p : ℝ × ℝ) : M :=
  a (τ j) (if η j then 1 - p.1 else p.1, p.2)

end Turn

/-- The change of parameter of a closed curve which runs backwards when `b` holds. -/
def turnPeriodic (b : Bool) (s : ℝ) : ℝ := if b then -s else s

/-- The change of parameter of an arc which runs backwards when `b` holds. -/
def turnUnit (b : Bool) (s : ℝ) : ℝ := if b then 1 - s else s

theorem turnPeriodic_spec (b : Bool) : ContDiff ℝ ∞ (turnPeriodic b) ∧
    (∀ s, deriv (turnPeriodic b) s ≠ 0) ∧ ((∀ s, turnPeriodic b (s + 1) = turnPeriodic b s + 1) ∨
      ∀ s, turnPeriodic b (s + 1) = turnPeriodic b s - 1) := by
  cases b
  · have h : turnPeriodic false = fun s => s := by
      funext s
      simp [turnPeriodic]
    rw [h]
    exact ⟨contDiff_id, fun s => by simp, .inl fun s => rfl⟩
  · have h : turnPeriodic true = fun s => -s := by
      funext s
      simp [turnPeriodic]
    rw [h]
    exact ⟨contDiff_neg, fun s => by simp, .inr fun s => by ring⟩

theorem turnUnit_spec (b : Bool) : ContDiff ℝ ∞ (turnUnit b) ∧
    (∀ s, deriv (turnUnit b) s ≠ 0) ∧ turnUnit b '' Icc 0 1 = Icc 0 1 := by
  cases b
  · have h : turnUnit false = fun s => s := by
      funext s
      simp [turnUnit]
    rw [h]
    exact ⟨contDiff_id, fun s => by simp, image_id _⟩
  · have h : turnUnit true = fun s => 1 - s := by
      funext s
      simp [turnUnit]
    rw [h]
    exact ⟨contDiff_const.sub contDiff_id, fun s => by simp, by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- Renumbered and turned bands are the bands with other parameters. -/
theorem isReparam_turn (h : IsTangleParam I X c' a') (π : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m')
    (ε : Fin n → Bool) (η : Fin m → Bool) :
    IsReparam I (turnLoops c' π ε) (turnArcs (clampArc a') τ η) c' a' := by
  have hg := h.isTangleGerm_clampArc
  refine ⟨π, τ, fun i => turnPeriodic (ε i), fun j => turnUnit (η j), fun i => ?_, fun j => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := turnPeriodic_spec (ε i)
    exact ⟨h1, h2, h3, fun s => ⟨rfl, (range_mfderiv_comp_fst
      ((hg.closed.1 (π i)).mdifferentiable (by simp) _) (h1.differentiable (by simp) s)
      (h2 s)).symm⟩⟩
  · obtain ⟨h1, h2, h3⟩ := turnUnit_spec (η j)
    refine ⟨h1, h2, h3, fun t ht => ⟨(clampArc_zero a' (τ j) _).symm, ?_⟩⟩
    rw [← mfderivWithin_clampArc]
    have hmem : ((turnUnit (η j) t, id 0) : ℝ × ℝ) ∈ bandRect :=
      ⟨h3 ▸ mem_image_of_mem _ ht, by norm_num, zero_le_one⟩
    exact (range_mfderivWithin_comp_prodMap (f := clampArc a' (τ j)) (k := turnUnit (η j))
      (χ := id) ht ((((hg.contMDiffOn (τ j)).mono fun p hp => ⟨hp.1, mem_univ _⟩) _
        hmem).mdifferentiableWithinAt (by simp)) (h1.differentiable (by simp) t) (h2 t)
      differentiableAt_id (by simp) fun p hp => ⟨h3 ▸ mem_image_of_mem _ hp.1, hp.2⟩).symm

variable [IsManifold I ∞ S] [T2Space S]

/-- **An isotopy starts with any parametrisation of its first tangle.** -/
theorem exists_isTangleIsotopy (h : IsTangleParam I X c a) (σ : Fin m → Bool → L)
    {T T' : Skein.StatedTangle I X L} (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (hi : T.IsotopicB T') :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleIsotopy I X C A ∧ C 0 = c ∧ A 0 = a ∧
      T'.1 = (bandSystemSet (C 1) (A 1), bandEnds (A 1) σ) := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, hsm, hpar, hT₁, hT'⟩ := hi
  have hiso : IsTangleIsotopy I X c₁ a₁ := ⟨hsm, hpar⟩
  have hmid := hT.symm.trans hT₁
  obtain ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hΦc, hΨa⟩ :=
    h.exists_reparam (hpar 0 (left_mem_Icc.2 zero_le_one)) (congrArg Prod.fst hmid)
  have hiso₂ := hiso.comp_reparam hπ hρ hΦ hΨ
  have harcs : ∀ j, EqOn (a j) (a₁ 0 (ρ j) ∘ Ψ j) bandRect := fun j p hp => (hΨa j p hp).symm
  have hσ : (fun j ε => σ₁ (ρ j) (endImage (Ψ j) ε)) = σ := by
    have h1 : bandEnds a (fun j ε => σ₁ (ρ j) (endImage (Ψ j) ε)) = bandEnds a σ := by
      rw [Skein.bandEnds_congr harcs, bandEnds_comp_rectReparam (a₁ 0) hρ.2 hΨ σ₁]
      exact (congrArg Prod.snd hmid).symm
    funext j ε
    exact h.label_eq_of_endSegment_eq h1 (e := (j, ε)) (e' := (j, ε)) rfl
  have hA := h.isTangleIsotopy_const.clampedBand (lam := fun u => u) contDiff_id fun u hu => hu
  have hB := hiso₂.clampedBand (lam := fun u => 1 - u) (contDiff_const.sub contDiff_id)
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hjunction : KRel.clampedBand 1 c =
      KRel.clampedBand (1 - 0) (fun i => c₁ 0 (π i) ∘ Φ i) := by
    rw [sub_zero]
    exact KRel.clampedBand_one_congr fun i s t ht => (hΦc i s t ht).symm
  refine ⟨_, _, hA.trans hB hjunction harcs, ?_, timeConcat_zero _ _, ?_⟩
  · rw [timeConcat_zero, clampedBand_zero]
  · rw [timeConcat_one, timeConcat_one, sub_self, clampedBand_zero, hT',
      ← bandEnds_comp_rectReparam (a₁ 1) hρ.2 hΨ σ₁, hσ, bandSystemSet, bandSystemSet,
      bandSet_comp_annulusReparam (hpar 1 (right_mem_Icc.2 zero_le_one)).1.1.2.1 hπ.2 hΦ,
      arcBandSet_comp_rectReparam (a₁ 1) hρ.2 hΨ]

/-- **Isotopic tangles are joined by a family of germs**, from the bands of the first to the bands
of the second, renumbered and some of them run backwards; the labels of the ends correspond. -/
theorem exists_family_of_isotopicB [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    {σ : Fin m → Bool → L} {σ' : Fin m' → Bool → L} {T T' : Skein.StatedTangle I X L}
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (hT' : T'.1 = (bandSystemSet c' a', bandEnds a' σ')) (hi : T.IsotopicB T') :
    ∃ (π : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m') (ε : Fin n → Bool) (η : Fin m → Bool)
      (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = clampArc a ∧ C 1 = turnLoops c' π ε ∧
      A 1 = turnArcs (clampArc a') τ η ∧ ∀ j b, σ' (τ j) (η j ^^ b) = σ j b := by
  obtain ⟨C, A, hCA, hC0, hA0, hT₁⟩ := exists_isTangleIsotopy h σ hT hi
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h1 := hCA.2 1 ho
  have hmid := hT₁.symm.trans hT'
  have hset : bandSystemSet (C 1) (A 1) = bandSystemSet c' a' := congrArg Prod.fst hmid
  have hends : bandEnds (A 1) σ = bandEnds a' σ' := congrArg Prod.snd hmid
  obtain ⟨C₂, A₂, hG₂, hC₂, hA₂, hre⟩ := exists_isTangleGermFamily_isReparam h1 h' hset
  obtain ⟨π, τ, ε, η, C₃, A₃, hG₃, hC₃, hA₃, hC₃', hA₃'⟩ :=
    (hG₂.isTangleGerm ho).exists_isTangleGermFamily_of_isReparam hE o h'.isTangleGerm_clampArc
      hre.clampArc
  obtain ⟨C₄, A₄, hG₄, hC₄, hA₄, hC₄', hA₄', -⟩ := hG₂.trans hG₃ hC₃.symm hA₃.symm
  have hCt : C₄ 1 = turnLoops c' π ε := hC₄'.trans hC₃'
  have hAt : A₄ 1 = turnArcs (clampArc a') τ η := hA₄'.trans hA₃'
  -- the ends of the last germ lie on the ends of the first
  have hend := fun j => hG₄.exists_end_eq_of_isReparam h1 h' hset
    (fun j t _ => by rw [hA₄, hA₂, clampArc_zero])
    (hCt ▸ hAt ▸ isReparam_turn h' π τ ε η) j
  have hσ : ∀ j b, σ' (τ j) (η j ^^ b) = σ j b := by
    intro j b
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    have hmem : A₄ 1 j (endParam b, 0) ∈ endSegment (A 1) (j, b) := by
      cases b
      exacts [(hend j).1, (hend j).2]
    have hpt : A₄ 1 j (endParam b, 0) = a' (τ j) (endParam (η j ^^ b), 0) := by
      rw [hAt, turnArcs, clampArc_zero]
      cases η j <;> cases b <;> simp
    have hl : A₄ 1 j (endParam b, 0) ∈ bandEnds (A 1) σ (σ' (τ j) (η j ^^ b)) := by
      rw [hends, hpt]
      exact mem_bandEnds_iff.2 ⟨(τ j, η j ^^ b), rfl, 0, h0, rfl⟩
    obtain ⟨e, he, s, hs, hp⟩ := mem_bandEnds_iff.1 hl
    obtain rfl := h1.eq_of_mem_endSegment ⟨s, hs, hp⟩ hmem
    exact he.symm
  obtain ⟨C₅, A₅, hG₅, hC₅, hA₅, hC₅', hA₅', -⟩ :=
    (isTangleGermFamily_clampArc hCA.1 hCA.2).trans hG₄ (hC₂.symm.trans hC₄.symm)
      (hA₂.symm.trans hA₄.symm)
  exact ⟨π, τ, ε, η, C₅, A₅, hG₅, hC₅.trans hC0, hA₅.trans (by rw [hA0]), hC₅'.trans hCt,
    hA₅'.trans hAt, hσ⟩

/-- **A family of germs is an isotopy of tangles**, when it leads from the bands of the first to the
bands of the second, renumbered and some of them run backwards, and the labels correspond. -/
theorem isotopicB_of_family (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    {σ : Fin m → Bool → L} {σ' : Fin m' → Bool → L} {T T' : Skein.StatedTangle I X L}
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (hT' : T'.1 = (bandSystemSet c' a', bandEnds a' σ')) {π : Fin n ≃ Fin n'}
    {τ : Fin m ≃ Fin m'} {ε : Fin n → Bool} {η : Fin m → Bool}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X C A) (hC₀ : C 0 = c) (hA₀ : A 0 = clampArc a)
    (hC₁ : C 1 = turnLoops c' π ε) (hA₁ : A 1 = turnArcs (clampArc a') τ η)
    (hσ : ∀ j b, σ' (τ j) (η j ^^ b) = σ j b) : T.IsotopicB T' := by
  obtain ⟨w₀, hw₀, hw⟩ := hG.thinIsotopic (L := L)
  have hpos : 0 < min w₀ (1 / 2) := lt_min hw₀ (by norm_num)
  obtain ⟨hp, h1⟩ := h.exists_isotopicB_thinBand_clampArc σ hT hpos (min_le_right _ _)
  obtain ⟨hp', h2⟩ := h'.exists_isotopicB_thinBand_clampArc σ' hT' hpos (min_le_right _ _)
  refine (h1.trans (hw _ hpos (min_le_left _ _) σ _ (StatedTangle.ofParam hp' σ') ?_ ?_)).trans
    h2.symm
  · rw [hC₀, hA₀]
    rfl
  · obtain ⟨-, hset, hends⟩ := hp'.reparam π τ (fun i => turnPeriodic_spec (ε i))
      fun j => turnUnit_spec (η j)
    have hl : (fun j b => σ' (τ j) (decide (turnUnit (η j) (cond b 1 0) = 1))) = σ := by
      funext j b
      rw [← hσ j b]
      congr 1
      cases η j <;> cases b <;> simp [turnUnit]
    have hends' := hends σ'
    rw [hl] at hends'
    rw [hC₁, hA₁]
    exact Prod.ext hset.symm hends'.symm

end Published2.Links.StatedTangle
