/-
The generators after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.OldPairs
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Pairs

/-!
# The generators after a slide

After a slide over a circle on which every generator has a point, the generators without a point on
the parallel are the old ones, and the others come in pairs.

## Main results

* `FurtherProofs.BorderedSlides.isTuple_oldDart_iff`: the old generators.
* `FurtherProofs.BorderedSlides.isTuple_swapDart`: the pairs.
* `FurtherProofs.BorderedSlides.exists_tupleEquiv`: all generators.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ}

/-! ### The darts round the circle -/

/-- The circle has a crossing. -/
theorem circleLength_pos (e : M.Dart) : 0 < circleLength e :=
  IsPeriodicPt.minimalPeriod_pos (orderOf_pos (turn M)) <| by
    rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one,
      Equiv.Perm.one_apply]

/-- The darts round the circle repeat. -/
theorem circleDart_mod (e : M.Dart) (i : ℕ) :
    (circleDart e (i % circleLength e) : M.Dart) = (turn M ^ i) e := by
  show (turn M ^ (i % circleLength e)) e = _
  rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
  exact iterate_mod_minimalPeriod_eq

/-- Each dart on the side of the circle is one of these, or next to one. -/
theorem exists_circleDart {x : M.Dart} (hx : x ∈ M.side e) :
    ∃ i < circleLength e, x = circleDart e i ∨ x = M.fA (circleDart e i) := by
  have hpos := circleLength_pos e
  induction hx with
  | refl => exact ⟨0, hpos, .inl rfl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨i, hi, rfl | rfl⟩ := ih <;> rcases hyz with rfl | rfl
    · refine ⟨_, Nat.mod_lt (i + (circleLength e - 1)) hpos, .inr ?_⟩
      rw [circleDart_mod, ← M.sB_injective.eq_iff, ← turn_apply, ← Equiv.Perm.mul_apply,
        ← pow_succ', M.sB_sB, ← circleDart_mod,
        show i + (circleLength e - 1) + 1 = i + circleLength e by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    · exact ⟨i, hi, .inr rfl⟩
    · refine ⟨_, Nat.mod_lt (i + 1) hpos, .inl ?_⟩
      rw [circleDart_mod, pow_succ', Equiv.Perm.mul_apply, turn_apply]
      rfl
    · exact ⟨i, hi, .inl (M.fA_fA _)⟩

/-- Different darts round the circle have different crossings. -/
theorem eq_of_atCrossing {i j : ℕ} (hi : i < circleLength e) (hj : j < circleLength e)
    (h : AtCrossing (circleDart e i : M.Dart) (circleDart e j)) : i = j := by
  have := (eq_of_mem_crossing (a := e) (i := j) (j := i)).1 (by
    rw [zpow_natCast, zpow_natCast]
    exact h)
  rw [zpow_natCast, zpow_natCast, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at this
  exact iterate_injOn_Iio_minimalPeriod hi hj this.symm

/-- The circle has two sides. -/
theorem fB_notMem_side {x : M.Dart} (hx : x ∈ M.side e) : M.fB x ∉ M.side e := by
  have hne : ∀ i j : ℕ, M.fB ((turn M ^ i) e) ≠ M.fA ((turn M ^ j) e) := fun i j h => by
    refine turn_zpow_ne ((j : ℤ) + 1 - i) ((turn M ^ i) e) ?_
    rw [h, ← turn_apply, ← zpow_natCast, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
      ← Equiv.Perm.mul_apply, ← zpow_one_add]
    congr 2
    ring
  have hp : ∀ i j : ℕ, M.fB ((turn M ^ i) e) ≠ (turn M ^ j) e := fun i j => by
    refine M.ne_of_parity ?_
    rw [M.parity_fB, ← zpow_natCast, ← zpow_natCast, parity_turn_zpow, parity_turn_zpow]
    simp
  intro hx'
  obtain ⟨i, -, rfl | rfl⟩ := exists_circleDart hx <;>
    obtain ⟨j, -, hj | hj⟩ := exists_circleDart hx'
  · exact hp i j hj
  · exact hne i j hj
  · rw [← M.fA_fB] at hj
    exact hne i j (by rw [← M.fA_fA (M.fB _)]; exact congrArg M.fA hj)
  · rw [← M.fA_fB] at hj
    exact hp i j (M.fA_injective hj)

/-- A dart of the circle is on one of its sides. -/
theorem IsTipSite.mem_side_of_beta (hs : IsTipSite C t e) {x : M.Dart} (hx : C.beta x = C.beta e) :
    x ∈ M.side e ∨ M.fB x ∈ M.side e := by
  have hc : ∀ i : ℤ, (turn M ^ i) e ∈ M.side e := fun i => by
    have h0 : (0 : ℤ) < orderOf (turn M) := by exact_mod_cast orderOf_pos (turn M)
    have : (turn M ^ (i % orderOf (turn M)).toNat) e ∈ M.side e := (circleDart e _).2
    rwa [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne'),
      zpow_mod_orderOf] at this
  obtain ⟨i, rfl | rfl | rfl | rfl⟩ := hs.circle x hx
  · exact .inl (hc i)
  · exact .inl ((fA_mem_side e).2 (hc i))
  · exact .inr (by rw [M.fB_fB]; exact hc i)
  · exact .inr (by rw [M.fA_fB, M.fB_fB]; exact (fA_mem_side e).2 (hc i))

variable (h : (bare M).CanSlide t e)

/-! ### Crossings after the slide -/

/-- Old darts lie at the same crossing as before. -/
theorem atCrossing_oldDart {x y : M.Dart} :
    AtCrossing (oldDart h x) (oldDart h y) ↔ AtCrossing x y := by
  simp only [AtCrossing, fA_oldDart, fB_oldDart, (oldDart_injective h).eq_iff]

/-- New darts at one crossing. -/
theorem AtCrossing.of_newDart {x y : M.side e} {k l : Bool}
    (hxy : AtCrossing (newDart h x k) (newDart h y l)) : AtCrossing (x : M.Dart) y := by
  simp only [AtCrossing, fA_newDart, fB_newDart] at hxy
  have key : ∀ {z : M.side e} {m}, newDart h y l = newDart h z m → (y : M.Dart) = z := fun hz =>
    congrArg (baseDart h) hz
  rcases hxy with hxy | hxy | hxy | hxy
  exacts [.inl (key hxy), .inr (.inl (key hxy)), .inl (key hxy), .inr (.inl (key hxy))]

/-- Old and new darts lie at different crossings. -/
theorem not_atCrossing_newDart {x : M.Dart} {y : M.side e} {k : Bool} :
    ¬ AtCrossing (oldDart h x) (newDart h y k) := by
  rintro (hxy | hxy | hxy | hxy) <;> exact Sum.inr_ne_inl hxy

variable {X : Set M.Dart} {F : Set (slid h).Dart} {i j i' j' : ℕ}

/-- **The old generators.** -/
theorem isTuple_oldDart_iff : IsTuple (slidCurves h C) (oldDart h '' X) ↔ IsTuple C X := by
  have hmem : ∀ x, oldDart h x ∈ oldDart h '' X ↔ x ∈ X := fun x =>
    (oldDart_injective h).mem_set_image
  constructor
  · refine fun hX => ⟨fun x hx => hX.free ((hmem x).2 hx),
      fun x hx => (hmem _).1 (hX.fA_mem _ ((hmem x).2 hx)),
      fun x hx => (hmem _).1 (hX.fB_mem _ ((hmem x).2 hx)),
      fun x hx y hy e => (atCrossing_oldDart h).1 (hX.alpha_unique _ ((hmem x).2 hx) _
        ((hmem y).2 hy) e),
      fun x hx y hy e => (atCrossing_oldDart h).1 (hX.beta_unique _ ((hmem x).2 hx) _
        ((hmem y).2 hy) e), fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxi⟩ := hX.alpha_exists i hi
      exact ⟨x, hx, hxi⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxj⟩ := hX.beta_exists j hj
      exact ⟨x, hx, hxj⟩
  · refine fun hX => ⟨?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun j hj => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hX.free hx
    · rintro _ ⟨x, hx, rfl⟩
      exact (hmem _).2 (hX.fA_mem x hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact (hmem _).2 (hX.fB_mem x hx)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      exact (atCrossing_oldDart h).2 (hX.alpha_unique x hx y hy e)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      exact (atCrossing_oldDart h).2 (hX.beta_unique x hx y hy e)
    · obtain ⟨x, hx, hxi⟩ := hX.alpha_exists i hi
      exact ⟨_, (hmem x).2 hx, hxi⟩
    · obtain ⟨x, hx, hxj⟩ := hX.beta_exists j hj
      exact ⟨_, (hmem x).2 hx, hxj⟩

/-- Each generator with a point on the parallel has a point on the circle, at another crossing. -/
theorem exists_hasPoints (hs : IsTipSite C t e) (hF : IsTuple (slidCurves h C) F) {x : M.side e}
    {k : Bool} (hx : newDart h x k ∈ F) : ∃ i j, i ≠ j ∧ HasPoints h F i j := by
  have hx' : ∀ l, newDart h x l ∈ F := fun l => by
    rcases Bool.eq_or_eq_not l k with rfl | rfl
    exacts [hx, fB_newDart h x k ▸ hF.fB_mem _ hx]
  obtain ⟨i, hi, hxi⟩ : ∃ i < circleLength e, newDart h (circleDart e i) true ∈ F := by
    obtain ⟨i, hi, hxi | hxi⟩ := exists_circleDart x.2
    · exact ⟨i, hi, Subtype.ext hxi ▸ hx' true⟩
    · refine ⟨i, hi, ?_⟩
      have := hF.fA_mem _ (hx' true)
      rw [fA_newDart] at this
      convert this using 2
      exact Subtype.ext (show _ = M.fA x by rw [hxi, M.fA_fA])
  obtain ⟨j, hj, hyj⟩ : ∃ j < circleLength e, oldDart h (circleDart e j) ∈ F := by
    suffices key : ∃ y ∈ M.side e, oldDart h y ∈ F by
      obtain ⟨y, hy, hyF⟩ := key
      obtain ⟨j, hj, rfl | rfl⟩ := exists_circleDart hy
      · exact ⟨j, hj, hyF⟩
      · refine ⟨j, hj, ?_⟩
        have := hF.fA_mem _ hyF
        rwa [fA_oldDart, M.fA_fA] at this
    obtain ⟨y, hy, hyb⟩ := hF.beta_exists _ hs.full
    refine oldDart_or_newDart h
      (p := fun y => y ∈ F → slidBeta h C y = C.beta e → ∃ y ∈ M.side e, oldDart h y ∈ F)
      (fun y hy hyb => (hs.mem_side_of_beta hyb).elim (fun h' => ⟨y, h', hy⟩)
        fun h' => ⟨_, h', hF.fB_mem _ hy⟩) (fun y l _ hyb => absurd hyb hs.beta_ne) y hy hyb
  refine ⟨i, j, ?_, hi, hj, hxi, hyj⟩
  rintro rfl
  exact not_atCrossing_newDart h (hF.alpha_unique _ hyj _ hxi rfl)

/-- The two points are determined by the generator. -/
theorem HasPoints.unique (hF : IsTuple (slidCurves h C) F) (hp : HasPoints h F i j)
    (hp' : HasPoints h F i' j') : i = i' ∧ j = j' := by
  refine ⟨eq_of_atCrossing hp.lt₁ hp'.lt₁
    (AtCrossing.of_newDart h (hF.beta_unique _ hp.mem₁ _ hp'.mem₁ rfl)),
    eq_of_atCrossing hp.lt₂ hp'.lt₂
      ((atCrossing_oldDart h).1 (hF.beta_unique _ hp.mem₂ _ hp'.mem₂ ?_))⟩
  exact (beta_of_mem_side C (circleDart e j).2).trans (beta_of_mem_side C (circleDart e j').2).symm

/-! ### The exchange of the parallel and the circle -/

/-- Each dart is on the parallel, on the circle or on neither. -/
theorem dart_cases {p : (slid h).Dart → Prop}
    (h₁ : ∀ x : M.side e, (∀ k, p (newDart h x k)) ∧ p (oldDart h x) ∧ p (oldDart h (M.fB x)))
    (h₂ : ∀ x, x ∉ M.side e → M.fB x ∉ M.side e → p (oldDart h x)) (d : (slid h).Dart) : p d := by
  refine oldDart_or_newDart h (fun x => ?_) (fun x => (h₁ x).1) d
  by_cases hx : x ∈ M.side e
  · exact (h₁ ⟨x, hx⟩).2.1
  by_cases hx' : M.fB x ∈ M.side e
  · exact M.fB_fB x ▸ (h₁ ⟨_, hx'⟩).2.2
  · exact h₂ x hx hx'

/-- From the circle to the parallel. -/
@[simp]
theorem swapDart_oldDart (x : M.side e) : swapDart h (oldDart h x) = newDart h x false :=
  dif_pos x.2

/-- From the other side of the circle to the parallel. -/
@[simp]
theorem swapDart_oldDart_fB (x : M.side e) :
    swapDart h (oldDart h (M.fB x)) = newDart h x true := by
  have hx := fB_notMem_side x.2
  have hx' : M.fB (M.fB x) ∈ M.side e := by
    rw [M.fB_fB]
    exact x.2
  refine (dif_neg hx).trans ((dif_pos hx').trans ?_)
  congr 1
  exact Subtype.ext (M.fB_fB x)

/-- From the parallel to the circle. -/
@[simp]
theorem swapDart_newDart_false (x : M.side e) : swapDart h (newDart h x false) = oldDart h x := rfl

/-- From the parallel to the circle. -/
@[simp]
theorem swapDart_newDart_true (x : M.side e) :
    swapDart h (newDart h x true) = oldDart h (M.fB x) := rfl

/-- The other darts stay. -/
theorem swapDart_of_notMem {x : M.Dart} (hx : x ∉ M.side e) (hx' : M.fB x ∉ M.side e) :
    swapDart h (oldDart h x) = oldDart h x :=
  (dif_neg hx).trans (dif_neg hx')

/-- The exchange twice. -/
@[simp]
theorem swapDart_swapDart : ∀ d, swapDart h (swapDart h d) = d :=
  dart_cases h (fun x => ⟨by rintro (_ | _) <;> simp, by simp, by simp⟩)
    fun x hx hx' => by rw [swapDart_of_notMem h hx hx', swapDart_of_notMem h hx hx']

/-- Across the alpha axis. -/
theorem fA_swapDart : ∀ d, (slid h).fA (swapDart h d) = swapDart h ((slid h).fA d) := by
  refine dart_cases h (fun x => ⟨?_, ?_, ?_⟩) fun x hx hx' => ?_
  · rintro (_ | _)
    · simp
    · simp [M.fA_fB]
  · rw [swapDart_oldDart, fA_newDart, fA_oldDart]
    exact (swapDart_oldDart h ⟨M.fA x, _⟩).symm
  · rw [swapDart_oldDart_fB, fA_newDart, fA_oldDart, M.fA_fB]
    exact (swapDart_oldDart_fB h ⟨M.fA x, _⟩).symm
  · rw [swapDart_of_notMem h hx hx', fA_oldDart, swapDart_of_notMem h (mt (fA_mem_side e).1 hx)]
    rwa [← M.fA_fB, fA_mem_side]

/-- Across the beta axis. -/
theorem fB_swapDart : ∀ d, (slid h).fB (swapDart h d) = swapDart h ((slid h).fB d) := by
  refine dart_cases h (fun x => ⟨?_, ?_, ?_⟩) fun x hx hx' => ?_
  · rintro (_ | _) <;> simp
  · simp
  · simp
  · rw [swapDart_of_notMem h hx hx', fB_oldDart, swapDart_of_notMem h hx']
    rwa [M.fB_fB]

/-- The exchange keeps the alpha curves and the crossings of the diagram. -/
theorem alpha_swapDart (C : Curves M ι κ) :
    ∀ d, (slidCurves h C).alpha (swapDart h d) = (slidCurves h C).alpha d ∧
      (swapDart h d ∈ (slidCurves h C).free ↔ d ∈ (slidCurves h C).free) := by
  have hA : ∀ d, (slidCurves h C).alpha d = C.alpha (baseDart h d) := fun _ => rfl
  have hF : ∀ d, d ∈ (slidCurves h C).free ↔ baseDart h d ∈ C.free := fun _ => Iff.rfl
  simp only [hA, hF]
  refine dart_cases h (fun x => ⟨?_, ?_, ?_⟩) fun x hx hx' => ?_
  · rintro (_ | _) <;> simp [C.alpha_fB, C.free_fB]
  · simp
  · simp [C.alpha_fB, C.free_fB]
  · simp [swapDart_of_notMem h hx hx']

open Classical in
/-- On a generator with a point on the parallel the exchange is one of the two curves. -/
theorem HasPoints.beta_swapDart (hs : IsTipSite C t e) (hF : IsTuple (slidCurves h C) F)
    (hp : HasPoints h F i j) : ∀ d ∈ F, slidBeta h C (swapDart h d) =
      Equiv.swap (C.beta t) (C.beta e) (slidBeta h C d) := by
  have he : ∀ x : M.side e, C.beta x = C.beta e := fun x => beta_of_mem_side C x.2
  refine dart_cases h (fun x => ⟨?_, ?_, ?_⟩) fun x hx hx' hxF => ?_
  · rintro (_ | _) - <;> simp [C.beta_fB, he]
  · simp [he]
  · simp [C.beta_fB, he]
  · rw [swapDart_of_notMem h hx hx', Equiv.swap_apply_of_ne_of_ne]
    · exact fun h' => not_atCrossing_newDart h (hF.beta_unique _ hxF _ hp.mem₁ h')
    · exact fun h' => (hs.mem_side_of_beta h').elim hx hx'

/-- **The pairs**: the parallel and the circle may be exchanged. -/
theorem isTuple_swapDart (hs : IsTipSite C t e) (hF : IsTuple (slidCurves h C) F)
    (hp : HasPoints h F i j) :
    IsTuple (slidCurves h C) (swapDart h '' F) ∧ HasPoints h (swapDart h '' F) j i := by
  classical
  have hb := hp.beta_swapDart h hs hF
  have hcr : ∀ x y, AtCrossing x y → AtCrossing (swapDart h x) (swapDart h y) := by
    rintro x y (rfl | rfl | rfl | rfl)
    exacts [.inl rfl, .inr (.inl (fA_swapDart h x).symm), .inr (.inr (.inl (fB_swapDart h x).symm)),
      .inr (.inr (.inr (by rw [fB_swapDart, fA_swapDart])))]
  have hT : IsTuple (slidCurves h C) (swapDart h '' F) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun l hl => ?_, fun l hl => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (alpha_swapDart h C x).2.2 (hF.free hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hF.fA_mem x hx, (fA_swapDart h x).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hF.fB_mem x hx, (fB_swapDart h x).symm⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rw [(alpha_swapDart h C x).1, (alpha_swapDart h C y).1] at hxy
      exact hcr _ _ (hF.alpha_unique x hx y hy hxy)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      refine hcr _ _ (hF.beta_unique x hx y hy ((Equiv.swap (C.beta t) (C.beta e)).injective ?_))
      exact (hb x hx).symm.trans (hxy.trans (hb y hy))
    · obtain ⟨x, hx, hxl⟩ := hF.alpha_exists l hl
      exact ⟨_, ⟨x, hx, rfl⟩, (alpha_swapDart h C x).1.trans hxl⟩
    · by_cases ht : l = C.beta t
      · exact ⟨_, ⟨_, hp.mem₂, rfl⟩, by rw [swapDart_oldDart, ht]; rfl⟩
      by_cases he : l = C.beta e
      · exact ⟨_, ⟨_, hp.mem₁, rfl⟩, (C.beta_fB _).trans
          ((beta_of_mem_side C (circleDart e i).2).trans he.symm)⟩
      · obtain ⟨x, hx, hxl⟩ := hF.beta_exists l hl
        exact ⟨_, ⟨x, hx, rfl⟩, (hb x hx).trans
          ((congrArg _ hxl).trans (Equiv.swap_apply_of_ne_of_ne ht he))⟩
  refine ⟨hT, hp.lt₂, hp.lt₁, ?_, ?_⟩
  · have := hT.fB_mem _ ⟨_, hp.mem₂, rfl⟩
    rwa [swapDart_oldDart, fB_newDart] at this
  · have := hT.fB_mem _ ⟨_, hp.mem₁, rfl⟩
    rwa [swapDart_newDart_true, fB_oldDart, M.fB_fB] at this

/-- The exchange twice. -/
theorem image_swapDart_swapDart (F : Set (slid h).Dart) : swapDart h '' (swapDart h '' F) = F := by
  rw [← Set.image_comp, show swapDart h ∘ swapDart h = id from funext (swapDart_swapDart h),
    Set.image_id]

/-- A generator without a point on the parallel is an old one. -/
theorem exists_eq_oldDart (hF : IsTuple (slidCurves h C) F) (hn : ∀ x k, newDart h x k ∉ F) :
    ∃ X, IsTuple C X ∧ oldDart h '' X = F := by
  have hX : oldDart h '' (oldDart h ⁻¹' F) = F := Set.image_preimage_eq_of_subset <|
    oldDart_or_newDart h (fun x _ => ⟨x, rfl⟩) fun x k hx => absurd hx (hn x k)
  exact ⟨_, (isTuple_oldDart_iff h).1 (hX.symm ▸ hF), hX⟩

/-- **The generators after the slide**: the old ones and two for each first generator. -/
theorem exists_tupleEquiv (hs : IsTipSite C t e) :
    ∃ σ : {F // IsTuple (slidCurves h C) F} ≃ ({X // IsTuple C X} ⊕
        {F // IsTuple (slidCurves h C) F ∧ IsFirst h F}) ⊕
        {F // IsTuple (slidCurves h C) F ∧ IsFirst h F},
      (∀ X, (σ.symm (.inl (.inl X))).1 = oldDart h '' X.1) ∧
      (∀ F, (σ.symm (.inl (.inr F))).1 = swapDart h '' F.1) ∧ ∀ F, (σ.symm (.inr F)).1 = F.1 := by
  have hsec : ∀ F : {F // IsTuple (slidCurves h C) F ∧ IsFirst h F},
      IsTuple (slidCurves h C) (swapDart h '' F.1) ∧
        ∃ i j, i < j ∧ HasPoints h (swapDart h '' F.1) i j := by
    rintro ⟨F, hF, i, j, hij, hp⟩
    have := isTuple_swapDart h hs hF hp
    exact ⟨this.1, j, i, hij, this.2⟩
  let f : ({X // IsTuple C X} ⊕ {F // IsTuple (slidCurves h C) F ∧ IsFirst h F}) ⊕
      {F // IsTuple (slidCurves h C) F ∧ IsFirst h F} → {F // IsTuple (slidCurves h C) F} :=
    Sum.elim (Sum.elim (fun X => ⟨oldDart h '' X.1, (isTuple_oldDart_iff h).2 X.2⟩)
      fun F => ⟨swapDart h '' F.1, (hsec F).1⟩) fun F => ⟨F.1, F.2.1⟩
  have hold : ∀ X : Set M.Dart, ∀ {i j}, ¬ HasPoints h (oldDart h '' X) i j := by
    rintro X i j ⟨-, -, ⟨x, -, hx⟩, -⟩
    exact Sum.inl_ne_inr hx
  have hne : ∀ F G : {F // IsTuple (slidCurves h C) F ∧ IsFirst h F},
      swapDart h '' F.1 ≠ G.1 := by
    rintro F ⟨G, hG, i, j, hij, hp⟩ rfl
    obtain ⟨-, i', j', hij', hp'⟩ := hsec F
    obtain ⟨rfl, rfl⟩ := hp.unique h hG hp'
    exact hij.asymm hij'
  have hf : Bijective f := by
    refine ⟨.sumElim (.sumElim (fun X Y hXY => ?_) (fun F G hFG => ?_) fun X F hXF => ?_)
      (fun F G hFG => Subtype.ext (Subtype.mk.inj hFG)) ?_, fun ⟨F, hF⟩ => ?_⟩
    · exact Subtype.ext ((oldDart_injective h).image_injective (Subtype.mk.inj hXY))
    · refine Subtype.ext ?_
      rw [← image_swapDart_swapDart h F.1, ← image_swapDart_swapDart h G.1]
      exact congrArg _ (Subtype.mk.inj hFG)
    · obtain ⟨-, i, j, -, hp⟩ := hsec F
      exact hold X.1 (i := i) (j := j) (Subtype.mk.inj hXF ▸ hp)
    · rintro (X | F) G hXG
      · obtain ⟨i, j, -, hp⟩ := G.2.2
        exact hold X.1 (i := i) (j := j) (Subtype.mk.inj hXG ▸ hp)
      · exact hne F G (Subtype.mk.inj hXG)
    · by_cases hn : ∀ x k, newDart h x k ∉ F
      · obtain ⟨X, hX, rfl⟩ := exists_eq_oldDart h hF hn
        exact ⟨.inl (.inl ⟨X, hX⟩), rfl⟩
      push Not at hn
      obtain ⟨x, k, hx⟩ := hn
      obtain ⟨i, j, hij, hp⟩ := exists_hasPoints h hs hF hx
      rcases hij.lt_or_gt with hij | hij
      · have hp' := isTuple_swapDart h hs hF hp
        exact ⟨.inl (.inr ⟨_, hp'.1, j, i, hij, hp'.2⟩), Subtype.ext (image_swapDart_swapDart h F)⟩
      · exact ⟨.inr ⟨F, hF, i, j, hij, hp⟩, rfl⟩
  exact ⟨(Equiv.ofBijective f hf).symm, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end FurtherProofs.BorderedSlides
