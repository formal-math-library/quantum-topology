/-
The cone of the second map of a twisted surgery triangle as a cyclic cone.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeDelta
import Canon.Lemmas.KnotFloer.SurgeryFormula.CyclicWindow
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedAlgebra

/-!
# From the twisted surgery triangle to a window of the surgery cone

In a twisted surgery triangle the generators of the middle diagram have labels in an interval
`[a, a + m + step)`, those of the third are `m` copies of the generators of one diagram, and the
second map goes from the label `k` to the copies `k` and `k + step`.  On an interval of levels its
cone is a cyclic cone.  So for the levels below `n` the triangle and the comparison with a window
of the surgery cone give the graded homology of the kernel of `U ^ n` in the complex of the first
diagram, as the criterion on these kernels asks.

## Main definitions

* `KnotFloer.SurgeryFormula.copiesCoeff`, `KnotFloer.SurgeryFormula.splitCoeff`: the counts.
* `KnotFloer.SurgeryFormula.levelCone`: the cyclic cone.

## Main results

* `KnotFloer.SurgeryFormula.isLawful_levelCone`: its laws.
* `KnotFloer.SurgeryFormula.exists_window_equiv_of_cone`: the kernels agree, given the cone.
* `KnotFloer.SurgeryFormula.exists_window_equiv_of_twisted`: the kernels agree.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.ConeTails FloerAnalysis.FlavourLevels
  FloerAnalysis.GradedTower
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {G₁ G₂ G₀ : Type*} {L : Set ℤ}

/-- A map given by counts on generators renamed by `f`. -/
theorem levelMap_mapDomain {H G' : Type*} [Finite G'] {c : G₂ → G' → ℤ → ZMod 2}
    (hfin : IsSummable c L) (f : H → G₂) (u : H × L →₀ ZMod 2) :
    levelMap c L (mapDomain (Prod.map f id) u) = levelMap (fun x => c (f x)) L u := by
  suffices h : levelMap c L ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (Prod.map f id) =
      levelMap (fun x => c (f x)) L from LinearMap.congr_fun h u
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, k⟩ => ?_
  rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, Prod.map_apply, id_eq,
    levelMap_single_apply hfin, levelMap_single_apply fun x y => hfin (f x) y]

/-- The variable commutes with renaming the generators. -/
theorem lowerLevel_mapDomain {H : Type*} (f : H → G₂) (u : H × L →₀ ZMod 2) :
    lowerLevel (ZMod 2) G₂ L (mapDomain (Prod.map f id) u) =
      mapDomain (Prod.map f id) (lowerLevel (ZMod 2) H L u) := by
  suffices h : lowerLevel (ZMod 2) G₂ L ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (Prod.map f id) =
      lmapDomain (ZMod 2) (ZMod 2) (Prod.map f id) ∘ₗ lowerLevel (ZMod 2) H L from
    LinearMap.congr_fun h u
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨x, i⟩ := p
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single,
    Prod.map_apply, id_eq, lowerLevel, linearCombination_single, one_smul]
  split_ifs
  · rw [mapDomain_single]
    rfl
  · rw [mapDomain_zero]

variable (c₀ : G₀ → G₀ → ℤ → ZMod 2) (c₂ : G₂ → G₂ → ℤ → ZMod 2) (lab : G₂ → ℤ)
  (fv fh : G₂ → G₀ → ℤ → ZMod 2) (m : ℕ) (step : ℤ)

/-- The counts of `m` copies of one complex, indexed modulo `m`. -/
def copiesCoeff : G₀ × ZMod m → G₀ × ZMod m → ℤ → ZMod 2 :=
  fun p q k => if p.2 = q.2 then c₀ p.1 q.1 k else 0

/-- The counts into the copy of the label and into that of the label moved by the step. -/
def splitCoeff : G₂ → G₀ × ZMod m → ℤ → ZMod 2 := fun x q k =>
  (if q.2 = ((lab x : ℤ) : ZMod m) then fv x q.1 k else 0) +
    if q.2 = ((lab x + step : ℤ) : ZMod m) then fh x q.1 k else 0

/-- The cone of a map given by the split counts, as a cyclic cone. -/
def levelCone (L : Set ℤ) (gr' : G₂ ⊕ G₀ × ZMod m → ℤ) (a : ℤ) :
    CyclicCone ((G₂ ⊕ G₀ × ZMod m) × L) (G₀ × L) (fun k => {x // lab x = k} × L) where
  δ := levelDifferential (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) L
  U := lowerLevel (ZMod 2) (G₂ ⊕ G₀ × ZMod m) L
  gr := levelDegree gr'
  a := a
  N := m + step
  m := m
  step := step
  placeA _ := Prod.map (fun x => Sum.inl x.1) id
  placeB t := Prod.map (fun y => Sum.inr (y, ((t : ℤ) : ZMod m))) id
  dA k := levelDifferential (fun x y : {x // lab x = k} => c₂ x y) L
  UA k := lowerLevel (ZMod 2) {x // lab x = k} L
  dB := levelDifferential c₀ L
  UB := lowerLevel (ZMod 2) G₀ L
  v k := levelMap (fun x : {x // lab x = k} => fv x) L
  h k := levelMap (fun x : {x // lab x = k} => fh x) L

variable {c₀ c₂ lab fv fh m step} [NeZero m] [Finite G₂] [Finite G₀] {gr' : G₂ ⊕ G₀ × ZMod m → ℤ}
  {a : ℤ}

omit [NeZero m] [Finite G₂] [Finite G₀] in
/-- A copy read at a generator of the labelled kind. -/
theorem mapDomain_copy_apply (t : ZMod m) (w : G₀ × L →₀ ZMod 2) (y : G₀) (t' : ZMod m) (j : L) :
    mapDomain (Prod.map (fun y : G₀ => (Sum.inr (y, t) : G₂ ⊕ G₀ × ZMod m)) id) w
      (Sum.inr (y, t'), j) = if t' = t then w (y, j) else 0 := by
  split_ifs with h
  · subst h
    exact mapDomain_apply (Function.Injective.prodMap
      (fun _ _ h => congrArg Prod.fst (Sum.inr_injective h)) Function.injective_id) w (y, j)
  · refine mapDomain_of_notMem_range w _ ?_
    rintro ⟨⟨y', j'⟩, hy⟩
    exact h (congrArg Prod.snd (Sum.inr_injective (congrArg Prod.fst hy :))).symm

omit [NeZero m] [Finite G₂] [Finite G₀] in
/-- A copy has no entry at a generator of the middle kind. -/
theorem mapDomain_copy_apply_inl (t : ZMod m) (w : G₀ × L →₀ ZMod 2) (y : G₂) (j : L) :
    mapDomain (Prod.map (fun y : G₀ => (Sum.inr (y, t) : G₂ ⊕ G₀ × ZMod m)) id) w
      (Sum.inl y, j) = 0 :=
  mapDomain_of_notMem_range w _ (by
    rintro ⟨q, hq⟩; exact Sum.inr_ne_inl (congrArg Prod.fst hq))

/-- The cone on the generators of one label. -/
theorem levelDifferential_label (hL : BddBelow L) (hneg₂ : ∀ x y k, k < 0 → c₂ x y k = 0)
    (hneg₀ : ∀ x y k, k < 0 → c₀ x y k = 0) (hnegv : ∀ x y k, k < 0 → fv x y k = 0)
    (hnegh : ∀ x y k, k < 0 → fh x y k = 0) (hc₂ : ∀ x y k, c₂ x y k ≠ 0 → lab x = lab y) (k : ℤ)
    (u : {x // lab x = k} × L →₀ ZMod 2) :
    levelMap (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) L
        (mapDomain (Prod.map (fun x : {x // lab x = k} => Sum.inl x.1) id) u) =
      mapDomain (Prod.map (fun x : {x // lab x = k} => Sum.inl x.1) id)
          (levelMap (fun x y : {x // lab x = k} => c₂ x y) L u) +
        mapDomain (Prod.map (fun y => Sum.inr (y, (k : ZMod m))) id)
          (levelMap (fun x : {x // lab x = k} => fv x) L u) +
        mapDomain (Prod.map (fun y => Sum.inr (y, ((k + step : ℤ) : ZMod m))) id)
          (levelMap (fun x : {x // lab x = k} => fh x) L u) := by
  classical
  have hfin : IsSummable (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) L :=
    isSummable_of_bddBelow (coneCoeff_neg hneg₂
      (fun p q k hk => by simp [copiesCoeff, hneg₀ _ _ k hk])
      fun x q k hk => by simp [splitCoeff, hnegv _ _ k hk, hnegh _ _ k hk]) hL
  rw [levelMap_mapDomain hfin]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, mapDomain_add, hu, hu']; abel
  | single p r =>
    obtain ⟨⟨x, hx⟩, i⟩ := p
    refine Finsupp.ext fun ⟨z, j⟩ => ?_
    rw [Finsupp.add_apply, Finsupp.add_apply, levelMap_single_apply fun x y => hfin _ y]
    rcases z with y | ⟨y, t⟩
    · rw [mapDomain_copy_apply_inl, mapDomain_copy_apply_inl, add_zero, add_zero]
      simp only [coneCoeff, ZModModule.neg_eq_self]
      by_cases hy : lab y = k
      · refine Eq.trans ?_ (mapDomain_apply (Function.Injective.prodMap
          (fun _ _ h => Subtype.ext (Sum.inl_injective h)) Function.injective_id) _
            (⟨y, hy⟩, j)).symm
        rw [levelMap_single_apply (isSummable_of_bddBelow
          (c := fun x y : {x // lab x = k} => c₂ x y) (fun x y => hneg₂ x y) hL)]
      · rw [mapDomain_of_notMem_range _ _ (by
            rintro ⟨⟨⟨y', hy'⟩, j'⟩, hq⟩
            obtain rfl := Sum.inl_injective (congrArg Prod.fst hq :)
            exact hy hy'),
          show c₂ x y _ = 0 from by_contra fun h => hy ((hc₂ x y _ h).symm.trans hx), mul_zero]
    · rw [mapDomain_of_notMem_range _ _ (by
          rintro ⟨q, hq⟩; exact Sum.inl_ne_inr (congrArg Prod.fst hq)), zero_add,
        mapDomain_copy_apply, mapDomain_copy_apply,
        levelMap_single_apply (isSummable_of_bddBelow (c := fun x : {x // lab x = k} => fv x)
          (fun x y => hnegv x y) hL),
        levelMap_single_apply (isSummable_of_bddBelow (c := fun x : {x // lab x = k} => fh x)
          (fun x y => hnegh x y) hL)]
      simp only [coneCoeff, splitCoeff, mul_add, mul_ite, mul_zero, hx]

/-- The cone on a copy. -/
theorem levelDifferential_copy (hL : BddBelow L) (hneg₂ : ∀ x y k, k < 0 → c₂ x y k = 0)
    (hneg₀ : ∀ x y k, k < 0 → c₀ x y k = 0) (hnegv : ∀ x y k, k < 0 → fv x y k = 0)
    (hnegh : ∀ x y k, k < 0 → fh x y k = 0) (t : ZMod m) (u : G₀ × L →₀ ZMod 2) :
    levelMap (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) L
        (mapDomain (Prod.map (fun y => Sum.inr (y, t)) id) u) =
      mapDomain (Prod.map (fun y => Sum.inr (y, t)) id) (levelMap c₀ L u) := by
  classical
  have hfin : IsSummable (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) L :=
    isSummable_of_bddBelow (coneCoeff_neg hneg₂
      (fun p q k hk => by simp [copiesCoeff, hneg₀ _ _ k hk])
      fun x q k hk => by simp [splitCoeff, hnegv _ _ k hk, hnegh _ _ k hk]) hL
  rw [levelMap_mapDomain hfin]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, mapDomain_add, hu, hu']
  | single p r =>
    obtain ⟨y₀, i⟩ := p
    refine Finsupp.ext fun ⟨z, j⟩ => ?_
    rw [levelMap_single_apply fun x y => hfin _ y]
    rcases z with y | ⟨y, t'⟩
    · rw [mapDomain_copy_apply_inl]
      simp [coneCoeff]
    · rw [mapDomain_copy_apply, levelMap_single_apply (isSummable_of_bddBelow hneg₀ hL)]
      simp only [coneCoeff, copiesCoeff, mul_ite, mul_zero, eq_comm]

/-- **The laws of the cyclic cone of a twisted triangle.** -/
theorem isLawful_levelCone (hL : BddBelow L) (hlab : ∀ x, lab x ∈ Set.Ico a (a + (m + step)))
    (hneg₂ : ∀ x y k, k < 0 → c₂ x y k = 0) (hneg₀ : ∀ x y k, k < 0 → c₀ x y k = 0)
    (hnegv : ∀ x y k, k < 0 → fv x y k = 0) (hnegh : ∀ x y k, k < 0 → fh x y k = 0)
    (hc₂ : ∀ x y k, c₂ x y k ≠ 0 → lab x = lab y) :
    (levelCone c₀ c₂ lab fv fh m step L gr' a).IsLawful where
  pos := Int.natCast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
  N_eq := rfl
  periodic t := by simp [levelCone]
  placeA_inj := fun k _ k' _ p p' h => by
    obtain ⟨⟨x, hx⟩, i⟩ := p
    obtain ⟨⟨x', hx'⟩, i'⟩ := p'
    obtain ⟨hxx, hii⟩ := Prod.mk.inj (h : (Sum.inl x, i) = (Sum.inl x', i'))
    obtain rfl := Sum.inl_injective hxx
    obtain rfl : i = i' := hii
    subst hx hx'
    exact ⟨rfl, HEq.rfl⟩
  placeB_inj := fun t t' q q' h => by
    obtain ⟨y, i⟩ := q
    obtain ⟨y', i'⟩ := q'
    obtain ⟨hyy, hii⟩ :=
      Prod.mk.inj (h : (Sum.inr (y, (t : ZMod m)), i) = (Sum.inr (y', (t' : ZMod m)), i'))
    obtain ⟨hy, ht⟩ := Prod.mk.inj (Sum.inr_injective hyy)
    exact ⟨dvd_sub_comm.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 ht), Prod.ext hy hii⟩
  placeA_ne_placeB := fun k _ t p q h => Sum.inl_ne_inr (congrArg Prod.fst h)
  exhaust := by
    rintro ⟨x | ⟨y, t⟩, i⟩
    · exact Or.inl ⟨lab x, hlab x, (⟨x, rfl⟩, i), rfl⟩
    · obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
      exact Or.inr ⟨t, (y, i), rfl⟩
  δ_inclA := fun k _ u => by
    simp only [levelCone, CyclicCone.inclA, CyclicCone.inclB, lmapDomain_apply]
    exact levelDifferential_label hL hneg₂ hneg₀ hnegv hnegh hc₂ k u
  δ_inclB := fun t u => by
    simp only [levelCone, CyclicCone.inclB, lmapDomain_apply]
    exact levelDifferential_copy hL hneg₂ hneg₀ hnegv hnegh (t : ZMod m) u
  U_inclA := fun k _ u => by
    simp only [levelCone, CyclicCone.inclA, lmapDomain_apply]
    exact lowerLevel_mapDomain (fun x : {x // lab x = k} => (Sum.inl x.1 : G₂ ⊕ G₀ × ZMod m)) u
  U_inclB := fun t u => by
    simp only [levelCone, CyclicCone.inclB, lmapDomain_apply]
    exact lowerLevel_mapDomain (fun y : G₀ => (Sum.inr (y, (t : ZMod m)) : G₂ ⊕ G₀ × ZMod m)) u

variable [Finite G₁] {c₁ : G₁ → G₁ → ℤ → ZMod 2} {M₁ : G₁ → ℤ} {g : G₁ ⊕ G₀ × ZMod m ≃ G₂}
  {f₁ : G₁ → G₂ → ℤ → ZMod 2} {Hn : G₁ → G₀ × ZMod m → ℤ → ZMod 2} {Q : Type*} [LinearOrder Q]
  {A : G₂ → Q} {G : Type*} {C : KnotComplex G} {hC : HasFlipEquivalence C} {s sh : ℤ → ℤ}

/-- **An identification with a cyclic cone gives the kernel of `U ^ n` in a window of the surgery
cone.**  The labels outside the window have one of the two maps zero below the level `n` and the
other bijective on homology; on the window the complexes are those of the surgery cone. -/
theorem exists_window_equiv_of_cone (H₁ : IsGradedBy c₁ M₁)
    (hsq₁ : ∀ v, levelDifferential c₁ Flavour.plus.levels
      (levelDifferential c₁ Flavour.plus.levels v) = 0) {n : ℕ}
    (hnegC : ∀ x y k, k < 0 →
      coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step) x y k = 0)
    (hsqC : ∀ z, (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).δ
      ((levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).δ z) = 0)
    (hgr' : IsGradedBy (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) gr')
    (hcone : HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (lowerLevel (ZMod 2) G₁ (Set.Ico (0 : ℤ) n))
        (levelDifferential c₁ (Set.Ico (0 : ℤ) n)) (levelDegree M₁))
      (homologyPiece (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).U
        (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).δ
        (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).gr))
    (L₀ : (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).IsLawful)
    (hsh : ∀ k, sh (k + step) = sh k + 2 * s k) {M N' : ℤ} (hwin : IsWindow C s step M N')
    (hMa : a ≤ M) (hNa : N' ≤ a + (m + step)) (h₂ : N' ≤ M + step + m) (h₃ : N' ≤ M + m)
    (hv : ∀ x, lab x < M → ∀ y, ∀ j < (n : ℤ), fv x y j = 0)
    (hh : ∀ x, N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), fh x y j = 0)
    (hinj : ∀ k ∈ (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).far M N', ∀ u,
      (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).dA k u = 0 →
      (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).matchedMap M k u ∈
        LinearMap.range (levelDifferential c₀ (Set.Ico (0 : ℤ) n)) →
      u ∈ LinearMap.range
        ((levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).dA k))
    (hsurj : ∀ k ∈ (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).far M N', ∀ w,
      levelDifferential c₀ (Set.Ico (0 : ℤ) n) w = 0 →
      ∃ u, (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).dA k u = 0 ∧
        (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).matchedMap M k u - w ∈
          LinearMap.range (levelDifferential c₀ (Set.Ico (0 : ℤ) n)))
    {c : ℤ} {ψ : ∀ k, ({x // lab x = k} × Set.Ico (0 : ℤ) n →₀ ZMod 2) →ₗ[ZMod 2]
      (aComplex C (s k)).Chain}
    {φ : (G₀ × Set.Ico (0 : ℤ) n →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain}
    {Kv Kh : ∀ k, ({x // lab x = k} × Set.Ico (0 : ℤ) n →₀ ZMod 2) →ₗ[ZMod 2]
      (bComplex C).Chain}
    (W : IsWindowComparison (s := s) hC sh
      (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a) n c M N' ψ φ Kv Kh) :
    ∃ PW : IsPlusComplex (windowEnd (coneU C s) (window C s step M N'))
        (windowEnd (coneDifferential C hC s step) (window C s step M N'))
        (fun x : window C s step M N' => shiftGrading C s sh x),
      HasRelativelyGradedEquiv (R := ZMod 2)
        (deltaPiece (isPlusComplex_levels H₁ hsq₁).commute (levelDegree M₁) n)
        (deltaPiece PW.commute (fun x : window C s step M N' => shiftGrading C s sh x) n) := by
  have hL : BddBelow (Set.Ico (0 : ℤ) n) := bddBelow_Ico
  obtain ⟨h₁, hMN, hup, hdown⟩ := hwin
  refine ⟨(hasPlusWindow_cone hC hsh h₁ hMN hup hdown).isPlusComplex, ?_⟩
  refine hasRelativelyGradedEquiv_trans
    (hasRelativelyGradedEquiv_symm (hasRelativelyGradedEquiv_deltaPiece_levels H₁ hsq₁ n))
    (hasRelativelyGradedEquiv_trans hcone ?_)
  have hfinC := isSummable_of_bddBelow hnegC hL
  refine hasRelativelyGradedEquiv_cyclicWindow L₀
    (LinearMap.ext fun z => LinearMap.congr_fun (lowerLevel_levelMap_of_ordConnected hL hnegC) z)
    hsqC ?_ hMN hMa hNa h₁ h₂ h₃
    (fun k hk => ?_) (fun k hk => ?_) hinj hsurj W
    (hasPlusWindow_cone hC hsh h₁ hMN hup hdown).isPlusComplex
  · rintro ⟨x, i⟩ ⟨y, j⟩ hq
    have hq' := mem_support_iff.1 hq
    change levelMap (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step))
      (Set.Ico (0 : ℤ) n) (single (x, i) 1) (y, j) ≠ 0 at hq'
    rw [levelMap_single_apply hfinC, one_mul] at hq'
    have := hgr'.degree_eq x y _ hq'
    simp only [levelCone, levelDegree]
    omega
  · refine Finsupp.lhom_ext fun ⟨⟨x, hx⟩, i⟩ r => Finsupp.ext fun ⟨y, j⟩ => ?_
    have hi := i.2.2
    have hj := j.2.1
    obtain ⟨-, hk₂⟩ := hk
    have hsum : IsSummable (fun x : {x // lab x = k} => fv x) (Set.Ico (0 : ℤ) n) :=
      fun _ _ _ _ => (Set.finite_Ico (0 : ℤ) n).subset fun _ h => h.1
    change levelMap (fun x : {x // lab x = k} => fv x) _ (single (⟨x, hx⟩, i) r) (y, j) = 0
    rw [levelMap_single_apply hsum, hv x (by omega) y _ (by omega), mul_zero]
  · refine Finsupp.lhom_ext fun ⟨⟨x, hx⟩, i⟩ r => Finsupp.ext fun ⟨y, j⟩ => ?_
    have hi := i.2.2
    have hj := j.2.1
    obtain ⟨hk₁, -⟩ := hk
    have hsum : IsSummable (fun x : {x // lab x = k} => fh x) (Set.Ico (0 : ℤ) n) :=
      fun _ _ _ _ => (Set.finite_Ico (0 : ℤ) n).subset fun _ h => h.1
    change levelMap (fun x : {x // lab x = k} => fh x) _ (single (⟨x, hx⟩, i) r) (y, j) = 0
    rw [levelMap_single_apply hsum, hh x (by omega) y _ (by omega), mul_zero]


/-- **A twisted triangle gives the kernel of `U ^ n` in a window of the surgery cone.**  The
labels outside the window have one of the two maps zero below the level `n` and the other
bijective on homology; on the window the complexes are those of the surgery cone. -/
theorem exists_window_equiv_of_twisted (H₁ : IsGradedBy c₁ M₁)
    (hsq₁ : ∀ v, levelDifferential c₁ Flavour.plus.levels
      (levelDifferential c₁ Flavour.plus.levels v) = 0) {n : ℕ}
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ c₂ (copiesCoeff c₀ m) f₁
      (splitCoeff lab fv fh m step) Hn A)
    (hgr' : IsGradedBy (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) gr')
    {d : ℤ} (hlead : ∀ x, gr' (Sum.inl (g (Sum.inl x))) = M₁ x + d)
    (L₀ : (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).IsLawful)
    (hsh : ∀ k, sh (k + step) = sh k + 2 * s k) {M N' : ℤ} (hwin : IsWindow C s step M N')
    (hMa : a ≤ M) (hNa : N' ≤ a + (m + step)) (h₂ : N' ≤ M + step + m) (h₃ : N' ≤ M + m)
    (hv : ∀ x, lab x < M → ∀ y, ∀ j < (n : ℤ), fv x y j = 0)
    (hh : ∀ x, N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), fh x y j = 0)
    (hinj : ∀ k ∈ (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).far M N', ∀ u,
      (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).dA k u = 0 →
      (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).matchedMap M k u ∈
        LinearMap.range (levelDifferential c₀ (Set.Ico (0 : ℤ) n)) →
      u ∈ LinearMap.range
        ((levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).dA k))
    (hsurj : ∀ k ∈ (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).far M N', ∀ w,
      levelDifferential c₀ (Set.Ico (0 : ℤ) n) w = 0 →
      ∃ u, (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).dA k u = 0 ∧
        (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).matchedMap M k u - w ∈
          LinearMap.range (levelDifferential c₀ (Set.Ico (0 : ℤ) n)))
    {c : ℤ} {ψ : ∀ k, ({x // lab x = k} × Set.Ico (0 : ℤ) n →₀ ZMod 2) →ₗ[ZMod 2]
      (aComplex C (s k)).Chain}
    {φ : (G₀ × Set.Ico (0 : ℤ) n →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain}
    {Kv Kh : ∀ k, ({x // lab x = k} × Set.Ico (0 : ℤ) n →₀ ZMod 2) →ₗ[ZMod 2]
      (bComplex C).Chain}
    (W : IsWindowComparison (s := s) hC sh
      (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a) n c M N' ψ φ Kv Kh) :
    ∃ PW : IsPlusComplex (windowEnd (coneU C s) (window C s step M N'))
        (windowEnd (coneDifferential C hC s step) (window C s step M N'))
        (fun x : window C s step M N' => shiftGrading C s sh x),
      HasRelativelyGradedEquiv (R := ZMod 2)
        (deltaPiece (isPlusComplex_levels H₁ hsq₁).commute (levelDegree M₁) n)
        (deltaPiece PW.commute (fun x : window C s step M N' => shiftGrading C s sh x) n) := by
  have hD : ∀ i ∈ Set.Ico (0 : ℤ) n, ∀ j ∈ Set.Ico (0 : ℤ) n, i - j ∈ {j : ℤ | j < (n : ℤ)} :=
    fun i hi j hj => show i - j < (n : ℤ) by linarith [hi.2, hj.1]
  exact exists_window_equiv_of_cone H₁ hsq₁ (coneCoeff_neg T.neg₂ T.negQ T.neg_second)
    (fun z => LinearMap.congr_fun (T.cone_differential_sq bddBelow_Ico hD) z) hgr'
    (T.hasRelativelyGradedEquiv bddBelow_Ico hD M₁ gr' d
      (fun x y i _ j _ h => by have := H₁.degree_eq x y _ h; omega)
      (fun x y i _ j _ h => by have := hgr'.degree_eq x y _ h; omega) hlead)
    L₀ hsh hwin hMa hNa h₂ h₃ hv hh hinj hsurj W

end KnotFloer.SurgeryFormula
