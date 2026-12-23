/-
A bottom class whose image bounds a bottom of the target from above.
-/
import Canon.Lemmas.FloerTheory.Poincare.DegreeBound
import Canon.Lemmas.FloerTheory.Poincare.RationalCount

/-!
# A low bottom from a small cone

Let a complex split into more blocks than the hat rank of the cone of a map, each with its bottom
at most `E`, and let the map raise degrees by at most `r`.  Then the bottoms are independent
classes of `+` killed by `U`, the image of one of them is free, and so some block of the target
has its bottom at most `E + r`.

## Main definitions

* `FloerTheory.Poincare.IsBlockBottom c σ q b d`: `d` is the bottom of the block `b` in degrees `q`.

## Main results

* `FloerTheory.Poincare.exists_blockBottom_le`: over a field.
* `FloerTheory.Poincare.exists_blockBottom_le_int`: over the integers, from the rank modulo two.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.FlavourLevels
  FloerAnalysis.GradedTower FloerAnalysis.PolynomialHomology Set
open scoped Polynomial

noncomputable section

namespace FloerTheory.Poincare

/-- The number `d` is the bottom of the tower of the block `b`, `[x, i]` having degree
`q x + 2 i`, the differential lowering it by one. -/
def IsBlockBottom {R : Type*} [CommRing R] {G ι : Type*} (c : G → G → ℤ → R) (σ : G → ι)
    (q : G → ℚ) (b : ι) (d : ℚ) : Prop :=
  ∃ (M : (σ ⁻¹' {b} : Set G) → ℤ) (a : ℚ),
    (∀ x : (σ ⁻¹' {b} : Set G), q x.1 = M x + a) ∧
      IsGradedBy (restrictCoeff c (σ ⁻¹' {b}) (σ ⁻¹' {b})) M ∧
      IsLevelTowerBottom (restrictCoeff c (σ ⁻¹' {b}) (σ ⁻¹' {b})) M a d

section Ring

variable {R : Type*} [CommRing R] {G G' ι ι' : Type*} [Finite G] [Finite G']
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {φ : G → G' → ℤ → R} {σ : G → ι} {σ' : G' → ι'}
  {q : G → ℚ} {q' : G' → ℚ}

omit [Finite G] in
/-- Coefficients of blocks with bottoms lower the degree by one. -/
theorem degree_eq_of_isBlockBottom {d : ι → ℚ} (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y)
    (h : ∀ b, IsBlockBottom c σ q b (d b)) (x y : G) (n : ℤ) (hn : c x y n ≠ 0) :
    q y = q x - 1 + 2 * n := by
  obtain ⟨M, a, hq, H, -⟩ := h (σ x)
  have hy : y ∈ σ ⁻¹' {σ x} := (hσ x y n hn).symm
  rw [hq ⟨x, rfl⟩, hq ⟨y, hy⟩]
  have := H.degree_eq ⟨x, rfl⟩ ⟨y, hy⟩ n hn
  have : ((M ⟨x, rfl⟩ - M ⟨y, hy⟩ + 2 * n : ℤ) : ℚ) = 1 := by exact_mod_cast this
  push_cast at this
  linarith

omit [Finite G] in
/-- The differentials of blocks with bottoms are summable. -/
theorem isSummable_of_isBlockBottom {d : ι → ℚ} (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y)
    (h : ∀ b, IsBlockBottom c σ q b (d b)) (L : Set ℤ) : IsSummable c L :=
  isSummable_of_finite (fun x y => Set.Subsingleton.finite fun n hn m hm => by
    have h1 := degree_eq_of_isBlockBottom hσ h x y n hn
    have h2 := degree_eq_of_isBlockBottom hσ h x y m hm
    exact_mod_cast (show (n : ℚ) = m by linarith)) L

/-- Chain maps of `∞` are chain maps of `+`. -/
theorem levelMap_plus_comm (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hφ : ∀ x y n, n < 0 → φ x y n = 0)
    (hs : IsSummable c Flavour.infinity.levels) (hs' : IsSummable c' Flavour.infinity.levels)
    (hφs : IsSummable φ Flavour.infinity.levels)
    (hchain : ∀ v, levelMap c' Flavour.infinity.levels (levelMap φ Flavour.infinity.levels v) =
      levelMap φ Flavour.infinity.levels (levelMap c Flavour.infinity.levels v))
    (w : G × Flavour.plus.levels →₀ R) :
    levelMap c' Flavour.plus.levels (levelMap φ Flavour.plus.levels w) =
      levelMap φ Flavour.plus.levels (levelMap c Flavour.plus.levels w) := by
  let f : G × Flavour.plus.levels → G × Flavour.infinity.levels :=
    fun p => (p.1, ⟨(p.2 : ℤ), trivial⟩)
  have hf : Function.Injective f := fun p p' h => Prod.ext (congrArg Prod.fst h :)
    (Subtype.ext (congrArg (fun p : G × Flavour.infinity.levels => (p.2 : ℤ)) h :))
  obtain ⟨v, rfl⟩ : ∃ v, plusProjection R G v = w :=
    ⟨Finsupp.mapDomain f w, Finsupp.ext fun ⟨x, i⟩ => by
      rw [projection_apply]
      exact Finsupp.mapDomain_apply hf w (x, i)⟩
  rw [← plusProjection_levelMap hφ hφs, ← plusProjection_levelMap hc' hs',
    ← plusProjection_levelMap hc hs, ← plusProjection_levelMap hφ hφs, hchain]

/-- **The bottom cycles of the blocks**: independent in `+` and killed there by `U`. -/
theorem exists_bottom_cycles [Fintype ι] {d : ι → ℚ} {E : ℚ}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y)
    (h : ∀ b, IsBlockBottom c σ q b (d b)) (hE : ∀ b, d b ≤ E) :
    ∃ z : ι → G × Flavour.infinity.levels →₀ R,
      (∀ b, levelMap c Flavour.infinity.levels (z b) = 0) ∧
      (∀ b, ∀ p ∈ (z b).support, ratDegree q p ≤ E) ∧
      (∀ a : ι → R, ∑ b, a b • plusProjection R G (z b) ∈
        LinearMap.range (levelMap c Flavour.plus.levels) → ∀ b, a b = 0) ∧
      ∀ b, ∃ r : R, r ≠ 0 ∧ r • lowerLevel R G Flavour.plus.levels (plusProjection R G (z b)) ∈
        LinearMap.range (levelMap c Flavour.plus.levels) := by
  classical
  choose M a hq H hd using h
  choose w hdeg hw hfree hlow using fun b => exists_bottom_cycle (H b) (hd b)
  have hr : ∀ b, RespectsBlock c (σ ⁻¹' {b}) (σ ⁻¹' {b}) := fun b => respectsBlock_of_label hσ {b}
  have hs := isSummable_of_isBlockBottom hσ fun b => ⟨M b, a b, hq b, H b, hd b⟩
  refine ⟨fun b => ofBlock (σ ⁻¹' {b}) _ (w b), fun b => ?_, fun b p hp => ?_, fun α hα b => ?_,
    fun b => ?_⟩
  · rw [levelMap_ofBlock (hr b) (hs _), hw, map_zero]
  · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
    refine le_of_eq_of_le ?_ (hE b)
    rw [← hdeg b p' hp']
    simp only [ratDegree, hq b p'.1]
  · obtain ⟨u, hu⟩ := hα
    by_contra hb
    refine hfree b (α b) hb ⟨toBlock (σ ⁻¹' {b}) _ u, ?_⟩
    rw [← toBlock_levelMap (hr b) (isSummable_hat_plus hc).2, hu, map_sum, Finset.sum_eq_single b]
    · rw [map_smul, plusProjection_ofBlock, toBlock_ofBlock]
    · intro b' _ hne
      rw [map_smul, plusProjection_ofBlock, toBlock_ofBlock_of_disjoint
        (Set.disjoint_left.2 fun x hx hx' => hne (hx.symm.trans hx')), smul_zero]
    · exact fun h => absurd (Finset.mem_univ b) h
  · have hl := hlow b
    simp only [IsFreeInPlus, not_forall, not_not, exists_prop] at hl
    obtain ⟨r, hr0, u, hu⟩ := hl
    refine ⟨r, hr0, ofBlock (σ ⁻¹' {b}) _ u, ?_⟩
    rw [levelMap_ofBlock (hr b) (isSummable_hat_plus hc).2, hu, map_smul,
      CorrectionTerm.plusProjection_lowerLevel, plusProjection_ofBlock]
    congr 1
    refine Finsupp.ext fun ⟨x, i⟩ => ?_
    by_cases hx : x ∈ σ ⁻¹' {b}
    · have h1 : ∀ (v : (σ ⁻¹' {b} : Set G) × Flavour.plus.levels →₀ R) j,
          ofBlock (σ ⁻¹' {b}) Flavour.plus.levels v (x, j) = v (⟨x, hx⟩, j) := fun v j =>
        Finsupp.mapDomain_apply (Subtype.val_injective.prodMap Function.injective_id) v
          (⟨x, hx⟩, j)
      have h2 : ∀ (v : (σ ⁻¹' {b} : Set G) × Flavour.plus.levels →₀ R) (j : Flavour.plus.levels),
          lowerLevel R G Flavour.plus.levels (ofBlock (σ ⁻¹' {b}) Flavour.plus.levels v) (x, j) =
            lowerLevel R (σ ⁻¹' {b} : Set G) Flavour.plus.levels v (⟨x, hx⟩, j) := fun v j => by
        have := DFunLike.congr_fun (toBlock_lowerLevel (σ ⁻¹' {b})
          (ofBlock (σ ⁻¹' {b}) Flavour.plus.levels v)) (⟨x, hx⟩, j)
        rwa [toBlock_ofBlock, toBlock_apply] at this
      exact (h1 _ _).trans (h2 _ _).symm
    · have h1 : ∀ (v : (σ ⁻¹' {b} : Set G) × Flavour.plus.levels →₀ R) j,
          ofBlock (σ ⁻¹' {b}) Flavour.plus.levels v (x, j) = 0 := fun v j =>
        Finsupp.mapDomain_of_notMem_range
          (f := fun p : (σ ⁻¹' {b} : Set G) × Flavour.plus.levels => (p.1.1, p.2)) v (x, j) (by
            rintro ⟨p, hp⟩
            exact hx ((show p.1.1 = x from congrArg Prod.fst hp) ▸ p.1.2))
      have hdis : Disjoint (σ ⁻¹' {b}) (σ ⁻¹' {b})ᶜ := Set.disjoint_left.2 fun _ h h' => h' h
      have h2 : ∀ (v : (σ ⁻¹' {b} : Set G) × Flavour.plus.levels →₀ R) (j : Flavour.plus.levels),
          lowerLevel R G Flavour.plus.levels (ofBlock (σ ⁻¹' {b}) Flavour.plus.levels v) (x, j) =
            0 := fun v j => by
        have := DFunLike.congr_fun (toBlock_lowerLevel (σ ⁻¹' {b})ᶜ
          (ofBlock (σ ⁻¹' {b}) Flavour.plus.levels v)) (⟨x, hx⟩, j)
        rwa [toBlock_ofBlock_of_disjoint hdis, map_zero, toBlock_apply, Finsupp.zero_apply] at this
      exact (h1 _ _).trans (h2 _ _).symm

variable [_root_.IsDomain R]

omit [Finite G] in
/-- **A free image bounds a bottom.** -/
theorem exists_bottom_le_of_isFreeInPlus [Fintype ι'] {d' : ι' → ℚ} {E r : ℚ}
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hσ' : ∀ x y n, c' x y n ≠ 0 → σ' x = σ' y)
    (h' : ∀ b, IsBlockBottom c' σ' q' b (d' b))
    (hφs : IsSummable φ Flavour.infinity.levels)
    (hdeg : ∀ x y n, φ x y n ≠ 0 → q' y ≤ q x + r + 2 * n)
    {w : G × Flavour.infinity.levels →₀ R} (hw : ∀ p ∈ w.support, ratDegree q p ≤ E)
    (hcyc : levelMap c' Flavour.infinity.levels (levelMap φ Flavour.infinity.levels w) = 0)
    (hfree : IsFreeInPlus c' (levelMap φ Flavour.infinity.levels w)) :
    ∃ b, d' b ≤ E + r := by
  obtain ⟨b, e, w', he, hs, hc0, hf⟩ := exists_part_isFreeInPlus σ' hc'
    (isSummable_of_isBlockBottom hσ' h' _) hσ' (degree_eq_of_isBlockBottom hσ' h')
    (ratDegree_le_of_mem_support_levelMap hφs hdeg hw) hcyc hfree
  obtain ⟨M, a, hq, H, hd⟩ := h' b
  refine ⟨b, (le_of_isFreeInPlus H hd (fun p hp => ?_) hc0 hf).trans he⟩
  rw [← hs p hp]
  simp only [ratDegree, hq p.1]

end Ring

variable {K : Type*} [Field K] {G G' ι ι' : Type*} [Finite G] [Finite G']
  {c : G → G → ℤ → K} {c' : G' → G' → ℤ → K} {φ : G → G' → ℤ → K}

/-- On `+` the variable commutes with the differential. -/
private theorem commute_plus (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel K G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) :=
  LinearMap.ext fun v => by
    change lowerLevel K G Flavour.plus.levels (levelMap c Flavour.plus.levels v) =
      levelMap c Flavour.plus.levels (lowerLevel K G Flavour.plus.levels v)
    rw [lowerLevel_levelMap _ (isSummable_hat_plus hc).2 hc]

/-- A map with a cone of small hat rank keeps one of many independent cycles killed by `U`. -/
theorem exists_image_not_mem_range (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hφ : ∀ x y n, n < 0 → φ x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (hchain : ∀ v, levelMap c' Flavour.plus.levels (levelMap φ Flavour.plus.levels v) =
      levelMap φ Flavour.plus.levels (levelMap c Flavour.plus.levels v))
    {n : ℕ} (hn : HasHatRankLE (coneCoeff c c' φ) n)
    [Fintype ι] (hι : n < Fintype.card ι) {z : ι → G × Flavour.plus.levels →₀ K}
    (hz : ∀ i, levelMap c Flavour.plus.levels (z i) = 0)
    (hind : ∀ a : ι → K, ∑ i, a i • z i ∈ LinearMap.range (levelMap c Flavour.plus.levels) →
      ∀ i, a i = 0)
    (hU : ∀ i, ∃ r : K, r ≠ 0 ∧
      r • lowerLevel K G Flavour.plus.levels (z i) ∈
        LinearMap.range (levelMap c Flavour.plus.levels)) :
    ∃ i, levelMap φ Flavour.plus.levels (z i) ∉
      LinearMap.range (levelMap c' Flavour.plus.levels) := by
  have hC := commute_plus (c := c) hc
  have hC' := commute_plus (c := c') hc'
  let mA : Module K (levelHomology c Flavour.plus.levels) :=
    Module.compHom _ (Polynomial.C : K →+* K[X])
  have : IsScalarTower K K[X] (levelHomology c Flavour.plus.levels) :=
    ⟨fun k p x => by rw [Polynomial.smul_eq_C_mul, mul_smul]; rfl⟩
  obtain ⟨u, hu⟩ := PolynomialHomology.exists_map hC hC'
    (levelMap φ Flavour.plus.levels)
    (fun v hv => (hchain v).trans ((congrArg _ hv).trans (map_zero _)))
    (fun v => ⟨levelMap φ _ v, hchain v⟩)
    (fun v _ => by
      rw [lowerLevel_levelMap _ (isSummable_hat_plus hφ).2 hφ, sub_self]; exact zero_mem _)
  let cl : LinearMap.ker (levelMap c Flavour.plus.levels) →ₗ[K]
      levelHomology c Flavour.plus.levels :=
    { toFun := fun w => cycleClass hC w.1 w.2
      map_add' := fun w w' =>
        PolynomialHomology.cycleClass_add hC w.1 w'.1 w.2 w'.2
      map_smul' := fun r w =>
        (C_smul_cycleClass hC r w.1 w.2).symm }
  have hXv : ∀ i, (Polynomial.X : K[X]) • cl ⟨z i, hz i⟩ = 0 := fun i => by
    obtain ⟨r, hr, e, he⟩ := hU i
    refine (PolynomialHomology.X_smul_cycleClass hC _ (hz i)).trans
      ((cycleClass_eq_zero hC).2 ⟨r⁻¹ • e, ?_⟩)
    change levelMap _ _ _ = _
    rw [map_smul, he, inv_smul_smul₀ hr]
  have hv : LinearIndependent K fun i => cl ⟨z i, hz i⟩ := by
    refine Fintype.linearIndependent_iff.2 fun a ha => hind a ?_
    have h0 : cl (∑ i, a i • ⟨z i, hz i⟩) = 0 := by simpa [map_sum, map_smul] using ha
    have := (cycleClass_eq_zero hC (hv := (∑ i, a i • (⟨z i, hz i⟩ :
      LinearMap.ker (levelMap c Flavour.plus.levels))).2)).1 h0
    rw [show (∑ i, a i • z i) = ((∑ i, a i • ⟨z i, hz i⟩ :
      LinearMap.ker (levelMap c Flavour.plus.levels)) : G × Flavour.plus.levels →₀ K) by simp]
    exact this
  obtain ⟨i, hi⟩ := exists_map_ne_zero hc hc' hφ hsq hsq' hchain hn hι hv hXv (u := u)
    fun x hx _ => hu x hx
  exact ⟨i, fun hmem => hi ((hu _ (hz i)).trans ((cycleClass_eq_zero hC').2 hmem))⟩

variable {σ : G → ι} {σ' : G' → ι'} {q : G → ℚ} {q' : G' → ℚ} [Fintype ι] [Fintype ι']

/-- **A low bottom from a small cone**, over a field. -/
theorem exists_blockBottom_le (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hφ : ∀ x y n, n < 0 → φ x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (hφs : IsSummable φ Flavour.infinity.levels)
    (hchain : ∀ v, levelMap c' Flavour.infinity.levels (levelMap φ Flavour.infinity.levels v) =
      levelMap φ Flavour.infinity.levels (levelMap c Flavour.infinity.levels v))
    (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y) (hσ' : ∀ x y n, c' x y n ≠ 0 → σ' x = σ' y)
    {d : ι → ℚ} {d' : ι' → ℚ} (h : ∀ b, IsBlockBottom c σ q b (d b))
    (h' : ∀ b, IsBlockBottom c' σ' q' b (d' b)) {E r : ℚ} (hE : ∀ b, d b ≤ E)
    (hdeg : ∀ x y n, φ x y n ≠ 0 → q' y ≤ q x + r + 2 * n)
    {n : ℕ} (hn : HasHatRankLE (coneCoeff c c' φ) n) (hι : n < Fintype.card ι) :
    ∃ b, d' b ≤ E + r := by
  have hs := isSummable_of_isBlockBottom hσ h Flavour.infinity.levels
  have hs' := isSummable_of_isBlockBottom hσ' h' Flavour.infinity.levels
  obtain ⟨z, hz, hzE, hind, hU⟩ := exists_bottom_cycles hc hσ h hE
  obtain ⟨i, hi⟩ := exists_image_not_mem_range hc hc' hφ hsq hsq'
    (levelMap_plus_comm hc hc' hφ hs hs' hφs hchain) hn hι (z := fun b => plusProjection K G (z b))
    (fun b => by rw [← plusProjection_levelMap hc hs, hz, map_zero]) hind hU
  refine exists_bottom_le_of_isFreeInPlus hc' hσ' h' hφs hdeg (hzE i)
    (by rw [hchain, hz, map_zero]) fun s hs0 hmem => hi ?_
  rw [plusProjection_levelMap hφ hφs] at hmem
  simpa [inv_smul_smul₀ hs0] using Submodule.smul_mem _ s⁻¹ hmem

omit [Finite G] [Finite G'] in
/-- **A low bottom from a small cone**, over the integers. -/
theorem exists_blockBottom_le_int {G G' : Type*} [Finite G] [Finite G'] {σ : G → ι} {σ' : G' → ι'}
    {q : G → ℚ} {q' : G' → ℚ} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} {φ : G → G' → ℤ → ℤ}
    (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hφ : ∀ x y n, n < 0 → φ x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (hφs : IsSummable φ Flavour.infinity.levels)
    (hchain : ∀ v, levelMap c' Flavour.infinity.levels (levelMap φ Flavour.infinity.levels v) =
      levelMap φ Flavour.infinity.levels (levelMap c Flavour.infinity.levels v))
    (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y) (hσ' : ∀ x y n, c' x y n ≠ 0 → σ' x = σ' y)
    {d : ι → ℚ} {d' : ι' → ℚ} (h : ∀ b, IsBlockBottom c σ q b (d b))
    (h' : ∀ b, IsBlockBottom c' σ' q' b (d' b)) {E r : ℚ} (hE : ∀ b, d b ≤ E)
    (hdeg : ∀ x y n, φ x y n ≠ 0 → q' y ≤ q x + r + 2 * n)
    {n : ℕ} (hn : HasHatRankLE (castCoeff (ZMod 2) (coneCoeff c c' φ)) n)
    (hι : n < Fintype.card ι) : ∃ b, d' b ≤ E + r := by
  have hs := isSummable_of_isBlockBottom hσ h Flavour.infinity.levels
  have hs' := isSummable_of_isBlockBottom hσ' h' Flavour.infinity.levels
  obtain ⟨z, hz, hzE, hind, hU⟩ := exists_bottom_cycles hc hσ h hE
  obtain ⟨i, hi⟩ := exists_image_infinite_order hc hc' hφ hsq hsq'
    (levelMap_plus_comm hc hc' hφ hs hs' hφs hchain) hn hι (z := fun b => plusProjection ℤ G (z b))
    (fun b => by rw [← plusProjection_levelMap hc hs, hz, map_zero]) hind hU
  refine exists_bottom_le_of_isFreeInPlus hc' hσ' h' hφs hdeg (hzE i)
    (by rw [hchain, hz, map_zero]) fun s hs0 hmem => hi s hs0 ?_
  rwa [plusProjection_levelMap hφ hφs] at hmem

end FloerTheory.Poincare

end
