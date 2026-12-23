/-
The short exact sequences and exact triangles of the flavours at a vertex.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex

/-!
# The flavours at a vertex

The chains of all flavours at vertices with one diagram, one path and one `Spin^c` structure are
related by the two short exact sequences of chain complexes over `F₂[U]`, and so their Floer
groups by exact triangles; the reduced group is the kernel and the cokernel of a large power
of `U`.

## Main definitions and results

* `FloerTheory.VertexSequences.withFlavour`: the vertex with the same data for another flavour.
* `FloerTheory.VertexSequences.X_smul_class`: `U` on a class is `chainU` on the cycle.
* `FloerTheory.VertexSequences.exact_hat_plus`: `0 → CF-hat → CF⁺ → CF⁺ → 0`.
* `FloerTheory.VertexSequences.exact_minus_infinity_plus`: `0 → CF⁻ → CF^∞ → CF⁺ → 0`.
* `FloerTheory.VertexSequences.exists_triangle_hat_plus`,
  `FloerTheory.VertexSequences.exists_triangle_reduced`: the exact triangles, with `HF_red`.
* `FloerTheory.VertexSequences.exists_sphere_vertices`: vertices of all four flavours on one diagram
  of the sphere that meet the hypotheses and have chains.
-/

open scoped Manifold ContDiff Polynomial

open Polynomial HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  HeegaardFloer.PolynomialHomology

namespace FloerTheory.VertexSequences

section Levels

variable {R : Type*} [CommRing R] {G : Type*} {L L' L'' : Set ℤ}

variable (R G) in
open Classical in
/-- The shift of the levels by `e`, from the levels in `L` to those in `L'`: the basis element
`[x, i]` goes to `[x, i + e]` when `i + e` is in `L'`, and to zero otherwise. -/
noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- The coordinates of the shift of a chain. -/
theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

open Classical in
/-- The coordinates of a chain shifted twice. -/
private theorem levelShift_levelShift_apply (e e' : ℤ) (v : G × L →₀ R) (x : G) (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' then
        if h : (k : ℤ) - e' - e ∈ L then v (x, ⟨(k : ℤ) - e' - e, h⟩) else 0
      else 0 := by
  rw [levelShift_apply]
  by_cases h : (k : ℤ) - e' ∈ L'
  · rw [dif_pos h, if_pos h]
    exact levelShift_apply e v x ⟨(k : ℤ) - e', h⟩
  · rw [dif_neg h, if_neg h]

/-- Multiplication by `U` is the shift of the levels by `-1`. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G] {c : G → G → ℤ → R}
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun q : G × L =>
      Finsupp.single q (c x q.1 ((i : ℤ) - q.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp => ?_
    · intro p _ q _ h
      have h' := Prod.ext_iff.1 h
      exact Prod.ext h'.1 (Subtype.ext h'.2)
    · refine ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun h0 =>
        (Function.mem_support.1 hp) ?_⟩⟩
      exact (congrArg (Finsupp.single p) h0).trans (Finsupp.single_zero p)
  have hv : (finsum fun q : G × L =>
      Finsupp.single q (c x q.1 ((i : ℤ) - q.2)) : G × L →₀ R) (y, k) =
        c x y ((i : ℤ) - k) := by
    refine (AddMonoidHom.map_finsum
      (Finsupp.applyAddHom (y, k) : (G × L →₀ R) →+ R) hs).trans ?_
    refine (finsum_eq_single _ (y, k) fun q hq => ?_).trans ?_
    · change (Finsupp.single q (c x q.1 ((i : ℤ) - q.2)) : G × L →₀ R) (y, k) = 0
      exact Finsupp.single_eq_of_ne hq.symm
    · change (Finsupp.single (y, k) (c x y ((i : ℤ) - k)) : G × L →₀ R) (y, k) = _
      exact Finsupp.single_eq_same
  change Finsupp.linearCombination R (fun p : G × L => finsum fun q : G × L =>
    Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2))) (Finsupp.single (x, i) r) (y, k) = _
  rw [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  exact congrArg (fun z => r * z) hv

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite {c : G → G → ℤ → R} (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (L : Set ℤ) (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- On levels that are bounded below the sums of the differential are finite. -/
private theorem finite_of_bddBelow {c : G → G → ℤ → R} (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hL : BddBelow L) (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨b, hb⟩ := hL
  exact (Set.finite_Icc b i).subset fun k hk =>
    ⟨hb hk.1, not_lt.1 fun h => hk.2 (hneg x y _ (by omega))⟩

/-- The levels of hat and of `+` are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨⟨0, fun i (hi : i = 0) => hi.ge⟩, ⟨0, fun i (hi : 0 ≤ i) => hi⟩⟩

/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G] {c : G → G → ℤ → R}
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (h : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_apply]
    by_cases hi : (i : ℤ) + e ∈ L'
    · have hs : levelShift R G e L L' (Finsupp.single (x, i) r) =
          Finsupp.single (x, (⟨(i : ℤ) + e, hi⟩ : L')) r := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, levelDifferential_single_apply (c := c) hfin']
      by_cases hk : (k : ℤ) - e ∈ L
      · rw [dif_pos hk, levelDifferential_single_apply (c := c) hfin]
        have hn : (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k := by omega
        exact congrArg (fun n => r * c x y n) hn
      · rw [dif_neg hk]
        have hlt := (h i i.2 k k.2).resolve_left fun h' => hk (h'.2 hi)
        have h0 : c x y ((i : ℤ) + e - k) = 0 := hneg _ _ _ (by omega)
        exact ((congrArg (fun z => r * z) h0).trans (mul_zero r)).symm
    · have hs : levelShift R G e L L' (Finsupp.single (x, i) r) = 0 := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_neg hi, smul_zero]
      rw [hs, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hk : (k : ℤ) - e ∈ L
      · rw [dif_pos hk, levelDifferential_single_apply (c := c) hfin]
        have hlt := (h i i.2 k k.2).resolve_left fun h' => hi (h'.1 hk)
        have h0 : c x y ((i : ℤ) - ((k : ℤ) - e)) = 0 := hneg _ _ _ (by omega)
        exact (congrArg (fun z => r * z) h0).trans (mul_zero r)
      · rw [dif_neg hk]

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] {c : G → G → ℤ → R} (f : Flavour)
    (hfin : ∀ x y, ∀ i ∈ f.levels, {k | k ∈ f.levels ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  have hL : f.levels.OrdConnected := by
    rcases f.levels_eq with h | h | h | h <;> rw [h] <;> infer_instance
  have hlev : ∀ i ∈ f.levels, ∀ k ∈ f.levels,
      (k - -1 ∈ f.levels ↔ i + -1 ∈ f.levels) ∨ i + -1 < k := fun i hi k hk => by
    by_cases hik : i + -1 < k
    · exact Or.inr hik
    · exact Or.inl (iff_of_true (hL.out hk hi ⟨by omega, by omega⟩)
        (hL.out hk hi ⟨by omega, by omega⟩))
  have h : levelShift R G (-1) f.levels f.levels ∘ₗ levelDifferential c f.levels =
      levelDifferential c f.levels ∘ₗ levelShift R G (-1) f.levels f.levels :=
    LinearMap.ext fun v => levelShift_levelDifferential (c := c) hfin hfin hneg (-1) hlev v
  rw [lowerLevel_eq]
  exact h

/-- The inclusion of a smaller set of levels is injective. -/
theorem levelShift_zero_injective (h : L ⊆ L') :
    Function.Injective (levelShift R G 0 L L') := by
  intro v w e
  refine Finsupp.ext fun ⟨x, j⟩ => ?_
  have he := DFunLike.congr_fun e (x, (⟨j, h j.2⟩ : L'))
  simpa [levelShift_apply] using he

/-- A shift onto levels that all come from levels of the source is onto. -/
theorem levelShift_surjective {e : ℤ} (h : ∀ k ∈ L', k - e ∈ L) :
    Function.Surjective (levelShift R G e L L') := by
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | single p r =>
    obtain ⟨x, k⟩ := p
    refine ⟨Finsupp.single (x, ⟨(k : ℤ) - e, h k k.2⟩) r, ?_⟩
    have hk : ((k : ℤ) - e) + e ∈ L' := by simp
    simp only [levelShift, Finsupp.linearCombination_single, dif_pos hk, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    congr 2
    exact Subtype.ext (sub_add_cancel _ _)

/-- The image of the levels `L` in `L'` is exactly what a shift kills, when the shift sends the
levels in `L` outside the target and the others into it. -/
theorem range_levelShift_zero {e : ℤ} (he : ∀ i ∈ L', i + e ∈ L'' ↔ i ∉ L) :
    LinearMap.range (levelShift R G 0 L L') = LinearMap.ker (levelShift R G e L' L'') := by
  classical
  refine le_antisymm ?_ fun v hv => ⟨levelShift R G 0 L' L v, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine LinearMap.mem_ker.2 (Finsupp.ext fun ⟨x, k⟩ => ?_)
    rw [levelShift_levelShift_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with h₁ h₂
    · refine absurd ?_ ((he _ h₁).1 (by simp))
      simpa using h₂
    all_goals rfl
  · refine Finsupp.ext fun ⟨x, k⟩ => ?_
    rw [levelShift_levelShift_apply]
    by_cases hk : (k : ℤ) ∈ L
    · rw [if_pos (by simpa using hk), dif_pos (by simp)]
      simp
    · rw [if_neg (by simpa using hk)]
      have hv' := DFunLike.congr_fun (LinearMap.mem_ker.1 hv)
        (x, (⟨(k : ℤ) + e, (he _ k.2).2 hk⟩ : L''))
      simpa [levelShift_apply, eq_comm] using hv'

/-- `U [x, i] = [x, i - 1]` on the span of pairs, or zero. -/
theorem lowerLevel_single (x : G) (i : L) :
    (∀ h : (i : ℤ) - 1 ∈ L,
      lowerLevel R G L (Finsupp.single (x, i) 1) = Finsupp.single (x, ⟨(i : ℤ) - 1, h⟩) 1) ∧
      ((i : ℤ) - 1 ∉ L → lowerLevel R G L (Finsupp.single (x, i) 1) = 0) := by
  classical
  exact ⟨fun h => by
      simp only [lowerLevel, Finsupp.linearCombination_single, one_smul, dif_pos h],
    fun h => by simp only [lowerLevel, Finsupp.linearCombination_single, one_smul, dif_neg h]⟩

/-- The map between two sets of levels that keeps the level commutes with `U` when a level kept
after lowering was kept before. -/
theorem levelShift_zero_comp_lowerLevel
    (h : ∀ k ∈ L', k + 1 ∈ L → (k ∈ L ↔ k + 1 ∈ L')) :
    levelShift R G 0 L L' ∘ₗ lowerLevel R G L = lowerLevel R G L' ∘ₗ levelShift R G 0 L L' := by
  classical
  refine LinearMap.ext fun v => Finsupp.ext fun ⟨x, k⟩ => ?_
  simp only [LinearMap.comp_apply, lowerLevel_eq, levelShift_levelShift_apply, sub_zero,
    sub_neg_eq_add]
  by_cases hk : (k : ℤ) + 1 ∈ L
  · simp only [h k k.2 hk, dif_pos hk]
  · simp [hk]

end Levels

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {f : Flavour}

/-- The vertex with the diagram, the path and the `Spin^c` structure of a given one for a flavour
for which its diagram is admissible. -/
abbrev withFlavour (n : FloerVertex X f s) (g : Flavour)
    (h : n.diagram.IsAdmissibleFor g s) : FloerVertex X g s :=
  { diagram := n.diagram, path := n.path, inclusion_basepoint := n.inclusion_basepoint,
    isAdmissible := h, mem_generic := n.mem_generic }

/-- Admissibility is one condition for hat and `+`, and one for `-` and `∞`. -/
theorem isAdmissibleFor_iff (n : FloerVertex X f s) :
    (n.diagram.IsAdmissibleFor Flavour.hat s ↔ n.diagram.IsAdmissibleFor Flavour.plus s) ∧
      (n.diagram.IsAdmissibleFor Flavour.minus s ↔
        n.diagram.IsAdmissibleFor Flavour.infinity s) := by
  have hH : (-1 : ℤ) ∉ Flavour.hat.levels := fun h => by
    have : (-1 : ℤ) = 0 := h
    omega
  have hP : (-1 : ℤ) ∉ Flavour.plus.levels := fun h => by
    have : (0 : ℤ) ≤ -1 := h
    omega
  have hM : (-1 : ℤ) ∈ Flavour.minus.levels := show (-1 : ℤ) < 0 by norm_num
  have hI : (-1 : ℤ) ∈ Flavour.infinity.levels := trivial
  constructor <;> constructor <;> intro h
  · exact ⟨fun h' => absurd h' hP, fun _ => h.2 hH⟩
  · exact ⟨fun h' => absurd h' hH, fun _ => h.2 hP⟩
  · exact ⟨fun _ => h.1 hM, fun h' => absurd hI h'⟩
  · exact ⟨fun _ => h.1 hI, fun h' => absurd hM h'⟩

/-- A diagram admissible for `-` is admissible for `+`: strong admissibility is weak. -/
theorem isAdmissibleFor_plus_of_minus (n : FloerVertex X f s)
    (h : n.diagram.IsAdmissibleFor Flavour.minus s) :
    n.diagram.IsAdmissibleFor Flavour.plus s := by
  refine ⟨fun h' => absurd h' (show ¬(0 : ℤ) ≤ -1 by norm_num), fun _ φ hφ hne hk => ?_⟩
  have hs := h.1 (show (-1 : ℤ) < 0 by norm_num)
  refine ⟨by simpa using hs φ hφ hne 0 (by simpa using hk), ?_⟩
  obtain ⟨y, hy, hy'⟩ := hne
  obtain ⟨q, hq, hq'⟩ := hs (fun y => -φ y)
    (HeegaardFloer.isPeriodicDomain_neg hφ) ⟨y, hy, neg_ne_zero.2 hy'⟩ 0
    (by simpa using hk.neg)
  exact ⟨q, hq, by simpa using hq'⟩

/-- The coefficient of `[y, i - k]` in the differential of `[x, i]` at a vertex. -/
noncomputable abbrev coefficient (n : FloerVertex X f s) (x y : n.diagram.spinGenerators s)
    (k : ℤ) : ZMod 2 :=
  levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
    n.diagram.basepoint n.path x.1.1 y.1.1 k

/-- The chains of a vertex are finitely many generators at each level. -/
theorem finite_spinGenerators (n : FloerVertex X f s) : Finite (n.diagram.spinGenerators s) :=
  have := AnalyticBridge.finite_generator n.diagram
  inferInstance

/-- No disc is counted at a negative multiplicity. -/
theorem coefficient_of_neg (n : FloerVertex X f s) (x y : n.diagram.spinGenerators s) (k : ℤ)
    (hk : k < 0) : coefficient n x y k = 0 :=
  if_pos hk

/-- For hat and `+` the variable commutes with the differential at every vertex. -/
theorem commute_chainU (n : FloerVertex X f s) (hf : f = Flavour.hat ∨ f = Flavour.plus) :
    Commute n.chainU n.chainDifferential := by
  have := finite_spinGenerators n
  obtain rfl | rfl := hf
  · exact commute_lowerLevel (c := coefficient n) _ (fun x y i _ =>
      finite_of_bddBelow (c := coefficient n) (coefficient_of_neg n) bddBelow_levels.1 x y i)
      (coefficient_of_neg n)
  · exact commute_lowerLevel (c := coefficient n) _ (fun x y i _ =>
      finite_of_bddBelow (c := coefficient n) (coefficient_of_neg n) bddBelow_levels.2 x y i)
      (coefficient_of_neg n)

/-- With finitely many multiplicities the variable commutes with the differential in every
flavour. -/
theorem commute_chainU_of_finite (n : FloerVertex X f s)
    (hc : ∀ x y, {k | coefficient n x y k ≠ 0}.Finite) :
    Commute n.chainU n.chainDifferential := by
  have := finite_spinGenerators n
  exact commute_lowerLevel f (fun x y i _ => finite_of_finite (c := coefficient n) hc _ x y i)
    (coefficient_of_neg n)

/-- `U [x, i] = [x, i - 1]` where `i - 1` is a level, and zero otherwise. -/
theorem chainU_single (n : FloerVertex X f s) (x : n.diagram.spinGenerators s) (i : f.levels) :
    (∀ h : (i : ℤ) - 1 ∈ f.levels,
      n.chainU (Finsupp.single (x, i) 1) = Finsupp.single (x, ⟨(i : ℤ) - 1, h⟩) 1) ∧
      ((i : ℤ) - 1 ∉ f.levels → n.chainU (Finsupp.single (x, i) 1) = 0) :=
  lowerLevel_single x i

/-- The action of the variable on the Floer group at a vertex is `chainU` on cycles. -/
theorem X_smul_class (n : FloerVertex X f s) (h : Commute n.chainU n.chainDifferential)
    (v : n.Chains) (hv : n.chainDifferential v = 0) :
    (Polynomial.X : (ZMod 2)[X]) • (cycleClass h v hv : n.floerGroup) =
      cycleClass h (n.chainU v) (by simpa using pow_apply_cycle h hv 1) :=
  FloerAnalysis.PolynomialHomology.X_smul_cycleClass h v hv

/-- **The sequence `0 → CF-hat → CF⁺ → CF⁺ → 0` at a vertex**: the inclusion of the level zero is
injective, its image is the kernel of `U`, which is onto, and both are maps of complexes over
`F₂[U]`. -/
theorem exact_hat_plus (n : FloerVertex X Flavour.plus s)
    (h : n.diagram.IsAdmissibleFor Flavour.hat s) :
    Function.Injective (levelShift (ZMod 2) (n.diagram.spinGenerators s) 0 Flavour.hat.levels
      Flavour.plus.levels : (withFlavour n Flavour.hat h).Chains →ₗ[ZMod 2] n.Chains) ∧
    LinearMap.range (levelShift (ZMod 2) (n.diagram.spinGenerators s) 0 Flavour.hat.levels
      Flavour.plus.levels) = LinearMap.ker n.chainU ∧ Function.Surjective n.chainU ∧
    IsEquivariantChainMap (withFlavour n Flavour.hat h).chainU
      (withFlavour n Flavour.hat h).chainDifferential n.chainU n.chainDifferential
      (levelShift (ZMod 2) (n.diagram.spinGenerators s) 0 Flavour.hat.levels
        Flavour.plus.levels) ∧
    IsEquivariantChainMap n.chainU n.chainDifferential n.chainU n.chainDifferential n.chainU := by
  have := finite_spinGenerators n
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have hsub : Flavour.hat.levels ⊆ Flavour.plus.levels := fun i hi => by
    simp only [mH, mP] at hi ⊢; omega
  have hU : n.chainU = levelShift (ZMod 2) (n.diagram.spinGenerators s) (-1)
      Flavour.plus.levels Flavour.plus.levels := lowerLevel_eq
  refine ⟨levelShift_zero_injective hsub, ?_, ?_, ⟨?_, ?_⟩, rfl,
    (commute_chainU n (Or.inr rfl)).eq⟩
  · rw [hU]
    exact range_levelShift_zero fun i hi => by simp only [mH, mP] at hi ⊢; omega
  · rw [hU]
    exact levelShift_surjective fun k hk => by simp only [mP] at hk ⊢; omega
  · exact levelShift_zero_comp_lowerLevel fun k hk h' => by simp only [mH, mP] at *; omega
  · exact LinearMap.ext (levelShift_levelDifferential (c := coefficient n)
      (fun x y i _ => finite_of_bddBelow (coefficient_of_neg n) bddBelow_levels.1 x y i)
      (fun x y i _ => finite_of_bddBelow (coefficient_of_neg n) bddBelow_levels.2 x y i)
      (coefficient_of_neg n) 0 fun i hi k hk => by simp only [mH, mP] at hi hk ⊢; omega)

/-- **The sequence `0 → CF⁻ → CF^∞ → CF⁺ → 0` at a vertex**: `CF⁻` is the subcomplex of `CF^∞`
of the negative levels, `CF⁺` the quotient, and both maps are maps of complexes over `F₂[U]`. -/
theorem exact_minus_infinity_plus (n : FloerVertex X Flavour.infinity s)
    (hc : ∀ x y, {k | coefficient n x y k ≠ 0}.Finite)
    (hM : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hP : n.diagram.IsAdmissibleFor Flavour.plus s) :
    Function.Injective (levelShift (ZMod 2) (n.diagram.spinGenerators s) 0 Flavour.minus.levels
      Flavour.infinity.levels : (withFlavour n Flavour.minus hM).Chains →ₗ[ZMod 2] n.Chains) ∧
    LinearMap.range (levelShift (ZMod 2) (n.diagram.spinGenerators s) 0 Flavour.minus.levels
      Flavour.infinity.levels) = LinearMap.ker (levelShift (ZMod 2) (n.diagram.spinGenerators s) 0
        Flavour.infinity.levels Flavour.plus.levels) ∧
    Function.Surjective (levelShift (ZMod 2) (n.diagram.spinGenerators s) 0 Flavour.infinity.levels
      Flavour.plus.levels : n.Chains →ₗ[ZMod 2] (withFlavour n Flavour.plus hP).Chains) ∧
    IsEquivariantChainMap (withFlavour n Flavour.minus hM).chainU
      (withFlavour n Flavour.minus hM).chainDifferential n.chainU n.chainDifferential
      (levelShift (ZMod 2) (n.diagram.spinGenerators s) 0 Flavour.minus.levels
        Flavour.infinity.levels) ∧
    IsEquivariantChainMap n.chainU n.chainDifferential (withFlavour n Flavour.plus hP).chainU
      (withFlavour n Flavour.plus hP).chainDifferential
      (levelShift (ZMod 2) (n.diagram.spinGenerators s) 0 Flavour.infinity.levels
        Flavour.plus.levels) := by
  have := finite_spinGenerators n
  have mM : ∀ i : ℤ, i ∈ Flavour.minus.levels ↔ i < 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have mI : ∀ i : ℤ, i ∈ Flavour.infinity.levels := fun _ => trivial
  have hfin := fun (g : Flavour) x y i (_ : i ∈ g.levels) =>
    finite_of_finite (c := coefficient n) hc g.levels x y i
  refine ⟨levelShift_zero_injective fun i _ => mI i,
    range_levelShift_zero fun i _ => by simp only [mM, mP]; omega,
    levelShift_surjective fun k _ => mI _, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact levelShift_zero_comp_lowerLevel fun k _ h' => by
      simp only [mM] at h' ⊢; simp only [mI, iff_true]; omega
  · exact LinearMap.ext (levelShift_levelDifferential (hfin _) (hfin _) (coefficient_of_neg n) 0
      fun i hi k _ => by simp only [mM] at hi ⊢; simp only [mI, iff_true]; omega)
  · exact levelShift_zero_comp_lowerLevel fun k hk _ => by
      simp only [mP] at hk ⊢; simp only [mI, true_iff]; omega
  · exact LinearMap.ext (levelShift_levelDifferential (hfin _) (hfin _) (coefficient_of_neg n) 0
      fun i _ k hk => by simp only [mP] at hk ⊢; simp only [mI, true_iff]; omega)

/-- **The triangle `ĤF → HF⁺ → HF⁺ → ĤF` at a vertex**, the middle map being `U`, when the
differential squares to zero. -/
theorem exists_triangle_hat_plus (n : FloerVertex X Flavour.plus s)
    (h : n.diagram.IsAdmissibleFor Flavour.hat s)
    (hsq : n.chainDifferential ∘ₗ n.chainDifferential = 0) :
    ∃ (i : (withFlavour n Flavour.hat h).floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup)
      (k : n.floerGroup →ₗ[(ZMod 2)[X]] (withFlavour n Flavour.hat h).floerGroup),
      Function.Exact i (fun v => (Polynomial.X : (ZMod 2)[X]) • v) ∧
        Function.Exact (fun v => (Polynomial.X : (ZMod 2)[X]) • v) k ∧ Function.Exact k i := by
  have := finite_spinGenerators n
  exact exists_exact_hat_plus (c := coefficient n) (coefficient_of_neg n) hsq

/-- **The triangle `HF⁻ → HF^∞ → HF⁺ → HF⁻` and the reduced group at a vertex**: the kernel of a
large power of `U` on `HF⁻` is that of the map to `HF^∞`, and its image on `HF⁺` is the image of
`HF^∞`, so that the connecting map identifies the cokernel on `+` with the kernel on `-`. -/
theorem exists_triangle_reduced (n : FloerVertex X Flavour.infinity s)
    (hc : ∀ x y, {k | coefficient n x y k ≠ 0}.Finite)
    (hsq : n.chainDifferential ∘ₗ n.chainDifferential = 0)
    (hM : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hP : n.diagram.IsAdmissibleFor Flavour.plus s) :
    ∃ (i : (withFlavour n Flavour.minus hM).floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup)
      (p : n.floerGroup →ₗ[(ZMod 2)[X]] (withFlavour n Flavour.plus hP).floerGroup)
      (k : (withFlavour n Flavour.plus hP).floerGroup →ₗ[(ZMod 2)[X]]
        (withFlavour n Flavour.minus hM).floerGroup)
      (N : ℕ), Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
      ∀ m ≥ N, (∀ v, (Polynomial.X : (ZMod 2)[X]) ^ m • v = 0 ↔ i v = 0) ∧
        (∀ w, (∃ v, (Polynomial.X : (ZMod 2)[X]) ^ m • v = w) ↔ ∃ u, p u = w) := by
  have := finite_spinGenerators n
  exact exists_reduced (c := coefficient n) hc (coefficient_of_neg n) hsq

/-- Without circles nothing is counted at a vertex. -/
theorem coefficient_eq_zero (n : FloerVertex X f s) (h0 : n.diagram.genus = 0)
    (x y : n.diagram.spinGenerators s) (k : ℤ) : coefficient n x y k = 0 := by
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      (m : ℕ), m = 0 → ∀ (a b : Fin m → Set S) (u v : SymmetricProductSpace S m)
      (φ : WhitneyClass (torus a) (torus b) u v),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
    rintro S _ _ _ _ _ rfl a b u v φ h
    have := SphereDiagram.subsingleton_symmetricProduct S
    exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
  unfold coefficient levelCount
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      key n.diagram.Surface _ (by omega) _ _ _ _ φ h.1

/-- The hypotheses of the sequences and triangles hold on the sphere: vertices of all four
flavours on one diagram, with a generator, finitely many multiplicities and square zero. -/
theorem exists_sphere_vertices :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n : FloerVertex X Flavour.infinity s) (p : FloerVertex X Flavour.plus s),
      (n.diagram.spinGenerators s).Nonempty ∧ p.diagram = n.diagram ∧
      (∀ x y, {k | coefficient n x y k ≠ 0}.Finite) ∧
      n.chainDifferential ∘ₗ n.chainDifferential = 0 ∧
      p.chainDifferential ∘ₗ p.chainDifferential = 0 ∧
      n.diagram.IsAdmissibleFor Flavour.minus s ∧ n.diagram.IsAdmissibleFor Flavour.plus s ∧
      p.diagram.IsAdmissibleFor Flavour.hat s := by
  obtain ⟨X, s, n, h0, hne, -⟩ := SphereDiagram.exists_vertex
  have hI : n.diagram.IsAdmissibleFor Flavour.infinity s :=
    (isAdmissibleFor_iff n).2.1 n.isAdmissible
  have hP : n.diagram.IsAdmissibleFor Flavour.plus s :=
    isAdmissibleFor_plus_of_minus n n.isAdmissible
  have hd : ∀ (g : Flavour) (h : n.diagram.IsAdmissibleFor g s),
      (withFlavour n g h).chainDifferential = 0 := fun g _ =>
    SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram h0 n.path _ g.levels
  refine ⟨X, s, withFlavour n _ hI, withFlavour n _ hP, hne, rfl, fun x y => ?_, ?_, ?_,
    n.isAdmissible, hP, (isAdmissibleFor_iff n).1.2 hP⟩
  · simp [coefficient_eq_zero (withFlavour n _ hI) h0]
  · rw [hd _ hI]; exact LinearMap.comp_zero _
  · rw [hd _ hP]; exact LinearMap.comp_zero _

end FloerTheory.VertexSequences
