import Canon.Lemmas.KhovanovRozansky.ShiftZero
import Canon.Lemmas.KhovanovRozansky.ForgetBijective

/-!
# Maps of homology induced by maps of marked complexes

When every component without crossings is marked, erasing the marks is bijective on classes, so
a morphism of marked complexes, of any three shifts, induces exactly one map of link homology.
More generally it induces one as soon as the cycles of the marked diagram cover the classes and
the cycles over zero go to zero, and only one if they cover them.  Morphisms that differ by a null
homotopic map induce the same map.

## Main results

* `KhovanovRozansky.DiscMatching.existsUnique_induces`: existence and uniqueness.
* `KhovanovRozansky.DiscMatching.exists_induces`: existence from lifts.
* `KhovanovRozansky.DiscMatching.Induces.eq`: uniqueness.
* `KhovanovRozansky.DiscMatching.Induces.of_isNullHomotopic`: invariance under homotopy.
-/

noncomputable section

open MatrixFactorization
open scoped DirectSum

namespace KhovanovRozansky.DiscMatching

variable {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y} {n : ℕ} {p : ZMod 2}
  {q : ℤ} {g g' : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

/-- A difference of chains of one tridegree has that tridegree. -/
theorem hasTridegree_sub_smul {m : LinkMarking X} {ε : ZMod 2} {i j : ℤ} {v w : m.Chain n}
    (hv : m.HasTridegree n ε i j v) (hw : m.HasTridegree n ε i j w) (c : ℚ) :
    m.HasTridegree n ε i j (v - c • w) := by
  classical
  intro γ a ha
  rw [Finsupp.sub_apply, Finsupp.smul_apply] at ha
  rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ ha) with h | h
  · exact hv γ a h
  · exact hw γ a (MvPolynomial.support_smul h)

/-- The image of a cycle under a morphism of marked complexes of any shifts is one. -/
theorem isCycle_map_shift {k : ℤ} (hg : L.marking.IsChainMap n L.marking' p k q g) {ε : ZMod 2}
    {i j : ℤ} {v : L.marking.Chain n} (hv : L.marking.IsCycle n ε i j v) :
    L.marking'.IsCycle n (ε + p) (i + k) (j + q) (g v) := by
  obtain ⟨K, h₂, -, h₃, hK⟩ := hg
  obtain ⟨ht, hd, u, hu⟩ := hv
  refine ⟨h₂ ε i j v ht, by rw [h₃, hd, map_zero, smul_zero], ?_⟩
  have h := hK v
  rw [hd, map_zero, smul_zero, add_zero, ← hu, sub_eq_iff_eq_add] at h
  have hs : paritySign p * paritySign p = 1 := by simp only [paritySign]; split_ifs <;> rfl
  refine ⟨K v + ((k.negOnePow : ℤ) * paritySign p) • g u, ?_⟩
  rw [h, map_add, map_zsmul, h₃, smul_smul, mul_assoc, hs, mul_one]

/-- The image of a cycle under a morphism of marked complexes is one. -/
theorem isCycle_map (hg : L.marking.IsChainMap n L.marking' p 0 q g) {ε : ZMod 2} {i j : ℤ}
    {v : L.marking.Chain n} (hv : L.marking.IsCycle n ε i j v) :
    L.marking'.IsCycle n (ε + p) i (j + q) (g v) := by
  simpa only [add_zero] using isCycle_map_shift hg hv

/-- A class that a chain represents in one parity lies in that part of the homology. -/
theorem exists_parityInclusion_eq {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking X).Chain n}
    {z : linkHomology n X.1 X.2 i j} (h : Represents n X ε i j v z) :
    ∃ y, parityInclusion n X i j ε y = z :=
  let ⟨_, _, _, hc⟩ := h
  ⟨_, hc⟩

/-- The two parts of the homology inject. -/
theorem parityInclusion_injective (ε : ZMod 2) (i j : ℤ) :
    Function.Injective (parityInclusion n X i j ε) := by
  fin_cases ε
  · exact LinearMap.inl_injective
  · exact LinearMap.inr_injective

/-- The classes over cycles span when every cycle of the minimal marking lifts. -/
theorem span_isCycleOver_eq_top (hlift : ∀ ε i j v, (minimalMarking X).IsCycle n ε i j v →
      ∃ u, L.marking.IsCycle n ε i j u ∧ L.marking.forget n u = v) (i j : ℤ) :
    Submodule.span ℚ {z | ∃ ε u, L.IsCycleOver n ε i j u z} = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨v, hv, hz₀⟩ := exists_isCycle_represents (n := n) (X := X) (ε := 0) z.1
  obtain ⟨w, hw, hz₁⟩ := exists_isCycle_represents (n := n) (X := X) (ε := 1) z.2
  obtain ⟨u, ⟨h₁, h₂, h₃⟩, rfl⟩ := hlift _ _ _ _ hv
  obtain ⟨u', ⟨h₁', h₂', h₃'⟩, rfl⟩ := hlift _ _ _ _ hw
  rw [show z = parityInclusion n X i j 0 z.1 + parityInclusion n X i j 1 z.2 from
    Prod.ext (add_zero _).symm (zero_add _).symm]
  exact add_mem (Submodule.subset_span ⟨0, u, h₁, h₂, h₃, hz₀⟩)
    (Submodule.subset_span ⟨1, u', h₁', h₂', h₃', hz₁⟩)

/-- The classes over cycles span when every component without crossings is marked. -/
theorem span_isCycleOver_of_marked (hm : ∀ l, 0 < L.marking.loopMarks l) (i j : ℤ) :
    Submodule.span ℚ {z | ∃ ε u, L.IsCycleOver n ε i j u z} = ⊤ :=
  span_isCycleOver_eq_top (fun _ _ _ _ => LinkMarking.exists_isCycle_forget_eq hm) i j

/-- A morphism of marked complexes of any shifts under which the cycles over zero go to zero
induces a map of homology of the same shifts, if every cycle of the minimal marking lifts. -/
theorem exists_induces_of_lift {k : ℤ} (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hg : L.marking.IsChainMap n L.marking' p k q g)
    (hlift : ∀ ε i j v, (minimalMarking X).IsCycle n ε i j v →
      ∃ u, L.marking.IsCycle n ε i j u ∧ L.marking.forget n u = v)
    (hzero : ∀ ε i j v, L.IsCycleOver n ε i j v 0 →
      KhovanovRozansky.Represents n Y (ε + p) (i + k) (j + q) (L.marking'.forget n (g v)) 0) :
    ∃ φ, GradedModule.IsHomogeneous φ (k, q) ∧ L.Induces n p k q g φ := by
  classical
  have hrep : ∀ {ε : ZMod 2} {i j : ℤ} {u : L.marking.Chain n},
      L.marking.IsCycle n ε i j u →
      ∃ z', Represents n Y (ε + p) (i + k) (j + q) (L.marking'.forget n (g u)) z' :=
    fun hu => exists_represents ((isCycle_map_shift hg hu).forget hm')
  -- the value at a class of one parity does not depend on the cycle over it
  have huniq : ∀ {ε : ZMod 2} {i j : ℤ} {u u' : L.marking.Chain n}
      {z : linkHomology n X.1 X.2 i j} {w w' : linkHomology n Y.1 Y.2 (i + k) (j + q)},
      L.IsCycleOver n ε i j u z → L.IsCycleOver n ε i j u' z →
      Represents n Y (ε + p) (i + k) (j + q) (L.marking'.forget n (g u)) w →
      Represents n Y (ε + p) (i + k) (j + q) (L.marking'.forget n (g u')) w' → w = w' := by
    rintro ε i j u u' z w w' ⟨t, d, ⟨x, hx⟩, r⟩ ⟨t', d', ⟨x', hx'⟩, r'⟩ hw hw'
    have h0 := hzero ε i j (u - (1 : ℚ) • u') ⟨hasTridegree_sub_smul t t' 1,
      by simp [d, d'], ⟨x - x', by simp [hx, hx']⟩,
      by simpa [sub_eq_add_neg] using r.add (r'.smul (-1))⟩
    have := hw.add (hw'.smul (-1))
    simp only [map_sub, one_smul] at h0
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at this
    exact sub_eq_zero.1 (this.eq h0)
  have hex : ∀ ε i j (y : (linkComplex n X.1 X.2 ε j).homology i), ∃ u w,
      L.IsCycleOver n ε i j u (parityInclusion n X i j ε y) ∧
      Represents n Y (ε + p) (i + k) (j + q) (L.marking'.forget n (g u)) w := fun ε i j y => by
    obtain ⟨v, hv, hy⟩ := exists_isCycle_represents y
    obtain ⟨u, hu, rfl⟩ := hlift _ _ _ _ hv
    obtain ⟨w, hw⟩ := hrep hu
    exact ⟨u, w, ⟨hu.1, hu.2.1, hu.2.2, hy⟩, hw⟩
  choose U W hU hW using hex
  have hadd : ∀ ε i j y y', W ε i j (y + y') = W ε i j y + W ε i j y' := fun ε i j y y' => by
    obtain ⟨t, d, ⟨x, hx⟩, r⟩ := hU ε i j y
    obtain ⟨t', d', ⟨x', hx'⟩, r'⟩ := hU ε i j y'
    refine huniq (hU ε i j (y + y')) (u' := U ε i j y - (-1 : ℚ) • U ε i j y') ?_
      (hW ε i j (y + y')) ?_
    · exact ⟨hasTridegree_sub_smul t t' _, by simp [d, d'], ⟨x + x', by simp [hx, hx']⟩,
        by simpa using r.add r'⟩
    · simpa using (hW ε i j y).add (hW ε i j y')
  have hsmul : ∀ ε i j (c : ℚ) y, W ε i j (c • y) = c • W ε i j y := fun ε i j c y => by
    obtain ⟨t, d, ⟨x, hx⟩, r⟩ := hU ε i j y
    refine huniq (hU ε i j (c • y)) (u' := c • U ε i j y) ?_ (hW ε i j (c • y)) ?_
    · refine ⟨fun γ a ha =>
          t γ a (MvPolynomial.support_smul (by rwa [Finsupp.smul_apply] at ha)),
        ?_, ⟨c • x, ?_⟩,
        by simpa using r.smul c⟩
      · rw [LinearMap.map_smul_of_tower, d, smul_zero]
      · rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hx]
    · simpa using (hW ε i j y).smul c
  let F (ε : ZMod 2) (i j : ℤ) : _ →ₗ[ℚ] _ :=
    { toFun := W ε i j, map_add' := hadd ε i j, map_smul' := hsmul ε i j }
  let φ₀ (a : ℤ × ℤ) : ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2) →ₗ[ℚ]
      ModuleCat.of ℚ (linkHomology n Y.1 Y.2 (a.1 + k) (a.2 + q)) :=
    (F 0 a.1 a.2).coprod (F 1 a.1 a.2)
  refine ⟨DirectSum.toModule ℚ _ _ fun a => DirectSum.lof ℚ (ℤ × ℤ)
      (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)) (a.1 + k, a.2 + q) ∘ₗ φ₀ a,
    fun a x => ?_, hg, fun ε i j u z hu => ?_⟩
  · rw [DirectSum.toModule_lof]
    exact ⟨φ₀ a x, rfl⟩
  · obtain ⟨w, hw⟩ := hrep ⟨hu.1, hu.2.1, hu.2.2.1⟩
    refine ⟨w, ?_, hw⟩
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    refine congrArg _ ?_
    obtain ⟨y, rfl⟩ := exists_parityInclusion_eq hu.2.2.2
    have key := huniq (hU ε i j y) hu (hW ε i j y) hw
    rw [← key]
    fin_cases ε
    · show F 0 i j y + F 1 i j 0 = _
      rw [map_zero, add_zero]
      rfl
    · show F 0 i j 0 + F 1 i j y = _
      rw [map_zero, zero_add]
      rfl

/-- A morphism of marked complexes of cohomological degree `0` under which the cycles over zero
go to zero induces a map of homology, if every cycle of the minimal marking lifts. -/
theorem exists_induces (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hg : L.marking.IsChainMap n L.marking' p 0 q g)
    (hlift : ∀ ε i j v, (minimalMarking X).IsCycle n ε i j v →
      ∃ u, L.marking.IsCycle n ε i j u ∧ L.marking.forget n u = v)
    (hzero : ∀ ε i j v, L.IsCycleOver n ε i j v 0 →
      KhovanovRozansky.Represents n Y (ε + p) i (j + q) (L.marking'.forget n (g v)) 0) :
    ∃ φ, GradedModule.IsHomogeneous φ (0, q) ∧ L.Induces n p 0 q g φ :=
  exists_induces_of_lift hm' hg hlift fun ε i j v hv => by
    rw [add_zero i]
    exact hzero ε i j v hv

/-- The cycles over zero go to zero. -/
theorem represents_zero_of_isCycleOver_zero {k : ℤ} (hm : ∀ l, 0 < L.marking.loopMarks l)
    (hm' : ∀ l, 0 < L.marking'.loopMarks l) (hg : L.marking.IsChainMap n L.marking' p k q g)
    {ε : ZMod 2} {i j : ℤ} {v : L.marking.Chain n} (hv : L.IsCycleOver n ε i j v 0) :
    KhovanovRozansky.Represents n Y (ε + p) (i + k) (j + q) (L.marking'.forget n (g v)) 0 := by
  have hcyc : L.marking.IsCycle n ε i j v := ⟨hv.1, hv.2.1, hv.2.2.1⟩
  obtain ⟨x, z, hz, hzd, hvz⟩ := LinkMarking.exists_eq_of_represents_zero hm hcyc hv.2.2.2
  obtain ⟨ht, hd, -⟩ := isCycle_map_shift hg hcyc
  obtain ⟨K, h₂, -, h₃, hK⟩ := hg
  have hs : paritySign p * paritySign p = 1 := by simp only [paritySign]; split_ifs <;> rfl
  have hk : ((k.negOnePow : ℤ) * k.negOnePow) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have he : g (L.marking.edgeDifferential n z) =
      (k.negOnePow : ℤ) • (L.marking'.edgeDifferential n (g z) -
        L.marking'.factorDifferential n (K z)) := by
    have h := hK z
    rw [hzd, map_zero, smul_zero, add_zero] at h
    rw [← h, sub_sub_cancel, smul_smul, hk, one_smul]
  refine represents_zero_of_eq
    (x := L.marking'.forget n (paritySign p • g x - (k.negOnePow : ℤ) • K z))
    (z := L.marking'.forget n ((k.negOnePow : ℤ) • g z)) (ht.forget hm') ?_
    ((?_ : L.marking'.HasTridegree n (ε + p) (i + k - 1) (j + q)
      ((k.negOnePow : ℤ) • g z)).forget hm') ?_ ?_
  · rw [← LinkMarking.forget_factorDifferential hm', hd, map_zero]
  · intro γ a ha
    rw [Finsupp.smul_apply] at ha
    have := h₂ ε (i - 1) j z hz γ a (MvPolynomial.support_smul ha)
    rwa [show i - 1 + k = i + k - 1 by ring] at this
  · rw [← LinkMarking.forget_factorDifferential hm', map_zsmul, h₃, hzd, map_zero, smul_zero,
      smul_zero, map_zero]
  · rw [← LinkMarking.forget_factorDifferential hm', ← LinkMarking.forget_edgeDifferential hm',
      ← map_add, hvz, map_add g, he]
    simp only [map_sub, map_zsmul, h₃, smul_smul, hs, one_smul, smul_sub]
    abel_nf

/-- A morphism of marked complexes induces one map of homology. -/
theorem Induces.eq (hm : ∀ l, 0 < L.marking.loopMarks l)
    {φ φ' : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    {k : ℤ} (h : L.Induces n p k q g φ) (h' : L.Induces n p k q g φ') : φ = φ' := by
  refine DirectSum.linearMap_ext ℚ fun ⟨i, j⟩ =>
    LinearMap.ext_on (span_isCycleOver_of_marked hm i j) ?_
  rintro z ⟨ε, v, hv⟩
  obtain ⟨z₁, e₁, r₁⟩ := h.2 ε i j v z hv
  obtain ⟨z₂, e₂, r₂⟩ := h'.2 ε i j v z hv
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e₁, e₂, r₁.eq r₂]

/-- When every component without crossings is marked, each morphism of marked complexes induces
exactly one map of homology. -/
theorem existsUnique_induces {k : ℤ} (hm : ∀ l, 0 < L.marking.loopMarks l)
    (hm' : ∀ l, 0 < L.marking'.loopMarks l) (hg : L.marking.IsChainMap n L.marking' p k q g) :
    ∃! φ, L.Induces n p k q g φ := by
  obtain ⟨φ, -, hφ⟩ := exists_induces_of_lift hm' hg
    (fun _ _ _ _ => LinkMarking.exists_isCycle_forget_eq hm)
    fun _ _ _ _ => represents_zero_of_isCycleOver_zero hm hm' hg
  exact ⟨φ, hφ, fun ψ hψ => Induces.eq hm hψ hφ⟩

/-- A null homotopic map that takes cycles to cycles takes them to chains of zero class. -/
theorem IsNullHomotopic.represents_zero {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hm' : ∀ l, 0 < L.marking'.loopMarks l) (hf : L.IsNullHomotopic n p f) {ε : ZMod 2}
    {i j : ℤ} {v : L.marking.Chain n} (hv : L.marking.IsCycle n ε i j v)
    (ht : L.marking'.HasTridegree n (ε + p) i (j + 0) (f v))
    (hd : L.marking'.factorDifferential n (f v) = 0) :
    KhovanovRozansky.Represents n Y (ε + p) i (j + 0) (L.marking'.forget n (f v)) 0 := by
  obtain ⟨η, K, -, hη, hηd, -, -, h⟩ := hf
  obtain ⟨hvt, hvd, u, hu⟩ := hv
  have hs : paritySign p * paritySign p = 1 := by simp only [paritySign]; split_ifs <;> rfl
  refine represents_zero_of_eq (x := L.marking'.forget n (paritySign p • η u + K v))
    (z := L.marking'.forget n (η v)) (ht.forget hm') ?_ ((?_ : L.marking'.HasTridegree n (ε + p)
      (i - 1) (j + 0) (η v)).forget hm') ?_ ?_
  · rw [← LinkMarking.forget_factorDifferential hm', hd, map_zero]
  · rw [sub_eq_add_neg]
    exact hη ε i j v hvt
  · rw [← LinkMarking.forget_factorDifferential hm', hηd, hvd, map_zero, smul_zero, map_zero]
  · rw [← LinkMarking.forget_factorDifferential hm', ← LinkMarking.forget_edgeDifferential hm',
      ← map_add, h v, hvd, map_zero, smul_zero, add_zero, ← hu]
    simp only [map_add, map_zsmul, hηd, smul_smul, hs, one_smul]
    abel

/-- If two morphisms differ by a null homotopic map, up to a factor, their maps of homology differ
by that factor. -/
theorem Induces.of_isNullHomotopic
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    (hm' : ∀ l, 0 < L.marking'.loopMarks l) (hg : L.marking.IsChainMap n L.marking' p 0 0 g)
    (hg' : L.marking.IsChainMap n L.marking' p 0 0 g') {c : ℚ}
    (h : L.IsNullHomotopic n p (g - c • g'))
    (hφ : L.Induces n p 0 0 g' φ) : L.Induces n p 0 0 g (c • φ) := by
  refine induces_zero_iff.2 ⟨hg, fun ε i j v z hv => ?_⟩
  obtain ⟨z', e, r⟩ := (induces_zero_iff.1 hφ).2 ε i j v z hv
  refine ⟨c • z', by rw [LinearMap.smul_apply, e, map_smul], ?_⟩
  have hv' : L.marking.IsCycle n ε i j v := ⟨hv.1, hv.2.1, hv.2.2.1⟩
  obtain ⟨t, d, -⟩ := isCycle_map hg hv'
  obtain ⟨t', d', -⟩ := isCycle_map hg' hv'
  have h0 := h.represents_zero hm' hv' (hasTridegree_sub_smul t t' c)
    (by rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, LinearMap.map_smul_of_tower, d,
      d', smul_zero, sub_zero])
  simpa using h0.add (r.smul c)

end KhovanovRozansky.DiscMatching
