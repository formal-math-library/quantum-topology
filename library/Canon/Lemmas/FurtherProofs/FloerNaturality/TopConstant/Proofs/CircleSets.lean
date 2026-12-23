/-
Unital triples depend on the circles of the families alone.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.CircleOrder
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.UnitalFamilies

/-!
# Unital triples and the circles

Families with the same circles, in another order and with other parameters, have the same tori, so
the same generators, complexes and triangle maps.  So a triple of families is unital when a triple
with the same circles is so.

## Main results

* `FurtherProofs.FloerNaturality.AreFamilies.of_range_eq`: the families.
* `FurtherProofs.FloerNaturality.IsBlock.of_range_eq`: blocks.
* `FurtherProofs.FloerNaturality.IsUnitalTriple.of_range_eq`: unital triples.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree IsTorsionAt)
open FloerTheory.BorderedUniqueness
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.FloerNaturality

section Algebra

variable {R : Type*} [CommRing R]

/-- An isomorphism of complexes that respects marked chains respects top cycles. -/
theorem isTopIn_equiv_iff {C C' : Type*} [AddCommGroup C] [Module R C] [AddCommGroup C']
    [Module R C'] {d : C →ₗ[R] C} {T : Submodule R C} {d' : C' →ₗ[R] C'} {T' : Submodule R C'}
    (e : C ≃ₗ[R] C') (hd : ∀ t, d' (e t) = e (d t)) (hT : ∀ t, e t ∈ T' ↔ t ∈ T) {t : C} :
    IsTopIn d' T' (e t) ↔ IsTopIn d T t := by
  have hr : e t ∈ LinearMap.range d' ↔ t ∈ LinearMap.range d :=
    ⟨fun ⟨u, hu⟩ => ⟨e.symm u, e.injective (by rw [← hd, e.apply_symm_apply, hu])⟩,
      fun ⟨u, hu⟩ => ⟨e u, by rw [hd, hu]⟩⟩
  have h0 : d' (e t) = 0 ↔ d t = 0 := by rw [hd, e.map_eq_zero_iff]
  exact ⟨fun h => ⟨(hT t).1 h.mem, h0.1 h.map_eq_zero, fun ht => h.notMem_range (hr.2 ht)⟩,
    fun h => ⟨(hT t).2 h.mem, h0.2 h.map_eq_zero, fun ht => h.notMem_range (hr.1 ht)⟩⟩

end Algebra

section Circles

variable {E : PointedDiagram} {n : ℕ} {c c' : Fin n → Fin E.d → Circle → E.Surface}

/-- Families with the same circles have the same points. -/
theorem circleSet_eq_of_range_eq {S ι ι' : Type*} {a : ι → Circle → S} {a' : ι' → Circle → S}
    (h : range (range ∘ a') = range (range ∘ a)) : circleSet a' = circleSet a := by
  simpa only [sUnion_range, comp_apply, circleSet] using congrArg sUnion h

variable (hF : AreFamilies E c) (hc : ∀ i, IsDiagramFamily E (c' i))
  (hr : ∀ i, range (range ∘ c' i) = range (range ∘ c i))
include hF hc hr

/-- The same circles are the circles in another order. -/
theorem AreFamilies.exists_perm : ∃ π : Fin n → Equiv.Perm (Fin E.d),
    ∀ i k, (range ∘ c' i) k = (range ∘ c i) (π i k) := by
  have h := fun i => Transport.exists_perm_of_range_eq injective_id (hF.isDiagramFamily i).disjoint
    (hc i).disjoint (hr i).symm
  choose π hπ using h
  exact ⟨π, fun i k => (hπ i k).trans (image_id _)⟩

/-- **Families with the same circles** make a multi-diagram as well. -/
theorem AreFamilies.of_range_eq : AreFamilies E c' := by
  obtain ⟨π, hπ⟩ := hF.exists_perm hc hr
  have hs := fun i => circleSet_eq_of_range_eq (hr i)
  have hcc' : ∀ i j, i ≠ j → CurveFamily.Crosses (c i) (c' j) := fun i j hij m m' s t hst =>
    HS.transverse_of_range_eq ((hF.isDiagramFamily i).isSmoothEmbedding m)
      ((hF.isDiagramFamily j).isSmoothEmbedding (π j m')) ((hc j).isSmoothEmbedding m') (hπ j m')
      (hF.crosses i j hij m (π j m')) hst
  refine ⟨hF.two_le, hc, fun i j hij m m' s t hst => HS.transverse_of_range_eq
    ((hc i).isSmoothEmbedding m) ((hF.isDiagramFamily j).isSmoothEmbedding (π j m'))
    ((hc j).isSmoothEmbedding m') (hπ j m')
    (Isotopy.crosses_swap (hcc' j i hij.symm) m (π j m')) hst, fun i j l hij hjl hil => ?_⟩
  rw [hs, hs, hs]
  exact hF.no_triple i j l hij hjl hil

/-- **Blocks** depend on the circles alone. -/
theorem IsBlock.of_range_eq (hF' : AreFamilies E c') (hB : IsBlock hF.multi) :
    IsBlock hF'.multi where
  k_eq := hB.k_eq
  isAdmissible := by
    have hs : ∀ i, ⋃ k, range (c' i k) = ⋃ k, range (c i k) := fun i =>
      circleSet_eq_of_range_eq (hr i)
    have h := hB.isAdmissible
    simp only [MultiDiagram.IsAdmissible, MultiDiagram.IsMultiPeriodicDomain] at h ⊢
    simp only [hs]
    exact h
  joined i j := by
    have hs := fun {a : Fin E.d → Circle → E.Surface} (ha : IsDiagramFamily E a) =>
      (isDiagramFamily_iff_isSystem hB.k_eq).1 ha
    exact .head ⟨hs (hc i), hs (hF.isDiagramFamily i),
      .inl ((hs (hc i)).isSmoothCircleIsotopy (hr i).symm)⟩ ((hB.joined i j).tail
        ⟨hs (hF.isDiagramFamily j), hs (hc j),
          .inl ((hs (hF.isDiagramFamily j)).isSmoothCircleIsotopy (hr j))⟩)

end Circles

section Order

variable {E : PointedDiagram} {n : ℕ} {c c' : Fin n → Fin E.d → Circle → E.Surface}
  (hF : AreFamilies E c) (hF' : AreFamilies E c') {π : Fin n → Equiv.Perm (Fin E.d)}
  (hπ : ∀ i k, (range ∘ c' i) k = (range ∘ c i) (π i k))

include hπ in
/-- The circles in the old order. -/
theorem eq_of_perm_symm (i : Fin n) (k : Fin E.d) :
    (range ∘ c i) k = (range ∘ c' i) ((π i).symm k) := by
  rw [hπ, Equiv.apply_symm_apply]

/-- Data for families of circles are data for the same circles in another order. -/
abbrev dataOfPerm (Δ : MultiAnalyticData hF'.multi) : MultiAnalyticData hF.multi where
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun _ hJ i j =>
    isNearlySymmetric_of_perm (eq_of_perm_symm hπ i) (eq_of_perm_symm hπ j) (hJ i j)
  meetsEveryRegion := by
    have hs : ∀ i, ⋃ k, range (c i k) = ⋃ k, range (c' i k) := fun i =>
      ((π i).surjective.iUnion_comp fun k => range (c i k)).symm.trans
        (iUnion_congr fun k => (hπ i k).symm)
    simp only [hs]
    exact Δ.meetsEveryRegion
  w_mem := Δ.w_mem
  disjoint_closure i := torus_eq_of_perm (hπ i) ▸ Δ.disjoint_closure i

variable {i j l : Fin n}

variable (i j) in
/-- The generators for the circles in another order are the same points. -/
def generatorOfPerm (hij : i ≠ j) :
    (hF.multi.pair i j hij).Generator ≃ (hF'.multi.pair i j hij).Generator :=
  Equiv.setCongr (by
    show torus (range ∘ c i) ∩ torus (range ∘ c j) = torus (range ∘ c' i) ∩ torus (range ∘ c' j)
    rw [torus_eq_of_perm (hπ i), torus_eq_of_perm (hπ j)])

variable (i j) in
/-- The chains on them. -/
def chainsOfPerm (hij : i ≠ j) :
    ((hF.multi.pair i j hij).Generator →₀ ZMod 2) ≃ₗ[ZMod 2]
      ((hF'.multi.pair i j hij).Generator →₀ ZMod 2) :=
  Finsupp.domLCongr (generatorOfPerm hF hF' hπ i j hij)

/-- A generator becomes the same point. -/
theorem chainsOfPerm_single (hij : i ≠ j) (x : (hF.multi.pair i j hij).Generator) (r : ZMod 2) :
    chainsOfPerm hF hF' hπ i j hij (Finsupp.single x r) =
      Finsupp.single (generatorOfPerm hF hF' hπ i j hij x) r :=
  Finsupp.domLCongr_single _ _ _

/-- The coefficients are the same. -/
theorem chainsOfPerm_apply (hij : i ≠ j) (t : (hF.multi.pair i j hij).Generator →₀ ZMod 2)
    (x : (hF.multi.pair i j hij).Generator) :
    chainsOfPerm hF hF' hπ i j hij t (generatorOfPerm hF hF' hπ i j hij x) = t x :=
  (Finsupp.equivMapDomain_apply _ _ _).trans (congrArg t (Equiv.symm_apply_apply _ x))

/-- **The hat differentials** are the same. -/
theorem hatDifferential_chainsOfPerm (hij : i ≠ j) (P : hF.multi.PathOn)
    (t : (hF.multi.pair i j hij).Generator →₀ ZMod 2) :
    (hF'.multi.pair i j hij).hatDifferential P (chainsOfPerm hF hF' hπ i j hij t) =
      chainsOfPerm hF hF' hπ i j hij ((hF.multi.pair i j hij).hatDifferential P t) := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add, h, h']
  | single x r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul]
    refine congrArg _ (Finsupp.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := (generatorOfPerm hF hF' hπ i j hij).surjective y
    rw [chainsOfPerm_apply, chainsOfPerm_single]
    exact hatFloerDifferential_of_perm (hπ i) (hπ j) E.w P x y _ _ rfl rfl

include hπ in
/-- Relative degrees for the same circles in another order. -/
theorem isTorsionAt_of_perm {hij : i ≠ j} {x : (hF.multi.pair i j hij).Generator}
    {x' : (hF'.multi.pair i j hij).Generator} (hx : x'.1 = x.1)
    (h : IsTorsionAt (hF'.multi.pair i j hij) x') : IsTorsionAt (hF.multi.pair i j hij) x := by
  rintro m ⟨φ, μ, nw, hμ, hn, hm⟩
  induction φ using Quot.ind with
  | mk u =>
    have hu : IsWhitneyDisk (torus (range ∘ c' i)) (torus (range ∘ c' j)) x.1 x.1 u.1 := by
      rw [torus_eq_of_perm (hπ i), torus_eq_of_perm (hπ j)]
      exact u.2
    obtain ⟨x', hx'⟩ := x'
    subst hx
    exact h m ⟨Quot.mk _ ⟨u.1, hu⟩, μ, nw, isMaslovIndex_of_perm (hπ i) (hπ j) u.2 hu hμ,
      fun k => isClassMultiplicity_of_perm (hπ i) (hπ j) u.2 hu (hn k), hm⟩

/-- **Chains of the highest degree** are the same. -/
theorem chainsOfPerm_mem_topChains_iff {δ : PointedDegree} (hδ : IsMoveDegree δ) (hk : E.k = 1)
    (hij : i ≠ j) (t : (hF.multi.pair i j hij).Generator →₀ ZMod 2) :
    chainsOfPerm hF hF' hπ i j hij t ∈ topChains δ (hF'.multi.pair i j hij) ↔
      t ∈ topChains δ (hF.multi.pair i j hij) := by
  have hr : ∀ i, range (range ∘ c i) = range (range ∘ c' i) := fun i => by
    rw [show range ∘ c' i = (range ∘ c i) ∘ π i from funext (hπ i), (π i).surjective.range_comp]
  have key : ∀ x, (IsTorsionAt (hF'.multi.pair i j hij) (generatorOfPerm hF hF' hπ i j hij x) ∧
      δ _ (generatorOfPerm hF hF' hπ i j hij x) = (E.d : ℚ) / 2) ↔
      (IsTorsionAt (hF.multi.pair i j hij) x ∧ δ _ x = (E.d : ℚ) / 2) := fun x => by
    have ht : IsTorsionAt (hF'.multi.pair i j hij) (generatorOfPerm hF hF' hπ i j hij x) ↔
        IsTorsionAt (hF.multi.pair i j hij) x :=
      ⟨isTorsionAt_of_perm hF hF' hπ rfl, isTorsionAt_of_perm hF' hF (eq_of_perm_symm hπ) rfl⟩
    rw [ht]
    refine and_congr_right fun hx => ?_
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
    rw [hδ.diffeomorphism (hF.multi.pair i j hij) (hF'.multi.pair i j hij) _ hk
      (FloerTheory.AbsoluteGrading.isPointedDiffeomorphism_realMap (D := hF.multi.pair i j hij)
        (D' := hF'.multi.pair i j hij) (σ := Diffeomorph.refl 𝓘(ℂ) E.Surface ∞) (hr i) (hr j)
        (image_id _)) rfl x (generatorOfPerm hF hF' hπ i j hij x) q hq.symm hq.symm hx]
  rw [topChains, topChains, Finsupp.mem_supported', Finsupp.mem_supported']
  refine ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · rw [← chainsOfPerm_apply hF hF' hπ hij t x]
    exact h _ fun hm => hx ((key x).1 hm)
  · obtain ⟨x, rfl⟩ := (generatorOfPerm hF hF' hπ i j hij).surjective y
    rw [chainsOfPerm_apply]
    exact h x fun hm => hy ((key x).2 hm)

/-- **The triangle maps** are the same. -/
theorem triangleMap_chainsOfPerm (hk : E.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (K : hF.multi.FamilyOn) (s : (hF.multi.pair i j hij).Generator →₀ ZMod 2)
    (t : (hF.multi.pair j l hjl).Generator →₀ ZMod 2) :
    triangleMap (range ∘ c' i) (range ∘ c' j) (range ∘ c' l) E.w K
        (chainsOfPerm hF hF' hπ i j hij s ⊗ₜ chainsOfPerm hF hF' hπ j l hjl t) =
      chainsOfPerm hF hF' hπ i l hil
        (triangleMap (range ∘ c i) (range ∘ c j) (range ∘ c l) E.w K (s ⊗ₜ t)) := by
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  let m : Fin E.k := ⟨0, by omega⟩
  have := (hF.multi.pair i l hil).finite_generator
  have := (hF'.multi.pair i l hil).finite_generator
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add, TensorProduct.add_tmul, h, h']
  | single x r =>
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h h' => simp only [map_add, TensorProduct.tmul_add, h, h']
    | single y q =>
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, ← mul_one q, ← smul_eq_mul,
        ← Finsupp.smul_single]
      simp only [map_smul, TensorProduct.smul_tmul_smul]
      refine congrArg _ (Finsupp.ext fun v => ?_)
      obtain ⟨v, rfl⟩ := (generatorOfPerm hF hF' hπ i l hil).surjective v
      rw [chainsOfPerm_apply, chainsOfPerm_single, chainsOfPerm_single]
      have h₁ := MinusTriangle.triangleLevelCount_zero (a := range ∘ c i) (b := range ∘ c j)
        (c := range ∘ c l) E.w m K x y v
      have h₂ := MinusTriangle.triangleLevelCount_zero (a := range ∘ c' i) (b := range ∘ c' j)
        (c := range ∘ c' l) E.w m K (generatorOfPerm hF hF' hπ i j hij x)
        (generatorOfPerm hF hF' hπ j l hjl y) (generatorOfPerm hF hF' hπ i l hil v)
      rw [HS.slot_apply] at h₁ h₂
      exact h₂.trans ((triangleLevelCount_of_perm (hπ i) (hπ j) (hπ l) _ K _ _ _ 0).trans h₁.symm)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData hF'.multi}

/-- A regular path is regular for the same circles in another order. -/
theorem isRegularPath_dataOfPerm {hij : i ≠ j} {P : hF.multi.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) : (dataOfPerm hF hF' hπ Δ).IsRegularPath 3 i j hij P := by
  have ht := fun i => torus_eq_of_perm (hπ i)
  have key : ∀ {i j : Fin n} {hij : i ≠ j} {P : hF.multi.PathOn},
      Δ.HasRegularDiscs 3 i j hij P → (dataOfPerm hF hF' hπ Δ).HasRegularDiscs 3 i j hij P :=
    fun {i j hij P} h hQ x y u hu hne => isRegularDisc_congr (ht i) (ht j)
      (h hQ ⟨x.1, (ht i).symm.subset x.2.1, (ht j).symm.subset x.2.2⟩
        ⟨y.1, (ht i).symm.subset y.2.1, (ht j).symm.subset y.2.2⟩ u ⟨by
          show IsWhitneyDisk (torus (range ∘ c' i)) (torus (range ∘ c' j)) x.1 y.1 u
          rw [ht, ht]
          exact hu.1, hu.2⟩ hne)
  exact ⟨hP.path, key hP.regular, key hP.regular_reverse⟩

/-- **A triple with the same circles in another order** is unital with the triple. -/
theorem hasUnit_of_perm {δ : PointedDegree} (hδ : IsMoveDegree δ) (hk : E.k = 1) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {P Q R : hF.multi.PathOn}
    (h : HasUnit (topChains δ) (dataOfPerm hF hF' hπ Δ) hij hjl hil P Q R) :
    HasUnit (topChains δ) Δ hij hjl hil P Q R := by
  obtain ⟨K, ⟨hreg, T, hT, hK⟩, hu⟩ := h
  refine ⟨K, ⟨hasRegularTriangles_of_perm (hπ i) (hπ j) (hπ l) hreg, T, hT,
    isTriangleFamily_of_perm (hπ i) (hπ j) (hπ l) hK⟩, fun s t hs ht => ?_⟩
  obtain ⟨s, rfl⟩ := (chainsOfPerm hF hF' hπ i j hij).surjective s
  obtain ⟨t, rfl⟩ := (chainsOfPerm hF hF' hπ j l hjl).surjective t
  have key := fun {i j : Fin n} (hij : i ≠ j) (P : hF.multi.PathOn)
      {t : (hF.multi.pair i j hij).Generator →₀ ZMod 2} =>
    isTopIn_equiv_iff (t := t) (chainsOfPerm hF hF' hπ i j hij)
      (hatDifferential_chainsOfPerm hF hF' hπ hij P)
      (chainsOfPerm_mem_topChains_iff hF hF' hπ hδ hk hij)
  have hm := (key hil R).2 (hu s t ((key hij P).1 hs) ((key hjl Q).1 ht))
  rwa [← triangleMap_chainsOfPerm hF hF' hπ hk hij hjl hil K s t] at hm

end Order

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram}

/-- **Unital triples depend on the circles alone.** -/
theorem IsUnitalTriple.of_range_eq {δ : PointedDegree} (hδ : IsMoveDegree δ)
    {a b c a' b' c' : Fin E.d → Circle → E.Surface} (h : IsUnitalTriple δ E a b c)
    (ha : IsDiagramFamily E a') (hb : IsDiagramFamily E b') (hc : IsDiagramFamily E c')
    (ea : range (range ∘ a') = range (range ∘ a)) (eb : range (range ∘ b') = range (range ∘ b))
    (ec : range (range ∘ c') = range (range ∘ c)) : IsUnitalTriple δ E a' b' c' := by
  obtain ⟨hF, hB, hu⟩ := h
  have hd : ∀ i, IsDiagramFamily E (![a', b', c'] i) := Fin.forall_fin_succ.2
    ⟨ha, Fin.forall_fin_two.2 ⟨hb, hc⟩⟩
  have hr : ∀ i, range (range ∘ ![a', b', c'] i) = range (range ∘ ![a, b, c] i) :=
    Fin.forall_fin_succ.2 ⟨ea, Fin.forall_fin_two.2 ⟨eb, ec⟩⟩
  have hF' := hF.of_range_eq hd hr
  obtain ⟨π, hπ⟩ := hF.exists_perm hd hr
  exact ⟨hF', hB.of_range_eq hF hd hr hF', fun Δ P Q R hP hQ hR =>
    hasUnit_of_perm hF hF' hπ hδ hB.k_eq _ _ _ (hu (dataOfPerm hF hF' hπ Δ) P Q R
      (isRegularPath_dataOfPerm hF hF' hπ hP) (isRegularPath_dataOfPerm hF hF' hπ hQ)
      (isRegularPath_dataOfPerm hF hF' hπ hR))⟩

end FurtherProofs.FloerNaturality
