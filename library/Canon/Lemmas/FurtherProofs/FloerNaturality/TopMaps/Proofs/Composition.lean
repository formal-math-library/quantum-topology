/-
Composites of maps with a top generator in a corner.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Families

/-!
# Composites of triangle maps

For three families of upper circles whose top generators multiply to a top generator, the composite
of the triangle maps of two changes is homotopic to the map of the composite change, and the same
holds for lower circles (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 8.16 and Section 9.1).

## Main definitions

* `FurtherProofs.FloerNaturality.HasTopProduct`: a product of top generators is one.

## Main results

* `FurtherProofs.FloerNaturality.IsHalfSetting.comp_upper`,
  `FurtherProofs.FloerNaturality.IsHalfSetting.comp_lower`: one family against related ones.
* `FurtherProofs.FloerNaturality.IsSideSetting.comp_upper`,
  `FurtherProofs.FloerNaturality.IsSideSetting.comp_lower`: lower and upper families.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles rightProduct leftProduct
  HasFlavour)
open FloerTheory.TriangleEdges (cornerSum convolve_subtype)
open FloerAnalysis.FlavourLevels (restrictCoeff ofBlock convolve RespectsBlock)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The sums over a chain in the corner have finitely many multiplicities when the counts have. -/
theorem finite_cornerSum {R A B V : Type*} [CommRing R] {d : A → B → V → ℤ → R}
    (u : B × ↥(Iic (0 : ℤ)) →₀ R) (hd : ∀ x y v, {n | d x y v n ≠ 0}.Finite) (x : A) (v : V) :
    {n | cornerSum d u x v n ≠ 0}.Finite :=
  (u.support.finite_toSet.biUnion fun q _ => (hd x q.1 v).preimage (f := fun n => n + (q.2 : ℤ))
    (add_left_injective _).injOn).subset fun n hn => by
      obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      exact mem_biUnion hq (right_ne_zero_of_mul hne)

/-- The product of two chains does not depend on which of the two is put in the corner. -/
theorem levelMap_cornerSum_swap {R A B V : Type*} [CommRing R] [Finite A] [Finite B] [Finite V]
    {c : A → B → V → ℤ → R} (t : A × ↥(Iic (0 : ℤ)) →₀ R) (u : B × ↥(Iic (0 : ℤ)) →₀ R)
    (h : ∀ x ∈ t.support, ∀ y ∈ u.support, ∀ v, {n | c x.1 y.1 v n ≠ 0}.Finite) :
    levelMap (cornerSum (fun y x v => c x y v) t) (Iic 0) u =
      levelMap (cornerSum c u) (Iic 0) t := by
  classical
  let d : A → B → V → ℤ → R := fun x y =>
    if (∃ k, (x, k) ∈ t.support) ∧ ∃ k, (y, k) ∈ u.support then c x y else 0
  have hd : ∀ x ∈ t.support, ∀ y ∈ u.support, c x.1 y.1 = d x.1 y.1 := fun x hx y hy =>
    (if_pos ⟨⟨x.2, hx⟩, y.2, hy⟩).symm
  have hfin : ∀ x y v, {n | d x y v n ≠ 0}.Finite := fun x y v => by
    by_cases hxy : (∃ k, (x, k) ∈ t.support) ∧ ∃ k, (y, k) ∈ u.support
    · obtain ⟨⟨k, hx⟩, l, hy⟩ := id hxy
      exact hd (x, k) hx (y, l) hy ▸ h (x, k) hx (y, l) hy v
    · have h0 : d x y = 0 := if_neg hxy
      simp [h0]
  have e₁ : levelMap (cornerSum (fun y x v => c x y v) t) (Iic 0) u =
      levelMap (cornerSum (fun y x v => d x y v) t) (Iic 0) u := levelMap_congr fun y hy =>
    funext₂ fun v n => Finsupp.sum_congr fun x hx =>
      congrArg (fun g : V → ℤ → R => t x * g v (n + (x.2 : ℤ))) (hd x hx y hy)
  have e₂ : levelMap (cornerSum c u) (Iic 0) t = levelMap (cornerSum d u) (Iic 0) t :=
    levelMap_congr fun x hx => funext₂ fun v n => Finsupp.sum_congr fun y hy =>
      congrArg (fun g : V → ℤ → R => u y * g v (n + (y.2 : ℤ))) (hd x hx y hy)
  rw [e₁, e₂]
  refine Finsupp.ext fun ⟨v, k⟩ => ?_
  rw [FlavourLevels.levelMap_apply (FlavourLevels.isSummable_of_finite
      (finite_cornerSum t fun y x v => hfin x y v) _),
    FlavourLevels.levelMap_apply (FlavourLevels.isSummable_of_finite (finite_cornerSum u hfin) _)]
  simp only [cornerSum, Finsupp.mul_sum]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun x _ => Finsupp.sum_congr fun y _ => ?_
  rw [mul_left_comm, show (y.2 : ℤ) - k + x.2 = x.2 - k + y.2 by ring]

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {a b i j l o : Fin N}

variable (Δ m) in
/-- For some regular paths and a regular family the product of two top generators is a top
generator. -/
def HasTopProduct (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) : Prop :=
  ∃ P Q R K t u, Δ.IsRegularPath 3 i j hij P ∧ Δ.IsRegularPath 3 j l hjl Q ∧
    Δ.IsRegularPath 3 i l hil R ∧ Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K ∧
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t ∧
    IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) Q u ∧
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) R
      (levelMap (rightProduct m K u) (Iic 0) t)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- One function on pairs of four families has six given values. -/
theorem exists_quadruplePaths (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l) (hjo : j ≠ o)
    (P R V Q₁ Q₂ Q₃ : D.PathOn) : ∃ J : Fin N → Fin N → D.PathOn,
      J i j = P ∧ J i l = R ∧ J i o = V ∧ J j l = Q₁ ∧ J l o = Q₂ ∧ J j o = Q₃ := by
  refine ⟨fun a b => if a = i then if b = j then P else if b = l then R else V else
    if a = l then Q₂ else if b = l then Q₁ else Q₃, ?_⟩
  simp [hij.symm, hjl, hjl.symm, hlo.symm, hil.symm, hjo.symm]

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The generators of a top generator are torsion generators. -/
theorem mem_torsionGenerators_of_isTopGenerator {Q : D.PathOn}
    {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ) :
    ∀ y ∈ θ.support, y.1 ∈ torsionGenerators D m a b := fun y hy =>
  have ⟨_, _, _, _, h, _⟩ := hθ
  (h y hy).1

/-- A top generator is a cycle, read at each generator and level. -/
theorem sum_discs_of_isTopGenerator {hab : a ≠ b}
    (h : IsDiscSetting (D.pair a b hab) .minus (torsionGenerators D m a b)) (hk : D.k = 1)
    {Q : D.PathOn} (hQ : Δ.IsRegularPath 3 a b hab Q)
    {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ)
    (y : D.Generator a b) (k : ℤ) (hk' : k ≤ 0) :
    θ.sum (fun x r => r * discs m Q x.1 y ((x.2 : ℤ) - k)) = 0 := by
  have := (D.pair a b hab).finite_generator
  by_cases hy : y ∈ torsionGenerators D m a b
  · have e := sum_eq_zero_of_levelDifferential (h.hasFlavour_discs (by norm_num)
      ENNReal.ofNat_ne_top hk hQ) (levelDifferential_torsionPart hab hθ) ⟨y, hy⟩ k hk'
    rw [← ofBlock_torsionPart hab hθ]
    exact (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans e
  · refine Finset.sum_eq_zero fun x hx => mul_eq_zero_of_right _ ?_
    exact (respectsBlock_discs hab h.closed m Q).eq_zero_of_mem _
      (mem_torsionGenerators_of_isTopGenerator hθ x hx) hy

section Matching

variable {S₁ : Set (D.Generator l i)} {S₂ : Set (D.Generator l j)}
  (h : ∀ y ∈ torsionGenerators D m i j, MatchesAlong y S₁ S₂) (K : D.FamilyOn)
  {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : ∀ y ∈ θ.support, y.1 ∈ torsionGenerators D m i j)
include h hθ

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Triangles with torsion generators at the second vertex respect matching sets. -/
theorem respectsBlock_rightProduct : RespectsBlock (rightProduct m K θ) S₁ S₂ := fun x v n hne => by
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero
    (right_ne_zero_of_mul hne)
  exact h y.1 (hθ y hy) x v ⟨ψ⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Triangles with torsion generators at the first vertex respect matching sets. -/
theorem respectsBlock_leftProduct :
    RespectsBlock (leftProduct m K θ) (swapSet S₂) (swapSet S₁) := fun v x n hne => by
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero
    (right_ne_zero_of_mul hne)
  exact (h y.1 (hθ y hy) (swapGenerator x) (swapGenerator v) ⟨rotateClass ψ⟩).symm

end Matching

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The product of coefficients between parts is that of the restricted ones when one of the two
factors respects the parts. -/
theorem convolve_restrictCoeff {R A B C : Type*} [CommRing R] {a : A → B → ℤ → R}
    {b : B → C → ℤ → R} {S₁ : Set A} {S₂ : Set B} {S₃ : Set C}
    (h : RespectsBlock a S₁ S₂ ∨ RespectsBlock b S₂ S₃) :
    convolve (restrictCoeff a S₁ S₂) (restrictCoeff b S₂ S₃) =
      restrictCoeff (convolve a b) S₁ S₃ :=
  funext₃ fun x z n => (convolve_subtype (G := S₂) (a := a) (b := b) x.1 z.1
    (fun _ hy => h.imp (fun h k => h.eq_zero_of_mem k x.2 hy)
      fun h k => h.eq_zero_of_notMem k hy z.2) n).symm

namespace IsHalfSetting

variable {T : Set (Fin N)} {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l} {hlo : l ≠ o}
  {hjo : j ≠ o} {P R V : D.PathOn}

/-- **Composites of two changes of the upper circles**, one of which respects the sets of
generators. -/
theorem comp_upper {S : ∀ b : Fin N, Set (D.Generator i b)} (H : IsHalfSetting D m f i T S)
    (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T)
    (hmem : (∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l)) ∨
      ∀ y ∈ torsionGenerators D m l o, MatchesAlong y (S l) (S o))
    (hunit : HasTopProduct Δ m hjl hlo hjo) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S l × f.levels →₀ ZMod 2)}
    {φ' : (S l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S o × f.levels →₀ ZMod 2)}
    {φ'' : (S j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S o × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hφ'' : IsUpperMap Δ m f hjo P V φ'') : AreHomotopicAt m P V (φ' ∘ₗ φ) φ'' := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair i o hio).finite_generator
  obtain ⟨Q₁, Q₂, Q₃, K₃, t, u, hQ₁, hQ₂, hQ₃, hK₃, ht, hu, htu⟩ := hunit
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo P R V Q₁ Q₂ Q₃
  replace hK₃ : Δ.IsRegularFamily 3 J j l o K₃ := by
    rwa [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hlo,
      trianglePaths_snd _ _ _ hjl, trianglePaths_top] at hK₃
  obtain ⟨K₁, hK₁⟩ := exists_regularFamily hP hQ₁ hR
  obtain ⟨K₂, hK₂⟩ := exists_regularFamily hR hQ₂ hV
  obtain ⟨K₄, hK₄⟩ := exists_regularFamily hP hQ₃ hV
  have H₁ := H.product_upper Δ hj hl hjl
  have H₂ := H.product_upper Δ hl ho hlo
  have H₄ := H.product_upper Δ hj ho hjo
  have hsub : ({j, l, o} : Set (Fin N)) ⊆ T := by
    rintro a (rfl | rfl | rfl)
    exacts [hj, hl, ho]
  have e := areHomotopicCoefficients_right H.one m hij hjl hlo hil hjo hio hP hR hV hQ₁ hQ₃ hQ₂ hK₁
    hK₂ hK₃ hK₄ (f := f) (S := S j) (S' := S o)
    (fun a ha b hb => H.side.isBlock a (hsub ha) b (hsub hb)) H₁.fst.closed H₂.top.closed
    ((H.guard o ho).mono hsub subset_rfl subset_rfl)
    (fun hf => (H.strong hf o ho).mono hsub subset_rfl subset_rfl)
    ((H.side.hasBlockGuard H.one hjo hj ho ∅).mono hsub subset_rfl subset_rfl) t u
    (mem_torsionGenerators_of_isTopGenerator ht) (mem_torsionGenerators_of_isTopGenerator hu)
    (sum_discs_of_isTopGenerator H₁.snd H.one hQ₁ ht)
    (sum_discs_of_isTopGenerator H₂.snd H.one hQ₂ hu)
  have hA := isUpperMap_rightProduct (S₁ := S j) (S₃ := S l) (f := f) hij hjl hK₁ ht hQ₁
  have hB := isUpperMap_rightProduct (S₁ := S l) (S₃ := S o) (f := f) hil hlo hK₂ hu hQ₂
  have hC := isUpperMap_rightProduct (S₁ := S j) (S₃ := S o) (f := f) hij hjo hK₄ htu hQ₃
  have fA := hasFlavour_rightProduct hK₁ ht H₁
  have fB := hasFlavour_rightProduct hK₂ hu H₂
  have fC := hasFlavour_rightProduct hK₄ htu H₄
  have key : AreHomotopicAt m (J i j) (J i o)
      (levelMap (restrictCoeff (rightProduct m K₂ u) (S l) (S o)) f.levels ∘ₗ
        levelMap (restrictCoeff (rightProduct m K₁ t) (S j) (S l)) f.levels)
      (levelMap (restrictCoeff (rightProduct m K₄ (levelMap (rightProduct m K₃ u) (Iic 0) t))
        (S j) (S o)) f.levels) := by
    refine ⟨(hB.areHomotopicAt H₂ hR hV hB).1.comp (hA.areHomotopicAt H₁ hP hR hA).1,
      (hC.areHomotopicAt H₄ hP hV hC).1, ?_⟩
    rw [fA.levelMap_comp fB, convolve_restrictCoeff (hmem.imp
      (respectsBlock_rightProduct · K₁ (mem_torsionGenerators_of_isTopGenerator ht))
      (respectsBlock_rightProduct · K₂ (mem_torsionGenerators_of_isTopGenerator hu)))]
    exact e.symm.exists_sub_eq fC (H₁.fst.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top
      H.one hP) (H₂.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H.one hV)
  exact ((hφ'.areHomotopicAt H₂ hR hV hB).comp (hφ.areHomotopicAt H₁ hP hR hA)).trans
    (key.trans (hC.areHomotopicAt H₄ hP hV hφ''))

/-- **Composites of two changes of the lower circles**, one of which respects the sets of
generators. -/
theorem comp_lower {S : ∀ b : Fin N, Set (D.Generator o b)} (H : IsHalfSetting D m f o T S)
    (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T)
    (hmem : (∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l)) ∨
      ∀ y ∈ torsionGenerators D m i j, MatchesAlong y (S i) (S j))
    (hunit : HasTopProduct Δ m hij hjl hil) (hR : Δ.IsRegularPath 3 l o hlo R)
    (hP : Δ.IsRegularPath 3 j o hjo P) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (swapSet (S l) × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (swapSet (S j) × f.levels →₀ ZMod 2)}
    {φ' : (swapSet (S j) × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (swapSet (S i) × f.levels →₀ ZMod 2)}
    {φ'' : (swapSet (S l) × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (swapSet (S i) × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hjl R P φ) (hφ' : IsLowerMap Δ m f hij P V φ')
    (hφ'' : IsLowerMap Δ m f hil R V φ'') : AreHomotopicAt m R V (φ' ∘ₗ φ) φ'' := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair l o hlo).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  obtain ⟨Q₁, Q₂, Q₃, K₁, t, u, hQ₁, hQ₂, hQ₃, hK₁, ht, hu, htu⟩ := hunit
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo Q₁ Q₃ V Q₂ R P
  replace hK₁ : Δ.IsRegularFamily 3 J i j l K₁ := by
    rwa [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hjl,
      trianglePaths_snd _ _ _ hij, trianglePaths_top] at hK₁
  obtain ⟨K₂, hK₂⟩ := exists_regularFamily hQ₃ hR hV
  obtain ⟨K₃, hK₃⟩ := exists_regularFamily hQ₂ hR hP
  obtain ⟨K₄, hK₄⟩ := exists_regularFamily hQ₁ hP hV
  have H₂ := H.product_lower Δ hi hl hil
  have H₃ := H.product_lower Δ hj hl hjl
  have H₄ := H.product_lower Δ hi hj hij
  have hsub : ({i, j, l} : Set (Fin N)) ⊆ T := by
    rintro a (rfl | rfl | rfl)
    exacts [hi, hj, hl]
  have hblock : FurtherTheory.FloerNaturality.IsBlock D {i, j, l} := fun a ha b hb =>
    H.side.isBlock a (hsub ha) b (hsub hb)
  have hguard := (H.side.hasBlockGuard H.one hil hi hl ∅).mono hsub subset_rfl subset_rfl
  have e := areHomotopicCoefficients_left H.one m hij hjl hlo hil hjo hio hQ₁ hQ₃ hV hQ₂ hP hR hK₁
    hK₂ hK₃ hK₄ (f := f) (S := swapSet (S l)) (S' := swapSet (S i)) hblock H₂.snd.closed
    H₂.top.closed
    (hasDomainGuard_swap hio.symm ((H.guard i hi).mono hsub subset_rfl subset_rfl))
    (fun hf => hasDomainGuard_swap hio.symm
      ((H.strong hf i hi).mono hsub subset_rfl subset_rfl)) hguard t u
    (mem_torsionGenerators_of_isTopGenerator ht) (mem_torsionGenerators_of_isTopGenerator hu)
    (sum_discs_of_isTopGenerator H₄.fst H.one hQ₁ ht)
    (sum_discs_of_isTopGenerator H₃.fst H.one hQ₂ hu)
  rw [levelMap_cornerSum_swap (c := triangles m K₁) t u fun x hx y hy v =>
    finite_setOf_triangles_ne_zero H.one m hij hjl hil hblock (by simp) (by simp) hK₁ hguard
      (mem_torsionGenerators_of_isTopGenerator ht x hx)
      (mem_torsionGenerators_of_isTopGenerator hu y hy) v] at e
  have hA := isLowerMap_leftProduct (S₂ := swapSet (S l)) (S₃ := swapSet (S j)) (f := f)
    hjl hlo hK₃ hu hQ₂
  have hB := isLowerMap_leftProduct (S₂ := swapSet (S j)) (S₃ := swapSet (S i)) (f := f)
    hij hjo hK₄ ht hQ₁
  have hC := isLowerMap_leftProduct (S₂ := swapSet (S l)) (S₃ := swapSet (S i)) (f := f)
    hil hlo hK₂ htu hQ₃
  have fA := hasFlavour_leftProduct hK₃ hu H₃
  have fB := hasFlavour_leftProduct hK₄ ht H₄
  have fC := hasFlavour_leftProduct hK₂ htu H₂
  have key : AreHomotopicAt m (J l o) (J i o)
      (levelMap (restrictCoeff (leftProduct m K₄ t) (swapSet (S j)) (swapSet (S i))) f.levels ∘ₗ
        levelMap (restrictCoeff (leftProduct m K₃ u) (swapSet (S l)) (swapSet (S j))) f.levels)
      (levelMap (restrictCoeff (leftProduct m K₂ (levelMap (rightProduct m K₁ u) (Iic 0) t))
        (swapSet (S l)) (swapSet (S i))) f.levels) := by
    refine ⟨(hB.areHomotopicAt H₄ hP hV hB).1.comp (hA.areHomotopicAt H₃ hR hP hA).1,
      (hC.areHomotopicAt H₂ hR hV hC).1, ?_⟩
    rw [fA.levelMap_comp fB, convolve_restrictCoeff (hmem.imp
      (respectsBlock_leftProduct · K₃ (mem_torsionGenerators_of_isTopGenerator hu))
      (respectsBlock_leftProduct · K₄ (mem_torsionGenerators_of_isTopGenerator ht)))]
    exact e.symm.exists_sub_eq fC (H₃.snd.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top
      H.one hR) (H₂.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H.one hV)
  exact ((hφ'.areHomotopicAt H₄ hP hV hB).comp (hφ.areHomotopicAt H₃ hR hP hA)).trans
    (key.trans (hC.areHomotopicAt H₂ hR hV hφ''))

end IsHalfSetting

namespace IsSideSetting

variable {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)}
  (H : IsSideSetting D m f T T' S) {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l}
  {hlo : l ≠ o} {hjo : j ≠ o} {P R V : D.PathOn}
include H

/-- **Composites of two changes of the upper circles.** -/
theorem comp_upper (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') (ho : o ∈ T')
    (hunit : HasTopProduct Δ m hjl hlo hjo) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ' : (S i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i o × f.levels →₀ ZMod 2)}
    {φ'' : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i o × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hφ'' : IsUpperMap Δ m f hjo P V φ'') : AreHomotopicAt m P V (φ' ∘ₗ φ) φ'' :=
  (H.halfUpper hi).comp_upper hj hl ho (.inl (H.matches_upper hi hj hl hjl)) hunit hP hR hV hφ hφ'
    hφ''

/-- **Composites of two changes of the lower circles.** -/
theorem comp_lower (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T')
    (hunit : HasTopProduct Δ m hij hjl hil) (hR : Δ.IsRegularPath 3 l o hlo R)
    (hP : Δ.IsRegularPath 3 j o hjo P) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S l o × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S j o × f.levels →₀ ZMod 2)}
    {φ' : (S j o × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i o × f.levels →₀ ZMod 2)}
    {φ'' : (S l o × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i o × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hjl R P φ) (hφ' : IsLowerMap Δ m f hij P V φ')
    (hφ'' : IsLowerMap Δ m f hil R V φ'') : AreHomotopicAt m R V (φ' ∘ₗ φ) φ'' :=
  (H.halfLower ho).comp_lower hi hj hl (.inl (H.matches_lower hj hl ho hjl)) hunit hR hP hV hφ hφ'
    hφ''

end IsSideSetting

end FurtherProofs.FloerNaturality
