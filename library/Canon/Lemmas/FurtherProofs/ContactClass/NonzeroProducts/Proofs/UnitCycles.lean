/-
Cycles of two related families that are units for the products of Floer classes.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.ChangedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepSettings

/-!
# Units of related families

For two families of circles of an admissible multi-diagram that are related by isotopies and
handleslides the part of level zero of a top generator is a cycle of the hat complex, and the
products with it on either side are bijective on homology.

## Main definitions

* `FurtherProofs.ContactClass.IsHomologyBijective`: maps that are bijective on homology.
* `FurtherProofs.ContactClass.IsUnitCycle`: units.

## Main results

* `FurtherProofs.ContactClass.exists_isUnitCycle`: related families have a unit.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles triangles_of_neg)
open FloerTheory.TriangleEdges (cornerSum cornerSum_of_neg)
open FloerAnalysis.FlavourLevels (hatLevelEquiv levelMap_hatLevelEquiv isClassClosed_univ)
open scoped ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.ContactClass

/-- The map `f` of complexes is bijective on homology. -/
structure IsHomologyBijective {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] [Module (ZMod 2) M]
    [Module (ZMod 2) M'] (d : M →ₗ[ZMod 2] M) (d' : M' →ₗ[ZMod 2] M') (f : M → M') : Prop where
  /-- Cycles with a boundary as image are boundaries. -/
  mem_range : ∀ x, d x = 0 → f x ∈ LinearMap.range d' → x ∈ LinearMap.range d
  /-- Every class has a cycle. -/
  exists_sub_mem_range : ∀ y, d' y = 0 → ∃ x, d x = 0 ∧ f x - y ∈ LinearMap.range d'

/-- A map with an inverse up to homotopy is bijective on homology, read in isomorphic complexes. -/
theorem isHomologyBijective_of_hasHomotopyInverse {L L' M M' : Type*} [AddCommGroup M]
    [AddCommGroup M'] [Module (ZMod 2) M] [Module (ZMod 2) M'] [AddCommGroup L]
    [AddCommGroup L'] [Module (ZMod 2) L] [Module (ZMod 2) L'] (e : M ≃ₗ[ZMod 2] L)
    (e' : M' ≃ₗ[ZMod 2] L') {U δ : Module.End (ZMod 2) L} {U' δ' : Module.End (ZMod 2) L'}
    {φ : L →ₗ[ZMod 2] L'} (h : HasHomotopyInverse U δ U' δ' φ) {d : M →ₗ[ZMod 2] M}
    {d' : M' →ₗ[ZMod 2] M'} {f : M → M'} (hd : ∀ v, δ (e v) = e (d v))
    (hd' : ∀ v, δ' (e' v) = e' (d' v)) (hf : ∀ v, φ (e v) = e' (f v)) :
    IsHomologyBijective d d' f := by
  obtain ⟨ψ, hφ, hψ, ⟨-, -, H, -, hH⟩, -, -, H', -, hH'⟩ := h
  constructor
  · rintro x hx ⟨y, hy⟩
    have h₁ := LinearMap.congr_fun hH (e x)
    have h₂ := LinearMap.congr_fun hψ.2 (e' y)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      hd, hf, hx, map_zero, add_zero, ← hy, ← hd'] at h₁ h₂
    rw [h₂, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← map_sub] at h₁
    obtain ⟨z, hz⟩ := e.surjective (ψ (e' y) - H (e x))
    rw [← hz, hd] at h₁
    exact ⟨z, e.injective h₁⟩
  · intro y hy
    obtain ⟨x, hx⟩ := e.surjective (ψ (e' y))
    have h₁ := LinearMap.congr_fun hH' (e' y)
    have h₂ := LinearMap.congr_fun hψ.2 (e' y)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      hd', hy, map_zero, add_zero, ← hx, hd, hf] at h₁ h₂
    refine ⟨x, e.injective (h₂.symm.trans (map_zero e).symm), ?_⟩
    obtain ⟨z, hz⟩ := e'.surjective (H' (e' y))
    rw [← hz, hd', ← map_sub] at h₁
    exact ⟨z, e'.injective h₁.symm⟩

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N}

/-- **The guard of an admissible multi-diagram** for all generators of a pair, with the value at the
basepoint prescribed. -/
theorem hasBlockGuard_univ (hk : D.k = 1) (hij : i ≠ j) (hD : D.IsAdmissible) (T : Set (Fin N)) :
    HasBlockGuard D T (range D.w) (univ : Set (D.Generator i j)) := by
  intro x _ φ n g P hP _ hg hgw hle
  let m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  have hP' := isMultiPeriodicDomain_of_blockDomains hP
  have hQ := isMultiPeriodicDomain_of_blockDomains (add_mem (sub_const_mem_blockDomains hk m hij
    (mem_univ i) (mem_univ j) hg) (blockDomains_mono (subset_univ T) hP))
  have hw := hgw (D.w m) ⟨m, rfl⟩
  have hPw : P (D.w m) = 0 := (hP' i).2.1 _ ⟨m, rfl⟩
  by_contra! hne
  obtain ⟨p, hp, hne⟩ := hne
  obtain ⟨-, q, hq, hlt⟩ := hD _ hQ ⟨p, hp, by simp only [Pi.add_apply]; omega⟩
  have := hle q hq
  simp only [Pi.add_apply] at hlt
  omega

/-- Two related families of an admissible multi-diagram and a third one. -/
theorem isHalfSetting_univ (hk : D.k = 1) (hD : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (h : AreEquivalentFamilies (D.w m) (D.curve j) (D.curve l)) :
    IsHalfSetting D m .hat i {j, l} fun _ => univ where
  one := hk
  ne := by
    rintro b (rfl | rfl)
    exacts [hij, hil]
  side := isSide_pair h hjl (hD.pair hjl)
  closed b _ hib := isClassClosed_univ _
  guard b hb := hasBlockGuard_univ hk (by
    rcases hb with rfl | rfl
    exacts [hij, hil]) hD _
  strong h := absurd (show (-1 : ℤ) = 0 from h) (by norm_num)

/-- **Products with the part of level zero** of a chain at the second vertex. -/
theorem triangleMap_zeroPart_right (hk : D.k = 1) (hil : i ≠ l) {K : D.FamilyOn}
    (hneg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) n, n < 0 →
      triangles m K x y v n = 0) (x : D.Generator i j) (v : D.Generator i l)
    (t : torsionGenerators D m j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
        (Finsupp.single x 1 ⊗ₜ zeroPart m t) v =
      cornerSum (fun x (y : torsionGenerators D m j l) v => triangles m K x y.1 v) t x v 0 := by
  rw [cornerSum]
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t t' h h' =>
    rw [map_add, TensorProduct.tmul_add, map_add, Finsupp.add_apply, h, h',
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  | single p r =>
    have hp := mem_Iic.1 p.2.2
    rw [Finsupp.sum_single_index (zero_mul _), zeroPart_single, zero_add]
    by_cases h : (p.2 : ℤ) = 0
    · rw [if_pos h, h, ← triangleMap_single_apply hk m hil K]
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp
    · rw [hneg _ _ _ _ (by omega), mul_zero, if_neg h]
      simp

/-- **Products with the part of level zero** of a chain at the first vertex. -/
theorem triangleMap_zeroPart_left (hk : D.k = 1) (hil : i ≠ l) {K : D.FamilyOn}
    (hneg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) n, n < 0 →
      triangles m K x y v n = 0) (y : D.Generator j l) (v : D.Generator i l)
    (t : torsionGenerators D m i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
        (zeroPart m t ⊗ₜ Finsupp.single y 1) v =
      cornerSum (fun y (x : torsionGenerators D m i j) v => triangles m K x.1 y v) t y v 0 := by
  rw [cornerSum]
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t t' h h' =>
    rw [map_add, TensorProduct.add_tmul, map_add, Finsupp.add_apply, h, h',
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  | single p r =>
    have hp := mem_Iic.1 p.2.2
    rw [Finsupp.sum_single_index (zero_mul _), zeroPart_single, zero_add]
    by_cases h : (p.2 : ℤ) = 0
    · rw [if_pos h, h, ← triangleMap_single_apply hk m hil K]
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp
    · rw [hneg _ _ _ _ (by omega), mul_zero, if_neg h]
      simp

/-- The hat differential of a path on the level of hat. -/
theorem pathDifferential_hatLevelEquiv (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (P : D.PathOn)
    (v : D.Generator i j →₀ ZMod 2) :
    pathDifferential m .hat (univ : Set (D.Generator i j)) P
        (hatLevelEquiv (ZMod 2) (Equiv.Set.univ _) v) =
      hatLevelEquiv (ZMod 2) (Equiv.Set.univ _) ((D.pair i j hij).hatDifferential P v) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := (D.pair i j hij).finite_generator
  exact levelMap_hatLevelEquiv (FlavourLevels.setCount_of_neg (D := D.pair i j hij) m P univ) _ _
    (fun x y => MinusTriangle.levelCount_zero (a := range ∘ D.curve i) (b := range ∘ D.curve j) D.w
      m P x.1 y.1) v

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The cycle `u` of the related families `j` and `l` is a *unit*: it consists of torsion
generators, and the products with it on both sides are bijective on homology. -/
structure IsUnitCycle (Δ : MultiAnalyticData D) (m : Fin D.k) (hjl : j ≠ l) (Q : D.PathOn)
    (u : D.Generator j l →₀ ZMod 2) : Prop where
  /-- It consists of torsion generators. -/
  mem_torsion : ∀ y ∈ u.support, y ∈ torsionGenerators D m j l
  /-- It is a cycle. -/
  map_eq_zero : (D.pair j l hjl).hatDifferential Q u = 0
  /-- Products on the right. -/
  right : ∀ {i : Fin N} (hij : i ≠ j) (hil : i ≠ l) {P R : D.PathOn} {K : D.FamilyOn},
    Δ.IsRegularPath 3 i j hij P → Δ.IsRegularPath 3 i l hil R → IsFamilyOver Δ i j l P Q R K →
      IsHomologyBijective ((D.pair i j hij).hatDifferential P)
        ((D.pair i l hil).hatDifferential R) fun x =>
          triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K (x ⊗ₜ u)
  /-- Products on the left. -/
  left : ∀ {o : Fin N} (hlo : l ≠ o) (hjo : j ≠ o) {P R : D.PathOn} {K : D.FamilyOn},
    Δ.IsRegularPath 3 l o hlo P → Δ.IsRegularPath 3 j o hjo R → IsFamilyOver Δ j l o Q P R K →
      IsHomologyBijective ((D.pair l o hlo).hatDifferential P)
        ((D.pair j o hjo).hatDifferential R) fun y =>
          triangleMap (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) D.w K (u ⊗ₜ y)

/-- **Related families have a unit.** -/
theorem exists_isUnitCycle (hk : D.k = 1) (hD : D.IsAdmissible) {Δ : MultiAnalyticData D}
    {hjl : j ≠ l} (h : AreEquivalentFamilies (D.w m) (D.curve j) (D.curve l)) {Q : D.PathOn}
    (hQ : Δ.IsRegularPath 3 j l hjl Q) : ∃ u, IsUnitCycle Δ m hjl Q u := by
  have H := isSide_pair h hjl (hD.pair hjl)
  have hj : j ∈ ({j, l} : Set (Fin N)) := by simp
  have hl : l ∈ ({j, l} : Set (Fin N)) := by simp
  obtain ⟨θ, hθ⟩ := H.exists_isTopGenerator hk hjl hj hl hQ
  obtain ⟨δ, hδ, -⟩ := exists_hasProductDegree
  refine ⟨zeroPart m (torsionPart m θ), fun y hy => ?_, ?_, ?_, ?_⟩
  · by_contra hy'
    refine Finsupp.mem_support_iff.1 hy ?_
    rw [zeroPart, LinearMap.comp_apply, hatPart_of_notMem hy']
  · refine ((isTopGenerator_ofBlock_iff hδ H hk hjl hj hl hQ
      (degree_of_isTopGenerator hδ H hk hjl hj hl hQ hθ) (levelDifferential_torsionPart hjl hθ)).1
        ?_).map_eq_zero
    rwa [(exists_isTopCycle_torsionPart hjl hθ).1]
  · intro i hij hil P R K hP hR hK
    have := (D.pair i j hij).finite_generator
    have := (D.pair i l hil).finite_generator
    have hK' : Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K := by
      rwa [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hjl,
        trianglePaths_snd _ _ _ hij, trianglePaths_top]
    have hneg := fun (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) n hn =>
      triangles_of_neg hK' m x y v (n := n) hn
    have hφ : IsUpperMap (f := .hat) (S₁ := (univ : Set (D.Generator i j)))
        (S₃ := (univ : Set (D.Generator i l))) Δ m hjl P R _ :=
      ⟨Q, θ, triangles m K, hQ, hθ, fun _ => ⟨K, hK', fun _ _ _ _ _ _ _ _ => rfl⟩, rfl⟩
    exact isHomologyBijective_of_hasHomotopyInverse _ _
      ((isHalfSetting_univ hk hD hij hjl hil h).hasInverseAt_upper hj hl
        (fun y _ => fun _ _ _ => iff_of_true trivial trivial) hP hR hφ)
      (pathDifferential_hatLevelEquiv hk m hij P) (pathDifferential_hatLevelEquiv hk m hil R)
      (levelMap_hatLevelEquiv (fun x v n hn => cornerSum_of_neg (fun x y v n hn => hneg _ _ _ n hn)
        _ x v hn) _ _ (f := triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          D.w K ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip _) fun x v =>
            triangleMap_zeroPart_right hk hil hneg x.1 v.1 _)
  · intro o hlo hjo P R K hP hR hK
    have := (D.pair l o hlo).finite_generator
    have := (D.pair j o hjo).finite_generator
    have hK' : Δ.IsRegularFamily 3 (trianglePaths j o Q P R) j l o K := by
      rwa [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hlo,
        trianglePaths_snd _ _ _ hjl, trianglePaths_top]
    have hneg := fun (x : D.Generator j l) (y : D.Generator l o) (v : D.Generator j o) n hn =>
      triangles_of_neg hK' m x y v (n := n) hn
    have hφ : IsLowerMap (f := .hat) (S₂ := (univ : Set (D.Generator l o)))
        (S₃ := (univ : Set (D.Generator j o))) Δ m hjl P R _ :=
      ⟨Q, θ, triangles m K, hQ, hθ, fun _ => ⟨K, hK', fun _ _ _ _ _ _ _ _ => rfl⟩, rfl⟩
    exact isHomologyBijective_of_hasHomotopyInverse _ _
      ((isHalfSetting_univ hk hD hjo.symm hjl hlo.symm h).hasInverseAt_lower hj hl
        (fun y _ => fun _ _ _ => iff_of_true trivial trivial) hP hR hφ)
      (pathDifferential_hatLevelEquiv hk m hlo P) (pathDifferential_hatLevelEquiv hk m hjo R)
      (levelMap_hatLevelEquiv (fun y v n hn => cornerSum_of_neg (fun y x v n hn => hneg _ _ _ n hn)
        _ y v hn) _ _ (f := triangleMap (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
          D.w K ∘ₗ TensorProduct.mk (ZMod 2) _ _ _) fun y v =>
            triangleMap_zeroPart_left hk hjo hneg y.1 v.1 _)

end FurtherProofs.ContactClass

end
