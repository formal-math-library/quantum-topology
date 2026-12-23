/-
The generators of conjugate diagrams and the map `η` between their complexes.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.HeegaardFloer.Conjugation.Symmetric
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# The map `η` on conjugate diagrams

The identification of the surfaces of conjugate diagrams matches the generators, those of class
`s` with those of the conjugate class.  So `η` is a bijection that commutes with `U`.

## Main results

* `FloerAnalysis.levelMap_pointCoefficient_equiv`: the map of a bijection of generators.
* `HeegaardFloer.IsConjugateDiagram.exists_matching`: the bijection of generators of one class.
* `FloerAnalysis.FloerVertex.IsConjugate.bijective_conjugationIso`: `η` is bijective.
* `FloerAnalysis.FloerVertex.IsConjugate.conjugationIso_chainU`: `η` commutes with `U`.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The map given by a bijection of generators at level difference zero moves each generator on
its level. -/
theorem levelMap_pointCoefficient_equiv {G G' : Type*} (e : G ≃ G') {r : G → G' → Prop}
    (hr : ∀ x y, r x y ↔ y = e x) (L : Set ℤ) :
    levelMap (pointCoefficient r) L =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id : G × L → G' × L) := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, levelMap,
    Finsupp.linearCombination_single, finsum_eq_single _ (e p.1, p.2)]
  · simp [pointCoefficient, hr, Prod.map]
  · rintro ⟨y, j⟩ hne
    rw [Finsupp.single_eq_zero, pointCoefficient, if_neg]
    rintro ⟨hj, hy⟩
    exact hne (Prod.ext ((hr _ _).1 hy) (Subtype.ext (show (j : ℤ) = (p.2 : ℤ) by simp at hj; omega)))

/-- A map of tuples carries a tuple to at most one tuple of a given length. -/
theorem Carries.unique {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n n' : ℕ}
    {h : S → S'} {x : SymmetricProductSpace S n} {y y' : SymmetricProductSpace S' n'}
    (hy : Carries h x y) (hy' : Carries h x y') : y = y' := by
  obtain ⟨p, σ, rfl, rfl⟩ := hy
  obtain ⟨q, τ, hq, rfl⟩ := hy'
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 hq.symm
  refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ.trans (π.trans σ.symm), ?_⟩
  subst hπ
  funext i
  simp

/-- What a homeomorphism carries, its inverse carries back. -/
theorem Carries.symm {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n n' : ℕ}
    {h : S ≃ₜ S'} {x : SymmetricProductSpace S n} {y : SymmetricProductSpace S' n'}
    (hy : Carries h x y) : Carries h.symm y x := by
  obtain ⟨p, σ, rfl, rfl⟩ := hy
  refine ⟨h ∘ p ∘ σ, σ.symm, rfl, congrArg SymmetricProductSpace.mk ?_⟩
  funext i
  simp

/-- What two maps carry in turn, their composite carries. -/
theorem Carries.trans {S S' S'' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [TopologicalSpace S''] {n n' n'' : ℕ} {h : S → S'} {k : S' → S''}
    {x : SymmetricProductSpace S n} {y : SymmetricProductSpace S' n'}
    {z : SymmetricProductSpace S'' n''} (hy : Carries h x y) (hz : Carries k y z) :
    Carries (k ∘ h) x z := by
  obtain ⟨p, σ, rfl, rfl⟩ := hy
  obtain ⟨q, τ, hq, rfl⟩ := hz
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (h ∘ p ∘ σ) q).1 hq.symm
  refine ⟨p, τ.trans (π.trans σ), rfl, ?_⟩
  subst hπ
  rfl

end FloerAnalysis

namespace HeegaardFloer.IsConjugateDiagram

open FloerAnalysis

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} {h : D.Surface ≃ₜ D'.Surface}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Two families of disjoint non-empty sets with the same members differ by a bijection of their
indices. -/
theorem exists_equiv_of_range_eq {n n' : ℕ} {A : Fin n → Set M} {B : Fin n' → Set M}
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hA' : ∀ i, (A i).Nonempty) (hB' : ∀ i, (B i).Nonempty) (h : Set.range B = Set.range A) :
    ∃ τ : Fin n' ≃ Fin n, ∀ i, B i = A (τ i) := by
  choose τ hτ using fun i => h.le ⟨i, rfl⟩
  have inj : ∀ {m : ℕ} {C : Fin m → Set M}, (Pairwise fun i j => Disjoint (C i) (C j)) →
      (∀ i, (C i).Nonempty) → Function.Injective C := fun {m C} hC hC' i j e => by
    by_contra hij
    exact (hC' i).not_subset_empty fun p hp => (hC hij).le_bot ⟨hp, e ▸ hp⟩
  refine ⟨Equiv.ofBijective τ ⟨fun i j e => inj hB hB' ((hτ i).symm.trans ((congrArg A e).trans (hτ j))),
    fun k => ?_⟩, fun i => (hτ i).symm⟩
  obtain ⟨i, hi⟩ := h.ge ⟨k, rfl⟩
  exact ⟨i, inj hA hA' ((hτ i).trans hi)⟩

/-- Lower circles of the conjugate are the upper circles, renumbered. -/
theorem exists_lower_equiv (hh : IsConjugateDiagram D D' h) :
    ∃ τ : Fin (D'.genus + 1 - 1) ≃ Fin (D.genus + 1 - 1),
      ∀ i, Set.range (D'.inclusion ∘ D'.lower i) = Set.range (D.inclusion ∘ D.upper (τ i)) :=
  exists_equiv_of_range_eq D.isDiagram.isPointed.upper_disjoint
    D'.isDiagram.isPointed.lower_disjoint (fun _ => Set.range_nonempty _)
    (fun _ => Set.range_nonempty _) hh.2.2.2.2.2.1

/-- Upper circles of the conjugate are the lower circles, renumbered. -/
theorem exists_upper_equiv (hh : IsConjugateDiagram D D' h) :
    ∃ σ : Fin (D'.genus + 1 - 1) ≃ Fin (D.genus + 1 - 1),
      ∀ i, Set.range (D'.inclusion ∘ D'.upper i) = Set.range (D.inclusion ∘ D.lower (σ i)) :=
  exists_equiv_of_range_eq D.isDiagram.isPointed.lower_disjoint
    D'.isDiagram.isPointed.upper_disjoint (fun _ => Set.range_nonempty _)
    (fun _ => Set.range_nonempty _) hh.2.2.2.2.2.2.1

/-- A tuple on the two tori goes to a tuple on the two tori of the conjugate. -/
theorem exists_carries (hh : IsConjugateDiagram D D' h) (x : D.Generator) :
    ∃ y : D'.Generator, Carries h x.1 y.1 := by
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  obtain ⟨τ, hτ⟩ := hh.exists_lower_equiv
  obtain ⟨σ, hσ⟩ := hh.exists_upper_equiv
  have hpq : SymmetricProductSpace.mk (h ∘ p ∘ σ) = SymmetricProductSpace.mk (h ∘ q ∘ τ) := by
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ.trans (π.trans σ.symm), ?_⟩
    subst hπ
    funext i
    simp
  have mem : ∀ {c : Circle → D.Surface} {c' : Circle → D'.Surface} {u : D.Surface},
      Set.range (D'.inclusion ∘ c') = Set.range (D.inclusion ∘ c) → u ∈ Set.range c →
        h u ∈ Set.range c' := by
    rintro c c' _ e ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := e.ge ⟨t, rfl⟩
    exact ⟨t', D'.isDiagram.complexStructure.isEmbedding.injective
      (ht'.trans (congrFun hh.2.2.2.1 (c t)).symm)⟩
  exact ⟨⟨SymmetricProductSpace.mk (h ∘ q ∘ τ), ⟨h ∘ q ∘ τ, fun i => mem (hτ i) (hq (τ i)), rfl⟩,
    ⟨h ∘ p ∘ σ, fun i => mem (hσ i) (hp (σ i)), hpq⟩⟩, q, τ, hqx, rfl⟩

/-- A generator of class `s` goes to a generator of the conjugate class. -/
theorem mem_spinGenerators [TopologicalSpace.MetrizableSpace M] (hh : IsConjugateDiagram D D' h)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {x : D.Generator} {y : D'.Generator}
    (hxy : Carries h x.1 y.1) (hx : x ∈ D.spinGenerators s) :
    y ∈ D'.spinGenerators (SmoothEulerStructure.conj s) := by
  obtain ⟨p, hpx, hs⟩ := hx
  obtain ⟨p', π, hp'x, hy⟩ := hxy
  obtain ⟨τ, hτ⟩ := hh.exists_lower_equiv
  obtain ⟨σ, hσ⟩ := hh.exists_upper_equiv
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 (hpx.trans hp'x.symm)
  refine ⟨h ∘ p' ∘ π, hy, ?_⟩
  rw [hh.2.1, hh.2.2.1, show D'.inclusion D'.basepoint = D.inclusion D.basepoint by
    rw [← hh.2.2.2.2.2.2.2]; exact congrFun hh.2.2.2.1 _]
  refine hs.conjugate τ σ (π.trans ρ) hτ hσ fun k => ?_
  subst hρ
  exact congrFun hh.2.2.2.1 _

/-- **The generators of a class and of the conjugate class on conjugate diagrams** are matched by
the identification of the surfaces. -/
theorem exists_matching [TopologicalSpace.MetrizableSpace M] (hh : IsConjugateDiagram D D' h)
    {s s' : Manifold.VectorFieldClass (𝓡 3) M} (hs : SmoothEulerStructure.conj s = s')
    (hs' : SmoothEulerStructure.conj s' = s) :
    ∃ e : D.spinGenerators s ≃ D'.spinGenerators s',
      ∀ x y, Carries h x.1.1 y.1.1 ↔ y = e x := by
  choose f hf using hh.exists_carries
  choose g hg using hh.symm.exists_carries
  have hgf : ∀ x, g (f x) = x := fun x => Subtype.ext (Carries.unique (hg (f x)) (hf x).symm)
  have hfg : ∀ y, f (g y) = y := fun y => by
    refine Subtype.ext (Carries.unique (hf (g y)) ?_)
    simpa using (hg y).symm
  refine ⟨⟨fun x => ⟨f x.1, hs ▸ hh.mem_spinGenerators (hf x.1) x.2⟩,
    fun y => ⟨g y.1, hs' ▸ hh.symm.mem_spinGenerators (hg y.1) y.2⟩,
    fun x => Subtype.ext (hgf x.1), fun y => Subtype.ext (hfg y.1)⟩, fun x y => ?_⟩
  refine ⟨fun hxy => Subtype.ext (Subtype.ext (Carries.unique hxy (hf x.1))), ?_⟩
  rintro rfl
  exact hf x.1

end HeegaardFloer.IsConjugateDiagram

namespace FloerAnalysis.FloerVertex

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n : FloerVertex X f s} {n' : FloerVertex X f s'}
  {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}

/-- Where the identification of the surfaces matches the generators by a bijection, the map that
carries the tuples is the relabelling by it. -/
theorem carryTuples_eq_lmapDomain
    (e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s')
    (he : ∀ x y, Carries h x.1.1 y.1.1 ↔ y = e x) :
    n.carryTuples n' h = Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id) :=
  levelMap_pointCoefficient_equiv e he f.levels

namespace IsConjugate

/-- At conjugate vertices `η` carries the tuples. -/
theorem conjugationIso_eq (hc : n.IsConjugate n' h) (hs : SmoothEulerStructure.conj s = s') :
    n.conjugationIso n' h = n.carryTuples n' h :=
  if_pos ⟨hc, hs⟩

/-- At conjugate vertices `η` is the relabelling by a bijection of generators. -/
theorem exists_equiv (hc : n.IsConjugate n' h) (hs : SmoothEulerStructure.conj s = s')
    (hs' : SmoothEulerStructure.conj s' = s) :
    ∃ e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s',
      (∀ x y, Carries h x.1.1 y.1.1 ↔ y = e x) ∧ n.conjugationIso n' h =
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id) := by
  obtain ⟨e, he⟩ := hc.1.exists_matching hs hs'
  exact ⟨e, he, (hc.conjugationIso_eq hs).trans (carryTuples_eq_lmapDomain e he)⟩

/-- The map `η` is bijective. -/
theorem bijective_conjugationIso (hc : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s) :
    Function.Bijective (n.conjugationIso n' h) := by
  obtain ⟨e, -, he⟩ := hc.exists_equiv hs hs'
  rw [he]
  exact ⟨Finsupp.mapDomain_injective (e.prodCongr (Equiv.refl f.levels)).injective,
    Finsupp.mapDomain_surjective (e.prodCongr (Equiv.refl f.levels)).surjective⟩

/-- The map `η` commutes with `U`. -/
theorem conjugationIso_chainU (hc : n.IsConjugate n' h) (hs : SmoothEulerStructure.conj s = s')
    (hs' : SmoothEulerStructure.conj s' = s) :
    n.conjugationIso n' h ∘ₗ n.chainU = n'.chainU ∘ₗ n.conjugationIso n' h := by
  obtain ⟨e, -, he⟩ := hc.exists_equiv hs hs'
  rw [he]
  have key : Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id) ∘ₗ
        lowerLevel (ZMod 2) (n.diagram.spinGenerators s) f.levels =
      lowerLevel (ZMod 2) (n'.diagram.spinGenerators s') f.levels ∘ₗ
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id) := by
    refine Finsupp.lhom_ext fun p r => ?_
    simp only [LinearMap.comp_apply, lowerLevel, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.linearCombination_single, map_smul, Prod.map_snd, id_eq,
      Prod.map_fst]
    split_ifs with hl <;> simp
  exact key

end IsConjugate

end FloerAnalysis.FloerVertex
