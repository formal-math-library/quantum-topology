import Canon.Lemmas.FloerTheory.LargeSurgery.ClassSum
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Invariance
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.SpinClassCard

/-!
# The number of towers modulo a prime

At a generic path of a diagram of a rational homology sphere the cycles of the folded complex of
all generators modulo a prime `q` exceed the boundaries by the sum of the numbers of the
structures.  This is a number of `q` and the oriented manifold, carried by orientation preserving
diffeomorphisms.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.HasPrimeCount`: the numbers serve every
  diagram.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.primeCount`: the number.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_hasPrimeCount`: the numbers exist.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.primeCount_congr`: invariance.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.holdsForGenericPath_primeCount`: the number on
  every diagram. -/

open scoped Manifold ContDiff Polynomial

open Set Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory

/-- The numbers `n q` are the excess of the folded cycles of all generators modulo `q` over the
boundaries, at the generic paths of every diagram of positive genus and every system. -/
def HasPrimeCount {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (n : ℕ → ℤ) : Prop :=
  ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations,
    D.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime →
      (finrank (ZMod q) (LinearMap.ker (foldedDifferential
          fun (x y : (univ : Set D.Generator)) k =>
            (integralCoefficients or J univ x y k : ZMod q))) : ℤ) =
        finrank (ZMod q) (LinearMap.range (foldedDifferential
          fun (x y : (univ : Set D.Generator)) k =>
            (integralCoefficients or J univ x y k : ZMod q))) + n q

/-- The number of towers modulo `q`, or zero when no such numbers exist. -/
def primeCount (q : ℕ) (M : BordismB.ClosedOrientedManifold 3) : ℤ :=
  open scoped Classical in
  if h : ∃ n, HasPrimeCount M.orientation n then h.choose q else 0

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- No class of discs, no count. -/
theorem integralCoefficients_eq_zero_of_isEmpty {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) {x y : (univ : Set D.Generator)} (n : ℤ)
    (h : IsEmpty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x.1 : D.SymProduct) (y.1 : D.SymProduct))) :
    integralCoefficients or J univ x y n = 0 := by
  change AnalyticDiagram.integralHomology.count _ _ _ _ _ _ _ _ n = 0
  unfold AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  · exact @finsum_of_isEmpty _ _ _ h _

omit [CompactSpace Y] in
/-- Finitely many generic properties hold together. -/
theorem holdsForGenericPath_forall_mem {D : AnalyticDiagram o} {ι : Type*} (s : Finset ι)
    {P : ι → D.StructurePath → Prop} {Q : D.StructurePath → Prop}
    (hQ : D.HoldsForGenericPath Q) (hP : ∀ i ∈ s, D.HoldsForGenericPath (P i)) :
    D.HoldsForGenericPath fun J => ∀ i ∈ s, P i J := by
  classical
  induction s using Finset.induction_on with
  | empty => exact AnalyticDiagram.holdsForGenericPath_mono hQ fun J _ i hi => by simp at hi
  | insert a s ha ih =>
    refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
      (hP a (Finset.mem_insert_self a s)) (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)))
      fun J hJ i hi => ?_
    obtain rfl | hi := Finset.mem_insert.1 hi
    exacts [hJ.1, hJ.2 i hi]

/-- **The generators split into the structures**: the numbers of the structures add up. -/
theorem hasPrimeCount_sum
    [Fintype (Manifold.VectorFieldClass (𝓡 3) Y)] {m : Manifold.VectorFieldClass (𝓡 3) Y → ℕ → ℤ}
    (hm : ∀ t, ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations,
      D.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime →
        (finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y k =>
            (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q))) : ℤ) =
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y k =>
            (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q))) + m t q) :
    HasPrimeCount o fun q => ∑ t, m t q := by
  classical
  intro D hg or
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  choose σ hσ using fun x : D.Generator =>
    (SpinClass.existsUnique_mem_spinGenerators D x).exists
  have huniq : ∀ {x : D.Generator} {t}, x ∈ D.spinGenerators t → σ x = t := fun {x _} h =>
    (SpinClass.existsUnique_mem_spinGenerators D x).unique (hσ x) h
  let E : (Σ t, D.spinGenerators t) ≃ (univ : Set D.Generator) :=
    { toFun := fun p => ⟨p.2.1, mem_univ _⟩
      invFun := fun y => ⟨σ y.1, y.1, hσ y.1⟩
      left_inv := by
        rintro ⟨t, y, hy⟩
        obtain rfl := huniq hy
        rfl
      right_inv := fun _ => rfl }
  refine AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath_forall_mem Finset.univ
    (AnalyticBridge.holdsForGenericPath_isRegular D (show 0 < D.genus + 1 - 1 by omega))
    fun t _ => hm t D hg or) fun J hJ q hq => ?_
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hk, hr⟩ := LargeSurgery.finrank_folded_sigma (K := ZMod q)
    (c := fun (x y : (univ : Set D.Generator)) k => (integralCoefficients or J univ x y k : ZMod q))
    (cc := fun t (x y : D.spinGenerators t) k =>
      (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q))
    E (fun _ _ _ _ => rfl) fun i j x y k hne => by
      rw [integralCoefficients_eq_zero_of_isEmpty or J k
        ⟨fun φ => hne (SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D x.2 y.2 φ)⟩,
        Int.cast_zero]
  rw [hk, hr, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => hJ t (Finset.mem_univ t) q hq

/-- **The numbers exist**, granted the matchings of the steps between stages. -/
theorem exists_hasPrimeCount (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) [ConnectedSpace Y]
    (hstep : ∀ t, ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } .infinity t A B →
        HaveMatchedHomologies A B .infinity t) :
    ∃ n, HasPrimeCount o n := by
  have := (NegativeDefinite.finite_and_natCard_vectorFieldClass o hY).1
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) Y)
  choose m hm using fun t => exists_classDimensions (t := t) hY (hstep t)
  exact ⟨_, hasPrimeCount_sum hm⟩

/-- **The number on every diagram** of the manifold. -/
theorem holdsForGenericPath_primeCount (hn : ∃ n, HasPrimeCount o n) (D : AnalyticDiagram o)
    (hg : 0 < D.genus) (or : D.Orientations) :
    D.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime →
      (finrank (ZMod q) (LinearMap.ker (foldedDifferential
          fun (x y : (univ : Set D.Generator)) k =>
            (integralCoefficients or J univ x y k : ZMod q))) : ℤ) =
        finrank (ZMod q) (LinearMap.range (foldedDifferential
          fun (x y : (univ : Set D.Generator)) k =>
            (integralCoefficients or J univ x y k : ZMod q))) +
          primeCount q { carrier := Y, orientation := o } := by
  refine AnalyticDiagram.holdsForGenericPath_mono (hn.choose_spec D hg or) fun J hJ q hq => ?_
  rw [primeCount, dif_pos hn]
  exact hJ q hq

omit [CompactSpace Y] in
/-- Two families of numbers of one manifold agree at the primes, once it has a diagram. -/
theorem hasPrimeCount_unique {n n' : ℕ → ℤ} (hn : HasPrimeCount o n) (hn' : HasPrimeCount o n')
    (D : AnalyticDiagram o) (hg : 0 < D.genus) {q : ℕ} (hq : q.Prime) : n q = n' q := by
  obtain ⟨or⟩ := D.nonempty_orientations
  obtain ⟨J, h, h'⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (hn D hg or) (hn' D hg or))
  have := (h q hq).symm.trans (h' q hq)
  omega

variable {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

omit [CompactSpace Y] [CompactSpace Y'] in
/-- A diffeomorphism carries the numbers. -/
theorem hasPrimeCount_of_diffeomorph (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    {n : ℕ → ℤ} (hn : HasPrimeCount o n) : HasPrimeCount o' n :=
  fun D hg or => hn (pushforwardDiagram D Φ.symm (Surface.preserves_diffeomorph_symm Φ hΦ)) hg or

/-- **The number does not see orientation preserving diffeomorphisms.** -/
theorem primeCount_congr (q : ℕ) (M N : BordismB.ClosedOrientedManifold 3)
    (h : ∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) :
    primeCount q M = primeCount q N := by
  obtain ⟨φ, hφ⟩ := h
  have he : HasPrimeCount M.orientation = HasPrimeCount N.orientation :=
    funext fun n => propext ⟨hasPrimeCount_of_diffeomorph φ hφ,
      hasPrimeCount_of_diffeomorph φ.symm (Surface.preserves_diffeomorph_symm φ hφ)⟩
  classical
  have key : ∀ P Q : (ℕ → ℤ) → Prop, P = Q →
      (if h : ∃ n, P n then h.choose q else 0) = if h : ∃ n, Q n then h.choose q else 0 := by
    rintro P _ rfl
    rfl
  exact key _ _ he

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
