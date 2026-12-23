/-
Homotopy equivalences of sequences of modules that keep a second grading.
-/
import Canon.LinkPoly.FoamEvaluation.Homology

/-!
# Graded homotopy equivalences

A sequence of modules over a `k`-algebra `R` with maps `d i i'` and with `k`-submodules for a
second degree is compared with another one by maps in both directions and homotopies, all keeping
that degree.  Such data compose, reduce modulo an ideal, extend along an algebra `L` over `k` and
induce isomorphisms of the homology of every part.

* `GlFoam.GradedHomotopyPair`: such data exist.
* `GlFoam.GradedHomotopyPair.trans`: they compose.
* `GlFoam.GradedHomotopyPair.quotient`, `GlFoam.GradedHomotopyPair.baseChange`: reduction modulo an
  ideal and extension of the coefficients.
* `GlFoam.GradedHomotopyPair.nonempty_bigradedHomology_equiv`: isomorphisms of homology.
-/

open TensorProduct

namespace GlFoam

variable (k : Type) {R : Type} [CommRing k] [CommRing R]
variable {A B C : ℤ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module k (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] [∀ i, Module k (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module k (C i)]

/-- The maps `d` and `d'` are homotopy equivalent by linear maps in both directions and homotopies
that send the part `P i j` into the part `P' i j` and lower the first index alone. -/
def GradedHomotopyPair (d : ∀ i i', A i →ₗ[R] A i') (d' : ∀ i i', B i →ₗ[R] B i')
    (P : ∀ i, ℤ → Submodule k (A i)) (P' : ∀ i, ℤ → Submodule k (B i)) : Prop :=
  ∃ (f : ∀ i, A i →ₗ[R] B i) (g : ∀ i, B i →ₗ[R] A i) (u : ∀ i i', A i →ₗ[R] A i')
    (v : ∀ i i', B i →ₗ[R] B i'),
    ((∀ i i', i + 1 = i' → ∀ x, f i' (d i i' x) = d' i i' (f i x)) ∧
      (∀ i i', i + 1 = i' → ∀ x, g i' (d' i i' x) = d i i' (g i x))) ∧
    ((∀ i₀ i i₁, i₀ + 1 = i → i + 1 = i₁ →
        ∀ x, g i (f i x) = x + d i₀ i (u i i₀ x) + u i₁ i (d i i₁ x)) ∧
      (∀ i₀ i i₁, i₀ + 1 = i → i + 1 = i₁ →
        ∀ y, f i (g i y) = y + d' i₀ i (v i i₀ y) + v i₁ i (d' i i₁ y))) ∧
    ((∀ i j x, x ∈ P i j → f i x ∈ P' i j) ∧ ∀ i j y, y ∈ P' i j → g i y ∈ P i j) ∧
    (∀ i i', i' + 1 = i → ∀ j x, x ∈ P i j → u i i' x ∈ P i' j) ∧
      ∀ i i', i' + 1 = i → ∀ j y, y ∈ P' i j → v i i' y ∈ P' i' j

variable {k} {d : ∀ i i', A i →ₗ[R] A i'} {d' : ∀ i i', B i →ₗ[R] B i'}
  {d'' : ∀ i i', C i →ₗ[R] C i'} {P : ∀ i, ℤ → Submodule k (A i)}
  {P' : ∀ i, ℤ → Submodule k (B i)} {P'' : ∀ i, ℤ → Submodule k (C i)}

namespace GradedHomotopyPair

/-- Every sequence is equivalent to itself. -/
theorem refl (d : ∀ i i', A i →ₗ[R] A i') (P : ∀ i, ℤ → Submodule k (A i)) :
    GradedHomotopyPair k d d P P := by
  refine ⟨fun _ => LinearMap.id, fun _ => LinearMap.id, fun _ _ => 0, fun _ _ => 0,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ⟨?_, ?_⟩, ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩,
    fun _ _ _ _ _ _ => Submodule.zero_mem _, fun _ _ _ _ _ _ => Submodule.zero_mem _⟩
  all_goals intro _ _ _ _ _ x; simp

/-- The relation is symmetric. -/
theorem symm (h : GradedHomotopyPair k d d' P P') : GradedHomotopyPair k d' d P' P :=
  let ⟨f, g, u, v, ⟨hf, hg⟩, ⟨hgf, hfg⟩, ⟨pf, pg⟩, pu, pv⟩ := h
  ⟨g, f, v, u, ⟨hg, hf⟩, ⟨hfg, hgf⟩, ⟨pg, pf⟩, pv, pu⟩

/-- The relation is transitive: the homotopies of a composite are `u + g u' f` and `v' + f' v g'`. -/
theorem trans (h : GradedHomotopyPair k d d' P P') (h' : GradedHomotopyPair k d' d'' P' P'') :
    GradedHomotopyPair k d d'' P P'' := by
  obtain ⟨f, g, u, v, ⟨hf, hg⟩, ⟨hgf, hfg⟩, ⟨pf, pg⟩, pu, pv⟩ := h
  obtain ⟨f', g', u', v', ⟨hf', hg'⟩, ⟨hgf', hfg'⟩, ⟨pf', pg'⟩, pu', pv'⟩ := h'
  refine ⟨fun i => (f' i).comp (f i), fun i => (g i).comp (g' i),
    fun i i' => u i i' + ((g i').comp (u' i i')).comp (f i),
    fun i i' => v' i i' + ((f' i').comp (v i i')).comp (g' i),
    ⟨fun i i' hi x => ?_, fun i i' hi x => ?_⟩,
    ⟨fun i₀ i i₁ h₀ h₁ x => ?_, fun i₀ i i₁ h₀ h₁ x => ?_⟩,
    ⟨fun i j x hx => pf' i j _ (pf i j x hx), fun i j x hx => pg i j _ (pg' i j x hx)⟩,
    fun i i' hi j x hx => Submodule.add_mem _ (pu i i' hi j x hx)
      (pg i' j _ (pu' i i' hi j _ (pf i j x hx))),
    fun i i' hi j x hx => Submodule.add_mem _ (pv' i i' hi j x hx)
      (pf' i' j _ (pv i i' hi j _ (pg' i j x hx)))⟩
  · simp [hf i i' hi, hf' i i' hi]
  · simp [hg i i' hi, hg' i i' hi]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply]
    rw [hgf' i₀ i i₁ h₀ h₁, map_add, map_add, hgf i₀ i i₁ h₀ h₁, hg i₀ i h₀, ← hf i i₁ h₁,
      map_add]
    abel
  · simp only [LinearMap.comp_apply, LinearMap.add_apply]
    rw [hfg i₀ i i₁ h₀ h₁, map_add, map_add, hfg' i₀ i i₁ h₀ h₁, hf' i₀ i h₀, ← hg' i i₁ h₁,
      map_add]
    abel

/-- The reduction modulo an ideal of an equivalence. -/
theorem quotient [Algebra k R] [∀ i, IsScalarTower k R (A i)] [∀ i, IsScalarTower k R (B i)]
    (I : Ideal R)
    {dq : ∀ i i', (A i ⧸ I • (⊤ : Submodule R (A i))) →ₗ[R] A i' ⧸ I • (⊤ : Submodule R (A i'))}
    {dq' : ∀ i i', (B i ⧸ I • (⊤ : Submodule R (B i))) →ₗ[R] B i' ⧸ I • (⊤ : Submodule R (B i'))}
    (hd : ∀ i i' x, dq i i' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (d i i' x))
    (hd' : ∀ i i' x, dq' i i' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (d' i i' x))
    (h : GradedHomotopyPair k d d' P P') :
    GradedHomotopyPair k dq dq'
      (fun i j => (P i j).map ((Submodule.mkQ (I • (⊤ : Submodule R (A i)))).restrictScalars k))
      (fun i j =>
        (P' i j).map ((Submodule.mkQ (I • (⊤ : Submodule R (B i)))).restrictScalars k)) := by
  obtain ⟨f, g, u, v, ⟨hf, hg⟩, ⟨hgf, hfg⟩, ⟨pf, pg⟩, pu, pv⟩ := h
  have hle : ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (φ : M →ₗ[R] N), I • (⊤ : Submodule R M) ≤ (I • (⊤ : Submodule R N)).comap φ := fun φ =>
    Submodule.map_le_iff_le_comap.1 (by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top)
  refine ⟨fun i => Submodule.mapQ _ _ (f i) (hle _), fun i => Submodule.mapQ _ _ (g i) (hle _),
    fun i i' => Submodule.mapQ _ _ (u i i') (hle _),
    fun i i' => Submodule.mapQ _ _ (v i i') (hle _),
    ⟨fun i i' hi x => ?_, fun i i' hi x => ?_⟩,
    ⟨fun i₀ i i₁ h₀ h₁ x => ?_, fun i₀ i i₁ h₀ h₁ x => ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [hd, hd', hf i i' hi]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [hd, hd', hg i i' hi]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [hd, hgf i₀ i i₁ h₀ h₁]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [hd', hfg i₀ i i₁ h₀ h₁]
  · rintro i j _ ⟨x, hx, rfl⟩
    exact ⟨_, pf i j x hx, rfl⟩
  · rintro i j _ ⟨x, hx, rfl⟩
    exact ⟨_, pg i j x hx, rfl⟩
  · rintro i i' hi j _ ⟨x, hx, rfl⟩
    exact ⟨_, pu i i' hi j x hx, rfl⟩
  · rintro i i' hi j _ ⟨x, hx, rfl⟩
    exact ⟨_, pv i i' hi j x hx, rfl⟩

/-- The extension of the coefficients of an equivalence. -/
theorem baseChange (L : Type) [CommRing L] [Algebra k L] [Algebra k R]
    [∀ i, IsScalarTower k R (A i)] [∀ i, IsScalarTower k R (B i)]
    (h : GradedHomotopyPair k d d' P P') :
    GradedHomotopyPair L (fun i i' => ((d i i').restrictScalars k).baseChange L)
      (fun i i' => ((d' i i').restrictScalars k).baseChange L)
      (fun i j => (P i j).baseChange L) fun i j => (P' i j).baseChange L := by
  obtain ⟨f, g, u, v, ⟨hf, hg⟩, ⟨hgf, hfg⟩, ⟨pf, pg⟩, pu, pv⟩ := h
  have key : ∀ {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
      (φ : M →ₗ[k] N) (p : Submodule k M) (q : Submodule k N), (∀ x ∈ p, φ x ∈ q) →
      ∀ z ∈ p.baseChange L, φ.baseChange L z ∈ q.baseChange L := by
    intro M N _ _ _ _ φ p q hpq z hz
    rw [Submodule.baseChange_eq_span] at hz ⊢
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      exact Submodule.subset_span ⟨φ x, hpq x hx, by simp⟩
    | zero => simp
    | add w w' _ _ hw hw' => simpa using Submodule.add_mem _ hw hw'
    | smul a w _ hw => simpa using Submodule.smul_mem _ a hw
  refine ⟨fun i => ((f i).restrictScalars k).baseChange L,
    fun i => ((g i).restrictScalars k).baseChange L,
    fun i i' => ((u i i').restrictScalars k).baseChange L,
    fun i i' => ((v i i').restrictScalars k).baseChange L,
    ⟨fun i i' hi z => ?_, fun i i' hi z => ?_⟩,
    ⟨fun i₀ i i₁ h₀ h₁ z => ?_, fun i₀ i i₁ h₀ h₁ z => ?_⟩,
    ⟨fun i j => key _ _ _ (pf i j), fun i j => key _ _ _ (pg i j)⟩,
    fun i i' hi j => key _ _ _ (pu i i' hi j), fun i i' hi j => key _ _ _ (pv i i' hi j)⟩
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [hf i i' hi]
    | add z w hz hw => simp [hz, hw]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [hg i i' hi]
    | add z w hz hw => simp [hz, hw]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [hgf i₀ i i₁ h₀ h₁, TensorProduct.tmul_add]
    | add z w hz hw => simp only [map_add, hz, hw]; abel
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [hfg i₀ i i₁ h₀ h₁, TensorProduct.tmul_add]
    | add z w hz hw => simp only [map_add, hz, hw]; abel

/-- The reduction modulo an ideal followed by the extension of the coefficients. -/
theorem specialise [Algebra k R] [∀ i, IsScalarTower k R (A i)] [∀ i, IsScalarTower k R (B i)]
    (L : Type) [CommRing L] [Algebra k L] (I : Ideal R)
    {dq : ∀ i i', (A i ⧸ I • (⊤ : Submodule R (A i))) →ₗ[R] A i' ⧸ I • (⊤ : Submodule R (A i'))}
    {dq' : ∀ i i', (B i ⧸ I • (⊤ : Submodule R (B i))) →ₗ[R] B i' ⧸ I • (⊤ : Submodule R (B i'))}
    (hd : ∀ i i' x, dq i i' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (d i i' x))
    (hd' : ∀ i i' x, dq' i i' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (d' i i' x))
    (h : GradedHomotopyPair k d d' P P') :
    GradedHomotopyPair L (fun i i' => ((dq i i').restrictScalars k).baseChange L)
      (fun i i' => ((dq' i i').restrictScalars k).baseChange L)
      (fun i j => ((P i j).map
        ((Submodule.mkQ (I • (⊤ : Submodule R (A i)))).restrictScalars k)).baseChange L)
      fun i j => ((P' i j).map
        ((Submodule.mkQ (I • (⊤ : Submodule R (B i)))).restrictScalars k)).baseChange L :=
  (quotient I hd hd' h).baseChange L

/-- An equivalence gives isomorphisms of the homology of every part. -/
theorem nonempty_bigradedHomology_equiv [Algebra k R] [∀ i, IsScalarTower k R (A i)]
    [∀ i, IsScalarTower k R (B i)] (h : GradedHomotopyPair k d d' P P') (i j : ℤ) :
    Nonempty (BigradedHomology (fun i i' => (d i i').restrictScalars k) P i j ≃ₗ[k]
      BigradedHomology (fun i i' => (d' i i').restrictScalars k) P' i j) := by
  obtain ⟨f, g, u, v, ⟨hf, hg⟩, ⟨hgf, hfg⟩, ⟨pf, pg⟩, pu, pv⟩ := h
  have h₀ : i - 1 + 1 = i := by omega
  set S := P i j ⊓ LinearMap.ker ((d i (i + 1)).restrictScalars k)
  set S' := P' i j ⊓ LinearMap.ker ((d' i (i + 1)).restrictScalars k)
  have hS : ∀ x ∈ S, f i x ∈ S' := fun x hx =>
    ⟨pf i j x hx.1, show d' i (i + 1) (f i x) = 0 by
      rw [← hf i (i + 1) rfl, show d i (i + 1) x = 0 from hx.2, map_zero]⟩
  have hS' : ∀ y ∈ S', g i y ∈ S := fun y hy =>
    ⟨pg i j y hy.1, show d i (i + 1) (g i y) = 0 by
      rw [← hg i (i + 1) rfl, show d' i (i + 1) y = 0 from hy.2, map_zero]⟩
  refine ⟨LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ (((f i).restrictScalars k).restrict hS) ?_)
    (Submodule.mapQ _ _ (((g i).restrictScalars k).restrict hS') ?_) ?_ ?_⟩
  · rintro ⟨x, hx⟩ ⟨a, ha, hax⟩
    exact ⟨f (i - 1) a, pf _ _ a ha,
      (hf (i - 1) i h₀ a).symm.trans (congrArg (f i) hax)⟩
  · rintro ⟨y, hy⟩ ⟨a, ha, hay⟩
    exact ⟨g (i - 1) a, pg _ _ a ha,
      (hg (i - 1) i h₀ a).symm.trans (congrArg (g i) hay)⟩
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
    refine (Submodule.Quotient.eq _).2 ⟨v i (i - 1) y.1, pv i (i - 1) h₀ j _ y.2.1, ?_⟩
    have hy : d' i (i + 1) y.1 = 0 := y.2.2
    show d' (i - 1) i (v i (i - 1) y.1) = f i (g i y.1) - y.1
    rw [hfg (i - 1) i (i + 1) h₀ rfl, hy, map_zero, add_zero, add_sub_cancel_left]
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    refine (Submodule.Quotient.eq _).2 ⟨u i (i - 1) x.1, pu i (i - 1) h₀ j _ x.2.1, ?_⟩
    have hx : d i (i + 1) x.1 = 0 := x.2.2
    show d (i - 1) i (u i (i - 1) x.1) = g i (f i x.1) - x.1
    rw [hgf (i - 1) i (i + 1) h₀ rfl, hx, map_zero, add_zero, add_sub_cancel_left]

end GradedHomotopyPair

end GlFoam
