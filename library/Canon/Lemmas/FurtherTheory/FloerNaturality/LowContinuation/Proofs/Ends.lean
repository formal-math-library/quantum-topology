/-
The broken pairs of a joining family that is regular in low index are even in number.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Discs
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Joining

/-!
# Broken pairs of joining families

Let a family join two paths and let all three be regular in low index on a set of generators that is
closed under classes of discs.  The solutions of a class of index one from a generator of the set
are the interior of a compact one-manifold, whose boundary points are the pairs of a solution of
index zero and an unparametrised disc of index one of one of the two paths.  So these pairs are even
in number.

## Main results

* `FurtherTheory.FloerNaturality.finite_pairsOver`: finitely many pairs over one class.
* `FurtherTheory.FloerNaturality.IsLowRegularJoining.natCard_ends_eq_zero`: their number is even.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator}
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
  {l : ℕ} {w : Fin l → D.Surface} (hw : range w = A.marked)

include hS hw in
/-- **Finitely many pairs over one class.**  Let points be given over the classes of index `i` and
of index `j`, finitely many of each exponent at the marked points and not negative there.  Then
finitely many pairs of them have their juxtaposition in a given class. -/
theorem finite_pairsOver {Ω Ω' : Type*} {M : ∀ a b : D.Generator, Cls D.lower D.upper a b → Set Ω}
    {N : ∀ a b : D.Generator, Cls D.lower D.upper a b → Set Ω'} {i j : ℤ} {x v : D.Generator}
    (hx : x ∈ S) (χ : Cls D.lower D.upper x v)
    (hM : ∀ y k, Finite {t : Σ φ : {φ : Cls D.lower D.upper x y //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ i}, M x y φ.1 //
        exponent D.lower D.upper w t.1.1 = k})
    (hN : ∀ y ∈ S, ∀ k, Finite {t : Σ φ : {φ : Cls D.lower D.upper y v //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ j}, N y v φ.1 //
        exponent D.lower D.upper w t.1.1 = k})
    (hM0 : ∀ a b φ, (M a b φ).Nonempty → ∀ i n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n)
    (hN0 : ∀ a b φ, (N a b φ).Nonempty → ∀ i n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n) :
    Finite (Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ i})
      (ψ : {ψ : Cls D.lower D.upper y v // IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ j ∧
        juxtapose φ.1 ψ = χ}), M x y φ.1 × N y v ψ.1) := by
  classical
  have := D.finite_generator
  have : Finite S := Subtype.finite
  have hoff := A.mem_offCurves_of_range_eq hw
  set k := exponent D.lower D.upper w χ
  have := fun (y : S) k => hM y.1 k
  have := fun (y : S) k => hN y.1 y.2 k
  refine Finite.of_injective (β := Σ y : S, Σ q : ↥(Finset.HasAntidiagonal.antidiagonal k),
      {t : Σ φ : {φ : Cls D.lower D.upper x y.1 //
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ i}, M x y.1 φ.1 //
          exponent D.lower D.upper w t.1.1 = q.1.1} ×
      {t : Σ φ : {φ : Cls D.lower D.upper y.1 v //
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ j}, N y.1 v φ.1 //
          exponent D.lower D.upper w t.1.1 = q.1.2})
    (fun t => ⟨⟨t.1, hS x hx t.1 ⟨t.2.1.1⟩⟩, ⟨(exponent D.lower D.upper w t.2.1.1,
        exponent D.lower D.upper w t.2.2.1.1), Finset.HasAntidiagonal.mem_antidiagonal.2
        ((exponent_juxtapose hoff (hM0 x t.1 t.2.1.1 ⟨_, t.2.2.2.1.2⟩)
          (hN0 t.1 v t.2.2.1.1 ⟨_, t.2.2.2.2.2⟩)).symm.trans
            (congrArg (exponent D.lower D.upper w) t.2.2.1.2.2))⟩,
      ⟨⟨t.2.1, t.2.2.2.1⟩, rfl⟩, ⟨⟨⟨t.2.2.1.1, t.2.2.1.2.1⟩, t.2.2.2.2⟩, rfl⟩⟩) ?_
  rintro ⟨y, ⟨φ, h₁⟩, ⟨ψ, h₂⟩, a, b⟩ ⟨y', ⟨φ', h₁'⟩, ⟨ψ', h₂'⟩, a', b'⟩ h
  have h' := congrArg (fun s => (⟨s.1.1, s.2.2.1.1, s.2.2.2.1⟩ : Σ y : D.Generator,
    (Σ φ : {φ : Cls D.lower D.upper x y //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ i}, M x y φ.1) ×
    Σ φ : {φ : Cls D.lower D.upper y v //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ j}, N y v φ.1)) h
  dsimp only at h'
  clear h
  cases h'
  rfl

namespace IsLowRegularJoining

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  (H : IsLowRegularJoining A p S K J₀ J₁ T) (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1)

include H hp hp' hk hS

/-- **The broken pairs over a class of index one are even in number.** -/
theorem natCard_ends_eq_zero {x : D.Generator} (hx : x ∈ S) (v : D.Generator)
    (χ : Cls D.lower D.upper x v) (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1) :
    (Nat.card ((Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
        (ψ : {ψ : Cls D.lower D.upper y v // IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0 ∧
          juxtapose φ.1 ψ = χ}), ↥(Orbits D.lower D.upper J₀ φ.1) × ↥(familyPoints K y v ψ.1)) ⊕
      (Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
        (ψ : {ψ : Cls D.lower D.upper y v // IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 ∧
          juxtapose φ.1 ψ = χ}), ↥(familyPoints K x y φ.1) × ↥(Orbits D.lower D.upper J₁ ψ.1))) :
      ZMod 2) = 0 := by
  classical
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  have hoff := A.mem_offCurves_of_range_eq hw
  have hv : v ∈ S := hS x hx v ⟨χ⟩
  have hindex := A.hasDiscIndex hp hp'
  let Q : ∀ p q : SymmetricProductSpace D.Surface D.d,
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q → Prop :=
    fun p _ _ => p ∈ Subtype.val '' S
  have hK0 : ∀ a b (φ : Cls D.lower D.upper a b), (familyPoints K a b φ).Nonempty → ∀ i n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n :=
    fun a b φ hne i n hn => nonneg_familyPoints A H.isPath hne (hoff i) hn
  have hJ0 : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ a b (φ : Cls D.lower D.upper a b), (Orbits D.lower D.upper J φ).Nonempty →
        ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n := by
    rintro J hJ a b φ ⟨-, u, hu, rfl⟩ i n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (hoff i) hn
  have hfin₀ := finite_pairsOver hS hw (M := fun a b => Orbits D.lower D.upper J₀ (x := a) (y := b))
    (N := familyPoints K) (i := 1) (j := 0) hx χ
    (H.bot.finite_disc_of_exponent hp hp' H.isPath_bot hk hS hw hx)
    (fun y hy => H.finite_points hp hp' hk hS hw hy v) (hJ0 H.isPath_bot) hK0
  have hfin₁ := finite_pairsOver hS hw (M := familyPoints K)
    (N := fun a b => Orbits D.lower D.upper J₁ (x := a) (y := b)) (i := 0) (j := 1) hx χ
    (H.finite_points hp hp' hk hS hw hx)
    (fun y hy => H.top.finite_disc_of_exponent hp hp' H.isPath_top hk hS hw hy v) hK0
    (hJ0 H.isPath_top)
  -- in the set the discs have positive index
  have hge : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → IsLowRegular p S J → ∀ (q q' : SymmetricProductSpace D.Surface D.d)
        (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q q'), Q q q' ψ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          q q' ψ, (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ := by
    rintro J hJ hr q q' ψ ⟨a, ha, rfl⟩ u hu hn μ hμ
    obtain ⟨-, hq'⟩ := ends_mem_tori hu.2.choose
    exact hr.one_le hp hp' hJ ha (hS a ha ⟨q', hq'⟩ ⟨ψ⟩) hμ hu hn
  have hne : ∀ {a b : D.Generator} {φ : Cls D.lower D.upper a b}
      {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        a.1 b.1 φ, ∃ z z', r z ≠ r z' := fun {a b φ J} hφ r hr =>
    GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses a.2
      hφ one_ne_zero hr.2.choose hr.2.choose_spec.1
  -- the pairs of the compact one-manifold
  let E₀ : (Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
        Q x.1 y.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
      (ψ : {ψ : Cls D.lower D.upper y v // (Q y.1 v.1 ψ ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 0) ∧ juxtapose φ.1 ψ = χ}),
        Orbits D.lower D.upper J₀ φ.1 × familyPoints K y v ψ.1) ≃ _ :=
    { toFun := fun t => (⟨t.1, ⟨t.2.1.1, t.2.1.2.2⟩, ⟨t.2.2.1.1, t.2.2.1.2.1.2, t.2.2.1.2.2⟩,
        t.2.2.2⟩ : Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
        (ψ : {ψ : Cls D.lower D.upper y v // IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0 ∧
          juxtapose φ.1 ψ = χ}), Orbits D.lower D.upper J₀ φ.1 × familyPoints K y v ψ.1)
      invFun := fun t => ⟨t.1, ⟨t.2.1.1, ⟨x, hx, rfl⟩, t.2.1.2⟩, ⟨t.2.2.1.1,
        ⟨⟨t.1, hS x hx _ ⟨t.2.1.1⟩, rfl⟩, t.2.2.1.2.1⟩, t.2.2.1.2.2⟩, t.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E₁ : (Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
        Q x.1 y.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
      (ψ : {ψ : Cls D.lower D.upper y v // (Q y.1 v.1 ψ ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 1) ∧ juxtapose φ.1 ψ = χ}),
        familyPoints K x y φ.1 × Orbits D.lower D.upper J₁ ψ.1) ≃ _ :=
    { toFun := fun t => (⟨t.1, ⟨t.2.1.1, t.2.1.2.2⟩, ⟨t.2.2.1.1, t.2.2.1.2.1.2, t.2.2.1.2.2⟩,
        t.2.2.2⟩ : Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
        (ψ : {ψ : Cls D.lower D.upper y v // IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 ∧
          juxtapose φ.1 ψ = χ}), familyPoints K x y φ.1 × Orbits D.lower D.upper J₁ ψ.1)
      invFun := fun t => ⟨t.1, ⟨t.2.1.1, ⟨x, hx, rfl⟩, t.2.1.2⟩, ⟨t.2.2.1.1,
        ⟨⟨t.1, hS x hx _ ⟨t.2.1.1⟩, rfl⟩, t.2.2.1.2.1⟩, t.2.2.1.2.2⟩, t.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨P, _, _, _, _, ⟨eP⟩⟩ := Continuation.exists_compactification_of_class (Q := Q) (K := K)
    (J₀ := J₀) (J₁ := J₁)
    (fun {m q ψ} hq _ ⟨a, ha, he⟩ i => ⟨⟨q i.castSucc, hq _⟩, mem_of_chain hS
      (q := fun j => ⟨q j, hq j⟩) ψ ((Subtype.ext he : a = ⟨q 0, hq 0⟩) ▸ ha) i.castSucc, rfl⟩)
    (hge H.isPath_bot H.bot) (hge H.isPath_top H.top)
    (fun q q' ψ ⟨a, ha, he⟩ u hu μ hμ => by
      subst he
      obtain ⟨-, hq'⟩ := ends_mem_tori hu.2.choose
      exact H.zero_le_index hp hp' ha (hS a ha ⟨q', hq'⟩ ⟨ψ⟩) hμ hu)
    Tg.isClosedEmbedding.isEmbedding χ ⟨⟨x, hx, rfl⟩, hχ⟩
    (fun u => by
      obtain ⟨Φ, hΦ⟩ := H.exists_chart hp hp' hx hv (n := 1) hχ le_rfl u
      exact ⟨Φ.trans ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique
        (Fin 1) ℝ ℝ)).toHomeomorph.toOpenPartialHomeomorph, by simp [hΦ]⟩)
    (Finite.of_equiv _ E₀.symm) (Finite.of_equiv _ E₁.symm)
    (fun u => by
      obtain ⟨B, C, hB, hC⟩ := H.exists_isBoundedSolution hp hp' hk hS Tg hx 0
        (φ := fun _ : ℕ => χ) (fun _ _ _ _ => Iff.rfl) (fun _ => ⟨1, le_rfl, hχ⟩) fun n => (u n).2
      obtain ⟨σ, m, i, q, v', ψ, c, hσ, hq0, hql, hci, hvi, hlo, hhi, hlim, -⟩ :=
        Continuation.exists_subseq_chain_of_bounded A H.joins H.isPath Tg hB (φ := fun _ => χ)
          (fun n => (u n).2) hC
      exact ⟨σ, hσ, m + 1, fun j => (q j).1, v', c, i, fun j => (q j).2,
        congrArg Subtype.val hq0, congrArg Subtype.val hql, hci,
        fun j hj => ⟨⟨_, (hlo j hj).1⟩, (hlo j hj).2⟩, ⟨_, hvi⟩,
        fun j hj => ⟨⟨_, (hhi j hj).1⟩, (hhi j hj).2⟩, hlim⟩)
    (fun y φ ψ hφ hψ hj r hr q hq => by
      have hy := hS x hx y ⟨φ⟩
      have hs := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A H.isPath_bot
        hr.2.choose hr.2.choose_spec.2
      exact Continuation.exists_gluing_disc_member H.joins H.isPath hp hp' hindex
        Tg.isClosedEmbedding.isEmbedding hφ.2 hj hr hs.1 hs.2
        (H.bot x hx y hy φ 1 hφ.2 le_rfl r hr (hne hφ.2 r hr)) hq
        (H.isRegularMember hp hp' hy hv hψ.2 zero_le_one hq) hψ.2)
    fun y φ ψ hφ hψ hj q hq r hr => by
      have hy := hS x hx y ⟨φ⟩
      have hs := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A H.isPath_top
        hr.2.choose hr.2.choose_spec.2
      exact Continuation.exists_gluing_member_disc H.joins H.isPath hp hp' hindex
        Tg.isClosedEmbedding.isEmbedding hψ.2 hj hq
        (H.isRegularMember hp hp' hx hy hφ.2 zero_le_one hq) hφ.2 hr hs.1 hs.2
        (H.top y hy v hv ψ 1 hψ.2 le_rfl r hr (hne hψ.2 r hr))
  exact (OneManifold.natCast_card_eq_zero_of_boundary_equiv
    (eP.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr E₀ E₁)))).2

end IsLowRegularJoining

end FurtherTheory.FloerNaturality
