import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedMap
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The degrees of the chains of a closed diagram
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

section tangle

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D D' : MarkedCode ε}

theorem hasTridegree_zero (p : ZMod 2) (i j : ℤ) : D.HasTridegree n p i j 0 := by
  intro γ u hu
  simp at hu

theorem HasTridegree.add {p : ZMod 2} {i j : ℤ} {v w : D.Chain n} (hv : D.HasTridegree n p i j v)
    (hw : D.HasTridegree n p i j w) : D.HasTridegree n p i j (v + w) := by
  classical
  intro γ u hu
  rw [Finsupp.add_apply] at hu
  rcases Finset.mem_union.1 (MvPolynomial.support_add hu) with h | h
  · exact hv γ u h
  · exact hw γ u h

/-- The signs of the grading on a chain of a given bidegree. -/
theorem gradingChain_of_hasTridegree {p : ZMod 2} {i j : ℤ} {v : D.Chain n}
    (h : D.HasTridegree n p i j v) (ρ : ZMod 2 × ZMod 2) :
    gradingChain ρ v = paritySign (koszul ρ (p, i)) • v := by
  refine Finsupp.ext fun γ => ?_
  rw [gradingChain_apply, Finsupp.smul_apply]
  by_cases hγ : v γ = 0
  · rw [hγ, smul_zero, smul_zero]
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 fun e => hγ (MvPolynomial.support_eq_empty.1 e)
  obtain ⟨h₁, h₂, -⟩ := hasTridegree_iff.1 h γ u hu
  have e : ∑ r, bidegree n (D.kind r) (γ r) = (p, (i : ZMod 2)) := by
    rw [← h₁, ← h₂, Int.cast_sum]
    exact Prod.ext Prod.fst_sum Prod.snd_sum
  rw [gradingSign, e]

theorem hasTridegree_single (γ : D.Index n) (u : D.Mark →₀ ℕ) (x : ℚ) :
    D.HasTridegree n (∑ r, genParity n (D.kind r) (γ r)) (∑ r, genHeight n (D.kind r) (γ r))
      (∑ r, genDeg n (D.kind r) (γ r) + 2 * (u.degree : ℕ)) (Finsupp.single γ (monomial u x)) := by
  classical
  refine hasTridegree_iff.2 fun γ' u' hu' => ?_
  rw [Finsupp.single_apply] at hu'
  split_ifs at hu' with h
  · subst h
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hu')
    exact ⟨rfl, rfl, rfl⟩
  · simp at hu'

/-- Every chain is a sum of chains that have degrees. -/
theorem chain_induction {motive : D.Chain n → Prop} (h₀ : motive 0)
    (h₁ : ∀ v w, motive v → motive w → motive (v + w))
    (h₂ : ∀ p i j v, D.HasTridegree n p i j v → motive v) (v : D.Chain n) : motive v := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => exact h₀
  | add v w hv hw => exact h₁ v w hv hw
  | single γ x =>
    rw [← x.support_sum_monomial_coeff, Finsupp.single_finsetSum]
    exact Finset.sum_induction _ motive h₁ h₀ fun u _ => h₂ _ _ _ _ (hasTridegree_single γ u _)

/-- A map of bidegree `(p, h)` passes the signs of the grading. -/
theorem map_gradingChain {p : ZMod 2} {h q : ℤ} {f : D.Chain n →ₗ[ℚ] D'.Chain n}
    (hf : IsHomogeneous n p h q f) (ρ : ZMod 2 × ZMod 2) (v : D.Chain n) :
    f (gradingChain ρ v) = paritySign (koszul ρ (p, h)) • gradingChain ρ (f v) := by
  induction v using chain_induction with
  | h₀ => simp only [map_zero, smul_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw, smul_add]
  | h₂ e i j v hv =>
    rw [gradingChain_of_hasTridegree hv, gradingChain_of_hasTridegree (hf _ _ _ _ hv), map_zsmul,
      smul_smul, ← KhovanovRozansky.DiscMatching.paritySign_add, ← koszul_add_right]
    congr 3
    refine Prod.ext ?_ ?_
    · show e = p + (e + p)
      rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    · show (i : ZMod 2) = h + ((i + h : ℤ) : ZMod 2)
      rw [Int.cast_add, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

end tangle

namespace ClosureDatum

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X X' : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ D₁' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking X'}
  (c : ClosureDatum D₀ D₁ m) (c' : ClosureDatum D₀ D₁' m')

/-- A sum over the choices of a basis element of the union, told by the kinds of the factors. -/
theorem sum_indexEquiv_symm {A : Type} [AddCommMonoid A] (F : ∀ k, FactorGen n k → A)
    (γ₀ : MirrorIndex n D₀) (γ₁ : D₁.Index n) :
    ∑ r, F (m.kind r) ((c.indexEquiv n).symm (joinIndex γ₀ γ₁) r) =
      ∑ r, F (mirrorKind (D₀.kind r)) (γ₀ r) + ∑ r, F (D₁.kind r) (γ₁ r) := by
  have hF : ∀ (k k' : Bool ⊕ (Unit ⊕ Unit)) (e : k = k') (x : FactorGen n k'),
      F k ((Equiv.cast (congrArg (FactorGen n) e)).symm x) = F k' x := by
    rintro k _ rfl x
    rfl
  rw [← c.factor.symm.sum_comp, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
    (Finset.sum_congr rfl fun r _ => ?_)
  · rw [indexEquiv, matchIndex_symm_apply]
    exact hF _ _ (c.kind_symm (.inl r)) _
  · rw [indexEquiv, matchIndex_symm_apply]
    exact hF _ _ (c.kind_symm (.inr r)) _

theorem support_chainEquiv (v : m.Chain n)
    (δ : ∀ q : D₀.Position ⊕ D₁.Position, FactorGen n (jointKind q)) :
    (c.chainEquiv n v δ).support = (v ((c.indexEquiv n).symm δ)).support := by
  refine Finset.Subset.antisymm Finsupp.support_smul ?_
  have h : v ((c.indexEquiv n).symm δ) = c.sign n δ • c.chainEquiv n v δ := by
    rw [chainEquiv_apply, smul_smul, sign_mul_self, one_smul]
  rw [h]
  exact Finsupp.support_smul

/-- The degrees of a chain of the union. -/
theorem hasTridegree_iff_chainEquiv {p : ZMod 2} {i j : ℤ} {v : m.Chain n} :
    m.HasTridegree n p i j v ↔ ∀ (γ₀ : MirrorIndex n D₀) (γ₁ : D₁.Index n),
      ∀ u ∈ (c.chainEquiv n v (joinIndex γ₀ γ₁)).support,
        ∑ r, genParity n (mirrorKind (D₀.kind r)) (γ₀ r) + ∑ r, genParity n (D₁.kind r) (γ₁ r) = p ∧
        ∑ r, genHeight n (mirrorKind (D₀.kind r)) (γ₀ r) + ∑ r, genHeight n (D₁.kind r) (γ₁ r) = i ∧
        ∑ r, genDeg n (mirrorKind (D₀.kind r)) (γ₀ r) + ∑ r, genDeg n (D₁.kind r) (γ₁ r) +
          2 * (u.degree : ℕ) = j := by
  have key : ∀ (γ₀ : MirrorIndex n D₀) (γ₁ : D₁.Index n) (u : m.MarkVar →₀ ℕ), _ :=
    fun γ₀ γ₁ u => m.degrees_indexEquiv n ((c.indexEquiv n).symm (joinIndex γ₀ γ₁))
  simp only [c.sum_indexEquiv_symm (genParity n), c.sum_indexEquiv_symm (genHeight n),
    c.sum_indexEquiv_symm (genDeg n)] at key
  constructor
  · intro h γ₀ γ₁ u hu
    rw [support_chainEquiv] at hu
    obtain ⟨h₁, h₂, h₃⟩ := h _ u hu
    obtain ⟨k₁, k₂, k₃⟩ := key γ₀ γ₁ u
    exact ⟨k₁.symm.trans h₁, k₂.symm.trans h₂, (congrArg (· + 2 * _) k₃).symm.trans h₃⟩
  · intro h γ u hu
    obtain ⟨δ, rfl⟩ := (c.indexEquiv n).symm.surjective γ
    obtain ⟨⟨γ₀, γ₁⟩, rfl⟩ := (Equiv.sumPiEquivProdPi _).symm.surjective δ
    rw [← support_chainEquiv] at hu
    obtain ⟨h₁, h₂, h₃⟩ := h γ₀ γ₁ u hu
    obtain ⟨k₁, k₂, k₃⟩ := key γ₀ γ₁ u
    exact ⟨k₁.trans h₁, k₂.trans h₂, (congrArg (· + 2 * _) k₃).trans h₃⟩

/-- The degrees of a product. -/
theorem hasTridegree_glue {p : ZMod 2} {i j : ℤ} {v : D₁.Chain n} (hv : D₁.HasTridegree n p i j v)
    (γ : MirrorIndex n D₀) (u : D₀.Mark →₀ ℕ) (x : ℚ) :
    m.HasTridegree n (∑ r, genParity n (mirrorKind (D₀.kind r)) (γ r) + p)
      (∑ r, genHeight n (mirrorKind (D₀.kind r)) (γ r) + i)
      (∑ r, genDeg n (mirrorKind (D₀.kind r)) (γ r) + 2 * (u.degree : ℕ) + j)
      (c.glue γ (monomial u x) v) := by
  classical
  rw [c.hasTridegree_iff_chainEquiv]
  intro γ₀ γ₁ w hw
  rw [chainEquiv_glue] at hw
  split_ifs at hw with h
  · subst h
    obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hw)
    rw [support_rename_of_injective c.mark₀_injective] at hw₀
    rw [support_rename_of_injective c.mark₁_injective] at hw₁
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.1 hw₀
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.1 hw₁
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hu₀)
    obtain ⟨h₁, h₂, h₃⟩ := hasTridegree_iff.1 hv γ₁ u₁ hu₁
    refine ⟨by rw [h₁], by rw [h₂], ?_⟩
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain, ← h₃]
    push_cast
    ring
  · simp at hw

theorem exists_mem_support_of_evalInside {P : MvPolynomial m.MarkVar ℚ} {u : D₁.Mark →₀ ℕ}
    (hu : u ∈ (c.evalInside P).support) : ∃ w ∈ P.support, w.degree = u.degree := by
  classical
  rw [← P.support_sum_monomial_coeff, map_sum] at hu
  obtain ⟨w, hw, h⟩ := Finset.mem_biUnion.1 (support_sum hu)
  refine ⟨w, hw, ?_⟩
  by_contra hne
  refine mem_support_iff.1 h ((IsHomogeneous.aeval (isHomogeneous_monomial _ rfl) _
    fun x => ?_).coeff_eq_zero (by rwa [one_mul, ne_comm]))
  split_ifs
  · exact isHomogeneous_X ℚ _
  · exact isHomogeneous_zero _ _ _

/-- Every monomial in the marks of the union is the product of one in the marks outside and one in
the marks inside. -/
theorem exists_mapDomain_add (w : m.MarkVar →₀ ℕ) :
    ∃ (u₀ : D₀.Mark →₀ ℕ) (u₁ : D₁.Mark →₀ ℕ),
      w = Finsupp.mapDomain c.mark₀ u₀ + Finsupp.mapDomain c.mark₁ u₁ := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add v w hv hw =>
    obtain ⟨u₀, u₁, rfl⟩ := hv
    obtain ⟨w₀, w₁, rfl⟩ := hw
    exact ⟨u₀ + w₀, u₁ + w₁, by rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]; abel⟩
  | single x k =>
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := c.exists_mark x
    · exact ⟨Finsupp.single y k, 0, by simp⟩
    · exact ⟨0, Finsupp.single y k, by simp⟩

/-- A chain that has degrees is a sum of products that have them. -/
theorem tridegree_induction {motive : m.Chain n → Prop} (h₀ : motive 0)
    (h₁ : ∀ v w, motive v → motive w → motive (v + w)) {p : ZMod 2} {i j : ℤ}
    (h₂ : ∀ (γ : MirrorIndex n D₀) (u : D₀.Mark →₀ ℕ) p' i' j' (v : D₁.Chain n),
      D₁.HasTridegree n p' i' j' v →
      ∑ r, genParity n (mirrorKind (D₀.kind r)) (γ r) + p' = p →
      ∑ r, genHeight n (mirrorKind (D₀.kind r)) (γ r) + i' = i →
      ∑ r, genDeg n (mirrorKind (D₀.kind r)) (γ r) + 2 * (u.degree : ℕ) + j' = j →
      motive (c.glue γ (monomial u 1) v)) {v : m.Chain n} (hv : m.HasTridegree n p i j v) :
    motive v := by
  classical
  rw [hasTridegree_iff_chainEquiv] at hv
  rw [← (c.chainEquiv n).symm_apply_apply v]
  generalize c.chainEquiv n v = F at hv
  rw [← Finset.univ_sum_single F, map_sum]
  refine Finset.sum_induction _ motive h₁ h₀ fun δ _ => ?_
  obtain ⟨⟨γ₀, γ₁⟩, rfl⟩ := (Equiv.sumPiEquivProdPi _).symm.surjective δ
  change motive ((c.chainEquiv n).symm (Pi.single (joinIndex γ₀ γ₁) (F (joinIndex γ₀ γ₁))))
  have hF := hv γ₀ γ₁
  generalize F (joinIndex γ₀ γ₁) = P at hF
  let T : MvPolynomial m.MarkVar ℚ →+ m.Chain n :=
    (c.chainEquiv n).symm.toAddMonoidHom.comp (AddMonoidHom.single
      (fun _ : ∀ q : D₀.Position ⊕ D₁.Position, FactorGen n (jointKind q) =>
        MvPolynomial m.MarkVar ℚ) (joinIndex γ₀ γ₁))
  change motive (T P)
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Finset.sum_induction _ motive h₁ h₀ fun w hw => ?_
  obtain ⟨k₁, k₂, k₃⟩ := hF w hw
  obtain ⟨u₀, u₁, rfl⟩ := c.exists_mapDomain_add w
  have e : ∀ x, T (monomial (Finsupp.mapDomain c.mark₀ u₀ + Finsupp.mapDomain c.mark₁ u₁) x) =
      c.glue γ₀ (monomial u₀ 1) (Finsupp.single γ₁ (monomial u₁ x)) := by
    intro x
    rw [glue_single, rename_monomial, rename_monomial, monomial_mul, one_mul]
    rfl
  rw [e]
  refine h₂ _ _ _ _ _ _ (hasTridegree_single γ₁ u₁ _) k₁ k₂ ?_
  rw [← k₃, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]
  push_cast
  ring

/-- The degrees of the part of a chain. -/
theorem hasTridegree_part {p : ZMod 2} {i j : ℤ} {v : m.Chain n} (hv : m.HasTridegree n p i j v)
    (γ : MirrorIndex n D₀) :
    D₁.HasTridegree n (p - ∑ r, genParity n (mirrorKind (D₀.kind r)) (γ r))
      (i - ∑ r, genHeight n (mirrorKind (D₀.kind r)) (γ r))
      (j - ∑ r, genDeg n (mirrorKind (D₀.kind r)) (γ r)) (c.part γ v) := by
  refine hasTridegree_iff.2 fun γ₁ u hu => ?_
  obtain ⟨w, hw, hwu⟩ := c.exists_mem_support_of_evalInside hu
  obtain ⟨h₁, h₂, h₃⟩ := c.hasTridegree_iff_chainEquiv.1 hv γ γ₁ w hw
  rw [← h₁, ← h₂, ← h₃, hwu]
  exact ⟨by abel, by abel, by abel⟩

variable {c c'}

theorem isHomogeneous_inside {p : ZMod 2} {h q : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : ∀ e i j v, m.HasTridegree n e i j v → m'.HasTridegree n (e + p) (i + h) (j + q) (f v))
    (γ : MirrorIndex n D₀) : IsHomogeneous n p h q (c.inside c' γ f) := by
  intro e i j v hv
  have h₁ := c.hasTridegree_glue hv γ 0 1
  rw [monomial_zero', C_1, map_zero, Nat.cast_zero, mul_zero, add_zero] at h₁
  have h₂ := c'.hasTridegree_part (hf _ _ _ _ h₁) γ
  rw [inside_apply]
  convert h₂ using 1 <;> abel

theorem Extends.hasTridegree {p : ZMod 2} {h q : ℤ} {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f) (hg : IsHomogeneous n p h q g)
    (e : ZMod 2) (i j : ℤ) (v : m.Chain n) (hv : m.HasTridegree n e i j v) :
    m'.HasTridegree n (e + p) (i + h) (j + q) (f v) := by
  refine c.tridegree_induction (motive := fun v => m'.HasTridegree n (e + p) (i + h) (j + q) (f v))
    ?_ (fun v w hv hw => ?_) (fun γ u p' i' j' w hw h₁ h₂ h₃ => ?_) hv
  · intro γ u hu
    simp at hu
  · classical
    intro γ u hu
    rw [map_add, Finsupp.add_apply] at hu
    rcases Finset.mem_union.1 (MvPolynomial.support_add hu) with h | h
    · exact hv γ u h
    · exact hw γ u h
  · rw [hf]
    subst h₁ h₂ h₃
    convert c'.hasTridegree_glue (hg _ _ _ _ hw) γ u 1 using 1 <;> abel

end ClosureDatum

end FurtherTheorems.TangleCobordism
