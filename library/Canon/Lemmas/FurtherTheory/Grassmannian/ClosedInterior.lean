/-
Closed sets in nonsingular varieties: the identity theorem.
-/
import Canon.Lemmas.Grassmannian.NonsingularPair

/-!
# Closed subsets of nonsingular varieties

## Main results

* `FurtherTheory.isClosed_of_isZariskiClosedPair`: Zariski closed sets are closed in the classical
  topology.
* `FurtherTheory.isClosed_interior_of_isNonsingularPair`: on a nonsingular variety a Zariski closed
  subset has a closed interior.
* `FurtherTheory.exists_isLocallyConstant_mem`: so a nonsingular variety covered by finitely many
  closed sets stays locally in one of them.
-/

open Module Module.Grassmannian Set Topology MvPolynomial

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

/-- Near each pair of subspaces, rows of coframes can be chosen continuously. -/
theorem exists_section_pair {n a b : ℕ}
    (W₀ : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) :
    ∃ (N : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b))
      (σ : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b → Fin a ⊕ Fin b → Fin n → ℂ),
      IsOpen N ∧ W₀ ∈ N ∧ Continuous σ ∧ ∀ W ∈ N, W.1.IsCoframe (rowForm (σ W ∘ Sum.inl)) ∧
        W.2.IsCoframe (rowForm (σ W ∘ Sum.inr)) := by
  obtain ⟨N₁, σ₁, hN₁, h₁, hσ₁, hco₁⟩ := exists_section_coframe W₀.1
  obtain ⟨N₂, σ₂, hN₂, h₂, hσ₂, hco₂⟩ := exists_section_coframe W₀.2
  refine ⟨N₁ ×ˢ N₂, fun W => Sum.elim (σ₁ W.1) (σ₂ W.2), hN₁.prod hN₂, ⟨h₁, h₂⟩,
    continuous_pi fun i => ?_, fun W hW => ⟨?_, ?_⟩⟩
  · rcases i with i | i
    · exact (continuous_apply i).comp (hσ₁.comp continuous_fst)
    · exact (continuous_apply i).comp (hσ₂.comp continuous_snd)
  · exact (rowForm_eq_rowForms (σ₁ W.1)).symm ▸ hco₁ _ hW.1
  · exact (rowForm_eq_rowForms (σ₂ W.2)).symm ▸ hco₂ _ hW.2

/-- A Zariski closed set is closed in the classical topology. -/
theorem isClosed_of_isZariskiClosedPair {n a b : ℕ}
    {T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hT : IsZariskiClosedPair T) : IsClosed T := by
  obtain ⟨P, hP⟩ := hT
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun W₀ hW₀ => ?_)
  obtain ⟨N, σ, hN, h₀, hσ, hco⟩ := exists_section_pair W₀
  rw [mem_compl_iff, hP W₀ _ _ (hco _ h₀).1 (hco _ h₀).2] at hW₀
  push Not at hW₀
  obtain ⟨p, hp, hp₀⟩ := hW₀
  filter_upwards [hN.mem_nhds h₀, (isOpen_ne_fun ((differentiable_pairCoord_eval p).continuous.comp
    hσ) continuous_const).mem_nhds hp₀] with W hW hpW hWT
  exact hpW ((hP W _ _ (hco _ hW).1 (hco _ hW).2).1 hWT p hp)

/-- On a nonsingular variety the interior of a Zariski closed subset is closed. -/
theorem isClosed_interior_of_isNonsingularPair {n a b : ℕ}
    {S T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsNonsingularPair S) (hT : IsZariskiClosedPair T) :
    IsClosed (interior {s : S | s.1 ∈ T}) := by
  obtain ⟨P, hP⟩ := hT
  refine isClosed_of_closure_subset fun s hs => ?_
  obtain ⟨N, σ, hN, hsN, hσ, hco⟩ := exists_section_pair s.1
  replace hσ : Continuous fun y : S => σ y := hσ.comp continuous_subtype_val
  replace hN : IsOpen {y : S | y.1 ∈ N} := hN.preimage continuous_subtype_val
  have hσS : ∀ y : S, y.1 ∈ N → σ y ∈ coframeSpace S := fun y hy => ⟨y.1, y.2, hco _ hy⟩
  obtain ⟨K, h, B, M, hB, hconv, hdiff, hmaps, hM, hsM, hMB⟩ := hS.exists_chart (hσS s hsN)
  -- the point of `S` with given rows
  choose π hπS hπ₁ hπ₂ using fun k : B => hmaps k.2
  have hrow : ∀ {c : ℕ} (f : Fin c → Fin a ⊕ Fin b), Continuous fun k : B => Matrix.of (h k ∘ f) :=
    fun f => continuous_pi fun i => (continuous_apply (f i)).comp hdiff.continuousOn.domRestrict
  have hπ : Continuous fun k => (⟨π k, hπS k⟩ : S) :=
    ((continuous_of_isCoframe (hrow Sum.inl) fun k => rowForm_eq_rowForms (h k ∘ Sum.inl) ▸
      hπ₁ k).prodMk (continuous_of_isCoframe (hrow Sum.inr) fun k =>
        rowForm_eq_rowForms (h k ∘ Sum.inr) ▸ hπ₂ k)).subtype_mk _
  have hO := hN.inter (hM.preimage hσ)
  obtain ⟨y, ⟨hyN, hyM⟩, hyT⟩ := mem_closure_iff.1 hs _ hO ⟨hsN, hsM⟩
  obtain ⟨k₀, hk₀, hk₀y⟩ := hMB ⟨hσS y hyN, hyM⟩
  refine mem_interior.2 ⟨_, fun z hz => ?_, hO, hsN, hsM⟩
  refine (hP z.1 _ _ (hco _ hz.1).1 (hco _ hz.1).2).2 fun p hp => ?_
  have hzero : EqOn
    (fun k => eval (pairCoord (rowForm (h k ∘ Sum.inl)) (rowForm (h k ∘ Sum.inr))) p)
      0 B := by
    refine eqOn_zero_of_convex hB hconv ((differentiable_pairCoord_eval p).comp_differentiableOn
      hdiff) (hB.isOpenMap_subtype_val _ ((isOpen_interior (s := {s : S | s.1 ∈ T})).preimage hπ))
      (by rintro _ ⟨k, -, rfl⟩; exact k.2) ⟨k₀, ⟨k₀, hk₀⟩, ?_, rfl⟩ ?_
    · have h₁ := hπ₁ ⟨k₀, hk₀⟩
      have h₂ := hπ₂ ⟨k₀, hk₀⟩
      rw [hk₀y] at h₁ h₂
      have hy : (⟨π ⟨k₀, hk₀⟩, hπS _⟩ : S) = y := Subtype.ext (Prod.ext
        (Grassmannian.ext (h₁.symm.trans (hco _ hyN).1))
        (Grassmannian.ext (h₂.symm.trans (hco _ hyN).2)))
      show (⟨π ⟨k₀, hk₀⟩, hπS _⟩ : S) ∈ interior _
      rwa [hy]
    · rintro _ ⟨k, hk, rfl⟩
      have hkT : (⟨π k, hπS k⟩ : S) ∈ {s : S | s.1 ∈ T} := interior_subset hk
      exact (hP _ _ _ (hπ₁ k) (hπ₂ k)).1 hkT p hp
  obtain ⟨k, hk, hkz⟩ := hMB ⟨hσS z hz.1, hz.2⟩
  have := hzero hk
  simp only [hkz] at this
  exact this

/-- An open set covered by finitely many closed sets meets the interior of one of them. -/
theorem exists_inter_interior_nonempty {X ι : Type*} [TopologicalSpace X] {C : ι → Set X}
    (hC : ∀ i, IsClosed (C i)) (F : Finset ι) {O : Set X} (hO : IsOpen O) (hne : O.Nonempty)
    (hOC : O ⊆ ⋃ i ∈ F, C i) : ∃ i, (O ∩ interior (C i)).Nonempty := by
  classical
  induction F using Finset.induction_on generalizing O with
  | empty => exact absurd (hOC hne.some_mem) (by simp)
  | insert j F _ ih =>
    by_cases h : O ⊆ C j
    · exact ⟨j, hne.some, hne.some_mem, interior_maximal h hO hne.some_mem⟩
    · obtain ⟨x, hxO, hx⟩ := not_subset.1 h
      obtain ⟨i, y, hy, hyi⟩ := ih (hO.sdiff (hC j)) ⟨x, hxO, hx⟩ fun y hy => by
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hOC hy.1)
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact absurd hyi hy.2
        · exact mem_iUnion₂.2 ⟨i, hi, hyi⟩
      exact ⟨i, y, hy.1, hyi⟩

/-- A nonsingular variety covered by finitely many closed sets stays in one of them near each of its
points. -/
theorem exists_isLocallyConstant_mem {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsNonsingularPair S) {ι : Type*} [Finite ι]
    {T : ι → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hT : ∀ i, IsZariskiClosedPair (T i)) (hST : S ⊆ ⋃ i, T i) :
    ∃ c : S → ι, IsLocallyConstant c ∧ ∀ s, s.1 ∈ T (c s) := by
  let C : ι → Set S := fun i => {s | s.1 ∈ T i}
  have hC : ∀ i, IsClosed (C i) := fun i =>
    (isClosed_of_isZariskiClosedPair (hT i)).preimage continuous_subtype_val
  have hint : ∀ i, IsClopen (interior (C i)) := fun i =>
    ⟨isClosed_interior_of_isNonsingularPair hS (hT i), isOpen_interior⟩
  have hcover : ∀ s : S, ∃ i, s ∈ interior (C i) := by
    cases nonempty_fintype ι
    intro s
    have hcl : IsClosed (⋃ i, interior (C i)) := isClosed_iUnion_of_finite fun i =>
      (hint i).isClosed
    refine mem_iUnion.1 (hcl.closure_subset (mem_closure_iff.2 fun O hO hs => ?_))
    obtain ⟨i, y, hy, hyi⟩ := exists_inter_interior_nonempty hC Finset.univ hO ⟨s, hs⟩ fun y _ => by
      simpa [C] using hST y.2
    exact ⟨y, hy, mem_iUnion.2 ⟨i, hyi⟩⟩
  refine ⟨fun s => (hcover s).choose, (IsLocallyConstant.iff_exists_open _).2 fun s =>
    ⟨⋂ i, {t | t ∈ interior (C i) ↔ s ∈ interior (C i)}, isOpen_iInter_of_finite fun i => ?_,
      mem_iInter.2 fun _ => Iff.rfl, fun t ht => ?_⟩, fun s =>
        (interior_subset (hcover s).choose_spec : s ∈ C _)⟩
  · by_cases h : s ∈ interior (C i)
    · simp [h]
    · simp only [h, iff_false]
      exact (hint i).isClosed.isOpen_compl
  · have key : ∀ {p q : ι → Prop} (hp : ∃ i, p i) (hq : ∃ i, q i), p = q →
        hp.choose = hq.choose := by
      rintro p _ hp hq rfl
      rfl
    exact key _ _ (funext fun i => propext (mem_iInter.1 ht i))

end FurtherTheory
