import Canon.Lemmas.GeometricCanonicalBasis.FlagBasic
import Canon.Lemmas.GeometricCanonicalBasis.SplitSequence

/-!
# Flags in an extension of vector bundles

Let `0 → W → V → T → 0` be an exact sequence of trivial vector bundles on a scheme. A flag of `T`
and a flag of `W` together are the same as a flag of `V` one of whose steps is `W`.

## Main definitions

* `IsFlagExtension A B V'' V' V`: the flag `V` consists of the preimages of the steps of `V''`,
  followed by the images of the steps of `V'`.

## Main results

* `IsExactPair.exists_isFlagExtension`: flags of the two ends give a flag of the middle term.
* `IsExactPair.exists_isFlagExtension_of_sub_eq`: a flag with `W` among its steps comes from flags
  of the two ends.
* `IsFlagExtension.eq`, `IsFlagExtension.eq_ends`: each side determines the other.
* `IsFlagExtension.pullback`: the relation is kept by inverse images.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

section Steps

variable {m m' : ℕ} (μ : Fin m → ℕ) (μ' : Fin m' → ℕ)

/-- The vectors of a basis in blocks of the sizes `μ` and of a basis in blocks of the sizes `μ'`,
numbered as one basis in blocks. -/
def sumSigmaAppend : (Σ r, Fin (μ r)) ⊕ (Σ r, Fin (μ' r)) ≃ Σ r, Fin (Fin.append μ μ' r) :=
  (Equiv.sumSigmaDistrib fun x : Fin m ⊕ Fin m' => Fin (Sum.elim μ μ' x)).symm.trans
    (Equiv.sigmaCongr finSumFinEquiv fun x => finCongr (by cases x <;> simp))

/-- In a basis indexed by two flag types in a row, the vectors from step `r` on come from both
parts. -/
theorem image_append {X : Type*} (F : (Σ r, Fin (Fin.append μ μ' r)) → X) (r : ℕ) :
    F '' {j | r ≤ j.1.1} = (fun j => F (sumSigmaAppend μ μ' (.inl j))) '' {j | r ≤ j.1.1} ∪
      (fun j => F (sumSigmaAppend μ μ' (.inr j))) '' {j | r ≤ m + j.1.1} := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j | j, rfl⟩ := (sumSigmaAppend μ μ').surjective j
    exacts [.inl ⟨j, hj, rfl⟩, .inr ⟨j, hj, rfl⟩]
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    exacts [⟨_, hj, rfl⟩, ⟨_, hj, rfl⟩]

variable {μ}

/-- No index lies beyond the last step of a flag. -/
theorem setOf_le_fst_eq_empty {r : ℕ} (hr : m ≤ r) : {j : Σ r, Fin (μ r) | r ≤ j.1.1} = ∅ :=
  Set.eq_empty_of_forall_notMem fun j hj => (hr.trans hj).not_gt j.1.2

end Steps

variable {S S' : Scheme.{u}} {m m' n t w : ℕ} {μ : Fin m → ℕ} {μ' : Fin m' → ℕ}

section Basis

/-- A basis over an open set is a basis on the stalks. -/
theorem exists_basis_germ {J : Type*} [Finite J] {U : S.Opens}
    (b : Module.Basis J Γ(S, U) (Fin n → Γ(S, U))) (s : S) (hs : s ∈ U) :
    ∃ d : Module.Basis J (S.presheaf.stalk s) (Fin n → S.presheaf.stalk s),
      (fun j => S.presheaf.germ U s hs ∘ b j) = d := by
  obtain ⟨d, hd⟩ := exists_basis_comp (S.presheaf.germ U s hs).hom b
  exact ⟨d, funext fun j => (hd j).symm⟩

/-- Whether a vector of functions is a combination of given members of a basis can be seen on the
stalks. -/
theorem mem_span_image_of_germ {J : Type*} [Finite J] {U : S.Opens}
    (c : Module.Basis J Γ(S, U) (Fin n → Γ(S, U))) (T : Set J) {x : Fin n → Γ(S, U)}
    (h : ∀ (s : S) (hs : s ∈ U), S.presheaf.germ U s hs ∘ x ∈
      Submodule.span (S.presheaf.stalk s) ((fun j => S.presheaf.germ U s hs ∘ c j) '' T)) :
    x ∈ Submodule.span Γ(S, U) (c '' T) := by
  have := Fintype.ofFinite J
  refine c.mem_span_image.2 fun j hj => ?_
  by_contra hjT
  refine Finsupp.mem_support_iff.1 hj (TopCat.Presheaf.section_ext S.sheaf U _ _ fun s hs => ?_)
  obtain ⟨d, hd⟩ := exists_basis_germ c s hs
  have hx : S.presheaf.germ U s hs ∘ x = ∑ j, S.presheaf.germ U s hs (c.repr x j) • d j := by
    ext a
    conv_lhs => rw [← c.sum_repr x]
    rw [Function.comp_apply, Finset.sum_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hd]
    exact map_mul _ _ _
  have h₁ := h s hs
  rw [hd, d.mem_span_image] at h₁
  have h₂ : d.repr (S.presheaf.germ U s hs ∘ x) j = 0 :=
    Finsupp.notMem_support_iff.1 fun h => hjT (h₁ h)
  rw [hx, d.repr_sum_self] at h₂
  exact h₂.trans (map_zero _).symm

end Basis

namespace BundleFlag

/-- The vectors `b` over the open set `U` are adapted to the flag `V`. -/
def IsAdaptedOn (V : BundleFlag n μ S) {U : S.Opens} (b : (Σ r, Fin (μ r)) → Fin n → Γ(S, U)) :
    Prop :=
  ∀ (s : S) (hs : s ∈ U) (r : Fin (m + 1)), V.sub s r =
    Submodule.span _ ((fun j => S.presheaf.germ U s hs ∘ b j) '' {j | r.1 ≤ j.1.1})

/-- If a flag has an adapted basis over an open set, it has one over every smaller open set. -/
theorem IsAdaptedOn.exists_restrict {V : BundleFlag n μ S} {U W : S.Opens}
    {b : Module.Basis (Σ r, Fin (μ r)) Γ(S, U) (Fin n → Γ(S, U))} (hb : V.IsAdaptedOn b)
    (h : W ≤ U) :
    ∃ b : Module.Basis (Σ r, Fin (μ r)) Γ(S, W) (Fin n → Γ(S, W)), V.IsAdaptedOn b := by
  obtain ⟨b', hb'⟩ := exists_basis_comp (S.presheaf.map (homOfLE h).op).hom b
  refine ⟨b', fun s hs r => (hb s (h hs) r).trans ?_⟩
  congr 2
  ext j a
  rw [hb']
  exact (TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE h) s hs (b j a)).symm

end BundleFlag

/-- For the maps `A` and `B` of an exact sequence, the flag `V` of the middle term consists of the
preimages of the steps of the flag `V''` of the quotient, followed by the images of the steps of the
flag `V'` of the subbundle. -/
structure IsFlagExtension {κ : Fin (m + m') → ℕ} (A : Matrix (Fin n) (Fin w) Γ(S, ⊤))
    (B : Matrix (Fin t) (Fin n) Γ(S, ⊤)) (V'' : BundleFlag t μ S) (V' : BundleFlag w μ' S)
    (V : BundleFlag n κ S) : Prop where
  map_sub (s : S) (r : Fin (m + 1)) :
    (V.sub s ⟨r.1, by omega⟩).map (germMap B s) = V''.sub s r
  sub_add (s : S) (r : Fin (m' + 1)) :
    V.sub s ⟨m + r.1, by omega⟩ = (V'.sub s r).map (germMap A s)

variable {κ : Fin (m + m') → ℕ} {A : Matrix (Fin n) (Fin w) Γ(S, ⊤)}
  {B : Matrix (Fin t) (Fin n) Γ(S, ⊤)}

namespace IsExactPair

variable (h : IsExactPair A B) (hn : n = t + w) (hκ : κ = Fin.append μ μ')
include h hn hκ

/-- Flags of the two ends of an exact sequence give a flag of the middle term. -/
theorem exists_isFlagExtension (V'' : BundleFlag t μ S) (V' : BundleFlag w μ' S) :
    ∃ V : BundleFlag n κ S, IsFlagExtension A B V'' V' V := by
  subst hκ
  have hn : Fintype.card (Fin n) = Fintype.card (Fin t) + Fintype.card (Fin w) := by simpa using hn
  let sub (s : S) (r : Fin (m + m' + 1)) : Submodule (S.presheaf.stalk s)
      (Fin n → S.presheaf.stalk s) :=
    if h : r.1 ≤ m then (V''.sub s ⟨r, by omega⟩).comap (germMap B s)
      else (V'.sub s ⟨r - m, by omega⟩).map (germMap A s)
  refine ⟨⟨sub, fun s => ?_⟩, fun s r => ?_, fun s r => ?_⟩
  · obtain ⟨U, hU, hs⟩ := h.exists_opens_isSplitting hn s
    obtain ⟨U₁, hU₁, b₁, hb₁⟩ := V''.exists_basis s
    obtain ⟨U₂, hU₂, b₂, hb₂⟩ := V'.exists_basis s
    obtain ⟨W, hW, h₀, h₁, h₂⟩ : ∃ W : S.Opens, s ∈ W ∧ W ≤ U ∧ W ≤ U₁ ∧ W ≤ U₂ :=
      ⟨U ⊓ (U₁ ⊓ U₂), ⟨hU, hU₁, hU₂⟩, inf_le_left, inf_le_right.trans inf_le_left,
        inf_le_right.trans inf_le_right⟩
    obtain ⟨b₁, hb₁⟩ := BundleFlag.IsAdaptedOn.exists_restrict hb₁ h₁
    obtain ⟨b₂, hb₂⟩ := BundleFlag.IsAdaptedOn.exists_restrict hb₂ h₂
    obtain ⟨L, C, hs⟩ := hs W h₀
    obtain ⟨c, hc, hc'⟩ := hs.exists_basis b₁ b₂
    refine ⟨W, hW, c.reindex (sumSigmaAppend μ μ'), fun s hs' r => ?_⟩
    have hs : IsSplitting (A.map (S.presheaf.germ ⊤ s trivial))
        (B.map (S.presheaf.germ ⊤ s trivial)) (L.map (S.presheaf.germ W s hs'))
        (C.map (S.presheaf.germ W s hs')) := by
      rw [← restrictMatrix_germ A s hs', ← restrictMatrix_germ B s hs']
      exact hs.map (S.presheaf.germ W s hs').hom
    have e₁ (j) : S.presheaf.germ W s hs' ∘ c (.inl j) =
        (C.map (S.presheaf.germ W s hs')).mulVecLin (S.presheaf.germ W s hs' ∘ b₁ j) := by
      rw [hc]
      exact germ_comp_mulVec s hs' _ _
    have e₂ (j) : S.presheaf.germ W s hs' ∘ c (.inr j) =
        germMap A s (S.presheaf.germ W s hs' ∘ b₂ j) := by
      rw [hc', germ_comp_restrictMatrix_mulVec]
    rw [image_append, Submodule.span_union]
    simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, e₁, e₂]
    rw [← Set.image_image (g := germMap A s), ← Submodule.map_span,
      ← Set.image_image (g := Matrix.mulVecLin _), ← Submodule.map_span]
    by_cases hr : r.1 ≤ m
    · have h₁ : {j : Σ r, Fin (μ' r) | r.1 ≤ m + j.1.1} = Set.univ :=
        Set.eq_univ_of_forall fun j => hr.trans (Nat.le_add_right _ _)
      obtain ⟨d, hd⟩ := exists_basis_germ b₂ s hs'
      simp only [sub, dif_pos hr, h₁, Set.image_univ]
      rw [hd, d.span_eq, Submodule.map_top, hs.comap_mulVecLin, hb₁ s hs']
    · simp only [sub, dif_neg hr, setOf_le_fst_eq_empty (not_le.1 hr).le, Set.image_empty,
        Submodule.span_empty, Submodule.map_bot, bot_sup_eq]
      rw [hb₂ s hs']
      congr 3
      ext j
      change r.1 - m ≤ j.1.1 ↔ r.1 ≤ m + j.1.1
      exact tsub_le_iff_left
  · obtain ⟨L, C, h⟩ := h.exists_isSplitting hn s
    simp only [sub, dif_pos (Nat.le_of_lt_succ r.2)]
    exact Submodule.map_comap_eq_of_surjective h.surjective _
  · obtain ⟨L, C, h⟩ := h.exists_isSplitting hn s
    by_cases hr : m + r.1 ≤ m
    · obtain rfl : r = 0 := Fin.ext (Nat.le_zero.1 ((add_le_iff_nonpos_right _).1 hr))
      simp only [sub, dif_pos hr]
      refine (congrArg _ (V''.sub_last s)).trans ?_
      rw [Submodule.comap_bot, h.ker_eq_range, V'.sub_zero, Submodule.map_top]
    · simp only [sub, dif_neg hr]
      congr 2
      exact Fin.ext (Nat.add_sub_cancel_left _ _)

/-- A flag of the middle term of an exact sequence that has the subbundle among its steps comes from
flags of the two ends. -/
theorem exists_isFlagExtension_of_sub_eq (V : BundleFlag n κ S)
    (hV : ∀ s, V.sub s ⟨m, by omega⟩ = LinearMap.range (germMap A s)) :
    ∃ (V'' : BundleFlag t μ S) (V' : BundleFlag w μ' S), IsFlagExtension A B V'' V' V := by
  subst hκ
  have hn : Fintype.card (Fin n) = Fintype.card (Fin t) + Fintype.card (Fin w) := by simpa using hn
  have key (s : S) : ∃ (U : S.Opens), s ∈ U ∧
      ∃ (b : Module.Basis (Σ r, Fin (μ r)) Γ(S, U) (Fin t → Γ(S, U)))
      (b' : Module.Basis (Σ r, Fin (μ' r)) Γ(S, U) (Fin w → Γ(S, U))), ∀ (s : S) (hs : s ∈ U),
        (∀ r : Fin (m + 1), (V.sub s ⟨r.1, by omega⟩).map (germMap B s) =
          Submodule.span _ ((fun j => S.presheaf.germ U s hs ∘ b j) '' {j | r.1 ≤ j.1.1})) ∧
        ∀ r : Fin (m' + 1), (V.sub s ⟨m + r.1, by omega⟩).comap (germMap A s) =
          Submodule.span _ ((fun j => S.presheaf.germ U s hs ∘ b' j) '' {j | r.1 ≤ j.1.1}) := by
    obtain ⟨U, hU, hs⟩ := h.exists_opens_isSplitting hn s
    obtain ⟨U₁, hU₁, c, hc⟩ := V.exists_basis s
    obtain ⟨W, hW, hWU, hWU₁⟩ : ∃ W : S.Opens, s ∈ W ∧ W ≤ U ∧ W ≤ U₁ :=
      ⟨U ⊓ U₁, ⟨hU, hU₁⟩, inf_le_left, inf_le_right⟩
    obtain ⟨c, hc⟩ := BundleFlag.IsAdaptedOn.exists_restrict hc hWU₁
    obtain ⟨L, C, hs⟩ := hs W hWU
    have h₀ (j : Σ r, Fin (Fin.append μ μ' r)) (hj : m ≤ j.1.1) :
        (restrictMatrix B W).mulVec (c j) = 0 := by
      ext a
      refine TopCat.Presheaf.section_ext S.sheaf _ _ _ fun s hs => ?_
      obtain ⟨L, C, h⟩ := h.exists_isSplitting hn s
      have hk : S.presheaf.germ W s hs ∘ c j ∈ LinearMap.ker (germMap B s) := by
        rw [h.ker_eq_range, ← hV, hc s hs]
        exact Submodule.subset_span ⟨j, hj, rfl⟩
      exact (congrFun ((germ_comp_restrictMatrix_mulVec s hs B (c j)).trans hk) a).trans
        (map_zero _).symm
    let c' := c.reindex (sumSigmaAppend μ μ').symm
    have hc' (j) : c' j = c (sumSigmaAppend μ μ' j) := c.reindex_apply _ _
    have hT : Set.range (c' ∘ .inr) = c '' {j | m ≤ j.1.1} := by
      rw [image_append, setOf_le_fst_eq_empty le_rfl, Set.image_empty, Set.empty_union,
        show {j : Σ r, Fin (μ' r) | m ≤ m + j.1.1} = Set.univ from
          Set.eq_univ_of_forall fun j => Nat.le_add_right _ _, Set.image_univ]
      exact congrArg Set.range (funext fun j => hc' _)
    obtain ⟨b, b', hb, hb'⟩ := hs.exists_basis_ends c' (by
      rw [hT]
      refine le_antisymm ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨v, rfl⟩
        refine mem_span_image_of_germ c _ fun s hs => (hc s hs ⟨m, by omega⟩).le ?_
        rw [hV]
        exact ⟨_, (germ_comp_restrictMatrix_mulVec s hs A v).symm⟩
      · rintro _ ⟨j, hj, rfl⟩
        rw [← hs.ker_eq_range]
        exact h₀ j hj)
    refine ⟨W, hW, b, b', fun s hs => ⟨fun r => ?_, fun r => ?_⟩⟩
    · rw [hc s hs, Submodule.map_span, Set.image_image, image_append, Submodule.span_union]
      refine sup_eq_left.2 (Submodule.span_le.2 ?_) |>.trans ?_
      · rintro _ ⟨j, hj, rfl⟩
        change germMap B s _ ∈ _
        rw [← germ_comp_restrictMatrix_mulVec, h₀ _ (Nat.le_add_right _ _),
          show S.presheaf.germ W s hs ∘ (0 : Fin t → Γ(S, W)) = 0 from funext fun _ => map_zero _]
        exact zero_mem _
      · simp only [← germ_comp_restrictMatrix_mulVec, ← hc', hb]
    · obtain ⟨L, C, h⟩ := h.exists_isSplitting hn s
      refine Eq.trans ?_ (Submodule.comap_map_eq_of_injective h.injective _)
      rw [hc s hs, Submodule.map_span, Set.image_image, image_append]
      simp only [← germ_comp_restrictMatrix_mulVec, hb', hc', Nat.add_le_add_iff_left]
      rw [setOf_le_fst_eq_empty (Nat.le_add_right _ _), Set.image_empty, Set.empty_union]
  refine ⟨⟨fun s r => (V.sub s ⟨r.1, by omega⟩).map (germMap B s), fun s => ?_⟩,
    ⟨fun s r => (V.sub s ⟨m + r.1, by omega⟩).comap (germMap A s), fun s => ?_⟩,
    fun s r => rfl, fun s r => ?_⟩
  · obtain ⟨U, hU, b, _, h⟩ := key s
    exact ⟨U, hU, b, fun s hs => (h s hs).1⟩
  · obtain ⟨U, hU, _, b, h⟩ := key s
    exact ⟨U, hU, b, fun s hs => (h s hs).2⟩
  · refine (Submodule.map_comap_eq_self ?_).symm
    rw [← hV]
    exact V.sub_antitone s (Nat.le_add_right _ _)

end IsExactPair

namespace IsFlagExtension

variable {V'' U'' : BundleFlag t μ S} {V' U' : BundleFlag w μ' S} {V U : BundleFlag n κ S}

/-- The subbundle is a step of a flag that comes from the two ends. -/
theorem sub_eq_range (h : IsFlagExtension A B V'' V' V) (s : S) :
    V.sub s ⟨m, by omega⟩ = LinearMap.range (germMap A s) :=
  (h.sub_add s 0).trans (by rw [V'.sub_zero, Submodule.map_top])

/-- The first steps of a flag that comes from the two ends are the preimages of the steps of the
flag of the quotient. -/
theorem sub_eq_comap (h : IsFlagExtension A B V'' V' V) (hAB : IsExactPair A B) (hn : n = t + w)
    (s : S) (r : Fin (m + 1)) :
    V.sub s ⟨r.1, by omega⟩ = (V''.sub s r).comap (germMap B s) := by
  obtain ⟨L, C, hs⟩ := hAB.exists_isSplitting (by simpa using hn) s
  rw [← h.map_sub, Submodule.comap_map_eq_self]
  rw [hs.ker_eq_range, ← h.sub_eq_range]
  exact V.sub_antitone s (Nat.le_of_lt_succ r.2)

/-- The flags of the two ends determine the flag of the middle term. -/
theorem eq (h : IsFlagExtension A B V'' V' V) (h' : IsFlagExtension A B V'' V' U)
    (hAB : IsExactPair A B) (hn : n = t + w) : V = U := by
  ext s r : 3
  obtain ⟨r, hr'⟩ := r
  obtain hr | hr := le_total r m
  · exact (h.sub_eq_comap hAB hn s ⟨r, by omega⟩).trans
      (h'.sub_eq_comap hAB hn s ⟨r, by omega⟩).symm
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
    exact (h.sub_add s ⟨r, by omega⟩).trans (h'.sub_add s ⟨r, by omega⟩).symm

/-- The flag of the middle term determines the flags of the two ends. -/
theorem eq_ends (h : IsFlagExtension A B V'' V' V) (h' : IsFlagExtension A B U'' U' V)
    (hAB : IsExactPair A B) (hn : n = t + w) : V'' = U'' ∧ V' = U' := by
  refine ⟨?_, ?_⟩
  · ext s r : 3
    rw [← h.map_sub, ← h'.map_sub]
  · ext s r : 3
    obtain ⟨L, C, hs⟩ := hAB.exists_isSplitting (by simpa using hn) s
    exact Submodule.map_injective_of_injective hs.injective
      ((h.sub_add s r).symm.trans (h'.sub_add s r))

/-- A matrix maps the pullback of a submodule of germs onto the pullback of its image. -/
theorem map_span_stalkMap {p q : ℕ} (M : Matrix (Fin p) (Fin q) Γ(S, ⊤)) (f : S' ⟶ S) (s : S')
    (P : Submodule (S.presheaf.stalk (f s)) (Fin q → S.presheaf.stalk (f s))) :
    (Submodule.span (S'.presheaf.stalk s) ((f.stalkMap s ∘ ·) '' (P : Set (Fin q → _)))).map
      (germMap (M.map f.appTop) s) = Submodule.span (S'.presheaf.stalk s)
        ((f.stalkMap s ∘ ·) '' (P.map (germMap M (f s)) : Set (Fin p → _))) := by
  rw [Submodule.map_span, Set.image_image, Submodule.map_coe, Set.image_image]
  simp only [germMap_stalkMap]

/-- The relation between the flags of an exact sequence is kept by inverse images. -/
theorem pullback (h : IsFlagExtension A B V'' V' V) (f : S' ⟶ S) :
    IsFlagExtension (A.map f.appTop) (B.map f.appTop) (V''.pullback f) (V'.pullback f)
      (V.pullback f) where
  map_sub s r := by
    refine (map_span_stalkMap B f s _).trans ?_
    rw [h.map_sub]
    rfl
  sub_add s r := by
    refine Eq.trans ?_ (map_span_stalkMap A f s _).symm
    rw [← h.sub_add]
    rfl

end IsFlagExtension

end ComparisonTheorems.GeometricCanonicalBasis
