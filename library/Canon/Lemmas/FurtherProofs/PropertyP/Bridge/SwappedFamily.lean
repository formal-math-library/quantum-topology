/-
One neck after the other is replaced.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SwappedNecks

/-!
# Families of replaced necks

Finitely many necks in a piece are replaced one after the other, and this does not matter far out.

## Main results

* `FurtherProofs.PropertyP.Piece.IsSwap.option`: one more neck is replaced.
* `FurtherProofs.PropertyP.Piece.IsSwap.exists_isCompact_preimage`,
  `FurtherProofs.PropertyP.Piece.IsSwap.exists_isCompact_image`: compact sets.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {P₀ P X X' X'' : Piece G q} {J : Type}

/-- The part of `X` which a map on the part `U` carries to the part `V`. -/
def preimagePart {U : Opens X} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U} {κ : X.restrict U hU → X'}
    (hκ : IsPart κ) (V : Opens X') : Opens X where
  carrier := {x | ∃ hx : x ∈ U, κ ⟨x, hx⟩ ∈ V}
  is_open' := by
    have h1 : IsOpen (κ ⁻¹' V) := V.isOpen.preimage hκ.contMDiff.continuous
    convert U.isOpen.isOpenMap_subtype_val _ h1 using 1
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx', rfl⟩
    · rintro ⟨⟨x, hx⟩, hx', rfl⟩
      exact ⟨hx, hx'⟩

theorem smul_mem_preimagePart {U : Opens X} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}
    {κ : X.restrict U hU → X'} (hκ : IsPart κ) {V : Opens X'} (hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V)
    (g : G) : ∀ x ∈ preimagePart hκ V, g • x ∈ preimagePart hκ V := by
  rintro x ⟨hx, hx'⟩
  refine ⟨hU g x hx, ?_⟩
  have h1 := hκ.map_smul g ⟨x, hx⟩
  exact (congrArg (· ∈ V) h1).mpr (hV g _ hx')

namespace IsSwap

variable {τ₀ : P₀ → ℝ} {τ : P → ℝ} {f : P₀ → P} {e : J → P₀ → X} {e' : J → P → X'} {U : Opens X}
  {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U} {κ : X.restrict U hU → X'} (h : IsSwap τ₀ τ f e e' κ)
  (hf : IsFar τ₀ τ f) {e₀ : P₀ → X} (hd : ∀ j, Disjoint (range e₀) (range (e j)))

include h hd

/-- A further neck is not changed. -/
theorem mem_of_disjoint (x : P₀) : e₀ x ∈ U :=
  (h.mem_iff _).2 fun j x' _ hx' => disjoint_left.1 (hd j) ⟨x, rfl⟩ ⟨x', hx'⟩

variable {k : P₀ → X'} (hk : ∀ x, k x = κ ⟨e₀ x, h.mem_of_disjoint hd x⟩) {k' : P → X''}
  {V : Opens X'} {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V} {κ' : X'.restrict V hV → X''}
  (h' : IsSwap τ₀ τ f (fun _ : Unit => k) (fun _ => k') κ')

include hf hk h'

theorem mem_of_disjoint' (j : J) (y : P) : e' j y ∈ V := by
  refine (h'.mem_iff _).2 fun _ x _ hx => ?_
  rw [hk] at hx
  obtain ⟨x₀, -, -, h1⟩ := (h.apply_eq_iff hf _ _ _).1 hx
  exact disjoint_left.1 (hd j) ⟨x, rfl⟩ ⟨x₀, h1⟩

/-- **One more neck is replaced.** -/
theorem option (he₀ : IsPart e₀) {e'' : Option J → P → X''} (h0 : e'' none = k')
    (h1 : ∀ j y, e'' (some j) y = κ' ⟨e' j y, h.mem_of_disjoint' hf hd hk h' j y⟩) :
    IsSwap (X := X) τ₀ τ f (fun j : Option J => j.elim e₀ e) e''
      (hU := smul_mem_preimagePart h.isPart hV) fun x : preimagePart h.isPart V =>
        κ' ⟨κ ⟨x.1, x.2.1⟩, x.2.2⟩ := by
  have hne : ∀ j y x, κ' ⟨e' j y, h.mem_of_disjoint' hf hd hk h' j y⟩ ≠ k' x := fun j y x hyx => by
    obtain ⟨x₀, -, -, h2⟩ := (h'.apply_eq_iff hf _ () _).1 hyx
    obtain ⟨x₁, -, -, h3⟩ := (h.apply_eq_iff hf _ _ _).1 ((hk x₀).symm.trans h2)
    exact disjoint_left.1 (hd j) ⟨x₀, rfl⟩ ⟨x₁, h3⟩
  refine ⟨fun j => ?_, ?_, ?_, fun j => ?_, ?_, fun y => ⟨?_, fun hy => ?_⟩,
    fun y => ⟨?_, fun hy => ?_⟩, fun j x hx => ?_⟩
  · cases j
    exacts [he₀, h.isPart_old _]
  · rintro (_ | i) (_ | j) hij
    exacts [(hij rfl).elim, hd j, (hd i).symm, h.disjoint_old fun h2 => hij (congrArg some h2)]
  · exact h'.isPart.comp ((h.isPart.comp (isEmbedding_codRestrict (isEmbedding_val _
      (smul_mem_preimagePart h.isPart hV)) U hU fun x => x.2.1).isPart).isPart_codRestrict V hV
        fun x => x.2.2)
  · cases j with
    | none => exact h0 ▸ h'.isPart_new ()
    | some j =>
      rw [funext (h1 j)]
      exact h'.isPart.comp ((h.isPart_new j).isPart_codRestrict V hV _)
  · rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
      simp only [h0, h1] at hz
      exact hne _ _ _ hz
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
      simp only [h0, h1] at hz
      exact hne _ _ _ hz.symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
      simp only [h1] at hz
      exact hij (congrArg some (h.eq_of_eq' (congrArg Subtype.val (h'.isPart.injective hz))).1.symm)
  · rintro ⟨hy, hy'⟩ (_ | j) x hx hxy
    · exact (h'.mem_iff _).1 hy' () x hx ((hk x).trans (congrArg κ (Subtype.ext hxy)))
    · exact (h.mem_iff _).1 hy j x hx hxy
  · have h2 : y ∈ U := (h.mem_iff y).2 fun j => hy (some j)
    refine ⟨h2, (h'.mem_iff _).2 fun _ x hx hxy => hy none x hx ?_⟩
    rw [hk] at hxy
    exact congrArg Subtype.val (h.isPart.injective hxy)
  · rintro ⟨x, rfl⟩ (_ | j) z hz hzx
    · exact (h'.mem_range_iff _).1 ⟨_, rfl⟩ () z hz ((congrFun h0 z).symm.trans hzx)
    · exact (h.mem_range_iff _).1 ⟨_, rfl⟩ j z hz
        (congrArg Subtype.val (h'.isPart.injective ((h1 j z).symm.trans hzx)))
  · obtain ⟨⟨x', hx'⟩, rfl⟩ := (h'.mem_range_iff y).2 fun _ z hz hzy =>
      hy none z hz ((congrFun h0 z).trans hzy)
    obtain ⟨x, rfl⟩ := (h.mem_range_iff x').2 fun j z hz hzx => hy (some j) z hz
      ((h1 j z).trans (congrArg κ' (Subtype.ext hzx)))
    exact ⟨⟨x.1, x.2, hx'⟩, rfl⟩
  · cases j with
    | none =>
      rw [h0]
      have h2 : k x ∈ V := (hk x).symm ▸ hx.2
      exact (congrArg κ' (Subtype.ext (hk x).symm)).trans (h'.apply_eq () x h2)
    | some j =>
      rw [h1]
      exact congrArg κ' (Subtype.ext (h.apply_eq j x hx.1))

end IsSwap

namespace IsSwap

variable {τ₀ : P₀ → ℝ} {τ : P → ℝ} {f : P₀ → P} {e : J → P₀ → X} {e' : J → P → X'} {U : Opens X}
  {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U} {κ : X.restrict U hU → X'} (h : IsSwap τ₀ τ f e e' κ)

include h

/-- The new part of a copy is closed. -/
theorem isCompact_preimage {C : Set X'} (hC : IsCompact C) (j : J) :
    IsCompact {y | |τ y| ≤ 4 ∧ e' j y ∈ C} := by
  have h1 : IsClosed ((range κ)ᶜ ∩ (⋃ i : {i // i ≠ j}, range (e' i.1))ᶜ) :=
    h.isPart.isOpenEmbedding.isOpen_range.isClosed_compl.inter
      (isOpen_iUnion fun i : {i // i ≠ j} =>
        (h.isPart_new i.1).isOpenEmbedding.isOpen_range).isClosed_compl
  have h2 : ∀ {y}, y ∈ (range κ)ᶜ ∩ (⋃ i : {i // i ≠ j}, range (e' i.1))ᶜ →
      ∃ z, |τ z| ≤ 4 ∧ e' j z = y := fun {y} hy => by
    by_contra! h2
    refine hy.1 ((h.mem_range_iff y).2 fun i z hz hzy => ?_)
    by_cases hij : i = j
    · exact h2 z hz (hij ▸ hzy)
    · exact hy.2 (mem_iUnion_of_mem ⟨i, hij⟩ ⟨z, hzy⟩)
  convert ((h.isPart_new j).isOpenEmbedding.isInducing.isCompact_preimage_iff fun y hy => ?_).2
    (hC.inter_right h1) using 1
  · ext y
    refine ⟨fun hy => ⟨hy.2, fun h3 => (h.mem_range_iff _).1 h3 j y hy.1 rfl, fun h3 => ?_⟩,
      fun hy => ⟨?_, hy.1⟩⟩
    · obtain ⟨⟨i, hij⟩, z', hz'⟩ := mem_iUnion.1 h3
      exact hij (h.eq_of_eq' hz').1
    · obtain ⟨z, hz, hzy⟩ := h2 hy.2
      rwa [← (h.isPart_new j).injective hzy]
  · obtain ⟨z, -, hz⟩ := h2 hy.2
    exact ⟨z, hz⟩

/-- What comes from a compact set. -/
theorem exists_isCompact_preimage [Finite J] (hf : IsFar τ₀ τ f) (h0 : IsCompact {x | |τ₀ x| ≤ 5})
    {C : Set X'} (hC : IsCompact C) :
    ∃ C₀, IsCompact C₀ ∧ ∀ x : X.restrict U hU, κ x ∈ C → x.1 ∈ C₀ := by
  have h1 : IsOpen (⋃ j, e' j '' {y | |τ y| < 5}) := isOpen_iUnion fun j =>
    (h.isPart_new j).isOpenEmbedding.isOpenMap _ (isOpen_lt hf.continuous.abs continuous_const)
  have h2 : IsCompact (κ ⁻¹' (C \ ⋃ j, e' j '' {y | |τ y| < 5})) := by
    refine (h.isPart.isOpenEmbedding.isInducing.isCompact_preimage_iff fun y hy => ?_).2
      (hC.diff h1)
    exact (h.mem_range_iff y).2 fun j z hz hzy => hy.2 (mem_iUnion_of_mem j ⟨z, hz.trans_lt
      (by norm_num), hzy⟩)
  refine ⟨Subtype.val '' (κ ⁻¹' (C \ ⋃ j, e' j '' {y | |τ y| < 5})) ∪ ⋃ j, e j '' {x | |τ₀ x| ≤ 5},
    (h2.image continuous_subtype_val).union (isCompact_iUnion fun j => h0.image
      (h.isPart_old j).contMDiff.continuous), fun x hx => ?_⟩
  by_cases h3 : κ x ∈ ⋃ j, e' j '' {y | |τ y| < 5}
  · obtain ⟨j, y, hy, h4⟩ := mem_iUnion.1 h3
    obtain ⟨x₀, -, h5, h6⟩ := (h.apply_eq_iff hf x j y).1 h4.symm
    exact .inr (mem_iUnion_of_mem j ⟨x₀, (h5 ▸ hy : |τ₀ x₀| < 5).le, h6⟩)
  · exact .inl ⟨x, ⟨hx, h3⟩, rfl⟩

/-- What goes to a compact set. -/
theorem exists_isCompact_image [Finite J] (hf : IsFar τ₀ τ f) (h0 : Continuous τ₀)
    (h1 : IsCompact {y | 4 ≤ |τ y| ∧ |τ y| ≤ 5}) {C : Set X} (hC : IsCompact C) :
    ∃ C', IsCompact C' ∧ ∀ x : X.restrict U hU, x.1 ∈ C → κ x ∈ C' := by
  have h2 : IsOpen (⋃ j, e j '' {y | |τ₀ y| < 5}) := isOpen_iUnion fun j =>
    (h.isPart_old j).isOpenEmbedding.isOpenMap _ (isOpen_lt h0.abs continuous_const)
  have h3 : IsCompact ((Subtype.val : U → X) ⁻¹' (C \ ⋃ j, e j '' {y | |τ₀ y| < 5})) := by
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun y hy => ?_).2 (hC.diff h2)
    exact ⟨⟨y, (h.mem_iff y).2 fun j z hz hzy => hy.2 (mem_iUnion_of_mem j ⟨z, hz.trans_lt
      (by norm_num), hzy⟩)⟩, rfl⟩
  refine ⟨κ '' _ ∪ ⋃ j, e' j '' _, (h3.image h.isPart.contMDiff.continuous).union
    (isCompact_iUnion fun j => h1.image (h.isPart_new j).contMDiff.continuous), fun x hx => ?_⟩
  by_cases h4 : x.1 ∈ ⋃ j, e j '' {y | |τ₀ y| < 5}
  · obtain ⟨j, y, hy, h5⟩ := mem_iUnion.1 h4
    have h6 : e j y ∈ U := h5 ▸ x.2
    have h7 := (h.mem_iff_lt j y).1 h6
    refine .inr (mem_iUnion_of_mem j ⟨f y, ?_, ?_⟩)
    · rw [mem_ofPred, hf.apply_eq h7]
      exact ⟨h7.le, le_of_lt hy⟩
    · rw [← h.apply_eq j y h6]
      exact congrArg κ (Subtype.ext h5)
  · exact .inl ⟨x, ⟨hx, h4⟩, rfl⟩

end IsSwap

end FurtherProofs.PropertyP.Piece
