/-
Necks which are replaced by other pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartUnion

/-!
# Replaced necks

Necks in a piece are replaced by copies of another piece, which agrees with the neck off a compact
set.  If the necks are joined in another way, then so are the new ones.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsFar τ₀ τ f`: two pieces with a time agree at late times.
* `FurtherProofs.PropertyP.Piece.IsSwap τ₀ τ f e e' ι`: the necks `e` are replaced.

## Main results

* `FurtherProofs.PropertyP.Piece.IsJoin.swap`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {P₀ P X X' Y Y' : Piece G q} {I J : Type}

/-- The map `f` identifies the parts of `P₀` and `P` with times off `[-4, 4]`. -/
structure IsFar (τ₀ : P₀ → ℝ) (τ : P → ℝ) (f : P₀ → P) : Prop where
  continuous : Continuous τ
  apply_smul (g : G) (y : P) : τ (g • y) = τ y
  apply_eq {x : P₀} : 4 < |τ₀ x| → τ (f x) = τ₀ x
  exists_eq {y : P} : 4 < |τ y| → ∃ x, f x = y ∧ τ₀ x = τ y

/-- The piece `X'` is made from `X` by replacing the necks `e j` by the copies `e' j` of another
piece. -/
structure IsSwap (τ₀ : P₀ → ℝ) (τ : P → ℝ) (f : P₀ → P) (e : J → P₀ → X) (e' : J → P → X')
    {U : Opens X} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U} (ι : X.restrict U hU → X') : Prop where
  isPart_old (j : J) : IsPart (e j)
  disjoint_old : Pairwise (Disjoint on fun j => range (e j))
  isPart : IsPart ι
  isPart_new (j : J) : IsPart (e' j)
  disjoint_new : Pairwise (Disjoint on fun j => range (e' j))
  mem_iff (y : X) : y ∈ U ↔ ∀ j x, |τ₀ x| ≤ 4 → e j x ≠ y
  mem_range_iff (y : X') : y ∈ range ι ↔ ∀ j x, |τ x| ≤ 4 → e' j x ≠ y
  apply_eq (j : J) (x : P₀) (h : e j x ∈ U) : ι ⟨e j x, h⟩ = e' j (f x)

theorem isOpen_half {τ : P → ℝ} (hτ : Continuous τ) : ∀ b, IsOpen (half τ b)
  | false => isOpen_lt hτ continuous_const
  | true => isOpen_lt continuous_const hτ

theorem IsFar.smul_mem_half {τ₀ : P₀ → ℝ} {τ : P → ℝ} {f : P₀ → P} (h : IsFar τ₀ τ f) :
    ∀ b (g : G), ∀ y ∈ half τ b, g • y ∈ half τ b
  | false, g, y, hy => (h.apply_smul g y).trans_lt hy
  | true, g, y, hy => lt_of_lt_of_eq hy (h.apply_smul g y).symm

namespace IsSwap

variable {τ₀ : P₀ → ℝ} {τ : P → ℝ} {f : P₀ → P} {e : J → P₀ → X} {e' : J → P → X'} {U : Opens X}
  {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U} {ι : X.restrict U hU → X'} (h : IsSwap τ₀ τ f e e' ι)

include h

theorem eq_of_eq {j j' : J} {x x' : P₀} (hx : e j x = e j' x') : j = j' ∧ x = x' := by
  have hj : j = j' := by
    by_contra hj
    exact disjoint_left.1 (h.disjoint_old hj) ⟨x, rfl⟩ ⟨x', hx.symm⟩
  subst hj
  exact ⟨rfl, (h.isPart_old j).injective hx⟩

theorem eq_of_eq' {j j' : J} {x x' : P} (hx : e' j x = e' j' x') : j = j' ∧ x = x' := by
  have hj : j = j' := by
    by_contra hj
    exact disjoint_left.1 (h.disjoint_new hj) ⟨x, rfl⟩ ⟨x', hx.symm⟩
  subst hj
  exact ⟨rfl, (h.isPart_new j).injective hx⟩

theorem mem_iff_lt (j : J) (x : P₀) : e j x ∈ U ↔ 4 < |τ₀ x| := by
  refine (h.mem_iff _).trans ⟨fun h1 => not_le.1 fun h2 => h1 j x h2 rfl, fun h1 j' x' h2 h3 => ?_⟩
  rw [(h.eq_of_eq h3).2] at h2
  exact h1.not_ge h2

/-- The points of a new copy which come from the old space. -/
theorem apply_eq_iff (hf : IsFar τ₀ τ f) (x : X.restrict U hU) (j : J) (y : P) :
    ι x = e' j y ↔ ∃ x₀, f x₀ = y ∧ τ₀ x₀ = τ y ∧ e j x₀ = x.1 := by
  constructor
  · intro h1
    have h2 : 4 < |τ y| := not_le.1 fun h2 => (h.mem_range_iff _).1 ⟨x, h1⟩ j y h2 rfl
    obtain ⟨x₀, rfl, h3⟩ := hf.exists_eq h2
    have h4 : e j x₀ ∈ U := (h.mem_iff_lt j x₀).2 (h3 ▸ h2)
    exact ⟨x₀, rfl, h3, congrArg Subtype.val (h.isPart.injective
      ((h.apply_eq j x₀ h4).trans h1.symm))⟩
  · rintro ⟨x₀, rfl, -, h1⟩
    have h2 : e j x₀ ∈ U := h1 ▸ x.2
    rw [← h.apply_eq j x₀ h2]
    exact congrArg ι (Subtype.ext h1.symm)

end IsSwap

/-- **The new pieces are joined** as the necks were. -/
theorem IsJoin.swap {τ₀ : P₀ → ℝ} {τ : P → ℝ} {f : P₀ → P} (hf : IsFar τ₀ τ f) {e : J → P₀ → X}
    {π : I × Bool → J} {c : I → P₀ → Y} {V : Opens X} {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V}
    {ι : X.restrict V hV → Y} (h : IsJoin τ₀ e π c ι) {e' : J → P → X'} {U : Opens X}
    {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U} {κ : X.restrict U hU → X'} (hX : IsSwap τ₀ τ f e e' κ)
    {c' : I → P → Y'} {U' : Opens Y} {hU' : ∀ (g : G), ∀ y ∈ U', g • y ∈ U'}
    {κ' : Y.restrict U' hU' → Y'} (hY : IsSwap τ₀ τ f c c' κ') :
    ∃ (V' : Opens X') (hV' : ∀ (g : G), ∀ x ∈ V', g • x ∈ V') (ι' : X'.restrict V' hV' → Y'),
      IsJoin τ e' π c' ι' ∧ ∀ x (hx : x ∈ U), (κ ⟨x, hx⟩ ∈ V' ↔ x ∈ V) ∧
        ∀ (hxV : x ∈ V) (hxV' : κ ⟨x, hx⟩ ∈ V'), ∃ hx' : ι ⟨x, hxV⟩ ∈ U',
          ι' ⟨κ ⟨x, hx⟩, hxV'⟩ = κ' ⟨ι ⟨x, hxV⟩, hx'⟩ := by
  -- the points off the new copies
  have hVU : ∀ x (hx : x ∈ V), x ∈ U ↔ ι ⟨x, hx⟩ ∈ U' := fun x hx => by
    rw [hX.mem_iff, hY.mem_iff]
    constructor
    · intro h1 i z hz hzx
      obtain ⟨b, hb, h2⟩ := (h.apply_eq_iff _ _ _).1 hzx.symm
      exact h1 _ z hz h2
    · rintro h1 j z hz rfl
      obtain ⟨k, rfl, hk⟩ := (h.mem_iff j z).1 hx
      exact h1 k.1 z hz (h.apply_eq k z hx hk).symm
  -- the two spaces have the common parts `W`
  have hO := isOpen_half hf.continuous
  have hOG := hf.smul_mem_half
  have hVUG : ∀ (g : G), ∀ x ∈ V ⊓ U, g • x ∈ V ⊓ U := fun g x hx => ⟨hV g x hx.1, hU g x hx.2⟩
  let W : Option (I × Bool) → Piece G q
    | none => X.restrict (V ⊓ U) hVUG
    | some k => P.restrict ⟨half τ k.2, hO k.2⟩ (hOG k.2)
  let l : ∀ a, W a → X'
    | none => fun x : (V ⊓ U : Opens X) => κ ⟨x.1, x.2.2⟩
    | some k => fun y : (⟨half τ k.2, hO k.2⟩ : Opens P) => e' (π k) y.1
  let r : ∀ a, W a → Y'
    | none => fun x : (V ⊓ U : Opens X) => κ' ⟨ι ⟨x.1, x.2.1⟩, (hVU _ _).1 x.2.2⟩
    | some k => fun y : (⟨half τ k.2, hO k.2⟩ : Opens P) => c' k.1 y.1
  have hl : ∀ a, IsPart (l a)
    | none => hX.isPart.comp (isEmbedding_codRestrict (isEmbedding_val (V ⊓ U) hVUG) U hU
        fun x => x.2.2).isPart
    | some k => (hX.isPart_new (π k)).comp (isEmbedding_val _ (hOG k.2)).isPart
  have hr : ∀ a, IsPart (r a)
    | none => hY.isPart.comp ((h.isPart.comp (isEmbedding_codRestrict
        (isEmbedding_val (V ⊓ U) hVUG) V hV fun x => x.2.1).isPart).isPart_codRestrict U' hU'
          fun x => (hVU _ _).1 x.2.2)
    | some k => (hY.isPart_new k.1).comp (isEmbedding_val _ (hOG k.2)).isPart
  have hhalf : ∀ {x₀ : P₀} {y : P}, τ₀ x₀ = τ y → ∀ b, x₀ ∈ half τ₀ b ↔ y ∈ half τ b := by
    rintro x₀ y hxy (_ | _)
    exacts [⟨hxy.symm.trans_lt, hxy.trans_lt⟩,
      ⟨fun h1 => h1.trans_eq hxy, fun h1 => h1.trans_eq hxy.symm⟩]
  have hkey : ∀ (x : (V ⊓ U : Opens X)) (k : I × Bool) (y : P), y ∈ half τ k.2 →
      (κ ⟨x.1, x.2.2⟩ = e' (π k) y ↔ κ' ⟨ι ⟨x.1, x.2.1⟩, (hVU _ _).1 x.2.2⟩ = c' k.1 y) :=
    fun x k y hy => by
      refine (hX.apply_eq_iff hf _ _ _).trans (Iff.trans ?_ (hY.apply_eq_iff hf _ _ _).symm)
      refine exists_congr fun x₀ => and_congr_right fun _ => and_congr_right fun h1 => ?_
      have h2 := (hhalf h1 k.2).2 hy
      rw [← h.apply_eq k x₀ (h.mem k h2) h2]
      exact ⟨fun h3 => congrArg ι (Subtype.ext h3), fun h3 => congrArg Subtype.val
        (h.isPart.injective h3)⟩
  have hlr : ∀ a b x y, l a x = l b y ↔ r a x = r b y
    | none, none, x, y => by
      refine ⟨fun h1 => congrArg (r none) ?_, fun h1 => congrArg (l none) ?_⟩
      · exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ U))) (hX.isPart.injective h1))
      · exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ V))) (h.isPart.injective
          (congrArg (Subtype.val (p := (· ∈ U'))) (hY.isPart.injective h1))))
    | none, some k, x, y => hkey x k y.1 y.2
    | some k, none, x, y => eq_comm.trans ((hkey y k x.1 x.2).trans eq_comm)
    | some (i, b), some (i', b'), y, y' => by
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · obtain ⟨h2, h3⟩ := hX.eq_of_eq' h1
        obtain rfl : b = b' := eq_of_mem_half (h3 ▸ y.2) y'.2
        obtain rfl := h.injective b h2
        exact congrArg (c' i) h3
      · obtain ⟨rfl, h3⟩ := hY.eq_of_eq' h1
        obtain rfl : b = b' := eq_of_mem_half (h3 ▸ y.2) y'.2
        exact congrArg (e' (π (i, b))) h3
  let V' : Opens X' :=
    ⟨⋃ a, range (l a), isOpen_iUnion fun a => (hl a).isOpenEmbedding.isOpen_range⟩
  have hV' : ∀ (g : G), ∀ x ∈ V', g • x ∈ V' := by
    rintro g x hx
    obtain ⟨a, x, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion_of_mem a ⟨g • x, (hl a).map_smul g x⟩
  obtain ⟨ι', hι', hι'l, hι'r⟩ := exists_partUnion hl hr hlr hV' rfl
  have hVl : ∀ {x}, x ∈ V' ↔ ∃ a y, l a y = x := fun {x} => by
    show x ∈ ⋃ a, range (l a) ↔ _
    simp
  have h1 : ∀ j y, e' j y ∈ V' ↔ ∃ k, π k = j ∧ y ∈ half τ k.2 := fun j y => by
    refine hVl.trans ⟨?_, ?_⟩
    · rintro ⟨_ | k, x, hx⟩
      · obtain ⟨x₀, -, h2, h3⟩ := (hX.apply_eq_iff hf _ _ _).1 hx
        obtain ⟨k, hk, hk'⟩ := (h.mem_iff j x₀).1 (h3 ▸ x.2.1)
        exact ⟨k, hk, (hhalf h2 _).1 hk'⟩
      · obtain ⟨h2, h3⟩ := hX.eq_of_eq' hx
        exact ⟨k, h2, h3 ▸ x.2⟩
    · rintro ⟨k, rfl, hk⟩
      exact ⟨some k, ⟨y, hk⟩, rfl⟩
  have h2 : ∀ x (hx : x ∈ U), κ ⟨x, hx⟩ ∈ V' ↔ x ∈ V := fun x hx => by
    refine hVl.trans ⟨?_, fun hxV => ⟨none, ⟨x, hxV, hx⟩, rfl⟩⟩
    rintro ⟨_ | k, y, hy⟩
    · have h3 : y.1 = x := congrArg (Subtype.val (p := (· ∈ U))) (hX.isPart.injective hy)
      exact h3 ▸ y.2.1
    · obtain ⟨x₀, -, h3, h4 : e (π k) x₀ = x⟩ := (hX.apply_eq_iff hf _ _ _).1 (Eq.symm hy)
      exact h4 ▸ h.mem k ((hhalf h3 _).2 y.2)
  refine ⟨V', hV', ι', ⟨h.injective, hX.isPart_new, hX.disjoint_new, h1, ?_, hι',
    hY.isPart_new, hY.disjoint_new, fun k y hy hk => hι'l (some k) ⟨y, hk⟩ hy, fun y => ?_⟩,
    fun x hx => ⟨h2 x hx, fun hxV hxV' => ⟨(hVU x hxV).1 hx, hι'l none ⟨x, hxV, hx⟩ hxV'⟩⟩⟩
  · have h3 := hX.isPart.isOpenEmbedding.isOpenMap _ (h.isOpen_rest.preimage
      (continuous_subtype_val (p := (· ∈ U))))
    have h4 : IsOpen (⋃ p : {p : J × Bool // ∀ i, π (i, p.2) ≠ p.1}, e' p.1.1 '' half τ p.1.2) :=
      isOpen_iUnion fun p => (hX.isPart_new p.1.1).isOpenEmbedding.isOpenMap _ (hO p.1.2)
    convert h3.union h4 using 1
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      by_cases hyκ : y ∈ range κ
      · obtain ⟨⟨x, hx⟩, rfl⟩ := hyκ
        exact .inl ⟨⟨x, hx⟩, ⟨fun hxV => hy ((h2 x hx).2 hxV), fun j z hz =>
          (hX.mem_iff x).1 hx j z (by simp [hz])⟩, rfl⟩
      · obtain ⟨j, z, -, rfl⟩ : ∃ j z, |τ z| ≤ 4 ∧ e' j z = y := by
          by_contra! h5
          exact hyκ ((hX.mem_range_iff y).2 h5)
        obtain ⟨b, hb⟩ := exists_mem_half fun h5 => hy0 j z h5 rfl
        exact .inr (mem_iUnion_of_mem ⟨(j, b), fun i hi => hy ((h1 j z).2 ⟨(i, b), hi, hb⟩)⟩
          ⟨z, hb, rfl⟩)
    · rintro (⟨⟨x, hx⟩, hxR, rfl⟩ | hy)
      · exact ⟨fun hxV => hxR.1 ((h2 x hx).1 hxV), fun j z hz h5 =>
          (hX.mem_range_iff _).1 ⟨_, rfl⟩ j z (by simp [hz]) h5⟩
      · obtain ⟨⟨⟨j, b⟩, hjb⟩, z, hz, rfl⟩ := mem_iUnion.1 hy
        refine ⟨fun h5 => ?_, fun j' z' hz' h5 => ?_⟩
        · obtain ⟨⟨i, b'⟩, hi, hb'⟩ := (h1 j z).1 h5
          obtain rfl := eq_of_mem_half hz hb'
          exact hjb i hi
        · rw [(hX.eq_of_eq' h5).2] at hz'
          exact ne_zero_of_mem_half hz hz'
  · rw [hι'r, mem_iUnion]
    constructor
    · rintro ⟨_ | k, x, rfl⟩ i z hz h3
      · exact (hY.mem_range_iff _).1 ⟨_, rfl⟩ i z (by simp [hz]) h3
      · rw [(hY.eq_of_eq' h3).2] at hz
        exact ne_zero_of_mem_half x.2 hz
    · intro hy
      by_cases hyκ : y ∈ range κ'
      · obtain ⟨⟨y, hy'⟩, rfl⟩ := hyκ
        obtain ⟨⟨x, hx⟩, rfl⟩ := (h.mem_range_iff y).2 fun i z hz =>
          (hY.mem_iff y).1 hy' i z (by simp [hz])
        exact ⟨none, ⟨x, hx, (hVU x hx).2 hy'⟩, rfl⟩
      · obtain ⟨i, z, -, rfl⟩ : ∃ i z, |τ z| ≤ 4 ∧ c' i z = y := by
          by_contra! h5
          exact hyκ ((hY.mem_range_iff y).2 h5)
        obtain ⟨b, hb⟩ := exists_mem_half fun h5 => hy i z h5 rfl
        exact ⟨some (i, b), ⟨z, hb⟩, rfl⟩

end FurtherProofs.PropertyP.Piece
