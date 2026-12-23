/-
Pieces whose necks are joined in another way, seen from the new piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartSymm

/-!
# Necks are joined again

If the necks of a piece are cut and joined in another way, then the necks of the new piece may be
cut and joined again, such that each component of the old piece is obtained.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.exists_isJoin`: the piece before its necks were cut.
* `FurtherProofs.PropertyP.Piece.IsJoin.exists_symm`: the components of the old piece.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {P X Y : Piece G q} {I J : Type} {τ : P → ℝ}
  {k : I → P → X} {c : J → P → Y} {π : I × Bool → J} {U : Opens X}
  {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U} {f : X.restrict U hU → Y}

/-- **A piece which is cut along necks** `k` is made from the part of another piece in which it
lies. -/
theorem IsPart.exists_isJoin (hf : IsPart f) (hk : ∀ i, IsPart (k i))
    (hkd : Pairwise (Disjoint on fun i => range (k i))) (hc : ∀ j, IsPart (c j))
    (hcd : Pairwise (Disjoint on fun j => range (c j))) (hπ : ∀ b, Injective fun i => π (i, b))
    (hUk : ∀ x, x ∈ U ↔ ∀ i y, τ y = 0 → k i y ≠ x)
    (h : ∀ l x (hx : k l.1 x ∈ U), x ∈ half τ l.2 → f ⟨_, hx⟩ = c (π l) x)
    (hfc : ∀ j y, c j y ∈ range f → ∃ l, π l = j ∧ y ∈ half τ l.2)
    (hr : IsOpen {y | y ∉ range f ∧ ∀ j x, τ x = 0 → c j x ≠ y}) :
    ∃ (V : Opens Y) (hV : ∀ (g : G), ∀ y ∈ V, g • y ∈ V) (ι : Y.restrict V hV → X),
      (V : Set Y) = range f ∧ IsJoin τ c π k ι ∧ ∀ x hx, ι ⟨f x, hx⟩ = x.1 := by
  let V : Opens Y := ⟨range f, hf.isOpenEmbedding.isOpen_range⟩
  have hV : ∀ (g : G), ∀ y ∈ V, g • y ∈ V := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, hf.map_smul g x⟩
  obtain ⟨g, hg, hgf, hfg⟩ := (hf.isPart_codRestrict V hV mem_range_self).exists_symm
    fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have h1 : ∀ (l : I × Bool) x, x ∈ half τ l.2 → k l.1 x ∈ U := fun l x hx =>
    (hUk _).2 fun i y hy hyx => by
      obtain rfl : i = l.1 := by
        by_contra h2
        exact disjoint_left.1 (hkd h2) ⟨y, rfl⟩ ⟨x, hyx.symm⟩
      exact ne_zero_of_mem_half hx ((hk _).injective hyx ▸ hy)
  refine ⟨V, hV, fun y => (g y).1, rfl, ⟨hπ, hc, hcd, fun j x => ⟨hfc j x, ?_⟩, hr,
    (isEmbedding_val U hU).isPart.comp hg, hk, hkd, fun l x hx hxl => ?_, fun x => ?_⟩,
    fun x hx => congrArg Subtype.val (hgf x)⟩
  · rintro ⟨l, rfl, hx⟩
    exact ⟨_, h l x (h1 l x hx) hx⟩
  · have h2 := h l x (h1 l x hxl) hxl
    exact (congrArg (fun y => (g y).1)
      (Subtype.ext h2.symm : (⟨_, hx⟩ : V) = ⟨f _, mem_range_self _⟩)).trans
        (congrArg Subtype.val (hgf _))
  · rw [← hUk]
    constructor
    · rintro ⟨y, rfl⟩
      exact (g y).2
    · exact fun hx => ⟨⟨f ⟨x, hx⟩, mem_range_self _⟩, congrArg Subtype.val (hgf _)⟩

/-- **The parts of a piece before its necks are joined in another way** are made from parts of the
new piece.  The piece `X` is a component of the old one `Z`. -/
theorem IsJoin.exists_symm {Z : Piece G q} {K : Type} {e : K → P → Z} {π : J × Bool → K}
    {V : Opens Z} {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V} {ι : Z.restrict V hV → Y}
    (h : IsJoin τ e π c ι) (hVe : ∀ x, x ∈ V ↔ ∀ i y, τ y = 0 → e i y ≠ x) {j : X → Z}
    (hj : IsPart j) (hjc : IsClosed (range j)) {σ : I → K} (hσ : Injective σ)
    (hk : ∀ i, IsPart (k i)) (hjk : ∀ i y, j (k i y) = e (σ i) y)
    (hjσ : ∀ i y, e i y ∈ range j → i ∈ range σ) {π' : I × Bool → J}
    (hπ : ∀ l, π (π' l, l.2) = σ l.1) :
    ∃ (V' : Opens Y) (hV' : ∀ (g : G), ∀ y ∈ V', g • y ∈ V') (ι' : Y.restrict V' hV' → X),
      IsJoin τ c π' k ι' ∧ (∀ y, y ∈ V' ↔ ∃ x hx, ι ⟨j x, hx⟩ = y) ∧
      ∀ x hx hx', ι' ⟨ι ⟨j x, hx⟩, hx'⟩ = x := by
  have hkd : Pairwise (Disjoint on fun i => range (k i)) := fun i i' hi => by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', hy⟩
    refine disjoint_left.1 (h.disjoint_old (hσ.ne hi)) ⟨y, rfl⟩ ⟨y', ?_⟩
    rw [← hjk, ← hjk, hy]
  let U : Opens X := ⟨j ⁻¹' V, V.isOpen.preimage hj.contMDiff.continuous⟩
  have hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U := fun g x hx => by
    show j (g • x) ∈ V
    rw [hj.map_smul]
    exact hV g _ hx
  have hUk : ∀ x, x ∈ U ↔ ∀ i y, τ y = 0 → k i y ≠ x := fun x => by
    refine (hVe (j x)).trans ⟨fun h1 i y hy hyx => h1 (σ i) y hy (by rw [← hjk, hyx]),
      fun h1 i y hy hyx => ?_⟩
    obtain ⟨i, rfl⟩ := hjσ i y ⟨x, hyx.symm⟩
    exact h1 i y hy (hj.injective ((hjk i y).trans hyx))
  have hf : IsPart (X := X.restrict U hU) (Y := Y) fun x : U => ι ⟨j x, x.2⟩ :=
    h.isPart.comp ((hj.comp (isEmbedding_val U hU).isPart).isPart_codRestrict V hV fun x => x.2)
  have hπ' : ∀ b, Injective fun i => π' (i, b) := fun b i i' hi =>
    hσ ((hπ (i, b)).symm.trans ((congrArg (fun i => π (i, b)) hi).trans (hπ (i', b))))
  have h4 : ∀ (l : I × Bool) x (hx : k l.1 x ∈ U), x ∈ half τ l.2 →
      ι ⟨j (k l.1 x), hx⟩ = c (π' l) x := fun l x hx hxl => by
    have h4 : j (k l.1 x) = e (π (π' l, l.2)) x := by rw [hjk, hπ]
    exact (congrArg ι (Subtype.ext h4)).trans (h.apply_eq (π' l, l.2) x (h4 ▸ hx) hxl)
  obtain ⟨V', hV', ι', h1, h2, h3⟩ := hf.exists_isJoin (τ := τ) hk hkd h.isPart_new h.disjoint_new
    hπ' hUk h4 (by
      rintro i y ⟨x, hx⟩
      obtain ⟨b, hb, h4⟩ := (h.apply_eq_iff _ _ _).1 hx
      obtain ⟨i', hi'⟩ := hjσ _ _ ⟨x.1, h4.symm⟩
      exact ⟨(i', b), h.injective b ((hπ (i', b)).trans hi'), hb⟩) (by
      convert h.isPart.isOpenEmbedding.isOpenMap _ (hjc.isOpen_compl.preimage
        continuous_subtype_val : IsOpen {x : V | x.1 ∉ range j}) using 1
      ext y
      constructor
      · rintro ⟨h4, h5⟩
        obtain ⟨x, rfl⟩ := (h.mem_range_iff y).2 fun i x hx => h5 i x hx
        refine ⟨x, ?_, rfl⟩
        rintro ⟨z, hz⟩
        exact h4 ⟨⟨z, show j z ∈ V from hz ▸ x.2⟩, congrArg ι (Subtype.ext hz)⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, fun i y hy => (h.mem_range_iff _).1 ⟨x, rfl⟩ i y hy⟩
        rintro ⟨z, hz⟩
        exact hx ⟨z.1, congrArg Subtype.val (h.isPart.injective hz)⟩)
  refine ⟨V', hV', ι', h2, fun y => ?_, fun x hx hx' => h3 ⟨x, hx⟩ hx'⟩
  rw [← SetLike.mem_coe, h1]
  exact ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩⟩

end FurtherProofs.PropertyP.Piece
