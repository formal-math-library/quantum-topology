/-
The number of parts of the overlap of two open sets that cover a space.
-/
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Counting overlaps

Let two open sets cover a path connected space whose fundamental group has `r` generators. If their
overlap has `k` parts, the two sets have at least `k + 1 - r` parts. This is the exact sequence of
Mayer and Vietoris in degree zero.

## Main results

* `VanKampen.card_lt_card_add_card_add_ncard`.
-/

open Set Function Topology

namespace VanKampen

/-- A vector space that is spanned by differences of two kinds of vectors has fewer dimensions than
there are such vectors. -/
theorem finrank_lt_card_add_card {M K P Q : Type*} [AddCommGroup M] [Module ℚ M] [Nonempty K]
    [Fintype P] [Fintype Q] {p : K → P} {q : K → Q} {g : P → M} {h : Q → M}
    (hM : Submodule.span ℚ (range fun k => h (q k) - g (p k)) = ⊤) :
    Module.finrank ℚ M < Fintype.card P + Fintype.card Q := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty K›
  let v : P ⊕ Q → M := fun a => a.elim g h - h (q k₀)
  let s : Finset (P ⊕ Q) := Finset.univ.erase (.inr (q k₀))
  have h1 : ∀ a, v a ∈ Submodule.span ℚ (s.image v : Set M) := fun a => by
    by_cases ha : a = .inr (q k₀)
    · rw [ha, show v (.inr (q k₀)) = 0 from sub_self _]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_image_of_mem v (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)))
  have h2 : Submodule.span ℚ (s.image v : Set M) = ⊤ := by
    refine eq_top_iff.2 (hM.ge.trans (Submodule.span_le.2 (range_subset_iff.2 fun k => ?_)))
    simpa [v] using Submodule.sub_mem _ (h1 (.inr (q k))) (h1 (.inl (p k)))
  have h3 := finrank_span_finset_le_card (R := ℚ) (s.image v)
  rw [Set.finrank, h2, finrank_top] at h3
  have h4 := Finset.card_image_le (s := s) (f := v)
  have h5 : s.card + 1 = Fintype.card P + Fintype.card Q := by
    rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum]
  omega

variable {X K P Q : Type*} [TopologicalSpace X] {U V : Set X} {W : K → Set X}

/-- **Counting overlaps**: the parts `W k` of the overlap of `U` and `V` lie in the parts `p k` of
`U` and `q k` of `V`. -/
theorem card_lt_card_add_card_add_ncard [PathConnectedSpace X] {x₀ : X}
    {T : Set (FundamentalGroup X x₀)} (hTf : T.Finite) (hT : Subgroup.closure T = ⊤)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) [Finite K] [Nonempty K]
    (hW : ∀ k, IsOpen (W k)) (hne : ∀ k, (W k).Nonempty) (hd : Pairwise (Disjoint on W))
    (hUVW : U ∩ V ⊆ ⋃ k, W k) [Finite P] [Finite Q] {p : K → P} {q : K → Q}
    (hp : ∀ k l, p k = p l → ∀ x ∈ W k, ∀ y ∈ W l, JoinedIn U x y)
    (hq : ∀ k l, q k = q l → ∀ x ∈ W k, ∀ y ∈ W l, JoinedIn V x y) :
    Nat.card K < Nat.card P + Nat.card Q + T.ncard := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  -- the cocycle that counts the passages through the overlaps
  let φ : Bool → X → Multiplicative (K → ℚ) := fun b x =>
    .ofAdd (bif b then fun k => if x ∈ W k then 1 else 0 else 0)
  have hφ : ∀ k, ∀ x ∈ W k, φ true x = .ofAdd (Pi.single k 1) := fun k x hx => by
    refine congrArg Multiplicative.ofAdd (funext fun l => ?_)
    by_cases h : l = k
    · subst h
      simp [hx]
    · have h1 : x ∉ W l := fun hx' => disjoint_left.1 (hd h) hx' hx
      simp [h, h1]
  have hφ' : ∀ x ∈ U ∩ V, ∀ᶠ y in 𝓝 x, φ true y = φ true x := fun x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hUVW hx)
    filter_upwards [(hW k).mem_nhds hk] with y hy
    rw [hφ k y hy, hφ k x hk]
  obtain ⟨Ψ, hΨ, hΨi⟩ := exists_isCocycleOn_iUnion (U := fun b => cond b U V)
    (by rintro (_ | _) <;> assumption) φ (by
      rintro (_ | _) (_ | _) x hx
      · exact .of_forall fun y => by simp
      · filter_upwards [hφ' x hx.symm] with y hy
        rw [hy]
        rfl
      · filter_upwards [hφ' x hx] with y hy
        rw [hy]
        rfl
      · exact .of_forall fun y => by simp)
  have hall : ∀ x, x ∈ ⋃ b : Bool, cond b U V := fun x => by
    rcases hUV.ge (mem_univ x) with h | h
    exacts [mem_iUnion.2 ⟨true, h⟩, mem_iUnion.2 ⟨false, h⟩]
  have htr : ∀ {a b c : X} (r : Path a b) (s : Path b c), Ψ _ _ (r.trans s) = Ψ _ _ r * Ψ _ _ s :=
    fun r s => hΨ.1 r s (fun _ => hall _) fun _ => hall _
  obtain ⟨F, hF⟩ := exists_monoidHom_of_mul Ψ htr (fun r s h => hΨ.2 r s (fun _ => hall _)
    (fun _ => hall _) (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
      (h.map ⟨fun x => (⟨x, hall x⟩ : ↥(⋃ b : Bool, cond b U V)), by fun_prop⟩))) x₀
  -- it has a primitive up to its values on the generators
  let N : Submodule ℚ (K → ℚ) := .span ℚ ((fun g => (F g).toAdd) '' T)
  have hN : ∀ r : Path x₀ x₀, (Ψ _ _ r).toAdd ∈ N := fun r => by
    have h : ∀ g, (F g).toAdd ∈ N := fun g => by
      induction (hT.ge (Subgroup.mem_top g) : g ∈ Subgroup.closure T) using
        Subgroup.closure_induction with
      | mem g hg => exact Submodule.subset_span ⟨g, hg, rfl⟩
      | one => exact (map_one F).symm ▸ N.zero_mem
      | mul g h _ _ hg hh => exact (map_mul F g h).symm ▸ N.add_mem hg hh
      | inv g _ hg => exact (map_inv F g).symm ▸ N.neg_mem hg
    have h1 := h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))
    rw [hF] at h1
    exact N.neg_mem_iff.1 h1
  let c : ∀ x : X, (K → ℚ) ⧸ N := fun x =>
    N.mkQ (Ψ _ _ (PathConnectedSpace.somePath x₀ x)).toAdd
  have hc : ∀ {x y : X} (r : Path x y), N.mkQ (Ψ _ _ r).toAdd = c y - c x := fun {x y} r => by
    rw [eq_sub_iff_add_eq', ← map_add, ← toAdd_mul, ← htr]
    refine (Submodule.Quotient.eq N).2 ?_
    set s := PathConnectedSpace.somePath x₀ y
    have h := N.sub_mem (hN ((PathConnectedSpace.somePath x₀ x |>.trans r).trans s.symm))
      (hN (s.trans s.symm))
    rwa [htr _ s.symm, htr s, toAdd_mul, toAdd_mul, add_sub_add_right_eq_sub] at h
  -- the values of the primitive on the parts of the two sets
  choose w hw using hne
  let u : K → (K → ℚ) ⧸ N := fun k => N.mkQ (Pi.single k 1)
  have h1 : FactorsThrough (fun k => c (w k) - u k) p := fun k l h => by
    obtain ⟨r, hr⟩ := hp k l h _ (hw k) _ (hw l)
    have h2 := hc r
    rw [hΨi true r hr, hφ k _ (hw k), hφ l _ (hw l), toAdd_mul, toAdd_inv, map_add, map_neg] at h2
    change -u k + u l = c (w l) - c (w k) at h2
    change c (w k) - u k = c (w l) - u l
    linear_combination (norm := abel) h2
  have h2 : FactorsThrough (fun k => c (w k)) q := fun k l h => by
    obtain ⟨r, hr⟩ := hq k l h _ (hw k) _ (hw l)
    have h2 := hc r
    rw [show Ψ _ _ r = 1 from (hΨi false r hr).trans (inv_mul_cancel 1), toAdd_one, map_zero] at h2
    exact (sub_eq_zero.1 h2.symm).symm
  have h3 : Module.finrank ℚ ((K → ℚ) ⧸ N) < Fintype.card P + Fintype.card Q := by
    refine finrank_lt_card_add_card (p := p) (q := q) (g := extend p (fun k => c (w k) - u k) 0)
      (h := extend q (fun k => c (w k)) 0) ?_
    simp only [h1.extend_apply, h2.extend_apply, sub_sub_cancel]
    rw [show u = N.mkQ ∘ Pi.basisFun ℚ K from funext fun k => by simp [u], range_comp,
      ← Submodule.map_span, (Pi.basisFun ℚ K).span_eq, Submodule.map_top, Submodule.range_mkQ]
  have h4 : Module.finrank ℚ N ≤ T.ncard := by
    have h := finrank_span_finset_le_card (R := ℚ) (hTf.image fun g => (F g).toAdd).toFinset
    rw [Finite.coe_toFinset, ← ncard_eq_toFinset_card _ (hTf.image _)] at h
    exact h.trans (ncard_image_le hTf)
  have h5 := N.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at h5
  simp only [Nat.card_eq_fintype_card]
  omega

end VanKampen
