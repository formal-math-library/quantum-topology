import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LowerThom
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SequenceImages

/-!
# Products of differences for the strands of a web

Let all strands of a web be decomposed into lines. On a complex on the stack of the web, let there
be operators like the Chern classes of the lines. The product of the differences of the Chern
classes and these operators, for all pairs of lines in the same strand, determines the maps from the
complex to the constant sheaf: this follows if one line after the other is split off.

## Main definitions

* `FurtherNotions.WebsterWilliamson.smaller ρ s`: the smaller indices in the same strand.

## Main results

* `FurtherNotions.WebsterWilliamson.eq_zero_of_pairProduct_apply`: the products for maps to direct
  images.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_chain_comp`: the products for maps to the constant sheaf.
-/

open CategoryTheory DerivedCategory Limits Abelian WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open MvPolynomial (X)

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts ClosedOver

variable {N : ℕ} {W W' : Web N}

section Indices

variable (ρ : W.Edge → Fin N → ℕ)

/-- The smaller indices in the same strand, for an order of the indices. -/
def smaller (s : W.Edge × Fin N) : Finset (Fin N) :=
  {i | W.edge s.1 s.2 = W.edge s.1 i ∧ ρ s.1 i < ρ s.1 s.2}

variable {ρ} {x : W.Edge} {p : Fin N}

theorem smaller_splitOff (hp : ∀ i, W.edge x i = W.edge x p → ρ x i ≤ ρ x p) {s : W.Edge × Fin N}
    (hs : s ≠ (x, p)) : smaller (W := W.splitOff x p) ρ s = smaller ρ s := by
  obtain ⟨y, i⟩ := s
  refine Finset.filter_congr fun j _ ↦ and_congr_left fun hj ↦
    ⟨W.edge_eq_of_splitEdge x p, fun hij ↦ ?_⟩
  obtain rfl | hy := eq_or_ne y x
  · refine (W.splitEdge_self_eq_iff _ _).2 (.inr ⟨fun hi ↦ hs (Prod.ext rfl hi), ?_, hij⟩)
    rintro rfl
    exact hj.not_ge (hp i hij)
  · exact congr($(W.splitEdge_of_ne x p hy) i).trans
      (hij.trans congr($(W.splitEdge_of_ne x p hy) j).symm)

theorem smaller_splitOff_self : smaller (W := W.splitOff x p) ρ (x, p) = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun j _ hj ↦ ?_
  obtain rfl | h := (W.splitEdge_self_eq_iff _ _).1 hj.1
  exacts [hj.2.false, h.1 rfl]

/-- If some strand is no line, then there is a last index in some strand. -/
theorem exists_last [Finite W.Edge] (h : ¬∀ s, smaller ρ s = ∅) :
    ∃ x p, smaller ρ (x, p) ≠ ∅ ∧ ∀ i, W.edge x i = W.edge x p → ρ x i ≤ ρ x p := by
  have := Fintype.ofFinite W.Edge
  push Not at h
  obtain ⟨s, hs⟩ := h
  obtain ⟨⟨x, p⟩, hxp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun s ↦ smaller ρ s ≠ ∅)
    (fun s ↦ ρ s.1 s.2) ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.ne_empty⟩⟩
  refine ⟨x, p, (Finset.mem_filter.1 hxp).2, fun i hi ↦ ?_⟩
  by_contra! h
  refine h.not_ge (hmax (x, i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
  exact Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ p, hi, h⟩)

/-- There are fewer pairs in the same strand after the last index is split off. -/
theorem sum_card_splitOff_lt [Fintype W.Edge] (hp : ∀ i, W.edge x i = W.edge x p → ρ x i ≤ ρ x p)
    (hxp : smaller ρ (x, p) ≠ ∅) :
    ∑ s : W.Edge × Fin N, (smaller (W := W.splitOff x p) ρ s).card < ∑ s, (smaller ρ s).card := by
  have h₁ : (smaller (W := W.splitOff x p) ρ (x, p)).card = 0 :=
    Finset.card_eq_zero.2 smaller_splitOff_self
  refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨(x, p), Finset.mem_univ _, h₁.trans_lt ?_⟩
  · obtain rfl | hs := eq_or_ne s (x, p)
    exacts [h₁.trans_le (Nat.zero_le _), (congrArg Finset.card (smaller_splitOff hp hs)).le]
  · exact Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hxp)

variable (hρ : ∀ x i j, W.edge x i = W.edge x j → ρ x i = ρ x j → i = j)

include hρ

theorem card_strand_eq (hp : ∀ i, W.edge x i = W.edge x p → ρ x i ≤ ρ x p) :
    Fintype.card {i // W.edge x i = W.edge x p} = (smaller ρ (x, p)).card + 1 := by
  rw [Fintype.card_subtype, ← Finset.card_insert_of_notMem (a := p) (by simp [smaller])]
  congr 1
  ext i
  simp only [smaller, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  refine ⟨fun h ↦ (hp i h).eq_or_lt.imp (hρ x i p h) fun h' ↦ ⟨h.symm, h'⟩, ?_⟩
  rintro (rfl | h)
  exacts [rfl, h.1.symm]

/-- If every strand is a line, then the decompositions are an affine bundle. -/
theorem isAffineBundle_of_smaller_eq_empty {k : Type} [CommRing k] {f : W'.Hom W} (hf : f.IsFlag)
    (h : ∀ s, smaller ρ s = ∅) : (f.map k).IsAffineBundle Empty := by
  have hinj (x i j) (hij : W.edge x i = W.edge x j) : i = j := by
    refine hρ x i j hij (le_antisymm ?_ ?_) <;> by_contra! hlt
    · exact Finset.notMem_empty j (h (x, i) ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, hlt⟩)
    · exact Finset.notMem_empty i
        (h (x, j) ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hij.symm, hlt⟩)
  exact (f.isEquivalence_map_of_bijective k hf.bijective_vertex hf.bijective_edge hf.vertex_eq
    fun x i j h ↦ congrArg _ (hinj x i j h)).isAffineBundle

end Indices

theorem comp_comp_eq {k : Type} [CommRing k] {S T T₁ T' : QuotientStack k} {g : Map T₁ T}
    {θ : Map T' T₁} {φ : Map T' T} {ψ : Map T S} {ψ' : Map T' S} (hc : g.comp θ = φ)
    (h : ψ.comp φ = ψ') : (ψ.comp g).comp θ = ψ' := by
  subst hc h
  rfl

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [Fintype W.Edge] {ρ : W.Edge → Fin N → ℕ}
  (hρ : ∀ x i j, W.edge x i = W.edge x j → ρ x i = ρ x j → i = j) {f : W'.Hom W} (hf : f.IsFlag)
  (hφ : (f.map k).IsSmooth)

section Images

variable {S : QuotientStack k} {ψ : Map (W.stack k) S} (hψ : ψ.IsSmooth)
  {ψ' : Map (W'.stack k) S} (hψ' : ψ'.IsSmooth) (h : ψ.comp (f.map k) = ψ')
  {K : ℕ → Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
  {e : W.Edge × Fin N → ∀ n, K n ⟶ K (n + 1)}
  (he : ∀ s t n, e s n ≫ e t (n + 1) = e t n ≫ e s (n + 1))
  {Φ : MvPolynomial ((W.Edge × Fin N) ⊕ (W.Edge × Fin N)) ℤ →ₐ[ℤ]
    Module.End ℤ (∀ n b, K n ⟶ (whole @hψ').image F ℓ b)}
  (h₁ : ∀ s, Φ (X (.inl s)) = fromNext (e s))
  (h₂ : ∀ s, Φ (X (.inr s)) = mulNext K c (P := whole @hψ') (hf.coordinate s)) {n : ℕ}
  {v : ∀ n b, K n ⟶ (whole @hψ).image F ℓ b}

include hρ h₁ h₂ he

/-- The last line of a strand is split off. -/
theorem eq_zero_of_pairProduct_splitOff {x : W.Edge} {p : Fin N}
    (hp : ∀ i, W.edge x i = W.edge x p → ρ x i ≤ ρ x p) (hg : ((W.fromSplitOff x p).map k).IsSmooth)
    (hψ₁ : (ψ.comp ((W.fromSplitOff x p).map k)).IsSmooth)
    (hf₁ : ((Hom.toSplitOff x p hf).map k).IsSmooth)
    (h' : (ψ.comp ((W.fromSplitOff x p).map k)).comp ((Hom.toSplitOff x p hf).map k) = ψ')
    (ih : ∀ v, Φ (pairProduct (κ := W.Edge) (smaller (W := W.splitOff x p) ρ))
      (wholePull K @hf₁ @hψ₁ @hψ' h' v) n = 0 → v n = 0)
    (hv : Φ (pairProduct (smaller ρ)) (wholePull K @hφ @hψ @hψ' h v) n = 0) : v n = 0 :=
  eq_zero_of_step c (κ := W.Edge) (T' := W.stack k) (T₁ := (W.splitOff x p).stack k)
    (T := W'.stack k) (φ := f.map k) @hφ @hψ @hψ' h (g := (W.fromSplitOff x p).map k) @hg
    (θ := (Hom.toSplitOff x p hf).map k) @hf₁ rfl @hψ₁ rfl h' (B := smaller ρ)
    (B' := smaller (W := W.splitOff x p) ρ) (t := (x, p)) smaller_splitOff_self
    (fun _ hs ↦ smaller_splitOff hp hs) (χ := (W.isSplit_fromSplitOff x p).character) rfl
    (isExtBasis_of_card_eq c (W.isSplit_fromSplitOff x p) (card_strand_eq hρ hp) @hg) he h₁
    (h₂ (x, p)) ih hv

/-- The product of the differences for all pairs of lines determines the maps to a direct image
before the inverse image. -/
theorem eq_zero_of_pairProduct_apply [Finite W.Vertex]
    (hv : Φ (pairProduct (smaller ρ)) (wholePull K @hφ @hψ @hψ' h v) n = 0) : v n = 0 := by
  induction hm : ∑ s, (smaller ρ s).card using Nat.strong_induction_on generalizing W with
  | h m ih =>
    by_cases hW : ∀ s, smaller ρ s = ∅
    · rw [show pairProduct (smaller ρ) = 1 from Finset.prod_eq_one fun s _ ↦ by
        rw [hW, Finset.prod_empty], map_one] at hv
      exact eq_zero_of_wholePull @hφ @hψ @hψ' h (isAffineBundle_of_smaller_eq_empty hρ hf hW) hv
    · obtain ⟨x, p, hxp, hp⟩ := exists_last hW
      have hg : ((W.fromSplitOff x p).map k).IsSmooth := (W.isSplit_fromSplitOff x p).isSmooth
      have hψ₁ : (ψ.comp ((W.fromSplitOff x p).map k)).IsSmooth := Map.IsSmooth.comp @hψ @hg
      have hf₁ : ((Hom.toSplitOff x p hf).map k).IsSmooth := (hf.splitOff x p).isSmooth
      have h' : (ψ.comp ((W.fromSplitOff x p).map k)).comp ((Hom.toSplitOff x p hf).map k) = ψ' :=
        comp_comp_eq (Hom.map_comp (k := k) _ _) h
      refine eq_zero_of_pairProduct_splitOff c hρ hf @hφ @hψ @hψ' h he h₁ h₂ hp @hg @hψ₁ @hf₁ h'
        (fun v hv ↦ ?_) hv
      exact ih _ ((sum_card_splitOff_lt hp hxp).trans_eq hm) (W := W.splitOff x p)
        (fun y i j hij ↦ hρ y i j (W.edge_eq_of_splitEdge x p hij)) (hf.splitOff x p) @hf₁ @hψ₁ h' he
        h₁ h₂ hv rfl

end Images

omit [Fintype k] [Fintype W.Edge] in
theorem isAffineBundle_id (S : QuotientStack k) : (Map.id S).IsAffineBundle Empty :=
  (Map.IsEquivalence.of_bijective (fun _ _ _ ↦ Function.bijective_id)
    fun _ _ _ ↦ Function.bijective_id).isAffineBundle

/-- The product over the entries below the diagonal. -/
theorem prod_lowerEntry {M : Type*} [CommMonoid M] (g : W.Edge × Fin N → Fin N → M) {r : ℕ}
    (σ : Fin r ≃ LowerEntry ρ) : ∏ i, g ((σ i).1.1, (σ i).1.2.1) (σ i).1.2.2 =
      ∏ s, ∏ i ∈ smaller ρ s, g s i := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun i _ ↦ ⟨((σ i).1.1, (σ i).1.2.1), (σ i).1.2.2⟩) (fun i _ ↦ ?_)
    (fun i _ j _ h ↦ ?_) (fun q hq ↦ ?_) fun _ _ ↦ rfl
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, (σ i).2⟩⟩
  · have h' := Sigma.mk.inj_iff.1 h
    have h₁ := Prod.mk.inj h'.1
    exact σ.injective (Subtype.ext (Prod.ext h₁.1 (Prod.ext h₁.2 (eq_of_heq h'.2))))
  · have h' := (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).2
    exact ⟨σ.symm ⟨(q.1.1, q.1.2, q.2), h'⟩, Finset.mem_univ _, by simp⟩

include hρ in
omit [Fintype W.Edge] in
/-- On a complex on the stack of a web, let there be operators `e`, and on its inverse image for the
decompositions into lines, let there be operators `a`, which agree with the Chern classes of the
lines for the maps `x` to the constant sheaf. The product of the differences of these operators for
all pairs of lines in the same strand determines `x`. -/
theorem eq_zero_of_chain_comp [Finite W.Vertex] [Finite W.Edge]
    (hφ : (W.fromFlags.map k).IsSmooth)
    {K : ℕ → Plus (Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))}
    {e : W.Edge × Fin N → ∀ n, K n ⟶ K (n + 1)}
    (he : ∀ s t n, e s n ≫ e t (n + 1) = e t n ≫ e s (n + 1))
    {a : W.Edge × Fin N → ∀ n, (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus.obj (K n) ⟶
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (K (n + 1))}
    (ha : ∀ s t n, a s n ≫ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e t (n + 1)) =
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e t n) ≫ a s (n + 1)) {b : ℕ → ℤ}
    (hb : ∀ n, b n + 1 = b (n + 1)) {x : ∀ n, K n ⟶ constantTwist F ℓ (W.stack k) (b n)}
    (hx : ∀ s n, a s n ≫ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (x (n + 1)) ≫
        (twistIso (constantIso F hφ ℓ) (b (n + 1))).hom =
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (x n) ≫ (twistIso (constantIso F hφ ℓ) (b n)).hom ≫
        chernMap c (flagCharacter k W s.1 s.2) (hb n)) {r : ℕ} (σ : Fin r ≃ LowerEntry ρ)
    (h : chain (fun i n ↦ a ((σ i).1.1, (σ i).1.2.1) n -
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e ((σ i).1.1, (σ i).1.2.2) n)) ≫
        (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (x r) = 0) : x 0 = 0 := by
  have := Fintype.ofFinite W.Edge
  let G := (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus
  let x' (n : ℕ) : ∀ b', K n ⟶ constantTwist F ℓ (W.stack k) b' := Pi.single (b n) (x n)
  have hx' (s n) (b₁ b₂ : ℤ) (h : b₁ + 1 = b₂) : a s n ≫ G.map (x' (n + 1) b₂) ≫
      (twistIso (constantIso F hφ ℓ) b₂).hom = (G.map (x' n b₁) ≫
        (twistIso (constantIso F hφ ℓ) b₁).hom) ≫ chernMap c (W.isFlag_fromFlags.coordinate s) h := by
    obtain h' | h' := eq_or_ne b₁ (b n)
    · subst h'
      obtain rfl : b (n + 1) = b₂ := (hb n).symm.trans h
      dsimp only [x']
      rw [Pi.single_eq_same, Pi.single_eq_same, Category.assoc]
      exact hx s n
    · have h'' : b₂ ≠ b (n + 1) := fun h'' ↦
        h' (add_right_cancel (h.trans (h''.trans (hb n).symm)))
      dsimp only [x']
      rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h'', Functor.map_zero, Functor.map_zero,
        zero_comp, zero_comp, zero_comp, comp_zero]
  have hS : (Map.id (W.stack k)).IsSmooth := Map.isSmooth_id
  obtain ⟨Φ, h₁, h₂⟩ := exists_polynomialAction (P := whole @hφ) c he W.isFlag_fromFlags.coordinate
  have h₃ := eq_zero_of_chain_comp_map c (P := whole @hφ) (Q := whole @hS) (f := wholeHom @hφ
    (Q := whole @hS) (fun _ _ _ _ h ↦ h) @hφ rfl) (isWhole_whole @hφ) (isWhole_whole @hS)
    (isAffineBundle_id (W.stack k)) (T := W.flags.stack k) rfl (φ := W.fromFlags.map k) @hφ .rfl
    (η := W.isFlag_fromFlags.coordinate) (η' := W.isFlag_fromFlags.coordinate) .rfl h₁ h₂
    (p := fun i ↦ (((σ i).1.1, (σ i).1.2.1), ((σ i).1.1, (σ i).1.2.2))) (fun v hv ↦ ?_) ha hx'
    fun b' ↦ ?_
  · have h₄ : x' 0 (b 0) = x 0 := Pi.single_eq_same ..
    exact h₄.symm.trans (congrFun h₃ (b 0))
  · have h₄ := prod_lowerEntry (fun s i ↦ (X (.inr s) : MvPolynomial ((W.Edge × Fin N) ⊕
      (W.Edge × Fin N)) ℤ) - X (.inl (s.1, i))) σ
    rw [h₄] at hv
    exact eq_zero_of_pairProduct_apply c hρ W.isFlag_fromFlags @hφ @hS @hφ rfl he h₁ h₂ hv
  · obtain rfl | h' := eq_or_ne b' (b r)
    · have h₄ : x' r (b r) = x r := Pi.single_eq_same ..
      rw [h₄]
      exact h
    · have h₄ : x' r b' = 0 := Pi.single_eq_of_ne h' _
      rw [h₄, Functor.map_zero, comp_zero]

end FurtherNotions.WebsterWilliamson
