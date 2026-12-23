/-
The indices of four Fredholm operators which consist of the same pieces.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Exchange of pieces

Let two operators `D₁`, `D₂` be cut along a hypersurface and their pieces be pasted crosswise to two
operators `D₃`, `D₄`.  Then the sum of the indices does not change: with cut-off functions
`φ² + ψ² = 1` the map `(f, g) ↦ (φ f + ψ g, - ψ f + φ g)` is an isomorphism, and it commutes with
the operators up to terms of order zero near the hypersurface.  This file has the part about
operators between Banach spaces.

## Main definitions

* `FurtherProofs.InstantonKnot.Exchange X₁ X₂ X₃ X₄`: the eight maps which carry the pieces over,
  with their relations.
* `FurtherProofs.InstantonKnot.ArePieces`: the relations of an exchange whose second space is a
  product; `FurtherProofs.InstantonKnot.ArePieces.exchange` is the exchange.

## Main results

* `FurtherProofs.InstantonKnot.Exchange.index_add_index`: the sums of the indices are equal.
-/

open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Four spaces of sections over four manifolds which consist of two outer and two inner pieces.
The maps `outer` carry a section, multiplied by a cut-off function, over along an outer piece, and
the maps `inner` along an inner piece; the first and the third space have an outer piece in common,
the first and the fourth an inner piece. -/
structure Exchange (𝕜 X₁ X₂ X₃ X₄ : Type*) [RCLike 𝕜] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂] [NormedAddCommGroup X₃] [NormedSpace 𝕜 X₃]
    [NormedAddCommGroup X₄] [NormedSpace 𝕜 X₄] where
  /-- From the first to the third space along an outer piece. -/
  outer₁₃ : X₁ →L[𝕜] X₃
  /-- From the third to the first space along an outer piece. -/
  outer₃₁ : X₃ →L[𝕜] X₁
  /-- From the second to the fourth space along an outer piece. -/
  outer₂₄ : X₂ →L[𝕜] X₄
  /-- From the fourth to the second space along an outer piece. -/
  outer₄₂ : X₄ →L[𝕜] X₂
  /-- From the first to the fourth space along an inner piece. -/
  inner₁₄ : X₁ →L[𝕜] X₄
  /-- From the fourth to the first space along an inner piece. -/
  inner₄₁ : X₄ →L[𝕜] X₁
  /-- From the second to the third space along an inner piece. -/
  inner₂₃ : X₂ →L[𝕜] X₃
  /-- From the third to the second space along an inner piece. -/
  inner₃₂ : X₃ →L[𝕜] X₂
  add₁ (x : X₁) : outer₃₁ (outer₁₃ x) + inner₄₁ (inner₁₄ x) = x
  add₂ (x : X₂) : outer₄₂ (outer₂₄ x) + inner₃₂ (inner₂₃ x) = x
  add₃ (x : X₃) : outer₁₃ (outer₃₁ x) + inner₂₃ (inner₃₂ x) = x
  add₄ (x : X₄) : outer₂₄ (outer₄₂ x) + inner₁₄ (inner₄₁ x) = x
  comm₁₂ (x : X₁) : inner₃₂ (outer₁₃ x) = outer₄₂ (inner₁₄ x)
  comm₂₁ (x : X₂) : outer₃₁ (inner₂₃ x) = inner₄₁ (outer₂₄ x)
  comm₃₄ (x : X₃) : inner₁₄ (outer₃₁ x) = outer₂₄ (inner₃₂ x)
  comm₄₃ (x : X₄) : outer₁₃ (inner₄₁ x) = inner₂₃ (outer₄₂ x)

namespace Exchange

variable {𝕜 X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
  [NormedAddCommGroup X₃] [NormedSpace 𝕜 X₃] [NormedAddCommGroup X₄] [NormedSpace 𝕜 X₄]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
  [NormedAddCommGroup Y₃] [NormedSpace 𝕜 Y₃] [NormedAddCommGroup Y₄] [NormedSpace 𝕜 Y₄]

/-- The isomorphism `(f, g) ↦ (φ f + ψ g, - ψ f + φ g)`. -/
def equiv (S : Exchange 𝕜 X₁ X₂ X₃ X₄) : (X₁ × X₂) ≃L[𝕜] X₃ × X₄ :=
  .equivOfInverse
    ((S.outer₁₃.coprod S.inner₂₃).prod ((-S.inner₁₄).coprod S.outer₂₄))
    ((S.outer₃₁.coprod (-S.inner₄₁)).prod (S.inner₃₂.coprod S.outer₄₂))
    (fun x => Prod.ext
      (show S.outer₃₁ (S.outer₁₃ x.1 + S.inner₂₃ x.2) +
          -S.inner₄₁ (-S.inner₁₄ x.1 + S.outer₂₄ x.2) = x.1 by
        refine Eq.trans ?_ (S.add₁ x.1); rw [map_add, map_add, map_neg, S.comm₂₁]; abel)
      (show S.inner₃₂ (S.outer₁₃ x.1 + S.inner₂₃ x.2) +
          S.outer₄₂ (-S.inner₁₄ x.1 + S.outer₂₄ x.2) = x.2 by
        refine Eq.trans ?_ (S.add₂ x.2); rw [map_add, map_add, map_neg, S.comm₁₂]; abel))
    fun x => Prod.ext
      (show S.outer₁₃ (S.outer₃₁ x.1 + -S.inner₄₁ x.2) +
          S.inner₂₃ (S.inner₃₂ x.1 + S.outer₄₂ x.2) = x.1 by
        refine Eq.trans ?_ (S.add₃ x.1); rw [map_add, map_add, map_neg, S.comm₄₃]; abel)
      (show -S.inner₁₄ (S.outer₃₁ x.1 + -S.inner₄₁ x.2) +
          S.outer₂₄ (S.inner₃₂ x.1 + S.outer₄₂ x.2) = x.2 by
        refine Eq.trans ?_ (S.add₄ x.2); rw [map_add, map_add, map_neg, S.comm₃₄]; abel)

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₄]
  [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₄]

/-- **Cutting and pasting.**  If four Fredholm operators commute with the maps of an exchange up to
compact operators, then the sums of their indices are equal. -/
theorem index_add_index (S : Exchange 𝕜 X₁ X₂ X₃ X₄) (T : Exchange 𝕜 Y₁ Y₂ Y₃ Y₄)
    {D₁ : X₁ →L[𝕜] Y₁} {D₂ : X₂ →L[𝕜] Y₂} {D₃ : X₃ →L[𝕜] Y₃} {D₄ : X₄ →L[𝕜] Y₄}
    (h₁ : IsFredholm D₁) (h₂ : IsFredholm D₂) (h₃ : IsFredholm D₃) (h₄ : IsFredholm D₄)
    (h₁₃ : IsCompactOperator (D₃ ∘L S.outer₁₃ - T.outer₁₃ ∘L D₁))
    (h₁₄ : IsCompactOperator (D₄ ∘L S.inner₁₄ - T.inner₁₄ ∘L D₁))
    (h₂₃ : IsCompactOperator (D₃ ∘L S.inner₂₃ - T.inner₂₃ ∘L D₂))
    (h₂₄ : IsCompactOperator (D₄ ∘L S.outer₂₄ - T.outer₂₄ ∘L D₂)) :
    D₁.toLinearMap.index + D₂.toLinearMap.index = D₃.toLinearMap.index + D₄.toLinearMap.index := by
  obtain ⟨h, hi⟩ := FloerAnalysis.isFredholm_prodMap h₁ h₂
  rw [← hi, ← (FloerAnalysis.isFredholm_prodMap h₃ h₄).2]
  refine (FloerAnalysis.isFredholm_index_eq_of_intertwine h S.equiv T.equiv ?_).2.symm
  have hK := (((h₁₃.comp_clm (.fst 𝕜 X₁ X₂)).add (h₂₃.comp_clm (.snd 𝕜 X₁ X₂))).clm_comp
    (.inl 𝕜 Y₃ Y₄)).add (((h₂₄.comp_clm (.snd 𝕜 X₁ X₂)).sub
      (h₁₄.comp_clm (.fst 𝕜 X₁ X₂))).clm_comp (.inr 𝕜 Y₃ Y₄))
  refine (congrArg IsCompactOperator (funext fun x => Prod.ext ?_ ?_)).mp hK
  · change D₃ (S.outer₁₃ x.1) - T.outer₁₃ (D₁ x.1) +
      (D₃ (S.inner₂₃ x.2) - T.inner₂₃ (D₂ x.2)) + 0 =
        D₃ (S.outer₁₃ x.1 + S.inner₂₃ x.2) - (T.outer₁₃ (D₁ x.1) + T.inner₂₃ (D₂ x.2))
    rw [map_add]
    abel
  · change 0 + (D₄ (S.outer₂₄ x.2) - T.outer₂₄ (D₂ x.2) -
      (D₄ (S.inner₁₄ x.1) - T.inner₁₄ (D₁ x.1))) =
        D₄ (-S.inner₁₄ x.1 + S.outer₂₄ x.2) - (-T.inner₁₄ (D₁ x.1) + T.outer₂₄ (D₂ x.2))
    rw [map_add, map_neg]
    abel

end Exchange

section Pieces

variable {K X₁ X₃ X₄ Y₁ Y₃ Y₄ : Type*} {X₂ Y₂ : K → Type*} [NormedAddCommGroup X₁]
  [NormedSpace ℝ X₁] [∀ k, NormedAddCommGroup (X₂ k)] [∀ k, NormedSpace ℝ (X₂ k)]
  [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₄] [NormedSpace ℝ X₄]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [∀ k, NormedAddCommGroup (Y₂ k)]
  [∀ k, NormedSpace ℝ (Y₂ k)] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₄]
  [NormedSpace ℝ Y₄]

/-- The relations of an exchange whose second space is a product of spaces, one for each of the
inner pieces or ends: `a`, `a'` and `c`, `c'` are the outer maps, `b`, `b'` and `d`, `d'` the inner
ones. -/
structure ArePieces [Fintype K] (a : X₁ →L[ℝ] X₃) (a' : X₃ →L[ℝ] X₁) (b : X₁ →L[ℝ] X₄)
    (b' : X₄ →L[ℝ] X₁) (c : ∀ k, X₂ k →L[ℝ] X₄) (c' : ∀ k, X₄ →L[ℝ] X₂ k)
    (d : ∀ k, X₂ k →L[ℝ] X₃) (d' : ∀ k, X₃ →L[ℝ] X₂ k) : Prop where
  add₁ (x : X₁) : a' (a x) + b' (b x) = x
  add₂ (k : K) (x : ∀ k, X₂ k) : c' k (∑ l, c l (x l)) + d' k (∑ l, d l (x l)) = x k
  add₃ (x : X₃) : a (a' x) + ∑ k, d k (d' k x) = x
  add₄ (x : X₄) : b (b' x) + ∑ k, c k (c' k x) = x
  comm₁₂ (k : K) (x : X₁) : d' k (a x) = c' k (b x)
  comm₂₁ (k : K) (x : X₂ k) : a' (d k x) = b' (c k x)
  comm₃₄ (x : X₃) : b (a' x) = ∑ k, c k (d' k x)
  comm₄₃ (x : X₄) : a (b' x) = ∑ k, d k (c' k x)

namespace ArePieces

variable [Fintype K] {a : X₁ →L[ℝ] X₃} {a' : X₃ →L[ℝ] X₁} {b : X₁ →L[ℝ] X₄} {b' : X₄ →L[ℝ] X₁}
  {c : ∀ k, X₂ k →L[ℝ] X₄} {c' : ∀ k, X₄ →L[ℝ] X₂ k} {d : ∀ k, X₂ k →L[ℝ] X₃}
  {d' : ∀ k, X₃ →L[ℝ] X₂ k}

/-- The exchange with these maps. -/
def exchange (h : ArePieces a a' b b' c c' d d') :
    Exchange ℝ X₁ (∀ k, X₂ k) X₃ X₄ where
  outer₁₃ := a
  outer₃₁ := a'
  outer₂₄ := ∑ k, c k ∘L .proj k
  outer₄₂ := .pi c'
  inner₁₄ := b
  inner₄₁ := b'
  inner₂₃ := ∑ k, d k ∘L .proj k
  inner₃₂ := .pi d'
  add₁ := h.add₁
  add₂ x := funext fun k => by simpa using h.add₂ k x
  add₃ x := by simpa using h.add₃ x
  add₄ x := by simpa using (add_comm _ _).trans (h.add₄ x)
  comm₁₂ x := funext fun k => h.comm₁₂ k x
  comm₂₁ x := by simpa using Finset.sum_congr rfl fun k _ => h.comm₂₁ k (x k)
  comm₃₄ x := by simpa using h.comm₃₄ x
  comm₄₃ x := by simpa using h.comm₄₃ x

/-- The relations hold in four spaces if they hold in spaces which contain them. -/
theorem of_injective {A : Y₁ →L[ℝ] Y₃} {A' : Y₃ →L[ℝ] Y₁} {B : Y₁ →L[ℝ] Y₄}
    {B' : Y₄ →L[ℝ] Y₁} {C : ∀ k, Y₂ k →L[ℝ] Y₄} {C' : ∀ k, Y₄ →L[ℝ] Y₂ k}
    {D : ∀ k, Y₂ k →L[ℝ] Y₃} {D' : ∀ k, Y₃ →L[ℝ] Y₂ k} (h : ArePieces A A' B B' C C' D D')
    {j₁ : X₁ →L[ℝ] Y₁} {j₂ : ∀ k, X₂ k →L[ℝ] Y₂ k} {j₃ : X₃ →L[ℝ] Y₃} {j₄ : X₄ →L[ℝ] Y₄}
    (h₁ : Function.Injective j₁) (h₂ : ∀ k, Function.Injective (j₂ k))
    (h₃ : Function.Injective j₃) (h₄ : Function.Injective j₄)
    (ha : ∀ x, j₃ (a x) = A (j₁ x)) (ha' : ∀ x, j₁ (a' x) = A' (j₃ x))
    (hb : ∀ x, j₄ (b x) = B (j₁ x)) (hb' : ∀ x, j₁ (b' x) = B' (j₄ x))
    (hc : ∀ k x, j₄ (c k x) = C k (j₂ k x)) (hc' : ∀ k x, j₂ k (c' k x) = C' k (j₄ x))
    (hd : ∀ k x, j₃ (d k x) = D k (j₂ k x)) (hd' : ∀ k x, j₂ k (d' k x) = D' k (j₃ x)) :
    ArePieces a a' b b' c c' d d' where
  add₁ x := h₁ (by simpa [ha, ha', hb, hb'] using h.add₁ (j₁ x))
  add₂ k x := h₂ k (by simpa [hc, hc', hd, hd'] using h.add₂ k fun l => j₂ l (x l))
  add₃ x := h₃ (by simpa [ha, ha', hd, hd'] using h.add₃ (j₃ x))
  add₄ x := h₄ (by simpa [hb, hb', hc, hc'] using h.add₄ (j₄ x))
  comm₁₂ k x := h₂ k (by simpa [ha, hb, hc', hd'] using h.comm₁₂ k (j₁ x))
  comm₂₁ k x := h₁ (by simpa [ha', hb', hc, hd] using h.comm₂₁ k (j₂ k x))
  comm₃₄ x := h₄ (by simpa [ha', hb, hc, hd'] using h.comm₃₄ (j₃ x))
  comm₄₃ x := h₃ (by simpa [ha, hb', hc', hd] using h.comm₄₃ (j₄ x))

end ArePieces

end Pieces

end FurtherProofs.InstantonKnot
