import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.CellClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.ClosedCuts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.RaiseOverlaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ClosedImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.EntryCoordinates

/-!
# The map of a positive letter from classes on closed substacks

Let a strand move across a vertex of a web, and let other strands of the vertex be eliminated. Then
the map of a positive letter is a direct image for the column of the strand after the elimination.
On the closed substack where some rows of the eliminated columns vanish, these rows of the column
are entries of the original matrix. So a product with the Thom class of these entries determines the
map.

## Main results

* `WebsterWilliamson.Web.Move.raise_sumClass_eq`: the map of a positive letter.
-/

open CategoryTheory MvPolynomial FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson
open StatementNotions.EtaleCohomology
open scoped DirectSum

noncomputable section

universe w

/-- A set of numbers that consists of a sequence and another set. -/
theorem WebsterWilliamson.exists_bijective_sumElim {N r : ℕ} {J S : Finset (Fin N)}
    {ρ : Fin r → Fin N} (hρ : Function.Injective ρ) (h : ∀ i, i ∈ J ↔ (∃ t, ρ t = i) ∨ i ∈ S)
    (hS : ∀ t, ρ t ∉ S) : ∃ (σ : Fin r → Fin J.card) (τ : Fin S.card → Fin J.card),
      (∀ t, J.orderEmbOfFin rfl (σ t) = ρ t) ∧
      (∀ t, J.orderEmbOfFin rfl (τ t) = S.orderEmbOfFin rfl t) ∧
        Function.Bijective (Sum.elim σ τ) := by
  have hJ {i : Fin N} (hi : i ∈ J) : ∃ t, J.orderEmbOfFin rfl t = i :=
    (J.range_orderEmbOfFin rfl).ge hi
  choose σ hσ using fun t ↦ hJ ((h (ρ t)).2 (.inl ⟨t, rfl⟩))
  choose τ hτ using fun t ↦ hJ ((h (S.orderEmbOfFin rfl t)).2 (.inr (S.orderEmbOfFin_mem rfl t)))
  refine ⟨σ, τ, hσ, hτ, Sum.elim_injective.2 ⟨fun t t' ht ↦ hρ (by rw [← hσ, ht, hσ]),
    fun t t' ht ↦ (S.orderEmbOfFin rfl).injective (by rw [← hτ, ht, hτ]), fun t t' ht ↦ hS t ?_⟩,
      fun j ↦ ?_⟩
  · rw [← hσ, ht, hτ]
    exact S.orderEmbOfFin_mem rfl t'
  · obtain ⟨t, ht⟩ | hj := (h _).1 (J.orderEmbOfFin_mem rfl j)
    · exact ⟨.inl t, (J.orderEmbOfFin rfl).injective ((hσ t).trans ht)⟩
    · obtain ⟨t, ht⟩ := (S.range_orderEmbOfFin rfl).ge hj
      exact ⟨.inr t, (J.orderEmbOfFin rfl).injective ((hτ t).trans ht)⟩

namespace WebsterWilliamson.Web.Move

open QuotientStack Charts

variable {N : ℕ} {V W W' : Web N} (m : W.Move W') {D : V.Vertex → Set (Fin N)}
  {h : V.flags.IsCut D} {g : h.web.Hom W} [Fintype V.Vertex] {k : Type} [Field k]
  {E : V.Vertex → Set (Fin N × Fin N)} (hE : V.flags.IsBlockUnion E) {R : V.Vertex → Set (Fin N)}
  (hR : ∀ a, Disjoint (R a) (D a)) (hER : ∀ a i j, (i, j) ∈ E a ↔ i ∈ R a ∧ j ∈ D a)

section Coordinates

variable {J : Finset (Fin N)} (hJ : J = (m.cutPivot g).rows) {r : ℕ} {σ : Fin r → Fin J.card}
  (he : IsEntryFamily (V := V.flags) fun t ↦
    ((m.cutPivot g).vertex, J.orderEmbOfFin rfl (σ t), m.index))

/-- The characters of some entries in the column of the index that is moved. -/
theorem pullback_weight_cutCoordinates (t : Fin r) :
    ((m.cutCoordinates g k hJ).weight (σ t)).pullback (.id (V.flags.edges.stack k)) =
      he.weight k t :=
  rfl

include hR hER

/-- On the closed substack, the column of the index that is moved is smooth. -/
theorem isSmooth_cutCoordinates_comp_inclusion (hσ : Function.Injective σ) :
    (((lineSum.restrict (m.cutCoordinates g k hJ).weight σ).comp
      (m.cutCoordinates g k hJ).map).comp (h.equations hE k).inclusion).IsSmooth :=
  ((lineSum.isAffineBundle_restrict_of_injective _ hσ).isSmooth.comp
    (Pivot.isSmooth_column (p := m.cutPivot g) (m.injective_edge_cutPivot g) k hJ.le)).comp
      (h.isSmooth_elimination_comp_inclusion hE k hR hER)

/-- On the closed substack, the elimination does not change some entries in the column of the index
that is moved. -/
theorem cutCoordinates_comp_inclusion (hq : m.index ∉ D (m.cutPivot g).vertex)
    (hσ : ∀ t, J.orderEmbOfFin rfl (σ t) ∈ R (m.cutPivot g).vertex) :
    ((lineSum.map (.id (V.flags.edges.stack k)) (m.pullback_weight_cutCoordinates hJ he)).comp
        ((he.map k).comp (h.entry k).openPart.inclusion)).comp (h.equations hE k).inclusion =
      ((lineSum.restrict (m.cutCoordinates g k hJ).weight σ).comp
        (m.cutCoordinates g k hJ).map).comp (h.equations hE k).inclusion := by
  refine Map.ext (fun _ _ _ _ ↦ rfl) fun A _ _ x ↦ Prod.ext (funext nofun) (funext fun t ↦ ?_)
  refine (h.points_elimination_apply k x.1 ((hR _).notMem_of_mem_left (hσ t)) hq fun l hl ↦ ?_).symm
  exact Ideal.span_eq_bot.1 x.2 _ ⟨(m.cutPivot g).vertex, (_, l), (hER _ _ _).2 ⟨hσ t, hl⟩, rfl⟩

end Coordinates

variable (hg : g.IsFlag) [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {s b : ℤ} {ε : ℕ} (hε : ε ≤ 1) (hs : s + ε = 2 * b)
  [Finite W.Vertex] [Finite W.Edge]

include hg hR hER in
/-- **The map of a positive letter from classes on a closed substack.** Let a class of the web after
the move agree with a class `x` on a closed substack. If the product of `x` with the Thom class of
some entries is a combination of powers of the Chern class of the index that is moved, then the map
of the letter gives the last coefficient, up to a sign. -/
theorem raise_sumClass_eq {S : Finset (Fin N)}
    (hS : ∀ i, i ∈ S ↔ i ≠ m.index ∧ W.edge m.leftEdge i = W.edge m.leftEdge m.index)
    {r : ℕ} {ρ : Fin r → Fin N} {U : OpenPart (V.flags.stack k)}
    (he : IsEntryFamily (V := V.flags) fun t ↦ ((m.cutPivot g).vertex, ρ t, m.index))
    (hρ : ∀ i, i ∈ m.flagPivot.rows ↔ (∃ t, ρ t = i) ∨ i ∈ S) (hρS : ∀ t, ρ t ∉ S)
    (hρR : ∀ t, ρ t ∈ R (m.cutPivot g).vertex) (hq : m.index ∉ D (m.cutPivot g).vertex)
    (hU : ∀ (L : Type) [Field L] [Algebra k L] (x : (V.flags.stack k).Points L),
      (∀ t, (V.flags.points L x (m.cutPivot g).vertex).1.1 (ρ t) m.index = 0) → x ∈ U.1 L)
    {V' E₁ : OpenPart (h.cell k)}
    (hV' : ((he.coordinates k hU).comp (h.entry k).openPart.isSmooth_inclusion).IsOff V')
    (hE₁ : IsUnion E₁ (h.equations hE k).openPart V')
    (hs' : ((g.map k).comp (h.elimination k)).IsSmooth) {a a' : ℤ} (ha : a + r = a')
    {n : ℕ} (hn : m.leftWeb.strandSize m.rightEdge m.index = n) {d : Fin n → ℤ}
    (hd : ∀ i, d i + (i : ℕ) = a')
    {x : regularShift F ℓ (h.cell k) s ⟶
      (Charts.closedPart F ℤ_[ℓ] E₁ false).obj (constantTwist F ℓ (h.cell k) a)}
    {y : regularShift F ℓ (W'.stack k) s ⟶ constantTwist F ℓ (W'.stack k) a}
    (hxy : classPull (m.overlap g k).isSmooth_inclusion
      (mapClosed (U := openPreimage (m.overlap g k).inclusion E₁) (m.overlap g k).isSmooth_inclusion
        (respectsClosed_openPreimage _ _)
          (twistIso (constantIso F (m.overlap g k).isSmooth_inclusion ℓ) a).hom) x =
      classPull (m.isSmooth_toTarget_comp_fromOverlap hg)
        (twistIso (constantIso F (m.isSmooth_toTarget_comp_fromOverlap hg) ℓ) a).hom y ≫
          (toClosed F ℤ_[ℓ] (openPreimage (m.overlap g k).inclusion E₁)).app
            (constantTwist F ℓ (Weil.openSubstack (m.overlap g k)) a))
    {z : ∀ i, regularShift F ℓ (W.stack k) s ⟶ constantTwist F ℓ (W.stack k) (d i)}
    (hz : x ≫ hE₁.closedPair F ℤ_[ℓ] _ ≫
      (Charts.closedPart F ℤ_[ℓ] (h.equations hE k).openPart false).map (thomMap c
        ((he.coordinates k hU).comp (h.entry k).openPart.isSmooth_inclusion) hV'.mem_iff ha) =
        (∑ i, classPull hs' (twistIso (constantIso F hs' ℓ) (d i)).hom (z i) ≫
          chernPow c (m.cutCharacter g k none) i (hd i)) ≫
            (toClosed F ℤ_[ℓ] (h.equations hE k).openPart).app (constantTwist F ℓ (h.cell k) a'))
    (i : Fin n) (hi : (i : ℕ) + 1 = n) :
    m.raise (c.coordinateImage b hε).pivotImage (sumClass hs a y) =
      (-1 : ℤ_[ℓ]) ^ S.card • sumClass hs (d i) (z i) := by
  subst hn
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := exists_bijective_sumElim
    (fun t t' ht ↦ he.injective (congrArg (fun i ↦ ((m.cutPivot g).vertex, i, m.index)) ht)) hρ hρS
  obtain rfl : (fun t ↦ m.flagPivot.rows.orderEmbOfFin rfl (σ t)) = ρ := funext hσ
  have hU' (A : Type) [CommRing A] [Algebra k A] (q) (hq : q ∈ (h.equations hE k).openPart.1 A) :
      q.1 ∈ (nonzeroPart (isBlockUnion_flags (W := V)
        fun a ↦ {p | p.1 ∉ D a ∧ p.2 ∈ D a}) k).1 A := by
    refine top_le_iff.1 (Eq.trans_le (Eq.symm hq) (Ideal.span_mono ?_))
    rintro _ ⟨a, p, hp, rfl⟩
    exact ⟨a, p, ((hER _ _ _).1 hp).imp_left fun h ↦ (hR a).notMem_of_mem_left h, rfl⟩
  obtain rfl : i = ⟨_, Nat.sub_lt (m.leftWeb.strandSize_pos m.rightEdge m.index) one_pos⟩ :=
    Fin.ext (by simp [← hi])
  have key := gysinSum_sub_comp_eulerMap_mem_vanishing c hε hs ha (a₂ := a' + S.card) rfl
    (D := m.cutCoordinates g k (m.rows_flagPivot hg))
    (D' := (he.coordinates k hU).comp (h.entry k).openPart.isSmooth_inclusion)
    (β := .id (V.flags.edges.stack k)) (Map.isSmooth_id : (Map.id (V.flags.edges.stack k)).IsSmooth)
    (m.pullback_weight_cutCoordinates (m.rows_flagPivot hg) he)
    (m.isSmooth_cutCoordinates_comp_inclusion hE hR hER (m.rows_flagPivot hg)
      (Sum.elim_injective.1 hστ.1).1)
    (m.cutCoordinates_comp_inclusion hE hR hER (m.rows_flagPivot hg) he hq hρR) hV' hστ hE₁ hxy hz
  rw [← pullSum_sumClass hs (m.isSmooth_toTarget_comp_fromOverlap hg) y] at key
  refine m.raise_eq_of_mem_vanishing hg c hε (isBlockUnion_flags _) hU' hS hs'
    (z := fun i ↦ sumClass hs (d i) (z i)) ?_ key
  let T := c.flagTheory (F := F) (ℓ := ℓ) b hε
  have hP : ∏ t, (X (some (m.flagPivot.rows.orderEmbOfFin rfl (τ t))) - X none) =
      (∏ i ∈ S, (X (some i) - X none) : MvPolynomial (Option (Fin N)) ℤ_[ℓ]) := by
    rw [Finset.prod_congr rfl fun t _ ↦ congrArg (fun i ↦ X (some i) - X none) (hτ t)]
    exact (Finset.prod_map _ _ fun i ↦ X (some i) - X none).symm.trans
      (congrArg (Finset.prod · _) (Finset.map_orderEmbOfFin_univ S rfl))
  refine (sumClass_comp_eulerMap c hε hs rfl (T.eval (m.cutCharacter g k)) (fun t ↦ ?_) _).trans
    ((congrArg (fun P ↦ T.eval (m.cutCharacter g k) P _) hP).trans ?_)
  · refine (map_sub (T.eval (m.cutCharacter g k)) _ _).trans ?_
    rw [T.eval_X, T.eval_X]
    exact (c.mulSum_div _ _).symm
  · refine congrArg (T.eval (m.cutCharacter g k) (∏ i ∈ S, (X (some i) - X none))) ?_
    refine (map_sum (sumClass hs a') _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact (mulSum_pow_sumClass hs _ hε c (m.cutCharacter g k none) (hd i)).symm.trans
      (congrArg _ (pullSum_sumClass hs hs' (z i)).symm)

end WebsterWilliamson.Web.Move
