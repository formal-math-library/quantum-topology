/-
Entries of maps made of pieces at copies of coloured resolutions in other completions.
-/
import Canon.Lemmas.FloerLinks.Locality.AllVertices
import Canon.Lemmas.FloerLinks.Locality.EntryTransfer
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Completions

/-!
# Copies of entries

A map made of pieces in a disc is given by the pieces in every completion of the two tangles there.
Its entry between two coloured resolutions that are alike outside the disc is a multiple of the
entry between copies of them in another completion, whatever lies outside, with one factor for all
such maps.

* `FloerLinks.Locality.exists_colouring_glued`: colourings are glued along the rim of the disc.
* `FloerLinks.Locality.exists_copy_ratio`: **one factor between copies.**
* `FloerLinks.Locality.exists_copy_beside`: copies of resolutions that agree outside.
* `FloerLinks.Locality.componentEntries_eq_of_copy`: **equal entries pass on.**
-/

open GlFoam GlFoam.FoamBetween FoamCat FloerLinks.OneLine
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.Sweep

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D D' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- Having the same pigments inside is symmetric. -/
theorem SameInnerColours.symm {Γ Δ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}
    {δ : Fin Δ.numEdges → Finset (Fin N)} (h : SameInnerColours U γ δ) : SameInnerColours U δ γ :=
  fun i j h₁ h₂ q₁ q₂ => (h j i (q₁ ▸ h₁) (q₂ ▸ h₂) q₁.symm q₂.symm).symm

open Classical in
/-- Webs with the same segments of a kind, with the same pigments, have the same sums over them. -/
theorem sum_segments_congr {Γ Δ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}
    {δ : Fin Δ.numEdges → Finset (Fin N)} (P : (ℝ × ℝ) × (ℝ × ℝ) → Prop)
    (h : ∀ e, P (Γ.tail e, Γ.head e) → ∃ e', Δ.tail e' = Γ.tail e ∧ Δ.head e' = Γ.head e)
    (h' : ∀ e, P (Δ.tail e, Δ.head e) → ∃ e', Γ.tail e' = Δ.tail e ∧ Γ.head e' = Δ.head e)
    (hc : ∀ e e', P (Γ.tail e, Γ.head e) → Δ.tail e' = Γ.tail e → Δ.head e' = Γ.head e →
      γ e = δ e') (f : (ℝ × ℝ) × (ℝ × ℝ) → Finset (Fin N) → ℤ) :
    ∑ e with P (Γ.tail e, Γ.head e), f (Γ.tail e, Γ.head e) (γ e) =
      ∑ e with P (Δ.tail e, Δ.head e), f (Δ.tail e, Δ.head e) (δ e) := by
  choose φ h₁ h₂ using h
  refine Finset.sum_bij (fun e he => φ e (Finset.mem_filter.1 he).2) (fun e he => ?_)
    (fun e he e' he' hee => ?_) (fun e he => ?_) fun e he => ?_
  · rw [Finset.mem_filter, h₁, h₂]
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩
  · exact PlaneWeb.eq_of_ends _ (congrArg₂ (fun a b => s(a, b))
      ((h₁ e _).symm.trans ((congrArg Δ.tail hee).trans (h₁ e' _)))
      ((h₂ e _).symm.trans ((congrArg Δ.head hee).trans (h₂ e' _))))
  · have hP := (Finset.mem_filter.1 he).2
    obtain ⟨k, k₁, k₂⟩ := h' e hP
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [k₁, k₂]; exact hP⟩,
      PlaneWeb.eq_of_ends _ (by rw [h₁, h₂, k₁, k₂])⟩
  · rw [h₁, h₂, hc e _ (Finset.mem_filter.1 he).2 (h₁ e _) (h₂ e _)]

open Classical in
/-- **Colourings are glued.**  Of four webs in a square, alike inside the disc in one direction and
outside it in the other, three colourings that agree there give the fourth. -/
theorem exists_colouring_glued {Γ Γ' Δ Δ' : PlaneWeb}
    (inner : innerSegments U Γ = innerSegments U Δ)
    (innerTop : innerSegments U Γ' = innerSegments U Δ')
    (outer : outerSegments U Γ = outerSegments U Γ')
    (outer' : outerSegments U Δ = outerSegments U Δ')
    (thick : ∀ e e', LeavesDisc U Δ e → Δ'.tail e' = Δ.tail e → Δ'.head e' = Δ.head e →
      Δ'.thickness e' = Δ.thickness e) {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    (hγ : Γ.IsColouring γ) (hγ' : Γ'.IsColouring γ') (hδ : Δ.IsColouring δ)
    (hin : SameInnerColours U γ δ) (hout : SameOuterColours U γ γ') :
    ∃ δ', Δ'.IsColouring δ' ∧ SameInnerColours U γ' δ' ∧ SameOuterColours U δ δ' := by
  let P (s : (ℝ × ℝ) × (ℝ × ℝ)) : Prop := s.1 ∉ U ∨ s.2 ∉ U
  have twin : ∀ {A B : PlaneWeb}, innerSegments U A = innerSegments U B → ∀ e,
      ¬ P (A.tail e, A.head e) → ∃ e', B.tail e' = A.tail e ∧ B.head e' = A.head e ∧
        B.thickness e' = A.thickness e := fun {A B} h e he => by
    simp only [P, not_or, not_not] at he
    obtain ⟨e', -, -, q⟩ := h.subset (⟨e, he.1, he.2, rfl⟩ :
      (A.tail e, A.head e, A.thickness e) ∈ innerSegments U A)
    simp only [Prod.mk.injEq] at q
    exact ⟨e', q.1.symm, q.2.1.symm, q.2.2.symm⟩
  have near : ∀ {A B : PlaneWeb}, outerSegments U A = outerSegments U B → ∀ e,
      P (A.tail e, A.head e) → ∃ e', B.tail e' = A.tail e ∧ B.head e' = A.head e :=
    fun h _ he => exists_sameSegment h he
  choose i hi₁ hi₂ hi₃ using twin innerTop.symm
  choose o ho₁ ho₂ using near outer'.symm
  let δ' (e : Fin Δ'.numEdges) : Finset (Fin N) :=
    if h : P (Δ'.tail e, Δ'.head e) then δ (o e h) else γ' (i e h)
  have eo : ∀ e e', P (Δ.tail e, Δ.head e) → Δ'.tail e' = Δ.tail e → Δ'.head e' = Δ.head e →
      δ e = δ' e' := fun e e' he h₁ h₂ => by
    simp only [δ', dif_pos (show P (Δ'.tail e', Δ'.head e') by rw [h₁, h₂]; exact he)]
    exact congrArg δ (PlaneWeb.eq_of_ends _ (by rw [ho₁, ho₂, h₁, h₂]))
  have ei : ∀ e e', ¬ P (Γ'.tail e, Γ'.head e) → Δ'.tail e' = Γ'.tail e →
      Δ'.head e' = Γ'.head e → γ' e = δ' e' := fun e e' he h₁ h₂ => by
    simp only [δ', dif_neg (show ¬ P (Δ'.tail e', Δ'.head e') by rw [h₁, h₂]; exact he)]
    exact congrArg γ' (PlaneWeb.eq_of_ends _ (by rw [hi₁, hi₂, h₁, h₂]))
  refine ⟨δ', PlaneWeb.isColouring_iff_sum.2 ⟨fun e => ?_, fun p c => ?_⟩,
    fun e e' h₁ h₂ q₁ q₂ => ei e e' (fun h => h.elim (· h₁) (· h₂)) q₁ q₂,
    fun e e' h q₁ q₂ => eo e e' h q₁ q₂⟩
  · by_cases h : P (Δ'.tail e, Δ'.head e)
    · rw [← eo (o e h) e (by rw [ho₁, ho₂]; exact h) (ho₁ e h).symm (ho₂ e h).symm, hδ.1,
        thick (o e h) e (by rw [LeavesDisc, ho₁, ho₂]; exact h) (ho₁ e h).symm (ho₂ e h).symm]
    · rw [← ei (i e h) e (by rw [hi₁, hi₂]; exact h) (hi₁ e h).symm (hi₂ e h).symm, hγ'.1, hi₃]
  let f (s : (ℝ × ℝ) × (ℝ × ℝ)) (a : Finset (Fin N)) : ℤ :=
    (if c ∈ a then (1 : ℤ) else 0) * ((if s.2 = p then 1 else 0) - if s.1 = p then 1 else 0)
  let S (Q : (ℝ × ℝ) × (ℝ × ℝ) → Prop) {A : PlaneWeb} (α : Fin A.numEdges → Finset (Fin N)) : ℤ :=
    ∑ e with Q (A.tail e, A.head e), f (A.tail e, A.head e) (α e)
  have split : ∀ {A : PlaneWeb} (α : Fin A.numEdges → Finset (Fin N)),
      ∑ e, f (A.tail e, A.head e) (α e) = S P α + S (fun s => ¬ P s) α := fun α => by
    simp only [S]
    convert (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have zero : ∀ {A : PlaneWeb} {α : Fin A.numEdges → Finset (Fin N)}, A.IsColouring α →
      S P α + S (fun s => ¬ P s) α = 0 := fun h =>
    (split _).symm.trans ((PlaneWeb.isColouring_iff_sum.1 h).2 p c)
  have e₁ : S P γ = S P γ' := sum_segments_congr P (near outer) (near outer.symm)
    (fun e e' he q₁ q₂ => hout e e' he q₁ q₂) f
  have e₂ : S P δ = S P δ' := sum_segments_congr P (near outer') (near outer'.symm) eo f
  have e₃ : S (fun s => ¬ P s) γ = S (fun s => ¬ P s) δ := sum_segments_congr (fun s => ¬ P s)
    (fun e he => let ⟨e', a, b, _⟩ := twin inner e he; ⟨e', a, b⟩)
    (fun e he => let ⟨e', a, b, _⟩ := twin inner.symm e he; ⟨e', a, b⟩)
    (fun e e' he q₁ q₂ => hin e e' (not_not.1 (not_or.1 he).1) (not_not.1 (not_or.1 he).2) q₁ q₂) f
  have e₄ : S (fun s => ¬ P s) γ' = S (fun s => ¬ P s) δ' := sum_segments_congr (fun s => ¬ P s)
    (fun e he => let ⟨e', a, b, _⟩ := twin innerTop e he; ⟨e', a, b⟩)
    (fun e he => let ⟨e', a, b, _⟩ := twin innerTop.symm e he; ⟨e', a, b⟩) ei f
  rw [show ∑ e, f (Δ'.tail e, Δ'.head e) (δ' e) = _ from split δ']
  linear_combination zero hγ' + zero hδ - zero hγ - e₂ - e₄ + e₁ + e₃

/-- Outside the disc, resolutions with the same choices there have the same thicknesses. -/
theorem thickness_eq_of_sameOuter (h : AgreeOutside D D' U m) {r : D.State} {r' : D'.State}
    (ho : SameOuter D D' m r r') {i : Fin (D.resolution r).numEdges}
    {j : Fin (D'.resolution r').numEdges} (hi : LeavesDisc U (D.resolution r) i)
    (ht : (D'.resolution r').tail j = (D.resolution r).tail i)
    (hh : (D'.resolution r').head j = (D.resolution r).head i) :
    (D'.resolution r').thickness j = (D.resolution r).thickness i := by
  obtain ⟨hU, -, -, hDu, hDu', hD, hD', hseg, hcross⟩ := h
  have hne := D.pieceThickness_pieceAt r i
  change D.pieceTail (D.pieceAt r i) ∉ U ∨ D.pieceHead (D.pieceAt r i) ∉ U at hi
  change _ = D.pieceTail (D.pieceAt r i) at ht
  change _ = D.pieceHead (D.pieceAt r i) at hh
  change _ = D.pieceThickness r (D.pieceAt r i)
  suffices hs : ∃ y, D'.pieceTail y = D.pieceTail (D.pieceAt r i) ∧
      D'.pieceHead y = D.pieceHead (D.pieceAt r i) ∧
      D'.pieceThickness r' y = D.pieceThickness r (D.pieceAt r i) by
    obtain ⟨y, yt, yh, yth⟩ := hs
    obtain ⟨k, kt, kh, kth⟩ := ResolutionPieces.exists_segment D' r' y (yth ▸ hne)
    obtain rfl : k = j := PlaneWeb.eq_of_ends _ (by rw [kt, kh, yt, yh, ht, hh])
    exact kth.trans yth
  generalize D.pieceAt r i = x at *
  rcases x with e | ⟨c, k⟩
  · have hplain := D.isPlain_of_present r hne
    obtain ⟨e', hnot, e₁⟩ : (D.tail e, D.head e) ∈
        {x | ∃ e, ¬InDisc D' U e ∧ x = (D'.tail e, D'.head e)} :=
      hseg ▸ ⟨e, fun hin => hi.elim (fun q => q hin.1) fun q => q hin.2, rfl⟩
    obtain ⟨q₁, q₂⟩ := Prod.mk.inj e₁
    refine ⟨.inl e', q₁.symm, q₂.symm, ?_⟩
    have hplain' : D'.IsPlain e' := by
      intro c'
      by_cases hc' : (c' : ℕ) < m
      · obtain ⟨a, -, b, -⟩ := hcross ⟨c', lt_of_lt_of_le hc' hD.1⟩ c' rfl hc'
        exact ⟨fun q => (hplain _).1 (D.tail_injective (by rw [q₁, ← q, a])),
          fun q => (hplain _).2 (D.tail_injective (by rw [q₁, ← q, b]))⟩
      · obtain ⟨a, b⟩ := hD'.2.2.2 c' (not_lt.1 hc')
        exact ⟨fun q => hnot (q ▸ a), fun q => hnot (q ▸ b)⟩
    simp [DrawnDiagram.pieceThickness, hplain, hplain', hDu e, hDu' e']
  · have hc : (c : ℕ) < m := by
      by_contra hge
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hD.2.2.2 c (not_lt.1 hge)
      have hsub : convexHull ℝ (corners D c) ⊆ U := convexHull_min (by
        rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU.convex
      exact hi.elim (fun q => q (hsub (D.node_mem_hull c _))) fun q =>
        q (hsub (D.node_mem_hull c _))
    let c' : Fin D'.numCrossings := ⟨c, lt_of_lt_of_le hc hD'.1⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hcross c c' rfl hc
    obtain ⟨hnode, -⟩ := node_congr q₁ q₂ q₃ q₄
    refine ⟨.inr (c', k), ?_, ?_, ?_⟩
    · show D'.node c' _ = D.node c _
      rw [hnode]
    · show D'.node c' _ = D.node c _
      rw [hnode]
    · rw [FoamCat.pieceThickness_ladder hDu', FoamCat.pieceThickness_ladder hDu, ho c c' rfl hc]

/-- **One factor between copies**, for all lists of pieces and whatever lies outside the disc. -/
theorem exists_pieces_ratio (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') {x₀ : Coloured N D}
    {y₀ : Coloured N D'} {x : Coloured N E} {y : Coloured N E'}
    (ho : SameOuter D D' m x₀.1 y₀.1) (hc : SameOuterColours U x₀.2.1 y₀.2.1)
    (ho' : SameOuter E E' m' x.1 y.1) (hc' : SameOuterColours U x.2.1 y.2.1)
    (hcx : IsInnerCopy U m m' x₀ x) (hcy : IsInnerCopy U m m' y₀ y) :
    ∃ κ, ∀ (L : List (LocalTerm N))
      (W : Fin L.length → FoamBetween (D.resolution x₀.1) (D'.resolution y₀.1))
      (V : Fin L.length → FoamBetween (E.resolution x.1) (E'.resolution y.1)),
      (∀ k, (L.get k).IsRealizedBy U (W k)) → (∀ k, (L.get k).IsRealizedBy U (V k)) →
        listMatrix L V x.2.1 y.2.1 = κ * listMatrix L W x₀.2.1 y₀.2.1 := by
  classical
  obtain ⟨hU, hUc, hne, hDu, hDu', hD, hD', -⟩ := id hA
  obtain ⟨-, -, -, hEu, hEu', hE, hE', -⟩ := id hA'
  have col : ∀ {X : DrawnDiagram} (z : Coloured N X), (X.resolution z.1).IsColouring z.2.1 :=
    fun z => (Finset.mem_filter.1 z.2.2).2
  have C : IsContext U x₀.2.1 y₀.2.1 x.2.1 y.2.1 :=
    { strict := hU
      closed := hUc.isClosed
      arcs := TangleMaps.isArcEnd_resolution hU hne hD _
      arcsTop := TangleMaps.isArcEnd_resolution hU hne hD' _
      arcs' := TangleMaps.isArcEnd_resolution hU hne hE _
      arcsTop' := TangleMaps.isArcEnd_resolution hU hne hE' _
      inner := innerSegments_resolution_congr hU.convex hne hDu hEu hs hD hE _ _ hcx.1
      innerTop := innerSegments_resolution_congr hU.convex hne hDu' hEu' hs' hD' hE' _ _ hcy.1
      outer := outerSegments_resolution_congr hA _ _ ho
      outer' := outerSegments_resolution_congr hA' _ _ ho'
      fillable := D.isFillable_resolution _ _ (col x₀)
      fillableTop := D'.isFillable_resolution _ _ (col y₀)
      fillable' := E.isFillable_resolution _ _ (col x)
      fillableTop' := E'.isFillable_resolution _ _ (col y)
      colours := hcx.2
      coloursTop := hcy.2
      coloursOuter := hc
      coloursOuter' := hc' }
  obtain ⟨κ, -, hκ⟩ := C.exists_ratio
  refine ⟨κ, fun L W V hW hV => ?_⟩
  rw [listMatrix, listMatrix, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, hκ _ _ _ (hW k) (hV k), smul_eq_mul, smul_eq_mul,
    mul_left_comm]

/-- **One factor between copies** for all maps made of pieces. -/
theorem exists_copy_ratio (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') {x₀ : Coloured N D}
    {y₀ : Coloured N D'} {x : Coloured N E} {y : Coloured N E'}
    (ho : SameOuter D D' m x₀.1 y₀.1) (hc : SameOuterColours U x₀.2.1 y₀.2.1)
    (ho' : SameOuter E E' m' x.1 y.1) (hc' : SameOuterColours U x.2.1 y.2.1)
    (hcx : IsInnerCopy U m m' x₀ x) (hcy : IsInnerCopy U m m' y₀ y) :
    ∃ κ, ∀ {d : ℤ} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
      {F : GradedChainMap N E E' d}, IsLocalMapWith U m tf f → IsLocalMapWith U m' tf F →
        componentEntries F x y = κ * componentEntries f x₀ y₀ := by
  obtain ⟨κ, hκ⟩ := exists_pieces_ratio hA hA' hs hs' ho hc ho' hc' hcx hcy
  refine ⟨κ, fun {d tf f F} hf hF => ?_⟩
  obtain ⟨W, hW, hfW⟩ := exists_component_listMatrix hf (funext hcx.1) (funext hcy.1) ho
  obtain ⟨V, hV, hFV⟩ := exists_component_listMatrix hF rfl rfl ho'
  rw [componentEntries, componentEntries, mapEntries_eq_listMatrix hfW,
    mapEntries_eq_listMatrix hFV]
  exact hκ _ W V hW hV

/-- **Copies of two resolutions that agree outside:** a copy of the first in another completion has
one of the second beside it. -/
theorem exists_copy_beside (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') {x₀ : Coloured N D}
    {y₀ : Coloured N D'} {x : Coloured N E} (ho : SameOuter D D' m x₀.1 y₀.1)
    (hc : SameOuterColours U x₀.2.1 y₀.2.1) (hcx : IsInnerCopy U m m' x₀ x) :
    ∃ y : Coloured N E', SameOuter E E' m' x.1 y.1 ∧ SameOuterColours U x.2.1 y.2.1 ∧
      IsInnerCopy U m m' y₀ y := by
  classical
  obtain ⟨hU, -, hne, hDu, hDu', hD, hD', -⟩ := id hA
  obtain ⟨-, -, -, hEu, hEu', hE, hE', -⟩ := id hA'
  have hn := hs'.2.1
  have two : ∀ c, min (E'.leftColour c) (E'.rightColour c) + 1 = 2 := fun c => by
    simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hEu' _]
  let s : E'.State := fun c => ⟨if h : (c : ℕ) < m' then (x.1 ⟨c, lt_of_lt_of_le h hE.1⟩ : ℕ) else
    innerState D' m y₀.1 ((c : ℕ) - m'), by
      rw [two]
      split_ifs with h
      · exact TangleMaps.state_lt_two hEu _ _
      · rw [innerState]
        split_ifs
        exacts [TangleMaps.state_lt_two hDu' _ _, two_pos]⟩
  have hso : SameOuter E E' m' x.1 s := fun c c' h hcm => by
    obtain ⟨c, _⟩ := c
    obtain rfl : c = c' := h
    simp [s, show (c' : ℕ) < m' from hcm]
  have hsi : ∀ i, innerState D' m y₀.1 i = innerState E' m' s i := fun i => by
    by_cases h : m' + i < E'.numCrossings
    · rw [show innerState E' m' s i = (s ⟨m' + i, h⟩ : ℕ) from dif_pos h]
      simp only [s]
      rw [dif_neg (by omega), Nat.add_sub_cancel_left]
    · rw [innerState, innerState, dif_neg h, dif_neg (by omega)]
  obtain ⟨δ, hδ, hin, hout⟩ := exists_colouring_glued (U := U)
    (innerSegments_resolution_congr hU.convex hne hDu hEu hs hD hE x₀.1 x.1 hcx.1)
    (innerSegments_resolution_congr hU.convex hne hDu' hEu' hs' hD' hE' y₀.1 s hsi)
    (outerSegments_resolution_congr hA _ _ ho) (outerSegments_resolution_congr hA' _ _ hso)
    (fun e e' he h₁ h₂ => thickness_eq_of_sameOuter hA' hso he h₁ h₂)
    (Finset.mem_filter.1 x₀.2.2).2 (Finset.mem_filter.1 y₀.2.2).2 (Finset.mem_filter.1 x.2.2).2
    hcx.2 hc
  exact ⟨⟨s, δ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hδ⟩⟩, hso, hout, hsi, hin⟩

/-- **Equal entries pass on:** two maps made of pieces that have the same entries at a copy of a
coloured resolution, in one completion, have the same entries at that resolution in every other. -/
theorem componentEntries_eq_of_copy (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') {d : ℤ}
    {f f' : GradedChainMap N D D' d} {F F' : GradedChainMap N E E' d}
    {tf tf' : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hf : IsLocalMapWith U m tf f)
    (hf' : IsLocalMapWith U m tf' f') (hF : IsLocalMapWith U m' tf F)
    (hF' : IsLocalMapWith U m' tf' F') {x₀ : Coloured N D} {x : Coloured N E}
    (hcx : IsInnerCopy U m m' x₀ x)
    (h : ∀ y, componentEntries F x y = componentEntries F' x y) (y₀ : Coloured N D') :
    componentEntries f x₀ y₀ = componentEntries f' x₀ y₀ := by
  by_cases hc : SameOuter D D' m x₀.1 y₀.1 ∧ SameOuterColours U x₀.2.1 y₀.2.1
  · obtain ⟨y, ho', hc', hcy⟩ := exists_copy_beside hA hA' hs hs' hc.1 hc.2 hcx
    obtain ⟨κ, hκ⟩ := exists_copy_ratio hA' hA (sameInside_symm hs) (sameInside_symm hs') ho' hc'
      hc.1 hc.2 hcx.symm hcy.symm
    rw [hκ hF hf, hκ hF' hf', h]
  · have zero : ∀ {g : GradedChainMap N D D' d} {tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)},
        IsLocalMapWith U m tg g → componentEntries g x₀ y₀ = 0 := fun hg =>
      by_contra fun q => hc (sameOuter_of_entry_ne_zero hA hg q)
    rw [zero hf, zero hf']

end FloerLinks.Locality

end
