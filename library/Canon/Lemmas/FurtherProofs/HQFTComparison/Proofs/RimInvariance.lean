/-
Change invariance of the plain graded sums with a functional of the boundary values.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.ChangeInvariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.ExchangeOrder
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.MoveSigns
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.RimSideSum

/-!
# Plain graded sums on topological triangulations are change invariant

When the identities of all patterns hold, the plain graded sum with a functional of the values on
the boundary is kept by all changes of triangulation, order and gauge inside.  So it is an
invariant of topological triangulations relative to the boundary.

## Main results

* `FieldTheoryResults.HQFTComparison.isMoveInvariant_rimValue`: moves inside.
* `FieldTheoryResults.HQFTComparison.isChangeInvariant_rimValue`: all changes.
-/

open Function Set StateSum
open FieldTheoryResults.RimSystem (IsRimFunctional edgePoint trianglePoint injective_edgePoint
  injective_trianglePoint)
open DefectTQFT (IsMoveInvariant IsChangeInvariant signedTuples
  push_signedTuples_vertex_comp)
open DefectTQFT.Away (Agree)
open Canon.Stellar (push)
open scoped Manifold ContDiff Classical

noncomputable section

namespace FieldTheoryResults.HQFTComparison

variable {W : Type} [TopologicalSpace W] {p q : DefectTQFT.NamedTriangulation W ℕ}
  {A Q : Finset ℕ} {v : Fin 5 ↪ ℕ} {P : Finset (Fin 5)}

/-- The same triangulation with the same names, as the sums by names take it. -/
abbrev rimNamed (p : DefectTQFT.NamedTriangulation W ℕ) : NamedTriangulation W ℕ :=
  ⟨p.T, p.name⟩

/-- The signs by names are the same in both forms. -/
theorem push_signedTuples_eq_coe (r : DefectTQFT.NamedTriangulation W ℕ)
    (η : r.T.Simplex 3 → ℤˣ) :
    push r.name (signedTuples r.T η) =
      ⇑(Canon.Stellar.push r.name (DefectTQFT.signedTuples r.T η)) := by
  have hn : Function.Injective
      (fun g : Fin 4 → Fin r.T.numVertices => ⇑r.name ∘ g) := r.name.injective.comp_left
  have hr : ∀ s : r.T.Simplex 3,
      Set.range ⇑s.vertex = (s.1 : Set (Fin r.T.numVertices)) := fun s =>
    Finset.range_orderEmbOfFin s.1 s.2.2
  have hv : Function.Injective
      (fun y : r.T.Simplex 3 × Equiv.Perm (Fin 4) => ⇑y.1.vertex ∘ ⇑y.2) := by
    rintro ⟨s, c⟩ ⟨s', c'⟩ h
    have h' : ⇑s.vertex ∘ ⇑c = ⇑s'.vertex ∘ ⇑c' := h
    have hs : s = s' := Subtype.ext (Finset.coe_injective
      ((hr s).symm.trans ((c.surjective.range_comp _).symm.trans
        ((congrArg Set.range h').trans ((c'.surjective.range_comp _).trans (hr s'))))))
    subst hs
    have hc : c = c' := Equiv.ext fun i => s.vertex.injective (congrFun h' i)
    exact congrArg (Prod.mk s) hc
  funext t
  simp [push, signedTuples, Canon.Stellar.push, DefectTQFT.signedTuples, Finsupp.mapDomain,
    Finsupp.sum_fintype, Finsupp.single_apply, Finset.sum_filter, eq_comm]
  by_cases ht : ∃ x : Fin 4 → Fin r.T.numVertices, ⇑r.name ∘ x = t
  · obtain ⟨x, rfl⟩ := ht
    refine (hn.extend_apply _ _ x).trans ?_
    refine Eq.trans ?_ (Finset.sum_eq_single x ?_ ?_).symm
    · rw [if_pos rfl]
      by_cases hx : ∃ (s : r.T.Simplex 3) (c : Equiv.Perm (Fin 4)), ⇑s.vertex ∘ ⇑c = x
      · obtain ⟨s, c, rfl⟩ := hx
        refine (hv.extend_apply _ _ (s, c)).trans ?_
        refine Eq.trans ?_ (Finset.sum_eq_single s ?_ ?_).symm
        · refine Eq.trans ?_ (Finset.sum_eq_single c ?_ ?_).symm
          · simp
          · intro c' _ hc
            exact if_neg fun h => hc (congrArg Prod.snd (@hv (s, c) (s, c') h)).symm
          · exact fun h => absurd (Finset.mem_univ _) h
        · intro s' _ hs
          exact Finset.sum_eq_zero fun c' _ => if_neg fun h =>
            hs (congrArg Prod.fst (@hv (s, c) (s', c') h)).symm
        · exact fun h => absurd (Finset.mem_univ _) h
      · refine (Function.extend_apply' _ _ _ ?_).trans ?_
        · rintro ⟨y, hy⟩
          exact hx ⟨y.1, y.2, hy⟩
        · symm
          exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun c _ =>
            if_neg fun h => hx ⟨s, c, h.symm⟩
    · intro y _ hy
      exact if_neg fun h => hy (@hn x y h).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine (Function.extend_apply' _ _ _ ?_).trans ?_
    · exact ht
    · symm
      exact Finset.sum_eq_zero fun x _ => if_neg fun h => ht ⟨x, h.symm⟩

/-- The names of the edges. -/
theorem mem_edgeKeys_rimNamed {x : ℕ × ℕ} :
    x ∈ edgeKeys (rimNamed p) ↔ p.Before x.1 x.2 ∧ {x.1, x.2} ∈ p.faces :=
  mem_edgeKeys

/-- The names of the triangles. -/
theorem mem_triangleKeys_rimNamed {x : ℕ × ℕ × ℕ} :
    x ∈ triangleKeys (rimNamed p) ↔
      p.Before x.1 x.2.1 ∧ p.Before x.2.1 x.2.2 ∧ {x.1, x.2.1, x.2.2} ∈ p.faces :=
  mem_triangleKeys

/-- The names of the tetrahedra. -/
theorem mem_tetKeys_rimNamed {g : Fin 4 → ℕ} :
    g ∈ tetKeys (rimNamed p) ↔
      (∀ i j, i < j → p.Before (g i) (g j)) ∧ Finset.univ.image g ∈ p.faces :=
  mem_tetKeys

/-- The face that leaves is the other part of the five vertices. -/
theorem compl_map_eq (hdis : Disjoint A Q) (hAQ : A ∪ Q = Finset.univ.map v) (hPQ : P.map v = Q) :
    Pᶜ.map v = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
    refine (Finset.mem_union.1 (hAQ.symm ▸ Finset.mem_map_of_mem v (Finset.mem_univ i) :
      v i ∈ A ∪ Q)).resolve_right fun hQ => ?_
    rw [← hPQ, Finset.mem_map'] at hQ
    exact Finset.mem_compl.1 hi hQ
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hAQ ▸ Finset.mem_union_left Q hx)
    refine Finset.mem_map_of_mem v (Finset.mem_compl.2 fun hi => ?_)
    exact Finset.disjoint_left.1 hdis hx (hPQ ▸ Finset.mem_map_of_mem v hi)

/-- The star of an exchange is a side. -/
theorem isSide_of_isExchange (hex : Pachner.IsExchange p.faces A Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A Q) (hAQ : A ∪ Q = Finset.univ.map v)
    (hPQ : P.map v = Q) (hs : p.SortedOn v) : IsSide (rimNamed p) v P := by
  have hA := compl_map_eq hex.disjoint hAQ hPQ
  refine ⟨hs, fun t ht => hPQ ▸ ⟨hex.not_subset p.isFiniteComplex_faces, fun hQ => ?_⟩,
    fun t ht hAt => ?_, ?_, ?_⟩
  · refine p.isFiniteComplex_faces.mem_of_subset (hex.union_mem' hQ ?_) Finset.subset_union_right
    rw [Finset.union_eq_left.2]
    · exact hex.mem
    intro x hx
    obtain ⟨hxt, hxQ⟩ := Finset.mem_sdiff.1 hx
    exact (Finset.mem_union.1 (hAQ.symm ▸ ht hxt : x ∈ A ∪ Q)).resolve_right hxQ
  · rw [← hAQ]
    exact DefectTQFT.Away.subset_union_of_mem_star p.isFiniteComplex_faces hadm ht (hA ▸ hAt)
  · simpa [← hPQ] using hex.nonempty_right
  · simpa [← hA] using hex.nonempty_left

/-- The names in both triangulations have one order. -/
theorem before_iff_before (hex : p.IsExchangeOf q A Q) {x y : ℕ}
    (hyp : {y} ∈ p.faces) (hxq : {x} ∈ q.faces) (hyq : {y} ∈ q.faces) :
    p.Before x y ↔ q.Before x y := by
  rw [hex.before_iff_of_mem hxq hyq hyp]

/-- The faces outside the two stars are common. -/
theorem mem_faces_iff_mem_faces (hex : p.IsExchangeOf q A Q) {t : Finset ℕ} :
    t ∈ p.faces ∧ ¬A ⊆ t ↔ t ∈ q.faces ∧ ¬Q ⊆ t :=
  ⟨fun h => ⟨hex.faces_eq ▸ ⟨h.2, Or.inl h.1⟩, hex.exchange.not_subset p.isFiniteComplex_faces h.1⟩,
    fun h => hex.mem_faces_of_not_subset h.1 h.2⟩

/-- The names of the edges outside the two stars. -/
theorem filter_edgeKeys_eq (hex : p.IsExchangeOf q A Q) :
    (edgeKeys (rimNamed p)).filter (fun x => ¬A ⊆ {x.1, x.2}) =
      (edgeKeys (rimNamed q)).filter (fun x => ¬Q ⊆ {x.1, x.2}) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, mem_edgeKeys_rimNamed, and_assoc]
  rw [mem_faces_iff_mem_faces hex]
  refine and_congr_left fun h => ?_
  obtain ⟨hp, -⟩ := (mem_faces_iff_mem_faces hex).2 h
  exact before_iff_before hex
    (p.isFiniteComplex_faces.mem_of_subset hp (by simp))
    (q.isFiniteComplex_faces.mem_of_subset h.1 (by simp))
    (q.isFiniteComplex_faces.mem_of_subset h.1 (by simp))

/-- The names of the triangles outside the two stars. -/
theorem filter_triangleKeys_eq (hex : p.IsExchangeOf q A Q) :
    (triangleKeys (rimNamed p)).filter (fun x => ¬A ⊆ {x.1, x.2.1, x.2.2}) =
      (triangleKeys (rimNamed q)).filter (fun x => ¬Q ⊆ {x.1, x.2.1, x.2.2}) := by
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, mem_triangleKeys_rimNamed, and_assoc]
  rw [mem_faces_iff_mem_faces hex]
  simp only [← and_assoc]
  refine and_congr_left fun hQ => and_congr_left fun hq => ?_
  obtain ⟨hp, -⟩ := (mem_faces_iff_mem_faces hex).2 ⟨hq, hQ⟩
  have key : ∀ w ∈ ({x, y, z} : Finset ℕ), {w} ∈ p.faces ∧ {w} ∈ q.faces := fun w hw =>
    ⟨p.isFiniteComplex_faces.mem_of_subset hp (Finset.singleton_subset_iff.2 hw),
      q.isFiniteComplex_faces.mem_of_subset hq (Finset.singleton_subset_iff.2 hw)⟩
  rw [before_iff_before hex (key y (by simp)).1 (key x (by simp)).2
      (key y (by simp)).2,
    before_iff_before hex (key z (by simp)).1 (key y (by simp)).2
      (key z (by simp)).2]

/-- The names of the tetrahedra outside the two stars. -/
theorem filter_tetKeys_eq (hex : p.IsExchangeOf q A Q) :
    (tetKeys (rimNamed p)).filter (fun g => ¬A ⊆ Finset.univ.image g) =
      (tetKeys (rimNamed q)).filter (fun g => ¬Q ⊆ Finset.univ.image g) := by
  ext g
  simp only [Finset.mem_filter, mem_tetKeys_rimNamed, and_assoc]
  rw [mem_faces_iff_mem_faces hex]
  refine and_congr_left fun h => forall_congr' fun i => forall_congr' fun j => imp_congr_right
    fun _ => ?_
  obtain ⟨hp, -⟩ := (mem_faces_iff_mem_faces hex).2 h
  have key : ∀ i, {g i} ∈ p.faces ∧ {g i} ∈ q.faces := fun i =>
    ⟨p.isFiniteComplex_faces.mem_of_subset hp
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem g (Finset.mem_univ i))),
      q.isFiniteComplex_faces.mem_of_subset h.1
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem g (Finset.mem_univ i)))⟩
  exact before_iff_before hex (key j).1 (key i).2 (key j).2

/-- The vertices outside the two stars. -/
theorem filter_names_eq (hex : p.IsExchangeOf q A Q) :
    (Finset.univ.map p.name).filter (fun x => ¬A ⊆ {x}) =
      (Finset.univ.map q.name).filter (fun x => ¬Q ⊆ {x}) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  rw [← DefectTQFT.NamedTriangulation.singleton_mem_faces_iff,
    ← DefectTQFT.NamedTriangulation.singleton_mem_faces_iff]
  exact mem_faces_iff_mem_faces hex

/-- The middle of named vertices has non-zero coordinates at them. -/
theorem coord_map_barycenter_ne_zero {n : ℕ} [NeZero n] (f : Fin n → Fin p.T.numVertices)
    {hz : (stdSimplex.map f stdSimplex.barycenter : Fin p.T.numVertices → ℝ) ∈
      p.T.complex.stdRealization} (i : Fin n) :
    p.coord ⟨_, hz⟩ (p.name (f i)) ≠ 0 := by
  rw [p.coord_name]
  show (stdSimplex.map f stdSimplex.barycenter : Fin p.T.numVertices → ℝ) (f i) ≠ 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine ne_of_gt (Finset.sum_pos' (fun l _ => stdSimplex.barycenter.2.1 l) ⟨i, by simp, ?_⟩)
  exact lt_of_le_of_ne (stdSimplex.barycenter.2.1 i)
    (Ne.symm (show (stdSimplex.barycenter : stdSimplex ℝ (Fin n)).1 i ≠ 0 by simp [NeZero.ne n]))

/-- Edges of the star avoid a set that the open star avoids. -/
theorem edgePoint_notMem {B : Set W}
    (hbd : ∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ B)
    (e : p.T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (he : A ⊆ {(edgeKey (rimNamed p) e).1, (edgeKey (rimNamed p) e).2}) :
    edgePoint p.T e ∉ B := by
  refine hbd _ fun a ha => ?_
  have ha' := he ha
  simp only [edgeKey, Finset.mem_insert, Finset.mem_singleton] at ha'
  rcases ha' with rfl | rfl
  · exact coord_map_barycenter_ne_zero ![e.1.1, e.1.2] 0
  · exact coord_map_barycenter_ne_zero ![e.1.1, e.1.2] 1

/-- Triangles of the star avoid a set that the open star avoids. -/
theorem trianglePoint_notMem {B : Set W}
    (hbd : ∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ B)
    (f : p.T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    (hf : A ⊆ {(triangleKey (rimNamed p) f).1, (triangleKey (rimNamed p) f).2.1,
      (triangleKey (rimNamed p) f).2.2}) :
    trianglePoint p.T f ∉ B := by
  refine hbd _ fun a ha => ?_
  have ha' := hf ha
  simp only [triangleKey, Finset.mem_insert, Finset.mem_singleton] at ha'
  rcases ha' with rfl | rfl | rfl
  · exact coord_map_barycenter_ne_zero ![f.1.1, f.1.2.1, f.1.2.2] 0
  · exact coord_map_barycenter_ne_zero ![f.1.1, f.1.2.1, f.1.2.2] 1
  · exact coord_map_barycenter_ne_zero ![f.1.1, f.1.2.1, f.1.2.2] 2

/-- The sign of a facet of a side, by names. -/
theorem exists_simplex_of_mem_side (h : IsSide (rimNamed p) v P) {a : Fin 5} (ha : a ∈ P) :
    ∃ s : p.T.Simplex 3, p.name ∘ s.vertex = v ∘ a.succAbove := by
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ((h.filter_tetKeys).symm ▸
    Finset.mem_image_of_mem (fun a : Fin 5 => ⇑v ∘ a.succAbove) ha :
      (⇑v ∘ a.succAbove) ∈ (tetKeys (rimNamed p)).filter _)).1
  obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun x
  have hv : x.toFun = s.vertex := Finset.orderEmbOfFin_unique s.2.2 (fun i => by simp [hs])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exacts [x.2.1, x.2.2.1, x.2.2.2.1])
  exact ⟨s, hv ▸ hx⟩

variable [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
  [IsManifold (𝓡∂ 3) ∞ W] {o : Manifold.Orientation (𝓡∂ 3) W}
  {G : Type*} [Group G] {k : Type*} [Field k] {J I₀ : Type*} [Nonempty J] [Nonempty I₀]
  {gp gn : TetWeights k J I₀} {col : G → Finset J} {st : J → J → J → Finset I₀} {d : J → k} {c : k}
  {Φ : (W → J) → (W → I₀) → k}

/-- **A move inside keeps the sum.** -/
theorem rimValue_move (hΦ : IsRimFunctional ((𝓡∂ 3).boundary W) Φ) (hcol : ∀ g, (col g).Nonempty)
    (hid : ∀ P : Finset (Fin 5), P.Nonempty → Pᶜ.Nonempty →
      IsPatternIdentity gp gn col st d c P)
    (hex : p.IsExchangeOf q A Q) (hadm : Pachner.IsAdmissible (some 4) p.faces A Q)
    (hlast : A.card = 1 → ∀ x ∈ A, ∀ y, ¬p.Before x y)
    (hbd : ∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ (𝓡∂ 3).boundary W)
    {ε : p.T.Simplex 3 → ℤˣ} {ε' : q.T.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o (q.T.signedChain ε'))
    (hag : Agree A Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    {D D' : ℕ → ℕ → G} (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ))
    (hD' : ∀ s ∈ q.faces, IsFlatOn D' (s : Set ℕ))
    (hage : ∀ a b, {a, b} ∈ p.faces → {a, b} ∈ q.faces → D' a b = D a b) :
    rimValue gp gn col st d c Φ q.T ε' (q.degrees D') =
      rimValue gp gn col st d c Φ p.T ε (p.degrees D) := by
  obtain ⟨v, hAQ, hop, hoq, -, -⟩ := hex.exists_order hadm
  set P := Finset.univ.filter fun i => v i ∈ Q with hPdef
  have hPQ : P.map v = Q := by
    ext x
    simp only [Finset.mem_map, P, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hAQ ▸ Finset.mem_union_right A hx)
    exact ⟨i, hx, rfl⟩
  have hA := compl_map_eq hex.exchange.disjoint hAQ hPQ
  have hp := isSide_of_isExchange hex.exchange hadm hAQ hPQ hop
  have hq : IsSide (rimNamed q) v Pᶜ := isSide_of_isExchange (hex.symm_of_last hlast).exchange
    (hex.isAdmissible_symm hadm) (by rw [Finset.union_comm, hAQ]) hA hoq
  obtain ⟨σ, hσ, hσ'⟩ := hex.exists_star_signs hadm hbd hε hε' hAQ
  have hbdq : ∀ z, (∀ b ∈ Q, q.coord z b ≠ 0) → q.T.toHomeomorph z ∉ (𝓡∂ 3).boundary W :=
    hex.notMem_of_star hbd
  -- the degrees on the five vertices
  let DD : ℕ → ℕ → G := fun x y => if {x, y} ∈ p.faces then D x y else D' x y
  have hDD : ∀ x y, {x, y} ∈ q.faces → DD x y = D' x y := fun x y h => by
    by_cases hxy : ({x, y} : Finset ℕ) ∈ p.faces
    · simp only [DD, if_pos hxy, hage x y hxy h]
    · simp only [DD, if_neg hxy]
  let g : Fin 5 → Fin 5 → G := fun a b => DD (v a) (v b)
  let bE : ℕ × ℕ → J := fun x => (hcol (DD x.1 x.2)).choose
  let bF : ℕ × ℕ × ℕ → I₀ := fun _ => Classical.arbitrary I₀
  have hflat : ∀ a b e : Fin 5, a < b → b < e → g a e = g b e * g a b := by
    intro a b e _ _
    have hsub : ({v a, v b, v e} : Finset ℕ) ⊆ Finset.univ.map v := by
      simp [Finset.insert_subset_iff]
    by_cases hQ : Q ⊆ ({v a, v b, v e} : Finset ℕ)
    · have hm : ({v a, v b, v e} : Finset ℕ) ∈ q.faces := by
        refine (hq.mem_iff _ hsub).2 fun hAt => ?_
        have hcard := Finset.card_le_card (Finset.union_subset (hA ▸ hAt) hQ)
        rw [hAQ, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
        exact absurd (hcard.trans Finset.card_le_three) (by norm_num)
      have hpair : ∀ x ∈ ({v a, v b, v e} : Finset ℕ), ∀ y ∈ ({v a, v b, v e} : Finset ℕ),
          DD x y = D' x y := fun x hx y hy => hDD x y
        (q.isFiniteComplex_faces.mem_of_subset hm (Finset.insert_subset hx (by simpa using hy)))
      simp only [g]
      rw [hpair _ (by simp) _ (by simp), hpair _ (by simp) _ (by simp),
        hpair _ (by simp) _ (by simp)]
      exact hD' _ hm _ (by simp) _ (by simp) _ (by simp)
    · have hm : ({v a, v b, v e} : Finset ℕ) ∈ p.faces :=
        (hp.mem_iff _ hsub).2 (hPQ.symm ▸ hQ)
      have hpair : ∀ x ∈ ({v a, v b, v e} : Finset ℕ), ∀ y ∈ ({v a, v b, v e} : Finset ℕ),
          DD x y = D x y := fun x hx y hy => if_pos
        (p.isFiniteComplex_faces.mem_of_subset hm (Finset.insert_subset hx (by simpa using hy)))
      simp only [g]
      rw [hpair _ (by simp) _ (by simp), hpair _ (by simp) _ (by simp),
        hpair _ (by simp) _ (by simp)]
      exact hD _ hm _ (by simp) _ (by simp) _ (by simp)
  have hgp : ∀ x ∈ sideEdges P, D (v x.1) (v x.2) = g x.1 x.2 := fun x hx => by
    have := Finset.mem_filter.1 (hp.filter_edgeKeys.symm ▸
      Finset.mem_image_of_mem (namePair v) hx :
        namePair v x ∈ (edgeKeys (rimNamed p)).filter _)
    exact (if_pos (mem_edgeKeys_rimNamed.1 this.1).2).symm
  have hgq : ∀ x ∈ sideEdges Pᶜ, D' (v x.1) (v x.2) = g x.1 x.2 := fun x hx => by
    have := Finset.mem_filter.1 (hq.filter_edgeKeys.symm ▸
      Finset.mem_image_of_mem (namePair v) hx :
        namePair v x ∈ (edgeKeys (rimNamed q)).filter _)
    exact (hDD _ _ (mem_edgeKeys_rimNamed.1 this.1).2).symm
  have hsign : ∀ (r : DefectTQFT.NamedTriangulation W ℕ) (η : r.T.Simplex 3 → ℤˣ)
      (s : r.T.Simplex 3),
      (push r.name (signedTuples r.T η) (r.name ∘ s.vertex) == -1) = (η s == -1) := fun r η s => by
    have h : push r.name (signedTuples r.T η) (r.name ∘ s.vertex) = (η s : ℤ) := by
      rw [push_signedTuples_eq_coe]
      simpa using push_signedTuples_vertex_comp (φ := r.name) (ε := η) s 1
    rw [h]
    rcases Int.units_eq_one_or (η s) with e | e <;> simp [e]
  have hωp : ∀ a ∈ P, (push p.name (signedTuples p.T ε) (⇑v ∘ a.succAbove) == -1) =
      xor σ (decide (Even (a : ℕ))) := fun a ha => by
    obtain ⟨s, hs⟩ := exists_simplex_of_mem_side hp ha
    rw [← hs, hsign _, hσ s a hs]
  have hωq : ∀ a ∈ Pᶜ, (push q.name (signedTuples q.T ε') (⇑v ∘ a.succAbove) == -1) =
      xor (!σ) (decide (Even (a : ℕ))) := fun a ha => by
    obtain ⟨s, hs⟩ := exists_simplex_of_mem_side hq ha
    rw [← hs, hsign _, hσ' s a hs]
    cases σ <;> simp [← Nat.not_even_iff_odd]
  refine (rimValue_eq_nameSum gp gn col st d c (rimNamed q) Φ ε' D' bE bF).trans
    (Eq.trans ?_ (rimValue_eq_nameSum gp gn col st d c (rimNamed p) Φ ε D bE bF).symm)
  rw [nameSum_eq_sum_sideSum gp gn col st d c hΦ hq (fun e he => edgePoint_notMem hbdq e
      (by rwa [compl_compl, hPQ] at he)) (fun f hf => trianglePoint_notMem hbdq f
      (by rwa [compl_compl, hPQ] at hf)) hωq hgq bE bF,
    nameSum_eq_sum_sideSum gp gn col st d c hΦ hp (fun e he => edgePoint_notMem hbd e (hA ▸ he))
      (fun f hf => trianglePoint_notMem hbd f (hA ▸ hf)) hωp hgp bE bF]
  simp only [compl_compl, hPQ, hA]
  have hnames : (Finset.univ.map (rimNamed p).name).filter (fun x => ¬A ⊆ {x}) =
      (Finset.univ.map (rimNamed q).name).filter (fun x => ¬Q ⊆ {x}) := filter_names_eq hex
  rw [← hnames, ← filter_edgeKeys_eq hex, ← filter_triangleKeys_eq hex,
    assignSum_congr_col (col' := fun x => col (D x.1 x.2)) fun x hx => ?_]
  swap
  · obtain ⟨hx, hxA⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hxp⟩ := mem_edgeKeys_rimNamed.1 hx
    rw [hage _ _ hxp ((mem_faces_iff_mem_faces hex).1 ⟨hxp, hxA⟩).1]
  refine congrArg _ (assignSum_congr fun χ hχ hχ' => congrArg _ (assignSum_congr fun s _ _ => ?_))
  have hmem : ∀ a b, a < b → (χ ∘ namePair v) (a, b) ∈ col (g a b) := by
    intro a b _
    simp only [comp_apply, namePair, g]
    by_cases hab : (v a, v b) ∈ (edgeKeys (rimNamed p)).filter fun x => ¬A ⊆ {x.1, x.2}
    · have := hχ _ hab
      have hm := (mem_edgeKeys_rimNamed.1 (Finset.mem_filter.1 hab).1).2
      simpa only [DD, if_pos hm] using this
    · rw [hχ' _ hab]
      exact (hcol _).choose_spec
  have hidP := hid P hp.nonempty hp.compl_nonempty σ g (χ ∘ namePair v) (s ∘ nameTriple v)
    hflat hmem
  rw [← hidP]
  refine congrArg (· * _) ?_
  simp only [outerTerm, ← filter_tetKeys_eq hex]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun x hx => ?_)
  · have hE : ∀ e, edgePoint p.T e ∈ (𝓡∂ 3).boundary W →
        ∃ e', edgeKey (rimNamed q) e' = edgeKey (rimNamed p) e ∧
          edgePoint q.T e' = edgePoint p.T e := fun e he => by
      have hk : edgeKey (rimNamed p) e ∈
          (edgeKeys (rimNamed q)).filter fun x => ¬Q ⊆ {x.1, x.2} := by
        rw [← filter_edgeKeys_eq hex]
        exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ e),
          fun h => edgePoint_notMem hbd e h he⟩
      obtain ⟨e', -, he'⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hk).1
      exact ⟨e', he', edgePoint_eq_of_key (by exact hex.coincide) he'⟩
    have hE' : ∀ e, edgePoint q.T e ∈ (𝓡∂ 3).boundary W →
        ∃ e', edgeKey (rimNamed p) e' = edgeKey (rimNamed q) e ∧
          edgePoint p.T e' = edgePoint q.T e := fun e he => by
      have hk : edgeKey (rimNamed q) e ∈
          (edgeKeys (rimNamed p)).filter fun x => ¬A ⊆ {x.1, x.2} := by
        rw [filter_edgeKeys_eq hex]
        exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ e),
          fun h => edgePoint_notMem hbdq e h he⟩
      obtain ⟨e', -, he'⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hk).1
      exact ⟨e', he', edgePoint_eq_of_key (by exact hex.coincide.symm) he'⟩
    have hF : ∀ f, trianglePoint p.T f ∈ (𝓡∂ 3).boundary W →
        ∃ f', triangleKey (rimNamed q) f' = triangleKey (rimNamed p) f ∧
          trianglePoint q.T f' = trianglePoint p.T f := fun f hf => by
      have hk : triangleKey (rimNamed p) f ∈
          (triangleKeys (rimNamed q)).filter fun x => ¬Q ⊆ {x.1, x.2.1, x.2.2} := by
        rw [← filter_triangleKeys_eq hex]
        exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ f),
          fun h => trianglePoint_notMem hbd f h hf⟩
      obtain ⟨f', -, hf'⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hk).1
      exact ⟨f', hf', trianglePoint_eq_of_key (by exact hex.coincide) hf'⟩
    have hF' : ∀ f, trianglePoint q.T f ∈ (𝓡∂ 3).boundary W →
        ∃ f', triangleKey (rimNamed p) f' = triangleKey (rimNamed q) f ∧
          trianglePoint p.T f' = trianglePoint q.T f := fun f hf => by
      have hk : triangleKey (rimNamed q) f ∈
          (triangleKeys (rimNamed p)).filter fun x => ¬A ⊆ {x.1, x.2.1, x.2.2} := by
        rw [filter_triangleKeys_eq hex]
        exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ f),
          fun h => trianglePoint_notMem hbdq f h hf⟩
      obtain ⟨f', -, hf'⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hk).1
      exact ⟨f', hf', trianglePoint_eq_of_key (by exact hex.coincide.symm) hf'⟩
    exact hΦ
      (eqOn_extend (fun _ _ h => congrArg _ (injective_edgePoint p.T h)) hE' hE
        (fun _ _ => rfl) _)
      (eqOn_extend (fun _ _ h => congrArg _ (injective_trianglePoint p.T h)) hF' hF
        (fun _ _ => rfl) _)
  · obtain ⟨hx, hxA⟩ := Finset.mem_filter.1 hx
    have hxQ := ((mem_faces_iff_mem_faces hex).1 ⟨(mem_tetKeys_rimNamed.1 hx).2, hxA⟩).2
    simp only [nameWeight, hag x hxA hxQ]

/-- **Plain graded sums with a boundary functional are invariant under moves.** -/
theorem isMoveInvariant_rimValue (hΦ : IsRimFunctional ((𝓡∂ 3).boundary W) Φ)
    (hcol : ∀ g, (col g).Nonempty)
    (hid : ∀ P : Finset (Fin 5), P.Nonempty → Pᶜ.Nonempty →
      IsPatternIdentity gp gn col st d c P) :
    IsMoveInvariant (d := 2) o (rimValue gp gn col st d c Φ) where
  congr p q _ _ _ _ hf hco hord _ _ hpush _ hD :=
    rimValue_congr (p := rimNamed p) (q := rimNamed q) gp gn col st d c hΦ hf hco hord
      ((push_signedTuples_eq_coe p _).trans
        ((congrArg DFunLike.coe hpush).trans (push_signedTuples_eq_coe q _).symm)) hD
  move _ _ _ _ _ _ _ _ hex hadm hlast hbd hε hε' hag hD hD' hage :=
    rimValue_move hΦ hcol hid hex hadm hlast hbd hε hε'
      (by rw [push_signedTuples_eq_coe, push_signedTuples_eq_coe]; exact hag) hD hD' hage
  homeo T e ε h he _ _ := rimValue_trans_homeomorph gp gn col st d c hΦ T e he ε h

/-- **Plain graded sums with a boundary functional are invariant under all changes.** -/
theorem isChangeInvariant_rimValue (hΦ : IsRimFunctional ((𝓡∂ 3).boundary W) Φ)
    (hcol : ∀ g, (col g).Nonempty)
    (hid : ∀ P : Finset (Fin 5), P.Nonempty → Pᶜ.Nonempty →
      IsPatternIdentity gp gn col st d c P) :
    IsChangeInvariant (d := 2) o (rimValue gp gn col st d c Φ) :=
  (isMoveInvariant_rimValue hΦ hcol hid).isChangeInvariant

end FieldTheoryResults.HQFTComparison

end
