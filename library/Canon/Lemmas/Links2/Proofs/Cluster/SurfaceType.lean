/-
The exchange types of triangulated marked surfaces: the notion of the proofs and the published one.
-/
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Lemmas.Surface.DartPattern.SurfaceType
import Canon.Published2.Cluster.MarkedSurfaceMatrix

/-!
# Exchange types of marked surfaces

The proof of Muller's theorem takes the exchange types of triangulated marked surfaces in a
combinatorial form: `Surface.DartPattern.SurfaceType` speaks of the gluing pattern of the sides of
finitely many triangles.

## Main result

* `Published2.Links.ClusterSurfaceType.hasMarkedSurfaceType_iff`: for matrices with finitely many
  rows the two notions agree.
-/

open Cluster Surface Surface.DartPattern

namespace Published2.Links.ClusterSurfaceType

universe uD uE u

/-! ### Patterns with renamed darts -/

section Rename

variable {D D' E E' : Type*}

/-- The dart pattern with the darts renamed by a bijection. -/
def rename (P : DartPattern D) (e : D ≃ D') : DartPattern D' where
  nx := e.symm.trans (P.nx.trans e)
  tw d := e (P.tw (e.symm d))
  nx_cube d := by simp [P.nx_cube]
  nx_ne d h := P.nx_ne (e.symm d) (e.injective (by simpa using h))
  tw_tw d := by simp [P.tw_tw]

variable {P : DartPattern D} (e : D ≃ D')

/-- Renaming the darts carries the ends of fans to the ends of fans. -/
theorem reach_rename {n : ℕ} {d b : D} (h : P.Reach n d b) :
    (rename P e).Reach n (e d) (e b) := by
  induction h with
  | base hb => exact .base (by simp [rename, hb])
  | step hd _ ih => exact .step (by simpa [rename] using hd) (by simpa [rename, rot] using ih)

/-- Renaming the darts does not create interior vertices. -/
theorem noPuncture_rename (h : P.NoPuncture) : (rename P e).NoPuncture := fun d ↦ by
  obtain ⟨b, n, hb⟩ := h (e.symm d)
  exact ⟨e b, n, by simpa using reach_rename e hb⟩

/-- Renaming the darts carries components to components. -/
theorem conn_rename {d b : D} (h : P.Conn d b) : (rename P e).Conn (e d) (e b) := by
  induction h with
  | rel d b h => exact .rel _ _ (by simpa [rename] using h)
  | refl d => exact .refl _
  | symm d b _ ih => exact ih.symm
  | trans d b c _ _ ih ih' => exact ih.trans ih'

/-- Renaming the darts keeps two boundary darts in every component. -/
theorem twoBdry_rename (h : P.TwoBdry) : (rename P e).TwoBdry := fun d ↦ by
  obtain ⟨b, b', hne, hb, hb', h, h'⟩ := h (e.symm d)
  exact ⟨e b, e b', e.injective.ne hne, by simp [rename, hb], by simp [rename, hb'],
    by simpa using conn_rename e h, by simpa using conn_rename e h'⟩

/-- The labelling of the renamed darts by renamed labels. -/
theorem isLabelling_rename {lab : D → E} (h : IsLabelling P lab) (f : E ≃ E') :
    IsLabelling (rename P e) fun d ↦ f (lab (e.symm d)) := fun d b ↦ by
  simp [rename, h (e.symm d) (e.symm b), ← e.symm_apply_eq]

/-- Renaming darts and labels does not change the exchange type. -/
theorem sameExchangeType_rename [Fintype D] [Fintype D'] [DecidableEq E] [DecidableEq E']
    (lab : D → E) (f : E ≃ E') :
    SameExchangeType (intAdj P lab) (intAdj (rename P e) fun d ↦ f (lab (e.symm d))) := by
  have key (i : E) : (∃! d, lab d = i) ↔ ∃! d, f (lab (e.symm d)) = f i := by
    rw [← e.existsUnique_congr_right]
    simp
  refine sameExchangeType_of_bijective
    (fun i ↦ ⟨f i.1, fun h ↦ i.2 ((key i.1).2 h)⟩) ⟨?_, ?_⟩ _ _ ?_
  · intro i j h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))
  · rintro ⟨i, hi⟩
    exact ⟨⟨f.symm i, fun h ↦ hi (by simpa using (key _).1 h)⟩, by simp⟩
  · intro i j
    simp [intAdj, adj, ← e.sum_comp, rename]

end Rename

/-! ### Unused labels -/

section Squares

variable {D E : Type*}

/-- The dart pattern with a square, cut along one diagonal, added for every element of a set. -/
def addSquares (P : DartPattern D) (U : Type*) : DartPattern (D ⊕ U × Bool × Fin 3) where
  nx := Equiv.sumCongr P.nx
    (Equiv.prodCongr (Equiv.refl U) (Equiv.prodCongr (Equiv.refl Bool) (Equiv.addRight 1)))
  tw := Sum.map P.tw fun p ↦ if p.2.2 = 0 then (p.1, !p.2.1, 0) else p
  nx_cube := by
    rintro (d | ⟨u, b, k⟩)
    · simp [P.nx_cube]
    · fin_cases k <;> simp
  nx_ne := by
    rintro (d | ⟨u, b, k⟩)
    · simp [P.nx_ne]
    · simp
  tw_tw := by
    rintro (d | ⟨u, b, k⟩)
    · simp [P.tw_tw]
    · by_cases hk : k = 0 <;> simp [hk]

variable {P : DartPattern D} {U : Type*}

/-- The fans of the pattern are those of the pattern with squares. -/
theorem reach_addSquares {n : ℕ} {d b : D} (h : P.Reach n d b) :
    (addSquares P U).Reach n (.inl d) (.inl b) := by
  induction h with
  | base hb => exact .base (by simp [addSquares, hb])
  | step hd _ ih =>
    exact .step (by simpa [addSquares] using hd) (by simpa [addSquares, rot] using ih)

/-- The squares have no interior vertices. -/
theorem noPuncture_addSquares (h : P.NoPuncture) : (addSquares P U).NoPuncture := by
  rintro (d | ⟨u, b, k⟩)
  · obtain ⟨b, n, hb⟩ := h d
    exact ⟨_, n, reach_addSquares hb⟩
  · by_cases hk : k = 0
    · refine ⟨.inr (u, !b, 1), 1, .step (by simp [addSquares, hk]) ?_⟩
      simp only [rot, addSquares, hk]
      exact .base (by simp)
    · exact ⟨_, 0, .base (by simp [addSquares, hk])⟩

/-- Every square has two boundary darts. -/
theorem twoBdry_addSquares (h : P.TwoBdry) : (addSquares P U).TwoBdry := by
  rintro (d | ⟨u, b, k⟩)
  · have key {d b : D} (h : P.Conn d b) : (addSquares P U).Conn (.inl d) (.inl b) := by
      induction h with
      | rel d b h => exact .rel _ _ (by simpa [addSquares] using h)
      | refl d => exact .refl _
      | symm d b _ ih => exact ih.symm
      | trans d b c _ _ ih ih' => exact ih.trans ih'
    obtain ⟨b, b', hne, hb, hb', h, h'⟩ := h d
    exact ⟨.inl b, .inl b', by simpa using hne, by simp [addSquares, hb],
      by simp [addSquares, hb'], key h, key h'⟩
  · have key (k : Fin 3) : (addSquares P U).Conn (.inr (u, b, k)) (.inr (u, b, k + 1)) :=
      conn_nx _
    have key' (k : Fin 3) : (addSquares P U).Conn (.inr (u, b, 0)) (.inr (u, b, k)) := by
      fin_cases k
      · exact .refl _
      · exact key 0
      · exact (key 0).trans (key 1)
    exact ⟨.inr (u, b, 1), .inr (u, b, 2), by simp, by simp [addSquares], by simp [addSquares],
      (key' k).symm.trans (key' 1), (key' k).symm.trans (key' 2)⟩

/-- The labelling of the pattern with a square for every unused label: the diagonal of the square
gets this label, and its four sides get new labels. -/
def squareLab (lab : D → E) :
    D ⊕ {u : E // ∀ d, lab d ≠ u} × Bool × Fin 3 →
      E ⊕ {u : E // ∀ d, lab d ≠ u} × Bool × {k : Fin 3 // k ≠ 0} :=
  Sum.elim (fun d ↦ .inl (lab d)) fun p ↦
    if h : p.2.2 = 0 then .inl p.1 else .inr (p.1, p.2.1, ⟨p.2.2, h⟩)

variable {lab : D → E}

/-- With the squares every label is used. -/
theorem surjective_squareLab : Function.Surjective (squareLab lab) := by
  rintro (u | ⟨u, b, k⟩)
  · by_cases h : ∃ d, lab d = u
    · obtain ⟨d, rfl⟩ := h
      exact ⟨.inl d, rfl⟩
    · exact ⟨.inr (⟨u, not_exists.1 h⟩, true, 0), by simp [squareLab]⟩
  · exact ⟨.inr (u, b, k), by simp [squareLab, k.2]⟩

/-- The labelling of the pattern with squares is a labelling. -/
theorem isLabelling_squareLab (h : IsLabelling P lab) :
    IsLabelling (addSquares P {u : E // ∀ d, lab d ≠ u}) (squareLab lab) := by
  rintro (d | ⟨u, b, k⟩) (d' | ⟨u', b', k'⟩)
  · simpa [squareLab, addSquares] using h d d'
  · by_cases hk : k' = 0 <;> simp [squareLab, addSquares, hk, u'.2 d]
  · by_cases hk : k = 0 <;> simp [squareLab, addSquares, hk, (u.2 d').symm]
  · by_cases hk : k = 0 <;> by_cases hk' : k' = 0
    · cases b <;> cases b' <;> simp [squareLab, addSquares, hk, hk', Subtype.ext_iff, eq_comm]
    · simp [squareLab, addSquares, hk, hk']
    · simp [squareLab, addSquares, hk, hk']
      grind
    · simp [squareLab, addSquares, hk, hk']
      grind

/-- The squares do not change the exchange type. -/
theorem sameExchangeType_squareLab [Fintype D] [DecidableEq E]
    [Fintype {u : E // ∀ d, lab d ≠ u}] (h : IsLabelling P lab) :
    SameExchangeType (intAdj P lab)
      (intAdj (addSquares P {u : E // ∀ d, lab d ≠ u}) (squareLab lab)) := by
  have key (i : E) : (∃! d, lab d = i) ↔ ∃! d, squareLab lab d = .inl i := by
    have hl := isLabelling_squareLab h
    by_cases hi : ∃ d, lab d = i
    · obtain ⟨d, rfl⟩ := hi
      rw [h.existsUnique_iff, ← (show squareLab lab (.inl d) = .inl (lab d) from rfl),
        hl.existsUnique_iff]
      simp [addSquares]
    · have hd : squareLab lab (.inr (⟨i, not_exists.1 hi⟩, true, 0)) = .inl i := by
        simp [squareLab]
      rw [← hd, hl.existsUnique_iff]
      simpa [addSquares] using fun h ↦ hi h.exists
  refine sameExchangeType_of_bijective
    (fun i ↦ ⟨.inl i.1, fun h ↦ i.2 ((key i.1).2 h)⟩) ⟨?_, ?_⟩ _ _ ?_
  · intro i j h
    exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
  · rintro ⟨i | ⟨u, b, k⟩, hi⟩
    · exact ⟨⟨i, fun h ↦ hi ((key i).1 h)⟩, rfl⟩
    · refine absurd ?_ hi
      have hd : squareLab lab (.inr (u, b, k)) = .inr (u, b, k) := by simp [squareLab, k.2]
      rw [← hd, (isLabelling_squareLab h).existsUnique_iff]
      simp [addSquares, k.2]
  · intro i j
    simp only [intAdj, adj, Matrix.submatrix_apply, Matrix.of_apply, Fintype.sum_sum_type]
    rw [add_eq_left.2 ?_]
    · simp [squareLab, addSquares]
    · refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases h0 : p.2.2 = 0 <;> simp [squareLab, addSquares, h0]

end Squares

/-! ### The triangulation of a pattern -/

section Triangulation

/-- The darts of a pattern are the sides of triangles. -/
theorem exists_triangles {D : Type u} (P : DartPattern D) :
    ∃ (F : Type u) (φ : F × Fin 3 ≃ D), ∀ p, φ (p.1, p.2 + 1) = P.nx (φ p) := by
  let s : Setoid D :=
    { r := fun x y ↦ y = x ∨ y = P.nx x ∨ y = P.nx (P.nx x)
      iseqv :=
        { refl := fun _ ↦ .inl rfl
          symm := by
            rintro x y (rfl | rfl | rfl) <;> simp [P.nx_cube]
          trans := by
            rintro x y z (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp [P.nx_cube] } }
  let φ : Quotient s × Fin 3 → D := fun p ↦ ![p.1.out, P.nx p.1.out, P.nx (P.nx p.1.out)] p.2
  have hq (q : Quotient s) (k : Fin 3) : (⟦φ (q, k)⟧ : Quotient s) = q := by
    conv_rhs => rw [← q.out_eq]
    refine (Quotient.sound ?_ : (⟦q.out⟧ : Quotient s) = _).symm
    fin_cases k
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  refine ⟨Quotient s, Equiv.ofBijective φ ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨q, k⟩ ⟨q', k'⟩ h
    obtain rfl : q = q' := by rw [← hq q k, h, hq]
    refine Prod.ext rfl ?_
    have h1 := P.nx_ne q.out
    have h2 := P.nx_nx_ne q.out
    have h3 := P.nx_ne (P.nx q.out)
    fin_cases k <;> fin_cases k' <;> simp_all [φ, eq_comm]
  · intro d
    rcases (Quotient.mk_out d : s.r _ d) with h | h | h
    · exact ⟨(⟦d⟧, 0), h.symm⟩
    · exact ⟨(⟦d⟧, 1), h.symm⟩
    · exact ⟨(⟦d⟧, 2), h.symm⟩
  · rintro ⟨q, k⟩
    fin_cases k
    · rfl
    · rfl
    · exact (P.nx_cube _).symm

/-- A finite dart pattern all of whose labels are used is the gluing pattern of an ideal
triangulation.  Without interior vertices, and with two boundary darts in every component, the
triangulation has the properties of the published notion. -/
theorem exists_triangulation {D E : Type} [Fintype D] [DecidableEq E] {P : DartPattern D}
    {lab : D → E} (hP : P.NoPuncture) (h2 : P.TwoBdry) (hlab : IsLabelling P lab)
    (hs : Function.Surjective lab) :
    ∃ (S : Type) (_ : TopologicalSpace S) (F : Type) (_ : Fintype F)
      (T : IdealTriangulation S F E), (∀ v : T.Vertex, T.IsBoundaryVertex v) ∧
        (∀ x : S, (T.vertexSet (connectedComponent x)).Nontrivial) ∧
        (∀ e, T.IsBoundaryEdge e ↔ ∃! d, lab d = e) ∧ T.skewAdjacency = adj P lab := by
  obtain ⟨F, φ, hφ⟩ := exists_triangles P
  have : Finite F := Finite.of_injective (fun f ↦ φ (f, 0)) fun f g h ↦ by simpa using h
  let hF : Fintype F := Fintype.ofFinite F
  let side : F → Fin 3 → E := fun f k ↦ lab (φ (f, k))
  let T : IdealTriangulation (IdealRealization side) F E :=
    { side := side
      finite_faces := this
      side_surjective := fun e ↦ by
        obtain ⟨d, rfl⟩ := hs e
        exact ⟨(φ.symm d).1, (φ.symm d).2, by simp [side]⟩
      side_le_two := fun p q r hpq hqr ↦ by
        rcases (hlab _ _).1 hpq with h | h <;> rcases (hlab _ _).1 hqr with h' | h'
        · exact .inl (φ.injective h.symm)
        · exact .inl (φ.injective h.symm)
        · exact .inr (.inl (φ.injective h'.symm))
        · exact .inr (.inr (φ.injective (by simpa [h, P.tw_tw] using h'.symm)))
      toHomeomorph := Homeomorph.refl _ }
  have hbd (e : E) : T.IsBoundaryEdge e ↔ ∃! d, lab d = e :=
    φ.existsUnique_congr_right (q := fun d ↦ lab d = e)
  have hbd' (b : D) (hb : P.tw b = b) :
      T.IsBoundaryEdge (T.side (φ.symm b).1 (φ.symm b).2) := by
    rw [hbd]
    simpa [T, side] using (hlab.existsUnique_iff b).2 hb
  have hglue (p q : F × Fin 3) :
      CornerGlued side p q ↔ P.tw (φ p) ≠ φ p ∧ φ q = P.rot (φ p) := by
    have hq : φ q = P.nx (φ (q.1, q.2 + 2)) := by
      rw [← hφ, fin_three_add_two_add_one']
    rw [CornerGlued, hlab, hq, rot, P.nx.apply_eq_iff_eq, ← φ.injective.ne_iff]
    grind
  have hreach {n : ℕ} {d b : D} (h : P.Reach n d b) :
      T.vertex (φ.symm d).1 (φ.symm d).2 = T.vertex (φ.symm b).1 (φ.symm b).2 := by
    induction h with
    | base _ => rfl
    | step hd _ ih => exact (Quot.sound ((hglue _ _).2 (by simpa using hd))).trans ih
  refine ⟨IdealRealization side, inferInstance, F, hF, T, fun v ↦ ?_, fun x ↦ ?_, hbd, ?_⟩
  · obtain ⟨f, k, rfl⟩ := T.exists_vertex_eq v
    obtain ⟨b, n, hb⟩ := hP (φ (f, k))
    exact ⟨_, _, hbd' b hb.bdry, .inl (by simpa using (hreach hb).symm)⟩
  · obtain ⟨f, y, hy⟩ := T.exists_faceMap_eq x
    have hsub {f : F} {y : IdealRealization side} (hy : y ∈ T.faceSet f)
        (hC : y ∈ connectedComponent x) : T.faceSet f ⊆ connectedComponent x := by
      rw [connectedComponent_eq hC]
      exact (T.isPreconnected_faceSet f).subset_connectedComponent hy
    have hmeet {f g : F} {s : Set (IdealRealization side)} (hs : s.Nonempty)
        (hf : s ⊆ T.faceSet f) (hg : s ⊆ T.faceSet g) :
        T.faceSet f ⊆ connectedComponent x ↔ T.faceSet g ⊆ connectedComponent x := by
      obtain ⟨y, hy⟩ := hs
      exact ⟨fun h ↦ hsub (hg hy) (h (hf hy)), fun h ↦ hsub (hf hy) (h (hg hy))⟩
    have hconn {d b : D} (h : P.Conn d b) : T.faceSet (φ.symm d).1 ⊆ connectedComponent x ↔
        T.faceSet (φ.symm b).1 ⊆ connectedComponent x := by
      induction h with
      | rel d b h =>
        rcases h with rfl | rfl
        · have h := hφ (φ.symm d)
          rw [φ.apply_symm_apply, ← φ.eq_symm_apply] at h
          rw [← h]
        · refine hmeet (T.edgeSet_nonempty (lab d)) ?_ ?_
          · simpa [T, side] using T.edgeSet_side_subset_faceSet (φ.symm d).1 (φ.symm d).2
          · simpa [T, side, hlab.lab_tw] using
              T.edgeSet_side_subset_faceSet (φ.symm (P.tw d)).1 (φ.symm (P.tw d)).2
      | refl d => exact .rfl
      | symm d b _ ih => exact ih.symm
      | trans d b c _ _ ih ih' => exact ih.trans ih'
    obtain ⟨b, b', hne, hb, hb', h, h'⟩ := h2 (φ (f, 0))
    have hf : T.faceSet f ⊆ connectedComponent x := hsub ⟨y, hy⟩ mem_connectedComponent
    have hmem {b : D} (h : P.Conn (φ (f, 0)) b) :
        T.vertex (φ.symm b).1 (φ.symm b).2 ∈ T.vertexSet (connectedComponent x) := by
      refine ⟨_, _, ?_, rfl⟩
      rw [Set.inter_eq_left.2 ((hconn h).1 (by simpa using hf))]
      exact T.faceSet_nonempty _
    refine ⟨_, hmem h, _, hmem h', T.vertex_ne_of_label (fun p ↦ P.out (φ p)) ?_ ?_⟩
    · intro p q hpq
      obtain ⟨hp, hq⟩ := (hglue p q).1 hpq
      exact (hq ▸ hP.out_rot hp).symm
    · simpa [out_of_bdry hb, out_of_bdry hb'] using hne
  · ext i j
    change Surface.skewAdjacency side i j = _
    rw [Surface.skewAdjacency, adj, Matrix.of_apply, Matrix.of_apply, ← φ.sum_comp,
      Fintype.sum_prod_type]
    simp [← hφ, side]

end Triangulation

/-! ### The two notions -/

/-- A published exchange matrix of a marked surface is of surface type. -/
theorem surfaceType_of_isMarkedSurfaceMatrix {n : Type u} {A : Matrix n n ℤ}
    (h : Published2.Cluster.IsMarkedSurfaceMatrix A) : SurfaceType.{uD, uE, u} A := by
  classical
  obtain ⟨S, _, F, E, _, _, T, e, hT, h2, hA⟩ := h
  let lab : F × Fin 3 → E := fun p ↦ T.side p.1 p.2
  have hP := noPuncture_ofSide T.side T.side_le_two (T.exists_boundary_end_of_isBoundaryVertex hT)
  have hB : (ofSide T.side T.side_le_two).TwoBdry := twoBdry_ofSide _ _ hP fun f ↦ by
    obtain ⟨g, g', k, l, hg, hg', hne⟩ := T.exists_vertex_ne_of_nontrivial_vertexSet h2 f
    exact ⟨g, g', k, l, hg, hg', fun h ↦ hne (T.vertex_eq_vertex_iff.2 h)⟩
  have hlab : IsLabelling (ofSide T.side T.side_le_two) lab := fun d e ↦ by
    refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hne ↦ ?_, ?_⟩
    · exact (sideTwin_eq_of T.side T.side_le_two hne h.symm).symm
    · rintro (rfl | rfl)
      · rfl
      · exact (side_sideTwin T.side d).symm
  refine ⟨ULift (F × Fin 3), inferInstance, inferInstance, ULift E, inferInstance, _, _,
    noPuncture_rename Equiv.ulift.symm hP, twoBdry_rename Equiv.ulift.symm hB,
    isLabelling_rename Equiv.ulift.symm hlab Equiv.ulift.symm,
    .trans ?_ (sameExchangeType_rename Equiv.ulift.symm lab Equiv.ulift.symm)⟩
  refine sameExchangeType_of_bijective e e.bijective _ _ fun a b ↦ ?_
  have h := congrFun (congrFun hA (e a)) (e b)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply] at h
  rw [h]
  change adj _ lab _ _ = Surface.skewAdjacency T.side _ _
  rw [adj, Surface.skewAdjacency, Matrix.of_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rfl

/-- **The two notions of surface type agree**: a square matrix has the exchange type of a
triangulated marked surface in the published sense exactly when it has finitely many rows and is of
surface type in the combinatorial sense.  The latter also holds for some infinite matrices with
only finitely many entries different from zero. -/
theorem hasMarkedSurfaceType_iff {n : Type u} [DecidableEq n] (A : Matrix n n ℤ) :
    Published2.Cluster.HasMarkedSurfaceType A ↔ Finite n ∧ SurfaceType.{uD, uE, u} A := by
  classical
  constructor
  · rintro ⟨B, hB, h⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨S, _, F, E, _, _, T, e, -⟩ := h
      have := T.finite_edges
      exact .of_equiv _ e.symm
    · obtain ⟨D, _, _, E, _, P, lab, hP, h2, hlab, hS⟩ :=
        surfaceType_of_isMarkedSurfaceMatrix.{uD, uE, u} h
      exact ⟨D, _, inferInstance, E, _, P, lab, hP, h2, hlab, hB.trans hS⟩
  · rintro ⟨hn, D, _, _, E, _, P, lab, hP, h2, hlab, hA⟩
    have hE : Finite E := by
      obtain ⟨e, -⟩ := id hA
      have h1 : {i | ¬ ∃! d, lab d = i}.Finite := Finite.of_equiv n e
      refine Set.finite_univ_iff.1 ((h1.union (Set.finite_range lab)).subset fun i _ ↦ ?_)
      by_cases hi : ∃! d, lab d = i
      · exact .inr hi.exists
      · exact .inl hi
    obtain ⟨b, ⟨f⟩⟩ := Finite.exists_equiv_fin E
    let g := Fintype.equivFin D
    have hlab₁ := isLabelling_rename g hlab f
    have hA₂ := (hA.trans (sameExchangeType_rename g lab f)).trans
      (sameExchangeType_squareLab hlab₁)
    obtain ⟨S, _, F, hF, T, hT, hV, hbd, hadj⟩ := exists_triangulation
      (noPuncture_addSquares (noPuncture_rename g hP)) (twoBdry_addSquares (twoBdry_rename g h2))
      (isLabelling_squareLab hlab₁) surjective_squareLab
    obtain ⟨e, -⟩ := id hA₂
    refine ⟨_, hA₂.trans (sameExchangeType_reindex e.symm _), S, _, F, _, hF, inferInstance, T,
      e.trans (Equiv.subtypeEquivRight fun i ↦ not_congr (hbd i).symm), hT, hV, ?_⟩
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_trans_apply, e.symm_symm, e.apply_symm_apply,
      e.apply_symm_apply]
    exact (congrFun (congrFun hadj i.1) j.1).symm

end Published2.Links.ClusterSurfaceType
