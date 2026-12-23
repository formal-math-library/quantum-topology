/-
The pieces in a disc of membrane foams and of their stacks.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.LinkPoly.FoamEvaluation.Membrane
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackEmbedded

/-!
# What elementary foams have inside a disc

A membrane foam whose membrane lies in a disc is walls outside the disc.  What it has inside
depends only on the segments of the two webs in the disc, so it is the same piece whatever lies
outside; stacking keeps both properties.

* `FoamCat.localPieces`: the triangles of a foam over a disc.
* `FoamCat.IsWallsOutside`: the other triangles are the walls.
* `FoamCat.isRealizedBy_of_localPieces`: then the foam is that piece and walls.
* `FoamCat.IsPolygonShaped.isWallsOutside`, `FoamCat.IsPolygonShaped.localPieces_congr`: membrane
  foams.
* `FoamCat.IsWallsOutside.stack`, `FoamCat.localPieces_stack`: stacks.
-/

namespace FoamCat

open GlFoam GlFoam.Triangulation

variable {Γ Γ' Γ'' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- The triangles of a foam with all vertices over the set, in all cyclic numberings, with their
thicknesses. -/
def localPieces (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') :
    Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) :=
  {p | ∃ t r, (∀ i, (W.vertex t i).1 ∈ U) ∧ p.1 = (fun i => W.vertex t (i + r)) ∧
    p.2 = W.thickness (W.toFoam.facet t)}

/-- The segments of a web with an end off the set. -/
def outerSegments (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {s | ∃ e, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) ∧ s = (Γ.tail e, Γ.head e)}

/-- The triangles with a vertex off the set lie in the walls over what the segments of the bottom
web with an end off the set have outside its interior, and the walls are covered over the
complement of the set. -/
structure IsWallsOutside (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') : Prop where
  /-- The triangles that leave the set lie in the walls. -/
  subset_walls : ∀ t, (∃ i, (W.vertex t i).1 ∉ U) → convexHull ℝ (Set.range (W.vertex t)) ⊆
    ((⋃ s ∈ outerSegments U Γ, segment ℝ s.1 s.2) \ interior U) ×ˢ Set.Icc (0 : ℝ) 1
  /-- The walls are covered. -/
  walls_subset : (webSupport Γ \ U) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ foamSupport W

/-- An undecorated foam that is walls outside is realised by a piece without dots made of its
triangles inside. -/
theorem isRealizedBy_of_localPieces {N : ℕ} (T : LocalTerm N) {W : FoamBetween Γ Γ'}
    (hdots : T.dots = []) (hpieces : T.pieces = localPieces U W) (hwall : IsWallsOutside U W)
    (hone : IsUndecorated W) : T.IsRealizedBy U W := by
  refine ⟨hpieces, fun t ht => (hwall.subset_walls t ht).trans (Set.prod_mono ?_ subset_rfl),
    hwall.walls_subset, by simp [hdots], ?_⟩
  · refine Set.sdiff_subset_sdiff_left (Set.iUnion₂_subset ?_)
    rintro _ ⟨e, -, rfl⟩
    exact fun x hx => Set.mem_iUnion.2 ⟨e, hx⟩
  rw [hdots]
  refine ⟨Fin.elim0, fun k => k.elim0, fun f => ?_⟩
  rw [hone f]
  simp

/-- Each segment is over the set with both ends, or misses its interior with its middle or both
ends off the set. -/
def IsClearOutside (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Prop :=
  ∀ e, (Γ.tail e ∈ U ∧ Γ.head e ∈ U) ∨ (segment ℝ (Γ.tail e) (Γ.head e) ∩ interior U = ∅ ∧
    ((1 / 2 : ℝ) • (Γ.tail e + Γ.head e) ∉ U ∨ Γ.tail e ∉ U ∧ Γ.head e ∉ U))

/-- The segments of a web with both ends in the set, with their thicknesses. -/
def innerSegments (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℕ) :=
  {s | ∃ e, Γ.tail e ∈ U ∧ Γ.head e ∈ U ∧ s = (Γ.tail e, Γ.head e, Γ.thickness e)}

/-- Webs with the same segments with an end off a convex set have the same points off it. -/
theorem mem_support_sdiff (hU : Convex ℝ U) (hsame : outerSegments U Γ = outerSegments U Γ')
    {x : ℝ × ℝ} (hx : x ∈ webSupport Γ \ U) : x ∈ webSupport Γ' \ U := by
  obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx.1
  have hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U := by
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    exact hx.2 (hU.segment_subset hboth.1 hboth.2 he)
  have hmem : (Γ.tail e, Γ.head e) ∈ outerSegments U Γ := ⟨e, hout, rfl⟩
  rw [hsame] at hmem
  obtain ⟨e', -, he'⟩ := hmem
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he'
  exact ⟨Set.mem_iUnion.2 ⟨e', by rw [← h₁, ← h₂]; exact he⟩, hx.2⟩

/-- A vertex of a fan is over the segment. -/
theorem collarFan_mem_segment (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) (k : Fin 3) :
    (collarFan a b z z' j k).1 ∈ segment ℝ a b :=
  (wall_proj (subset_convexHull ℝ _ (Set.mem_range_self k))).1

/-- Every triangle of a fan has the middle of the segment and one of its ends. -/
theorem collarFan_middle_end (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) :
    (collarFan a b z z' j 2).1 = (1 / 2 : ℝ) • (a + b) ∧
      ((collarFan a b z z' j 0).1 = a ∨ (collarFan a b z z' j 0).1 = b) := by
  fin_cases j <;> exact ⟨rfl, by first | exact Or.inl rfl | exact Or.inr rfl⟩

/-- A segment in the sense of `IsClearOutside` has all of a fan over the set or is outside. -/
theorem fan_dichotomy (hU : Convex ℝ U) {a b p q : ℝ × ℝ}
    (h : (p ∈ U ∧ q ∈ U) ∨ (segment ℝ p q ∩ interior U = ∅ ∧
      ((1 / 2 : ℝ) • (p + q) ∉ U ∨ p ∉ U ∧ q ∉ U)))
    (hab : (a = p ∧ b = q) ∨ (a = q ∧ b = p)) (z z' : ℝ) (j : Fin 4) :
    ((∀ i, (collarFan a b z z' j i).1 ∈ U) ↔ (p ∈ U ∧ q ∈ U)) ∧
      ((∃ i, (collarFan a b z z' j i).1 ∉ U) → segment ℝ p q ∩ interior U = ∅) := by
  have hseg : segment ℝ a b = segment ℝ p q := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, segment_symm ℝ _ _]
  have all : p ∈ U ∧ q ∈ U → ∀ i, (collarFan a b z z' j i).1 ∈ U := fun hpq i =>
    hU.segment_subset hpq.1 hpq.2 (hseg ▸ collarFan_mem_segment a b z z' j i)
  refine ⟨⟨fun hall => h.elim id fun ⟨_, hout⟩ => False.elim ?_, all⟩, fun ⟨i, hi⟩ =>
    h.elim (fun hpq => absurd (all hpq i) hi) And.left⟩
  obtain ⟨hmid, hend⟩ := collarFan_middle_end a b z z' j
  have h₂ := hall 2
  have h₀ := hall 0
  rw [hmid] at h₂
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hout with hm | ⟨hp, hq⟩
    · exact hm h₂
    · rcases hend with e | e <;> rw [e] at h₀
      exacts [hp h₀, hq h₀]
  · rcases hout with hm | ⟨hp, hq⟩
    · exact hm (by rwa [add_comm] at h₂)
    · rcases hend with e | e <;> rw [e] at h₀
      exacts [hq h₀, hp h₀]

/-- The triangles and thicknesses of the foam are those of walls over the two webs and a fan about
`C` over the polygon `P`, of thickness `m`. -/
structure IsPolygonShaped {n : ℕ} [NeZero n] (W : FoamBetween Γ Γ') (P : Fin n → ℝ × ℝ)
    (C : ℝ × ℝ) (m : ℕ) : Prop where
  /-- A numbering of the triangles gives the vertices and thicknesses. -/
  exists_numbering : ∃ φ : Fin (polygonSize Γ Γ' n) ≃ Fin W.numTriangles, ∀ t,
    W.vertex (φ t) = polygonVertex Γ Γ' P C t ∧
      W.thickness (W.toFoam.facet (φ t)) = polygonLabel Γ Γ' n m t

/-- A polygon step is polygon shaped. -/
theorem isPolygonShaped_polygonStep {n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {m : ℕ}
    (h : IsPolygonStep Γ Γ' m P C) (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) :
    IsPolygonShaped (FoamBetween.polygonStep h D) P C m :=
  ⟨⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- A polygon step with decoration one is undecorated. -/
theorem isUndecorated_polygonStep {n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {m : ℕ}
    (h : IsPolygonStep Γ Γ' m P C) : IsUndecorated (FoamBetween.polygonStep h 1) := by
  intro f
  show (h.foam.facetDecoration h.thickness_membraneFacet 1).decoration f = 1
  unfold Foam.facetDecoration
  dsimp only
  split_ifs with hf
  · subst hf
    have key : ∀ (a : ℕ) (e : a = m), (e.symm ▸ (1 : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) :
        MvPolynomial.symmetricSubalgebra (Fin a) ℤ) = 1 := by
      rintro a rfl; rfl
    exact key _ h.thickness_membraneFacet
  · rfl

namespace IsPolygonShaped

variable {n : ℕ} [NeZero n] {W : FoamBetween Γ Γ'} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {m : ℕ}

/-- **A membrane in the disc leaves walls outside.** -/
theorem isWallsOutside (h : IsPolygonShaped W P C m) (hU : Convex ℝ U)
    (hP : ∀ j, P j ∈ U) (hC : C ∈ U) (hΓ : IsClearOutside U Γ) (hΓ' : IsClearOutside U Γ')
    (hsame : outerSegments U Γ = outerSegments U Γ') : IsWallsOutside U W := by
  obtain ⟨φ, hφ⟩ := h.exists_numbering
  refine ⟨fun t ht => ?_, fun ⟨x, z⟩ ⟨hx, hz⟩ => ?_⟩
  · obtain ⟨t, rfl⟩ := φ.surjective t
    rw [(hφ t).1] at ht ⊢
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
    · rw [polygonVertex_lower] at ht ⊢
      have hd := (fan_dichotomy hU (hΓ e) (Or.inr ⟨rfl, rfl⟩) 0 (1 / 2) j).2 ht
      intro v hv
      obtain ⟨h₁, h₂⟩ := wall_proj hv
      rw [segment_symm] at h₁
      refine ⟨⟨Set.mem_iUnion₂.2 ⟨_, ⟨e, ?_, rfl⟩, h₁⟩, fun hi => ?_⟩, ?_⟩
      · by_contra hboth
        rw [not_or, not_not, not_not] at hboth
        obtain ⟨i, hi⟩ := ht
        exact hi (hU.segment_subset hboth.2 hboth.1 (collarFan_mem_segment _ _ _ _ j i))
      · exact Set.eq_empty_iff_forall_notMem.1 hd _ ⟨h₁, hi⟩
      · rw [segment_eq_Icc (by norm_num)] at h₂
        exact ⟨h₂.1, h₂.2.trans (by norm_num)⟩
    · rw [polygonVertex_upper] at ht ⊢
      have hd := (fan_dichotomy hU (hΓ' e) (Or.inl ⟨rfl, rfl⟩) 1 (1 / 2) j).2 ht
      intro v hv
      obtain ⟨h₁, h₂⟩ := wall_proj hv
      refine ⟨?_, ?_⟩
      · rw [hsame]
        refine ⟨Set.mem_iUnion₂.2 ⟨_, ⟨e, ?_, rfl⟩, h₁⟩, fun hi =>
          Set.eq_empty_iff_forall_notMem.1 hd _ ⟨h₁, hi⟩⟩
        by_contra hboth
        rw [not_or, not_not, not_not] at hboth
        obtain ⟨i, hi⟩ := ht
        exact hi (hU.segment_subset hboth.1 hboth.2 (collarFan_mem_segment _ _ _ _ j i))
      · rw [segment_symm, segment_eq_Icc (by norm_num)] at h₂
        exact ⟨le_trans (by norm_num) h₂.1, h₂.2⟩
    · rw [polygonVertex_membrane] at ht
      obtain ⟨i, hi⟩ := ht
      fin_cases i
      exacts [absurd (hP j) hi, absurd (hP (j + 1)) hi, absurd hC hi]
  · have cover : ∀ t, (x, z) ∈ convexHull ℝ (Set.range (polygonVertex Γ Γ' P C t)) →
        (x, z) ∈ foamSupport W := fun t ht => Set.mem_iUnion.2 ⟨φ t, by rwa [(hφ t).1]⟩
    by_cases hlow : z ≤ 1 / 2
    · obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx.1
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ.head e) (Γ.tail e) 0
        (1 / 2) (show (x, z) ∈ _ from ⟨by rwa [segment_symm],
          by rw [segment_eq_Icc (by norm_num)]; exact ⟨hz.1, hlow⟩⟩))
      exact cover _ (by rwa [polygonVertex_lower (Γ := Γ) (Γ' := Γ') (P := P) (C := C) e j])
    · have hx' := mem_support_sdiff hU hsame hx
      obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx'.1
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ'.tail e) (Γ'.head e) 1
        (1 / 2) (show (x, z) ∈ _ from ⟨he, by
          rw [segment_symm, segment_eq_Icc (by norm_num)]
          exact ⟨(not_le.1 hlow).le, hz.2⟩⟩))
      exact cover _ (by rwa [polygonVertex_upper (Γ := Γ) (Γ' := Γ') (P := P) (C := C) e j])

/-- The pieces of a membrane foam in one of two pairs of webs that agree inside are among those of
the other. -/
theorem localPieces_subset (h : IsPolygonShaped W P C m) {W' : FoamBetween Δ Δ'}
    (h' : IsPolygonShaped W' P C m) (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ)
    (hΓ' : IsClearOutside U Γ') (hbot : innerSegments U Γ ⊆ innerSegments U Δ)
    (htop : innerSegments U Γ' ⊆ innerSegments U Δ') :
    localPieces U W ⊆ localPieces U W' := by
  obtain ⟨φ, hφ⟩ := h.exists_numbering
  obtain ⟨ψ, hψ⟩ := h'.exists_numbering
  have pick : ∀ (t' : Fin (polygonSize Δ Δ' n)) (r : Fin 3) (p : (Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)
      (t : Fin (polygonSize Γ Γ' n)), polygonVertex Δ Δ' P C t' = polygonVertex Γ Γ' P C t →
      polygonLabel Δ Δ' n m t' = polygonLabel Γ Γ' n m t →
      (∀ i, (W.vertex (φ t) i).1 ∈ U) → p.1 = (fun i => W.vertex (φ t) (i + r)) →
      p.2 = W.thickness (W.toFoam.facet (φ t)) → p ∈ localPieces U W' := by
    intro t' r p t hv hl hall h₁ h₂
    have ev : W'.vertex (ψ t') = W.vertex (φ t) := by rw [(hψ t').1, hv, (hφ t).1]
    exact ⟨ψ t', r, by rwa [ev], by rwa [ev], by rw [h₂, (hψ t').2, hl, (hφ t).2]⟩
  rintro p ⟨t, r, hall, h₁, h₂⟩
  obtain ⟨t, rfl⟩ := φ.surjective t
  have hall' := hall
  rw [(hφ t).1] at hall'
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonVertex_lower] at hall'
    obtain ⟨hp, hq⟩ := (fan_dichotomy hU (hΓ e) (Or.inr ⟨rfl, rfl⟩) 0 (1 / 2) j).1.1 hall'
    obtain ⟨e', -, -, he⟩ := hbot ⟨e, hp, hq, rfl⟩
    obtain ⟨et, eh, eth⟩ : Γ.tail e = Δ.tail e' ∧ Γ.head e = Δ.head e' ∧
        Γ.thickness e = Δ.thickness e' := by simpa [Prod.ext_iff] using he
    refine pick (polygonLower Δ Δ' n (e', j)) r p _ ?_ ?_ hall h₁ h₂
    · rw [polygonVertex_lower, polygonVertex_lower, et, eh]
    · rw [polygonLabel_lower, polygonLabel_lower, eth]
  · rw [polygonVertex_upper] at hall'
    obtain ⟨hp, hq⟩ := (fan_dichotomy hU (hΓ' e) (Or.inl ⟨rfl, rfl⟩) 1 (1 / 2) j).1.1 hall'
    obtain ⟨e', -, -, he⟩ := htop ⟨e, hp, hq, rfl⟩
    obtain ⟨et, eh, eth⟩ : Γ'.tail e = Δ'.tail e' ∧ Γ'.head e = Δ'.head e' ∧
        Γ'.thickness e = Δ'.thickness e' := by simpa [Prod.ext_iff] using he
    refine pick (polygonUpper Δ Δ' n (e', j)) r p _ ?_ ?_ hall h₁ h₂
    · rw [polygonVertex_upper, polygonVertex_upper, et, eh]
    · rw [polygonLabel_upper, polygonLabel_upper, eth]
  · exact pick (polygonMembrane Δ Δ' j) r p _
      (by rw [polygonVertex_membrane, polygonVertex_membrane])
      (by rw [polygonLabel_membrane, polygonLabel_membrane]) hall h₁ h₂

/-- **The piece of a membrane foam depends only on the webs inside.** -/
theorem localPieces_congr (h : IsPolygonShaped W P C m) {W' : FoamBetween Δ Δ'}
    (h' : IsPolygonShaped W' P C m) (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ)
    (hΓ' : IsClearOutside U Γ') (hΔ : IsClearOutside U Δ) (hΔ' : IsClearOutside U Δ')
    (hbot : innerSegments U Γ = innerSegments U Δ)
    (htop : innerSegments U Γ' = innerSegments U Δ') : localPieces U W = localPieces U W' :=
  (h.localPieces_subset h' hU hΓ hΓ' hbot.le htop.le).antisymm
    (h'.localPieces_subset h hU hΔ hΔ' hbot.ge htop.ge)

end IsPolygonShaped

section Stack

variable (F : FoamBetween Γ Γ') (G : FoamBetween Γ' Γ'')

/-- The thickness of a stacked triangle of the lower foam. -/
theorem stackLabel_left (u : Fin F.numTriangles) :
    (F.stack G).thickness ((F.stack G).toFoam.facet (Fin.castAdd G.numTriangles u)) =
      F.thickness (F.toFoam.facet u) := by
  show F.stackLabel G _ = _
  rw [FoamBetween.stackLabel, Fin.append_left]

/-- The thickness of a stacked triangle of the upper foam. -/
theorem stackLabel_right (u : Fin G.numTriangles) :
    (F.stack G).thickness ((F.stack G).toFoam.facet (Fin.natAdd F.numTriangles u)) =
      G.thickness (G.toFoam.facet u) := by
  show F.stackLabel G _ = _
  rw [FoamBetween.stackLabel, Fin.append_right]

/-- The pieces of a stack: those of the two foams, squeezed. -/
theorem localPieces_stack : localPieces U (F.stack G) =
    (fun p => (fun i => lowerHalf (p.1 i), p.2)) '' localPieces U F ∪
      (fun p => (fun i => upperHalf (p.1 i), p.2)) '' localPieces U G := by
  ext ⟨v, l⟩
  constructor
  · rintro ⟨t, r, hall, h₁, h₂⟩
    change Fin (F.numTriangles + G.numTriangles) at t
    refine Fin.addCases (motive := fun t => (∀ i, ((F.stack G).vertex t i).1 ∈ U) →
      v = (fun i => (F.stack G).vertex t (i + r)) →
      l = (F.stack G).thickness ((F.stack G).toFoam.facet t) → _) (fun u hall h₁ h₂ => ?_)
      (fun u hall h₁ h₂ => ?_) t hall h₁ h₂
    · have ev : (F.stack G).vertex (Fin.castAdd G.numTriangles u) =
          fun k => lowerHalf (F.vertex u k) := F.stackVertex_castAdd G u
      refine Or.inl ⟨(fun i => F.vertex u (i + r), F.thickness (F.toFoam.facet u)),
        ⟨u, r, fun i => by simpa [ev, lowerHalf] using hall i, rfl, rfl⟩, ?_⟩
      rw [h₁, h₂, ev]
      exact Prod.ext rfl (stackLabel_left F G u).symm
    · have ev : (F.stack G).vertex (Fin.natAdd F.numTriangles u) =
          fun k => upperHalf (G.vertex u k) := F.stackVertex_natAdd G u
      refine Or.inr ⟨(fun i => G.vertex u (i + r), G.thickness (G.toFoam.facet u)),
        ⟨u, r, fun i => by simpa [ev, upperHalf] using hall i, rfl, rfl⟩, ?_⟩
      rw [h₁, h₂, ev]
      exact Prod.ext rfl (stackLabel_right F G u).symm
  · rintro (⟨⟨v', l'⟩, ⟨u, r, hall, h₁, h₂⟩, he⟩ | ⟨⟨v', l'⟩, ⟨u, r, hall, h₁, h₂⟩, he⟩) <;>
      simp only [Prod.mk.injEq] at he h₁ h₂ <;> obtain ⟨rfl, rfl⟩ := he <;> subst h₁ h₂
    · refine ⟨Fin.castAdd G.numTriangles u, r, fun i => ?_, ?_, (stackLabel_left F G u).symm⟩
      · simpa [F.stackVertex_castAdd G u, FoamBetween.stack, lowerHalf] using hall i
      · exact funext fun i => (congrFun (F.stackVertex_castAdd G u) _).symm
    · refine ⟨Fin.natAdd F.numTriangles u, r, fun i => ?_, ?_, (stackLabel_right F G u).symm⟩
      · simpa [F.stackVertex_natAdd G u, FoamBetween.stack, upperHalf] using hall i
      · exact funext fun i => (congrFun (F.stackVertex_natAdd G u) _).symm

variable {F G}

/-- **Stacks of foams that are walls outside are walls outside.** -/
theorem IsWallsOutside.stack (hU : Convex ℝ U) (hF : IsWallsOutside U F)
    (hG : IsWallsOutside U G) (hsame : outerSegments U Γ = outerSegments U Γ') :
    IsWallsOutside U (F.stack G) := by
  have hull : ∀ (f : Space →ᵃ[ℝ] Space) (v : Fin 3 → Space),
      convexHull ℝ (Set.range fun k => f (v k)) = f '' convexHull ℝ (Set.range v) := fun f v => by
    rw [AffineMap.image_convexHull, ← Set.range_comp]; rfl
  refine ⟨fun t ht => ?_, fun ⟨x, z⟩ ⟨hx, hz⟩ => ?_⟩
  · change Fin (F.numTriangles + G.numTriangles) at t
    induction t using Fin.addCases with
    | left u =>
      have ev : (F.stack G).vertex (Fin.castAdd G.numTriangles u) =
          fun k => lowerHalfMap (F.vertex u k) := by
        funext k
        rw [lowerHalfMap_apply]
        exact congrFun (F.stackVertex_castAdd G u) k
      rw [ev, hull]
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h₁, h₂⟩ := hF.subset_walls u (by
        obtain ⟨i, hi⟩ := ht
        exact ⟨i, by simpa [ev, lowerHalfMap_apply, lowerHalf] using hi⟩) hw
      rw [lowerHalfMap_apply]
      exact ⟨h₁, by show 0 ≤ w.2 / 2; linarith [h₂.1], by show w.2 / 2 ≤ 1; linarith [h₂.2]⟩
    | right u =>
      have ev : (F.stack G).vertex (Fin.natAdd F.numTriangles u) =
          fun k => upperHalfMap (G.vertex u k) := by
        funext k
        rw [upperHalfMap_apply]
        exact congrFun (F.stackVertex_natAdd G u) k
      rw [ev, hull]
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h₁, h₂⟩ := hG.subset_walls u (by
        obtain ⟨i, hi⟩ := ht
        exact ⟨i, by simpa [ev, upperHalfMap_apply, upperHalf] using hi⟩) hw
      rw [upperHalfMap_apply]
      refine ⟨hsame ▸ h₁, ?_, ?_⟩
      · show 0 ≤ (w.2 + 1) / 2; linarith [h₂.1]
      · show (w.2 + 1) / 2 ≤ 1; linarith [h₂.2]
  · have hx' := mem_support_sdiff hU hsame hx
    by_cases hlow : z ≤ 1 / 2
    · obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hF.walls_subset
        (show (x, 2 * z) ∈ _ from ⟨hx, by show 0 ≤ 2 * z; linarith [hz.1],
          by show 2 * z ≤ 1; linarith⟩))
      refine Set.mem_iUnion.2 ⟨Fin.castAdd G.numTriangles u, ?_⟩
      show (x, z) ∈ convexHull ℝ (Set.range (F.stackVertex G _))
      rw [F.stackVertex_castAdd G u]
      simp only [← lowerHalfMap_apply]
      rw [hull]
      exact ⟨_, hu, by simp [lowerHalfMap_apply, lowerHalf]⟩
    · obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hG.walls_subset
        (show (x, 2 * z - 1) ∈ _ from ⟨hx', by show 0 ≤ 2 * z - 1; linarith,
          by show 2 * z - 1 ≤ 1; linarith [hz.2]⟩))
      refine Set.mem_iUnion.2 ⟨Fin.natAdd F.numTriangles u, ?_⟩
      show (x, z) ∈ convexHull ℝ (Set.range (F.stackVertex G _))
      rw [F.stackVertex_natAdd G u]
      simp only [← upperHalfMap_apply]
      rw [hull]
      exact ⟨_, hu, by simp [upperHalfMap_apply, upperHalf]⟩

end Stack

end FoamCat
