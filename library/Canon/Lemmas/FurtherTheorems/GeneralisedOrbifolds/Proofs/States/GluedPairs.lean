/-
The pairs of linear maps of glued triangulated bordisms.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.BordismPairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Independence
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Values

/-!
# Pairs of glued bordisms

Let a triangulated bordism be glued from two.  Its weightings and the weights of its vertices are
made of those of the pieces, so the pair of linear maps of a coloured system is the composite of the
pairs of the pieces.  So pairs of classes of bordisms compose, and those of a composite class are
composites of pairs for every triangulation of the surface in the middle.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.obj_eq_of_hasSmoothEnds`: smooth ends determine the colours of
  the triangles of the ends.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isCentreWeighting_glue`,
  `FurtherTheorems.GeneralisedOrbifolds.systemFactor_glue`: the weights of a glued bordism.
* `FurtherTheorems.GeneralisedOrbifolds.IsGluedData.isStrandPair`: the pair of a glued system.
* `FurtherTheorems.GeneralisedOrbifolds.comp_mem_bordismPairs`: pairs compose.
* `FurtherTheorems.GeneralisedOrbifolds.exists_cut_bordismPairs`: pairs can be cut.
-/

open Set Function CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject DefectTQFT.TetraSystem FieldTheoryResults.Orbifold DGGPR
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-! ### The colours of the triangles -/

section Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Faces

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}
  {d : (orbifoldSystem t).DualData C}

/-- A triangle has one colour. -/
theorem obj_eq_of_face_eq {a b : Fin (orbifoldSystem t).card × Fin 4}
    (h : (orbifoldTet t a.1).face a.2.rev = (orbifoldTet t b.1).face b.2.rev) :
    d.obj a = d.obj b := by
  by_cases hne : orbifoldTet t b.1 = orbifoldTet t a.1
  · obtain ⟨a, i⟩ := a
    obtain ⟨b, j⟩ := b
    obtain rfl := (orbifoldTet t).injective hne
    obtain rfl : i = j := Fin.rev_injective (face_injective t.toTriangulation h)
    rfl
  · exact d.obj_mate a b ((mate_orbifoldSystem t a b).2 ⟨hne, h.symm⟩)

end Faces

variable {S S' : BordismB.ExtendedSurface}
  {W : BordismB S.surface S'.surface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface} {t : BordismTriangulation W τ τ'}
  {d : (orbifoldSystem t).DualData C} {M₀ : τ.toTriangulation.Simplex 2 → C}
  {M₁ : τ'.toTriangulation.Simplex 2 → C}

/-- **Smooth ends determine the colours of the triangles of the ends.** -/
theorem obj_eq_of_hasSmoothEnds
    (hd : HasSmoothEnds (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁) (V := W) d) :
    (∀ a r, ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.inVertex → d.obj a = M₀ r) ∧
      ∀ a r, ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.outVertex → d.obj a = M₁ r := by
  have hne : ∀ x y, W.inCollar x ≠ W.outCollar y := fun x y e =>
    disjoint_left.1 W.disjoint_range ⟨x, rfl⟩ ⟨y, e.symm⟩
  constructor <;> intro a r hr
  · obtain ⟨g, -, -, hface, hline⟩ := exists_endGerm t t.strictMono_inVertex (incl := W.inEnd)
      (fun y y' h => t.inVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h) hr
    have h : (orbifoldSystem t).legPoint a 1 =
        W.inCollar (Manifold.halfLineMk 0, triangleLine r 0) :=
      (legPoint_one a).trans (hface.self_of_nhds.trans (congrArg W.inEnd hline.self_of_nhds))
    rcases hd.marksMatch.free a ((mate_orbifoldSystem_eq_none_iff t a).2
      (hr ▸ Or.inl ⟨r.1, r.2.1, rfl⟩)) with ⟨_, ⟨r', rfl⟩, hc, -, hf⟩ | ⟨p, -, -, -, hf⟩
    · have := W.injective_inCollar (h.symm.trans (congrArg Bundle.TotalSpace.proj hf))
      obtain rfl := triangleLine_zero_injective (congrArg Prod.snd this)
      exact hc.symm
    · exact absurd (h.symm.trans (congrArg Bundle.TotalSpace.proj hf)) (hne _ _)
  · obtain ⟨g, -, -, hface, hline⟩ := exists_endGerm t t.strictMono_outVertex (incl := W.outEnd)
      (fun y y' h => t.outVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h) hr
    have h : (orbifoldSystem t).legPoint a 1 =
        W.outCollar (Manifold.halfLineMk 0, triangleLine r 0) :=
      (legPoint_one a).trans (hface.self_of_nhds.trans (congrArg W.outEnd hline.self_of_nhds))
    rcases hd.marksMatch.free a ((mate_orbifoldSystem_eq_none_iff t a).2
      (hr ▸ Or.inr ⟨r.1, r.2.1, rfl⟩)) with ⟨p, -, -, -, hf⟩ | ⟨_, ⟨r', rfl⟩, hc, -, hf⟩
    · exact absurd (h.symm.trans (congrArg Bundle.TotalSpace.proj hf)).symm (hne _ _)
    · have := W.injective_outCollar (h.symm.trans (congrArg Bundle.TotalSpace.proj hf))
      obtain rfl := triangleLine_zero_injective (congrArg Prod.snd this)
      exact hc.symm

end Ends

/-! ### Weights -/

section Weights

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

/-- The boundary of a triangulation with full ends, in the reversed order. -/
theorem exists_isBoundaryVertexSet_reversed (ht : t.IsFull) :
    ∃ B, IsBoundaryVertexSet (m := 2) (reversed t.toTriangulation) B := by
  obtain ⟨B, hB⟩ : ∃ B, IsBoundaryVertexSet (m := 2) t.toTriangulation B :=
    ⟨_, isBoundaryVertexSet_range (boundary_eq_endsCollar W) ht.toFullEnds.injective_endsVertex
      ht.toFullEnds.image_endsVertex_mem_iff ht.toFullEnds.apply_endsVertex⟩
  refine ⟨B.map Fin.revPerm.toEmbedding, fun y => (hB (TriangulationB.reindexHomeomorph
    t.toTriangulation.faces (Fin.revPerm : Equiv.Perm _) y)).trans ⟨fun h i hi => ?_,
      fun h i hi => ?_⟩⟩
  · exact Finset.mem_map.2 ⟨i.rev, h _ fun e =>
      hi ((congrArg y.1 (Fin.rev_rev i)).symm.trans e), Fin.rev_rev i⟩
  · obtain ⟨j, hj, e⟩ := Finset.mem_map.1 (h i.rev hi)
    exact Fin.rev_injective e ▸ hj

/-- The simplices of a triangulated bordism are in tetrahedra, also in the reversed order. -/
theorem exists_subset_reversed {s : Finset (Fin (reversed t.toTriangulation).numVertices)}
    (hs : s ∈ (reversed t.toTriangulation).faces) :
    ∃ a, s ⊆ ((Fintype.equivFin ((reversed t.toTriangulation).Simplex 3)).symm a).1 := by
  obtain ⟨σ, hσ⟩ := t.exists_tetrahedron hs
  refine ⟨Fintype.equivFin _ (reversedSimplex σ), ?_⟩
  rw [Equiv.symm_apply_apply]
  intro v hv
  exact Finset.mem_map.2 ⟨v.rev, hσ (Finset.mem_map.2 ⟨v, hv, rfl⟩), Fin.rev_rev v⟩

/-- **The weightings of the system of a triangulated bordism** are the exponents with the dual
weights, in the reversed order. -/
theorem isCentreWeighting_orbifoldSystem_iff (ht : t.IsFull)
    {n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ} :
    IsCentreWeighting (orbifoldSystem t) (fun a => reversedExponent (n (orbifoldTet t a))) ↔
      HasDualWeights t n := by
  obtain ⟨B, hB⟩ := exists_isBoundaryVertexSet_reversed ht
  refine (isWeighting_iff_isCentreWeighting (T := orbifoldSystem t)
    (σ := (Fintype.equivFin ((reversed t.toTriangulation).Simplex 3)).symm) hB (fun _ => rfl)
    fun _ hs => exists_subset_reversed hs).symm.trans ?_
  refine Iff.trans ?_ (isWeighting_reversed_iff t n)
  refine iff_of_eq (congrArg (IsWeighting _) (funext fun s => ?_))
  exact congrArg (fun s => reversedExponent (n (reversedSimplex.symm s)))
    (Equiv.symm_apply_apply _ s)

variable (t) in
/-- **The weights of the vertices of the system of a triangulated bordism.** -/
theorem systemFactor_orbifoldSystem {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ) :
    systemFactor D (orbifoldSystem t) = D.volumeFactor t :=
  (vertexFactor_eq_systemFactor (T := orbifoldSystem t)
    (σ := (Fintype.equivFin ((reversed t.toTriangulation).Simplex 3)).symm) (fun _ => rfl)
    (fun _ hs => exists_subset_reversed hs) D).symm.trans (vertexFactor_reversed t)

end Weights

/-! ### Gluing -/

section Glue

variable {X Y Y' : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X Y} {W₂ : BordismB Y Y'}
  {W : BordismB X Y'} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ₃ : OrderedTriangulation Y'} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃}
  {t : BordismTriangulation W τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂)

/-- A face of the first piece in the glued system. -/
theorem face_tetEquiv_inl (a : Fin (orbifoldSystem t₁).card) (j : Fin 4) :
    ((orbifoldTet t (h.tetEquiv (.inl a))).face j).1 = ((orbifoldTet t₁ a).face j).1.image g₁ := by
  rw [h.orbifoldTet_tetEquiv_inl, face_left]
  rfl

/-- A face of the second piece in the glued system. -/
theorem face_tetEquiv_inr (a : Fin (orbifoldSystem t₂).card) (j : Fin 4) :
    ((orbifoldTet t (h.tetEquiv (.inr a))).face j).1 = ((orbifoldTet t₂ a).face j).1.image g₂ := by
  rw [h.orbifoldTet_tetEquiv_inr, face_right]
  rfl

/-- **Weightings of the pieces glue.** -/
theorem exists_isCentreWeighting_glue {w₁ : Fin (orbifoldSystem t₁).card → Fin 4 → Fin 4 → ℕ}
    {w₂ : Fin (orbifoldSystem t₂).card → Fin 4 → Fin 4 → ℕ}
    (h₁ : IsCentreWeighting (orbifoldSystem t₁) w₁)
    (h₂ : IsCentreWeighting (orbifoldSystem t₂) w₂) :
    ∃ w, (∀ a, w (h.tetEquiv (.inl a)) = w₁ a) ∧ (∀ a, w (h.tetEquiv (.inr a)) = w₂ a) ∧
      IsCentreWeighting (orbifoldSystem t) w := by
  have key : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
      {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')
      (w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ), t.IsFull →
      IsCentreWeighting (orbifoldSystem t) w →
        ∃ n, HasDualWeights t n ∧ ∀ a, reversedExponent (n (orbifoldTet t a)) = w a :=
      fun t w ht hw => by
    have e : ∀ a, reversedExponent (reversedExponent (w ((orbifoldTet t).symm
        (orbifoldTet t a)))) = w a := fun a => by
      rw [reversedExponent_reversedExponent, Equiv.symm_apply_apply]
    exact ⟨fun s => reversedExponent (w ((orbifoldTet t).symm s)),
      (isCentreWeighting_orbifoldSystem_iff ht).1 (by simpa only [e] using hw), e⟩
  obtain ⟨n₁, hn₁, e₁⟩ := key t₁ w₁ h.isFull_left h₁
  obtain ⟨n₂, hn₂, e₂⟩ := key t₂ w₂ h.isFull_right h₂
  obtain ⟨n, hl, hr, hn⟩ := h.exists_hasDualWeights hn₁ hn₂
  refine ⟨_, fun a => ?_, fun a => ?_, (isCentreWeighting_orbifoldSystem_iff h.isFull).2 hn⟩
  · rw [h.orbifoldTet_tetEquiv_inl, hl, e₁]
  · rw [h.orbifoldTet_tetEquiv_inr, hr, e₂]

include h in
/-- The weights of the vertices are multiplicative under gluing. -/
theorem systemFactor_glue {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ) :
    systemFactor D (orbifoldSystem t) =
      systemFactor D (orbifoldSystem t₁) * systemFactor D (orbifoldSystem t₂) := by
  rw [systemFactor_orbifoldSystem t, systemFactor_orbifoldSystem t₁, systemFactor_orbifoldSystem t₂,
    h.volumeFactor_eq]

variable {h}

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory

/-- **A system with strands of a glued bordism** is made of those of the pieces. -/
theorem isGluedData_strandData {d₁ : (orbifoldSystem t₁).DualData D.CrossingObject}
    {d₂ : (orbifoldSystem t₂).DualData D.CrossingObject}
    {d : (orbifoldSystem t).DualData D.CrossingObject} (hd : IsGluedData h d₁ d₂ d)
    {w₁ : Fin (orbifoldSystem t₁).card → Fin 4 → Fin 4 → ℕ}
    {w₂ : Fin (orbifoldSystem t₂).card → Fin 4 → Fin 4 → ℕ}
    {w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ}
    (hl : ∀ a, w (h.tetEquiv (.inl a)) = w₁ a) (hr : ∀ a, w (h.tetEquiv (.inr a)) = w₂ a) :
    IsGluedData h (strandData d₁ w₁) (strandData d₂ w₂) (strandData d w) where
  obj_left a := congrArg (strandLine D).obj (hd.obj_left a)
  obj_right a := congrArg (strandLine D).obj (hd.obj_right a)
  coupon_left a := by
    have e := isStrandArrow_strandData d w (h.tetEquiv (.inl a))
    rw [orbifoldSystem_positive, h.orbifoldTet_tetEquiv_inl,
      h.sign_left (orbifoldTet t₁ a) (h.left (orbifoldTet t₁ a)) rfl, ← orbifoldSystem_positive,
      hl, hd.coupon_left, show (fun j => d.obj (h.tetEquiv (.inl a), j)) = fun j => d₁.obj (a, j)
        from funext fun j => hd.obj_left (a, j)] at e
    exact e.eq (isStrandArrow_strandData d₁ w₁ a)
  coupon_right a := by
    have e := isStrandArrow_strandData d w (h.tetEquiv (.inr a))
    rw [orbifoldSystem_positive, h.orbifoldTet_tetEquiv_inr,
      h.sign_right (orbifoldTet t₂ a) (h.right (orbifoldTet t₂ a)) rfl, ← orbifoldSystem_positive,
      hr, hd.coupon_right, show (fun j => d.obj (h.tetEquiv (.inr a), j)) = fun j => d₂.obj (a, j)
        from funext fun j => hd.obj_right (a, j)] at e
    exact e.eq (isStrandArrow_strandData d₂ w₂ a)

end Strands

end Glue

section GluedEnds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S₁ S₂ S₃ : BordismB.ExtendedSurface}
  {W₁ : BordismB S₁.surface S₂.surface} {W₂ : BordismB S₂.surface S₃.surface}
  {W : BordismB S₁.surface S₃.surface} {τ₁ : OrderedTriangulation S₁.surface}
  {τ₂ : OrderedTriangulation S₂.surface} {τ₃ : OrderedTriangulation S₃.surface}
  {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃}
  {t : BordismTriangulation W τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂} {d₁ : (orbifoldSystem t₁).DualData C}
  {d₂ : (orbifoldSystem t₂).DualData C} {d : (orbifoldSystem t).DualData C}
  {M₁ : τ₁.toTriangulation.Simplex 2 → C} {M₂ : τ₂.toTriangulation.Simplex 2 → C}
  {M₃ : τ₃.toTriangulation.Simplex 2 → C}

/-- **A glued coloured system has smooth ends** when the pieces have them. -/
theorem IsGluedData.hasSmoothEnds (hd : IsGluedData h d₁ d₂ d)
    (e₁ : HasSmoothEnds (S := halfMarked S₁ τ₁ M₁) (S' := halfMarked S₂ τ₂ M₂) (V := W₁) d₁)
    (e₂ : HasSmoothEnds (S := halfMarked S₂ τ₂ M₂) (S' := halfMarked S₃ τ₃ M₃) (V := W₂) d₂) :
    HasSmoothEnds (S := halfMarked S₁ τ₁ M₁) (S' := halfMarked S₃ τ₃ M₃) (V := W) d := by
  refine hasSmoothEnds_halfMarked t (fun c r hr => ?_) fun c r hr => ?_ <;>
    obtain ⟨x, i⟩ := c <;> obtain ⟨a | a, rfl⟩ := h.tetEquiv.surjective x
  · rw [face_tetEquiv_inl, h.inVertex_eq, ← Finset.image_image] at hr
    exact (hd.obj_left (a, i)).trans ((obj_eq_of_hasSmoothEnds e₁).1 _ r
      (Finset.image_injective h.isAmalgam.strictMono₀.injective hr))
  · rw [face_tetEquiv_inr, h.inVertex_eq, ← Finset.image_image] at hr
    obtain ⟨e, he, -⟩ := h.image_eq_image_iff.1 hr.symm
    obtain ⟨u, hu⟩ := τ₁.toTriangulation.nonempty_of_mem r.1 r.2.1
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem t₁.inVertex hu)
    exact absurd hv.symm (h.isFull_left.ne _ _)
  · rw [face_tetEquiv_inl, h.outVertex_eq, ← Finset.image_image] at hr
    obtain ⟨e, -, he⟩ := h.image_eq_image_iff.1 hr
    obtain ⟨u, hu⟩ := τ₃.toTriangulation.nonempty_of_mem r.1 r.2.1
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem t₂.outVertex hu)
    exact absurd hv (h.isFull_right.ne _ _)
  · rw [face_tetEquiv_inr, h.outVertex_eq, ← Finset.image_image] at hr
    exact (hd.obj_right (a, i)).trans ((obj_eq_of_hasSmoothEnds e₂).2 _ r
      (Finset.image_injective h.isAmalgam.strictMono₁.injective hr))

end GluedEnds

/-! ### Pairs -/

section Pairs

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
  {S₁ S₂ S₃ : BordismB.ExtendedSurface} {W₁ : BordismB.ExtendedBordismB S₁ S₂}
  {W₂ : BordismB.ExtendedBordismB S₂ S₃} {W : BordismB.ExtendedBordismB S₁ S₃}
  {τ₁ : OrderedTriangulation S₁.surface} {τ₂ : OrderedTriangulation S₂.surface}
  {τ₃ : OrderedTriangulation S₃.surface} {j₁ : W₁.toBordismB.carrier → W.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → W.toBordismB.carrier}
  {t₁ : BordismTriangulation W₁.toBordismB τ₁ τ₂} {t₂ : BordismTriangulation W₂.toBordismB τ₂ τ₃}
  {t : BordismTriangulation W.toBordismB τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂}
  {d₁ : (orbifoldSystem t₁).DualData D.CrossingObject}
  {d₂ : (orbifoldSystem t₂).DualData D.CrossingObject}
  {d : (orbifoldSystem t).DualData D.CrossingObject}
  {M₁ : τ₁.toTriangulation.Simplex 2 → D.CrossingObject}
  {M₂ : τ₂.toTriangulation.Simplex 2 → D.CrossingObject}
  {M₃ : τ₃.toTriangulation.Simplex 2 → D.CrossingObject}

omit [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C] [IsIdempotentComplete C] in
/-- Factors of a composite. -/
theorem smul_comp_smul {A B E : ModuleCat.{v} k} (x y : k) (f : A ⟶ B) (g : B ⟶ E) :
    (x • f) ≫ (y • g) = (x * y) • f ≫ g := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- **The pair of a glued coloured system is the composite of the pairs of the pieces.** -/
theorem IsGluedData.isStrandPair (hd : IsGluedData h d₁ d₂ d)
    (hG : BordismB.ExtendedBordismB.IsGluing W₁ W₂ W j₁ j₂) {p q}
    (hp : IsStrandPair (S := halfMarked S₁ τ₁ M₁) (S' := halfMarked S₂ τ₂ M₂)
      (V := W₁.toBordismB) Z Z' W₁.weight d₁ p)
    (hq : IsStrandPair (S := halfMarked S₂ τ₂ M₂) (S' := halfMarked S₃ τ₃ M₃)
      (V := W₂.toBordismB) Z Z' W₂.weight d₂ q) :
    IsStrandPair (S := halfMarked S₁ τ₁ M₁) (S' := halfMarked S₃ τ₃ M₃) (V := W.toBordismB) Z Z'
      W.weight d (p.1 ≫ q.1, p.2 ≫ q.2) := by
  obtain ⟨w₁, hw₁, e₁, hf₁, g₁, hg₁, hp⟩ := hp
  obtain ⟨w₂, hw₂, e₂, hf₂, g₂, hg₂, hq⟩ := hq
  obtain ⟨w, hl, hr, hw⟩ := exists_isCentreWeighting_glue h hw₁ hw₂
  have e := hd.hasSmoothEnds (W := W.toBordismB) e₁ e₂
  obtain ⟨f, hf⟩ := HasSmoothEnds.exists_isGraphMap (S := halfMarked S₁ τ₁ M₁)
    (S' := halfMarked S₃ τ₃ M₃) (V := W.toBordismB) Z'.map (isOriented_orbifoldSystem t) e W.weight
  obtain ⟨g, hg⟩ := HasSmoothEnds.exists_isGraphMap (S := strandSurface D (halfMarked S₁ τ₁ M₁))
    (S' := strandSurface D (halfMarked S₃ τ₃ M₃)) (V := W.toBordismB) Z.map
    (isOriented_orbifoldSystem t) (hasSmoothEnds_strandData e w) W.weight
  have hcomp := IsGluedData.graphMap_eq_comp (Z := Z') (R₁ := halfMarked S₁ τ₁ M₁)
    (R₂ := halfMarked S₂ τ₂ M₂) (R₃ := halfMarked S₃ τ₃ M₃) (W₁ := W₁) (W₂ := W₂) (W := W) hG hd
    e₁ e₂ hf₁ hf₂ hf
  have hcomp' := IsGluedData.graphMap_eq_comp (Z := Z) (R₁ := strandSurface D (halfMarked S₁ τ₁ M₁))
    (R₂ := strandSurface D (halfMarked S₂ τ₂ M₂)) (R₃ := strandSurface D (halfMarked S₃ τ₃ M₃))
    (W₁ := W₁) (W₂ := W₂) (W := W) hG (isGluedData_strandData hd hl hr)
    (hasSmoothEnds_strandData e₁ w₁) (hasSmoothEnds_strandData e₂ w₂) hg₁ hg₂ hg
  refine ⟨w, hw, e, hcomp ▸ hf, g, hg, ?_⟩
  rw [hp, hq]
  exact (smul_comp_smul _ _ _ _).trans
    (congrArg₂ (· • ·) (systemFactor_glue h D).symm hcomp'.symm)

include h in
/-- **The pairs of the pieces of a glued triangulated bordism compose to pairs of the whole.** -/
theorem comp_mem_strandPairs (hG : BordismB.ExtendedBordismB.IsGluing W₁ W₂ W j₁ j₂) {p q}
    (hp : p ∈ strandPairs (S := halfMarked S₁ τ₁ M₁) (S' := halfMarked S₂ τ₂ M₂)
      (V := W₁.toBordismB) Z Z' W₁.weight (orbifoldSystem t₁))
    (hq : q ∈ strandPairs (S := halfMarked S₂ τ₂ M₂) (S' := halfMarked S₃ τ₃ M₃)
      (V := W₂.toBordismB) Z Z' W₂.weight (orbifoldSystem t₂)) :
    (p.1 ≫ q.1, p.2 ≫ q.2) ∈ strandPairs (S := halfMarked S₁ τ₁ M₁) (S' := halfMarked S₃ τ₃ M₃)
      (V := W.toBordismB) Z Z' W.weight (orbifoldSystem t) := by
  obtain ⟨d₁, hp⟩ := hp
  obtain ⟨d₂, hq⟩ := hq
  obtain ⟨d, hd⟩ := exists_isGluedData h (obj_eq_of_hasSmoothEnds hp.choose_spec.2.1).2
    (obj_eq_of_hasSmoothEnds hq.choose_spec.2.1).1
  exact ⟨d, hd.isStrandPair hG hp hq⟩

/-- **Pairs of composable classes of bordisms compose.** -/
theorem comp_mem_bordismPairs {M N P : BordismB.ClosedOrientedManifold 2} {f : M ⟶ N} {g : N ⟶ P}
    {a : ColouredSurface D.CrossingObject M} {b : ColouredSurface D.CrossingObject N}
    {c : ColouredSurface D.CrossingObject P} {p q} (hp : p ∈ bordismPairs Z Z' f a b)
    (hq : q ∈ bordismPairs Z Z' g b c) :
    (p.1 ≫ q.1, p.2 ≫ q.2) ∈ bordismPairs Z Z' (f ≫ g) a c := by
  obtain ⟨V₁, t₁, n₁, rfl, ht₁, hp⟩ := hp
  obtain ⟨V₂, t₂, n₂, rfl, ht₂, hq⟩ := hq
  obtain ⟨V, j₁, j₂, hj⟩ := BordismB.exists_isGluing V₁ V₂
  obtain ⟨t, g₁, g₂, h⟩ := exists_isGluedTriangulation hj ht₁ ht₂
  obtain ⟨β, hβ, -⟩ := b.isLagrangian
  let W₁ : BordismB.ExtendedBordismB a.surface b.surface := ⟨V₁, n₁⟩
  let W₂ : BordismB.ExtendedBordismB b.surface c.surface := ⟨V₂, n₂⟩
  let W : BordismB.ExtendedBordismB a.surface c.surface := ⟨V, n₁ + n₂ - β.maslovIndexB
    (V₁.pushLagrangian a.lagrangian) b.lagrangian (V₂.pullLagrangian c.lagrangian)⟩
  exact ⟨V, t, W.weight, (BordismB.Hom.comp_eq_of_isComp ⟨V₁, V₂, V, j₁, j₂, rfl, rfl, rfl,
    hj⟩).symm, h.isFull, comp_mem_strandPairs (W₁ := W₁) (W₂ := W₂) (W := W) (h := h)
      ⟨hj, β, hβ, rfl⟩ hp hq⟩

end Pairs

section Cut

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
  {S₁ S₂ S₃ : BordismB.ExtendedSurface} {W₁ : BordismB.ExtendedBordismB S₁ S₂}
  {W₂ : BordismB.ExtendedBordismB S₂ S₃} {W : BordismB.ExtendedBordismB S₁ S₃}
  {τ₁ : OrderedTriangulation S₁.surface} {τ₂ : OrderedTriangulation S₂.surface}
  {τ₃ : OrderedTriangulation S₃.surface} {j₁ : W₁.toBordismB.carrier → W.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → W.toBordismB.carrier}
  {t₁ : BordismTriangulation W₁.toBordismB τ₁ τ₂} {t₂ : BordismTriangulation W₂.toBordismB τ₂ τ₃}
  {t : BordismTriangulation W.toBordismB τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {M₁ : τ₁.toTriangulation.Simplex 2 → D.CrossingObject}
  {M₃ : τ₃.toTriangulation.Simplex 2 → D.CrossingObject}

/-- **The pairs of a glued triangulated bordism are composites of pairs of the pieces.** -/
theorem exists_comp_eq_of_mem_strandPairs (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂)
    (hG : BordismB.ExtendedBordismB.IsGluing W₁ W₂ W j₁ j₂) {p}
    (hp : p ∈ strandPairs (S := halfMarked S₁ τ₁ M₁) (S' := halfMarked S₃ τ₃ M₃)
      (V := W.toBordismB) Z Z' W.weight (orbifoldSystem t)) :
    ∃ M₂ : τ₂.toTriangulation.Simplex 2 → D.CrossingObject,
      ∃ p₁ ∈ strandPairs (S := halfMarked S₁ τ₁ M₁) (S' := halfMarked S₂ τ₂ M₂)
        (V := W₁.toBordismB) Z Z' W₁.weight (orbifoldSystem t₁),
      ∃ p₂ ∈ strandPairs (S := halfMarked S₂ τ₂ M₂) (S' := halfMarked S₃ τ₃ M₃)
        (V := W₂.toBordismB) Z Z' W₂.weight (orbifoldSystem t₂),
        p = (p₁.1 ≫ p₂.1, p₁.2 ≫ p₂.2) := by
  obtain ⟨d, hp⟩ := hp
  have e := hp.choose_spec.2.1
  obtain ⟨d₁, d₂, hd⟩ := exists_isGluedData_restrict h d
  -- the colours of the middle
  have hex : ∀ r : τ₂.toTriangulation.Simplex 2, ∃ a : Fin (orbifoldSystem t₁).card × Fin 4,
      ((orbifoldTet t₁ a.1).face a.2.rev).1 = r.1.image t₁.outVertex := fun r => by
    obtain ⟨a, -, ha⟩ := exists_free_face t₁ (q := r.1.image t₁.outVertex)
      (Or.inr ⟨r.1, r.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t₁.strictMono_outVertex.injective).trans r.2.2)
    exact ⟨a, ha⟩
  choose a₀ ha₀ using hex
  have e₁ : HasSmoothEnds (S := halfMarked S₁ τ₁ M₁) (S' := halfMarked S₂ τ₂ fun r => d₁.obj (a₀ r))
      (V := W₁.toBordismB) d₁ := by
    refine hasSmoothEnds_halfMarked t₁ (fun a r hr => ?_) fun a r hr =>
      obj_eq_of_face_eq (Subtype.ext (hr.trans (ha₀ r).symm))
    refine (hd.obj_left a).symm.trans ((obj_eq_of_hasSmoothEnds e).1 _ r ?_)
    rw [h.inVertex_eq, ← Finset.image_image, ← hr]
    exact face_tetEquiv_inl h _ _
  have e₂ : HasSmoothEnds (S := halfMarked S₂ τ₂ fun r => d₁.obj (a₀ r)) (S' := halfMarked S₃ τ₃ M₃)
      (V := W₂.toBordismB) d₂ := by
    refine hasSmoothEnds_halfMarked t₂ (fun a r hr => ?_) fun a r hr => ?_
    · refine (hd.obj_right a).symm.trans (Eq.trans (obj_eq_of_face_eq ?_) (hd.obj_left (a₀ r)))
      exact Subtype.ext ((face_tetEquiv_inr h _ _).trans ((congrArg (Finset.image g₂) hr).trans
        ((h.image_image_eq r.1).symm.trans ((congrArg (Finset.image g₁) (ha₀ r).symm).trans
          (face_tetEquiv_inl h _ _).symm))))
    · refine (hd.obj_right a).symm.trans ((obj_eq_of_hasSmoothEnds e).2 _ r ?_)
      rw [h.outVertex_eq, ← Finset.image_image, ← hr]
      exact face_tetEquiv_inr h _ _
  obtain ⟨p₁, h₁⟩ := exists_isStrandPair (S := halfMarked S₁ τ₁ M₁)
    (S' := halfMarked S₂ τ₂ fun r => d₁.obj (a₀ r)) (V := W₁.toBordismB) Z Z'
    (isOriented_orbifoldSystem t₁) e₁ W₁.weight
  obtain ⟨p₂, h₂⟩ := exists_isStrandPair (S := halfMarked S₂ τ₂ fun r => d₁.obj (a₀ r))
    (S' := halfMarked S₃ τ₃ M₃) (V := W₂.toBordismB) Z Z' (isOriented_orbifoldSystem t₂) e₂
    W₂.weight
  have h₀ := hd.isStrandPair (W₁ := W₁) (W₂ := W₂) (W := W) hG h₁ h₂
  exact ⟨_, p₁, ⟨d₁, h₁⟩, p₂, ⟨d₂, h₂⟩, IsStrandPair.eq (S := halfMarked S₁ τ₁ M₁)
    (S' := halfMarked S₃ τ₃ M₃) (V := W.toBordismB) hθ hr
    (FieldTheoryResults.RimSystem.isGlued_ofTriangulation _ _) hp h₀⟩

/-- A bordism of a composite class is glued from bordisms of the two classes. -/
theorem exists_isGluing_of_mk_eq_comp {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m}
    {f : M ⟶ N} {g : N ⟶ P} {V : BordismB M P} (hV : BordismB.Hom.mk V = f ≫ g) :
    ∃ (V₁ : BordismB M N) (V₂ : BordismB N P) (j₁ : V₁.carrier → V.carrier)
      (j₂ : V₂.carrier → V.carrier), BordismB.Hom.mk V₁ = f ∧ BordismB.Hom.mk V₂ = g ∧
        BordismB.IsGluing V₁ V₂ V j₁ j₂ := by
  obtain ⟨V₁, V₂, X, j₁, j₂, h₁, h₂, hX, hj⟩ := BordismB.Hom.isComp_comp f g
  obtain ⟨ψ, hψ, hin, hout⟩ := Quotient.exact (hX.trans hV.symm)
  exact ⟨V₁, V₂, _, _, h₁, h₂, hj.of_equiv_target ψ hψ hin hout⟩

/-- **The pairs of a composite class of bordisms can be cut** over every triangulation. -/
theorem exists_cut_bordismPairs (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hD : D.IsSimple)
    (hθ' : TensorCat.IsModular k (orbifoldTwist D))
    (hr' : r' ^ 2 = TensorCat.premodularDim k (orbifoldTwist D)) (Z : RTTheory k θ r)
    (Z' : RTTheory k (orbifoldTwist D) r') {M N P : BordismB.ClosedOrientedManifold 2} {f : M ⟶ N}
    {g : N ⟶ P} {a : ColouredSurface D.CrossingObject M} {c : ColouredSurface D.CrossingObject P}
    (τ : LagrangianTriangulation.{max u v} N) {p} (hp : p ∈ bordismPairs Z Z' (f ≫ g) a c) :
    ∃ b : ColouredSurface D.CrossingObject N, b.toLagrangianTriangulation = τ ∧
      ∃ p₁ ∈ bordismPairs Z Z' f a b, ∃ p₂ ∈ bordismPairs Z Z' g b c,
        p = (p₁.1 ≫ p₂.1, p₁.2 ≫ p₂.2) := by
  obtain ⟨V, t₀, n, hV, -, hp⟩ := hp
  obtain ⟨V₁, V₂, j₁, j₂, hf, hg, hj⟩ := exists_isGluing_of_mk_eq_comp hV
  obtain ⟨t₁, ht₁⟩ := exists_bordismTriangulation V₁ a.triangulation τ.triangulation
  obtain ⟨t₂, ht₂⟩ := exists_bordismTriangulation V₂ τ.triangulation c.triangulation
  obtain ⟨t, g₁, g₂, h⟩ := exists_isGluedTriangulation hj ht₁ ht₂
  replace hp := (strandPairs_orbifoldSystem_eq hθ hr hD hθ' hr' Z Z' (S := a.marked)
    (S' := c.marked) (V := V) t₀ t n).subset hp
  obtain ⟨β, hβ, -⟩ := τ.isLagrangian
  let W₁ : BordismB.ExtendedBordismB a.surface τ.surface := ⟨V₁, n + β.maslovIndexB
    (V₁.pushLagrangian a.lagrangian) τ.lagrangian (V₂.pullLagrangian c.lagrangian)⟩
  let W₂ : BordismB.ExtendedBordismB τ.surface c.surface := ⟨V₂, 0⟩
  let W : BordismB.ExtendedBordismB a.surface c.surface := ⟨V, n⟩
  obtain ⟨M₂, p₁, hp₁, p₂, hp₂, e⟩ := exists_comp_eq_of_mem_strandPairs (W₁ := W₁) (W₂ := W₂)
    (W := W) hθ hr h ⟨hj, β, hβ, show n = n + _ + 0 - _ by ring⟩ hp
  exact ⟨⟨τ, M₂⟩, rfl, p₁, ⟨V₁, t₁, W₁.weight, hf, ht₁, hp₁⟩, p₂, ⟨V₂, t₂, W₂.weight, hg, ht₂, hp₂⟩,
    e⟩

end Cut

end FurtherTheorems.GeneralisedOrbifolds

end
