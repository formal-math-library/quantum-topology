/-
The pairs of linear maps of a disjoint union.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.OnePair
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.UnionSystems

/-!
# Pairs of disjoint unions

Let a triangulated bordism be the disjoint union of two.  A coloured system on it has smooth ends
exactly when both parts have them, weightings are weightings of both parts, and the weights of the
vertices multiply.  So its pairs of linear maps are the products of the pairs of the parts.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasSmoothEnds_union_iff`: smooth ends of a union.
* `FurtherTheorems.GeneralisedOrbifolds.exists_mem_strandPairs_union`: products of pairs of the parts
  are pairs of the union.
* `FurtherTheorems.GeneralisedOrbifolds.exists_strandPairs_of_union`: the pairs of the union are such
  products.
-/

open Set Function CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject DefectTQFT.TetraSystem FieldTheoryResults.Orbifold DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Part

variable {X₁ Y₁ X Y : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X₁ Y₁} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X₁} {τ₁' : OrderedTriangulation Y₁} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t₁ : BordismTriangulation W₁ τ₁ τ₁'}
  {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}

/-- A face of a part is free when it is in the whole. -/
theorem mate_partTet_eq_none {f : W₁.carrier → W.carrier} (hP : IsPart t₁ t α f)
    (a : Fin (orbifoldSystem t₁).card × Fin 4) :
    (orbifoldSystem t).mate (partTet hP a.1, a.2) = none ↔ (orbifoldSystem t₁).mate a = none := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Option.eq_none_iff_forall_ne_some.2 fun b hb => ?_
    rw [(mate_partTet hP a b).2 hb] at h
    exact Option.some_ne_none _ h
  · refine Option.eq_none_iff_forall_ne_some.2 fun c hc => ?_
    have e := ((mate_orbifoldSystem t _ _).1 hc).2
    rw [orbifoldTet_partTet, hP.face_mapSimplex] at e
    obtain ⟨s, hs, -⟩ := hP.exists_of_subset (orbifoldTet t c.1)
      ((orbifoldTet t₁ a.1).face a.2.rev) (e ▸ Finset.erase_subset _ _)
    obtain ⟨b, rfl⟩ := (orbifoldTet t₁).surjective s
    have hb : c = (partTet hP b, c.2) := Prod.ext ((Equiv.symm_apply_eq _).2 hs).symm rfl
    rw [hb] at hc
    rw [(mate_partTet hP a (b, c.2)).1 hc] at h
    exact Option.some_ne_none _ h

variable {j : C(W₁.carrier, W.carrier)} (hP : IsPart t₁ t α j)

/-- A tetrahedron of a part in the coordinates of the model. -/
theorem chart_partTet (a : Fin (orbifoldSystem t₁).card) (p : ℝ × ℝ × ℝ) :
    (orbifoldSystem t).chart (partTet hP a) p = j ((orbifoldSystem t₁).chart a p) := by
  unfold TetraSystem.chart
  split_ifs <;> rw [cell_partTet hP a] <;> rfl

/-- The framed end of a free leg of a part, in the whole. -/
theorem legFrame_partTet (hj : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)
    {a : Fin (orbifoldSystem t₁).card × Fin 4}
    (ha : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
      (fun z : ℝ × ℝ => (orbifoldSystem t₁).chart a.1 (inward a.2 z.1 z.2 0)) 0) :
    legFrame (V := W) (orbifoldSystem t) (partTet hP a.1, a.2) 1 =
      tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (legFrame (V := W₁) (orbifoldSystem t₁) a 1) := by
  have key : ∀ {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
      (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (b : Fin T.card × Fin 4),
      T.legFrame b 1 = tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (fun z : ℝ × ℝ => T.chart b.1 (inward b.2 z.1 z.2 0)) ⟨0, ((1 / 2 : ℝ), (0 : ℝ))⟩ :=
    fun T b => Bundle.TotalSpace.ext (legPoint_one b) (heq_of_eq (if_pos rfl))
  rw [key, key, show (fun z : ℝ × ℝ => (orbifoldSystem t).chart (partTet hP a.1)
    (inward a.2 z.1 z.2 0)) = j ∘ fun z : ℝ × ℝ =>
      (orbifoldSystem t₁).chart a.1 (inward a.2 z.1 z.2 0) from
    funext fun z => chart_partTet hP a.1 _]
  exact tangentMap_comp_at _ (hj _) ha

/-- The middle of an edge of a part, in the whole. -/
theorem edgeCentre_partTet (a : Fin (orbifoldSystem t₁).card) (x y : Fin 4) :
    (orbifoldSystem t).edgeCentre (partTet hP a) x y = j ((orbifoldSystem t₁).edgeCentre a x y) :=
  DFunLike.congr_fun (cell_partTet hP a) _

/-- The share of a class of edges at a tetrahedron of a part. -/
theorem centreShareAt_partTet (hj : Injective j) (e : Fin 4 → Fin 4 → ℕ)
    (a : Fin (orbifoldSystem t₁).card) (y : W₁.carrier) :
    centreShareAt (orbifoldSystem t) e (partTet hP a) (j y) =
      centreShareAt (orbifoldSystem t₁) e a y := by
  classical
  refine Finset.sum_congr rfl fun c _ => if_congr (and_congr_right fun _ => ?_) rfl rfl
  rw [edgeCentre_partTet hP, hj.eq_iff]

/-- The tetrahedra of a part have no share of the classes of edges off it. -/
theorem centreShareAt_partTet_of_notMem (e : Fin 4 → Fin 4 → ℕ) (a : Fin (orbifoldSystem t₁).card)
    {x : W.carrier} (hx : x ∉ range j) :
    centreShareAt (orbifoldSystem t) e (partTet hP a) x = 0 :=
  Finset.sum_eq_zero fun c _ => if_neg fun h =>
    hx ⟨_, (edgeCentre_partTet hP a c.1 c.2).symm.trans h.2⟩

end Part

section Weights

variable {X₁ Y₁ X₂ Y₂ : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X₁ Y₁}
  {W₂ : BordismB X₂ Y₂} {W : BordismB (X₁.sum X₂) (Y₁.sum Y₂)}
  {ψ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier}
  {τ₁ : OrderedTriangulation X₁} {τ₁' : OrderedTriangulation Y₁} {τ₂ : OrderedTriangulation X₂}
  {τ₂' : OrderedTriangulation Y₂} {τ : OrderedTriangulation (X₁.sum X₂)}
  {τ' : OrderedTriangulation (Y₁.sum Y₂)} {t₁ : BordismTriangulation W₁ τ₁ τ₁'}
  {t₂ : BordismTriangulation W₂ τ₂ τ₂'} {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {hP₁ : IsPart t₁ t α (unionLeft ψ)} {hP₂ : IsPart t₂ t β (unionRight ψ)}
  (hv : Bijective (Sum.elim α β))

include hv in
/-- **Weightings of a union are weightings of both parts.** -/
theorem isCentreWeighting_union_iff {w₁ : Fin (orbifoldSystem t₁).card → Fin 4 → Fin 4 → ℕ}
    {w₂ : Fin (orbifoldSystem t₂).card → Fin 4 → Fin 4 → ℕ}
    {w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ} (hw₁ : ∀ a, w (partTet hP₁ a) = w₁ a)
    (hw₂ : ∀ a, w (partTet hP₂ a) = w₂ a) :
    IsCentreWeighting (orbifoldSystem t) w ↔
      IsCentreWeighting (orbifoldSystem t₁) w₁ ∧ IsCentreWeighting (orbifoldSystem t₂) w₂ := by
  classical
  have hs : ∀ x, centreShare (orbifoldSystem t) w x =
      ∑ a, centreShareAt (orbifoldSystem t) (w₁ a) (partTet hP₁ a) x +
        ∑ a, centreShareAt (orbifoldSystem t) (w₂ a) (partTet hP₂ a) x := fun x => by
    rw [centreShare, ← (unionTet hP₁ hP₂ hv).sum_comp, Fintype.sum_sum_type]
    simp only [← hw₁, ← hw₂]
    rfl
  have hl : ∀ y, centreShare (orbifoldSystem t) w (unionLeft ψ y) =
      centreShare (orbifoldSystem t₁) w₁ y := fun y => by
    rw [hs, Finset.sum_eq_zero fun b _ => centreShareAt_partTet_of_notMem hP₂ _ b
      fun ⟨z, hz⟩ => unionLeft_ne_unionRight ψ _ _ hz.symm, add_zero]
    exact Finset.sum_congr rfl fun b _ =>
      centreShareAt_partTet hP₁ (ψ.injective.comp Sum.inl_injective) _ b _
  have hr : ∀ y, centreShare (orbifoldSystem t) w (unionRight ψ y) =
      centreShare (orbifoldSystem t₂) w₂ y := fun y => by
    rw [hs, Finset.sum_eq_zero fun b _ => centreShareAt_partTet_of_notMem hP₁ _ b
      fun ⟨z, hz⟩ => unionLeft_ne_unionRight ψ _ _ hz, zero_add]
    exact Finset.sum_congr rfl fun b _ =>
      centreShareAt_partTet hP₂ (ψ.injective.comp Sum.inr_injective) _ b _
  refine ⟨fun h => ⟨fun y hy => ?_, fun y hy => ?_⟩, fun ⟨h₁, h₂⟩ x hx => ?_⟩
  · obtain ⟨a, i, j, hij, rfl⟩ := (mem_edgeCentres _).1 hy
    exact (hl _).symm.trans ((h _ ((mem_edgeCentres _).2
      ⟨_, i, j, hij, edgeCentre_partTet hP₁ a i j⟩)).trans
        (if_congr (unionLeft_mem_boundary_iff ψ _) rfl rfl))
  · obtain ⟨a, i, j, hij, rfl⟩ := (mem_edgeCentres _).1 hy
    exact (hr _).symm.trans ((h _ ((mem_edgeCentres _).2
      ⟨_, i, j, hij, edgeCentre_partTet hP₂ a i j⟩)).trans
        (if_congr (unionRight_mem_boundary_iff ψ _) rfl rfl))
  · obtain ⟨c, i, j, hij, rfl⟩ := (mem_edgeCentres _).1 hx
    obtain ⟨a | a, rfl⟩ := (unionTet hP₁ hP₂ hv).surjective c
    · rw [show (orbifoldSystem t).edgeCentre (unionTet hP₁ hP₂ hv (.inl a)) i j = _ from
        edgeCentre_partTet hP₁ a i j]
      exact (hl _).trans ((h₁ _ ((mem_edgeCentres _).2 ⟨a, i, j, hij, rfl⟩)).trans
        (if_congr (unionLeft_mem_boundary_iff ψ _).symm rfl rfl))
    · rw [show (orbifoldSystem t).edgeCentre (unionTet hP₁ hP₂ hv (.inr a)) i j = _ from
        edgeCentre_partTet hP₂ a i j]
      exact (hr _).trans ((h₂ _ ((mem_edgeCentres _).2 ⟨a, i, j, hij, rfl⟩)).trans
        (if_congr (unionRight_mem_boundary_iff ψ _).symm rfl rfl))

include hP₁ hP₂ hv in
/-- The weights of the vertices of a union are those of both parts. -/
theorem systemFactor_union {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ) :
    systemFactor D (orbifoldSystem t) =
      systemFactor D (orbifoldSystem t₁) * systemFactor D (orbifoldSystem t₂) := by
  classical
  have h : vertexPoints (orbifoldSystem t) =
      (vertexPoints (orbifoldSystem t₁)).image (unionLeft ψ) ∪
        (vertexPoints (orbifoldSystem t₂)).image (unionRight ψ) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, mem_vertexPoints]
    constructor
    · rintro ⟨c, i, rfl⟩
      obtain ⟨a | a, rfl⟩ := (unionTet hP₁ hP₂ hv).surjective c
      · exact Or.inl ⟨_, ⟨a, i, rfl⟩, (DFunLike.congr_fun (cell_partTet hP₁ a) _).symm⟩
      · exact Or.inr ⟨_, ⟨a, i, rfl⟩, (DFunLike.congr_fun (cell_partTet hP₂ a) _).symm⟩
    · rintro (⟨_, ⟨a, i, rfl⟩, rfl⟩ | ⟨_, ⟨a, i, rfl⟩, rfl⟩)
      · exact ⟨_, i, DFunLike.congr_fun (cell_partTet hP₁ a) _⟩
      · exact ⟨_, i, DFunLike.congr_fun (cell_partTet hP₂ a) _⟩
  have hd : Disjoint ((vertexPoints (orbifoldSystem t₁)).image (unionLeft ψ))
      ((vertexPoints (orbifoldSystem t₂)).image (unionRight ψ)) := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hx'
    exact unionLeft_ne_unionRight ψ _ _ hz.symm
  rw [systemFactor, systemFactor, systemFactor, ← Units.val_mul, ← pow_add, h,
    Finset.sum_union hd,
    Finset.sum_image (g := unionLeft ψ) (ψ.injective.comp Sum.inl_injective).injOn,
    Finset.sum_image (g := unionRight ψ) (ψ.injective.comp Sum.inr_injective).injOn]
  refine congrArg (fun n => ((D.phi ^ n : kˣ) : k)) (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun y _ => if_congr (unionLeft_mem_boundary_iff ψ y) rfl rfl
  · exact Finset.sum_congr rfl fun y _ => if_congr (unionRight_mem_boundary_iff ψ y) rfl rfl

include hP₁ hP₂ hv in
/-- The free legs of a disjoint union are those of both parts. -/
theorem exists_free_leg_iff (y : W₁.carrier ⊕ W₂.carrier) :
    (∃ a, (orbifoldSystem t).mate a = none ∧ (orbifoldSystem t).legPoint a 1 = ψ y) ↔
      Sum.elim
        (fun y => ∃ a, (orbifoldSystem t₁).mate a = none ∧ (orbifoldSystem t₁).legPoint a 1 = y)
        (fun y => ∃ a, (orbifoldSystem t₂).mate a = none ∧ (orbifoldSystem t₂).legPoint a 1 = y)
        y := by
  constructor
  · rintro ⟨⟨x, i⟩, ha, h⟩
    obtain ⟨a | a, rfl⟩ := (unionTet hP₁ hP₂ hv).surjective x
    · obtain rfl := ψ.injective ((chart_partTet hP₁ a _).symm.trans h)
      exact ⟨(a, i), (mate_partTet_eq_none hP₁ (a, i)).1 ha, rfl⟩
    · obtain rfl := ψ.injective ((chart_partTet hP₂ a _).symm.trans h)
      exact ⟨(a, i), (mate_partTet_eq_none hP₂ (a, i)).1 ha, rfl⟩
  · rcases y with y | y
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (mate_partTet_eq_none hP₁ a).2 ha, chart_partTet hP₁ a.1 _⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (mate_partTet_eq_none hP₂ a).2 ha, chart_partTet hP₂ a.1 _⟩

end Weights

section Marks

variable {X₁ Y₁ X₂ Y₂ : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X₁ Y₁}
  {W₂ : BordismB X₂ Y₂} {W : BordismB (X₁.sum X₂) (Y₁.sum Y₂)}
  (ψ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)

/-- Different tangent vectors of a part stay different. -/
theorem injective_tangentMap {P Q P' Q' : BordismB.ClosedOrientedManifold 2} {U : BordismB P Q}
    {V : BordismB P' Q'} {j : U.carrier → V.carrier} (hj : Injective j)
    (h : ∀ x, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j x) :
    Injective (tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ e
  obtain rfl := hj (congrArg Bundle.TotalSpace.proj e)
  exact congrArg _ (((h x).mfderivToContinuousLinearEquiv (by simp)).injective
    (eq_of_heq (Bundle.TotalSpace.ext_iff.1 e).2))

variable {C : Type u} {F F' : BordismB.ClosedOrientedManifold 2}
  {c₁ : EuclideanHalfSpace 1 × F.carrier → W₁.carrier}
  {c₂ : EuclideanHalfSpace 1 × F'.carrier → W₂.carrier}
  {c : EuclideanHalfSpace 1 × (F.sum F').carrier → W.carrier}
  (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
  (h₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × F.carrier, p.1.1 0 < ε →
    unionLeft ψ (c₁ p) = c (p.1, Sum.inl p.2))
  (h₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × F'.carrier, p.1.1 0 < ε →
    unionRight ψ (c₂ p) = c (p.1, Sum.inr p.2))
  {A : Set (MarkedPoint C F)} {A' : Set (MarkedPoint C F')} {x : C} {b : Bool}

include hc h₁ h₂

/-- The framed points of the first part at marked points of a disjoint union. -/
theorem exists_mark_left_iff (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₁)
    {v : TangentBundle (𝓡∂ (2 + 1)) W₁.carrier} :
    (∃ q ∈ MarkedPoint.inl '' A ∪ MarkedPoint.inr '' A', q.colour = x ∧ q.positive = b ∧
        tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (unionLeft ψ) v = CGP.collarFlow c q.pt q.vec 0) ↔
      ∃ p ∈ A, p.colour = x ∧ p.positive = b ∧ v = CGP.collarFlow c₁ p.pt p.vec 0 := by
  have hl : ∀ p : MarkedPoint C F,
      (mfderiv (𝓡 2) (𝓡 2) (Sum.inl : F.carrier → F.carrier ⊕ F'.carrier) p.pt p.vec :
        EuclideanSpace ℝ (Fin 2)) = p.vec := fun p =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
      ((Manifold.mfderiv_inl_comp (M' := F'.carrier) (id : F.carrier → F.carrier) p.pt).trans
        mfderiv_id)
  have key : ∀ p : MarkedPoint C F, tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (unionLeft ψ)
      (CGP.collarFlow c₁ p.pt p.vec 0) = CGP.collarFlow c (Sum.inl p.pt) p.vec 0 := fun p =>
    (tangentMap_collarFlow_comp
      (fun y => (isLocalDiffeomorphAt_unionLeft ψ y).mdifferentiableAt (by simp)) hc₁ hc
      (fun y => isLocalDiffeomorphAt_inl y) h₁ p.pt p.vec).trans
      (congrArg (fun w => CGP.collarFlow c (Sum.inl p.pt) w 0) (hl p))
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, hx, hb, h⟩
    · exact ⟨p, hp, hx, hb, injective_tangentMap (ψ.injective.comp Sum.inl_injective)
        (isLocalDiffeomorphAt_unionLeft ψ) (h.trans (key p).symm)⟩
    · obtain ⟨ε, hε, he⟩ := h₂
      exact absurd ((congrArg Bundle.TotalSpace.proj h).trans
        (he (Manifold.halfLineMk 0, p.pt) (by simpa [Manifold.halfLineMk] using hε)).symm)
        (unionLeft_ne_unionRight ψ _ _)
  · rintro ⟨p, hp, hx, hb, rfl⟩
    exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, hx, hb, key p⟩

/-- The framed points of the second part at marked points of a disjoint union. -/
theorem exists_mark_right_iff (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₂)
    {v : TangentBundle (𝓡∂ (2 + 1)) W₂.carrier} :
    (∃ q ∈ MarkedPoint.inl '' A ∪ MarkedPoint.inr '' A', q.colour = x ∧ q.positive = b ∧
        tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (unionRight ψ) v = CGP.collarFlow c q.pt q.vec 0) ↔
      ∃ p ∈ A', p.colour = x ∧ p.positive = b ∧ v = CGP.collarFlow c₂ p.pt p.vec 0 := by
  have hr : ∀ p : MarkedPoint C F',
      (mfderiv (𝓡 2) (𝓡 2) (Sum.inr : F'.carrier → F.carrier ⊕ F'.carrier) p.pt p.vec :
        EuclideanSpace ℝ (Fin 2)) = p.vec := fun p =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
      ((Manifold.mfderiv_inr_comp (M := F.carrier) (id : F'.carrier → F'.carrier) p.pt).trans
        mfderiv_id)
  have key : ∀ p : MarkedPoint C F', tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (unionRight ψ)
      (CGP.collarFlow c₂ p.pt p.vec 0) = CGP.collarFlow c (Sum.inr p.pt) p.vec 0 := fun p =>
    (tangentMap_collarFlow_comp
      (fun y => (isLocalDiffeomorphAt_unionRight ψ y).mdifferentiableAt (by simp)) hc₂ hc
      (fun y => isLocalDiffeomorphAt_inr y) h₂ p.pt p.vec).trans
      (congrArg (fun w => CGP.collarFlow c (Sum.inr p.pt) w 0) (hr p))
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, hx, hb, h⟩
    · obtain ⟨ε, hε, he⟩ := h₁
      exact absurd ((he (Manifold.halfLineMk 0, p.pt)
        (by simpa [Manifold.halfLineMk] using hε)).trans (congrArg Bundle.TotalSpace.proj h).symm)
        (unionLeft_ne_unionRight ψ _ _)
    · exact ⟨p, hp, hx, hb, injective_tangentMap (ψ.injective.comp Sum.inr_injective)
        (isLocalDiffeomorphAt_unionRight ψ) (h.trans (key p).symm)⟩
  · rintro ⟨p, hp, hx, hb, rfl⟩
    exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩, hx, hb, key p⟩

end Marks

section Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Free faces with smooth ends are differentiable at their barycentres. -/
theorem mdifferentiableAt_of_hasSmoothEnds {S S' : DecoratedSurface C}
    {V : BordismB S.surface S'.surface}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C}
    (hd : HasSmoothEnds d) {a : Fin T.card × Fin 4} (ha : T.mate a = none) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
      (fun z : ℝ × ℝ => T.chart a.1 (inward a.2 z.1 z.2 0)) 0 := by
  rcases hd.free_smooth a ha with ⟨g, hg, -, he⟩ | ⟨g, hg, -, he⟩
  · refine MDifferentiableAt.congr_of_eventuallyEq ?_ he
    exact (V.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _).comp _
      (mdifferentiableAt_const.prodMk (hg.mdifferentiableAt one_ne_zero))
  · refine MDifferentiableAt.congr_of_eventuallyEq ?_ he
    exact (V.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _).comp _
      (mdifferentiableAt_const.prodMk (hg.mdifferentiableAt one_ne_zero))

/-- The leg to the face `a` ends at a marked point, with its colour, sign and framing. -/
def IsMarkedLeg {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (d : T.DualData C)
    (a : Fin T.card × Fin 4) : Prop :=
  (∃ p ∈ S.marks, p.colour = d.obj a ∧ p.positive = !T.outgoing a ∧
      T.legFrame a 1 = CGP.collarFlow V.inCollar p.pt p.vec 0) ∨
    ∃ p ∈ S'.marks, p.colour = d.obj a ∧ p.positive = T.outgoing a ∧
      T.legFrame a 1 = CGP.collarFlow V.outCollar p.pt p.vec 0

end Ends

section Union

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S₁ S₁' S₂ S₂' : DecoratedSurface C}
  {W₁ : BordismB S₁.surface S₁'.surface} {W₂ : BordismB S₂.surface S₂'.surface}
  {W : BordismB (S₁.sum S₂).surface (S₁'.sum S₂').surface}
  {ψ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier}
  {τ₁ : OrderedTriangulation S₁.surface} {τ₁' : OrderedTriangulation S₁'.surface}
  {τ₂ : OrderedTriangulation S₂.surface} {τ₂' : OrderedTriangulation S₂'.surface}
  {τ : OrderedTriangulation (S₁.surface.sum S₂.surface)}
  {τ' : OrderedTriangulation (S₁'.surface.sum S₂'.surface)}
  {t₁ : BordismTriangulation W₁ τ₁ τ₁'} {t₂ : BordismTriangulation W₂ τ₂ τ₂'}
  {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {hP₁ : IsPart t₁ t α (unionLeft ψ)} {hP₂ : IsPart t₂ t β (unionRight ψ)}

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- The marked legs of the first part. -/
theorem isMarkedLeg_left_iff (hψ : CGP.IsBordismEquiv (W₁.sum W₂) W ψ)
    {d₁ : (orbifoldSystem t₁).DualData C} {d : (orbifoldSystem t).DualData C}
    (hd : IsPartData hP₁ d₁ d) {a : Fin (orbifoldSystem t₁).card × Fin 4}
    (ha : (orbifoldSystem t₁).mate a = none) :
    IsMarkedLeg (S := S₁.sum S₂) (S' := S₁'.sum S₂') (V := W) d (partTet hP₁ a.1, a.2) ↔
      IsMarkedLeg d₁ a := by
  have hl := legFrame_partTet hP₁
    (fun x => (isLocalDiffeomorphAt_unionLeft ψ x).mdifferentiableAt (by simp))
    (mdifferentiableAt_of_hasSmoothEnds (hasSmoothEnds_datumData RelationModel.pointDatum
      (S := S₁.toExtendedSurface) (S' := S₁'.toExtendedSurface) t₁ fun _ _ _ => 0) ha)
  have ho : (orbifoldSystem t).outgoing (partTet hP₁ a.1, a.2) = (orbifoldSystem t₁).outgoing a :=
    congrArg (· == DualModel.isUpper a.2) (positive_partTet hP₁ a.1)
  unfold IsMarkedLeg
  rw [hd.obj_eq, ho]
  erw [hl]
  exact or_congr
    (exists_mark_left_iff ψ W.isLocalDiffeomorph_inCollar (exists_inCollar_unionLeft hψ)
      (exists_inCollar_unionRight hψ) W₁.isLocalDiffeomorph_inCollar)
    (exists_mark_left_iff ψ W.isLocalDiffeomorph_outCollar (exists_outCollar_unionLeft hψ)
      (exists_outCollar_unionRight hψ) W₁.isLocalDiffeomorph_outCollar)

/-- The marked legs of the second part. -/
theorem isMarkedLeg_right_iff (hψ : CGP.IsBordismEquiv (W₁.sum W₂) W ψ)
    {d₂ : (orbifoldSystem t₂).DualData C} {d : (orbifoldSystem t).DualData C}
    (hd : IsPartData hP₂ d₂ d) {a : Fin (orbifoldSystem t₂).card × Fin 4}
    (ha : (orbifoldSystem t₂).mate a = none) :
    IsMarkedLeg (S := S₁.sum S₂) (S' := S₁'.sum S₂') (V := W) d (partTet hP₂ a.1, a.2) ↔
      IsMarkedLeg d₂ a := by
  have hl := legFrame_partTet hP₂
    (fun x => (isLocalDiffeomorphAt_unionRight ψ x).mdifferentiableAt (by simp))
    (mdifferentiableAt_of_hasSmoothEnds (hasSmoothEnds_datumData RelationModel.pointDatum
      (S := S₂.toExtendedSurface) (S' := S₂'.toExtendedSurface) t₂ fun _ _ _ => 0) ha)
  have ho : (orbifoldSystem t).outgoing (partTet hP₂ a.1, a.2) = (orbifoldSystem t₂).outgoing a :=
    congrArg (· == DualModel.isUpper a.2) (positive_partTet hP₂ a.1)
  unfold IsMarkedLeg
  rw [hd.obj_eq, ho]
  erw [hl]
  exact or_congr
    (exists_mark_right_iff ψ W.isLocalDiffeomorph_inCollar (exists_inCollar_unionLeft hψ)
      (exists_inCollar_unionRight hψ) W₂.isLocalDiffeomorph_inCollar)
    (exists_mark_right_iff ψ W.isLocalDiffeomorph_outCollar (exists_outCollar_unionLeft hψ)
      (exists_outCollar_unionRight hψ) W₂.isLocalDiffeomorph_outCollar)

/-- **A coloured system on a disjoint union has smooth ends** exactly when both parts have them. -/
theorem hasSmoothEnds_union_iff (hψ : CGP.IsBordismEquiv (W₁.sum W₂) W ψ)
    (hv : Bijective (Sum.elim α β)) {d₁ : (orbifoldSystem t₁).DualData C}
    {d₂ : (orbifoldSystem t₂).DualData C} {d : (orbifoldSystem t).DualData C}
    (hd₁ : IsPartData hP₁ d₁ d) (hd₂ : IsPartData hP₂ d₂ d) :
    HasSmoothEnds (S := S₁.sum S₂) (S' := S₁'.sum S₂') (V := W) d ↔
      HasSmoothEnds d₁ ∧ HasSmoothEnds d₂ := by
  have hleg := exists_free_leg_iff (hP₁ := hP₁) (hP₂ := hP₂) hv
  constructor
  · intro h
    refine ⟨⟨(hasSmoothEnds_datumData RelationModel.pointDatum (S := S₁.toExtendedSurface)
        (S' := S₁'.toExtendedSurface) t₁ fun _ _ _ => 0).free_smooth, fun a ha =>
          (isMarkedLeg_left_iff hψ hd₁ ha).1
            (h.marksMatch.free _ ((mate_partTet_eq_none hP₁ a).2 ha)), fun p hp => ?_,
          fun p hp => ?_⟩,
      ⟨(hasSmoothEnds_datumData RelationModel.pointDatum (S := S₂.toExtendedSurface)
        (S' := S₂'.toExtendedSurface) t₂ fun _ _ _ => 0).free_smooth, fun a ha =>
          (isMarkedLeg_right_iff hψ hd₂ ha).1
            (h.marksMatch.free _ ((mate_partTet_eq_none hP₂ a).2 ha)), fun p hp => ?_,
          fun p hp => ?_⟩⟩
    · obtain ⟨a, ha, e⟩ := h.marksMatch.bottom p.inl (Or.inl ⟨p, hp, rfl⟩)
      exact (hleg (Sum.inl _)).1 ⟨a, ha, e.trans (hψ.apply_inEnd (Sum.inl p.pt)).symm⟩
    · obtain ⟨a, ha, e⟩ := h.marksMatch.top p.inl (Or.inl ⟨p, hp, rfl⟩)
      exact (hleg (Sum.inl _)).1 ⟨a, ha, e.trans (hψ.apply_outEnd (Sum.inl p.pt)).symm⟩
    · obtain ⟨a, ha, e⟩ := h.marksMatch.bottom p.inr (Or.inr ⟨p, hp, rfl⟩)
      exact (hleg (Sum.inr _)).1 ⟨a, ha, e.trans (hψ.apply_inEnd (Sum.inr p.pt)).symm⟩
    · obtain ⟨a, ha, e⟩ := h.marksMatch.top p.inr (Or.inr ⟨p, hp, rfl⟩)
      exact (hleg (Sum.inr _)).1 ⟨a, ha, e.trans (hψ.apply_outEnd (Sum.inr p.pt)).symm⟩
  · rintro ⟨e₁, e₂⟩
    refine ⟨(hasSmoothEnds_datumData RelationModel.pointDatum (S := (S₁.sum S₂).toExtendedSurface)
      (S' := (S₁'.sum S₂').toExtendedSurface) t fun _ _ _ => 0).free_smooth, fun c hc => ?_, ?_, ?_⟩
    · obtain ⟨x, i⟩ := c
      obtain ⟨a | a, rfl⟩ := (unionTet hP₁ hP₂ hv).surjective x
      · have ha := (mate_partTet_eq_none hP₁ (a, i)).1 hc
        exact (isMarkedLeg_left_iff hψ hd₁ ha).2 (e₁.marksMatch.free _ ha)
      · have ha := (mate_partTet_eq_none hP₂ (a, i)).1 hc
        exact (isMarkedLeg_right_iff hψ hd₂ ha).2 (e₂.marksMatch.free _ ha)
    · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨a, ha, e⟩ := (hleg (Sum.inl _)).2 (e₁.marksMatch.bottom p hp)
        exact ⟨a, ha, e.trans (hψ.apply_inEnd (Sum.inl p.pt))⟩
      · obtain ⟨a, ha, e⟩ := (hleg (Sum.inr _)).2 (e₂.marksMatch.bottom p hp)
        exact ⟨a, ha, e.trans (hψ.apply_inEnd (Sum.inr p.pt))⟩
    · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨a, ha, e⟩ := (hleg (Sum.inl _)).2 (e₁.marksMatch.top p hp)
        exact ⟨a, ha, e.trans (hψ.apply_outEnd (Sum.inl p.pt))⟩
      · obtain ⟨a, ha, e⟩ := (hleg (Sum.inr _)).2 (e₂.marksMatch.top p hp)
        exact ⟨a, ha, e.trans (hψ.apply_outEnd (Sum.inr p.pt))⟩

end Union

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory

/-- The system with strands of a part is a part of that of the whole. -/
theorem isPartData_strandData {X₁ Y₁ X Y : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X₁ Y₁}
    {W : BordismB X Y} {τ₁ : OrderedTriangulation X₁} {τ₁' : OrderedTriangulation Y₁}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} {t₁ : BordismTriangulation W₁ τ₁ τ₁'}
    {t : BordismTriangulation W τ τ'}
    {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    {f : W₁.carrier → W.carrier} {hP : IsPart t₁ t α f}
    {d₁ : (orbifoldSystem t₁).DualData D.CrossingObject}
    {d : (orbifoldSystem t).DualData D.CrossingObject} (hd : IsPartData hP d₁ d)
    {w₁ : Fin (orbifoldSystem t₁).card → Fin 4 → Fin 4 → ℕ}
    {w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ} (hw : ∀ a, w (partTet hP a) = w₁ a) :
    IsPartData hP (strandData d₁ w₁) (strandData d w) where
  obj_eq a := congrArg (strandLine D).obj (hd.obj_eq a)
  coupon_eq a := by
    have key : ∀ {X Y X' Y' P Q P' Q' : D.CrossingObject} (f : X ⊗ Y ⟶ X' ⊗ Y')
        (g : P ⊗ Q ⟶ P' ⊗ Q') (p : Bool) (m : Fin 4 → Fin 4 → ℤ), X = P → Y = Q → X' = P' →
          Y' = Q' → Arrow.mk f = Arrow.mk g →
            Arrow.mk (strandPoint f p m) = Arrow.mk (strandPoint g p m) := by
      rintro X Y X' Y' _ _ _ _ f g p m rfl rfl rfl rfl h
      rw [Arrow.mk_injective _ _ h]
    have hp := port_partTet hP a
    have ho : ∀ top i, d.obj (partTet hP a, (orbifoldSystem t).port (partTet hP a) top i) =
        d₁.obj (a, (orbifoldSystem t₁).port a top i) := fun top i => by
      rw [hp]
      exact hd.obj_eq (a, _)
    show Arrow.mk (strandPoint (d.coupon (partTet hP a))
      ((orbifoldSystem t).positive (partTet hP a)) fun x y => (w (partTet hP a) x y : ℤ)) =
        Arrow.mk (strandPoint (d₁.coupon a) ((orbifoldSystem t₁).positive a) fun x y =>
          (w₁ a x y : ℤ))
    rw [positive_partTet, hw]
    exact key _ _ _ _ (ho false 0) (ho false 1) (ho true 0) (ho true 1) (hd.coupon_eq a)

end Strands

section Pairs

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- The points of lines with strands on a union are those of both parts. -/
theorem strandSurface_sum (R₁ R₂ : DecoratedSurface D.CrossingObject) :
    (strandSurface D R₁).sum (strandSurface D R₂) = strandSurface D (R₁.sum R₂) := by
  have key : ∀ A hA, RT.Recolour.surfaceWith (strandLine D) (R₁.sum R₂) A hA =
      strandSurface D (R₁.sum R₂) := by
    rintro _ rfl
    rfl
  exact key _ (RT.Recolour.marks_sum _ _ _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- Maps between surfaces with strands of unions are maps between unions of such surfaces. -/
theorem isGraphMap_strandSurface_sum {obj : DecoratedSurface C → ModuleCat.{v} k}
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    {R₁ R₁' R₂ R₂' : DecoratedSurface D.CrossingObject}
    {V : BordismB (R₁.sum R₂).surface (R₁'.sum R₂').surface}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C} {n : ℤ}
    {f : obj (strandSurface D (R₁.sum R₂)) ⟶ obj (strandSurface D (R₁'.sum R₂'))}
    (hf : d.IsGraphMap (S := strandSurface D (R₁.sum R₂)) (S' := strandSurface D (R₁'.sum R₂'))
      map n f) :
    d.IsGraphMap (S := (strandSurface D R₁).sum (strandSurface D R₂))
      (S' := (strandSurface D R₁').sum (strandSurface D R₂')) map n
      (eqToHom (congrArg obj (strandSurface_sum R₁ R₂)) ≫ f ≫
        eqToHom (congrArg obj (strandSurface_sum R₁' R₂')).symm) := by
  have key : ∀ A hA A' hA'
      (h : RT.Recolour.surfaceWith (strandLine D) (R₁.sum R₂) A hA = strandSurface D (R₁.sum R₂))
      (h' : RT.Recolour.surfaceWith (strandLine D) (R₁'.sum R₂') A' hA' =
        strandSurface D (R₁'.sum R₂')),
      d.IsGraphMap (S := RT.Recolour.surfaceWith (strandLine D) (R₁.sum R₂) A hA)
        (S' := RT.Recolour.surfaceWith (strandLine D) (R₁'.sum R₂') A' hA') map n
        (eqToHom (congrArg obj h) ≫ f ≫ eqToHom (congrArg obj h').symm) := by
    rintro _ rfl _ rfl h h'
    simpa using hf
  exact key _ (RT.Recolour.marks_sum _ _ _) _ (RT.Recolour.marks_sum _ _ _)
    (strandSurface_sum R₁ R₂) (strandSurface_sum R₁' R₂')

/-- A system with strands has a map. -/
theorem exists_isGraphMap_strandData (Z : RTTheory k θ r) {S S' : DecoratedSurface D.CrossingObject}
    {V : BordismB S.surface S'.surface}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData D.CrossingObject}
    (hT : T.IsOriented V.orientation) (hd : HasSmoothEnds d) (w : Fin T.card → Fin 4 → Fin 4 → ℕ)
    (n : ℤ) :
    ∃ f, (strandData d w).IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n
      f :=
  (hasSmoothEnds_strandData hd w).exists_isGraphMap (S := strandSurface D S)
    (S' := strandSurface D S') (V := V) Z.map hT n

variable (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {R₁ R₁' R₂ R₂' : DecoratedSurface D.CrossingObject} {W₁ : BordismB R₁.surface R₁'.surface}
  {W₂ : BordismB R₂.surface R₂'.surface} {W : BordismB (R₁.sum R₂).surface (R₁'.sum R₂').surface}
  {ψ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier}
  {τ₁ : OrderedTriangulation R₁.surface} {τ₁' : OrderedTriangulation R₁'.surface}
  {τ₂ : OrderedTriangulation R₂.surface} {τ₂' : OrderedTriangulation R₂'.surface}
  {τ : OrderedTriangulation (R₁.surface.sum R₂.surface)}
  {τ' : OrderedTriangulation (R₁'.surface.sum R₂'.surface)}
  {t₁ : BordismTriangulation W₁ τ₁ τ₁'} {t₂ : BordismTriangulation W₂ τ₂ τ₂'}
  {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (hψ : CGP.IsBordismEquiv (W₁.sum W₂) W ψ) (hP₁ : IsPart t₁ t α (unionLeft ψ))
  (hP₂ : IsPart t₂ t β (unionRight ψ)) (hv : Bijective (Sum.elim α β)) {n₁ n₂ : ℤ}

include hψ hv

/-- The maps of a system with strands on a union are the products of those of the parts. -/
theorem strandMaps_union {d₁ : (orbifoldSystem t₁).DualData D.CrossingObject}
    {d₂ : (orbifoldSystem t₂).DualData D.CrossingObject}
    {d : (orbifoldSystem t).DualData D.CrossingObject}
    {w₁ : Fin (orbifoldSystem t₁).card → Fin 4 → Fin 4 → ℕ}
    {w₂ : Fin (orbifoldSystem t₂).card → Fin 4 → Fin 4 → ℕ}
    {w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ} (e₁ : HasSmoothEnds d₁)
    (e₂ : HasSmoothEnds d₂) (hd₁ : IsPartData hP₁ d₁ d) (hd₂ : IsPartData hP₂ d₂ d)
    (hw₁ : ∀ a, w (partTet hP₁ a) = w₁ a) (hw₂ : ∀ a, w (partTet hP₂ a) = w₂ a)
    {f₁ : Z.obj (strandSurface D R₁) ⟶ Z.obj (strandSurface D R₁')}
    {f₂ : Z.obj (strandSurface D R₂) ⟶ Z.obj (strandSurface D R₂')}
    {f : Z.obj (strandSurface D (R₁.sum R₂)) ⟶ Z.obj (strandSurface D (R₁'.sum R₂'))}
    (hf₁ : (strandData d₁ w₁).IsGraphMap (S := strandSurface D R₁) (S' := strandSurface D R₁')
      Z.map n₁ f₁)
    (hf₂ : (strandData d₂ w₂).IsGraphMap (S := strandSurface D R₂) (S' := strandSurface D R₂')
      Z.map n₂ f₂)
    (hf : (strandData d w).IsGraphMap (S := strandSurface D (R₁.sum R₂))
      (S' := strandSurface D (R₁'.sum R₂')) Z.map (n₁ + n₂) f) :
    ((systemFactor D (orbifoldSystem t₁) • f₁) ⊗ₘ (systemFactor D (orbifoldSystem t₂) • f₂)) ≫
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (strandSurface_sum R₁' R₂')) =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (strandSurface_sum R₁ R₂)) ≫
        (systemFactor D (orbifoldSystem t) • f) := by
  have hz := graphMap_eq_tensor Z.isGraphTQFT.1 (S₁ := strandSurface D R₁)
    (S₁' := strandSurface D R₁') (S₂ := strandSurface D R₂) (S₂' := strandSurface D R₂') hψ hv
    (hasSmoothEnds_strandData e₁ w₁) (hasSmoothEnds_strandData e₂ w₂)
    (isPartData_strandData (w := w) hd₁ hw₁) (isPartData_strandData (w := w) hd₂ hw₂) hf₁ hf₂
    (isGraphMap_strandSurface_sum Z.map hf)
  have hF : systemFactor D (orbifoldSystem t) = systemFactor D (orbifoldSystem t₁) *
    systemFactor D (orbifoldSystem t₂) := systemFactor_union (hP₁ := hP₁) (hP₂ := hP₂) hv D
  have hs : ∀ a b : k, (a • f₁ ⊗ₘ b • f₂) = (a * b) • (f₁ ⊗ₘ f₂) := fun a b => by
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
  rw [hs]
  simp [hF, reassoc_of% hz]

include hP₁ hP₂ in
/-- **The products of pairs of two bordisms are pairs of their union.** -/
theorem exists_mem_strandPairs_union {p₁ p₂}
    (h₁ : p₁ ∈ strandPairs Z Z' (S := R₁) (S' := R₁') (V := W₁) n₁ (orbifoldSystem t₁))
    (h₂ : p₂ ∈ strandPairs Z Z' (S := R₂) (S' := R₂') (V := W₂) n₂ (orbifoldSystem t₂)) :
    ∃ p ∈ strandPairs Z Z' (S := R₁.sum R₂) (S' := R₁'.sum R₂') (V := W) (n₁ + n₂)
        (orbifoldSystem t),
      (p₁.1 ⊗ₘ p₂.1) ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (strandSurface_sum R₁' R₂')) =
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (strandSurface_sum R₁ R₂)) ≫ p.1 ∧
      (p₁.2 ⊗ₘ p₂.2) ≫ (Z'.μ _ _).hom = (Z'.μ _ _).hom ≫ p.2 := by
  obtain ⟨d₁, w₁, hw₁, e₁, hg₁, f₁, hf₁, hp₁⟩ := h₁
  obtain ⟨d₂, w₂, hw₂, e₂, hg₂, f₂, hf₂, hp₂⟩ := h₂
  obtain ⟨d, hd₁, hd₂⟩ := exists_isPartData_union hP₁ hP₂ hv d₁ d₂
  let w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ := fun c =>
    Sum.elim w₁ w₂ ((unionTet hP₁ hP₂ hv).symm c)
  have hu₁ : ∀ a, w (partTet hP₁ a) = w₁ a := fun a =>
    congrArg (Sum.elim w₁ w₂) ((unionTet hP₁ hP₂ hv).symm_apply_apply (.inl a))
  have hu₂ : ∀ a, w (partTet hP₂ a) = w₂ a := fun a =>
    congrArg (Sum.elim w₁ w₂) ((unionTet hP₁ hP₂ hv).symm_apply_apply (.inr a))
  have e := (hasSmoothEnds_union_iff hψ hv hd₁ hd₂).2 ⟨e₁, e₂⟩
  obtain ⟨g, hg⟩ := e.exists_isGraphMap Z'.map (isOriented_orbifoldSystem t) (n₁ + n₂)
  obtain ⟨f, hf⟩ := exists_isGraphMap_strandData Z (isOriented_orbifoldSystem t) e w (n₁ + n₂)
  refine ⟨(systemFactor D (orbifoldSystem t) • f, g), ⟨d, w,
    (isCentreWeighting_union_iff hv hu₁ hu₂).2 ⟨hw₁, hw₂⟩, e, hg, f, hf, rfl⟩, ?_,
    graphMap_eq_tensor Z'.isGraphTQFT.1 hψ hv e₁ e₂ hd₁ hd₂ hg₁ hg₂ hg⟩
  rw [hp₁, hp₂]
  exact strandMaps_union Z hψ hP₁ hP₂ hv e₁ e₂ hd₁ hd₂ hu₁ hu₂ hf₁ hf₂ hf

include hP₁ hP₂ in
/-- **The pairs of a union are products of pairs of the two bordisms.** -/
theorem exists_strandPairs_of_union {n : ℤ} (hn : n₁ + n₂ = n) {p}
    (h : p ∈ strandPairs Z Z' (S := R₁.sum R₂) (S' := R₁'.sum R₂') (V := W) n
      (orbifoldSystem t)) :
    ∃ p₁ ∈ strandPairs Z Z' (S := R₁) (S' := R₁') (V := W₁) n₁ (orbifoldSystem t₁),
      ∃ p₂ ∈ strandPairs Z Z' (S := R₂) (S' := R₂') (V := W₂) n₂ (orbifoldSystem t₂),
      (p₁.1 ⊗ₘ p₂.1) ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (strandSurface_sum R₁' R₂')) =
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (strandSurface_sum R₁ R₂)) ≫ p.1 ∧
      (p₁.2 ⊗ₘ p₂.2) ≫ (Z'.μ _ _).hom = (Z'.μ _ _).hom ≫ p.2 := by
  subst hn
  obtain ⟨d, w, hw, e, hg, f, hf, hp⟩ := h
  obtain ⟨d₁, hd₁⟩ := exists_isPartData hP₁ d
  obtain ⟨d₂, hd₂⟩ := exists_isPartData hP₂ d
  obtain ⟨e₁, e₂⟩ := (hasSmoothEnds_union_iff hψ hv hd₁ hd₂).1 e
  obtain ⟨hw₁, hw₂⟩ := (isCentreWeighting_union_iff (hP₁ := hP₁) (hP₂ := hP₂) hv
    (fun _ => rfl) fun _ => rfl).1 hw
  obtain ⟨g₁, hg₁⟩ := e₁.exists_isGraphMap Z'.map (isOriented_orbifoldSystem t₁) n₁
  obtain ⟨g₂, hg₂⟩ := e₂.exists_isGraphMap Z'.map (isOriented_orbifoldSystem t₂) n₂
  obtain ⟨f₁, hf₁⟩ := exists_isGraphMap_strandData Z (isOriented_orbifoldSystem t₁) e₁
    (fun a => w (partTet hP₁ a)) n₁
  obtain ⟨f₂, hf₂⟩ := exists_isGraphMap_strandData Z (isOriented_orbifoldSystem t₂) e₂
    (fun a => w (partTet hP₂ a)) n₂
  refine ⟨(systemFactor D (orbifoldSystem t₁) • f₁, g₁), ⟨d₁, _, hw₁, e₁, hg₁, f₁, hf₁, rfl⟩,
    (systemFactor D (orbifoldSystem t₂) • f₂, g₂), ⟨d₂, _, hw₂, e₂, hg₂, f₂, hf₂, rfl⟩, ?_,
    graphMap_eq_tensor Z'.isGraphTQFT.1 hψ hv e₁ e₂ hd₁ hd₂ hg₁ hg₂ hg⟩
  rw [hp]
  exact strandMaps_union Z hψ hP₁ hP₂ hv e₁ e₂ hd₁ hd₂ (fun _ => rfl) (fun _ => rfl) hf₁ hf₂ hf

end Pairs

end FurtherTheorems.GeneralisedOrbifolds

end
