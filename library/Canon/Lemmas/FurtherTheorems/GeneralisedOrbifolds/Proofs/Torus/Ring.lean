/-
The solid torus as a ring of tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.HQFT.StateSum.Renumber
import Canon.Lemmas.Manifold.SquareCircle
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Topology.SurgeryPieces
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.FreeFaces
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.Signs
import Canon.Lemmas.Topology.SimplexExtension
import Canon.Lemmas.Triangulation.AffineSimplices
import Canon.Lemmas.Triangulation.ProductClass

/-!
# The solid torus as a ring of tetrahedra

The product of a triangle and the boundary of a square is a ring of twelve tetrahedra.  With the
vertices numbered suitably, the sides at which two of them meet are of three kinds only.

## Main definitions and results

* `FurtherTheorems.GeneralisedOrbifolds.IsRing`: a ring of tetrahedra.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isRing_solidTorus`: the solid torus is one.
-/

open Function Set AlgebraicTopology AbstractSimplicialComplex
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open BordismB hiding ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- **A ring of tetrahedra**: the tetrahedron `t x` has the side `i x` in common with the one before
and the side `o x` with the next, and two free sides. -/
structure IsRing {W : Type} [TopologicalSpace W] {B : Set W} (R : TetraSystem W B) {n : ℕ}
    (t : Fin (n + 1) ≃ Fin R.card) (i o : Fin (n + 1) → Fin 4) : Prop where
  ne : ∀ x, i x ≠ o x
  mate_out : ∀ x, R.mate (t x, o x) = some (t (x + 1), i (x + 1))
  mate_eq_none : ∀ x j, j ≠ i x → j ≠ o x → R.mate (t x, j) = none

/-- The numbers of the vertices of a triangle times the boundary of a square. -/
def ringNumber : Equiv.Perm (Fin (3 * 4)) where
  toFun := ![9, 6, 4, 1, 10, 7, 5, 2, 11, 8, 3, 0]
  invFun := ![11, 3, 7, 10, 2, 6, 1, 5, 9, 0, 4, 8]
  left_inv := by decide
  right_inv := by decide

variable {T : BordismB.ClosedOrientedManifold 2} (e : TorusCoordinates T)
  (he : T.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e)
  (Θ : stdSimplex ℝ (Fin 3) ≃ₜ disc.carrier)
  (c : (simplexBoundaryB 1).stdRealization ≃ₜ Circle) (z : square.stdRealization ≃ₜ Circle)

/-- The solid torus as the product of a triangle and the boundary of a square. -/
def ringSolid : TriangulationB (solidTorus e he).carrier :=
  (((TriangulationB.ofStdSimplex Θ).prod (.ofHomeomorph square z)).reindex ringNumber).mapHomeomorph
    (CircleBordism.toProd disc).symm.toHomeomorph

/-- The torus as the product of the boundaries of a triangle and of a square. -/
def ringTorus : TriangulationB T.carrier :=
  (((TriangulationB.ofHomeomorph (simplexBoundaryB 1) c).prod
    (.ofHomeomorph square z)).reindex ringNumber).mapHomeomorph e.symm.toHomeomorph

theorem toProd_outEnd_solidTorus (p : T.carrier) :
    CircleBordism.toProd disc ((solidTorus e he).outEnd p) = (disc.outEnd (e p).1, (e p).2) :=
  toProd_outCollar_prodCircleBordism disc emptyTimesCircle (fun x => isEmptyElim x) e he _ _

/-- A list of vertices of a triangle misses a vertex if the centre of its simplex is on a side. -/
theorem exists_map_barycenter_eq_zero_iff {d n : ℕ} (a : Fin (d + 1) → Fin n) :
    (∃ j, (stdSimplex.map a stdSimplex.barycenter : stdSimplex ℝ (Fin n)) j = 0) ↔
      Finset.univ.image a ≠ Finset.univ := by
  simp only [ne_eq, Finset.eq_univ_iff_forall, Finset.mem_image, Finset.mem_univ, true_and,
    not_forall]
  refine exists_congr fun j => ?_
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => stdSimplex.zero_le _ i]
  have hpos (i : Fin (d + 1)) : (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))) i ≠ 0 :=
    fun h => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      ((stdSimplex.barycenter_apply i).symm.trans h)
  simp [hpos]

variable {e he Θ c z}

/-- The triangles of the solid torus on the boundary are those of the torus. -/
theorem image_toSingular_ringSolid
    (hΘ : ∀ y, Θ ⟨y.1, (Manifold.mem_realization_simplexBoundary_iff.1 y.2).1⟩ = disc.outEnd (c y))
    (hΘ' : ∀ y, Θ y ∈ range disc.outEnd ↔ ∃ j, y j = 0) :
    (fun t : (ringSolid e he Θ z).Simplex 2 => ⇑t.toSingular) ''
        {t | t.toSingular stdSimplex.barycenter ∈ (𝓡∂ 3).boundary (solidTorus e he).carrier} =
      range fun r : (ringTorus e c z).Simplex 2 => (solidTorus e he).outEnd ∘ r.toSingular := by
  set S := TriangulationB.ofStdSimplex Θ
  set C := TriangulationB.ofHomeomorph (simplexBoundaryB 1) c
  set Q := TriangulationB.ofHomeomorph square z
  have key (a : Fin 3 → Fin 3) (b : Fin 3 → Fin 4) (ha : Finset.univ.image a ∈ C.faces)
      (hb : Finset.univ.image b ∈ Q.faces) (q : stdSimplex ℝ (Fin 3)) :
      (solidTorus e he).outEnd (e.symm (C.affineMap a ha q, Q.affineMap b hb q)) =
        (CircleBordism.toProd disc).symm (S.affineMap a ha.1 q, Q.affineMap b hb q) := by
    refine (CircleBordism.toProd disc).injective ((toProd_outEnd_solidTorus e he _).trans
      (Eq.trans ?_ ((CircleBordism.toProd disc).apply_symm_apply _).symm))
    rw [e.apply_symm_apply]
    exact Prod.ext (hΘ _).symm rfl
  ext f
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨v, h₁, h₂, ⟨hv, hm⟩, hf⟩ :=
      (TriangulationB.mem_range_toSingular_prod_reindex_iff S Q ringNumber).1 ⟨t, rfl⟩
    obtain ⟨p, hp⟩ : t.toSingular stdSimplex.barycenter ∈ range (solidTorus e he).outEnd :=
      boundary_eq_range_outEnd (solidTorus e he) ▸ ht
    have hp' : disc.outEnd (e p).1 = S.affineMap (Fin.divNat ∘ v) h₁ stdSimplex.barycenter :=
      congrArg Prod.fst ((toProd_outEnd_solidTorus e he p).symm.trans
        ((congrArg (CircleBordism.toProd disc) hp).trans
          (((CircleBordism.toProd disc).apply_symm_apply _).trans (congrFun hf _))))
    have h₁' : Finset.univ.image (Fin.divNat ∘ v) ∈ C.faces :=
      ⟨h₁, (exists_map_barycenter_eq_zero_iff _).1 ((hΘ' _).1 ⟨_, hp'⟩)⟩
    obtain ⟨r, hr⟩ := (TriangulationB.mem_range_toSingular_prod_reindex_iff C Q ringNumber).2
      ⟨v, h₁', h₂, ⟨⟨(Finset.image_image (f := v) (g := Fin.divNat)).symm ▸ h₁', hv.2⟩, hm⟩, rfl⟩
    refine ⟨r, funext fun q => ?_⟩
    exact ((congrArg (fun x => (solidTorus e he).outEnd (e.symm x)) (congrFun hr q)).trans
      (key _ _ h₁' h₂ q)).trans (congrArg (CircleBordism.toProd disc).symm (congrFun hf q)).symm
  · rintro ⟨r, rfl⟩
    obtain ⟨v, h₁, h₂, ⟨hv, hm⟩, hf⟩ :=
      (TriangulationB.mem_range_toSingular_prod_reindex_iff C Q ringNumber).1 ⟨r, rfl⟩
    obtain ⟨t, ht⟩ := (TriangulationB.mem_range_toSingular_prod_reindex_iff S Q ringNumber).2
      ⟨v, h₁.1, h₂, ⟨⟨hv.1.1, hv.2⟩, hm⟩, rfl⟩
    have h (q) : (solidTorus e he).outEnd (r.toSingular q) =
        (CircleBordism.toProd disc).symm (t.toSingular q) :=
      ((congrArg (fun x => (solidTorus e he).outEnd (e.symm x)) (congrFun hf q)).trans
        (key _ _ h₁ h₂ q)).trans (congrArg (CircleBordism.toProd disc).symm (congrFun ht q)).symm
    refine ⟨t, ?_, funext fun q => (h q).symm⟩
    rw [boundary_eq_range_outEnd]
    exact ⟨_, h _⟩

/-- The vertices of the tetrahedra of the solid torus, around the ring. -/
def ringVertex : Fin 12 → Fin 4 → Fin (3 * 4) :=
  ![![3, 9, 10, 11], ![3, 5, 9, 10], ![3, 4, 5, 9], ![3, 4, 5, 6], ![3, 5, 6, 7], ![3, 6, 7, 8],
    ![0, 6, 7, 8], ![0, 2, 6, 7], ![0, 1, 2, 6], ![0, 1, 2, 9], ![0, 2, 9, 10], ![0, 9, 10, 11]]

/-- The side shared with the tetrahedron before. -/
def ringIn : Fin 12 → Fin 4 := ![0, 1, 1, 3, 3, 3, 0, 1, 1, 3, 3, 3]

/-- The side shared with the next tetrahedron. -/
def ringOut : Fin 12 → Fin 4 := ![3, 3, 3, 1, 1, 0, 3, 3, 3, 1, 1, 0]

theorem strictMono_ringVertex (x : Fin 12) : StrictMono (ringVertex x) := by
  decide +revert

theorem ring_side : ∀ x, ringVertex x ∘ (ringOut x).succAbove =
    ringVertex (x + 1) ∘ (ringIn (x + 1)).succAbove := by
  decide

theorem ring_unique : ∀ (x y : Fin 12) (i j : Fin 4), x ≠ y →
    ringVertex x ∘ i.succAbove = ringVertex y ∘ j.succAbove → i = ringIn x ∨ i = ringOut x := by
  decide +kernel

theorem ring_ne : ∀ x, ringVertex (x + 1) ≠ ringVertex x ∧ ringIn x ≠ ringOut x := by
  decide

theorem injective_ringVertex : Injective ringVertex := by
  decide

theorem ring_face_iff : ∀ a b c d : Fin (3 * 4), a < b → b < c → c < d →
    (((Finset.univ.image ![a, b, c, d]).map ringNumber.symm.toEmbedding).image Fin.modNat ∈
        square.faces ∧
      (∀ k ∈ (Finset.univ.image ![a, b, c, d]).map ringNumber.symm.toEmbedding,
        ∀ l ∈ (Finset.univ.image ![a, b, c, d]).map ringNumber.symm.toEmbedding,
          k.divNat < l.divNat → k.modNat ≤ l.modNat) ↔ ∃ x, ringVertex x = ![a, b, c, d]) := by
  decide +kernel

/-- The tetrahedra of the solid torus. -/
theorem image_mem_faces_ringSolid_iff {v : Fin 4 → Fin (3 * 4)} (hv : StrictMono v) :
    Finset.univ.image v ∈ (ringSolid e he Θ z).faces ↔ ∃ x, ringVertex x = v := by
  have h := ring_face_iff (v 0) (v 1) (v 2) (v 3) (hv (by decide)) (hv (by decide)) (hv (by decide))
  rw [show ![v 0, v 1, v 2, v 3] = v by funext i; fin_cases i <;> rfl] at h
  exact Iff.trans ⟨fun h => h.2, fun h => ⟨((Finset.univ_nonempty.image _).map).image _, h⟩⟩ h

variable (e he Θ z) in
/-- The tetrahedra of the solid torus, around the ring. -/
def ringSimplex (x : Fin 12) : (ringSolid e he Θ z).Simplex 3 :=
  ⟨Finset.univ.image (ringVertex x),
    (image_mem_faces_ringSolid_iff (strictMono_ringVertex x)).2 ⟨x, rfl⟩,
    (Finset.card_image_of_injective _ (strictMono_ringVertex x).injective).trans
      (Finset.card_fin 4)⟩

theorem vertex_ringSimplex (x : Fin 12) : ⇑(ringSimplex e he Θ z x).vertex = ringVertex x :=
  (Finset.orderEmbOfFin_unique (ringSimplex e he Θ z x).2.2
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) (strictMono_ringVertex x)).symm

theorem bijective_ringSimplex : Bijective (ringSimplex e he Θ z) := by
  refine ⟨fun x y h => injective_ringVertex ?_, fun s => ?_⟩
  · rw [← vertex_ringSimplex (e := e) (he := he) (Θ := Θ) (z := z), h, vertex_ringSimplex]
  · have hs := Finset.image_orderEmbOfFin_univ s.1 s.2.2
    obtain ⟨x, hx⟩ := (image_mem_faces_ringSolid_iff s.vertex.strictMono).1 (hs.symm ▸ s.2.1)
    exact ⟨x, Subtype.ext ((congrArg (fun v => Finset.univ.image v) hx).trans hs)⟩

theorem vertex_face_ringSimplex (x : Fin 12) (j : Fin 4) :
    ⇑((ringSimplex e he Θ z x).face j).vertex = ringVertex x ∘ j.succAbove :=
  funext fun i => ((ringSimplex e he Θ z x).vertex_face j i).trans
    (congrFun (vertex_ringSimplex x) _)

theorem isRing_ringSolid (ε : (ringSolid e he Θ z).Simplex 3 → ℤˣ)
    (hε : singularChainBoundary (solidTorus e he).carrier 3
      ((ringSolid e he Θ z).signedChain ε) ∈
        singularChainsIn (solidTorus e he).carrier ((𝓡∂ 3).boundary (solidTorus e he).carrier) 2) :
    ∃ t, IsRing (TetraSystem.ofTriangulation (ringSolid e he Θ z) ε hε) t ringIn ringOut := by
  let E := Fintype.equivFin ((ringSolid e he Θ z).Simplex 3)
  have hface {x y : Fin 12} {i j : Fin 4} :
      (ringSimplex e he Θ z y).face j = (ringSimplex e he Θ z x).face i ↔
        ringVertex x ∘ i.succAbove = ringVertex y ∘ j.succAbove := by
    rw [← vertex_face_ringSimplex (e := e) (he := he) (Θ := Θ) (z := z),
      ← vertex_face_ringSimplex (e := e) (he := he) (Θ := Θ) (z := z)]
    refine ⟨fun h => by rw [h], fun h => Subtype.ext ?_⟩
    rw [← Finset.image_orderEmbOfFin_univ _ ((ringSimplex e he Θ z y).face j).2.2,
      ← Finset.image_orderEmbOfFin_univ _ ((ringSimplex e he Θ z x).face i).2.2]
    exact congrArg (fun v => Finset.univ.image v) h.symm
  refine ⟨(Equiv.ofBijective _ (bijective_ringSimplex (e := e) (he := he))).trans E,
    fun x => (ring_ne x).2, fun x => ?_, fun x j h₁ h₂ => ?_⟩
  · show (partner _ (E.symm (E (ringSimplex e he Θ z x)), ringOut x)).map _ =
      some (E (ringSimplex e he Θ z (x + 1)), ringIn (x + 1))
    rw [E.symm_apply_apply, (partner_eq_some_iff _ (ringSimplex e he Θ z x, ringOut x)
      (ringSimplex e he Θ z (x + 1), ringIn (x + 1))).2 ⟨fun h => (ring_ne x).1 ?_,
        hface.2 (ring_side x)⟩]
    · rfl
    · rw [bijective_ringSimplex.1 h]
  · show (partner _ (E.symm (E (ringSimplex e he Θ z x)), j)).map _ = none
    rw [E.symm_apply_apply, Option.map_eq_none_iff, Option.eq_none_iff_forall_ne_some]
    rintro ⟨s, l⟩ h
    obtain ⟨y, rfl⟩ := bijective_ringSimplex.2 s
    obtain ⟨hne, h⟩ := (partner_eq_some_iff _ _ _).1 h
    exact (ring_unique x y j l (fun e => hne (by rw [e])) (hface.1 h)).elim h₁ h₂

/-- The disc is a triangle, with given coordinates of the boundary. -/
theorem exists_homeomorph_disc (c : (simplexBoundaryB 1).stdRealization ≃ₜ Circle) :
    ∃ Θ : stdSimplex ℝ (Fin 3) ≃ₜ disc.carrier,
      (∀ y, Θ ⟨y.1, (Manifold.mem_realization_simplexBoundary_iff.1 y.2).1⟩ = disc.outEnd (c y)) ∧
        ∀ y, Θ y ∈ range disc.outEnd ↔ ∃ j, y j = 0 := by
  obtain ⟨κ, ⟨hκ, hκc, -⟩, hr, ho⟩ := Classical.choose_spec exists_isStandardDisc
  have ho' (p : Circle) : κ (disc.outEnd p) = p := by
    refine (ho (Manifold.halfLineMk 0, p)).trans ?_
    rw [show (Manifold.halfLineMk 0).1 0 = 0 from (Manifold.halfLineCoord_mk 0).trans (max_self 0)]
    simp
  refine SimplexBall.exists_homeomorph_extending (n := 1) Complex.finrank_real_complex
    hκc.continuous hκ hr disc.outEnd.continuous (fun p q h => ?_) (fun w => ?_) c
  · exact Subtype.ext ((ho' p).symm.trans ((congrArg κ h).trans (ho' q)))
  · constructor
    · rintro ⟨p, rfl⟩
      exact (congrArg norm (ho' p)).trans (Circle.norm_coe p)
    · exact fun h => ⟨⟨κ w, mem_sphere_zero_iff_norm.2 h⟩, hκ (ho' _)⟩

/-- **A solid torus is a ring of tetrahedra** whose common sides are those of `{0, 1}`, `{3, 4}` and
`{1, 4}`.  It is a bordism from its boundary here. -/
theorem exists_isRing_solidTorus
    (τ₀ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2)) :
    ∃ (τ : OrderedTriangulation T)
      (R : TetraSystem (solidTorus e he).carrier ((𝓡∂ (2 + 1)).boundary (solidTorus e he).carrier))
      (t : Fin 12 ≃ Fin R.card) (i o : Fin 12 → Fin 4),
      R.IsGlued ∧ R.IsOriented (-(solidTorus e he).orientation) ∧
        freeFaces R = endFaces (solidTorus e he).reverse τ τ₀ ∧ IsRing R t i o ∧
          ∀ x, (o x, i (x + 1)) ∈ ({(0, 0), (3, 3), (1, 3), (3, 1)} : Finset (Fin 4 × Fin 4)) := by
  obtain ⟨c, hc⟩ := exists_isOfClass_simplexBoundary
  obtain ⟨z, hz⟩ := exists_isOfClass_square
  obtain ⟨Θ, hΘ, hΘ'⟩ := exists_homeomorph_disc c
  have hτ : (ringTorus e c z).IsOfClass (𝓡 2) 1 :=
    TriangulationB.IsOfClass.map_diffeomorph (TriangulationB.IsOfClass.reindex
      (TriangulationB.IsOfClass.prod hc hz) ringNumber) e.symm
  obtain ⟨σ, hσ⟩ := hτ.exists_signedChain_isFundamentalCycle T.orientation
    finrank_euclideanSpace_fin
  obtain ⟨ε, hε⟩ := TriangulationB.exists_isFundamentalCycle_signedChain (ringSolid e he Θ z)
    (-(solidTorus e he).orientation)
  obtain ⟨t, ht⟩ := isRing_ringSolid ε hε.2.1
  refine ⟨⟨_, hτ, σ, hσ⟩, _, t, ringIn, ringOut,
    FieldTheoryResults.RimSystem.isGlued_ofTriangulation ε hε.2.1,
    SurgeryHQFT.isOriented_ofTriangulation hε, ?_, ht, by decide⟩
  exact (freeFaces_ofTriangulation ε hε.2.1).trans ((image_toSingular_ringSolid hΘ hΘ').trans
    (endFaces_to_empty (solidTorus e he).reverse ⟨_, hτ, σ, hσ⟩ τ₀).symm)

end FurtherTheorems.GeneralisedOrbifolds
