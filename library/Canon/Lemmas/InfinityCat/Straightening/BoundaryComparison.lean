import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryFill
import Canon.Lemmas.InfinityCat.Straightening.BoundaryMaps

/-!
# Comparing a coCartesian family over the boundary of a simplex with its last fibre

Let `e'` be a coCartesian family over `S × ∂Δ[m + 1]` with a transport of `X` along the boundary of
the cube of subsets of `Fin (m + 1)` that preserves coCartesian edges.  There is a map `A` over `S`
from `e'` to its fibre over the last vertex, the identity there, that preserves coCartesian edges
and whose composite with the transport extends to the whole cube, still preserving them.

The map is first extended to the part over the horn at the last vertex.  The composite with the
transport is a vertical homotopy from the end `1` of the last coordinate to the side over the face
opposite to the last vertex, where maps out of the family are compared with maps out of the cube.

## Main results

* `InfinityCat.Straightening.exists_boundary_comparison`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat.Straightening

open LeftStraighten

variable {S X Y V T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {m : ℕ}

/-! ### Changing one end of a vertical homotopy -/

/-- A vertical homotopy can be changed at its end `0` by a vertical homotopy relative to `Vb`,
keeping the end `1` and the part over `Vb`; coCartesian edges are kept. -/
theorem IsVerticalHomotopy.exists_change_zero {q : Y ⟶ T} (hq : IsCoCartesianFibration q)
    (Vb : V.Subcomplex) {h : V ⟶ T} {L H : V ⊗ Δ[1] ⟶ Y} (hL : IsVerticalHomotopy q h L)
    (hH : IsVerticalHomotopy q h H) (hH₀ : ι₀ ≫ H = ι₀ ≫ L)
    (hHr : Vb.ι ▷ Δ[1] ≫ H = fst _ _ ≫ Vb.ι ≫ ι₀ ≫ L) :
    ∃ w : V ⊗ Δ[1] ⟶ Y, w ≫ q = fst _ _ ≫ h ∧ ι₀ ≫ w = ι₁ ≫ H ∧
      (∀ d (x : (V ⊗ Δ[1]).obj d),
        x ∈ (Vb.unionProd (stdSimplex.face {1})).obj d → w.app d x = L.app d x) ∧
      ∀ z, IsCoCartesianEdge q (L.app _ z) → IsCoCartesianEdge q (w.app (op ⦋1⦌) z) := by
  let M := Vb.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let T₀ : ((M : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (stdSimplex.face {0}).preimage (fst _ _ ≫ M.ι ≫ snd _ _)
  let T₁ : ((M : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (Vb.unionProd (stdSimplex.face {1})).preimage (fst _ _ ≫ M.ι)
  have hcov : ∀ d (x : ((M : SSet.{u}) ⊗ Δ[1]).obj d), x ∈ T₀.obj d ∨ x ∈ T₁.obj d := fun d x ↦ by
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 x.1.2
    · exact ((mem_boundary_one_iff_mem_face _).1 h).imp id fun h ↦
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
  obtain ⟨u, huH, huL⟩ := exists_piecewise T₀ T₁ hcov
    (T₀.ι ≫ ((M.ι ≫ fst _ _) ▷ Δ[1]) ≫ H) (T₁.ι ≫ fst _ _ ≫ M.ι ≫ L)
    (fun d ⟨⟨⟨v, τ⟩, hx⟩, ρ⟩ h₀ h₁ ↦ by
      obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 h₁
      · exact absurd h₀ (notMem_face_zero_of_mem_face_one h)
      · have e := eq_const_of_mem_face h₀
        change τ = _ at e
        subst e
        exact congrArg (fun φ : (Vb : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦ φ.app d (⟨v, h⟩, ρ)) hHr)
  have hu : IsVerticalHomotopy q (M.ι ≫ L ≫ q) u := by
    refine isVerticalHomotopy_mk' ?_ fun k ↦ ?_
    · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      change q.app d (u.app d x) = q.app d (L.app d x.1.1)
      obtain hx | hx := hcov d x
      · refine (congrArg (q.app d) (huH d x hx)).trans ?_
        refine (congrArg (fun φ : V ⊗ Δ[1] ⟶ T ↦ φ.app d (x.1.1.1, x.2)) hH.comp_eq).trans ?_
        exact (congrArg (fun φ : V ⊗ Δ[1] ⟶ T ↦ φ.app d x.1.1) hL.comp_eq).symm
      · exact congrArg (q.app d) (huL d x hx)
    · obtain h | h := hcov _ ((M : SSet.{u}).σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      · rw [huH _ _ h]
        exact hH.isCoCartesianEdge_σ k.1.1
      · rw [huL _ _ h]
        change IsCoCartesianEdge q (L.app _ ((V ⊗ (Δ[1] : SSet.{u})).σ 0 k.1))
        rw [σ_naturality_apply]
        exact isCoCartesianEdge_degenerateEdge hq _
  obtain ⟨G, hG, hGu, hG₀⟩ := IsVerticalHomotopy.extend_zero hq M.ι L u hu (by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨v, τ⟩, hx⟩ ↦ ?_
    obtain h | h := hcov d (⟨(v, τ), hx⟩, stdSimplex.const 1 0 d)
    · refine (huH d _ h).trans ?_
      have e := eq_const_of_mem_face h
      change τ = _ at e
      subst e
      exact congrArg (fun φ : V ⟶ Y ↦ φ.app d v) hH₀
    · exact huL d _ h)
  have hM : ∀ {d} (x : (V ⊗ Δ[1]).obj d) (hx : x ∈ M.obj d),
      (ι₁ ≫ G).app d x = u.app d (⟨x, hx⟩, stdSimplex.const 1 1 d) := fun {d} x hx ↦
    congrArg (fun φ : (M : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦
      φ.app d (⟨x, hx⟩, stdSimplex.const 1 1 d)) hGu
  refine ⟨ι₁ ≫ G, by rw [hG.ι₁_comp, hL.comp_eq], ?_, fun d x hx ↦ ?_, fun z hz ↦ ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    refine (hM (v, stdSimplex.const 1 0 d) ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d)))))).trans ?_
    exact huH d (⟨(v, stdSimplex.const 1 0 d), _⟩, stdSimplex.const 1 1 d)
      (const_mem_face.{u} 0 d)
  · have hxM : x ∈ M.obj d := (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp
        (fun h ↦ (mem_boundary_one_iff_mem_face _).2 (Or.inr h)) id)
    exact (hM x hxM).trans (huL d (⟨x, hxM⟩, stdSimplex.const 1 1 d) hx)
  · exact (isCoCartesianEdge_iff_of_verticalHomotopy hq G _ hG.comp_eq hG.component z).1
      (by rw [hG₀]; exact hz)

/-! ### The parts of the boundary -/

/-- The horn at the last vertex lies in the boundary. -/
theorem hornLast_le_boundary (m : ℕ) :
    (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex) ≤ ∂Δ[m + 1] := fun d x hx h ↦ by
  rw [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall] at hx
  exact hx fun k ↦ Or.inl (h k)

/-- The horn at the last vertex, in the boundary, with parameters. -/
noncomputable def boundaryHorn (S : SSet.{u}) (m : ℕ) :
    S ⊗ (Λ[m + 1, Fin.last (m + 1)] : SSet.{u}) ⟶ S ⊗ (∂Δ[m + 1] : SSet.{u}) :=
  S ◁ Subcomplex.homOfLE (hornLast_le_boundary m)

/-- The face opposite to the last vertex, in the boundary, with parameters. -/
noncomputable def boundaryFace (S : SSet.{u}) (m : ℕ) :
    S ⊗ Δ[m] ⟶ S ⊗ (∂Δ[m + 1] : SSet.{u}) :=
  S ◁ Subcomplex.lift (stdSimplex.δ (Fin.last (m + 1))) (by
    rintro d _ ⟨x, rfl⟩ h
    obtain ⟨l, hl⟩ := h (Fin.last (m + 1))
    exact Fin.succAbove_ne _ _ hl)

/-- The face in the boundary is the face of the simplex. -/
theorem boundaryFace_ι (S : SSet.{u}) (m : ℕ) :
    boundaryFace S m ≫ S ◁ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι = faceIncl S m :=
  rfl

variable (e' : Family (S ⊗ (∂Δ[m + 1] : SSet.{u})))

/-- The part of a family over the boundary over the horn at the last vertex. -/
abbrev boundaryHornPart : e'.total.Subcomplex :=
  (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage
    (e'.proj ≫ snd _ _ ≫ ∂Δ[m + 1].ι)

/-- The part of a family over the boundary over the face opposite to the last vertex. -/
noncomputable abbrev boundaryFacePart : e'.total.Subcomplex :=
  (lastFace m).preimage (e'.proj ≫ snd _ _ ≫ ∂Δ[m + 1].ι)

/-- The inverse of the inclusion of the restriction to the horn. -/
noncomputable def boundaryHornLift :
    (boundaryHornPart e' : SSet.{u}) ⟶ (e'.pull (boundaryHorn S m)).total :=
  (isPullback_pullMap e' (boundaryHorn S m)).lift (boundaryHornPart e').ι
    (lift ((boundaryHornPart e').ι ≫ e'.proj ≫ fst _ _)
      ((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).fromPreimage _))
    rfl

theorem pullMap_boundaryHornLift {d : SimplexCategoryᵒᵖ}
    (t : (boundaryHornPart e' : SSet.{u}).obj d) :
    (e'.pullMap (boundaryHorn S m)).app d ((boundaryHornLift e').app d t) = t.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((isPullback_pullMap e' (boundaryHorn S m)).lift_fst _ _ _) d) t

/-- The inverse of the inclusion of the restriction to the face. -/
noncomputable def boundaryFaceLift :
    (boundaryFacePart e' : SSet.{u}) ⟶ (e'.pull (boundaryFace S m)).total :=
  (isPullback_pullMap e' (boundaryFace S m)).lift (boundaryFacePart e').ι
    ((boundaryFacePart e').ι ≫ e'.proj ≫ S ◁ (∂Δ[m + 1].ι ≫ collapseLast m)) (by
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
      refine Prod.ext rfl (Subtype.ext (out.stdSimplex_ext fun l ↦ ?_))
      refine Eq.trans (castSucc_collapseLast t.2 l).symm (faceIncl_app_vertex
        ((t.1.1.1, (collapseLast m).app d t.1.1.2.1) : (S ⊗ Δ[m] : SSet.{u}).obj d) l).symm)

theorem pullMap_boundaryFaceLift {d : SimplexCategoryᵒᵖ}
    (t : (boundaryFacePart e' : SSet.{u}).obj d) :
    (e'.pullMap (boundaryFace S m)).app d ((boundaryFaceLift e').app d t) = t.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((isPullback_pullMap e' (boundaryFace S m)).lift_fst _ _ _) d) t

/-- The restriction to the face includes injectively. -/
theorem pullMap_boundaryFace_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((e'.pullMap (boundaryFace S m)).app d) := fun a b h ↦ by
  refine app_ext_of_isPullback (isPullback_pullMap e' (boundaryFace S m)) h ?_
  refine faceIncl_injective S m d ?_
  rw [← boundaryFace_ι]
  exact congrArg (fun t : e'.total.obj d ↦ (S ◁ (∂Δ[m + 1] :
    (Δ[m + 1] : SSet.{u}).Subcomplex).ι).app d t.1) h

/-- In the face, the part over the horn is the part over the boundary. -/
theorem pullMap_mem_boundaryHornPart_iff {d : SimplexCategoryᵒᵖ}
    (t : (e'.pull (boundaryFace S m)).total.obj d) :
    (e'.pullMap (boundaryFace S m)).app d t ∈ (boundaryHornPart e').obj d ↔
      t ∈ (boundaryPart (e'.pull (boundaryFace S m))).obj d := by
  have hface : ((faceIncl S m).app d t.1).2 ∈ (lastFace m).obj d :=
    (mem_lastFace_iff _).2 fun l ↦ (faceIncl_app_vertex t.1 l).trans_ne (Fin.castSucc_ne_last _)
  have hc : (collapseLast m).app d ((faceIncl S m).app d t.1).2 = t.1.2 :=
    out.stdSimplex_ext fun l ↦ Fin.castSucc_injective _
      ((castSucc_collapseLast hface l).trans (faceIncl_app_vertex t.1 l))
  have h := collapseLast_mem_boundary_iff hface
  rw [hc] at h
  exact h.symm

/-- A simplex of the restriction to the face lies over the face. -/
theorem pullMap_mem_boundaryFacePart {d : SimplexCategoryᵒᵖ}
    (t : (e'.pull (boundaryFace S m)).total.obj d) :
    (e'.pullMap (boundaryFace S m)).app d t ∈ (boundaryFacePart e').obj d :=
  (mem_lastFace_iff _).2 fun l ↦ (faceIncl_app_vertex t.1 l).trans_ne (Fin.castSucc_ne_last _)

/-- An extension to the part over the horn of the identity of the last fibre, as a map over `S`
that preserves coCartesian edges. -/
theorem exists_hornRetraction (he' : IsCoCartesianFamily e') :
    ∃ r : (boundaryHornPart e' : SSet.{u}) ⟶ (lastFibre e').total,
      r ≫ (lastFibre e').proj = (boundaryHornPart e').ι ≫ e'.proj ≫ fst _ _ ∧
      (∀ t, IsCoCartesianEdge e'.proj t.1 →
        IsCoCartesianEdge (lastFibre e').proj (r.app (op ⦋1⦌) t)) ∧
      ∀ {d} (y : (lastFibre e').total.obj d) (h),
        r.app d ⟨(e'.pullMap _).app d y, h⟩ = y := by
  let sl : S ⟶ S ⊗ (∂Δ[m + 1] : SSet.{u}) := lift (𝟙 S) (SSet.const (lastInBoundary m))
  let A : (Δ[m + 1] : SSet.{u}).Subcomplex := Λ[m + 1, Fin.last (m + 1)]
  let eh := e'.pull (boundaryHorn S m)
  let P : eh.total.Subcomplex :=
    (lastVertex (m + 1)).preimage (eh.proj ≫ snd _ _ ≫ A.ι)
  let U := P.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hU : ∀ {d} (z : (U : SSet.{u}).obj d), z.1.1 ∈ P.obj d := fun z ↦
    ((Subcomplex.mem_unionProd_iff _ _ _).1 z.2).resolve_left fun h ↦ h.elim
  let a : (U : SSet.{u}) ⟶ (lastFibre e').total :=
    e'.pullLift sl (U.ι ≫ fst _ _ ≫ eh.proj ≫ fst _ _)
      (U.ι ≫ fst _ _ ≫ e'.pullMap (boundaryHorn S m)) (by
        refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
        exact Prod.ext rfl (Subtype.ext (out.stdSimplex_ext fun l ↦ hU z l)))
  have ha : a ≫ (lastFibre e').proj = U.ι ≫ fst _ _ ≫ eh.proj ≫ fst _ _ :=
    e'.pullLift_proj _ _ _ _
  have ha' : a ≫ e'.pullMap sl = U.ι ≫ fst _ _ ≫ e'.pullMap (boundaryHorn S m) :=
    e'.pullLift_pullMap _ _ _ _
  obtain ⟨F, hF, hFc, hFa⟩ := exists_marked_extension_last (A := A) (π := eh.proj)
    (range_hornContraction_le m) (he'.pull _) (he'.pull sl) (lastVertex (m + 1))
    (by
      rintro d _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩ l
      change ite (stdSimplex.asOrderHom t l = 0) (stdSimplex.asOrderHom x l) (Fin.last (m + 1)) = _
      rw [hx l, ite_self])
    (fun _ ↦ rfl) ⊥ a ha
    (fun z hz ↦ IsCoCartesianEdge.of_isPullback (isPullback_pullMap e' sl) (by
      refine (congrArg (IsCoCartesianEdge e'.proj) ?_).mpr
        ((isCoCartesianEdge_app_iff_of_isPullback he'
          (isPullback_pullMap e' (boundaryHorn S m)) _).2 hz)
      exact congrArg (fun φ : (U : SSet.{u}) ⟶ e'.total ↦ φ.app _ z) ha'))
  refine ⟨boundaryHornLift e' ≫ lift (𝟙 eh.total) (stdSimplex.isTerminalObj₀.from _) ≫ F,
    ?_, fun t ht ↦ hFc _ (IsCoCartesianEdge.of_isPullback
      (isPullback_pullMap e' (boundaryHorn S m)) ((pullMap_boundaryHornLift e' t).symm ▸ ht)),
    fun {d} y h ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, hF, lift_fst_assoc, Category.id_comp, ← Category.assoc,
      show boundaryHornLift e' ≫ eh.proj = _ from
        (isPullback_pullMap e' (boundaryHorn S m)).lift_snd _ _ _, lift_fst]
  · let t : eh.total.obj d := (boundaryHornLift e').app d ⟨(e'.pullMap sl).app d y, h⟩
    have hz : (t, (stdSimplex.isTerminalObj₀.from eh.total).app d t) ∈ U.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr fun l ↦
        congrArg (fun w : e'.total.obj d ↦ stdSimplex.asOrderHom w.1.2.1 l)
          (pullMap_boundaryHornLift e' ⟨_, h⟩))
    refine (congrArg (fun φ : (U : SSet.{u}) ⟶ (lastFibre e').total ↦ φ.app d ⟨_, hz⟩) hFa).trans ?_
    refine e'.pull_total_ext sl
      (congrArg (fun w : e'.total.obj d ↦ w.1.1) (pullMap_boundaryHornLift e' _)) ?_
    exact (congrArg (fun φ : (U : SSet.{u}) ⟶ e'.total ↦ φ.app d ⟨_, hz⟩) ha').trans
      (pullMap_boundaryHornLift e' _)

/-! ### The comparison -/

/-- The cube of `Fin (m + 1)` with parameters, as the smaller cube times the interval. -/
noncomputable def lastCoordinateIso (X : SSet.{u}) (m : ℕ) :
    (X ⊗ subsetCube.{u} m) ⊗ Δ[1] ≅ X ⊗ subsetCube (m + 1) :=
  α_ _ _ _ ≪≫ whiskerLeftIso X (subsetCube.succIso m).symm

/-- The side of a transport along the boundary of the cube lies over the horn. -/
theorem map_mem_boundaryHornPart {e' : Family (S ⊗ (∂Δ[m + 1] : SSet.{u}))}
    {b : X ⊗ (subsetCube.boundary.{u} (m + 1) : SSet.{u}) ⟶ e'.total}
    (hb : b ≫ e'.proj ≫ S ◁ ∂Δ[m + 1].ι =
      p ⊗ₘ ((subsetCube.boundary (m + 1)).ι ≫ cubeMax (m + 1)))
    {d : SimplexCategoryᵒᵖ} (x : X.obj d) (t : (subsetCube.{u} m).obj d)
    (τ : (Δ[1] : SSet.{u}).obj d)
    (h : t ∈ (subsetCube.boundary m).obj d ∨ (stdSimplex.objEquiv τ).toOrderHom 0 = 1)
    (hI : (subsetCube.joinLast m).app d (t, τ) ∈ (subsetCube.boundary (m + 1)).obj d) :
    b.app d (x, ⟨_, hI⟩) ∈ (boundaryHornPart e').obj d := by
  have h' := congrArg (fun φ : X ⊗ (subsetCube.boundary.{u} (m + 1) : SSet.{u}) ⟶ S ⊗ Δ[m + 1] ↦
    φ.app d (x, ⟨_, hI⟩)) hb
  exact (congrArg (fun z : (S ⊗ (Δ[m + 1] : SSet.{u})).obj d ↦
    z.2 ∈ (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d) h').mpr
      (cubeMax_joinLast_mem_horn t τ h)

/-- The transport at the end `0` of the last coordinate is a transport on the restriction to the
face opposite to the last vertex. -/
theorem exists_faceTransport (he' : IsCoCartesianFamily e')
    (b : X ⊗ (subsetCube.boundary.{u} (m + 1) : SSet.{u}) ⟶ e'.total)
    (hb : b ≫ e'.proj ≫ S ◁ ∂Δ[m + 1].ι =
      p ⊗ₘ ((subsetCube.boundary (m + 1)).ι ≫ cubeMax (m + 1)))
    (hbc : PreservesCoCartesian p e'.proj b)
    (hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : e'.total.obj d),
      t.1.2.1 = stdSimplex.const (m + 1) 0 d →
        ∃! x, ∀ h, b.app d (x, ⟨subsetCube.mk (fun _ ↦ ∅) (fun _ _ _ ↦ subset_rfl), h⟩) = t) :
    ∃ ζ : CubeTransport p (e'.pull (boundaryFace S m)), ∀ d (x : X.obj d)
      (t : (subsetCube.{u} m).obj d) h, (e'.pullMap (boundaryFace S m)).app d (ζ.map.app d (x, t)) =
        b.app d (x, ⟨(subsetCube.joinLast m).app d (t, stdSimplex.const 1 0 d), h⟩) := by
  let b₀ : X ⊗ subsetCube.{u} m ⟶ e'.total :=
    X ◁ Subcomplex.lift (ι₀ ≫ subsetCube.joinLast m) (by
      rintro d _ ⟨t, rfl⟩
      exact (joinLast_mem_boundary_iff _ _).2
        (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d))))) ≫ b
  have hb₀ : b₀ ≫ e'.proj = (p ▷ _ ≫ S ◁ cubeMax m) ≫ boundaryFace S m := by
    have := SSet.mono_whiskerLeft S (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
    rw [← cancel_mono (S ◁ ∂Δ[m + 1].ι), Category.assoc, Category.assoc, Category.assoc,
      boundaryFace_ι, hb]
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ ?_
    refine Prod.ext rfl (out.stdSimplex_ext fun j ↦ ?_)
    refine Eq.trans ?_ (faceIncl_app_vertex (p.app d x, (cubeMax m).app d t) j).symm
    exact (vertexMax_extend (subsetCube.chain t j) _).trans
      (if_neg (show ¬((0 : Fin 2) = 1) by decide))
  let sq := isPullback_pullMap e' (boundaryFace S m)
  have hmap : ∀ {d} (x : X.obj d) (t : (subsetCube.{u} m).obj d) (h),
      (e'.pullMap (boundaryFace S m)).app d ((sq.lift b₀ _ hb₀).app d (x, t)) =
        b.app d (x, ⟨(subsetCube.joinLast m).app d (t, stdSimplex.const 1 0 d), h⟩) :=
    fun {d} x t h ↦ congrArg (fun φ : X ⊗ subsetCube.{u} m ⟶ e'.total ↦ φ.app d (x, t))
      (sq.lift_fst b₀ _ hb₀)
  have hproj : ∀ {d} (z : (X ⊗ subsetCube.{u} m).obj d),
      ((sq.lift b₀ _ hb₀).app d z).1 = (p.app d z.1, (cubeMax m).app d z.2) := fun {d} z ↦
    congrArg (fun φ : X ⊗ subsetCube.{u} m ⟶ S ⊗ Δ[m] ↦ φ.app d z) (sq.lift_snd b₀ _ hb₀)
  refine ⟨⟨sq.lift b₀ _ hb₀, sq.lift_snd _ _ _, fun z hz ↦ ?_, ?_⟩, fun d x t h ↦ hmap x t h⟩
  · refine (isCoCartesianEdge_app_iff_of_isPullback he' sq _).1 ?_
    refine (congrArg (IsCoCartesianEdge e'.proj) (hmap z.1 z.2 ?_)).mpr (hbc _ hz)
    exact (joinLast_mem_boundary_iff _ _).2
      (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 _))))
  · have hempty : ∀ d, (subsetCube.joinLast m).app d
        (subsetCube.mk (fun _ ↦ ∅) (fun _ _ _ ↦ subset_rfl), stdSimplex.const 1 0 d) =
          (subsetCube.mk (fun _ ↦ ∅) (fun _ _ _ ↦ subset_rfl) :
            (subsetCube.{u} (m + 1)).obj d) := fun d ↦ subsetCube.ext fun j ↦ by
      refine Finset.ext fun c ↦ ?_
      change c ∈ subsetCube.extend ∅ (0 : Fin 2) ↔ c ∈ (∅ : Finset (Fin (m + 1)))
      induction c using Fin.lastCases <;> simp
    refine IsPullback.of_forall_isPullback_app fun d ↦ (Limits.Types.isPullback_iff _ _ _ _).2
      ⟨ConcreteCategory.hom_ext _ _ fun x ↦ ?_, fun x x' hxx ↦ ?_, fun t s hts ↦ ?_⟩
    · exact (hproj _).trans (Prod.ext rfl (out.stdSimplex_ext fun j ↦ rfl))
    all_goals
      have hm : (subsetCube.mk (fun _ ↦ ∅) (fun _ _ _ ↦ subset_rfl) :
          (subsetCube.{u} (m + 1)).obj d) ∈ (subsetCube.boundary (m + 1)).obj d := hempty d ▸
        (joinLast_mem_boundary_iff _ _).2
          (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d))))
      have key : ∀ x : X.obj d, (e'.pullMap (boundaryFace S m)).app d ((sq.lift b₀ _ hb₀).app d
          (x, subsetCube.mk (fun _ ↦ ∅) (fun _ _ _ ↦ subset_rfl))) = b.app d (x, ⟨_, hm⟩) :=
        fun x ↦ (hmap x _ ((hempty d).symm ▸ hm)).trans
          (congrArg (fun I ↦ b.app d (x, I)) (Subtype.ext (hempty d)))
    · have hvert : ∀ y : X.obj d, (b.app d (y, ⟨_, hm⟩)).1.2.1 = stdSimplex.const (m + 1) 0 d :=
        fun y ↦ (congrArg (fun φ : X ⊗ (subsetCube.boundary.{u} (m + 1) : SSet.{u}) ⟶
          S ⊗ Δ[m + 1] ↦ (φ.app d (y, ⟨_, hm⟩)).2) hb).trans (out.stdSimplex_ext fun _ ↦ rfl)
      have h := congrArg ((e'.pullMap (boundaryFace S m)).app d) hxx.1
      exact (hbij _ (hvert x)).unique (fun _ ↦ rfl)
        (fun _ ↦ ((key x').symm.trans (h.symm.trans (key x))))
    · change t.1 = (atZero S m).app d s at hts
      obtain ⟨x, hx, -⟩ := hbij ((e'.pullMap (boundaryFace S m)).app d t) (by
        refine out.stdSimplex_ext fun l ↦ ?_
        refine (faceIncl_app_vertex t.1 l).trans ?_
        rw [hts]
        rfl)
      have ht : (sq.lift b₀ _ hb₀).app d (x, subsetCube.mk (fun _ ↦ ∅) (fun _ _ _ ↦ subset_rfl)) =
          t := pullMap_boundaryFace_injective e' d ((key x).trans (hx hm))
      refine ⟨x, ht, ?_⟩
      have := (congrArg Sigma.fst ht).symm.trans (hproj _)
      exact (congrArg Prod.fst (hts.symm.trans this)).symm

/-- **Comparison with the last fibre**: a map over `S` to the last fibre, the identity on it,
preserving coCartesian edges, whose composite with the transport along the boundary of the cube
extends to a map on the whole cube that preserves them. -/
theorem exists_boundary_comparison (he' : IsCoCartesianFamily e') (hp : IsCoCartesianFibration p)
    (b : X ⊗ (subsetCube.boundary.{u} (m + 1) : SSet.{u}) ⟶ e'.total)
    (hb : b ≫ e'.proj ≫ S ◁ ∂Δ[m + 1].ι =
      p ⊗ₘ ((subsetCube.boundary (m + 1)).ι ≫ cubeMax (m + 1)))
    (hbc : PreservesCoCartesian p e'.proj b)
    (hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : e'.total.obj d),
      t.1.2.1 = stdSimplex.const (m + 1) 0 d →
        ∃! x, ∀ h, b.app d (x, ⟨subsetCube.mk (fun _ ↦ ∅) (fun _ _ _ ↦ subset_rfl), h⟩) = t) :
    ∃ A : e'.total ⟶ (lastFibre e').total, A ≫ (lastFibre e').proj = e'.proj ≫ fst _ _ ∧
      (∀ {d} (y : (lastFibre e').total.obj d), A.app d ((e'.pullMap _).app d y) = y) ∧
      (∀ t, IsCoCartesianEdge e'.proj t →
        IsCoCartesianEdge (lastFibre e').proj (A.app (op ⦋1⦌) t)) ∧
      ∃ w : X ⊗ subsetCube.{u} (m + 1) ⟶ (lastFibre e').total,
        w ≫ (lastFibre e').proj = fst _ _ ≫ p ∧
        PreservesCoCartesian p (lastFibre e').proj w ∧
        X ◁ (subsetCube.boundary (m + 1)).ι ≫ w = b ≫ A := by
  obtain ⟨r, hr, hrc, hrl⟩ := exists_hornRetraction e' he'
  obtain ⟨ζ, hζ⟩ := exists_faceTransport e' he' b hb hbc hbij
  have hq : IsCoCartesianFibration (lastFibre e').proj := he'.pull _
  let Y := (lastFibre e').total
  let qY : Y ⟶ S := (lastFibre e').proj
  let V := X ⊗ subsetCube.{u} m
  let Vb : V.Subcomplex := (subsetCube.boundary m).preimage (snd X _)
  let J : V ⊗ Δ[1] ⟶ X ⊗ subsetCube (m + 1) := (lastCoordinateIso X m).hom
  have hJ : ∀ {d} (x : X.obj d) (t : (subsetCube.{u} m).obj d) (τ : (Δ[1] : SSet.{u}).obj d),
      J.app d ((x, t), τ) = (x, (subsetCube.joinLast m).app d (t, τ)) := fun _ _ _ ↦ rfl
  have hM : ∀ {d} (x : X.obj d) (t : (subsetCube.{u} m).obj d) (τ : (Δ[1] : SSet.{u}).obj d),
      ((x, t), τ) ∈ (Vb.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d →
        (subsetCube.joinLast m).app d (t, τ) ∈ (subsetCube.boundary (m + 1)).obj d :=
    fun x t τ h ↦ (joinLast_mem_boundary_iff _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 h)
  -- the side and the end `1`, in the part over the horn
  have hside : ∀ {d} (x : X.obj d) (t : (subsetCube.{u} m).obj d) (τ : (Δ[1] : SSet.{u}).obj d),
      t ∈ (subsetCube.boundary m).obj d →
        (subsetCube.joinLast m).app d (t, τ) ∈ (subsetCube.boundary (m + 1)).obj d :=
    fun x t τ h ↦ (joinLast_mem_boundary_iff _ _).2 (Or.inr h)
  let kside : (Vb : SSet.{u}) ⊗ Δ[1] ⟶ X ⊗ (subsetCube.boundary.{u} (m + 1) : SSet.{u}) :=
    lift (Vb.ι ▷ _ ≫ J ≫ fst _ _) (Subcomplex.lift (Vb.ι ▷ _ ≫ J ≫ snd _ _) (by
      rintro d _ ⟨⟨⟨⟨x, t⟩, ht⟩, τ⟩, rfl⟩
      exact hside x t τ ht))
  let kone : V ⟶ X ⊗ (subsetCube.boundary.{u} (m + 1) : SSet.{u}) :=
    lift (fst _ _) (Subcomplex.lift (ι₁ ≫ J ≫ snd _ _) (by
      rintro d _ ⟨⟨x, t⟩, rfl⟩
      exact (joinLast_mem_boundary_iff _ _).2
        (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inr (const_mem_face.{u} 1 d))))))
  let g : (Vb : SSet.{u}) ⊗ Δ[1] ⟶ Y := Subcomplex.lift (kside ≫ b) (B := boundaryHornPart e') (by
    rintro d _ ⟨⟨⟨⟨x, t⟩, ht⟩, τ⟩, rfl⟩
    exact map_mem_boundaryHornPart hb x t τ (Or.inl ht) _) ≫ r
  let a₁ : V ⟶ Y := Subcomplex.lift (kone ≫ b) (B := boundaryHornPart e') (by
    rintro d _ ⟨⟨x, t⟩, rfl⟩
    exact map_mem_boundaryHornPart hb x t _ (Or.inr rfl) _) ≫ r
  have hbS : ∀ {d} (z : (X ⊗ (subsetCube.boundary.{u} (m + 1) : SSet.{u})).obj d),
      (b.app d z).1.1 = p.app d z.1 := fun {d} z ↦
    congrArg (fun φ : X ⊗ (subsetCube.boundary.{u} (m + 1) : SSet.{u}) ⟶ S ⊗ Δ[m + 1] ↦
      (φ.app d z).1) hb
  have ha₁ : a₁ ≫ qY = fst _ _ ≫ p := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    exact (congrArg (fun φ : (boundaryHornPart e' : SSet.{u}) ⟶ S ↦ φ.app d _) hr).trans (hbS _)
  have ha₁c : PreservesCoCartesian p qY a₁ := fun z hz ↦ hrc _ (hbc _ hz)
  have hgv : IsVerticalHomotopy qY (Vb.ι ≫ a₁ ≫ qY) g := by
    refine isVerticalHomotopy_mk' ?_ fun k ↦ hrc _ (hbc _ (isCoCartesianEdge_degenerateEdge hp k.1.1))
    rw [ha₁]
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    exact (congrArg (fun φ : (boundaryHornPart e' : SSet.{u}) ⟶ S ↦ φ.app d _) hr).trans (hbS _)
  obtain ⟨L, hL, hLg, hL₁⟩ := IsVerticalHomotopy.extend_one hq Vb.ι a₁ g hgv rfl
  rw [ha₁] at hL
  have hL₀c : PreservesCoCartesian p qY (ι₀ ≫ L) := (hL.preserves_iff hq).2 (by rwa [hL₁])
  -- the comparison on the face
  let ef := e'.pull (boundaryFace S m)
  let U := (boundaryPart ef).unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hU : ∀ {d} (z : (ef.total ⊗ Δ[0]).obj d), z ∈ U.obj d →
      (e'.pullMap (boundaryFace S m)).app d z.1 ∈ (boundaryHornPart e').obj d := fun z hz ↦
    (pullMap_mem_boundaryHornPart_iff e' _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hz).resolve_left fun h ↦ h.elim)
  let f₀ : (U : SSet.{u}) ⟶ Y :=
    Subcomplex.lift (U.ι ≫ fst _ _ ≫ e'.pullMap (boundaryFace S m)) (B := boundaryHornPart e') (by
      rintro d _ ⟨z, rfl⟩; exact hU z.1 z.2) ≫ r
  obtain ⟨f, H, hf, hfc, hfa, hHv, hH₀, hH₁, hHr⟩ := exists_comparison (K := (Δ[0] : SSet.{u}))
    (he'.pull (boundaryFace S m)) hp hq ζ ⊥ f₀
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      congrArg (fun φ : (boundaryHornPart e' : SSet.{u}) ⟶ S ↦ φ.app d _) hr)
    (fun z hz ↦ hrc _ ((isCoCartesianEdge_app_iff_of_isPullback he'
      (isPullback_pullMap e' _) _).2 hz))
    (fst _ _ ≫ ι₀ ≫ L) (by rw [Category.assoc, Category.assoc, hL.comp_eq, ι₀_fst_assoc])
    (fun z hz ↦ hL₀c z.1 hz)
    (fun d ⟨⟨x, t⟩, z⟩ ht h ↦ by
      have ht' : t ∈ (subsetCube.boundary m).obj d := ht.resolve_right fun h ↦ h.elim
      refine (congrArg (fun φ : (Vb : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦
        φ.app d (⟨(x, t), ht'⟩, stdSimplex.const 1 0 d)) hLg).trans ?_
      exact congrArg (r.app d) (Subtype.ext (hζ d x t (hside x t _ ht')).symm))
  let sV : V ⟶ V ⊗ Δ[0] := lift (𝟙 V) (stdSimplex.isTerminalObj₀.from V)
  let sE : ef.total ⟶ ef.total ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  let H' : V ⊗ Δ[1] ⟶ Y := sV ▷ _ ≫ H
  have hH' : IsVerticalHomotopy qY (fst _ _ ≫ p) H' := by
    have h := hHv.whiskerRight sV
    rwa [lift_fst_assoc, Category.id_comp] at h
  have hH'₀ : ι₀ ≫ H' = ι₀ ≫ L := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, hH₀, lift_fst_assoc, Category.id_comp]
  have hH'r : Vb.ι ▷ Δ[1] ≫ H' = fst _ _ ≫ Vb.ι ≫ ι₀ ≫ L := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨v, τ⟩ ↦ ?_
    exact congrArg (fun φ : (cubeBoundaryPart X m (⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗
      Δ[1] ⟶ Y ↦ φ.app d (⟨sV.app d v.1, (mem_cubeBoundaryPart_iff _ _).2 (Or.inr v.2)⟩, τ)) hHr
  obtain ⟨w, hw, hw₀, hwL, hwc⟩ := hL.exists_change_zero hq Vb hH' hH'₀ hH'r
  -- the map out of the family
  let Ef := boundaryFacePart e'
  obtain ⟨A, hAr, hAf⟩ := exists_piecewise (boundaryHornPart e') Ef
    (fun d x ↦ mem_horn_or_mem_lastFace (e'.proj.app d x).2.2) r
    (boundaryFaceLift e' ≫ sE ≫ f) fun d x hh hf ↦ by
      have hx : sE.app d ((boundaryFaceLift e').app d ⟨x, hf⟩) ∈ U.obj d :=
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ((pullMap_mem_boundaryHornPart_iff e' _).1
          ((congrArg (· ∈ (boundaryHornPart e').obj d) (pullMap_boundaryFaceLift e' ⟨x, hf⟩)).mpr
            hh)))
      refine Eq.trans ?_ (congrArg (fun φ : (U : SSet.{u}) ⟶ Y ↦ φ.app d ⟨_, hx⟩) hfa).symm
      exact congrArg (r.app d) (Subtype.ext (pullMap_boundaryFaceLift e' ⟨x, hf⟩).symm)
  have hA : A ≫ qY = e'.proj ≫ fst _ _ := SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    obtain hx | hx := mem_horn_or_mem_lastFace (e'.proj.app d x).2.2
    · exact (congrArg (qY.app d) (hAr d x hx)).trans
        (congrArg (fun φ : (boundaryHornPart e' : SSet.{u}) ⟶ S ↦ φ.app d ⟨x, hx⟩) hr)
    · refine (congrArg (qY.app d) (hAf d x hx)).trans ?_
      refine (congrArg (fun φ : ef.total ⊗ Δ[0] ⟶ S ↦
        φ.app d (sE.app d ((boundaryFaceLift e').app d ⟨x, hx⟩))) hf).trans ?_
      exact congrArg (fun t : e'.total.obj d ↦ t.1.1) (pullMap_boundaryFaceLift e' ⟨x, hx⟩)
  refine ⟨A, hA, fun {d} y ↦ ?_, fun t ht ↦ ?_, (lastCoordinateIso X m).inv ≫ w, ?_,
    fun z hz ↦ hwc _ ?_, ?_⟩
  · have hy : (e'.pullMap (lift (𝟙 S) (SSet.const (lastInBoundary m)))).app d y ∈
        (boundaryHornPart e').obj d := by
      induction d using Opposite.rec with | _ d =>
      induction d using SimplexCategory.rec with | _ n =>
      change stdSimplex.const (m + 1) (Fin.last (m + 1)) (op ⦋n⦌) ∈
        (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj _
      rw [mem_horn_iff_notMem_range]
      exact ⟨0, (Fin.succ_ne_zero (Fin.last m)).symm,
        fun ⟨_, hj⟩ ↦ Fin.succ_ne_zero (Fin.last m) hj⟩
    exact (hAr d _ hy).trans (hrl y hy)
  · obtain hx | hx := mem_horn_or_mem_lastFace (e'.proj.app _ t).2.2
    · rw [hAr _ t hx]
      exact hrc _ ht
    · rw [hAf _ t hx]
      exact hfc _ (IsCoCartesianEdge.of_isPullback (isPullback_pullMap e' (boundaryFace S m))
        ((pullMap_boundaryFaceLift e' ⟨t, hx⟩).symm ▸ ht))
  · rw [Category.assoc, hw]
    rfl
  · exact hL.isCoCartesianEdge_app hq _ (hL₀c _ hz) _
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, I⟩ ↦ ?_
    obtain ⟨⟨t, τ⟩, hI⟩ : ∃ y, (subsetCube.joinLast m).app d y = I.1 :=
      ⟨(subsetCube.splitLast m).app d I.1,
        congrArg (fun φ : subsetCube.{u} (m + 1) ⟶ subsetCube (m + 1) ↦ φ.app d I.1)
          (subsetCube.succIso m).hom_inv_id⟩
    obtain ⟨I, hI'⟩ := I
    subst hI
    have e : (lastCoordinateIso X m).inv.app d (x, (subsetCube.joinLast m).app d (t, τ)) =
        ((x, t), τ) :=
      congrArg (fun φ : V ⊗ Δ[1] ⟶ V ⊗ Δ[1] ↦ φ.app d ((x, t), τ))
        (lastCoordinateIso X m).hom_inv_id
    refine (congrArg (w.app d) e).trans ?_
    obtain hτ | ht : τ ∈ (stdSimplex.face {0}).obj d ∨
        ((x, t), τ) ∈ (Vb.unionProd (stdSimplex.face {1})).obj d := by
      obtain h | h := (joinLast_mem_boundary_iff t τ).1 hI'
      · exact ((mem_boundary_one_iff_mem_face _).1 h).imp id fun h ↦
          (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    · have e := eq_const_of_mem_face hτ
      subst e
      refine (congrArg (fun φ : V ⟶ Y ↦ φ.app d (x, t)) hw₀).trans ?_
      refine (congrArg (fun φ : V ⊗ Δ[0] ⟶ Y ↦ φ.app d (sV.app d (x, t))) hH₁).trans ?_
      have hf' : b.app d (x, ⟨_, hI'⟩) ∈ Ef.obj d :=
        hζ d x t hI' ▸ pullMap_mem_boundaryFacePart e' _
      refine Eq.trans ?_ (hAf d _ hf').symm
      refine congrArg (f.app d)
        (Prod.ext ?_ (out.stdSimplex_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
      exact pullMap_boundaryFace_injective e' d
        ((hζ d x t hI').trans (pullMap_boundaryFaceLift e' ⟨_, hf'⟩).symm)
    · refine (hwL d _ ht).trans ?_
      obtain h₁ | hv := (Subcomplex.mem_unionProd_iff _ _ _).1 ht
      · have e := eq_const_of_mem_face h₁
        change τ = _ at e
        subst e
        exact (congrArg (fun φ : V ⟶ Y ↦ φ.app d (x, t)) hL₁).trans (hAr d _ _).symm
      · exact (congrArg (fun φ : (Vb : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦ φ.app d (⟨(x, t), hv⟩, τ))
          hLg).trans (hAr d _ _).symm

end InfinityCat.Straightening
