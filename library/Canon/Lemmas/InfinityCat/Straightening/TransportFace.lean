import Canon.Lemmas.InfinityCat.LeftStraighten.TransportClassified
import Canon.Lemmas.InfinityCat.Straightening.BoundaryPart

/-!
# The last coordinate of a transport

The cube of `Fin (m + 1)` is the cube of `Fin m` times the interval.  At the end `0` of the
interval a transport on a family over `S × Δ[m + 1]` is a transport on the restriction to the face
opposite to the last vertex, and on the boundary of the smaller cube and at the end `1` it lies
over the horn at the last vertex.

## Main definitions

* `InfinityCat.Straightening.faceIncl`, `InfinityCat.Straightening.faceLift`
* `InfinityCat.Straightening.lastCoordinate`
* `InfinityCat.Straightening.CubeTransport.face`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat.Straightening

open LeftStraighten

variable {S X K : SSet.{u}} {p : X ⟶ S} {m : ℕ} {d : SimplexCategoryᵒᵖ}

/-! ### The face opposite to the last vertex -/

/-- The face opposite to the last vertex, with parameters. -/
noncomputable def faceIncl (S : SSet.{u}) (m : ℕ) : S ⊗ Δ[m] ⟶ S ⊗ Δ[m + 1] :=
  S ◁ stdSimplex.δ (Fin.last (m + 1))

/-- The vertices of a simplex of the face in the simplex. -/
theorem faceIncl_app_vertex (x : (S ⊗ Δ[m] : SSet.{u}).obj d) (l : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom ((faceIncl S m).app d x).2 l = (stdSimplex.asOrderHom x.2 l).castSucc := by
  change (Fin.last (m + 1)).succAbove (stdSimplex.asOrderHom x.2 l) = _
  rw [Fin.succAbove_last]

/-- The face is injective. -/
theorem faceIncl_injective (S : SSet.{u}) (m : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((faceIncl S m).app d) := fun x y h ↦ by
  refine Prod.ext (congrArg Prod.fst h :) (out.stdSimplex_ext fun l ↦ Fin.castSucc_injective _ ?_)
  rw [← faceIncl_app_vertex x l, ← faceIncl_app_vertex y l, h]

/-- The part of a family over the face opposite to the last vertex. -/
noncomputable abbrev facePart (e : Family (S ⊗ Δ[m + 1])) : e.total.Subcomplex :=
  (lastFace m).preimage (e.proj ≫ snd S Δ[m + 1])

/-- The part of a family over the horn at the last vertex. -/
abbrev hornPart (e : Family (S ⊗ Δ[m + 1])) : e.total.Subcomplex :=
  (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage (e.proj ≫ snd S Δ[m + 1])

/-- A simplex of the restriction to the face lies over the face. -/
theorem pullMap_mem_facePart {e : Family (S ⊗ Δ[m + 1])}
    (t : (e.pull (faceIncl S m)).total.obj d) :
    (e.pullMap (faceIncl S m)).app d t ∈ (facePart e).obj d :=
  (mem_lastFace_iff _).2 fun l ↦ (faceIncl_app_vertex t.1 l).trans_ne (Fin.castSucc_ne_last _)

/-- The inverse of the inclusion of the restriction to the face. -/
noncomputable def faceLift (e : Family (S ⊗ Δ[m + 1])) :
    (facePart e : SSet.{u}) ⟶ (e.pull (faceIncl S m)).total :=
  (isPullback_pullMap e (faceIncl S m)).lift (facePart e).ι
    ((facePart e).ι ≫ e.proj ≫ S ◁ collapseLast m) (by
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
      refine Prod.ext rfl (out.stdSimplex_ext fun l ↦ ?_)
      exact ((faceIncl_app_vertex _ l).trans (castSucc_collapseLast t.2 l)).symm)

/-- The inverse followed by the inclusion is the inclusion. -/
theorem pullMap_faceLift (e : Family (S ⊗ Δ[m + 1])) (t : (facePart e : SSet.{u}).obj d) :
    (e.pullMap (faceIncl S m)).app d ((faceLift e).app d t) = t.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((isPullback_pullMap e (faceIncl S m)).lift_fst _ _ _) d) t

/-- The restriction to the face includes injectively. -/
theorem pullMap_injective (e : Family (S ⊗ Δ[m + 1])) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((e.pullMap (faceIncl S m)).app d) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain rfl : x = y := faceIncl_injective S m d (congrArg Sigma.fst h)
  exact congrArg (Sigma.mk x) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

/-- The inverse of the inclusion, applied to an included simplex. -/
theorem faceLift_pullMap (e : Family (S ⊗ Δ[m + 1]))
    (t : (e.pull (faceIncl S m)).total.obj d) :
    (faceLift e).app d ⟨_, pullMap_mem_facePart t⟩ = t :=
  pullMap_injective e d (pullMap_faceLift e _)

/-- A simplex of the restriction to the face lies over the horn exactly when it lies over the
boundary of the face. -/
theorem pullMap_mem_hornPart_iff {e : Family (S ⊗ Δ[m + 1])}
    (t : (e.pull (faceIncl S m)).total.obj d) :
    (e.pullMap (faceIncl S m)).app d t ∈ (hornPart e).obj d ↔
      t ∈ (boundaryPart (e.pull (faceIncl S m))).obj d := by
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ n =>
  change ((faceIncl S m).app _ t.1).2 ∈
      (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj _ ↔
    t.1.2 ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj _
  rw [mem_horn_iff_notMem_range, mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 hk
    exact ⟨c, fun ⟨l, hl⟩ ↦ h ⟨l, (faceIncl_app_vertex t.1 l).trans (congrArg Fin.castSucc hl)⟩⟩
  · rintro ⟨c, h⟩
    refine ⟨c.castSucc, Fin.castSucc_ne_last _, fun ⟨l, hl⟩ ↦ h ⟨l, ?_⟩⟩
    exact Fin.castSucc_injective _ ((faceIncl_app_vertex t.1 l).symm.trans hl)

/-- The boundary is the horn at the last vertex and the face opposite to it. -/
theorem mem_boundaryPart_succ_iff {e : Family (S ⊗ Δ[m + 1])} (t : e.total.obj d) :
    t ∈ (boundaryPart e).obj d ↔ t ∈ (hornPart e).obj d ∨ t ∈ (facePart e).obj d := by
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ n =>
  refine Iff.trans ?_ (or_congr Iff.rfl (mem_lastFace_iff _).symm)
  change t.1.2 ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj _ ↔
    t.1.2 ∈ (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj _ ∨ _
  rw [mem_horn_iff_notMem_range, mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : k = Fin.last (m + 1)
    · exact Or.inr fun l hl ↦ hk ⟨l, hl.trans h.symm⟩
    · exact Or.inl ⟨k, h, hk⟩
  · rintro (⟨k, -, hk⟩ | h)
    · exact ⟨k, hk⟩
    · exact ⟨Fin.last (m + 1), fun ⟨l, hl⟩ ↦ h l hl⟩

/-! ### The last coordinate of the cube -/

/-- Maps out of a product with the cube of `Fin (m + 1)`, as homotopies in the last coordinate. -/
noncomputable def lastCoordinate (X K : SSet.{u}) (m : ℕ) :
    ((X ⊗ subsetCube.{u} m) ⊗ K) ⊗ Δ[1] ≅ (X ⊗ subsetCube.{u} (m + 1)) ⊗ K where
  hom := lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _) ≫ subsetCube.joinLast m)) (fst _ _ ≫ snd _ _)
  inv := lift (lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ subsetCube.splitLast m ≫ fst _ _))
    (snd _ _)) (fst _ _ ≫ snd _ _ ≫ subsetCube.splitLast m ≫ snd _ _)
  hom_inv_id := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, t⟩, z⟩, τ⟩ ↦ ?_
    have h : (subsetCube.splitLast m).app d ((subsetCube.joinLast m).app d (t, τ)) = (t, τ) :=
      congrArg (fun φ : subsetCube.{u} m ⊗ Δ[1] ⟶ subsetCube m ⊗ Δ[1] ↦ φ.app d (t, τ))
        (subsetCube.succIso m).inv_hom_id
    exact congrArg (fun y : (subsetCube.{u} m ⊗ Δ[1]).obj d ↦ (((x, y.1), z), y.2)) h
  inv_hom_id := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, z⟩ ↦ ?_
    have h : (subsetCube.joinLast m).app d ((subsetCube.splitLast m).app d t) = t :=
      congrArg (fun φ : subsetCube.{u} (m + 1) ⟶ subsetCube (m + 1) ↦ φ.app d t)
        (subsetCube.succIso m).hom_inv_id
    exact congrArg (fun y ↦ ((x, y), z)) h

/-- The vertex of a chain in the last coordinate: the last vertex once the last element belongs,
else that of the trace. -/
theorem vertexMax_extend (J : Finset (Fin m)) (b : Fin 2) :
    vertexMax (subsetCube.extend J b) =
      if b = 1 then Fin.last (m + 1) else (vertexMax J).castSucc := by
  split_ifs with hb
  · refine le_antisymm (Fin.le_last _) ?_
    exact (Fin.succ_last m).symm.le.trans
      (Finset.le_sup (f := Fin.succ) (subsetCube.last_mem_extend.2 hb))
  · refine le_antisymm (Finset.sup_le fun c hc ↦ ?_) ?_
    · induction c using Fin.lastCases with
      | last => exact absurd (subsetCube.last_mem_extend.1 hc) hb
      | cast c =>
        rw [Fin.succ_castSucc]
        exact Fin.castSucc_le_castSucc_iff.2
          (Finset.le_sup (f := Fin.succ) (subsetCube.castSucc_mem_extend.1 hc))
    · rcases J.eq_empty_or_nonempty with rfl | h
      · rw [vertexMax, Finset.sup_empty]
        exact Nat.zero_le _
      · obtain ⟨a, ha, hav⟩ := Finset.exists_mem_eq_sup _ h Fin.succ
        rw [vertexMax, hav, ← Fin.succ_castSucc]
        exact Finset.le_sup (f := Fin.succ) (subsetCube.castSucc_mem_extend.2 ha)

/-- The boundary of the larger cube in the last coordinate. -/
theorem joinLast_mem_boundary_iff (t : (subsetCube.{u} m).obj d) (τ : (Δ[1] : SSet.{u}).obj d) :
    (subsetCube.joinLast m).app d (t, τ) ∈ (subsetCube.boundary (m + 1)).obj d ↔
      τ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d ∨ t ∈ (subsetCube.boundary m).obj d := by
  rw [subsetCube.boundary_succ_eq_preimage]
  refine Iff.trans (iff_of_eq ?_) (Subcomplex.mem_unionProd_iff _ _ (t, τ))
  exact congrArg (fun y ↦ y ∈ ((subsetCube.boundary m).unionProd ∂Δ[1]).obj d)
    (congrArg (fun φ : subsetCube.{u} m ⊗ Δ[1] ⟶ subsetCube m ⊗ Δ[1] ↦ φ.app d (t, τ))
      (subsetCube.succIso m).inv_hom_id)

/-- On the boundary of the smaller cube and at the end `1` the cube lies over the horn at the last
vertex. -/
theorem cubeMax_joinLast_mem_horn (t : (subsetCube.{u} m).obj d) (τ : (Δ[1] : SSet.{u}).obj d)
    (h : t ∈ (subsetCube.boundary m).obj d ∨ (stdSimplex.objEquiv τ).toOrderHom 0 = 1) :
    (cubeMax (m + 1)).app d ((subsetCube.joinLast m).app d (t, τ)) ∈
      (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d := by
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ n =>
  rw [mem_horn_iff_notMem_range]
  have key : ∀ j, (cubeMax.{u} (m + 1)).app (op ⦋n⦌) ((subsetCube.joinLast m).app _ (t, τ)) j =
      if (stdSimplex.objEquiv τ).toOrderHom j = 1 then Fin.last (m + 1)
      else (vertexMax (subsetCube.chain t j)).castSucc :=
    fun j ↦ vertexMax_extend (subsetCube.chain t j) _
  rcases h with ht | hτ
  · have hb := cubeMax_mem_boundary ht
    rw [mem_boundary_iff_notMem_range] at hb
    obtain ⟨k, hk⟩ := hb
    refine ⟨k.castSucc, Fin.castSucc_ne_last _, fun ⟨j, hj⟩ ↦ ?_⟩
    rw [key] at hj
    split_ifs at hj
    · exact Fin.castSucc_ne_last _ hj.symm
    · exact hk ⟨j, Fin.castSucc_injective _ hj⟩
  · refine ⟨0, (Fin.succ_ne_zero (Fin.last m)).symm, fun ⟨j, hj⟩ ↦ ?_⟩
    rw [key] at hj
    have h1 : (stdSimplex.objEquiv τ).toOrderHom j = (1 : Fin 2) := le_antisymm (Fin.le_last _)
      (hτ.ge.trans ((stdSimplex.objEquiv τ).toOrderHom.monotone (Fin.zero_le j)))
    exact Fin.succ_ne_zero (Fin.last m) ((if_pos h1).symm.trans hj)

namespace CubeTransport

variable {e : Family (S ⊗ Δ[m + 1])}

/-- The end `0` of the last coordinate. -/
noncomputable def bottom (X : SSet.{u}) (m : ℕ) :
    X ⊗ subsetCube.{u} m ⟶ X ⊗ subsetCube.{u} (m + 1) :=
  X ◁ (ι₀ ≫ subsetCube.joinLast m)

/-- The end `0` of the last coordinate lies over the face opposite to the last vertex. -/
theorem bottom_map_proj (ζ : CubeTransport p e) :
    (bottom X m ≫ ζ.map) ≫ e.proj = (p ▷ _ ≫ S ◁ cubeMax m) ≫ faceIncl S m := by
  rw [Category.assoc, ζ.map_proj]
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ ?_
  refine Prod.ext rfl (out.stdSimplex_ext fun j ↦ ?_)
  refine Eq.trans ?_ (faceIncl_app_vertex (p.app d x, (cubeMax m).app d t) j).symm
  exact (vertexMax_extend (subsetCube.chain t j) _).trans
    (if_neg (show ¬((0 : Fin 2) = 1) by decide))

/-- The transport on the face opposite to the last vertex. -/
noncomputable def face (he : IsCoCartesianFamily e) (ζ : CubeTransport p e) :
    CubeTransport p (e.pull (faceIncl S m)) where
  map := (isPullback_pullMap e (faceIncl S m)).lift (bottom X m ≫ ζ.map)
    (p ▷ _ ≫ S ◁ cubeMax m) ζ.bottom_map_proj
  map_proj := (isPullback_pullMap e (faceIncl S m)).lift_snd _ _ _
  preserves z hz := by
    refine (isCoCartesianEdge_app_iff_of_isPullback he (isPullback_pullMap e (faceIncl S m)) _).1 ?_
    refine (congrArg (IsCoCartesianEdge e.proj) ?_).mpr
      (ζ.preserves ((bottom X m).app _ z) hz)
    exact congrArg (fun φ : X ⊗ subsetCube.{u} m ⟶ e.total ↦ φ.app _ z)
      ((isPullback_pullMap e (faceIncl S m)).lift_fst _ _ _)
  isPullback := by
    refine IsPullback.of_right ?_ ?_ (isPullback_pullMap e (faceIncl S m))
    · rw [Category.assoc, (isPullback_pullMap e (faceIncl S m)).lift_fst, ← Category.assoc]
      have h₁ : lift (𝟙 X) (SSet.const (emptyVertex m)) ≫ bottom X m =
          lift (𝟙 X) (SSet.const (emptyVertex (m + 1))) := by
        refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        refine Prod.ext rfl (subsetCube.ext fun j ↦ Finset.ext fun c ↦ ?_)
        change c ∈ subsetCube.extend ∅ (0 : Fin 2) ↔ c ∈ (∅ : Finset (Fin (m + 1)))
        induction c using Fin.lastCases <;> simp
      have h₂ : atZero S m ≫ faceIncl S m = atZero S (m + 1) := by
        refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
        exact Prod.ext rfl (out.stdSimplex_ext fun j ↦ faceIncl_app_vertex _ j)
      rw [h₁, h₂]
      exact ζ.isPullback
    · rw [Category.assoc, (isPullback_pullMap e (faceIncl S m)).lift_snd]
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      exact Prod.ext rfl (out.stdSimplex_ext fun j ↦ rfl)

/-- The transport on the face, read in the family. -/
theorem face_map_pullMap (he : IsCoCartesianFamily e) (ζ : CubeTransport p e)
    (x : X.obj d) (t : (subsetCube.{u} m).obj d) :
    (e.pullMap (faceIncl S m)).app d ((ζ.face he).map.app d (x, t)) =
      ζ.map.app d (x, (subsetCube.joinLast m).app d (t, stdSimplex.const 1 0 d)) :=
  congrArg (fun φ : X ⊗ subsetCube.{u} m ⟶ e.total ↦ φ.app d (x, t))
    ((isPullback_pullMap e (faceIncl S m)).lift_fst _ _ _)

/-- On the boundary of the smaller cube and at the end `1` a transport lies over the horn. -/
theorem map_mem_hornPart (ζ : CubeTransport p e) (x : X.obj d) (t : (subsetCube.{u} m).obj d)
    (τ : (Δ[1] : SSet.{u}).obj d)
    (h : t ∈ (subsetCube.boundary m).obj d ∨ (stdSimplex.objEquiv τ).toOrderHom 0 = 1) :
    ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)) ∈ (hornPart e).obj d := by
  change (e.proj.app d (ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)))).2 ∈
    (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d
  have h' := congrArg (fun φ : X ⊗ subsetCube.{u} (m + 1) ⟶ S ⊗ Δ[m + 1] ↦
    φ.app d (x, (subsetCube.joinLast m).app d (t, τ))) ζ.map_proj
  exact (congrArg (fun z : (S ⊗ (Δ[m + 1] : SSet.{u})).obj d ↦
    z.2 ∈ (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d) h').mpr
      (cubeMax_joinLast_mem_horn t τ h)

end CubeTransport

end InfinityCat.Straightening
