import Canon.Lemmas.InfinityCat.Straightening.Deformation
import Canon.Lemmas.InfinityCat.Straightening.HomotopyEdges
import Canon.Lemmas.InfinityCat.Straightening.TransportFace

/-!
# Maps out of a family, relative to the boundary

For a transport on a coCartesian family over `S × Δ[m]` out of the members of `X`, maps over `S`
from the family to a coCartesian fibration that preserve coCartesian edges are, with parameters
and relative to the part over the boundary, such maps out of `X` times the cube relative to its
boundary, up to vertical homotopy.

The proof is by induction on `m`.  The given map extends from the horn at the last vertex; on the
face opposite to it the difference between the given transported map and this extension is the
same problem with the interval as a further parameter.

## Main results

* `InfinityCat.Straightening.exists_comparison`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat.Straightening

open LeftStraighten

variable {S X Y K : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {m : ℕ}

/-- The boundary of `X` times the cube, with a subobject of the parameters. -/
abbrev cubeBoundaryPart (X : SSet.{u}) (m : ℕ) (K₀ : K.Subcomplex) :
    ((X ⊗ subsetCube.{u} m) ⊗ K).Subcomplex :=
  (Subcomplex.prod (⊤ : X.Subcomplex) (subsetCube.boundary m)).unionProd K₀

/-- The simplices of the boundary of `X` times the cube. -/
theorem mem_cubeBoundaryPart_iff (K₀ : K.Subcomplex) {d : SimplexCategoryᵒᵖ}
    (w : ((X ⊗ subsetCube.{u} m) ⊗ K).obj d) :
    w ∈ (cubeBoundaryPart X m K₀).obj d ↔
      w.2 ∈ K₀.obj d ∨ w.1.2 ∈ (subsetCube.boundary m).obj d :=
  (Subcomplex.mem_unionProd_iff _ _ _).trans (or_congr Iff.rfl ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩)

/-- The parameters and the interval, relative to both subobjects. -/
theorem mem_unionProd_boundary_one_iff (K₀ : K.Subcomplex) {d : SimplexCategoryᵒᵖ} (z : K.obj d)
    (σ : (Δ[1] : SSet.{u}).obj d) :
    ((z, σ) : (K ⊗ Δ[1]).obj d) ∈ (K₀.unionProd ∂Δ[1]).obj d ↔
      ((stdSimplex.objEquiv σ).toOrderHom (Fin.last _) = 0 ∨
        (stdSimplex.objEquiv σ).toOrderHom 0 = 1) ∨ z ∈ K₀.obj d :=
  (Subcomplex.mem_unionProd_iff _ _ _).trans (or_congr subsetCube.mem_boundary_one_iff Iff.rfl)

/-- A map out of a product with the larger cube that preserves coCartesian edges is a vertical
homotopy in the last coordinate. -/
theorem isVerticalHomotopy_lastCoordinate (hp : IsCoCartesianFibration p)
    {g : (X ⊗ subsetCube.{u} (m + 1)) ⊗ K ⟶ Y} (hg : g ≫ q = fst _ _ ≫ fst _ _ ≫ p)
    (hg' : ∀ z : ((X ⊗ subsetCube.{u} (m + 1)) ⊗ K) _⦋1⦌,
      IsCoCartesianEdge p z.1.1 → IsCoCartesianEdge q (g.app _ z)) :
    IsVerticalHomotopy q (fst _ _ ≫ fst _ _ ≫ p) ((lastCoordinate X K m).hom ≫ g) := by
  refine isVerticalHomotopy_mk' ?_ fun w ↦ ?_
  · rw [Category.assoc, hg]
    rfl
  · exact hg' _ (isCoCartesianEdge_degenerateEdge hp w.1.1)

/-- The problem left on the face opposite to the last vertex: the given map at the start of the
interval and the extension at its end and on the boundary. -/
theorem exists_faceProblem {e : Family (S ⊗ Δ[m + 1])} (he : IsCoCartesianFamily e)
    (K₀ : K.Subcomplex) (f₀ : ((boundaryPart e).unionProd K₀ : SSet.{u}) ⟶ Y)
    (hf₀ : f₀ ≫ q = ((boundaryPart e).unionProd K₀).ι ≫ fst _ _ ≫ e.proj ≫ fst _ _)
    (hf₀' : ∀ z : ((boundaryPart e).unionProd K₀ : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge e.proj z.1.1 → IsCoCartesianEdge q (f₀.app _ z))
    (f₁ : e.total ⊗ K ⟶ Y) (hf₁ : f₁ ≫ q = fst _ _ ≫ e.proj ≫ fst _ _)
    (hf₁' : PreservesCoCartesian e.proj q f₁)
    (hf₁a : ∀ d (x : (e.total ⊗ K).obj d), x.1 ∈ (hornPart e).obj d ∨ x.2 ∈ K₀.obj d →
      ∀ hx : x ∈ ((boundaryPart e).unionProd K₀).obj d, f₁.app d x = f₀.app d ⟨x, hx⟩) :
    ∃ a : ((boundaryPart (e.pull (faceIncl S m))).unionProd (K₀.unionProd ∂Δ[1]) : SSet.{u}) ⟶ Y,
      a ≫ q = ((boundaryPart (e.pull (faceIncl S m))).unionProd (K₀.unionProd ∂Δ[1])).ι ≫
        fst _ _ ≫ (e.pull (faceIncl S m)).proj ≫ fst _ _ ∧
      (∀ z, IsCoCartesianEdge (e.pull (faceIncl S m)).proj z.1.1 →
        IsCoCartesianEdge q (a.app _ z)) ∧
      (∀ d t z σ hx, (stdSimplex.objEquiv σ).toOrderHom (Fin.last _) = 0 →
        a.app d ⟨(t, z, σ), hx⟩ = f₀.app d ⟨((e.pullMap (faceIncl S m)).app d t, z),
          (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ((mem_boundaryPart_succ_iff _).2
            (Or.inr (pullMap_mem_facePart t))))⟩) ∧
      ∀ d t z σ hx, (stdSimplex.objEquiv σ).toOrderHom 0 = 1 ∨ z ∈ K₀.obj d ∨
          t ∈ (boundaryPart (e.pull (faceIncl S m))).obj d →
        a.app d ⟨(t, z, σ), hx⟩ = f₁.app d ((e.pullMap (faceIncl S m)).app d t, z) := by
  let e' := e.pull (faceIncl S m)
  let ε := e.pullMap (faceIncl S m)
  let W := (boundaryPart e').unionProd (K₀.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))
  let k : (W : SSet.{u}) ⟶ e.total ⊗ K := lift (W.ι ≫ fst _ _ ≫ ε) (W.ι ≫ snd _ _ ≫ fst _ _)
  have hk : Subcomplex.range k ≤ (boundaryPart e).unionProd K₀ := by
    rintro d _ ⟨x, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr ((mem_boundaryPart_succ_iff _).2 (Or.inr (pullMap_mem_facePart x.1.1))))
  let A : (W : SSet.{u}).Subcomplex :=
    (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).preimage (W.ι ≫ snd _ _ ≫ snd _ _)
  let B : (W : SSet.{u}).Subcomplex :=
    (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (W.ι ≫ snd _ _ ≫ snd _ _) ⊔
      ((hornPart e).unionProd K₀).preimage k
  have hAB : ∀ d (x : (W : SSet.{u}).obj d), x ∈ A.obj d ∨ x ∈ B.obj d := fun d x ↦ by
    obtain ⟨⟨t, z, σ⟩, hx⟩ := x
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · obtain (h | h) | h := (mem_unionProd_boundary_one_iff _ _ _).1 h
      · exact Or.inl (subsetCube.mem_horn_one_zero_iff.2 h)
      · exact Or.inr (Or.inl (subsetCube.mem_horn_one_one_iff.2 h))
      · exact Or.inr (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)))
    · exact Or.inr (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr ((pullMap_mem_hornPart_iff t).2 h))))
  obtain ⟨a, hA, hB⟩ := SSet.exists_piecewise A B hAB (A.ι ≫ Subcomplex.lift k hk ≫ f₀)
    (B.ι ≫ k ≫ f₁) (fun d x hxA hxB ↦ by
      obtain h | h := hxB
      · exact absurd ((eq_const_zero (subsetCube.mem_horn_one_zero_iff.1 hxA)).symm.trans
          (eq_const_one (subsetCube.mem_horn_one_one_iff.1 h)))
          (fun h' ↦ absurd (congrArg (fun t : (Δ[1] : SSet.{u}).obj d ↦
            (stdSimplex.objEquiv t).toOrderHom 0) h') (show ¬((0 : Fin 2) = 1) by decide))
      · exact (hf₁a d _ ((Subcomplex.mem_unionProd_iff _ _ _).1 h).symm _).symm)
  refine ⟨a, SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_, fun x hx ↦ ?_,
    fun d t z σ hx hσ ↦ hA d ⟨(t, z, σ), hx⟩ (subsetCube.mem_horn_one_zero_iff.2 hσ),
    fun d t z σ hx h ↦ hB d ⟨(t, z, σ), hx⟩ (h.imp subsetCube.mem_horn_one_one_iff.2
      fun h ↦ (Subcomplex.mem_unionProd_iff _ _ _).2
        (h.imp id fun ht ↦ (pullMap_mem_hornPart_iff t).2 ht))⟩
  · change q.app d (a.app d x) = x.1.1.1.1
    obtain hx | hx := hAB d x
    · refine (congrArg (q.app d) (hA d x hx)).trans ?_
      exact congrArg (fun φ : ((boundaryPart e).unionProd K₀ : SSet.{u}) ⟶ S ↦ φ.app d _) hf₀
    · refine (congrArg (q.app d) (hB d x hx)).trans ?_
      exact congrArg (fun φ : e.total ⊗ K ⟶ S ↦ φ.app d _) hf₁
  · have hx' := (isCoCartesianEdge_app_iff_of_isPullback he
      (isPullback_pullMap e (faceIncl S m)) x.1.1).2 hx
    obtain h | h := hAB _ x
    · rw [hA _ x h]
      exact hf₀' _ hx'
    · rw [hB _ x h]
      exact hf₁' _ hx'

/-- The deformed extension: a homotopy to the extension from the horn, given on the face by a
solution of the face problem. -/
theorem exists_homotopyOut {e : Family (S ⊗ Δ[m + 1])} (he : IsCoCartesianFamily e)
    (hq : IsCoCartesianFibration q) (K₀ : K.Subcomplex) (f₁ : e.total ⊗ K ⟶ Y)
    (hf₁ : f₁ ≫ q = fst _ _ ≫ e.proj ≫ fst _ _) (hf₁' : PreservesCoCartesian e.proj q f₁)
    (g : (e.pull (faceIncl S m)).total ⊗ (K ⊗ Δ[1]) ⟶ Y)
    (hg : g ≫ q = fst _ _ ≫ (e.pull (faceIncl S m)).proj ≫ fst _ _)
    (hg' : PreservesCoCartesian (e.pull (faceIncl S m)).proj q g)
    (hgf : ∀ d t z (σ : (Δ[1] : SSet.{u}).obj d), (stdSimplex.objEquiv σ).toOrderHom 0 = 1 ∨
        z ∈ K₀.obj d ∨ t ∈ (boundaryPart (e.pull (faceIncl S m))).obj d →
      g.app d (t, z, σ) = f₁.app d ((e.pullMap (faceIncl S m)).app d t, z)) :
    ∃ Φ : (e.total ⊗ K) ⊗ Δ[1] ⟶ Y,
      IsVerticalHomotopy q (fst _ _ ≫ e.proj ≫ fst _ _) Φ ∧
      (∀ d x, Φ.app d (x, stdSimplex.const 1 1 d) = f₁.app d x) ∧
      (∀ d t z σ, Φ.app d (((e.pullMap (faceIncl S m)).app d t, z), σ) = g.app d (t, z, σ)) ∧
      (∀ d (x : (e.total ⊗ K).obj d) σ, x.1 ∈ (hornPart e).obj d ∨ x.2 ∈ K₀.obj d →
        Φ.app d (x, σ) = f₁.app d x) ∧
      PreservesCoCartesian e.proj q (ι₀ ≫ Φ) := by
  let e' := e.pull (faceIncl S m)
  have he' : IsCoCartesianFamily e' := he.pull _
  let M := (hornPart e ⊔ facePart e).unionProd K₀
  let A : ((M : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (facePart e).preimage (fst _ _ ≫ M.ι ≫ fst _ _)
  let B : ((M : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    ((hornPart e).unionProd K₀).preimage (fst _ _ ≫ M.ι)
  let k : (A : SSet.{u}) ⟶ e'.total ⊗ (K ⊗ Δ[1]) :=
    lift (Subcomplex.lift (A.ι ≫ fst _ _ ≫ M.ι ≫ fst _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2) ≫
      faceLift e) (A.ι ≫ lift (fst _ _ ≫ M.ι ≫ snd _ _) (snd _ _))
  have hAB : ∀ d (x : ((M : SSet.{u}) ⊗ Δ[1]).obj d), x ∈ A.obj d ∨ x ∈ B.obj d :=
    fun d ⟨⟨x, hx⟩, σ⟩ ↦ by
      obtain h | h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      · exact Or.inl h
  obtain ⟨u, huA, huB⟩ := SSet.exists_piecewise A B hAB (k ≫ g) (B.ι ≫ fst _ _ ≫ M.ι ≫ f₁)
    (fun d ⟨⟨⟨t, z⟩, ht⟩, σ⟩ hA hB ↦ by
      refine (hgf d ((faceLift e).app d ⟨t, hA⟩) z σ (Or.inr ?_)).trans
        (congrArg (fun t ↦ f₁.app d (t, z)) (pullMap_faceLift e ⟨t, hA⟩))
      refine ((Subcomplex.mem_unionProd_iff _ _ _).1 hB).imp id fun h ↦ ?_
      exact (pullMap_mem_hornPart_iff _).1
        ((congrArg (· ∈ (hornPart e).obj d) (pullMap_faceLift e ⟨t, hA⟩)).mpr h))
  have hu : u ≫ q = fst _ _ ≫ M.ι ≫ f₁ ≫ q := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨t, z⟩, ht⟩, σ⟩ ↦ ?_
    change q.app d (u.app d (⟨(t, z), ht⟩, σ)) = q.app d (f₁.app d (t, z))
    have hq₁ : q.app d (f₁.app d (t, z)) = t.1.1 :=
      congrArg (fun φ : e.total ⊗ K ⟶ S ↦ φ.app d (t, z)) hf₁
    obtain h | h := hAB d (⟨(t, z), ht⟩, σ)
    · rw [huA _ _ h, hq₁]
      refine (congrArg (fun φ : e'.total ⊗ (K ⊗ Δ[1]) ⟶ S ↦
        φ.app d ((faceLift e).app d ⟨t, h⟩, z, σ)) hg).trans ?_
      exact congrArg (fun x : e.total.obj d ↦ x.1.1) (pullMap_faceLift e ⟨t, h⟩)
    · rw [huB _ _ h]
      rfl
  have hu₀ : IsVerticalHomotopy q (M.ι ≫ f₁ ≫ q) u := by
    refine isVerticalHomotopy_mk' hu fun ⟨⟨t, z⟩, ht⟩ ↦ ?_
    obtain h | h := hAB _ ((M : SSet.{u}).σ 0 ⟨(t, z), ht⟩, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    · rw [huA _ _ h]
      refine hg' _ ?_
      have ht' : t ∈ (facePart e).obj (op ⦋0⦌) := by
        have := (facePart e).map (SimplexCategory.δ (0 : Fin 2)).op h
        change e.total.δ 0 (e.total.σ 0 t) ∈ (facePart e).obj _ at this
        have e0 : e.total.δ 0 (e.total.σ 0 t) = t := δ_comp_σ_self_apply (n := 0) 0 t
        exact e0 ▸ this
      exact (congrArg (IsCoCartesianEdge e'.proj)
        (σ_naturality_apply (faceLift e) (0 : Fin 1) ⟨t, ht'⟩).symm).mp
          (isCoCartesianEdge_degenerateEdge he' _)
    · rw [huB _ _ h]
      exact hf₁' _ (isCoCartesianEdge_degenerateEdge he t)
  obtain ⟨Φ, hΦ, hΦu, hΦ₁⟩ := IsVerticalHomotopy.extend_one hq M.ι f₁ u hu₀ (by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change u.app d (x, stdSimplex.const 1 1 d) = f₁.app d x.1
    obtain h | h := hAB d (x, stdSimplex.const 1 1 d)
    · rw [huA _ _ h]
      exact (hgf d ((faceLift e).app d ⟨x.1.1, h⟩) x.1.2 _ (Or.inl rfl)).trans
        (congrArg (fun t ↦ f₁.app d (t, x.1.2)) (pullMap_faceLift e ⟨x.1.1, h⟩))
    · exact huB _ _ h)
  rw [hf₁] at hΦ
  have hM : ∀ d (x : (e.total ⊗ K).obj d) σ (hx : x ∈ M.obj d),
      Φ.app d (x, σ) = u.app d (⟨x, hx⟩, σ) := fun d x σ hx ↦
    congrArg (fun φ : (M : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦ φ.app d (⟨x, hx⟩, σ)) hΦu
  refine ⟨Φ, hΦ, fun d x ↦ congrArg (fun φ : e.total ⊗ K ⟶ Y ↦ φ.app d x) hΦ₁,
    fun d t z σ ↦ ?_, fun d x σ hx ↦ ?_, (hΦ.preserves_iff hq).2 (by rwa [hΦ₁])⟩
  · have hx : ((e.pullMap (faceIncl S m)).app d t, z) ∈ M.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr (pullMap_mem_facePart t)))
    refine ((hM d _ σ hx).trans (huA d (⟨_, hx⟩, σ) (pullMap_mem_facePart t))).trans ?_
    exact congrArg (fun t ↦ g.app d (t, z, σ)) (faceLift_pullMap e t)
  · exact (hM d x σ ((Subcomplex.mem_unionProd_iff _ _ _).2
      (hx.symm.imp id Or.inl))).trans (huB d (⟨x, _⟩, σ)
        ((Subcomplex.mem_unionProd_iff _ _ _).2 hx.symm))


/-- A stable part of the simplex: the horn at the last vertex is kept by the contraction. -/
theorem range_hornContraction_le (m : ℕ) :
    Subcomplex.range ((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫
      simplexToLast (m + 1)) ≤ Λ[m + 1, Fin.last (m + 1)] := by
  rintro d _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ n =>
  rw [mem_horn_iff_notMem_range] at hx ⊢
  obtain ⟨k, hk, h⟩ := hx
  refine ⟨k, hk, fun ⟨j, hj⟩ ↦ ?_⟩
  change ite (stdSimplex.asOrderHom t j = 0) (stdSimplex.asOrderHom x j) (Fin.last (m + 1)) = k
    at hj
  split_ifs at hj
  · exact h ⟨j, hj⟩
  · exact hk hj.symm

/-- The extension from the part over the horn at the last vertex. -/
theorem exists_hornExtension {e : Family (S ⊗ Δ[m + 1])} (he : IsCoCartesianFamily e)
    (hq : IsCoCartesianFibration q) (K₀ : K.Subcomplex)
    (f₀ : ((boundaryPart e).unionProd K₀ : SSet.{u}) ⟶ Y)
    (hf₀ : f₀ ≫ q = ((boundaryPart e).unionProd K₀).ι ≫ fst _ _ ≫ e.proj ≫ fst _ _)
    (hf₀' : ∀ z : ((boundaryPart e).unionProd K₀ : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge e.proj z.1.1 → IsCoCartesianEdge q (f₀.app _ z)) :
    ∃ f₁ : e.total ⊗ K ⟶ Y, f₁ ≫ q = fst _ _ ≫ e.proj ≫ fst _ _ ∧
      PreservesCoCartesian e.proj q f₁ ∧
      ∀ d (x : (e.total ⊗ K).obj d), x.1 ∈ (hornPart e).obj d ∨ x.2 ∈ K₀.obj d →
        ∀ hx : x ∈ ((boundaryPart e).unionProd K₀).obj d, f₁.app d x = f₀.app d ⟨x, hx⟩ := by
  let Kh : (S ⊗ Δ[m + 1]) ⊗ Δ[1] ⟶ S ⊗ Δ[m + 1] :=
    lift (fst _ _ ≫ fst _ _) (snd S (Δ[m + 1] : SSet.{u}) ▷ Δ[1] ≫ simplexToLast (m + 1))
  let B' : (S ⊗ (Δ[m + 1] : SSet.{u})).Subcomplex :=
    (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage (snd _ _)
  have hle : (B'.preimage e.proj).unionProd K₀ ≤ (boundaryPart e).unionProd K₀ := fun d x hx ↦
    (Subcomplex.mem_unionProd_iff _ _ _).2 (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id
      fun h ↦ (mem_boundaryPart_succ_iff _).2 (Or.inl h))
  obtain ⟨f₁, hf₁, hf₁', hf₁e⟩ := exists_marked_extension_of_deformation he hq (fst S _) Kh
    (lift_fst _ _) (by
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨s, x⟩ ↦ ?_
      exact Prod.ext rfl
        (congrArg (fun φ : (Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1] ↦ φ.app d x) (ι₀_simplexToLast _)))
    B'
    (by
      rintro d _ ⟨⟨⟨⟨s, x⟩, hx⟩, t⟩, rfl⟩
      exact range_hornContraction_le m d ⟨(⟨x, hx⟩, t), rfl⟩)
    (by
      rintro d _ ⟨⟨s, x⟩, rfl⟩
      refine range_ι₁_simplexToLast_le
        (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex) ?_ d ⟨x, rfl⟩
      rw [mem_horn_iff_notMem_range]
      exact ⟨0, (Fin.succ_ne_zero (Fin.last m)).symm,
        fun ⟨_, hj⟩ ↦ Fin.succ_ne_zero (Fin.last m) hj⟩)
    K₀ (Subcomplex.homOfLE hle ≫ f₀) (by rw [Category.assoc, hf₀]; rfl) (fun z hz ↦ hf₀' _ hz)
  refine ⟨f₁, hf₁, hf₁', fun d x hx _ ↦ ?_⟩
  exact congrArg (fun φ : ((B'.preimage e.proj).unionProd K₀ : SSet.{u}) ⟶ Y ↦
    φ.app d ⟨x, (Subcomplex.mem_unionProd_iff _ _ _).2 hx.symm⟩) hf₁e

/-- The homotopy of the induction step, from the homotopies in the last coordinate, on the face
and out of the family. -/
theorem exists_stepHomotopy {e : Family (S ⊗ Δ[m + 1])} (he : IsCoCartesianFamily e)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) (ζ : CubeTransport p e)
    (K₀ : K.Subcomplex) (c : (X ⊗ subsetCube.{u} (m + 1)) ⊗ K ⟶ Y)
    (hc : c ≫ q = fst _ _ ≫ fst _ _ ≫ p)
    (hc' : ∀ z : ((X ⊗ subsetCube.{u} (m + 1)) ⊗ K) _⦋1⦌,
      IsCoCartesianEdge p z.1.1 → IsCoCartesianEdge q (c.app _ z))
    (f₁ : e.total ⊗ K ⟶ Y)
    (hcf₁ : ∀ d (x : X.obj d) (t : (subsetCube.{u} m).obj d) (τ : (Δ[1] : SSet.{u}).obj d)
        (z : K.obj d), (stdSimplex.objEquiv τ).toOrderHom 0 = 1 ∨
          ((x, t), z) ∈ (cubeBoundaryPart X m K₀).obj d →
      c.app d ((x, (subsetCube.joinLast m).app d (t, τ)), z) =
        f₁.app d (ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)), z))
    (L : (((X ⊗ subsetCube.{u} m) ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y)
    (hL : IsVerticalHomotopy q (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ p) L)
    (hL' : IsVerticalHomotopy q (fst _ _ ≫ fst _ _ ≫ p) (ι₀ ≫ L))
    (hLv : ∀ d x t z (σ τ : (Δ[1] : SSet.{u}).obj d),
      ((stdSimplex.objEquiv σ).toOrderHom (Fin.last _) = 0 ∨
          (stdSimplex.objEquiv τ).toOrderHom 0 = 1 ∨
          ((x, t), z) ∈ (cubeBoundaryPart X m K₀).obj d →
        L.app d ((((x, t), z), σ), τ) = c.app d ((x, (subsetCube.joinLast m).app d (t, τ)), z)) ∧
      ((stdSimplex.objEquiv σ).toOrderHom 0 = 1 → L.app d ((((x, t), z), σ), τ) =
        f₁.app d (ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)), z)))
    (g : (e.pull (faceIncl S m)).total ⊗ (K ⊗ Δ[1]) ⟶ Y)
    (hg' : PreservesCoCartesian (e.pull (faceIncl S m)).proj q g)
    (H₄ : ((X ⊗ subsetCube.{u} m) ⊗ (K ⊗ Δ[1])) ⊗ Δ[1] ⟶ Y)
    (hH₄ : IsVerticalHomotopy q (fst _ _ ≫ fst _ _ ≫ p) H₄)
    (h₄₀ : ∀ d x t z (σ ρ : (Δ[1] : SSet.{u}).obj d),
      (stdSimplex.objEquiv ρ).toOrderHom (Fin.last _) = 0 ∨
        (stdSimplex.objEquiv σ).toOrderHom (Fin.last _) = 0 ∨
        (stdSimplex.objEquiv σ).toOrderHom 0 = 1 ∨
        ((x, t), z) ∈ (cubeBoundaryPart X m K₀).obj d →
      H₄.app d (((x, t), z, σ), ρ) = L.app d ((((x, t), z), σ), stdSimplex.const 1 0 d))
    (h₄₁ : ∀ d x t z (σ ρ : (Δ[1] : SSet.{u}).obj d),
      (stdSimplex.objEquiv ρ).toOrderHom 0 = 1 →
      H₄.app d (((x, t), z, σ), ρ) = g.app d ((ζ.face he).map.app d (x, t), z, σ))
    (Φ : (e.total ⊗ K) ⊗ Δ[1] ⟶ Y)
    (hΦ : IsVerticalHomotopy q (fst _ _ ≫ e.proj ≫ fst _ _) Φ)
    (hΦ₁ : ∀ d x, Φ.app d (x, stdSimplex.const 1 1 d) = f₁.app d x)
    (hΦg : ∀ d t z σ, Φ.app d (((e.pullMap (faceIncl S m)).app d t, z), σ) = g.app d (t, z, σ))
    (hΦf : ∀ d (x : (e.total ⊗ K).obj d) σ, x.1 ∈ (hornPart e).obj d ∨ x.2 ∈ K₀.obj d →
      Φ.app d (x, σ) = f₁.app d x) :
    ∃ H : ((X ⊗ subsetCube.{u} (m + 1)) ⊗ K) ⊗ Δ[1] ⟶ Y,
      IsVerticalHomotopy q (fst _ _ ≫ fst _ _ ≫ p) H ∧ ι₀ ≫ H = c ∧
      ι₁ ≫ H = ζ.map ▷ K ≫ ι₀ ≫ Φ ∧
      (cubeBoundaryPart X (m + 1) K₀).ι ▷ Δ[1] ≫ H =
        fst _ _ ≫ (cubeBoundaryPart X (m + 1) K₀).ι ≫ c := by
  let Z := (X ⊗ subsetCube.{u} m) ⊗ K
  let φ := (lastCoordinate X K m).hom
  let A := (cubeBoundaryPart X m K₀).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let swap : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Z ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  -- the two homotopies in the parameter
  let H₀ : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y := swap ≫ L
  let H₁ : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y := (φ ≫ ζ.map ▷ K) ▷ Δ[1] ≫ Φ
  have hH₁ : IsVerticalHomotopy q (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ p) H₁ := by
    have h := hΦ.whiskerRight (φ ≫ ζ.map ▷ K)
    have e₁ : (φ ≫ ζ.map ▷ K) ≫ fst _ _ ≫ e.proj ≫ fst _ _ = fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ p := by
      rw [Category.assoc, whiskerRight_fst_assoc, reassoc_of% ζ.map_proj]
      rfl
    rwa [e₁] at h
  have hL₀ : ∀ (w : Z _⦋0⦌) (τ : (Δ[1] : SSet.{u}) _⦋0⦌), IsCoCartesianEdge q (L.app _
      (((Z.σ 0 w, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))), (Δ[1] : SSet.{u}).σ 0 τ) :
        ((Z ⊗ Δ[1]) ⊗ Δ[1]) _⦋1⦌)) := by
    rintro ⟨⟨x, t⟩, z⟩ τ
    by_cases h : (stdSimplex.objEquiv τ).toOrderHom (Fin.last _) = 0
    · obtain rfl := eq_const_zero h
      exact hL'.isCoCartesianEdge_σ ((x, t), z)
    · have h₁ : (stdSimplex.objEquiv τ).toOrderHom 0 = 1 := by
        have h' : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
        exact h' _ h
      refine (congrArg (IsCoCartesianEdge q) ((hLv (op ⦋1⦌) (X.σ 0 x)
        ((subsetCube.{u} m).σ 0 t) (K.σ 0 z) _ _).1 (Or.inr (Or.inl h₁)))).mpr ?_
      refine hc' _ ?_
      exact isCoCartesianEdge_degenerateEdge hp x
  have hH₀ : IsVerticalHomotopy q (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ p) H₀ :=
    isVerticalHomotopy_mk' (by rw [Category.assoc, hL.comp_eq]; rfl) fun w ↦ hL₀ w.1 w.2
  have hend : ι₁ ≫ H₀ = ι₁ ≫ H₁ :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, t⟩, z⟩, τ⟩ ↦
      ((hLv d x t z (stdSimplex.const 1 1 d) τ).2 rfl).trans
        (hΦ₁ d (ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)), z)).symm
  -- the square between them on the boundary
  let P₀ : (((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).Subcomplex :=
    (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).preimage (fst _ _ ≫ fst _ _ ≫ A.ι ≫ snd _ _)
  let P₁ : (((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).Subcomplex :=
    (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (fst _ _ ≫ fst _ _ ≫ A.ι ≫ snd _ _) ⊔
      (cubeBoundaryPart X m K₀).preimage (fst _ _ ≫ fst _ _ ≫ A.ι ≫ fst _ _)
  have hP : ∀ d (x : (((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj d),
      x ∈ P₀.obj d ∨ x ∈ P₁.obj d := fun d ⟨⟨⟨⟨w, τ⟩, hw⟩, ρ⟩, σ⟩ ↦ by
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hw
    · exact (subsetCube.mem_boundary_one_iff.1 h).imp subsetCube.mem_horn_one_zero_iff.2
        fun h ↦ Or.inl (subsetCube.mem_horn_one_one_iff.2 h)
    · exact Or.inr (Or.inr h)
  let k₀ : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((X ⊗ subsetCube.{u} m) ⊗ (K ⊗ Δ[1])) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _ ≫ A.ι ≫ fst _ _ ≫ fst _ _)
      (lift (fst _ _ ≫ fst _ _ ≫ A.ι ≫ fst _ _ ≫ snd _ _) (snd _ _))) (fst _ _ ≫ snd _ _)
  let k₁ : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (X ⊗ subsetCube.{u} (m + 1)) ⊗ K :=
    fst _ _ ≫ fst _ _ ≫ A.ι ≫ φ
  obtain ⟨R, hR₀', hR₁'⟩ := SSet.exists_piecewise P₀ P₁ hP (P₀.ι ≫ k₀ ≫ H₄) (P₁.ι ≫ k₁ ≫ c)
    (fun d ⟨⟨⟨⟨⟨⟨x, t⟩, z⟩, τ⟩, hw⟩, ρ⟩, σ⟩ hA hB ↦ by
      have h0 := subsetCube.mem_horn_one_zero_iff.1 hA
      obtain rfl : τ = stdSimplex.const 1 0 d := eq_const_zero h0
      obtain h | h := hB
      · exact absurd (subsetCube.mem_horn_one_one_iff.1 h) (show ¬((0 : Fin 2) = 1) by decide)
      · exact (h₄₀ d x t z σ ρ (Or.inr (Or.inr (Or.inr h)))).trans
          ((hLv d x t z σ _).1 (Or.inr (Or.inr h))))
  have hR : IsVerticalHomotopy q (fst _ _ ≫ A.ι ≫ fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ p) R := by
    refine isVerticalHomotopy_mk' ?_ ?_
    · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      change q.app d (R.app d x) = p.app d x.1.1.1.1.1.1
      obtain h | h := hP d x
      · rw [hR₀' d x h]
        exact congrArg (fun φ : ((X ⊗ subsetCube.{u} m) ⊗ (K ⊗ Δ[1])) ⊗ Δ[1] ⟶ S ↦
          φ.app d (k₀.app d x)) hH₄.comp_eq
      · rw [hR₁' d x h]
        exact congrArg (fun φ : (X ⊗ subsetCube.{u} (m + 1)) ⊗ K ⟶ S ↦ φ.app d (k₁.app d x)) hc
    · rintro ⟨⟨⟨⟨⟨x, t⟩, z⟩, τ⟩, hw⟩, ρ⟩
      obtain h | h := hP _ ((((A : SSet.{u}) ⊗ Δ[1]).σ 0 (⟨(((x, t), z), τ), hw⟩, ρ)),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      · rw [hR₀' _ _ h]
        by_cases hρ : (stdSimplex.objEquiv ρ).toOrderHom (Fin.last _) = 0
        · obtain rfl := eq_const_zero hρ
          refine (congrArg (IsCoCartesianEdge q) (h₄₀ _ _ _ _ _ _ (Or.inl rfl))).mpr ?_
          exact hL₀ ((x, t), z) (stdSimplex.const 1 0 _)
        · have hρ₁ : (stdSimplex.objEquiv ρ).toOrderHom 0 = 1 := by
            have h' : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
            exact h' _ hρ
          refine (congrArg (IsCoCartesianEdge q) (h₄₁ _ _ _ _ _ _ hρ₁)).mpr ?_
          exact hg' _ ((ζ.face he).preserves _ (isCoCartesianEdge_degenerateEdge hp x))
      · rw [hR₁' _ _ h]
        exact hc' _ (isCoCartesianEdge_degenerateEdge hp x)
  have hR₀ : (ι₀ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ R = A.ι ▷ Δ[1] ≫ H₀ :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨⟨x, t⟩, z⟩, τ⟩, hw⟩, σ⟩ ↦ by
      change R.app d ((⟨(((x, t), z), τ), hw⟩, stdSimplex.const 1 0 d), σ) =
        L.app d ((((x, t), z), σ), τ)
      obtain h | h := hP d ((⟨(((x, t), z), τ), hw⟩, stdSimplex.const 1 0 d), σ)
      · obtain rfl : τ = stdSimplex.const 1 0 d :=
          eq_const_zero (subsetCube.mem_horn_one_zero_iff.1 h)
        exact (hR₀' _ _ h).trans (h₄₀ d x t z σ _ (Or.inl rfl))
      · exact (hR₁' _ _ h).trans ((hLv d x t z σ τ).1
          (Or.inr (h.imp subsetCube.mem_horn_one_one_iff.1 id))).symm
  have hR₁ : (ι₁ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ R = A.ι ▷ Δ[1] ≫ H₁ :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨⟨x, t⟩, z⟩, τ⟩, hw⟩, σ⟩ ↦ by
      change R.app d ((⟨(((x, t), z), τ), hw⟩, stdSimplex.const 1 1 d), σ) =
        Φ.app d ((ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)), z), σ)
      obtain h | h := hP d ((⟨(((x, t), z), τ), hw⟩, stdSimplex.const 1 1 d), σ)
      · obtain rfl : τ = stdSimplex.const 1 0 d :=
          eq_const_zero (subsetCube.mem_horn_one_zero_iff.1 h)
        refine (hR₀' _ _ h).trans ((h₄₁ d x t z σ _ rfl).trans ?_)
        rw [← hΦg, CubeTransport.face_map_pullMap]
      · have h' := h.imp subsetCube.mem_horn_one_one_iff.1 id
        refine (hR₁' _ _ h).trans ((hcf₁ d x t τ z h').trans (hΦf d _ σ ?_).symm)
        obtain h' | h' := h'
        · exact Or.inl (ζ.map_mem_hornPart x t τ (Or.inr h'))
        · exact ((mem_cubeBoundaryPart_iff _ _).1 h').symm.imp
            (fun h'' ↦ ζ.map_mem_hornPart x t τ (Or.inl h'')) id
  have hR₂ : ι₁ ≫ R = fst _ _ ≫ A.ι ≫ ι₁ ≫ H₀ :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨⟨x, t⟩, z⟩, τ⟩, hw⟩, ρ⟩ ↦ by
      change R.app d ((⟨(((x, t), z), τ), hw⟩, ρ), stdSimplex.const 1 1 d) =
        L.app d ((((x, t), z), stdSimplex.const 1 1 d), τ)
      obtain h | h := hP d ((⟨(((x, t), z), τ), hw⟩, ρ), stdSimplex.const 1 1 d)
      · obtain rfl : τ = stdSimplex.const 1 0 d :=
          eq_const_zero (subsetCube.mem_horn_one_zero_iff.1 h)
        exact (hR₀' _ _ h).trans (h₄₀ d x t z _ ρ (Or.inr (Or.inr (Or.inl rfl))))
      · exact (hR₁' _ _ h).trans ((hLv d x t z _ τ).1
          (Or.inr (h.imp subsetCube.mem_horn_one_one_iff.1 id))).symm
  obtain ⟨G, -, hGA, hG₀, hG₁, -, hG⟩ := exists_square hq A hH₀ hH₁ hend R hR hR₀ hR₁ hR₂
  refine ⟨(lastCoordinate X K m).inv ▷ Δ[1] ≫ ι₀ ≫ G, ?_, ?_, ?_, ?_⟩
  · have h := hG.whiskerRight (lastCoordinate X K m).inv
    have e₁ : (lastCoordinate X K m).inv ≫ fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ p =
        fst _ _ ≫ fst _ _ ≫ p := rfl
    rwa [e₁] at h
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, z⟩ ↦ ?_
    refine (congrArg (fun ψ : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y ↦ ψ.app d
      ((lastCoordinate X K m).inv.app d ((x, t), z), stdSimplex.const 1 0 d)) hG₀).trans ?_
    refine ((hLv d _ _ _ _ _).1 (Or.inl rfl)).trans ?_
    exact congrArg (fun ψ : (X ⊗ subsetCube.{u} (m + 1)) ⊗ K ⟶ _ ↦ c.app d (ψ.app d ((x, t), z)))
      (lastCoordinate X K m).inv_hom_id
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, z⟩ ↦ ?_
    refine (congrArg (fun ψ : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y ↦ ψ.app d
      ((lastCoordinate X K m).inv.app d ((x, t), z), stdSimplex.const 1 0 d)) hG₁).trans ?_
    exact congrArg (fun ψ : (X ⊗ subsetCube.{u} (m + 1)) ⊗ K ⟶ _ ↦
      Φ.app d ((ζ.map ▷ K).app d (ψ.app d ((x, t), z)), stdSimplex.const 1 0 d))
      (lastCoordinate X K m).inv_hom_id
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨x, t⟩, z⟩, hx⟩, ρ⟩ ↦ ?_
    obtain ⟨⟨t', τ⟩, ht⟩ : ∃ y, (subsetCube.splitLast m).app d t = y := ⟨_, rfl⟩
    have htj : (subsetCube.joinLast m).app d (t', τ) = t := by
      rw [← ht]
      exact congrArg (fun ψ : subsetCube.{u} (m + 1) ⟶ subsetCube (m + 1) ↦ ψ.app d t)
        (subsetCube.succIso m).hom_inv_id
    have hw : ((((x, t'), z), τ) : (Z ⊗ Δ[1]).obj d) ∈ A.obj d := by
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      obtain h | h := (mem_cubeBoundaryPart_iff _ _).1 hx
      · exact Or.inr ((mem_cubeBoundaryPart_iff _ _).2 (Or.inl h))
      · exact ((joinLast_mem_boundary_iff t' τ).1 (htj.symm ▸ h)).imp id
          fun h ↦ (mem_cubeBoundaryPart_iff _ _).2 (Or.inr h)
    change G.app d (((((x, ((subsetCube.splitLast m).app d t).1), z),
      ((subsetCube.splitLast m).app d t).2), ρ), stdSimplex.const 1 0 d) = c.app d ((x, t), z)
    rw [ht, ← htj]
    refine (congrArg (fun ψ : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y ↦
      ψ.app d ((⟨_, hw⟩, ρ), stdSimplex.const 1 0 d)) hGA).trans ?_
    obtain h | h := hP d ((⟨(((x, t'), z), τ), hw⟩, ρ), stdSimplex.const 1 0 d)
    · obtain rfl : τ = stdSimplex.const 1 0 d :=
        eq_const_zero (subsetCube.mem_horn_one_zero_iff.1 h)
      exact (hR₀' _ _ h).trans ((h₄₀ d x t' z _ ρ (Or.inr (Or.inl rfl))).trans
        ((hLv d x t' z _ _).1 (Or.inl rfl)))
    · exact hR₁' _ _ h

/-- The comparison for a family over the point: the transport is an isomorphism. -/
theorem exists_comparison_zero {e : Family (S ⊗ Δ[0])} (he : IsCoCartesianFamily e)
    (hq : IsCoCartesianFibration q) (ζ : CubeTransport p e)
    (K₀ : K.Subcomplex) (f₀ : ((boundaryPart e).unionProd K₀ : SSet.{u}) ⟶ Y)
    (c : (X ⊗ subsetCube.{u} 0) ⊗ K ⟶ Y) (hc : c ≫ q = fst _ _ ≫ fst _ _ ≫ p)
    (hc' : ∀ z : ((X ⊗ subsetCube.{u} 0) ⊗ K) _⦋1⦌,
      IsCoCartesianEdge p z.1.1 → IsCoCartesianEdge q (c.app _ z))
    (hcf : ∀ d (x : ((X ⊗ subsetCube.{u} 0) ⊗ K).obj d),
      x.1.2 ∈ (subsetCube.boundary 0).obj d ∨ x.2 ∈ K₀.obj d →
      ∀ h, c.app d x = f₀.app d ⟨(ζ.map.app d x.1, x.2), h⟩) :
    ∃ (f : e.total ⊗ K ⟶ Y) (H : ((X ⊗ subsetCube.{u} 0) ⊗ K) ⊗ Δ[1] ⟶ Y),
      f ≫ q = fst _ _ ≫ e.proj ≫ fst _ _ ∧ PreservesCoCartesian e.proj q f ∧
      ((boundaryPart e).unionProd K₀).ι ≫ f = f₀ ∧
      IsVerticalHomotopy q (fst _ _ ≫ fst _ _ ≫ p) H ∧ ι₀ ≫ H = c ∧ ι₁ ≫ H = ζ.map ▷ K ≫ f ∧
      (cubeBoundaryPart X 0 K₀).ι ▷ Δ[1] ≫ H = fst _ _ ≫ (cubeBoundaryPart X 0 K₀).ι ≫ c := by
  let j : X ⟶ X ⊗ subsetCube.{u} 0 := lift (𝟙 X) (SSet.const (emptyVertex 0))
  let ψ : X ⟶ e.total := j ≫ ζ.map
  have : IsIso (atZero S 0) := by
    refine ⟨fst _ _, lift_fst _ _, SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_⟩
    exact Prod.ext rfl (out.stdSimplex_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  have : IsIso ψ := ζ.isPullback.isIso_fst_of_isIso
  have hj : ∀ {d} (x : (X ⊗ subsetCube.{u} 0).obj d), j.app d x.1 = x := fun {d} x ↦
    Prod.ext rfl (subsetCube.ext fun _ ↦ Subsingleton.elim _ _)
  have hψ : ∀ {d} (x : (X ⊗ subsetCube.{u} 0).obj d), (inv ψ).app d (ζ.map.app d x) = x.1 :=
    fun {d} x ↦ by
      rw [← hj x]
      exact congrArg (fun φ : X ⟶ X ↦ φ.app d x.1) (IsIso.hom_inv_id ψ)
  have hψ' : ∀ {d} (t : e.total.obj d), ζ.map.app d (j.app d ((inv ψ).app d t)) = t :=
    fun {d} t ↦ congrArg (fun φ : e.total ⟶ e.total ↦ φ.app d t) (IsIso.inv_hom_id ψ)
  refine ⟨(inv ψ ≫ j) ▷ K ≫ c, fst _ _ ≫ c, ?_, ?_, ?_, hc ▸ isVerticalHomotopy_fst hq c,
    ι₀_fst_assoc _ c, ?_, whiskerRight_fst_assoc _ _ c⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, z⟩ ↦ ?_
    refine (congrArg (fun φ : (X ⊗ subsetCube.{u} 0) ⊗ K ⟶ S ↦
      φ.app d (j.app d ((inv ψ).app d t), z)) hc).trans ?_
    have h := congrArg (fun φ : X ⊗ subsetCube.{u} 0 ⟶ S ⊗ Δ[0] ↦
      φ.app d (j.app d ((inv ψ).app d t))) ζ.map_proj
    exact (congrArg Prod.fst (((congrArg (e.proj.app d) (hψ' t)).symm.trans h).symm) :)
  · rintro ⟨t, z⟩ ht
    refine hc' _ ((isCoCartesianEdge_app_iff_of_isPullback he ζ.isPullback _).1 ?_)
    exact (congrArg (IsCoCartesianEdge e.proj) (hψ' t)).mpr ht
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨t, z⟩, h⟩ ↦ ?_
    have hz : z ∈ K₀.obj d := by
      refine ((Subcomplex.mem_unionProd_iff _ _ _).1 h).elim id fun ht ↦ absurd ht ?_
      intro ht
      have hbot : ∀ B : (Δ[0] : SSet.{u}).Subcomplex, B = ⊥ → t.1.2 ∈ B.obj d → False := by
        rintro _ rfl y
        exact y
      exact hbot _ boundary_zero ht
    refine (hcf d (j.app d ((inv ψ).app d t), z) (Or.inr hz)
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hz))).trans ?_
    exact congrArg (f₀.app d) (Subtype.ext (Prod.ext (hψ' t) rfl))
  · rw [ι₁_fst_assoc]
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, z⟩ ↦ ?_
    exact congrArg (fun y ↦ c.app d (y, z)) ((hj x).symm.trans (congrArg (j.app d) (hψ x).symm))

/-- **Maps out of a family are maps out of the transported members.** A map over `S` given on the
boundary and on a subobject of the parameters, together with a map out of `X` times the cube that
agrees with it through the transport, gives a map out of the family whose composite with the
transport is vertically homotopic to the second relative to the boundary. -/
theorem exists_comparison {e : Family (S ⊗ Δ[m])} (he : IsCoCartesianFamily e)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) (ζ : CubeTransport p e)
    (K₀ : K.Subcomplex) (f₀ : ((boundaryPart e).unionProd K₀ : SSet.{u}) ⟶ Y)
    (hf₀ : f₀ ≫ q = ((boundaryPart e).unionProd K₀).ι ≫ fst _ _ ≫ e.proj ≫ fst _ _)
    (hf₀' : ∀ z : ((boundaryPart e).unionProd K₀ : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge e.proj z.1.1 → IsCoCartesianEdge q (f₀.app _ z))
    (c : (X ⊗ subsetCube.{u} m) ⊗ K ⟶ Y) (hc : c ≫ q = fst _ _ ≫ fst _ _ ≫ p)
    (hc' : ∀ z : ((X ⊗ subsetCube.{u} m) ⊗ K) _⦋1⦌,
      IsCoCartesianEdge p z.1.1 → IsCoCartesianEdge q (c.app _ z))
    (hcf : ∀ d (x : ((X ⊗ subsetCube.{u} m) ⊗ K).obj d),
      x.1.2 ∈ (subsetCube.boundary m).obj d ∨ x.2 ∈ K₀.obj d →
      ∀ h, c.app d x = f₀.app d ⟨(ζ.map.app d x.1, x.2), h⟩) :
    ∃ (f : e.total ⊗ K ⟶ Y) (H : ((X ⊗ subsetCube.{u} m) ⊗ K) ⊗ Δ[1] ⟶ Y),
      f ≫ q = fst _ _ ≫ e.proj ≫ fst _ _ ∧ PreservesCoCartesian e.proj q f ∧
      ((boundaryPart e).unionProd K₀).ι ≫ f = f₀ ∧
      IsVerticalHomotopy q (fst _ _ ≫ fst _ _ ≫ p) H ∧ ι₀ ≫ H = c ∧ ι₁ ≫ H = ζ.map ▷ K ≫ f ∧
      (cubeBoundaryPart X m K₀).ι ▷ Δ[1] ≫ H = fst _ _ ≫ (cubeBoundaryPart X m K₀).ι ≫ c := by
  induction m generalizing K with
  | zero => exact exists_comparison_zero he hq ζ K₀ f₀ c hc hc' hcf
  | succ m ih =>
    obtain ⟨f₁, hf₁, hf₁', hf₁a⟩ := exists_hornExtension he hq K₀ f₀ hf₀ hf₀'
    have hcf₁ : ∀ d (x : X.obj d) (t : (subsetCube.{u} m).obj d) (τ : (Δ[1] : SSet.{u}).obj d)
        (z : K.obj d), (stdSimplex.objEquiv τ).toOrderHom 0 = 1 ∨
          ((x, t), z) ∈ (cubeBoundaryPart X m K₀).obj d →
        c.app d ((x, (subsetCube.joinLast m).app d (t, τ)), z) =
          f₁.app d (ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)), z) := by
      intro d x t τ z h
      have hh : ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)) ∈ (hornPart e).obj d ∨
          z ∈ K₀.obj d := by
        obtain h | h := h
        · exact Or.inl (ζ.map_mem_hornPart x t τ (Or.inr h))
        · exact ((mem_cubeBoundaryPart_iff _ _).1 h).symm.imp
            (fun h ↦ ζ.map_mem_hornPart x t τ (Or.inl h)) id
      have hb : (ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)), z) ∈
          ((boundaryPart e).unionProd K₀).obj d :=
        (Subcomplex.mem_unionProd_iff _ _ _).2
          (hh.symm.imp id fun h ↦ (mem_boundaryPart_succ_iff _).2 (Or.inl h))
      refine (hcf d ((x, (subsetCube.joinLast m).app d (t, τ)), z) ?_ hb).trans
        (hf₁a d _ hh hb).symm
      obtain h | h := h
      · exact Or.inl ((joinLast_mem_boundary_iff t τ).2
          (Or.inl (subsetCube.mem_boundary_one_iff.2 (Or.inr h))))
      · exact ((mem_cubeBoundaryPart_iff _ _).1 h).symm.imp
          (fun h ↦ (joinLast_mem_boundary_iff t τ).2 (Or.inr h)) id
    -- the square in the last coordinate
    have hd : (ζ.map ▷ K ≫ f₁) ≫ q = fst _ _ ≫ fst _ _ ≫ p := by
      rw [Category.assoc, hf₁, whiskerRight_fst_assoc, reassoc_of% ζ.map_proj]
      rfl
    obtain ⟨L, hL, hL', hLv'⟩ := exists_square_of_eqOn hq (cubeBoundaryPart X m K₀)
      (isVerticalHomotopy_lastCoordinate hp hc hc')
      (isVerticalHomotopy_lastCoordinate hp hd (fun z hz ↦ hf₁' _ (ζ.preserves z.1 hz)))
      (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, z⟩ ↦
        hcf₁ d x t _ z (Or.inl rfl))
      (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨x, t⟩, z⟩, hw⟩, τ⟩ ↦
        hcf₁ d x t τ z (Or.inr hw))
    have hLv : ∀ d x t z (σ τ : (Δ[1] : SSet.{u}).obj d),
        ((stdSimplex.objEquiv σ).toOrderHom (Fin.last _) = 0 ∨
            (stdSimplex.objEquiv τ).toOrderHom 0 = 1 ∨
            ((x, t), z) ∈ (cubeBoundaryPart X m K₀).obj d →
          L.app d ((((x, t), z), σ), τ) = c.app d ((x, (subsetCube.joinLast m).app d (t, τ)), z)) ∧
        ((stdSimplex.objEquiv σ).toOrderHom 0 = 1 → L.app d ((((x, t), z), σ), τ) =
          f₁.app d (ζ.map.app d (x, (subsetCube.joinLast m).app d (t, τ)), z)) :=
      fun d x t z σ τ ↦ by
        obtain ⟨h₀, h₁, hA, he⟩ := hLv' d ((x, t), z) σ τ
        exact ⟨fun h ↦ h.elim h₀ fun h ↦ h.elim he hA, h₁⟩
    obtain ⟨a, ha, ha', haf₀, haf₁⟩ := exists_faceProblem he K₀ f₀ hf₀ hf₀' f₁ hf₁ hf₁' hf₁a
    let c₁ : (X ⊗ subsetCube.{u} m) ⊗ (K ⊗ Δ[1]) ⟶ Y := (α_ _ K Δ[1]).inv ≫ ι₀ ≫ L
    have hface : ∀ d (x : X.obj d) (t : (subsetCube.{u} m).obj d) z σ,
        (stdSimplex.objEquiv σ).toOrderHom (Fin.last _) = 0 ∨
          (stdSimplex.objEquiv σ).toOrderHom 0 = 1 ∨
          ((x, t), z) ∈ (cubeBoundaryPart X m K₀).obj d →
        ∀ h, c₁.app d ((x, t), z, σ) = a.app d ⟨((ζ.face he).map.app d (x, t), z, σ), h⟩ := by
      intro d x t z σ h hb
      change L.app d ((((x, t), z), σ), stdSimplex.const 1 0 d) = _
      obtain hσ | hσ : (stdSimplex.objEquiv σ).toOrderHom (Fin.last _) = 0 ∨
          ((stdSimplex.objEquiv σ).toOrderHom 0 = 1 ∨
            ((x, t), z) ∈ (cubeBoundaryPart X m K₀).obj d) := h
      · refine ((hLv d x t z σ _).1 (Or.inl hσ)).trans ?_
        rw [haf₀ d _ z σ hb hσ]
        refine (hcf d ((x, (subsetCube.joinLast m).app d (t, stdSimplex.const 1 0 d)), z)
          (Or.inl ((joinLast_mem_boundary_iff t _).2
            (Or.inl (subsetCube.mem_boundary_one_iff.2 (Or.inl rfl))))) ?_).trans ?_
        · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (ζ.map_mem_boundaryPart _
            ((joinLast_mem_boundary_iff t _).2
              (Or.inl (subsetCube.mem_boundary_one_iff.2 (Or.inl rfl))))))
        · exact congrArg (f₀.app d) (Subtype.ext
            (Prod.ext (CubeTransport.face_map_pullMap he ζ x t).symm rfl))
      · rw [haf₁ d _ z σ hb (hσ.imp id fun hw ↦ ((mem_cubeBoundaryPart_iff _ _).1 hw).imp id
          fun ht ↦ (ζ.face he).map_mem_boundaryPart (x, t) ht),
          CubeTransport.face_map_pullMap]
        obtain hσ | hw := hσ
        · exact (hLv d x t z σ _).2 hσ
        · exact ((hLv d x t z σ _).1 (Or.inr (Or.inr hw))).trans (hcf₁ d x t _ z (Or.inr hw))
    have hc₁ : c₁ ≫ q = fst _ _ ≫ fst _ _ ≫ p := by
      rw [Category.assoc, hL'.comp_eq]
      rfl
    have hc₁' : ∀ z : ((X ⊗ subsetCube.{u} m) ⊗ (K ⊗ Δ[1])) _⦋1⦌,
        IsCoCartesianEdge p z.1.1 → IsCoCartesianEdge q (c₁.app _ z) := by
      rintro ⟨⟨x, t⟩, z, σ⟩ hx
      refine hL'.isCoCartesianEdge_app hq ((x, t), z) ?_ σ
      exact (congrArg (IsCoCartesianEdge q) ((hLv _ x t z _ _).1 (Or.inl rfl))).mpr (hc' _ hx)
    have hsplit : ∀ d (x : X.obj d) (t : (subsetCube.{u} m).obj d) z σ,
        t ∈ (subsetCube.boundary m).obj d ∨ (z, σ) ∈ (K₀.unionProd ∂Δ[1]).obj d ↔
        (stdSimplex.objEquiv σ).toOrderHom (Fin.last _) = 0 ∨
          (stdSimplex.objEquiv σ).toOrderHom 0 = 1 ∨
          ((x, t), z) ∈ (cubeBoundaryPart X m K₀).obj d := fun d x t z σ ↦ by
      have h₁ : ((x, t), z) ∈ (cubeBoundaryPart X m K₀).obj d ↔
          z ∈ K₀.obj d ∨ t ∈ (subsetCube.boundary m).obj d :=
        mem_cubeBoundaryPart_iff K₀ ((x, t), z)
      rw [h₁, mem_unionProd_boundary_one_iff]
      tauto
    obtain ⟨g, H₄, hg, hg', hga, hH₄, hH₄₀, hH₄₁, hH₄r⟩ :=
      ih (K := K ⊗ Δ[1]) (he.pull _) (ζ.face he) (K₀.unionProd ∂Δ[1]) a ha ha' c₁ hc₁ hc₁'
        (fun d ⟨⟨x, t⟩, z, σ⟩ h hb ↦ hface d x t z σ ((hsplit d x t z σ).1 h) hb)
    obtain ⟨Φ, hΦ, hΦ₁, hΦg, hΦf, hΦ'⟩ := exists_homotopyOut he hq K₀ f₁ hf₁ hf₁' g hg hg'
      (fun d t z σ h ↦ by
        have hx : ((t, z, σ) : ((e.pull (faceIncl S m)).total ⊗ (K ⊗ Δ[1])).obj d) ∈
            ((boundaryPart (e.pull (faceIncl S m))).unionProd (K₀.unionProd ∂Δ[1])).obj d := by
          refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
          obtain h | h | h := h
          · exact Or.inl ((mem_unionProd_boundary_one_iff _ _ _).2 (Or.inl (Or.inr h)))
          · exact Or.inl ((mem_unionProd_boundary_one_iff _ _ _).2 (Or.inr h))
          · exact Or.inr h
        exact (congrArg (fun φ : ((boundaryPart (e.pull (faceIncl S m))).unionProd
          (K₀.unionProd ∂Δ[1]) : SSet.{u}) ⟶ Y ↦ φ.app d ⟨_, hx⟩) hga).trans
            (haf₁ d t z σ hx h))
    obtain ⟨H, hH, hH₀, hH₁, hHr⟩ := exists_stepHomotopy he hp hq ζ K₀ c hc hc' f₁ hcf₁ L hL hL'
      hLv g hg' H₄ hH₄
      (fun d x t z σ ρ h ↦ by
        obtain h | h := h
        · obtain rfl := eq_const_zero h
          exact congrArg (fun φ : (X ⊗ subsetCube.{u} m) ⊗ (K ⊗ Δ[1]) ⟶ Y ↦
            φ.app d ((x, t), z, σ)) hH₄₀
        · exact congrArg (fun φ : (cubeBoundaryPart X m (K₀.unionProd ∂Δ[1]) : SSet.{u}) ⊗ Δ[1] ⟶
            Y ↦ φ.app d (⟨((x, t), z, σ), (mem_cubeBoundaryPart_iff _ _).2
              ((hsplit d x t z σ).2 h).symm⟩, ρ)) hH₄r)
      (fun d x t z σ ρ h ↦ by
        obtain rfl := eq_const_one h
        exact congrArg (fun φ : (X ⊗ subsetCube.{u} m) ⊗ (K ⊗ Δ[1]) ⟶ Y ↦
          φ.app d ((x, t), z, σ)) hH₄₁)
      Φ hΦ hΦ₁ hΦg hΦf
    refine ⟨ι₀ ≫ Φ, H, hΦ.ι₀_comp, hΦ', ?_, hH, hH₀, hH₁, hHr⟩
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨t, z⟩, hx⟩ ↦ ?_
    change Φ.app d ((t, z), stdSimplex.const 1 0 d) = f₀.app d ⟨(t, z), hx⟩
    by_cases hh : t ∈ (hornPart e).obj d ∨ z ∈ K₀.obj d
    · exact (hΦf d (t, z) _ hh).trans (hf₁a d _ hh hx)
    · have ht : t ∈ (facePart e).obj d := by
        obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
        · exact absurd (Or.inr h) hh
        · exact ((mem_boundaryPart_succ_iff _).1 h).resolve_left fun h ↦ hh (Or.inl h)
      obtain ⟨t', rfl⟩ : ∃ t', (e.pullMap (faceIncl S m)).app d t' = t :=
        ⟨_, pullMap_faceLift e ⟨t, ht⟩⟩
      have hx' : ((t', z, stdSimplex.const 1 0 d) :
          ((e.pull (faceIncl S m)).total ⊗ (K ⊗ Δ[1])).obj d) ∈
          ((boundaryPart (e.pull (faceIncl S m))).unionProd (K₀.unionProd ∂Δ[1])).obj d :=
        (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((mem_unionProd_boundary_one_iff _ _ _).2 (Or.inl (Or.inl rfl))))
      refine (hΦg d t' z _).trans ((congrArg (fun φ : ((boundaryPart (e.pull (faceIncl S m))).unionProd
        (K₀.unionProd ∂Δ[1]) : SSet.{u}) ⟶ Y ↦ φ.app d ⟨_, hx'⟩) hga).trans ?_)
      exact haf₀ d t' z _ hx' rfl

end InfinityCat.Straightening
