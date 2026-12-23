/-
The isomorphism classes of the closed cells of framed bordisms are the diffeomorphism classes of
closed framed manifolds.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.EdgeMonodromy
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.MarkingMonodromy
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.CellInvariant
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.FramedFamilies
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.PassageFamily
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Closed cells of framed bordisms and diffeomorphisms

Two closed framed manifolds have isomorphic closed cells exactly when a diffeomorphism carries the
framing of the one to that of the other up to a homotopy of framings: the case `k = 0` of
Remark 1.2.12 of Lurie's text on the cobordism hypothesis, with framings in place of orientations.

## Main results

* `FurtherTheory.FramedMarking.exists_edge_objCell_of_diffeomorph`,
  `FurtherTheory.FramedMarking.exists_path_of_diffeomorph`: such a diffeomorphism gives an edge
  between the bordisms and a path between the cells.
* `FurtherTheory.FramedMarking.exists_diffeomorph_of_hom`: a morphism between the cells gives such
  a diffeomorphism.
* `FurtherTheory.FramedMarking.nonempty_iso_ofCell_iff`: the equivalence.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open BraidedDualizability.FFT Function Set
open scoped Manifold ContDiff

namespace FurtherTheory.FramedMarking

/-- Objects joined by a path are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_path {X : NUpleSimplicialSpace.{w} 1} {x y : X.Obj}
    (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun j => Fin.cases (𝟙 _) (fun _ => 𝟙 _) j
  have hg : ∀ z : X.Obj, (X.map g.op).app (op ⦋0⦌) (X.objZero z) = z := fun z => by
    show (X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫ X.map g.op).app
      (op ⦋0⦌) z = z
    rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, X.map_id]
    rfl
  have e := edgeOfEndpoints q h₀ h₁
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  exact hoCat.nonempty_iso_of_edge
    (cast (congrArg₂ SSet.Edge (hg x) (hg y)) (e.map (X.map g.op)))

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [CompactSpace N]
  [BoundarylessManifold (𝓡∂ n) N]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {G : (x : N) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M] in
/-- Being the closed manifold `M` with a framing homotopic to `F` is constant on path
components. -/
theorem IsUpToHomotopy.of_π₀_mk_eq (hF : Manifold.IsTangentFraming F)
    {K : (Fin (1 + n) → SimplexCategory)ᵒᵖ}
    {p q : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj K) _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    IsUpToHomotopy F (p.down.1.2 (0 : Fin 1)) ↔ IsUpToHomotopy F (q.down.1.2 (0 : Fin 1)) := by
  have key : ∀ (s : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj K) _⦋1⦌) (v v' : ⦋0⦌ ⟶ ⦋1⦌)
      (u u' : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj K) _⦋0⦌),
      (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj K).map v.op s = u →
      (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj K).map v'.op s = u' →
      IsUpToHomotopy F (u.down.1.2 (0 : Fin 1)) → IsUpToHomotopy F (u'.down.1.2 (0 : Fin 1)) := by
    rintro s v v' _ _ rfl rfl h
    exact IsUpToHomotopy.spatial hF s.down 0 v.toOrderHom v'.toOrderHom h
  have hgen := (SSet.π₀.mk_eq_mk_iff _ _).1 h
  induction hgen with
  | rel u u' e =>
    obtain ⟨e⟩ := e
    exact ⟨key e.edge _ _ _ _ e.src_eq e.tgt_eq, key e.edge _ _ _ _ e.tgt_eq e.src_eq⟩
  | refl u => exact Iff.rfl
  | symm u u' _ ih => exact (ih ((SSet.π₀.mk_eq_mk_iff _ _).2 (by assumption))).symm
  | trans u u' u'' h1 h2 ih1 ih2 =>
    exact (ih1 ((SSet.π₀.mk_eq_mk_iff _ _).2 h1)).trans (ih2 ((SSet.π₀.mk_eq_mk_iff _ _).2 h2))

omit [T2Space M] [SecondCountableTopology M] [BoundarylessManifold (𝓡∂ n) M] [T2Space N]
  [SecondCountableTopology N] [BoundarylessManifold (𝓡∂ n) N] in
/-- When a bordism is the closed manifold `M` with a framing homotopic to `F`, and is marked by the
closed framed manifold `N`, a diffeomorphism from `M` to `N` carries `F` to the framing of `N` up to
a homotopy. -/
theorem IsUpToHomotopy.exists_diffeomorph {K : Fin n → SimplexCategory}
    {q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {r' : ℕ}
    {j' : N → (Fin r' → ℝ) × (Fin n → ℝ)} (h : IsUpToHomotopy F (q.1.2 0))
    (h' : PBordFrGamma.IsMarking q N G j') :
    ∃ (e : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ N)
      (a : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)),
      (∀ x, a (1, x) = 1) ∧
        ∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) e x (F x ((a (0, x)).val v)) = G (e x) v := by
  obtain ⟨a, r, j, ha, hj, hinj, hd, hs, hf⟩ := h
  obtain ⟨hj', hinj', hd', hs', hf'⟩ := h'
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_toInf_eq (ExtSimplex.vertex 0) hj hinj hd
    hj' hinj' hd' (hs.symm.trans hs')
  refine ⟨e, a, ha, fun x v => ?_⟩
  have hpt : ∀ y, extendZeroProd r n (j y) = extendZeroProd r' n (j' (e y)) := fun y =>
    (Prod.ext (congrArg (fun t : TotalInf n 0 => t.1) (he y))
      (congrArg (fun t : TotalInf n 0 => t.2.1) (he y)) :
        extendZeroProd r' n (j' (e y)) = extendZeroProd r n (j y)).symm
  have hje : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (e x) :=
    hj'.mdifferentiableAt (by simp)
  have hex : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) e x := e.contMDiff_toFun.mdifferentiableAt (by simp)
  have h1 := extendZeroProd_mfderiv_eq (g := fun y => j' (e y)) (hj.mdifferentiableAt (by simp))
    (hje.comp x hex) hpt (F x ((a (0, x)).val v))
  have h2 := StableStrTuple.eq_of_mem_graph q 0
    (x := Total.toInf ((j' (e x)).1, (j' (e x)).2, ExtSimplex.vertex 0))
    (w := fun v => extendZeroProd r' n
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (e x) (G (e x) v)))
    (hf' (e x)) (he x ▸ hf x v)
  refine hd' (e x) (extendZeroProd_injective r' n ?_)
  refine Eq.trans ?_ (h1.symm.trans h2)
  exact congrArg (extendZeroProd r' n) (DFunLike.congr_fun (mfderiv_comp x hje hex) _).symm

variable {p q : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n (zeroIndex 1)))) _⦋0⦌}
  {r r' : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {j' : N → (Fin r' → ℝ) × (Fin n → ℝ)}

/-- When a diffeomorphism carries the framing of `M` to that of `N` up to a homotopy, bordisms that
are `M` and `N` are joined by an edge of the space of bordisms. -/
theorem exists_edge_objCell_of_diffeomorph (hF : Manifold.IsTangentFraming F)
    (hp : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) p.down M F)
    (hj : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) p.down M F j)
    (hq : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) q.down N G)
    (hj' : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) q.down N G j')
    (e : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ N)
    (a : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ))
    (ha₁ : ∀ x, a (1, x) = 1)
    (ha₀ : ∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) e x (F x ((a (0, x)).val v)) = G (e x) v) :
    ∃ γ : Δ[1] ⟶ ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex)),
      intervalVertex 0 ≫ γ = SSet.const (objCell n p) ∧
        intervalVertex 1 ≫ γ = SSet.const (objCell n q) := by
  obtain ⟨hp₀, hj₀⟩ := isMarking_toZero p hp hj objIndex_eq
  obtain ⟨hq₀, hj₀'⟩ := isMarking_toZero q hq hj' objIndex_eq
  obtain ⟨γ, g₀, g₁⟩ := exists_edge_of_diffeomorph hF hp₀ hj₀ hq₀ hj₀' e a ha₁ ha₀
  have hend : ∀ (i : Fin 2)
      (z : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex))) _⦋0⦌),
      StableStrTuple.spatial (fun _ : Fin 1 => i) γ = z.down →
        intervalVertex i ≫ SSet.yonedaEquiv.symm (ULift.up γ) = SSet.const z := fun i z h => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (congrArg ULift.up h)
    fin_cases i <;> rfl
  exact ⟨SSet.yonedaEquiv.symm (ULift.up γ), hend 0 _ g₀, hend 1 _ g₁⟩

/-- When a diffeomorphism carries the framing of `M` to that of `N` up to a homotopy, the closed
cells of bordisms that are `M` and `N` are joined by a path. -/
theorem exists_path_of_diffeomorph (hF : Manifold.IsTangentFraming F)
    (hp : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) p.down M F)
    (hj : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) p.down M F j)
    (hq : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) q.down N G)
    (hj' : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) q.down N G j')
    (hu : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) p)
    (hu' : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) q)
    (e : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ N)
    (a : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ))
    (ha₁ : ∀ x, a (1, x) = 1)
    (ha₀ : ∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) e x (F x ((a (0, x)).val v)) = G (e x) v) :
    ∃ c : Δ[1] ⟶ (closedCells n (n := 1) (extendedFrGamma.{w} n)).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ c =
          SSet.const ((closedCells n (n := 1) (extendedFrGamma.{w} n)).objZero
            (closedCells.ofCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1) p hu)) ∧
        intervalVertex 1 ≫ c =
          SSet.const ((closedCells n (n := 1) (extendedFrGamma.{w} n)).objZero
            (closedCells.ofCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1) q hu')) := by
  obtain ⟨γ, g₀, g₁⟩ := exists_edge_objCell_of_diffeomorph hF hp hj hq hj' e a ha₁ ha₀
  obtain ⟨c, hc, -⟩ := exists_path_of_edge n (F := extendedFrGamma.{w} n)
    (fun L => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (n := n) _ L) ![p, q]
    (Fin.forall_fin_two.2 ⟨hu, hu'⟩) γ (Fin.forall_fin_two.2 ⟨g₀, g₁⟩)
  exact ⟨c, hc 0, hc 1⟩

omit [T2Space M] [SecondCountableTopology M] [BoundarylessManifold (𝓡∂ n) M] [T2Space N]
  [SecondCountableTopology N] [BoundarylessManifold (𝓡∂ n) N] in
/-- A morphism between the closed cells of bordisms that are the closed framed manifolds `M` and
`N` gives a diffeomorphism that carries the framing of `M` to that of `N` up to a homotopy. -/
theorem exists_diffeomorph_of_hom (hF : Manifold.IsTangentFraming F)
    (hj : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) p.down M F j)
    (hj' : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) q.down N G j')
    (hu : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) p)
    (hu' : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) q)
    (f : hoCat.mk (closedCells.ofCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1) p hu) ⟶
      hoCat.mk (closedCells.ofCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1) q hu')) :
    ∃ (e : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ N)
      (a : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)),
      (∀ x, a (1, x) = 1) ∧
        ∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) e x (F x ((a (0, x)).val v)) = G (e x) v := by
  have h := (iff_of_hom (Q := IsUpToHomotopy F)
    (fun K p q h => (IsUpToHomotopy.of_π₀_mk_eq hF h).1) f).1
  unfold cellGraph at h
  rw [closedCells.toCell_ofCell, closedCells.toCell_ofCell] at h
  exact (h ⟨ContinuousMap.const _ 1, r, j, fun _ => rfl, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1,
    hj.2.2.2.2⟩).exists_diffeomorph hj'

/-- Two bordisms that are closed framed manifolds have isomorphic closed cells exactly when a
diffeomorphism carries the framing of the one to that of the other up to a homotopy. -/
theorem nonempty_iso_ofCell_iff (hF : Manifold.IsTangentFraming F)
    (hp : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) p.down M F)
    (hj : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) p.down M F j)
    (hq : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) q.down N G)
    (hj' : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) q.down N G j')
    (hu : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) p)
    (hu' : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) q) :
    Nonempty
        (hoCat.mk (closedCells.ofCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1) p hu) ≅
          hoCat.mk (closedCells.ofCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1) q hu')) ↔
      ∃ (e : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ N)
        (a : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)),
        (∀ x, a (1, x) = 1) ∧
          ∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) e x (F x ((a (0, x)).val v)) = G (e x) v := by
  refine ⟨fun ⟨i⟩ => exists_diffeomorph_of_hom hF hj hj' hu hu' i.hom, fun ⟨e, a, ha₁, ha₀⟩ => ?_⟩
  obtain ⟨c, h₀, h₁⟩ := exists_path_of_diffeomorph hF hp hj hq hj' hu hu' e a ha₁ ha₀
  exact nonempty_iso_of_path c h₀ h₁

end FurtherTheory.FramedMarking
