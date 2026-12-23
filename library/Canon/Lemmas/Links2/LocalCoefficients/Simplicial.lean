import Canon.Lemmas.Links2.LocalCoefficients.Chains
import Canon.Published2.LocalCoefficients.Simplicial

/-!
# Lemmas on simplicial chains with local coefficients

The map from the simplicial to the singular chains is injective and commutes with the boundary, so
that the simplicial chains form a complex.
-/

universe u v w

open CategoryTheory

namespace Published2.LocalCoefficients

open TriangulatedSpace

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  {T : TriangulationB X} {n : ℕ}

open scoped Classical in
/-- The singular chain of a single simplex of the triangulation with a coefficient. -/
theorem ofSimplicial_single (s : T.Simplex n) (a : L.obj ⟨T.vertex (s.vertex 0)⟩) :
    ofSimplicial L T n (DFinsupp.single s a) = DFinsupp.single s.toSingular
      (L.map (eqToHom (congrArg FundamentalGroupoid.mk (toSingular_vertex s 0).symm)) a) := by
  rw [ofSimplicial, DFinsupp.lsum_single]
  rfl

/-- The edges that begin at the first vertex of a simplex and end at the first vertex of one of its
faces are simplices of the triangulation. -/
theorem first_pair_mem_faces (s : T.Simplex (n + 1)) (i : Fin (n + 2)) :
    {s.vertex 0, (s.face i).vertex 0} ∈ T.complex.faces :=
  pair_mem_faces s.2.1 (Finset.orderEmbOfFin_mem _ _ _) (face_vertex_mem s i 0)

open scoped Classical in
/-- The boundary of a single simplex of the triangulation with a coefficient. -/
theorem simplicialBoundary_single (s : T.Simplex (n + 1)) (a : L.obj ⟨T.vertex (s.vertex 0)⟩) :
    simplicialBoundary L T n (DFinsupp.single s a) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      DFinsupp.single (s.face i)
        (L.map (FundamentalGroupoid.fromPath (.mk (T.edgePath (first_pair_mem_faces s i)))) a) := by
  rw [simplicialBoundary, DFinsupp.lsum_single, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by congr!)

/-- Paths with the same values act in the same way on the fibres, up to the identification of the
fibres over equal points. -/
theorem map_fromPath_congr {x x' y y' : X} {p : Path x y} {q : Path x' y'} (hx : x = x')
    (hy : y = y') (h : ∀ t, p t = q t) (a : L.obj ⟨x'⟩) :
    L.map (FundamentalGroupoid.fromPath (.mk p))
        (L.map (eqToHom (congrArg FundamentalGroupoid.mk hx.symm)) a) =
      L.map (eqToHom (congrArg FundamentalGroupoid.mk hy.symm))
        (L.map (FundamentalGroupoid.fromPath (.mk q)) a) := by
  subst hx hy
  obtain rfl : p = q := Path.ext (funext h)
  simp only [eqToHom_refl, L.map_id]
  rfl

open scoped Classical in
/-- Two singular simplices with coefficients are equal when the simplices are equal and the
coefficients agree under the identification of the fibres. -/
theorem single_eq_single {σ τ : C(stdSimplex ℝ (Fin (n + 1)), X)} (h : σ = τ) {x : X}
    (hx : x = σ (stdSimplex.vertex 0)) (hx' : x = τ (stdSimplex.vertex 0)) (a : L.obj ⟨x⟩) :
    (DFinsupp.single σ (L.map (eqToHom (congrArg FundamentalGroupoid.mk hx)) a) : Chain L n) =
      DFinsupp.single τ (L.map (eqToHom (congrArg FundamentalGroupoid.mk hx')) a) := by
  subst h
  rfl

/-- The map from the simplicial to the singular chains commutes with the boundary. -/
theorem boundary_ofSimplicial (c : SimplicialChain L T (n + 1)) :
    boundary L n (ofSimplicial L T (n + 1) c) = ofSimplicial L T n (simplicialBoundary L T n c) := by
  classical
  refine LinearMap.congr_fun (f := boundary L n ∘ₗ ofSimplicial L T (n + 1))
    (g := ofSimplicial L T n ∘ₗ simplicialBoundary L T n) (DFinsupp.lhom_ext fun s a => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ofSimplicial_single, boundary_single,
    simplicialBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ofSimplicial_single]
  have h : s.toSingular.comp (simplexMap i.succAbove) = (s.face i).toSingular :=
    ContinuousMap.ext (toSingular_map_succAbove s i)
  have h₀ : s.toSingular (simplexMap i.succAbove (stdSimplex.vertex 0)) =
      T.vertex ((s.face i).vertex 0) :=
    (toSingular_map_succAbove s i _).trans (toSingular_vertex (s.face i) 0)
  have hi : simplexMap i.succAbove (stdSimplex.vertex 0) =
      (stdSimplex.vertex (i.succAbove 0) : stdSimplex ℝ (Fin (n + 2))) := stdSimplex.map_vertex _ _
  refine congrArg _ (Eq.trans (congrArg (DFinsupp.single _) ?_) (single_eq_single L h
    h₀.symm (toSingular_vertex (s.face i) 0).symm _))
  exact map_fromPath_congr L (toSingular_vertex s 0) h₀ (fun t => toSingular_eq_edgePath s _ rfl
    (s.face_vertex i 0).symm t (by rw [← hi]; rfl)) a

/-- The coefficient of a simplex of the triangulation in the singular chain of a simplicial chain is
its coefficient in the simplicial chain. -/
theorem ofSimplicial_apply (c : SimplicialChain L T n) (s : T.Simplex n) :
    ofSimplicial L T n c s.toSingular =
      L.map (eqToHom (congrArg FundamentalGroupoid.mk (toSingular_vertex s 0).symm)) (c s) := by
  classical
  refine LinearMap.congr_fun (f := DFinsupp.lapply s.toSingular ∘ₗ ofSimplicial L T n)
    (g := (L.map _).hom ∘ₗ DFinsupp.lapply s) (DFinsupp.lhom_ext fun t a => ?_) c
  simp only [LinearMap.comp_apply, DFinsupp.lapply_apply, ofSimplicial_single]
  rcases eq_or_ne t s with rfl | h
  · rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne h.symm, DFinsupp.single_eq_of_ne (toSingular_injective.ne h.symm),
      map_zero]

/-- The map from the simplicial to the singular chains is injective. -/
theorem ofSimplicial_injective : Function.Injective (ofSimplicial L T n) := fun c c' h =>
  DFinsupp.ext fun s => by
    have := congrArg (· s.toSingular) h
    simp only [ofSimplicial_apply] at this
    exact (ConcreteCategory.bijective_of_isIso (L.map (eqToHom _))).injective this

/-- The boundary of a simplicial boundary is zero. -/
theorem simplicialBoundary_simplicialBoundary (c : SimplicialChain L T (n + 2)) :
    simplicialBoundary L T n (simplicialBoundary L T (n + 1) c) = 0 := by
  apply ofSimplicial_injective L
  rw [← boundary_ofSimplicial, ← boundary_ofSimplicial, map_zero]
  exact LinearMap.congr_fun (boundary_comp_boundary L n) _

end Published2.LocalCoefficients
