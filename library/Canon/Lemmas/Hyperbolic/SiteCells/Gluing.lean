/-
The ordered gluing of the orbits of tetrahedra of a symmetric system of sites.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Linked
import Canon.Lemmas.Hyperbolic.SiteCells.Orientation
import Canon.Topology.Triangulation.OrderedGluing

/-!
# The gluing of the orbits of tetrahedra

If the group preserves orientation, the pairing of the faces of the orbits of tetrahedra is an
ordered gluing. Every point of the completed hyperboloid is a translate of a point of one of the
chosen tetrahedra, and two such points are glued exactly when they are translates of one another.

## Main results

* `Hyperbolic.SiteCells.Sites.Action.gluing`
* `Hyperbolic.SiteCells.Sites.Action.exists_smul_eq_of_glueStep`
* `Hyperbolic.SiteCells.Sites.Action.toSpace_eq_of_smul_realise_eq`
-/

noncomputable section

open Set
open SingularSubdivision (Splx)
open scoped Pointwise

namespace Hyperbolic.SiteCells.Sites

variable {ι : Type*} {S : Sites ι} {G : Type*} [Group G] [MulAction G ι] [DecidableEq ι]

namespace Action

variable (ρ : S.Action G) (C : S.Centres) (hC : ρ.IsEquivariant C)
  (hor : ∀ g, 0 < LinearMap.det (ρ.rep g))

instance : Finite ρ.TetrahedronOrbit := ρ.finite_tetrahedronOrbits

/-- The numbering of the orbits of tetrahedra. -/
def orbitEquiv : ρ.TetrahedronOrbit ≃ Fin (Nat.card ρ.TetrahedronOrbit) :=
  Finite.equivFin _

/-- **The ordered gluing of the orbits of tetrahedra.** -/
def gluing : OrderedGluing where
  numTet := Nat.card ρ.TetrahedronOrbit
  partner x := Prod.map ρ.orbitEquiv id (ρ.pairing C (Prod.map ρ.orbitEquiv.symm id x))
  partner_partner x := by
    simp [Prod.map, pairing_pairing]
  partner_ne x h := by
    refine ρ.pairing_ne hC hor (Prod.map ρ.orbitEquiv.symm id x) ?_
    conv_rhs => rw [← h]
    simp [Prod.map]
  orientable := by
    refine ⟨fun t =>
      if Tetrahedron.orientation C (ρ.orbitRep (ρ.orbitEquiv.symm t)) = 1 then 1 else -1,
      fun f => ?_⟩
    have h := ρ.orientation_pairing hC hor (Prod.map ρ.orbitEquiv.symm id f)
    simp only [Prod.map_fst] at h
    simp only [Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply, h]
    rcases ((ρ.orbitRep (ρ.orbitEquiv.symm f.1)).volume_ne_zero C).lt_or_gt with hv | hv <;>
      simp [Tetrahedron.orientation, pairing, hv]

/-- The chosen tetrahedron with a number. -/
def gluingRep (t : Fin (ρ.gluing C hC hor).numTet) : S.Tetrahedron :=
  ρ.orbitRep (ρ.orbitEquiv.symm t)

/-- A face step between numbered tetrahedra. -/
theorem exists_smulFlag_gluingRep_partner (t : Fin (ρ.gluing C hC hor).numTet) (i : Fin 4) :
    ((ρ.gluing C hC hor).partner (t, i)).2 = i ∧
      ∃ g, ρ.smulFlag g (ρ.gluingRep C hC hor ((ρ.gluing C hC hor).partner (t, i)).1) =
        Tetrahedron.neighbour C (ρ.gluingRep C hC hor t) i := by
  refine ⟨rfl, ?_⟩
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep
    (Tetrahedron.neighbour C (ρ.gluingRep C hC hor t) i)
  refine ⟨g, (congrArg (ρ.smulFlag g) (congrArg ρ.orbitRep ?_)).trans hg⟩
  exact ρ.orbitEquiv.symm_apply_apply _

omit [DecidableEq ι] in
/-- The realisation depends only on the vertices with nonzero weight. -/
theorem realise_eq_of_agree {T T' : S.Tetrahedron} {t : Splx 3}
    (h : ∀ j, t j ≠ 0 → T.vertex j = T'.vertex j) : ρ.realise C T t = ρ.realise C T' t := by
  refine realiseFun_congr (Finset.sum_congr rfl fun j _ => ?_)
  rcases eq_or_ne (t j) 0 with hj | hj
  · rw [hj, zero_smul, zero_smul]
  · rw [h j hj]

/-- Glued points are translates of one another. -/
theorem exists_smul_eq_of_glueStep {x y : Fin (ρ.gluing C hC hor).numTet × Splx 3}
    (h : (ρ.gluing C hC hor).GlueStep x y) :
    ∃ g : G, g • ρ.realise C (ρ.gluingRep C hC hor y.1) y.2 =
      ρ.realise C (ρ.gluingRep C hC hor x.1) x.2 := by
  obtain ⟨t, x⟩ := x
  obtain ⟨u, y⟩ := y
  obtain ⟨i, hi, rfl, hj⟩ := h
  obtain ⟨h2, g, hg⟩ := ρ.exists_smulFlag_gluingRep_partner C hC hor t i
  rw [h2] at hj
  have hyx : y = x := by
    have key : ∀ j : Fin 3, y (i.succAbove j) = x (i.succAbove j) := hj
    have hy : y i = 0 := by
      have h1 := stdSimplex.sum_eq_one y
      have h2 := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_succAbove _ i] at h1 h2
      simp only [key] at h1
      have : x i = 0 := hi
      linarith
    refine Subtype.ext (funext fun j => ?_)
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    exacts [hy.trans hi.symm, key k]
  subst hyx
  refine ⟨g, ?_⟩
  show (g • ρ.realise C _) y = _
  rw [← realise_smulFlag hC, hg]
  exact ρ.realise_eq_of_agree C fun j hj =>
    Tetrahedron.neighbour_vertex C _ fun e => hj (e ▸ hi)

/-- Every point is a translate of a point of a chosen tetrahedron. -/
theorem exists_smul_realise_gluingRep_eq (z : ρ.ballSystem.Hat) :
    ∃ (t : Fin (ρ.gluing C hC hor).numTet) (x : Splx 3) (g : G),
      g • ρ.realise C (ρ.gluingRep C hC hor t) x = z := by
  obtain ⟨T, x, rfl⟩ := ρ.exists_realise_eq C z
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  refine ⟨ρ.orbitEquiv (ρ.tetrahedronOrbit T), x, g, ?_⟩
  show (g • ρ.realise C (ρ.orbitRep (ρ.orbitEquiv.symm (ρ.orbitEquiv _)))) x = _
  rw [← realise_smulFlag hC, Equiv.symm_apply_apply, hg]

/-- The point of the glued space at a barycentric point of a tetrahedron. -/
def gluedPoint (T : S.Tetrahedron) (x : Splx 3) : (ρ.gluing C hC hor).Space :=
  (ρ.gluing C hC hor).toSpace (ρ.orbitEquiv (ρ.tetrahedronOrbit T)) x

/-- The glued point of a chosen tetrahedron. -/
theorem gluedPoint_gluingRep (t : Fin (ρ.gluing C hC hor).numTet) (x : Splx 3) :
    ρ.gluedPoint C hC hor (ρ.gluingRep C hC hor t) x = (ρ.gluing C hC hor).toSpace t x := by
  show (ρ.gluing C hC hor).toSpace
    (ρ.orbitEquiv (ρ.tetrahedronOrbit (ρ.orbitRep (ρ.orbitEquiv.symm t)))) x = _
  rw [tetrahedronOrbit_orbitRep]
  exact congrArg (fun t => (ρ.gluing C hC hor).toSpace t x) (ρ.orbitEquiv.apply_symm_apply t)

/-- A step between adjacent tetrahedra does not change the glued point. -/
theorem gluedPoint_eq_of_adjacent {σ : Finset (Finset ι)} {T T' : S.Tetrahedron} {x : Splx 3}
    (hσ : ∀ j, x j ≠ 0 → T.vertex j ∈ σ) (h : Tetrahedron.Adjacent σ T T') :
    ρ.gluedPoint C hC hor T x = ρ.gluedPoint C hC hor T' x := by
  obtain ⟨-, h', i, hi⟩ := h
  rcases eq_or_ne T' T with rfl | hne
  · rfl
  obtain rfl := Tetrahedron.eq_neighbour C hne hi
  have hxi : x i = 0 := by
    by_contra hx
    obtain ⟨l, hl⟩ := (Tetrahedron.mem_cells _).1 (h' (hσ i hx))
    have e := (Tetrahedron.finrank_cellSpace (Tetrahedron.neighbour C T i) C l)
    rw [hl, Tetrahedron.finrank_cellSpace T C i] at e
    obtain rfl : i = l := Fin.ext (by omega)
    exact hne (Flag.ext (funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      exacts [hl, hi j hj]))
  have hp : (ρ.gluing C hC hor).partner (ρ.orbitEquiv (ρ.tetrahedronOrbit T), i) =
      (ρ.orbitEquiv (ρ.tetrahedronOrbit (Tetrahedron.neighbour C T i)), i) := by
    show Prod.map ρ.orbitEquiv id (ρ.pairing C (Prod.map ρ.orbitEquiv.symm id
      (ρ.orbitEquiv (ρ.tetrahedronOrbit T), i))) = _
    simp [Prod.map, pairing_tetrahedronOrbit]
  exact Quot.sound ⟨i, hxi, by rw [hp], fun j => by rw [hp]⟩

/-- Linked tetrahedra give one glued point. -/
theorem gluedPoint_eq_of_linked {σ : Finset (Finset ι)} {T T' : S.Tetrahedron} {x : Splx 3}
    (hσ : ∀ j, x j ≠ 0 → T.vertex j ∈ σ) (h : Tetrahedron.Linked σ T T') :
    ρ.gluedPoint C hC hor T x = ρ.gluedPoint C hC hor T' x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head U V hUV _ ih =>
    refine (ρ.gluedPoint_eq_of_adjacent C hC hor hσ hUV).trans (ih fun j hj => ?_)
    obtain ⟨-, hV, i, hi⟩ := hUV
    obtain ⟨l, hl⟩ := (Tetrahedron.mem_cells _).1 (hV (hσ j hj))
    have e := Tetrahedron.finrank_cellSpace V C l
    rw [hl, Tetrahedron.finrank_cellSpace U C j] at e
    obtain rfl : j = l := Fin.ext (by omega)
    rw [hl]
    exact hσ j hj

/-- Equal realised points of two tetrahedra give one glued point. -/
theorem gluedPoint_eq_of_realise_eq {T T' : S.Tetrahedron} {x y : Splx 3}
    (h : ρ.realise C T x = ρ.realise C T' y) :
    ρ.gluedPoint C hC hor T x = ρ.gluedPoint C hC hor T' y := by
  classical
  have hxy : x = y := Subtype.ext (funext fun i => (weight_eq_of_realise_eq h i).1)
  subst hxy
  have hv : ∀ i, x i ≠ 0 → T.vertex i = T'.vertex i := fun i => (weight_eq_of_realise_eq h i).2
  by_cases hf : T.comb C x ∈ future
  · obtain ⟨w, -, hw⟩ := Flag.exists_isRep_comb C T x one_pos hf
    rw [one_smul] at hw
    refine ρ.gluedPoint_eq_of_linked C hC hor (fun j hj => Finset.mem_image.2 ⟨j,
        Finset.mem_filter.2
      ⟨Finset.mem_univ j, lt_of_le_of_ne (stdSimplex.zero_le x j) (Ne.symm hj)⟩, rfl⟩)
      (Tetrahedron.linked_of_isRep C hw hf ?_ ?_)
    all_goals
      intro A hA
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hA
    · exact Tetrahedron.vertex_mem_cells T j
    · rw [hv j (Finset.mem_filter.1 hj).2.ne']
      exact Tetrahedron.vertex_mem_cells T' j
  · obtain ⟨h0, a, ha, -, -⟩ := T.eq_of_comb_notMem_future C x hf
    have hx : x 0 ≠ 0 := fun h00 => by
      have := stdSimplex.sum_eq_one x
      rw [Finset.sum_eq_single 0 (fun i _ hi => h0 i hi) (by simp), h00] at this
      exact zero_ne_one this
    refine ρ.gluedPoint_eq_of_linked C hC hor (fun j hj => ?_)
      (Tetrahedron.linked_singleton C ha ((hv 0 hx).symm.trans ha))
    obtain rfl : j = 0 := by_contra fun hne => hj (h0 j hne)
    rw [ha]
    exact Finset.mem_singleton_self _

/-- **Translates are glued.** -/
theorem toSpace_eq_of_smul_realise_eq {t u : Fin (ρ.gluing C hC hor).numTet} {x y : Splx 3} {g : G}
    (h : g • ρ.realise C (ρ.gluingRep C hC hor t) x = ρ.realise C (ρ.gluingRep C hC hor u) y) :
    (ρ.gluing C hC hor).toSpace t x = (ρ.gluing C hC hor).toSpace u y := by
  have h' : ρ.realise C (ρ.smulFlag g (ρ.gluingRep C hC hor t)) x =
      ρ.realise C (ρ.gluingRep C hC hor u) y := by
    rw [realise_smulFlag hC]
    exact h
  have h'' := ρ.gluedPoint_eq_of_realise_eq C hC hor h'
  rw [gluedPoint, tetrahedronOrbit_smulFlag] at h''
  exact (ρ.gluedPoint_gluingRep C hC hor t x).symm.trans
    (h''.trans (ρ.gluedPoint_gluingRep C hC hor u y))

end Action

end Hyperbolic.SiteCells.Sites
