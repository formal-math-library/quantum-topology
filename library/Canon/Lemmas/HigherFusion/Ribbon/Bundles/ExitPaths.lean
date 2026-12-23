import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConicalEdges
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.CubeMaps
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.IdentityLinks
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedNerve

/-!
# Constructible bundles over exit paths

An exit path in the simplex leaves its stratum at once and then stays in a higher one.  A
constructible bundle over the simplex, of manifolds with walls, restricts to a constructible bundle
over every exit path.  So its total space is conically smooth over all exit paths, in simplices of
any dimension.  The edges of the simplex are examples.

## Main definitions

* `HigherFusion.WalledBundle.IsExitPath`: the smooth exit paths in the unzipped simplex.

## Main results

* `HigherFusion.WalledBundle.IsExitPath.hasConstructibleLinks`,
  `HigherFusion.WalledBundle.IsExitPath.range_totalAlong`: the restriction to an exit path.
* `HigherFusion.WalledBundle.HasConstructibleLinks.exists_structure_along`: its conically smooth
  structure.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.WalledBundle

open ParameterSpace (cube line simplex IsSmooth isSmooth_fst isSmooth_snd isSmooth_const)
open Region (face)
open Topology.Conical

variable {P : ParameterSpace} {n : ℕ} {i j : Fin (n + 1)}

/-- A smooth exit path from the stratum `i` to the stratum `j`, in the cube over the stratum `j`,
with parameters: it starts over the face towards `i`, and then it lies over the stratum `j`. -/
structure IsExitPath (h : i ≤ j) (e : ℝ → (P.prod (cube j)).Point) : Prop where
  isSmooth : IsSmooth (P := line) e
  mem_face : (e 0).2 ∈ face i j
  start : ((e 0).1, Region.lower h (e 0).2) ∈ overStratum P i
  mem_stratum : ∀ t ∈ Ioc (0 : ℝ) 1, e t ∈ overStratum P j

/-- The strata of an exit path. -/
def exitStrata (h : i ≤ j) : Fin (1 + 1) →o Fin (n + 1) :=
  ⟨![i, j], Fin.monotone_iff_le_succ.2 fun k => by fin_cases k; exact h⟩

/-- The maps of the cubes of an exit path. -/
def exitMap (h : i ≤ j) (e : ℝ → (P.prod (cube j)).Point) :
    ∀ k : Fin (1 + 1), ((simplex 0).prod (cube k)).Point → (P.prod (cube (exitStrata h k))).Point
  | 0 => fun _ => ((e 0).1, Region.lower h (e 0).2)
  | 1 => fun b => e (b.2 (0 : Fin 1))

namespace IsExitPath

variable {h : i ≤ j} {e : ℝ → (P.prod (cube j)).Point}

/-- An exit path lies over the cube. -/
theorem mem_cube (he : IsExitPath h e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : e t ∈ overCube P j := by
  rcases ht.1.eq_or_lt with rfl | h0
  exacts [he.mem_face.1, fun k => Ioc_subset_Icc_self (he.mem_stratum t ⟨h0, ht.2⟩ k)]

/-- The maps of the cubes of an exit path fit together. -/
theorem isCubeMap (he : IsExitPath h e) : IsCubeMap (exitStrata h) (exitMap h e) where
  isSmooth := Fin.forall_fin_two.2 ⟨isSmooth_const (Q := P.prod (cube i)) _,
    he.isSmooth.comp (P := (simplex 0).prod (cube 1)) (Q := line) (f := fun b => b.2 0)
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd)⟩
  mapsTo_stratum := Fin.forall_fin_two.2
    ⟨fun _ _ => he.start, fun b hb => he.mem_stratum _ (hb (0 : Fin 1))⟩
  mem_face {a b} := match a, b with
    | 0, 0 => fun _ _ _ =>
      ⟨fun k => Ioc_subset_Icc_self (he.start k), fun h => absurd h (lt_irrefl _)⟩
    | 0, 1 => fun _ b hb =>
      (congrArg (fun t => (e t).2 ∈ face i j) (hb.2 zero_lt_one)).mpr he.mem_face
    | 1, 0 => fun h => absurd h (by decide)
    | 1, 1 => fun _ b hb => ⟨he.mem_cube (hb.1 (0 : Fin 1)), fun h => absurd h (lt_irrefl _)⟩
  map_lower {a b} := match a, b with
    | 0, 0 => fun _ _ _ => rfl
    | 0, 1 => fun _ b hb =>
      (congrArg (fun t => ((e t).1, Region.lower h (e t).2)) (hb.2 zero_lt_one)).symm
    | 1, 0 => fun h => absurd h (by decide)
    | 1, 1 => fun _ _ _ => rfl

end IsExitPath

/-- The link maps of a pull-back are constructible bundles if the points of an open face go to those
of an open face, for one parameter. -/
theorem HasConstructibleLinks.along {Q : ParameterSpace} {m : ℕ} {X : WalledBundle P n}
    (hX : X.HasConstructibleLinks) {θ : Fin (m + 1) →o Fin (n + 1)}
    {g : ∀ j : Fin (m + 1), (Q.prod (cube j)).Point → (P.prod (cube (θ j))).Point}
    (hg : IsCubeMap θ g) (hZ : ∀ i j : Fin (m + 1), i < j → ∀ (p : Q.Point) (Z : Set (Fin j)),
      ∃ (p' : P.Point) (Z' : Set (Fin (θ j))), ∀ b : (Q.prod (cube j)).Point, b.1 = p →
        b.2 ∈ face i j → (∀ k, b.2 k = 0 ↔ k ∈ Z) →
          (g j b).1 = p' ∧ ∀ k, (g j b).2 k = 0 ↔ k ∈ Z') :
    (X.along hg).HasConstructibleLinks := by
  intro i j hij p Z
  rcases hij.eq_or_lt with rfl | hlt
  · exact FramedFamily.isConstructibleMap_of_eq ((X.along hg).isManifold i).subset
      ((X.along hg).refl i)
  obtain ⟨p', Z', hZ⟩ := hZ i j hlt p Z
  have hG : IsSmooth (P := (cube (X.unzip (θ i)).dim).prod (Q.prod (cube j)))
      (Q := (cube (X.unzip (θ i)).dim).prod (P.prod (cube (θ j)))) (Prod.map id (g j)) :=
    (isSmooth_fst (Q := Q.prod (cube j))).prodMk ((hg.isSmooth j).comp isSmooth_snd)
  have hS {T : Set ((P.prod (cube (θ j))).Points (X.unzip (θ j)).dim)}
      (hT : T ⊆ (X.unzip (θ j)).space) (y : Fin (X.unzip (θ i)).dim → ℝ)
      {w : (Q.prod (cube j)).Points (X.unzip (θ j)).dim} (hw : w.2.2 ∈ face i j) :
      ((w.1, g j w.2) ∈ T ∧ w.2 ∈ overCube Q j) ∧ (X.along hg).link i j hij w = y ↔
        (w.1, g j w.2) ∈ T ∧ X.link (θ i) (θ j) (θ.monotone hij) (w.1, g j w.2) = y :=
    ⟨fun h => ⟨h.1.1, (X.along_of_mem hg hij ⟨hT h.1.1, hw⟩).symm.trans h.2⟩,
      fun h => ⟨⟨h.1, hw.1⟩, (X.along_of_mem hg hij ⟨hT h.1, hw⟩).trans h.2⟩⟩
  have hs := (X.isManifold (θ j)).subset
  have hl (T : Set ((P.prod (cube (θ i))).Points (X.unzip (θ i)).dim))
      {z : (Q.prod (cube j)).Points (X.unzip (θ i)).dim} (hz : z.2.2 ∈ face i j) :=
    iff_of_eq (congrArg (fun b => (z.1, b) ∈ T) (hg.map_lower hij hz))
  exact ⟨(hX (θ i) (θ j) (θ.monotone hij) p' Z').1.pullOn hG
      (fun z hz => ⟨(hl _ hz.2.2.1).1 hz.1.1, (hZ _ hz.2.1 hz.2.2.1 hz.2.2.2).1,
        hg.mem_face hij hz.2.2.1, (hZ _ hz.2.1 hz.2.2.1 hz.2.2.2).2⟩)
      (fun w hw => hS Subset.rfl w.2.1 hw.2.2.1) fun w hw => hS hs w.2.1 hw.2.2.1,
    (hX (θ i) (θ j) (θ.monotone hij) p' Z').2.pullOn hG
      (fun z hz => ⟨⟨(hl _ hz.2.2.1).1 hz.1.1.1, fun hw => hz.1.2 ⟨(hl _ hz.2.2.1).2 hw, hz.1.1.2⟩⟩,
        (hZ _ hz.2.1 hz.2.2.1 hz.2.2.2).1, hg.mem_face hij hz.2.2.1,
          (hZ _ hz.2.1 hz.2.2.1 hz.2.2.2).2⟩)
      (fun w hw => hS Subset.rfl w.2.1 hw.2.2.1) fun w hw => hS hs w.2.1 hw.2.2.1⟩

namespace IsExitPath

variable {h : i ≤ j} {e : ℝ → (P.prod (cube j)).Point}

/-- A constructible bundle restricts to a constructible bundle over every exit path. -/
theorem hasConstructibleLinks (he : IsExitPath h e) {X : WalledBundle P n}
    (hX : X.HasConstructibleLinks) : (X.along he.isCubeMap).HasConstructibleLinks := by
  refine hX.along he.isCubeMap fun a b => ?_
  refine match a, b with
    | 0, 0 => fun h => absurd h (by decide)
    | 0, 1 => fun _ _ _ => ⟨(e 0).1, {k | (e 0).2 k = 0}, fun b _ hb _ => ?_⟩
    | 1, 0 => fun h => absurd h (by decide)
    | 1, 1 => fun h => absurd h (by decide)
  exact (congrArg (fun t => (e t).1 = (e 0).1 ∧ ∀ k, (e t).2 k = 0 ↔ (e 0).2 k = 0)
    (hb.2 zero_lt_one)).mpr ⟨rfl, fun _ => Iff.rfl⟩

/-- An exit path as a map of the edge to the simplex with parameters. -/
def point (he : IsExitPath h e) (s : stdSimplex ℝ (Fin (1 + 1))) :
    P.Point × stdSimplex ℝ (Fin (n + 1)) :=
  ((e (s.1 1)).1, Region.simplexPoint j
    ⟨(e (s.1 1)).2, he.mem_cube (mem_Icc_of_mem_stdSimplex s.2 1)⟩)

/-- The total space over an exit path is the pull-back of the total space. -/
theorem range_totalAlong (he : IsExitPath h e) (X : WalledBundle P n) :
    range (fun z => (X.totalAlong he.isCubeMap z, base z)) = {p | base p.1 = he.point p.2.2} := by
  have H (s : stdSimplex ℝ (Fin (1 + 1))) (t : ℝ) (hs : s.1 1 = t) (ht : t ∈ Icc (0 : ℝ) 1) :
      he.point s = ((e t).1, Region.simplexPoint j ⟨(e t).2, he.mem_cube ht⟩) := by
    subst hs
    rfl
  refine X.range_totalAlong he.isCubeMap (f := fun p => he.point p.2)
    (Fin.forall_fin_two.2 ⟨fun q u => ?_, fun q u => ?_⟩)
  · refine (H _ 0 ((Region.cubeStratum (0 : Fin 2) u).2.2 1 zero_lt_one)
      ⟨le_rfl, zero_le_one⟩).trans (Prod.ext rfl (Subtype.ext (funext fun k => ?_)))
    have hm := Region.mass_lower h he.mem_face
    exact (congrArg₂ (· - ·) (congrFun hm k) (congrFun hm (k + 1))).symm
  · refine H _ (u.1 (0 : Fin 1)) ?_ (Ioc_subset_Icc_self (u.2 (0 : Fin 1)))
    change Region.mass u.1 1 - Region.mass u.1 2 = _
    rw [Region.mass_of_lt u.1 (k := 2) (by decide), sub_zero, Region.mass, Finset.prod_range_one]
    exact dif_pos (by decide)

end IsExitPath

/-- The edges of the simplex are exit paths. -/
theorem isExitPath_edge (h : i ≤ j) (p : P.Point) :
    IsExitPath h fun t => (p, fun k : Fin j => if (k : ℕ) = i then t else 1) where
  isSmooth := by
    have hs (k : Fin j) : ContDiff ℝ ∞ fun t : ℝ => if (k : ℕ) = i then t else 1 := by
      split_ifs
      exacts [contDiff_id, contDiff_const]
    exact contDiff_const.prodMk (contDiff_pi.2 hs)
  mem_face := ⟨fun k => by dsimp only; split_ifs <;> simp, fun _ => if_pos rfl⟩
  start k := by simp [Region.lower, k.2.ne]
  mem_stratum t ht k := by
    dsimp only
    split_ifs
    exacts [ht, ⟨zero_lt_one, le_rfl⟩]

/-- **Constructible bundles are conically smooth over exit paths.**  Without the fibre over the end
the total space over an exit path has a conically smooth structure for which the projection to the
half-line is conically smooth and the fibre over the start is conically smoothly embedded.  Over the
open edge it is the product of this edge and of the fibre over the end. -/
theorem HasConstructibleLinks.exists_structure_along {X : WalledBundle P n}
    (hX : X.HasConstructibleLinks) {h : i ≤ j} {e : ℝ → (P.prod (cube j)).Point}
    (he : IsExitPath h e)
    {a : ConicallySmoothStructure (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1)))}
    (ha : (⟨0, finiteStratifiedSpace (Fin 1), (finiteSet (Fin 1)).str, id⟩ :
      BasicChart ConicallySmoothStructure
        (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1)))) ∈ a.charts)
    {t : ConicallySmoothStructure (StratifiedSpace.withWalls
      (((X.along he.isCubeMap).isManifold 1).isClosed_prodWalls
        (b := edge (simplex 0) 1) (I := Ioo (0 : ℝ) 1)))} (ht : wallCharts _ ⊆ t.charts) :
    ∃ s : ConicallySmoothStructure (X.along he.isCubeMap).belowEndSpace,
      @IsConicallySmoothMap ⟨_, s⟩ ⟨_, a⟩ (X.along he.isCubeMap).toHalfLine.toContinuousMap ∧
        @IsConicallySmoothEmbedding
          (((X.along he.isCubeMap).isManifold 0).member (start (simplex 0))) ⟨_, s⟩
            (ofStart (X := X.along he.isCubeMap)) ∧
          ∃ i₁ : _ → (X.along he.isCubeMap).belowEnd,
            @IsConicallySmoothOpenEmbedding ⟨_, t⟩ ⟨_, s⟩ i₁ ∧
              range i₁ = {z | (X.along he.isCubeMap).edgeHeight z.1 ≠ 0} ∧
                ∀ z, (X.along he.isCubeMap).edgeHeight (i₁ z).1 = z.1.2 :=
  (he.hasConstructibleLinks hX).exists_conicallySmoothStructure ha ht

end HigherFusion.WalledBundle

end
