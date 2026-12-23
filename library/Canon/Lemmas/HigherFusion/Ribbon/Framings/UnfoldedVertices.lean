import Canon.Lemmas.HigherFusion.Ribbon.Framings.Signs
import Canon.Lemmas.HigherFusion.Ribbon.Framings.WallComponents
import Canon.Lemmas.HigherFusion.Ribbon.Strata.RigidSquare

/-!
# Solid framings without folds over the vertices

A solid framing of a family of constructible bundles over the simplex has no folds if its
restrictions to the vertices of the simplex have none, already for one parameter.  Over a stratum
the bundle is a fibre bundle and the framing is injective on the tangent spaces of the walls and of
their complement, so whether it has a fold is the same along every component of the walls, and each
of them meets the fibre over the vertex.  On the faces of the cubes it follows by continuity.

## Main results

* `HigherFusion.WalledBundle.SolidFraming.isUnfolded_of_pull`: one parameter is enough.
* `HigherFusion.WalledBundle.SolidFraming.isUnfolded_of_reindex`: the vertices are enough.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (toVertexHom unzipMap_one)
open ConstructibleBundle (unzipPoint)

variable {P R : ParameterSpace} {n : ℕ}

/-- The stratum is dense in the cube. -/
theorem overCube_subset_closure (P : ParameterSpace) (j : ℕ) :
    overCube P j ⊆ closure (overStratum P j) := by
  intro b hb
  have h1 := (continuous_ray b).tendsto 0
  rw [ray_zero] at h1
  refine mem_closure_of_tendsto (h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs k
  have h := hb k
  change b.2 k + s * (1 - b.2 k) ∈ Ioc 0 1
  constructor <;> nlinarith [h.1, h.2, hs.1, hs.2]

namespace WalledBundle.SolidFraming

variable {B : WalledBundle P n} (F : B.SolidFraming)

/-- A solid framing has no folds if it has none in the fibres over the vertices for one
parameter. -/
theorem isUnfolded_of_hasNoFold (s : P.Point) (h : ∀ j, ∀ w ∈ (B.unzip j).wall, w.2 = (s, 1) →
    HasNoFold {y | (y, w.2) ∈ (B.unzip j).space} (fun y v => F.map j ((y, w.2), v)) w.1) :
    F.IsUnfolded := by
  intro j
  have hs := (B.isManifold j).subset
  have hC : Convex ℝ ((P.prod (cube j)).retract ⁻¹' overStratum P j) :=
    fun v hv w hw a b ha hb hab k => convex_Ioc (0 : ℝ) 1 (hv k) (hw k) ha hb hab
  have hCB : overStratum P j ⊆ overCube P j := fun b hb k => Ioc_subset_Icc_self (hb k)
  have hBC := overCube_subset_closure P j
  have h1 : ((s, 1) : (P.prod (cube j)).Point) ∈ overStratum P j := fun k => ⟨one_pos, le_rfl⟩
  have key := fun w hw => (B.isManifold j).isUnfoldedAt (w := w) hw (F.isTangentMap j) (F.injOn j)
    hC hCB hBC
  have hall : ∀ w ∈ (B.unzip j).wall, w.2 ∈ overStratum P j →
      (B.unzip j).IsUnfoldedAt (F.map j) w := by
    refine (B.isFibreBundle j).forall_mem_wall hs h1 (fun w hw hwC => ?_) fun w hw hwb => ?_
    · by_cases hp : (B.unzip j).IsUnfoldedAt (F.map j) w
      · exact nhdsWithin_le_nhds (hp.eventually.mono fun z hz => iff_of_true hz hp)
      · refine (not_frequently.1 fun hn => hp (key w (hs hw) fun _ => ?_)).mono fun z hz =>
          iff_of_false hz hp
        exact (frequently_nhdsWithin_iff.1 hn).mono fun z hz =>
          ⟨hz.2.1, hz.2.2, hz.1.hasNoFold (hs hz.2.1)⟩
    · exact key w (hs hw) fun _ => mem_closure_iff_frequently.1
        (subset_closure ⟨hw, hwb ▸ h1, h j w hw hwb⟩)
  exact fun w hw => key w hw fun hwall =>
    ((B.isManifold j).frequently_mem_wall hwall hCB hBC).mono fun z hz =>
      ⟨hz.1, hz.2, (hall z hz.1 hz.2).hasNoFold (hs hz.1)⟩

variable {F}

/-- **A solid framing has no folds if it has none for one parameter.** -/
theorem isUnfolded_of_pull {g : R.Point → P.Point} {hg : IsSmooth g}
    (h : (F.pull g hg).IsUnfolded) : F.IsUnfolded := by
  refine F.isUnfolded_of_hasNoFold (g (R.retract 0)) ?_
  rintro j ⟨y, _⟩ hw rfl
  have hy := (B.isManifold j).subset hw
  exact (h j (y, R.retract 0, 1) hy).hasNoFold hy

/-- **A solid framing has no folds if it has none over the vertices of the simplex.** -/
theorem isUnfolded_of_reindex (h : ∀ v : Fin (n + 1), (F.reindex (toVertexHom v)).IsUnfolded) :
    F.IsUnfolded := by
  refine F.isUnfolded_of_hasNoFold (P.retract 0) ?_
  rintro v ⟨y, _⟩ hw rfl
  let b : (P.prod (cube 0)).Point := (P.retract 0, 1)
  have e : ∀ y : Fin (B.unzip v).dim → ℝ,
      unzipPoint (P := P) (toVertexHom v) 0 (y, b) = (y, P.retract 0, 1) := fun y =>
    Prod.ext rfl (Prod.ext rfl (unzipMap_one _ 0))
  have hb : b ∈ overCube P 0 := fun k => k.elim0
  have hS : {y | (y, b) ∈ ((B.reindex (toVertexHom v)).unzip 0).space} =
      {y | (y, P.retract 0, 1) ∈ (B.unzip v).space} := Set.ext fun y =>
    (and_iff_left hb).trans (Iff.of_eq (congrArg (· ∈ (B.unzip v).space) (e y)))
  have hy := hS.ge ((B.isManifold v).subset hw)
  refine (congrArg₂ (HasNoFold · · y) hS (funext fun y => funext fun u => ?_)).mp
    ((h v 0 (y, b) hy).hasNoFold hy)
  exact (F.reindexMap_of_mem (toVertexHom v) (j := 0) (x := ((y, b), u)) hb).trans
    (congrArg (fun w => F.map v (w, u)) (e y))

end WalledBundle.SolidFraming

end HigherFusion

end
