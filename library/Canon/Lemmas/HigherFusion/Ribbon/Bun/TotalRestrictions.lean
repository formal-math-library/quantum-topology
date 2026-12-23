import Canon.Lemmas.HigherFusion.Ribbon.Bun.Operators
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TotalPullback

/-!
# Total spaces of restrictions

The total space of the restriction of a resolved bundle, to other parameters or to another simplex,
is the restriction of the total space.

## Main results

* `HigherFusion.WalledBundle.smoothSpace_pull`
* `HigherFusion.WalledBundle.smoothSpace_reindex`
-/

open Set

noncomputable section

namespace HigherFusion

open ParameterSpace (IsSmooth)
open ConstructibleBundle (isSmooth_pullParam isSmooth_unzipParam)

variable {P Q : ParameterSpace} {m n : ℕ}

/-- Restriction along the identity changes nothing. -/
theorem SmoothSpace.reindex_id (X : SmoothSpace P n) : X.reindex OrderHom.id = X := by
  have hs (s : stdSimplex ℝ (Fin (n + 1))) : stdSimplex.map (OrderHom.id : _ →o _) s = s :=
    stdSimplex.map_id_apply s
  refine SmoothSpace.ext (Set.ext fun x => ?_) (Set.ext fun x => ?_)
    (funext fun j => funext fun k => Set.ext fun c => iff_of_eq (congrArg (· ∈ X.smooth j k) ?_))
  · exact iff_of_eq (congrArg (fun s => ((x.1.1, s), x.2) ∈ X.space) (hs x.1.2))
  · exact iff_of_eq (congrArg (fun s => ((x.1.1, s), x.2) ∈ X.wall) (hs x.1.2))
  · exact (Plot.mk.injEq ..).mpr ⟨rfl, funext fun v => Subtype.ext (Prod.ext rfl
      (Region.unzipMap_id j (c.base v).1.2)), rfl⟩

namespace WalledBundle

/-- The place of a point under a point of an unzip lies over that of the point of the unzip. -/
theorem toPlaces_toTotal_eq_iff {B : WalledBundle P n} {j : Fin (n + 1)} (x : (B.unzip j).space)
    {y : Place} : toPlaces (toTotal x) = (overSimplex j ⟨x.1.2, mem_overCube x.2⟩, y) ↔
      (toPlaces (toTotal x)).2 = y :=
  ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext (base_toTotal x) h⟩

section

variable (B : WalledBundle P n) {g : Q.Point → P.Point} (hg : IsSmooth g)
  (θ : Fin (m + 1) →o Fin (n + 1))

/-- The points over the image of the simplex come from the restriction. -/
theorem exists_totalBelow_eq {z : B.TotalSpace} {x : Q.Places m}
    (h : toPlaces z = (Prod.map g (stdSimplex.map θ) x.1, x.2)) :
    ∃ z', B.totalBelow hg θ z' = z ∧ toPlaces z' = x := by
  obtain ⟨z', hz'⟩ := (congrArg ((z, x.1) ∈ ·) (B.range_totalBelow hg θ)).mpr (congrArg Prod.fst h)
  obtain rfl : _ = z := congrArg Prod.fst hz'
  exact ⟨z', rfl, Prod.ext (congrArg Prod.snd hz') (congrArg Prod.snd h :)⟩

/-- The total space of a restriction to other parameters and to another simplex. -/
theorem smoothSpace_pull_reindex : ((B.pull g hg).reindex θ).smoothSpace =
    (B.smoothSpace.pull g hg).reindex θ := by
  have hb (z : ((B.pull g hg).reindex θ).TotalSpace) : toPlaces (B.totalBelow hg θ z) =
      (Prod.map g (stdSimplex.map θ) (base z), (toPlaces z).2) :=
    Prod.ext (B.base_totalBelow hg θ z) rfl
  refine SmoothSpace.ext (Set.ext fun x => ⟨?_, fun ⟨z, h⟩ => ?_⟩)
    (Set.ext fun x => ⟨?_, fun ⟨z, hz, h⟩ => ?_⟩)
      (funext fun j => funext fun k => Set.ext fun c => forall₂_congr fun v _ => exists_congr
        fun F => exists_congr fun U => and_congr_right fun _ => and_congr_right fun _ =>
          forall₂_congr fun w _ => ?_)
  · rintro ⟨z, rfl⟩
    exact ⟨_, hb z⟩
  · obtain ⟨z', -, h'⟩ := B.exists_totalBelow_eq hg θ h
    exact ⟨z', h'⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz.1, hb z⟩
  · obtain ⟨z', rfl, h'⟩ := B.exists_totalBelow_eq hg θ h
    exact ⟨z', ⟨hz, z'.2.2.1.2⟩, h'⟩
  · have key (h : (F w, (c.base w).1) ∈ (((B.pull g hg).reindex θ).unzip j).space) :
        toPlaces (toTotal ⟨_, h⟩) = c.point w ↔
          toPlaces (toTotal (B.pointBelow hg θ ⟨_, h⟩)) = ((c.along (isSmooth_unzipParam θ j)
            fun _ h => Region.unzipMap_mem θ j h).along (isSmooth_pullParam hg (θ j))
              fun _ h => h).point w := by
      refine (toPlaces_toTotal_eq_iff _).trans (.trans ?_ (toPlaces_toTotal_eq_iff _).symm)
      rw [← totalBelow_toTotal, hb]
      rfl
    exact ⟨fun ⟨h, e⟩ => ⟨h.1, (key h).1 e⟩, fun ⟨h, e⟩ => ⟨⟨h, (c.base w).2⟩, (key _).2 e⟩⟩

end

/-- The total space of a restriction to other parameters. -/
theorem smoothSpace_pull (B : WalledBundle Q n) {g : P.Point → Q.Point} (hg : IsSmooth g) :
    (B.pull g hg).smoothSpace = B.smoothSpace.pull g hg := by
  have h := B.smoothSpace_pull_reindex hg OrderHom.id
  rwa [reindex_id, SmoothSpace.reindex_id] at h

/-- The total space of a restriction to another simplex. -/
theorem smoothSpace_reindex (θ : Fin (m + 1) →o Fin (n + 1)) (B : WalledBundle P n) :
    (B.reindex θ).smoothSpace = B.smoothSpace.reindex θ :=
  B.smoothSpace_pull_reindex (g := id) P.contDiff_vec_retract θ

end WalledBundle

end HigherFusion

end
