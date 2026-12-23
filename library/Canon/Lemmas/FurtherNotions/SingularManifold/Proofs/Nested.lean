import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts
import Canon.Lemmas.FurtherNotions.SingularManifold.Conical

/-!
# The cones of different codimensions in the space of a tuple

In the space glued from a member of a tuple the cones of different codimensions agree with the
cones inside the links, as the identifications of the walls agree at the corners.

## Main results

* `CobordismSingularities.ConeMaps.IsGlued.exists_cone_mk`: the maps from the cones move the points
  of the walls by the radial coordinate.
* `CobordismSingularities.ConeMaps.IsGlued.isNestedCone`: the maps of different codimensions are
  compatible.
-/

open Bundle HigherBord Set Topology

namespace CobordismSingularities

open Extend

variable {n k l m : ℕ} {K : Fin n → ℕ}

/-- The identification of a wall inside a link is defined at vectors of its deeper stratum, and
vectors of the link at their label. -/
theorem exists_mem_link_of_mem_linkWall {X : StructuredShape n k} {i : Fin k}
    (hX : ∀ α, X.IsLinkFibre i α) {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)} {w}
    (hw : w ∈ X.linkWall i i' j) :
    ∃ eS ∈ X.link i i'.succ, eS.1.2.2.proj = w.1.1.1 ∧ eS.1.1 = w.1.1.2 ∧
      (eS.2.proj, w.1.2) ∈ X.linkVectors (i'.castLE i.isLt.le) j := by
  obtain ⟨α, hα⟩ := exists_frame (i := i) (X.bundle i.succ) w.1.1.1
  let w₀ : WallGraph n 0 :=
    (((((w.1.1.2.1, (Collar.sliceTime n i, ExtSimplex.vertex 0))), (w.1.1.2.2, 0)), w.1.2), w.2)
  have hw₀ : w₀ ∈ X.frameWalls i α i' j := by
    refine ⟨Collar.sliceTime_mem_box i _, fun d hd => ⟨if_neg hd.ne, rfl⟩, ?_⟩
    rw [hα]
    exact hw
  obtain ⟨ι, hW, -⟩ := (hX α).2.2.1 i' j (0 : Fin 1)
  obtain ⟨q, ⟨zS, ⟨-, -, b, v, -, hl⟩, zE, hE, hx, rfl⟩, he⟩ := (Set.ext_iff.1 hW _).1 hw₀
  have h1 : (zS.1, zE.1.1) = w₀.1 := congrArg Prod.fst he
  refine ⟨_, hl, hα, ?_, zE, hE, Prod.ext hx (congrArg Prod.snd h1 :)⟩
  exact Prod.ext (congrArg (fun q => q.1.1.1) h1) (congrArg (fun q => q.1.2.1) h1)

/-- The identification of a wall takes points without vectors to points. -/
theorem wallFun_zero {X : StructuredShape n k} {p : X.Tuple m K l} {i : Fin k}
    {j : Fin ((i : ℕ) + 1)} {β : Fin m} (hreg : IsRegularLink X i j) {x : TotalInf n l}
    {e : ℕ → ℝ} (hq : ((x, 0), (e, 0)) ∈ wallSource p i j β) :
    (wallFun p i j β ((x, 0), (e, 0))).2 = 0 := by
  simpa using congrArg Prod.snd (wallFun_smul_add hreg hq hq rfl rfl 0 0).2

namespace ConeSpace

variable {P : Fin (k + 1) → Set (TotalInf n l)} {B : Set ((Fin n → ℝ) × ExtSimplex l)}
  (h : IsConfiguration P B) {c : ℕ}

/-- A point of a stratum that stays in it under the gluing is its own class. -/
theorem point_glue_of_idx_eq (a : Pieces P c) (ha : (glue h a).idx = a.1.1) :
    (glue h a).point = a.2.1 := by
  unfold glue at ha ⊢
  split_ifs with hS
  · rw [dif_pos hS] at ha
    have := (mem_wallsAt.1 ((wallsAt a).max'_mem hS)).1
    have := congrArg Fin.val ha
    simp only [Fin.val_succ] at this
    omega
  · rfl

/-- Points of strata with the same codimension and the same point have one class. -/
theorem glue_congr {j j' : Fin (k + 1)} {hj : (j : ℕ) ≤ c} {hj' : (j' : ℕ) ≤ c}
    {x x' : TotalInf n l} {hx : x ∈ P j} {hx' : x' ∈ P j'} (e : j = j') (e' : x = x') :
    glue h ⟨⟨j, hj⟩, x, hx⟩ = glue h ⟨⟨j', hj'⟩, x', hx'⟩ := by
  subst e e'
  rfl

end ConeSpace

namespace ConeMaps.IsGlued

variable {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M} {p : X.toStructuredShape.Tuple m K l} {β : Fin m}
  {w : (Fin n → ℝ) × ExtSimplex l → ℝ}
  {hw : ∀ i, ConeSpace.IsCollarHeight (P := p.pointSets β) (B := boxFamily p.intervals) i w}
  {φ : M ≃ₜ ConeSpace.Space (p.isConfiguration_pointSets β) k}
  {e : ∀ i, S.Links i ≃ₜ ConeSpace.OpenWall (p.isConfiguration_pointSets β) i}

/-- The map from the cone takes a point of the pulled back links to the point of the wall that the
identification gives, moved by the radial coordinate. -/
theorem exists_cone_mk (hS : S.IsGlued hw φ e) {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {x : S.linkPoints i j} {q : ℕ → ℝ} {t : (Fin n → ℝ) × ExtSimplex l}
    (h0 : q (radialCoord k i) = 0)
    (hq : (q, t) ∈ p.pointSets β (linkCodim j))
    (he : (e i (.mk j x)).1.1 = ConeSpace.glue (p.isConfiguration_pointSets β)
      ⟨⟨linkCodim j, Nat.le_of_lt_succ j.isLt⟩, (q, t), hq⟩)
    {r : ℝ} (hr : 0 ≤ r) (hrw : r < S.width x.1.2) :
    ∃ hm : (Pi.single (radialCoord k i) r + q, t) ∈ p.pointSets β (linkCodim j),
      φ (S.cone i (r, .mk j x)) = ConeSpace.glue (p.isConfiguration_pointSets β)
        ⟨⟨linkCodim j, Nat.le_of_lt_succ (linkCodim j).isLt⟩, _, hm⟩ := by
  have hset : ConeSpace.setRadial i r ((q, t) : TotalInf n l) =
      (Pi.single (radialCoord k i) r + q, t) := by
    refine Prod.ext (funext fun c => ?_) rfl
    by_cases hc : c = radialCoord k i
    · subst hc
      simp [ConeSpace.setRadial, h0]
    · simp [ConeSpace.setRadial, hc]
  obtain ⟨hm, hc⟩ := ConeSpace.cone_of_eq_glue (hw i)
    ⟨_, (hS.mem_coneSet_iff i (r, .mk j x)).1 ⟨hr, hrw⟩⟩ _ he
  rw [← hset]
  exact ⟨hm, (hS.cone_eq i _).trans hc⟩

/-- In the space glued from a member of a tuple the maps of different codimensions are
compatible. -/
theorem isNestedCone (hS : S.IsGlued hw φ e)
    (hcol : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)), X.toStructuredShape.IsCollared i j w
      (p.strata i.succ β) (p.strata (linkCodim j) β) (p.walls i j β))
    (hnest : ∀ (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)),
      X.toStructuredShape.IsNested i i' j w (p.strata i.succ β)
        (p.walls i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β) (p.walls i i'.succ β)
        (p.walls (i'.castLE i.isLt.le) j β))
    (hlabel : ∀ (j : Fin (k + 1)) (s : S.Stratum j), ∃ z ∈ p.strata j β,
      z.1.1 = (φ s).point ∧ z.2.proj = S.label s)
    (hwall : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (x : S.linkPoints i j) (q : ℕ → ℝ),
      (((((φ x.1.2).point, 0), (x.1.1, 0)), (q, 0)) : WallGraph n l) ∈ p.walls i j β →
        ∃ hq, (e i (.mk j x)).1.1 = ConeSpace.glue (p.isConfiguration_pointSets β)
          ⟨⟨linkCodim j, Nat.le_of_lt_succ j.isLt⟩, (q, (φ x.1.2).point.2), hq⟩)
    (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) : S.IsNestedCone i i' j := by
  intro s e₀ e' pt hs _ hW r r' hr hrw hr' hrw'
  have hin : (i : ℕ) < n := i.isLt.trans_le X.length_le
  have hreg := isRegularLink_of_isLinkFibre (X := X.toStructuredShape) hin (X.isLink i) i'.succ
  have hreg' := isRegularLink_of_isLinkFibre (X := X.toStructuredShape)
    ((i'.castLE i.isLt.le).isLt.trans_le X.length_le) (X.isLink (i'.castLE i.isLt.le)) j
  -- a vector of the stratum and one of the link
  obtain ⟨zS, hzS, hpt, hlab⟩ := hlabel i.succ s
  have hzS₀ := exists_zero_vector (p.2.1 i.succ) β hzS
  obtain ⟨eS, heS, heSx, heSe, heS'⟩ :=
    exists_mem_link_of_mem_linkWall (X := X.toStructuredShape) (X.isLink i) hW
  obtain ⟨v, hv⟩ := hreg.full eS heS 0 (TotalSpace.mk zS.2.proj 0) (hlab.trans heSx.symm)
  have hvx : v.proj = eS.2.proj := hreg.proj_eq _ hv _ heS (hlab.trans heSx.symm) rfl
  rw [heSe] at hv
  -- the point of the wall of codimension `i + 1`
  have hq₁ : (((zS.1.1, 0), (e₀, 0)) : FamilyVector n l × PointVector) ∈
      wallSource p i i'.succ β := ⟨_, hzS₀, _, hv, rfl, rfl⟩
  have hy := wallFun_zero hreg hq₁
  have hyr := (wallFun_proj hq₁).2.2.1
  set y := wallFun p i i'.succ β ((zS.1.1, 0), (e₀, 0)) with hydef
  have hyW : ((((zS.1.1, 0), (e₀, 0)), y) : WallGraph n l) ∈ p.walls i i'.succ β :=
    mem_walls_iff.2 ⟨hq₁, rfl⟩
  have hwx : S.width s = w zS.1.1.2 := by
    rw [hS.width_eq, hpt]
    rfl
  rw [hwx] at hrw hrw'
  -- the point of the stratum `i' + 1` above it
  let z' : X.toStructuredShape.Graph (linkCodim i'.succ) l :=
    (((Pi.single (radialCoord k i) r + y.1, zS.1.1.2), (0, 0)), v)
  have hz' : z' ∈ p.strata (linkCodim i'.succ) β := by
    refine (hcol i i'.succ z' ?_).2 ⟨_, hzS₀, _, hv, y, hyW, r, 0, hr.le, rfl, rfl, ?_, rfl⟩
    · simpa [z', hyr] using hrw
    · simp [z', hy]
  -- the point of the wall of codimension `i' + 1`
  have hq₂ : ((z'.1.1, 0), (e', 0)) ∈ wallSource p (i'.castLE i.isLt.le) j β :=
    mem_wallSource_iff.2 ⟨z', hz', rfl, hvx ▸ heS'⟩
  have hq0 := wallFun_zero hreg' hq₂
  set q := wallFun p (i'.castLE i.isLt.le) j β ((z'.1.1, 0), (e', 0)) with hqdef
  have hqW : ((((z'.1.1, 0), (e', 0)), q) : WallGraph n l) ∈ p.walls (i'.castLE i.isLt.le) j β :=
    mem_walls_iff.2 ⟨hq₂, rfl⟩
  have hN := hnest i i' j _ hzS₀ _ hv y (e', 0) q (pt, 0) r r' 0 0 hr.le hrw hr' hrw' rfl hyW
    (by
      simp only [hy, Pi.single_zero, add_zero]
      exact hqW) (by
      rw [hlab]
      exact hW)
  simp only [hq0, Pi.single_zero, add_zero, sub_zero] at hN
  -- the point of the link
  obtain ⟨zS', hzS', h1, h2⟩ := mem_wallSource_iff.1 (mem_walls_iff.1 hN).1
  have hlab' : zS'.2.proj = S.label s :=
    (proj_eq (p.2.1 i.succ) β hzS' hzS₀ (congrArg Prod.fst h1)).trans hlab
  rw [hlab'] at h2
  refine ⟨h2, fun x hx => ?_⟩
  -- the point of the stratum `i' + 1` is the one above the wall
  obtain ⟨hm₁, he₁⟩ := hwall i i'.succ ⟨(e₀, s), hs⟩ y.1 (by
    rw [← hpt]
    convert hyW
    exact hy.symm)
  obtain ⟨hm₁', hx₁⟩ := hS.exists_cone_mk hyr hm₁ he₁ hr.le (hwx ▸ hrw)
  rw [← hx] at hx₁
  have ht : (φ s.1).point.2 = zS.1.1.2 := congrArg Prod.snd hpt.symm
  have hxi : (φ x.1).idx = linkCodim i'.succ := (hS.codim_eq x.1).symm.trans x.2
  have hxp : (φ x.1).point = z'.1.1 := by
    rw [hx₁] at hxi ⊢
    rw [ConeSpace.point_glue_of_idx_eq _ _ hxi]
    exact Prod.ext rfl ht
  -- its label is that of the point of the link
  obtain ⟨zx, hzx, hxpt, hxlab⟩ := hlabel _ x
  have hxl : S.label x = eS.2.proj := by
    rw [← hxlab, ← hvx]
    exact proj_eq (p.2.1 _) β hzx hz' (hxpt.trans hxp)
  have he' : (e', x) ∈ S.linkPoints (i'.castLE i.isLt.le) j := by
    change (S.label x, (e', 0)) ∈
      X.toStructuredShape.linkVectors (i'.castLE i.isLt.le) j
    rw [hxl]
    exact heS'
  refine ⟨he', φ.injective ?_⟩
  obtain ⟨hm₂, he₂⟩ := hwall (i'.castLE i.isLt.le) j ⟨(e', x), he'⟩ q.1 (by
    rw [hxp]
    convert hqW
    exact hq0.symm)
  have hxw : S.width x = w zS.1.1.2 := by
    rw [hS.width_eq]
    exact (congrArg (fun y : TotalInf n l => w y.2) hxp :)
  obtain ⟨hm₂', hx₂⟩ := hS.exists_cone_mk (wallFun_proj hq₂).2.2.1 hm₂ he₂ hr' (hxw ▸ hrw')
  have hqr := (wallFun_proj (mem_walls_iff.1 hN).1).2.2.1
  rw [(mem_walls_iff.1 hN).2] at hqr
  obtain ⟨hm₃, he₃⟩ := hwall i (j.castLE (Nat.succ_le_succ i'.isLt.le)) ⟨(_, s), h2⟩ _ (by
    rw [← hpt]
    exact hN)
  obtain ⟨hm₃', hx₃⟩ := hS.exists_cone_mk hqr hm₃ he₃ hr.le (hwx ▸ hrw)
  rw [hx₂, hx₃]
  refine ConeSpace.glue_congr _ rfl (Prod.ext ?_ ?_)
  · simp [← hqdef]
  · exact (congrArg Prod.snd hxp).trans ht.symm

end ConeMaps.IsGlued

end CobordismSingularities
