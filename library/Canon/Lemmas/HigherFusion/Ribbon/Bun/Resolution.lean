import Canon.Lemmas.HigherFusion.Ribbon.Bun.Curves
import Canon.Lemmas.HigherFusion.Ribbon.Bun.FibreBundles
import Canon.Lemmas.HigherFusion.Ribbon.Bun.GluedBundle
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Isomorphisms
import Canon.Lemmas.HigherFusion.Ribbon.Bun.LocalLinks
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Models
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Restrictions

/-!
# Every constructible bundle has a resolution

The unzips of the local models of a constructible bundle fit together to unzips of the bundle.
These are manifolds with walls over the cubes, with link maps between them, and the given bundle is
the total space of this resolved bundle.

## Main results

* `HigherFusion.SmoothSpace.IsConstructibleBundle.exists_resolution`
* `HigherFusion.SmoothSpace.IsLocallyResolved.isConstructibleBundle`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open WalledBundle (toTotal toPlaces base toTotal_eq_totalPoint)
open LocalModels (IsEmbedded param toSpace)

variable {P : ParameterSpace} {n : ℕ}

/-- A function that is smooth along another one is smooth on the maps on which this one is. -/
theorem ParameterSpace.IsSmoothAlong.exists_contDiffOn {Q : ParameterSpace} {Y E F G : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {base : Y → Q.Point} {f : Y → E}
    {g : Y → F} {D : Set G} {v : G} {q : G → Y} (h : Q.IsSmoothAlong base f g (q v)) (hv : v ∈ D)
    (hq : ContinuousWithinAt q D v) (hf : ContDiffOn ℝ ∞ (fun w => f (q w)) D)
    (hb : ContDiffOn ℝ ∞ (fun w => Q.vec (base (q w))) D) :
    ∃ U ∈ 𝓝[D] v, U ⊆ D ∧ ContDiffOn ℝ ∞ (fun w => g (q w)) U := by
  obtain ⟨K, hK, hgK⟩ := h
  have hc : ContinuousWithinAt (fun w => (f (q w), Q.vec (base (q w)))) D v :=
    (hf.continuousOn v hv).prodMk (hb.continuousOn v hv)
  refine ⟨_, inter_mem self_mem_nhdsWithin ((hc.eventually hK).and (hq.eventually hgK)),
    inter_subset_left, ContDiffOn.congr (f := fun w => K (f (q w), Q.vec (base (q w))))
      (fun w hw => ?_) fun _ hw => hw.2.2⟩
  exact hw.2.1.comp_contDiffWithinAt w ((hf.prodMk hb).mono inter_subset_left w hw)

namespace SmoothSpace

variable {X : SmoothSpace P n} {ι : Type} {L : LocalModels P n X.Carrier ι} [T2Space X.Carrier]

/-- The smooth maps to the space are those that lift, near every point, to smooth maps to the glued
unzips. -/
theorem HasModels.mem_smooth_iff_of_isEmbedded (hL : X.HasModels L) {j : Fin (n + 1)} {k : ℕ}
    {c : Plot P j k} {V : WalledFamily (P.prod (cube j))} {e : L.Unzip j → Fin V.dim → ℝ}
    (he : IsEmbedded V e) :
    c ∈ X.smooth j k ↔ ∀ v ∈ c.domain, ∃ F : (Fin k → ℝ) → Fin V.dim → ℝ, ∃ U ∈ 𝓝[c.domain] v,
      ContDiffOn ℝ ∞ F U ∧ ∀ w ∈ U, ∃ h : (F w, (c.base w).1) ∈ V.space,
        (toSpace (he.homeomorph.symm ⟨_, h⟩)).1 = c.point w := by
  classical
  rw [hL.mem_smooth_iff]
  refine forall₂_congr fun v hv => ⟨fun ⟨a, F, U, hU, hF, H⟩ => ?_, fun ⟨F, U, hU, hF, H⟩ => ?_⟩
  · choose h x hx hxc ht using H
    have hvU : v ∈ U ∩ c.domain := ⟨mem_of_mem_nhdsWithin hv hU, hv⟩
    let y (w : ↥(U ∩ c.domain)) : L.piece j a := ⟨⟨_, h w w.2.1⟩,
      (congrArg (· ∈ (L.chart a).target) (ht w w.2.1)).mpr ((L.chart a).map_source (hx w w.2.1))⟩
    let q (w : Fin k → ℝ) : L.Unzip j :=
      L.ofPiece j a (if hw : w ∈ U ∩ c.domain then y ⟨w, hw⟩ else y ⟨v, hvU⟩)
    have hq {w} (hw : w ∈ U ∩ c.domain) : q w = L.ofPiece j a (y ⟨w, hw⟩) :=
      congrArg (L.ofPiece j a) (dif_pos hw)
    have hqc : ContinuousOn q (U ∩ c.domain) := by
      refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr (f := L.ofPiece j a ∘ y) ?_
        fun w => (hq w.2).symm)
      refine (LocalModels.isOpenEmbedding_ofPiece a).continuous.comp
        (Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _)
      · exact (hF.continuousOn.mono inter_subset_left).domRestrict
      · exact ((continuous_subtype_val.comp_continuousOn c.continuousOn_base).mono
          inter_subset_right).domRestrict
    obtain ⟨U', hU', hUU, hs⟩ := ParameterSpace.IsSmoothAlong.exists_contDiffOn (q := q)
      (he.isSmoothAlong a (q v) ⟨_, rfl⟩).1 hvU (hqc v hvU)
      ((hF.mono inter_subset_left).congr fun w hw => by
        rw [hq hw, LocalModels.position_ofPiece])
      ((c.contDiffOn.mono inter_subset_right).congr fun w hw => by
        rw [hq hw]
        rfl)
    rw [nhdsWithin_inter_of_mem hU] at hU'
    refine ⟨_, U', hU', hs, fun w hw => ?_⟩
    have h1 : (e (q w), (c.base w).1) = (he.homeomorph (q w)).1 :=
      Prod.ext rfl (congrArg param (hq (hUU hw))).symm
    refine ⟨h1 ▸ (he.homeomorph (q w)).2, Eq.trans (congrArg Carrier.val ?_) (hxc w (hUU hw).1)⟩
    refine (congrArg toSpace (((Homeomorph.symm_apply_eq _).2 (Subtype.ext h1)).trans
      (hq (hUU hw)))).trans ?_
    exact (congrArg (L.chart a).symm (ht w (hUU hw).1)).trans ((L.chart a).left_inv (hx w _))
  · choose h H using H
    have hvU : v ∈ U ∩ c.domain := ⟨mem_of_mem_nhdsWithin hv hU, hv⟩
    let q (w : Fin k → ℝ) : L.Unzip j :=
      he.homeomorph.symm (if hw : w ∈ U then ⟨_, h w hw⟩ else ⟨_, h v hvU.1⟩)
    have hq {w} (hw : w ∈ U) : q w = he.homeomorph.symm ⟨_, h w hw⟩ :=
      congrArg he.homeomorph.symm (dif_pos hw)
    have hq' {w} (hw : w ∈ U) : (e (q w), param (q w)) = (F w, (c.base w).1) :=
      congrArg Subtype.val ((congrArg he.homeomorph (hq hw)).trans
        (he.homeomorph.apply_symm_apply _))
    have hqe : ContDiffOn ℝ ∞ (fun w => e (q w)) (U ∩ c.domain) :=
      (hF.mono inter_subset_left).congr fun w hw => congrArg Prod.fst (hq' hw.1)
    obtain ⟨a, y, hy⟩ := LocalModels.exists_ofPiece_eq (q v)
    have hb : ContDiffOn ℝ ∞ (fun w => (P.prod (cube j)).vec (param (q w))) (U ∩ c.domain) :=
      (c.contDiffOn.mono inter_subset_right).congr fun w hw =>
        congrArg (fun x => (P.prod (cube j)).vec x.2) (hq' hw.1)
    have hqc : ContinuousWithinAt q (U ∩ c.domain) v := by
      refine he.isEmbedding.isInducing.tendsto_nhds_iff.2 (ContinuousWithinAt.prodMk
        (f := fun w => e (q w)) (g := fun w => param (q w)) (hqe.continuousOn v hvU) ?_)
      exact (((continuous_subtype_val.comp_continuousOn c.continuousOn_base).mono
        inter_subset_right).congr
        fun w hw => congrArg Prod.snd (hq' hw.1)) v hvU
    obtain ⟨U', hU', hUU, hs⟩ := ParameterSpace.IsSmoothAlong.exists_contDiffOn (q := q)
      (he.isSmoothAlong a (q v) ⟨y, hy⟩).2 hvU hqc hqe hb
    have h1 := hqc.eventually
      ((LocalModels.isOpenEmbedding_ofPiece a).isOpen_range.mem_nhds ⟨y, hy⟩)
    rw [nhdsWithin_inter_of_mem hU] at hU' h1
    refine ⟨a, _, _, inter_mem hU' h1, hs.mono inter_subset_left, fun w ⟨hw, y', hy'⟩ => ?_⟩
    have h2 := (hUU hw).1
    have h4 : (L.position j a (q w), (c.base w).1) = y'.1.1 := Prod.ext
      ((congrArg (L.position j a) hy').symm.trans (LocalModels.position_ofPiece y'))
      ((congrArg Prod.snd (hq' h2)).symm.trans (congrArg param hy').symm)
    refine ⟨h4 ▸ y'.1.2, toSpace (q w), ?_, ?_, ?_⟩
    · exact hy' ▸ (L.chart a).map_target y'.2
    · exact (congrArg (fun q => (toSpace q).1) (hq h2)).trans (H w h2)
    · exact (congrArg toTotal (Subtype.ext h4)).trans (((L.chart a).right_inv y'.2).symm.trans
        (congrArg (fun q => L.chart a (toSpace q)) hy'))

/-- **A space that is locally the total space of a resolved bundle is one** if it is separated and
if the families over the cubes that are its parts over the strata are fibre bundles there. -/
theorem IsLocallyResolved.exists_resolution [FiniteDimensional ℝ P.Vec] {X : SmoothSpace P n}
    (h : X.IsLocallyResolved) (hX : X.IsSeparated)
    (hF : ∀ (j : Fin (n + 1)) (V : WalledFamily (P.prod (cube j))) p, V.IsManifold (overCube P j) →
      X.IsGivenBy j V p → (V.withFrame 0).IsFibreBundle (overStratum P j)) :
    ∃ B : WalledBundle P n, B.HasConstructibleLinks ∧ X.IsIsomorphic B.smoothSpace := by
  classical
  have := hX.t2Space
  obtain ⟨ι, _, L, hL⟩ := h.exists_localModels
  have hbase {j} (q : L.Unzip j) : (toSpace q).1.1 = overSimplex j ⟨_, LocalModels.param_mem q⟩ :=
    (hL.proj_eq _).symm.trans (LocalModels.proj_toSpace q)
  have hF' : ∀ j V, ∀ e : L.Unzip j → _, IsEmbedded V e →
      (V.withFrame 0).IsFibreBundle (overStratum P j) := fun j V e he => by
    let p (w : (P.prod (cube j)).Points V.dim) : Place :=
      if h : w ∈ V.space then (toSpace (he.homeomorph.symm ⟨w, h⟩)).1.2 else default
    have hp (b : overCube P j) {u} (hu : (u, b.1) ∈ V.space) :
        (overSimplex j b, p (u, b.1)) = (toSpace (he.homeomorph.symm ⟨_, hu⟩)).1 := by
      refine Prod.ext ((congrArg (overSimplex j) (Subtype.ext ?_)).trans (hbase _).symm)
        (congrArg (fun x => x) (dif_pos hu))
      exact congrArg (fun w => w.1.2) (he.homeomorph.apply_symm_apply ⟨_, hu⟩).symm
    have hq {b : overCube P j} (hb : b.1 ∈ overStratum P j) {u} (hu : (u, b.1) ∈ V.space) :
        param (he.homeomorph.symm ⟨_, hu⟩) ∈ overStratum P j :=
      (congrArg (fun w => w.1.2 ∈ overStratum P j)
        (he.homeomorph.apply_symm_apply ⟨_, hu⟩)).mpr hb
    refine hF j V p he.isManifold ⟨fun b hb => ⟨fun u hu => ?_, fun u hu u' hu' h => ?_,
      fun y hy => ?_⟩, fun b hb u hu => ?_, fun k c hc => ?_⟩
    · exact (congrArg (· ∈ X.space) (hp b hu)).mpr (toSpace (he.homeomorph.symm ⟨_, hu⟩)).2
    · have h1 : toSpace (he.homeomorph.symm ⟨_, hu⟩) = toSpace (he.homeomorph.symm ⟨_, hu'⟩) :=
        Carrier.ext ((hp b hu).symm.trans ((congrArg (Prod.mk _) h).trans (hp b hu')))
      have h2 := eq_of_heq (Sigma.mk.inj
        (LocalModels.eq_of_toSpace_eq (hq hb hu) (hq hb hu') h1)).2
      exact congrArg (fun w => w.1.1) (he.homeomorph.symm.injective h2)
    · obtain ⟨i, q, hqi, hx⟩ := L.exists_toSpace_eq ⟨(overSimplex j b, y), hy⟩
      have h1 : overSimplex i ⟨_, LocalModels.param_mem q⟩ = overSimplex j b :=
        (hbase q).symm.trans (congrArg (fun x => x.1.1) hx)
      obtain ⟨rfl, hb'⟩ := Sigma.mk.inj (overSimplex_injective hqi hb h1)
      obtain rfl := eq_of_heq hb'
      have h2 : (e q, param q) ∈ V.space := (he.homeomorph q).2
      have h3 := (hp ⟨_, LocalModels.param_mem q⟩ h2).trans ((congrArg (fun q => (toSpace q).1)
        (he.homeomorph.symm_apply_apply q)).trans (congrArg Carrier.val hx))
      exact ⟨e q, h2, congrArg Prod.snd h3⟩
    · rw [hp b hu]
      refine (hL.mem_walls_iff _).symm.trans ((LocalModels.toSpace_mem_walls (hq hb hu)).trans
        ((he.mem_wall _).symm.trans ?_))
      exact iff_of_eq (congrArg (fun w => w.1 ∈ V.wall) (he.homeomorph.apply_symm_apply ⟨_, hu⟩))
    · refine (hL.mem_smooth_iff_of_isEmbedded he).trans (forall₂_congr fun v _ => exists_congr
        fun F => exists_congr fun U => and_congr_right fun _ => and_congr_right fun _ =>
          forall₂_congr fun w _ => ?_)
      refine exists_prop.symm.trans (exists_congr fun hu => ?_) |>.symm
      rw [← hp]
      exact ⟨fun h => congrArg (Prod.mk _) h, fun h => congrArg Prod.snd h⟩
  obtain ⟨B, φ, e, he, hφ⟩ := L.exists_bundle hF'
  have hφ' {j} (x : (B.unzip j).space) : φ (toTotal x) = toSpace ((he j).homeomorph.symm x) := by
    rw [← hφ, Homeomorph.apply_symm_apply]
  have hb (z : B.TotalSpace) : base z = (φ z).1.1 := by
    obtain ⟨j, x, rfl⟩ := WalledBundle.exists_toTotal_eq z
    have h1 : param ((he j).homeomorph.symm x) = x.1.2 :=
      congrArg (fun w => w.1.2) ((he j).homeomorph.apply_symm_apply x)
    refine (WalledBundle.base_toTotal x).trans (Eq.trans ?_ ((hbase _).symm.trans
      (congrArg (fun x => x.1.1) (hφ' x)).symm))
    exact congrArg (overSimplex j) (Subtype.ext h1.symm :
      (⟨x.1.2, WalledBundle.mem_overCube x.2⟩ : overCube P j) = _)
  have hw (x : X.Carrier) : x.1 ∈ X.wall ↔ φ.symm x ∈ B.walls := by
    obtain ⟨j, q, hq, rfl⟩ := L.exists_toSpace_eq x
    rw [(φ.symm_apply_eq.2 (hφ j q).symm).trans
      (toTotal_eq_totalPoint (x := (he j).homeomorph q) hq)]
    exact (hL.mem_walls_iff _).symm.trans
      ((LocalModels.toSpace_mem_walls hq).trans ((he j).mem_wall q).symm)
  let f (x : P.Places n) : Place :=
    if h : x ∈ X.space then (toPlaces (φ.symm ⟨x, h⟩)).2 else default
  let g (y : P.Places n) : Place :=
    if h : ∃ z : B.TotalSpace, toPlaces z = y then (φ h.choose).1.2 else default
  have hf (x : X.Carrier) : (x.1.1, f x.1) = toPlaces (φ.symm x) := by
    refine Prod.ext ?_ (dif_pos x.2)
    exact ((hb _).trans (congrArg (fun x => x.1.1) (φ.apply_symm_apply x))).symm
  have hg (z : B.TotalSpace) : ((toPlaces z).1, g (toPlaces z)) = (φ z).1 := by
    have h : ∃ z' : B.TotalSpace, toPlaces z' = toPlaces z := ⟨z, rfl⟩
    refine Prod.ext (hb z) ((dif_pos h).trans ?_)
    rw [WalledBundle.toPlaces_injective h.choose_spec]
  have hf' : X.IsSmoothMap B.smoothSpace f := by
    refine ⟨fun x hx => dif_neg hx, fun x hx => ⟨_, (hf ⟨x, hx⟩).symm⟩, fun x hx =>
      ⟨_, (hw ⟨x, X.wall_subset hx⟩).1 hx, (hf ⟨x, X.wall_subset hx⟩).symm⟩,
      fun j k c hc v hv => ((hL.mem_smooth_iff_of_isEmbedded (he j)).1 hc v hv).imp
        fun F ⟨U, hU, hF, H⟩ => ⟨U, hU, hF, fun w hw => ?_⟩⟩
    obtain ⟨h1, h2⟩ := H w hw
    refine ⟨h1, (congrArg toPlaces (φ.eq_symm_apply.2 (hφ' ⟨_, h1⟩))).trans ((hf _).symm.trans ?_)⟩
    rw [h2]
    rfl
  have hg' : B.smoothSpace.IsSmoothMap X g := by
    refine ⟨fun x hx => dif_neg hx, ?_, ?_, fun j k c hc =>
      (hL.mem_smooth_iff_of_isEmbedded (he j)).2 fun v hv => (hc v hv).imp
        fun F ⟨U, hU, hF, H⟩ => ⟨U, hU, hF, fun w hw => ?_⟩⟩
    · rintro _ ⟨z, rfl⟩
      exact (hg z).symm ▸ (φ z).2
    · rintro _ ⟨z, hz, rfl⟩
      refine (congrArg (· ∈ X.wall) (hg z)).mpr ((hw _).2 ?_)
      rwa [φ.symm_apply_apply]
    · obtain ⟨h1, h2⟩ := H w hw
      refine ⟨h1, (congrArg Carrier.val (hφ' ⟨_, h1⟩)).symm.trans ((hg _).symm.trans ?_)⟩
      rw [h2]
      rfl
  have hgf (x) (hx : x ∈ X.space) : g (x.1, f x) = x.2 := by
    have h1 := hg (φ.symm ⟨x, hx⟩)
    rw [← hf, φ.apply_symm_apply] at h1
    exact congrArg Prod.snd h1
  have hfg : ∀ y ∈ B.smoothSpace.space, f (y.1, g y) = y.2 := by
    rintro _ ⟨z, rfl⟩
    have h1 := hf (φ z)
    rw [← hg, φ.symm_apply_apply] at h1
    exact congrArg Prod.snd h1
  refine ⟨B, WalledBundle.hasConstructibleLinks_of_models fun z => ?_, f, g, hf', hg', hgf, hfg⟩
  obtain ⟨O, hO, H⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hO (φ z).2)
  obtain ⟨hOi, B', hB', O', hO', e'⟩ := H i
  exact ⟨_, hg'.isOpen_preimage hOi, (congrArg (· ∈ O i) (hg z)).mpr hi, B', hB', O', hO',
    (hf'.isIsomorphic_inter hg' hgf hfg (O i)).symm.trans e'⟩

/-- **Every constructible bundle has a resolution.** -/
theorem IsConstructibleBundle.exists_resolution [FiniteDimensional ℝ P.Vec]
    {X : SmoothSpace P n} (h : X.IsConstructibleBundle) :
    ∃ B : WalledBundle P n, B.HasConstructibleLinks ∧ X.IsIsomorphic B.smoothSpace :=
  h.exists_models.exists_resolution h.separated fun j _ _ hV hp =>
    hp.isFibreBundle hV (h.isFibreBundle j)

/-- A separated space that is locally the total space of a resolved bundle is a constructible bundle
if its parts over the strata are fibre bundles. -/
theorem IsLocallyResolved.isConstructibleBundle [FiniteDimensional ℝ P.Vec] {X : SmoothSpace P n}
    (h : X.IsLocallyResolved) (hX : X.IsSeparated)
    (hF : ∀ (j : Fin (n + 1)) (V : WalledFamily (P.prod (cube j))) p, V.IsManifold (overCube P j) →
      X.IsGivenBy j V p → (V.withFrame 0).IsFibreBundle (overStratum P j)) :
    X.IsConstructibleBundle :=
  have ⟨_, hB, h⟩ := h.exists_resolution hX hF
  hB.isConstructibleBundle.of_isIsomorphic h.symm

end SmoothSpace

end HigherFusion

end
