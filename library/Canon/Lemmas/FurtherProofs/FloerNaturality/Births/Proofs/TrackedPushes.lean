/-
Isotopies off finitely many points along which a point runs through a loop that dies.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.DehnLickorish.CrossingStep
import Canon.Bridge.Proofs.Surface.DehnLickorish.Pushing
import Canon.Lemmas.FloerAnalysis.ISO.PathDrag
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BandLoops

/-!
# Pushing a point along loops that die

Let a handlebody be given by a system of circles on a closed surface. An isotopy that rests at
finitely many points and moves a further point along a loop that dies ends in a map that is
isotopic, all these points at rest, to a product of pushes of the point round circles that bound.

## Main results

* `FurtherProofs.FloerNaturality.isotopicThrough_of_off`: isotopies off finitely many points of a
  compact space extend over the points;
* `FurtherProofs.FloerNaturality.Body.IsOfSystem.exists_isotopicThrough`: the pushes.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Canon FundamentalGroup
open scoped Manifold ContDiff unitInterval
open Homeomorph (fixing IsotopicThrough)
open Surface.DehnLickorish (pushes continuous_symm_family)

namespace FurtherProofs.FloerNaturality

/-! ### Isotopies off finitely many points -/

section Extension

variable {X : Type*} [TopologicalSpace X] [T2Space X] {U : Opens X}

variable (U) in
/-- A map that fixes the points off an open set, as a map of the set. -/
def onOpens : ↥(fixing (U : Set X)ᶜ) →* (U ≃ₜ U) where
  toFun f := (f : X ≃ₜ X).subtype fun y => by
    refine not_iff_not.1 ⟨fun hy => ?_, fun hy h => hy ?_⟩
    · rwa [f.2 y hy]
    · rwa [← (f : X ≃ₜ X).injective (f.2 _ hy)] at h
  map_one' := Homeomorph.ext fun _ => rfl
  map_mul' _ _ := Homeomorph.ext fun _ => rfl

/-- A map of an open set, extended by the identity. -/
def extendOpens (f : U → U) : X → X := extend Subtype.val (Subtype.val ∘ f) id

omit [T2Space X] in
/-- The extension on the set. -/
theorem extendOpens_coe (f : U → U) (y : U) : extendOpens f y = f y :=
  Subtype.val_injective.extend_apply _ _ y

omit [T2Space X] in
/-- The extension off the set. -/
theorem extendOpens_of_notMem (f : U → U) {y : X} (hy : y ∉ U) : extendOpens f y = y :=
  extend_apply' _ _ _ fun ⟨z, hz⟩ => hy (hz ▸ z.2)

variable [CompactSpace X] [LocallyConnectedSpace X]

/-- An isotopy from the identity, off finitely many points, extends over the points. -/
theorem continuous_extendOpens (hU : (U : Set X)ᶜ.Finite) {K : I → U ≃ₜ U}
    (hK : Continuous fun p : I × U => K p.1 p.2) (h0 : K 0 = 1) :
    Continuous fun p : I × X => extendOpens (K p.1) p.2 := by
  have := U.isOpen.locallyConnectedSpace
  have := U.isOpen.locallyCompactSpace
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t₀, y⟩
  by_cases hy : y ∈ U
  · refine ((Topology.IsOpenEmbedding.id.prodMap U.isOpen.isOpenEmbedding_subtypeVal
      ).continuousAt_iff (x := (t₀, (⟨y, hy⟩ : U)))).1 ?_
    refine Continuous.continuousAt ?_
    simp only [comp_def, Prod.map, id_eq, extendOpens_coe]
    exact continuous_subtype_val.comp hK
  intro O hO
  replace hO : O ∈ 𝓝 y := by simpa [extendOpens_of_notMem _ hy] using hO
  change (fun p : I × X => extendOpens (K p.1) p.2) ⁻¹' O ∈ 𝓝 (t₀, y)
  -- a closed neighbourhood of the point whose frontier is in the open set
  obtain ⟨N, hN, hNc, hNO⟩ := exists_mem_nhds_isClosed_subset (inter_mem hO
    ((hU.subset (sdiff_subset (t := {y}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  have hfr : frontier N ⊆ U := fun z hz => by
    rw [hNc.frontier_eq] at hz
    by_contra h
    exact (hNO hz.1).2 ⟨h, fun e => hz.2 (e ▸ mem_interior_iff_mem_nhds.2 hN)⟩
  let Z : Set U := (fun p : I × U => (K p.1).symm p.2) '' (univ ×ˢ (Subtype.val ⁻¹' frontier N))
  have hZ : IsCompact (Subtype.val '' Z : Set X) := by
    refine ((isCompact_univ.prod ?_).image
      (continuous_symm_family hK)).image continuous_subtype_val
    refine Subtype.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hfr hz⟩, rfl⟩]
    exact isClosed_frontier.isCompact
  refine mem_of_superset (prod_mem_nhds univ_mem (inter_mem (interior_mem_nhds.2 hN)
    (hZ.isClosed.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => hy (hz ▸ z.2)))) ?_
  rintro ⟨t, x⟩ ⟨-, hxN, hxZ⟩
  change extendOpens (K t) x ∈ O
  by_cases hx : x ∈ U
  · -- the track of the point does not meet the frontier
    have hfx : ∀ s, (K s ⟨x, hx⟩ : X) ∉ frontier N := fun s hs =>
      hxZ ⟨⟨x, hx⟩, ⟨(s, K s ⟨x, hx⟩), ⟨trivial, hs⟩, (K s).symm_apply_apply _⟩, rfl⟩
    have hc : Continuous fun s => (K s ⟨x, hx⟩ : X) :=
      continuous_subtype_val.comp (hK.comp (continuous_id.prodMk continuous_const))
    have hall : {s | (K s ⟨x, hx⟩ : X) ∈ interior N} = univ := by
      refine IsClopen.eq_univ ⟨?_, isOpen_interior.preimage hc⟩ ⟨0, by
        show (K 0 ⟨x, hx⟩ : X) ∈ interior N
        rw [h0]
        exact hxN⟩
      rw [show {s | (K s ⟨x, hx⟩ : X) ∈ interior N} = {s | (K s ⟨x, hx⟩ : X) ∈ N} from
        Set.ext fun s => ⟨fun h => interior_subset (s := N) h, fun h => by
          by_contra h'
          exact hfx s (hNc.frontier_eq ▸ ⟨h, h'⟩)⟩]
      exact hNc.preimage hc
    rw [show x = ((⟨x, hx⟩ : U) : X) from rfl, extendOpens_coe]
    exact (hNO (interior_subset (hall.symm ▸ mem_univ t : t ∈ {s | (K s ⟨x, hx⟩ : X) ∈ _}))).1
  · rw [extendOpens_of_notMem _ hx]
    exact (hNO (interior_subset hxN)).1

/-- An isotopy from the identity off finitely many points, by maps of the whole space. -/
def extendIsotopy (hU : (U : Set X)ᶜ.Finite) {K : I → U ≃ₜ U}
    (hK : Continuous fun p : I × U => K p.1 p.2) (h0 : K 0 = 1) (t : I) : X ≃ₜ X where
  toFun := extendOpens (K t)
  invFun := extendOpens (K t).symm
  left_inv y := by
    by_cases hy : y ∈ U
    · lift y to U using hy
      rw [extendOpens_coe, extendOpens_coe, (K t).symm_apply_apply]
    · rw [extendOpens_of_notMem _ hy, extendOpens_of_notMem _ hy]
  right_inv y := by
    by_cases hy : y ∈ U
    · lift y to U using hy
      rw [extendOpens_coe, extendOpens_coe, (K t).apply_symm_apply]
    · rw [extendOpens_of_notMem _ hy, extendOpens_of_notMem _ hy]
  continuous_toFun := (continuous_extendOpens hU hK h0).comp
    (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    have := U.isOpen.locallyConnectedSpace
    have := U.isOpen.locallyCompactSpace
    exact (continuous_extendOpens (K := fun t => (K t)⁻¹) hU
      (continuous_symm_family hK) (by simp [h0])).comp
        ((continuous_const (y := t)).prodMk continuous_id)

/-- **Isotopies off finitely many points extend over the points.** -/
theorem isotopicThrough_of_off (hU : (U : Set X)ᶜ.Finite) {y : U} {f g : ↥(fixing (U : Set X)ᶜ)}
    (h : IsotopicThrough (fixing ({y} : Set U)) (onOpens U f) (onOpens U g)) :
    IsotopicThrough (fixing (insert (y : X) (U : Set X)ᶜ)) f g := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose L hL hLK using hK
  have hc : Continuous fun q : I × U => L q.1 q.2 := by
    simpa only [hLK] using K.continuous
  have h0 : L 0 = onOpens U f := Homeomorph.ext fun z => (hLK 0 z).trans (hK0 z)
  have h1 : L 1 = onOpens U g := Homeomorph.ext fun z => (hLK 1 z).trans (hK1 z)
  -- the isotopy from the identity
  set M : I → U ≃ₜ U := fun t => (onOpens U f)⁻¹ * L t
  have hM : Continuous fun q : I × U => M q.1 q.2 := (onOpens U f).symm.continuous.comp hc
  have hM0 : M 0 = 1 := by simp [M, h0]
  let N : I → X ≃ₜ X := fun t => (f : X ≃ₜ X) * extendIsotopy hU hM hM0 t
  have hN : ∀ t (z : U), N t z = L t z := fun t z => by
    show (f : X ≃ₜ X) (extendOpens (M t) z) = _
    rw [extendOpens_coe]
    exact congrArg Subtype.val ((onOpens U f).apply_symm_apply (L t z))
  have hN' : ∀ t, ∀ z ∉ U, N t z = z := fun t z hz => by
    show (f : X ≃ₜ X) (extendOpens (M t) z) = _
    rw [extendOpens_of_notMem _ hz]
    exact f.2 z hz
  have hend : ∀ t (k : ↥(fixing (U : Set X)ᶜ)), L t = onOpens U k → N t = k := fun t k hk =>
    Homeomorph.ext fun z => by
      by_cases hz : z ∈ U
      · rw [show z = ((⟨z, hz⟩ : U) : X) from rfl, hN, hk]
        rfl
      · rw [hN' t z hz]
        exact (k.2 z hz).symm
  have key := Homeomorph.isotopicThrough_of_family (G := fixing (insert (y : X) (U : Set X)ᶜ))
    (F := N) ((f : X ≃ₜ X).continuous.comp (continuous_extendOpens hU hM hM0)) fun t z hz => ?_
  · rwa [hend 0 f h0, hend 1 g h1] at key
  · rcases hz with rfl | hz
    · exact (hN t y).trans (congrArg Subtype.val (hL t y rfl))
    · exact hN' t z hz

end Extension

/-! ### Bands through a point -/

/-- What the core of a band represents is the class of the core of a band through the point. -/
theorem exists_band_through {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {b : ℝ × ℝ → M}
    (hb : IsAnnularBand (𝓡 2) b) {q : M} {g : FundamentalGroup M q}
    (hg : LoopRepresents (fun t => b (t, 0)) g) :
    ∃ b' : ℝ × ℝ → M, IsAnnularBand (𝓡 2) b' ∧
      LoopRepresents (fun t => b' (t, 0)) g ∧
        ∃ l : Path q q, (∀ t, l t = b' (t, 0)) ∧ fromPath (.mk l) = g := by
  obtain ⟨l, p, hl, hlg⟩ := id hg
  obtain ⟨D⟩ : Nonempty (FloerAnalysis.Isotopy.Drag (𝓡 2) univ p.symm) :=
    FloerAnalysis.Isotopy.exists_drag isOpen_univ _ fun _ => trivial
  let H : (ContinuousMap.id M).Homotopy ⟨D.map 1, (D.map 1).continuous⟩ :=
    { toFun := fun z => D.map z.1 z.2
      continuous_toFun := D.contMDiff_map.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun z => by simpa using D.map_zero z
      map_one_left := fun z => by simp }
  let l' : Path q q := (l.map (D.map 1).continuous).cast D.map_one.symm D.map_one.symm
  have h1 : (l.trans D.track).Homotopic (D.track.trans l') := by
    refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_)
      (Path.Homotopic.map_trans_evalAt H l)
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      exacts [rfl, D.track_eq _]
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      exacts [D.track_eq _, rfl]
  refine ⟨D.map 1 ∘ b, hb.comp_diffeomorphism (φ := (D.map 1).toHomeomorph)
    ⟨(D.map 1).contMDiff, (D.map 1).symm.contMDiff⟩, ?_, l', fun t => congrArg (D.map 1) (hl t),
      (congrArg fromPath (Path.Homotopic.Quotient.eq.2 ?_)).trans hlg.symm⟩
  · refine LoopRepresents.of_homotopy (H := ⟨fun z : ℝ × ℝ => D.map z.1 (b (z.2, 0)),
      D.contMDiff_map.continuous.comp (continuous_fst.prodMk (hb.contMDiff.continuous.comp
        (continuous_snd.prodMk continuous_const)))⟩)
        (fun s t => congrArg (D.map s) (hb.periodic t 0)) ?_
    simpa [D.map_zero] using hg
  have h2 : (p.trans D.track).Homotopic (Path.refl q) :=
    ((Path.Homotopic.refl p).hcomp D.homotopic).trans ⟨(Path.Homotopy.reflTransSymm p).symm⟩
  exact (Path.Homotopic.refl_trans l').symm.trans ((h2.symm.hcomp (.refl l')).trans
    ((Path.Homotopic.trans_assoc _ _ _).trans (((Path.Homotopic.refl p).hcomp h1.symm).trans
      ((Path.Homotopic.trans_assoc _ _ _).symm.trans ((Path.Homotopic.refl _).hcomp D.homotopic)))))

/-! ### Pushes -/

/-- Paths of an open set are homotopic there when some homotopy of them stays there. -/
theorem homotopic_of_mem {X : Type*} [TopologicalSpace X] {U : Opens X} {x y : U} {p p' : Path x y}
    {τ τ' : Path (x : X) y} (H : τ.Homotopy τ') (hH : ∀ z, H z ∈ U) (hp : ∀ t, (p t : X) = τ t)
    (hp' : ∀ t, (p' t : X) = τ' t) : p.Homotopic p' :=
  ⟨{ toFun := fun z => ⟨H z, hH z⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun t => Subtype.ext ((H.apply_zero t).trans (hp t).symm)
     map_one_left := fun t => Subtype.ext ((H.apply_one t).trans (hp' t).symm)
     prop' := fun t x hx => Subtype.ext ((H.eq_fst t hx).trans (hp x).symm) }⟩

variable {F : BasedSurface} {U : Opens F}

/-- An isotopy off the points is an isotopy of the open set. -/
theorem continuous_onOpens {L : I → F ≃ₜ F} (hL : Continuous fun p : I × F => L p.1 p.2)
    (hLU : ∀ t, L t ∈ fixing (U : Set F)ᶜ) :
    Continuous fun p : I × U => onOpens U ⟨L p.1, hLU p.1⟩ p.2 :=
  (hL.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The identity is the identity on the open set. -/
theorem onOpens_eq_one {f : F ≃ₜ F} (hf : f ∈ fixing (U : Set F)ᶜ) (h : f = 1) :
    onOpens U ⟨f, hf⟩ = 1 :=
  Homeomorph.ext fun z => Subtype.ext (congrArg (fun g : F ≃ₜ F => g z) h)

/-- Isotopies off finitely many points that move a further point along homotopic loops end in maps
that are isotopic, all the points at rest. -/
theorem isotopicThrough_of_homotopic_tracks (hU : (U : Set F)ᶜ.Finite) {q : U} {L : I → F ≃ₜ F}
    (hL : Continuous fun p : I × F => L p.1 p.2) (hLU : ∀ t, L t ∈ fixing (U : Set F)ᶜ)
    (hL0 : L 0 = 1) {G : I → U ≃ₜ U} (hG : Continuous fun p : I × U => G p.1 p.2) (hG0 : G 0 = 1)
    {g : ↥(fixing (U : Set F)ᶜ)} (hg : onOpens U g = G 1) {τ τ' : Path q q}
    (hτ : ∀ t, (τ t : F) = L t q) (hτ' : ∀ t, τ' t = G t q) (h : τ.Homotopic τ') :
    IsotopicThrough (fixing (insert (q : F) (U : Set F)ᶜ)) (L 1) g := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  refine isotopicThrough_of_off hU (f := ⟨L 1, hLU 1⟩) (g := g) ?_
  have := Surface.isotopicThrough_fixing_of_homotopic_tracks
    (o := (Manifold.Orientation.ofOther F.surface.orientation).restrictOpens U) (G := ⊤) le_top
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint)
    BoundarylessManifold.isInteriorPoint (F := fun t => onOpens U ⟨L t, hLU t⟩) (x := q)
    (F' := G) (continuous_onOpens hL hLU) (fun _ => trivial) (onOpens_eq_one _ hL0) hG
    (fun _ => trivial) hG0 (fun t => Subtype.ext (hτ t)) hτ' h
  rwa [top_inf_eq, ← hg] at this

variable {X : Body F} {n : ℕ} {s : Fin n → SimpleClosedCurve (𝓡 2) F}

open BasedSurface

/-- **Pushing a point along a loop that dies.** An isotopy off finitely many points that moves a
further point along a loop that dies ends in a map that is isotopic, all the points at rest, to a
member of every group that contains one push of the point round each circle that bounds. -/
theorem Body.IsOfSystem.exists_isotopicThrough (hX : X.IsOfSystem s) (hU : (U : Set F)ᶜ.Finite)
    {q : U} {Γ : Subgroup (F ≃ₜ F)}
    (hpush : ∀ (d : SimpleClosedCurve (𝓡 2) F) (γ : Path (q : F) q), (∀ t, γ t = d t) →
      X.Bounds d → d.range ⊆ U → ∃ (G : I → F ≃ₜ F) (τ : Path (q : F) q) (H : τ.Homotopy γ),
        (Continuous fun p : I × F => G p.1 p.2) ∧ (∀ t, G t ∈ fixing (U : Set F)ᶜ) ∧ G 0 = 1 ∧
          G 1 ∈ Γ ∧ (∀ t, τ t = G t q) ∧ ∀ z, H z ∈ U)
    {L : I → F ≃ₜ F} (hL : Continuous fun p : I × F => L p.1 p.2)
    (hLU : ∀ t, L t ∈ fixing (U : Set F)ᶜ) (hL0 : L 0 = 1) {τ : Path (q : F) q}
    (hτ : ∀ t, τ t = L t q) (v : Path F.point q)
    (hv : fromPath (.mk ((v.trans τ).trans v.symm)) ∈ X) :
    ∃ h ∈ Γ, IsotopicThrough (fixing (insert (q : F) (U : Set F)ᶜ)) (L 1) h := by
  let i : C(U, F) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the maps of the open set that come from the group
  let Γ' : Subgroup (U ≃ₜ U) := (Γ.subgroupOf (fixing (U : Set F)ᶜ)).map (onOpens U)
  have hτU : ∀ t, τ t ∈ U := fun t => by
    rw [hτ]
    exact (onOpens U ⟨L t, hLU t⟩ q).2
  let τ' : Path q q := ⟨⟨fun t => ⟨τ t, hτU t⟩, by fun_prop⟩, Subtype.ext τ.source,
    Subtype.ext τ.target⟩
  have hmem : fromPath (.mk τ') ∈ pushes Γ' q := by
    refine hX.mem_of_bands hU (fun b d hb hd hXd g hg => ?_) v.symm ?_
    · obtain ⟨b', hb', hg', l, hl, rfl⟩ := exists_band_through hb hg
      have hbF : IsAnnularBand (𝓡 2) (i ∘ b') := hb'.comp_of_injective contMDiff_subtype_val
        Subtype.val_injective fun x =>
          ((show IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → F) x from
            U.isLocalDiffeomorph_val x).mfderivToContinuousLinearEquiv (by simp)).bijective
      have hXF : X.Bounds (hbF.parallel 0) := by
        refine Body.bounds_iff.2 ⟨_, ?_, (hg'.mapOfEq i rfl).mulEquivOfPath v.symm⟩
        refine hXd.mem hX.2.2.2.1 ?_
        rw [← show i ∘ (fun t => b (t, 0)) = d.toFun from funext hd]
        exact (hg.mapOfEq i rfl).mulEquivOfPath v.symm
      obtain ⟨G, ρ, H, hG, hGU, hG0, hG1, hρ, hH⟩ := hpush (hbF.parallel 0) (l.map i.continuous)
        (fun t => congrArg i (hl t)) hXF (by
          rintro _ ⟨t, rfl⟩
          exact (b' (t, 0)).2)
      have hρU : ∀ t, ρ t ∈ U := fun t => (H.apply_zero t : H (0, t) = ρ t) ▸ hH _
      refine ⟨fun t => onOpens U ⟨G t, hGU t⟩, continuous_onOpens hG hGU, onOpens_eq_one _ hG0,
        Subgroup.mem_map.2 ⟨⟨G 1, hGU 1⟩, hG1, rfl⟩,
        ⟨⟨fun t => ⟨ρ t, hρU t⟩, by fun_prop⟩, Subtype.ext ρ.source, Subtype.ext ρ.target⟩,
        fun t => Subtype.ext (hρ t), congrArg fromPath (Path.Homotopic.Quotient.eq.2
          (homotopic_of_mem H hH (fun _ => rfl) fun _ => rfl))⟩
    · refine (congrArg (· ∈ X) (congrArg fromPath (Path.Homotopic.Quotient.eq.2 ?_))).mp hv
      rw [Path.symm_symm]
      exact Path.Homotopic.trans_assoc v τ v.symm
  obtain ⟨F', hF', hF0', hF1', τ'', hτ'', hττ⟩ := hmem
  obtain ⟨h, hh, hhF⟩ := Subgroup.mem_map.1 hF1'
  exact ⟨h, hh, isotopicThrough_of_homotopic_tracks hU hL hLU hL0 hF' hF0' hhF (τ := τ') hτ hτ''
    (FundamentalGroup.fromPath_mk_eq_iff.1 hττ).symm⟩

end FurtherProofs.FloerNaturality

end
