/-
The part above the middle level with the finger is a handlebody with the upper discs.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.AdmissibleRepresents
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Finger
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopBall
import Canon.Lemmas.BorderedFloer.DiagramExistence.TubePush
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.CutGenus
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# The body above the surface

The slabs above the middle level show that the part above it is a handlebody with as many handles
as slabs.  Pushing the finger up along the columns carries the part above the surface of the
diagram onto it, so that part is such a handlebody too, and the middles of the slabs, moved by an
isotopy of the level which fixes the landed disc, are discs bounded by the moved circles.

These are lemmas of `Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.BetaBody`, over fewer
files.

## Main results

* `BorderedFloer.IsUpperSlabs.isConnected_middle`,
  `BorderedFloer.IsMiddleFlow.exists_isOfType_middle`: the middle level is a closed connected
  oriented surface.
* `BorderedFloer.IsMiddleFlow.exists_homeomorph_upperLevel`: the part above it is a handlebody.
* `BorderedFloer.IsMiddleFlow.exists_homeomorph_upperPart`: so is the part above the surface.
* `BorderedFloer.IsMiddleFlow.exists_upperDiscs`: the discs.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open FurtherProofs.ImmersedCurves BorderedFloer

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace BorderedFloer

open _root_.Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ low high c : ℝ} {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier} {n : ℕ}
  {e : Fin n → Sutured.SlabPoint → W.carrier} {b : Fin n → Circle → W.carrier}

/-- The middle level is the closure of what the circles leave of it. -/
theorem IsUpperSlabs.middle_subset_closure (hs : IsUpperSlabs W f high c Θ e b) :
    {q | f q = c} ⊆ closure ({q | f q = c} \ ⋃ i, range (b i)) := by
  intro q hq
  by_cases hm : q ∈ ⋃ i, range (b i)
  swap; · exact subset_closure ⟨hq, hm⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  rw [hs.range_circle i] at hi
  obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hi
  set γ : ℝ → Sutured.SlabPoint := fun u => (x, projIcc (-1) 1 (by norm_num) u)
  have hγ : Continuous (e i ∘ γ) := (hs.slabsInBody.isEmbedding i).continuous.comp
    (continuous_const.prodMk continuous_projIcc)
  have h0 : (e i ∘ γ) 0 = e i (x, t) := by
    simp only [comp_apply, γ]
    rw [projIcc_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
    exact congrArg (e i) (Prod.ext rfl (Subtype.ext ht.symm))
  rw [← h0]
  have hlim : (e i ∘ γ) 0 ∈ closure ((e i ∘ γ) '' Ioo 0 1) :=
    mem_closure_image hγ.continuousAt
      (by rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, zero_le_one⟩)
  refine closure_mono (image_subset_iff.2 fun u hu => ?_) hlim
  refine show _ ∧ _ from ⟨?_, fun hmem => ?_⟩
  · exact (hs.slabsInBody.mem_iff i _).2 hx
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    rw [hs.range_circle j] at hj
    obtain ⟨w, ⟨-, hw⟩, he⟩ := hj
    obtain rfl : i = j := by_contra fun hij =>
      (disjoint_left.1 (hs.slabsInBody.disjoint hij) (mem_range_self _)) ⟨w, he⟩
    have := congrArg (fun z : Sutured.SlabPoint => (z.2 : ℝ))
      ((hs.slabsInBody.isEmbedding i).injective he)
    simp only [γ, hw, projIcc_of_mem _ (show u ∈ Icc (-1 : ℝ) 1 from
      ⟨by linarith [hu.1], hu.2.le⟩)] at this
    exact hu.1.ne this

/-- The middle level is connected. -/
theorem IsUpperSlabs.isConnected_middle (hs : IsUpperSlabs W f high c Θ e b) :
    IsConnected {q | f q = c} :=
  hs.isConnected.subset_closure sdiff_subset hs.middle_subset_closure

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (hs : IsUpperSlabs W f high c Θ e b)

include F hs

/-- The middle level is a closed oriented surface of some genus. -/
theorem exists_isOfType_middle : ∃ g, Surface.IsOfType {q | f q = c} g 0 0 := by
  have hwc : ∀ q ∈ (𝓡∂ 3).interior W.carrier, f q = c →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (v q)) := fun q _ hq =>
    F.height.mfderiv_pos q fun hcr => F.field_middle hq ((F.eq_zero_iff q).2 (.inr hcr))
  obtain ⟨cs, hR, -⟩ := Sutured.exists_levelSurface (o := W.orientation) F.height.contMDiff
    F.height.contMDiff_field hwc
  have hS : {q : W.carrier | q ∈ (𝓡∂ 3).interior W.carrier ∧ f q = c} = {q | f q = c} :=
    Set.ext fun q => ⟨And.right, fun hq => ⟨F.middle_mem_interior hq, hq⟩⟩
  have : CompactSpace {q : W.carrier | q ∈ (𝓡∂ 3).interior W.carrier ∧ f q = c} :=
    isCompact_iff_compactSpace.1 <| hS ▸
      (isClosed_eq F.height.contMDiff.continuous continuous_const).isCompact
  have : ConnectedSpace {q : W.carrier | q ∈ (𝓡∂ 3).interior W.carrier ∧ f q = c} :=
    isConnected_iff_connectedSpace.1 (hS ▸ hs.isConnected_middle)
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType
    {q : W.carrier | q ∈ (𝓡∂ 3).interior W.carrier ∧ f q = c}
  exact ⟨g, hg.of_homeomorph (Homeomorph.setCongr hS)⟩

/-- The part above the middle level is a handlebody with as many handles as slabs. -/
theorem exists_homeomorph_upperLevel :
    ∃ Φ : {q | c ≤ f q} ≃ₜ Manifold3.handlebody n,
      ∀ x : {q | c ≤ f q}, f x = c ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody n) := by
  have hconn : IsConnected ({q | f q = c} \ ⋃ i, middleRim e i) := by
    simpa only [← hs.range_circle] using hs.isConnected
  obtain ⟨g, hg⟩ := F.exists_isOfType_middle hs
  exact (hs.slabsInBody.exists_homeomorph_handlebody_of_isOfType hs.component_ball hconn hg).2

variable {ψ : Z.Surface ≃ₜ M.carrier} (h : IsLanded W f v δ low high c Θ ψ)

omit hs in
include h in
/-- The columns over the finger form a tube up to a height above the middle one. -/
theorem isHeightTube_finger :
    IsHeightTube f (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2)
      (fingerSet ψ (closedBall 0 (5 / 8))) (fingerSet ψ (ball 0 (5 / 8))) c ((c + high) / 2) := by
  have hlt := F.mem.2
  have hd : Icc 0 ((c + high) / 2) ×ˢ fingerSet ψ (closedBall (0 : ℂ) (5 / 8)) ⊆
      columnDomain W f δ low high Θ := fun a ha =>
    h.fingerSet_mem_domain (image_mono (closedBall_subset_closedBall (by norm_num)) ha.2)
      ⟨ha.1.1, ha.1.2.trans_lt (by linarith)⟩
  exact
  { mem := ⟨F.middle_pos, by linarith⟩
    isCompact := isCompact_fingerSet ψ (isCompact_closedBall _ _)
      (closedBall_subset_closedBall (by norm_num))
    subset := image_mono ball_subset_closedBall
    continuousOn := F.continuousOn_column.mono hd
    injOn := F.injOn_column.mono hd
    height := fun a ha => F.f_column (hd ha)
    isOpen := F.isOpen_image_column
      (isOpen_Ioo.prod (isOpen_fingerSet ψ isOpen_ball (ball_subset_ball (by norm_num))))
      fun a ha => ⟨hd ⟨Ioo_subset_Icc_self ha.1, image_mono ball_subset_closedBall ha.2⟩, ha.1.1⟩ }

omit hs [IsEmpty N.carrier] in
/-- The face of the tube is the surface with the marked disc. -/
theorem tubeFace_finger :
    tubeFace f (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2)
        (fingerSet ψ (closedBall 0 (5 / 8))) (fingerSet ψ (ball 0 (5 / 8))) (fingerTop c ψ) c =
      fingerSurface W f δ c Θ ψ ∪ column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) := by
  have hzero : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → fingerTop c ψ (ψ (Z.planePoint z)) = 0 := fun z hz => by
    rw [fingerTop_planePoint c ψ (hz.trans (by norm_num)),
      floorHeight_of_le_half F.middle_pos hz]
  ext q
  constructor
  · rintro (⟨hq, hn⟩ | ⟨⟨a, x⟩, ⟨hx, ha⟩, rfl⟩)
    · refine .inl (.inl ⟨hq, ?_⟩)
      rintro ⟨x, hx, rfl⟩
      exact hn ⟨(c, x), ⟨rfl, hx⟩, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hx
      simp only at ha ⊢
      subst ha
      rcases lt_or_ge ‖z‖ (1 / 2) with hlt | hge
      · refine .inr ⟨_, ⟨z, mem_closedBall_zero_iff.2 hlt.le, rfl⟩, ?_⟩
        simp [hzero z hlt.le]
      · exact .inl (.inr ⟨_, ⟨z, ⟨hz, fun hb => hge.not_gt (mem_ball_zero_iff.1 hb)⟩, rfl⟩, rfl⟩)
  · rintro ((⟨hq, hn⟩ | ⟨x, hx, rfl⟩) | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · refine .inl ⟨hq, ?_⟩
      rintro ⟨⟨a, x⟩, ⟨rfl, hx⟩, rfl⟩
      exact hn ⟨x, hx, rfl⟩
    · exact .inr ⟨(_, x), ⟨image_mono sdiff_subset hx, rfl⟩, rfl⟩
    · exact .inr ⟨(0, _), ⟨⟨z, closedBall_subset_closedBall (by norm_num) hz, rfl⟩,
        (hzero z (mem_closedBall_zero_iff.1 hz)).symm⟩, rfl⟩

omit hs in
include h in
/-- Pushing the finger up carries the part above the surface onto the part above the middle
level, the surface with the marked disc onto the level, fixing the level off the landed disc. -/
theorem exists_homeomorph_push :
    ∃ P : upperPart W f δ c Θ ψ ≃ₜ {q | c ≤ f q},
      (∀ x : upperPart W f δ c Θ ψ, (x : W.carrier) ∈ fingerSurface W f δ c Θ ψ ∪
          column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) ↔ f (P x) = c) ∧
      ∀ x : upperPart W f δ c Θ ψ, f x = c →
        (x : W.carrier) ∉ column W f δ c Θ c '' fingerSet ψ (closedBall 0 (5 / 8)) →
          (P x : W.carrier) = x := by
  have ht := F.isHeightTube_finger h
  obtain ⟨P, hP, hfix⟩ := ht.exists_homeomorph_tubeBody (continuous_fingerTop c ψ).continuousOn
    (fun x _ => fingerTop_mem F.middle_pos ψ x)
    (fun x hx hxB => by
      obtain ⟨z, hz, rfl⟩ := hx
      rw [fingerTop_planePoint c ψ ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)),
        floorHeight_of_le F.middle_pos.le
          (not_lt.1 fun hlt => hxB ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩)])
    F.height.contMDiff.continuous
  refine ⟨P, fun x => ?_, fun x hx hn => hfix x ?_⟩
  · rw [← F.tubeFace_finger]
    exact hP x
  · rintro ⟨a, ha, he⟩
    have ha1 : a.1 = c := (ht.height a ha).symm.trans ((congrArg f he).trans hx)
    exact hn ⟨a.2, ha.2, (congrArg (fun t => column W f δ c Θ t a.2) ha1).symm.trans he⟩

include h in
/-- **The part above the surface is a handlebody**, the surface with the marked disc going to
the frontier. -/
theorem exists_homeomorph_upperPart :
    ∃ Φ : upperPart W f δ c Θ ψ ≃ₜ Manifold3.handlebody n,
      ∀ x : upperPart W f δ c Θ ψ, (x : W.carrier) ∈ fingerSurface W f δ c Θ ψ ∪
          column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) ↔
        (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody n) := by
  obtain ⟨P, hP, -⟩ := F.exists_homeomorph_push h
  obtain ⟨Φ, hΦ⟩ := F.exists_homeomorph_upperLevel hs
  exact ⟨P.trans Φ, fun x => (hP x).trans (hΦ (P x))⟩

include h in
/-- **The discs above the surface.**  After an isotopy of the middle level which fixes the landed
disc the upper circles bound discs in the part above the surface. -/
theorem exists_upperDiscs (G : unitInterval → {q | f q = c} ≃ₜ {q | f q = c})
    (hG : Continuous fun p : unitInterval × {q | f q = c} => G p.1 p.2) (hG0 : ∀ x, G 0 x = x)
    (hGfix : ∀ t (x : {q | f q = c}),
      (x : W.carrier) ∈ column W f δ c Θ c '' fingerSet ψ (closedBall 0 (5 / 8)) → G t x = x)
    (j : Fin n) :
    ∃ D : closedBall (0 : ℂ) 1 → W.carrier, Topology.IsEmbedding D ∧
      range D ⊆ upperPart W f δ c Θ ψ ∧
      (∀ z, D z ∈ fingerSurface W f δ c Θ ψ ∪
        column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) ↔ ‖(z : ℂ)‖ = 1) ∧
      D '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' (G 1 '' (Subtype.val ⁻¹' range (b j))) := by
  set T := {q | c ≤ f q}
  set S : Set T := {x | f x = c}
  obtain ⟨P, hP, hPfix⟩ := F.exists_homeomorph_push h
  obtain ⟨Φ, hΦ⟩ := F.exists_homeomorph_upperLevel hs
  let ι : S ≃ₜ {q | f q = c} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun q => ⟨⟨q.1, ge_of_eq q.2⟩, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨Ψ, hΨ, hΨS⟩ := exists_homeomorph_extend_handlebody Φ (S := S) (fun x => hΦ x)
    (fun t => ι.trans ((G t).trans ι.symm))
    (ι.symm.continuous.comp (hG.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd))))
    (fun x => by simp [hG0])
  have hhom : ∀ z : closedBall (0 : ℂ) 1,
      Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ closedBall (0 : E2) 1 := fun z => by
    exact mem_closedBall_zero_iff.2
      ((LinearIsometryEquiv.norm_map _ _).trans_le (mem_closedBall_zero_iff.1 z.2))
  let d : closedBall (0 : ℂ) 1 → T := fun z =>
    ⟨e j (⟨_, hhom z⟩, ⟨0, by norm_num⟩), hs.slabsInBody.range_subset j (mem_range_self _)⟩
  have hd : Continuous d := ((hs.slabsInBody.isEmbedding j).continuous.comp
    ((((Complex.orthonormalBasisOneI.repr.continuous).comp continuous_subtype_val).subtype_mk
      hhom).prodMk continuous_const)).subtype_mk _
  have hdi : Injective d := fun z z' hzz => by
    have h1 := congrArg Prod.fst
      ((hs.slabsInBody.isEmbedding j).injective (congrArg Subtype.val hzz))
    exact Subtype.ext (Complex.orthonormalBasisOneI.repr.injective (congrArg Subtype.val h1 :))
  have hdS : ∀ z, d z ∈ S ↔ ‖(z : ℂ)‖ = 1 := fun z =>
    (hs.slabsInBody.mem_iff j _).trans (by simp)
  have hrim : ∀ q : W.carrier, q ∈ range (b j) ↔ ∃ z : closedBall (0 : ℂ) 1,
      ‖(z : ℂ)‖ = 1 ∧ (d z : W.carrier) = q := by
    intro q
    rw [hs.range_circle j]
    constructor
    · rintro ⟨⟨⟨x, hx⟩, t⟩, ⟨hxn, ht⟩, rfl⟩
      refine ⟨⟨Complex.orthonormalBasisOneI.repr.symm x, mem_closedBall_zero_iff.2
        ((LinearIsometryEquiv.norm_map _ _).trans_le (mem_closedBall_zero_iff.1 hx))⟩,
        (LinearIsometryEquiv.norm_map _ _).trans hxn, ?_⟩
      exact congrArg (e j) (Prod.ext
        (Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply x)) (Subtype.ext ht.symm))
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨by simpa using hz, rfl⟩, rfl⟩
  have hoff : ∀ x : {q | f q = c}, (x : W.carrier) ∈ range (b j) →
      (G 1 x : W.carrier) ∉ column W f δ c Θ c '' fingerSet ψ (closedBall 0 (5 / 8)) := by
    intro x hxb hmem
    have hx : G 1 x = x := (G 1).injective (hGfix 1 (G 1 x) hmem)
    obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hx ▸ hmem
    obtain ⟨-, p, hp, hph, hlim⟩ := hs.iUnion_range_circle.subset (mem_iUnion.2 ⟨j, hxb⟩)
    exact h.disc_high z ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)) p hp hph
      (hzx.symm ▸ hlim)
  let D : closedBall (0 : ℂ) 1 → W.carrier := fun z => P.symm (Ψ (d z))
  have hDS : ∀ z, D z ∈ fingerSurface W f δ c Θ ψ ∪
      column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    rw [hP, P.apply_symm_apply, ← hdS z]
    exact hΨS (d z)
  have hDrim : ∀ (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1),
      D z = G 1 ⟨d z, (hdS z).2 hz⟩ := fun z hz => by
    set x : {q | f q = c} := ⟨d z, (hdS z).2 hz⟩
    set y : upperPart W f δ c Θ ψ := ⟨(G 1 x : W.carrier), .inl (ge_of_eq (G 1 x).2)⟩
    have hy : (Ψ (d z) : W.carrier) = y := by
      rw [show d z = ((⟨d z, (hdS z).2 hz⟩ : S) : T) from rfl, hΨ]
      rfl
    have hfix := hPfix y (G 1 x).2 (hoff x ((hrim _).2 ⟨z, hz, rfl⟩))
    have : Ψ (d z) = P y := Subtype.ext (hy.trans hfix.symm)
    simp only [D, this, P.symm_apply_apply]
    rfl
  refine ⟨D, ?_, range_subset_iff.2 fun z => (P.symm (Ψ (d z))).2, hDS, ?_⟩
  · exact ((continuous_subtype_val.comp (P.symm.continuous.comp (Ψ.continuous.comp hd)))
      |>.isClosedEmbedding (Subtype.val_injective.comp
        (P.symm.injective.comp (Ψ.injective.comp hdi)))).isEmbedding
  · ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨_, (hrim _).2 ⟨z, hz, rfl⟩, rfl⟩, (hDrim z hz).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨z, hz, hzx⟩ := (hrim _).1 hx
      exact ⟨z, hz, (hDrim z hz).trans
        (congrArg (fun w => (G 1 w : W.carrier)) (Subtype.ext hzx))⟩

end IsMiddleFlow

end BorderedFloer

end FurtherProofs.ImmersedCurves
