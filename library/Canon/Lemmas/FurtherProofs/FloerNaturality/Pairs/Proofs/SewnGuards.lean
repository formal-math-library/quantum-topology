/-
Guarded families of circles on a surface that is sewn to a torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnCuts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.TorusGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSettings

/-!
# Guards on a sewn surface

Families of circles off a disc are guarded on the surface with a torus in the place of the disc,
with one more circle each on the torus, if they are guarded and the circles of the torus are.

## Main results

* `FurtherProofs.FloerNaturality.IsGuarded.sewn`: for families of cuts.
* `FurtherProofs.FloerNaturality.AreGuarded.addCircle`: for families of circles.
-/

open Set Function Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

section Guard

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [PreconnectedSpace X] {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)
  {n d : ℕ} {F : Fin n → CutFamily X (Fin d)} (hF : ∀ a, Disjoint (c.coord 0).source (F a).union)
  {δ : Fin n → Circle → AngleTorus} {G : Fin n → AngleTorus → ℝ}
  (hG : ∀ a, IsCutFunction (range (δ a)) (G a)) (hδc : ∀ a, Continuous (δ a))
  (hδ : ∀ a t, δ a t ∉ (torusCoordinates.coord 0).source)
  {χ : C(X, AddCircle (1 : ℝ)) →+ ℝ} {χ' : C(ModelSurface c, AddCircle (1 : ℝ)) →+ ℝ}

/-- **Guarded families of the sewn surface.** -/
theorem IsGuarded.sewn {w : X} (hw : w ∉ (c.coord 0).source) {P : Prop} {U T : Set (Fin n)}
    (h : IsGuarded F w (sidePairing χ F T) P U (⋃ a, (F a).union)ᶜ) (hχ : IsPairingOver c χ χ')
    (hδG : ∀ (p : Fin n → ℤ) (L : C(AngleTorus, ℝ)),
      (∀ y, (L y : AddCircle (1 : ℝ)) = ((∑ a, p a * G a y : ℝ) : AddCircle (1 : ℝ))) →
      (∀ y ∉ ⋃ a, range (δ a), L torusCenter - ∑ a, p a * G a torusCenter ≤
        L y - ∑ a, p a * G a y) → p = 0) :
    IsGuarded (fun a => sewnCuts hc (F a) (hF a) (hG a) (hδc a) (hδ a)) (oldMap c w)
      (sidePairing χ' (fun a => sewnCuts hc (F a) (hF a) (hG a) (hδc a) (hδ a)) T) P U
      (⋃ a, (sewnCuts hc (F a) (hF a) (hG a) (hδc a) (hδ a)).union)ᶜ := by
  set F' := fun a => sewnCuts hc (F a) (hF a) (hG a) (hδc a) (hδ a)
  intro q hq hU k hk hP hle
  let N₀ : Fin n → Fin d → ℤ := fun a i => q.1 a i.castSucc
  let p : Fin n → ℤ := fun a => q.1 a (Fin.last d)
  let A : X → ℝ := fun x => ∑ a, (F a).combo (N₀ a) x
  let B : AngleTorus → ℝ := fun t => ∑ a, p a * G a t
  have hsum : ∀ y, ∑ a, (F' a).combo (q.1 a) y = A (oldCollapse c y) + B (newCollapse c y) :=
    fun y => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => combo_sewnCuts hc (F a) (hF a) (hG a) (hδc a) (hδ a) _ y
  have hcls : ∀ y, (q.2 y : AddCircle (1 : ℝ)) =
      ((A (oldCollapse c y) + B (newCollapse c y) : ℝ) : AddCircle (1 : ℝ)) := fun y => by
    have h1 := DFunLike.congr_fun (mem_cutLifts.1 hq).1 y
    rwa [realClass_apply, cutClass_apply, hsum] at h1
  have hval : ∀ y, cutValue F' y q = q.2 y - (A (oldCollapse c y) + B (newCollapse c y)) :=
    fun y => congrArg (q.2 y - ·) (hsum y)
  -- the collapses of a point of each piece
  have hfar : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {e : BoundaryCoordinates S 1}
      {x : S}, x ∉ (e.coord 0).source → ∀ r, x ∈ farSet e r := fun hx r hs => absurd hs hx
  have hold : ∀ x ∈ farSet c 1, oldCollapse c (oldMap c x) = squashDisc c x ∧
      newCollapse c (oldMap c x) = torusCenter := fun x hx =>
    ⟨pieceCollapse_map (farSet_subset_oldMap hc hx), newCollapse_oldMap hc hx⟩
  have hnew : ∀ t ∈ farSet torusCoordinates 1, oldCollapse c (newMap c t) = c.point 0 ∧
      newCollapse c (newMap c t) = squashDisc torusCoordinates t := fun t ht =>
    ⟨oldCollapse_newMap hc ht, pieceCollapse_map (farSet_subset_newMap hc ht)⟩
  -- the lifts on the two pieces
  obtain ⟨L, hL, hL₁, hL₂⟩ := exists_lift_of_piece hc (farSet_subset_oldMap hc) (A := A)
    (continuousOn_finsetSum _ fun a _ x hx => ((F a).continuousAt_combo_of_notMem _
      (disjoint_left.1 (hF a) hx)).continuousWithinAt) q.2 (B torusCenter) fun x hx => by
        rw [hcls, (hold x hx).1, (hold x hx).2]
  obtain ⟨M, hM, hM₁, hM₂⟩ := exists_lift_of_piece torusCoordinates_target
    (farSet_subset_newMap hc) (A := B) (continuousOn_finsetSum _ fun a _ =>
      continuousOn_const.mul ((hG a).continuousOn.mono fun t ht => by
        rintro ⟨z, rfl⟩
        exact hδ a z ht)) q.2 (A (c.point 0)) fun t ht => by
        rw [hcls, (hnew t ht).1, (hnew t ht).2, add_comm]
  have hmem : ∀ y, y ∈ ⋃ a, (F' a).union ↔ ∃ a, oldCollapse c y ∈ (F a).union ∨
      newCollapse c y ∈ range (δ a) := fun y => mem_iUnion.trans <| exists_congr fun a =>
    mem_union_sewnCuts hc (F a) (hF a) (hG a) (hδc a) (hδ a)
  have hpt : ∀ a, c.point 0 ∉ (F a).union := fun a => disjoint_left.1 (hF a) (c.point_mem 0)
  have hce : ∀ a, torusCenter ∉ range (δ a) := fun a ⟨z, hz⟩ =>
    hδ a z (hz ▸ torusCoordinates.point_mem 0)
  -- the rim
  have h1t : (1 : ℂ) ∈ (c.coord 0).target := hc ▸ mem_ball_zero_iff.2 (by norm_num)
  have h1t' : (1 : ℂ) ∈ (torusCoordinates.coord 0).target :=
    torusCoordinates_target ▸ mem_ball_zero_iff.2 (by norm_num)
  set x₁ := (c.coord 0).symm 1
  set t₁ := (torusCoordinates.coord 0).symm 1
  have hx₁ : x₁ ∈ (c.coord 0).source := (c.coord 0).map_target h1t
  have ht₁ : t₁ ∈ (torusCoordinates.coord 0).source := (torusCoordinates.coord 0).map_target h1t'
  have hx₁n : ‖c.coord 0 x₁‖ = 1 := by rw [(c.coord 0).right_inv h1t, norm_one]
  have ht₁n : ‖torusCoordinates.coord 0 t₁‖ = 1 := by
    rw [(torusCoordinates.coord 0).right_inv h1t', norm_one]
  have hrim : oldMap c x₁ = newMap c t₁ := by
    rw [oldMap_eq_newMap c (farSet_subset_oldMap hc fun _ => hx₁n.ge) hx₁,
      (c.coord 0).right_inv h1t, inv_one]
  obtain ⟨hx₁o, hx₁c⟩ := hold x₁ fun _ => hx₁n.ge
  rw [squashDisc_of_le hx₁ hx₁n.le] at hx₁o
  have hoff₁ : oldMap c x₁ ∉ ⋃ a, (F' a).union := fun h => by
    obtain ⟨a, h | h⟩ := (hmem _).1 h
    · exact hpt a (hx₁o ▸ h)
    · exact hce a (hx₁c ▸ h)
  -- the values
  have hV : ∀ x ∉ (c.coord 0).source, L x - A x = cutValue F' (oldMap c x) q := fun x hx => by
    rw [hval, hL₁ x hx, (hold x (hfar hx 1)).1, (hold x (hfar hx 1)).2,
      squashDisc_of_ge (hfar hx 2)]
    ring
  have hV₁ : ∀ x ∈ (c.coord 0).source, L x - A x = cutValue F' (oldMap c x₁) q := fun x hx => by
    rw [hval, hL₂ x hx x₁ hx₁ hx₁n, hx₁o, hx₁c]
    ring
  have hW : ∀ t ∉ (torusCoordinates.coord 0).source, M t - B t = cutValue F' (newMap c t) q :=
    fun t ht => by
      rw [hval, hM₁ t ht, (hnew t (hfar ht 1)).1, (hnew t (hfar ht 1)).2,
        squashDisc_of_ge (hfar ht 2)]
      ring
  have hW₁ : ∀ t ∈ (torusCoordinates.coord 0).source, M t - B t = cutValue F' (oldMap c x₁) q :=
    fun t ht => by
      rw [hval, hM₂ t ht t₁ ht₁ ht₁n, hx₁o, hx₁c, hrim]
      show _ - B torusCenter = _
      ring
  -- the old surface
  have hpair : 2 * (k : ℝ) = sidePairing χ F T N₀ := by
    rw [hk]
    show -χ' (cutClass F' (T.indicator q.1)) = -χ (cutClass F (T.indicator N₀))
    rw [← hχ.apply_eq (v := cutClass F (T.indicator N₀)) (v' := cutClass F' (T.indicator q.1) -
      realClass (ContinuousMap.const _ (∑ a, (T.indicator q.1 a (Fin.last d) : ℝ) *
        G a torusCenter))) fun x hx => ?_, map_sub, hχ.apply_realClass, sub_zero]
    have h1 : ∀ a, (fun i : Fin d => T.indicator q.1 a i.castSucc) = T.indicator N₀ a := fun a => by
      by_cases ha : a ∈ T
      · simp only [indicator_of_mem ha, N₀]
      · simp only [indicator_of_notMem ha]
        rfl
    rw [ContinuousMap.sub_apply, cutClass_apply, realClass_apply, cutClass_apply,
      ← AddCircle.coe_sub, ContinuousMap.const_apply, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [combo_sewnCuts, (hold x (hfar hx 1)).1, (hold x (hfar hx 1)).2,
      squashDisc_of_ge (hfar hx 2), h1, add_sub_cancel_right]
  have hN₀ : N₀ = 0 := by
    refine h (N₀, L) (mem_cutLifts.2 ⟨?_, ?_⟩) (fun a ha => funext fun i => congrFun (hU a ha) _) k
      hpair hP fun x hx => ?_
    · ext x
      rw [realClass_apply, cutClass_apply]
      exact hL x
    · exact (hV w hw).trans (mem_cutLifts.1 hq).2
    · by_cases hxs : x ∈ (c.coord 0).source
      · exact (hle _ hoff₁).trans_eq (hV₁ x hxs).symm
      · refine (hle _ fun h' => ?_).trans_eq (hV x hxs).symm
        obtain ⟨a, h' | h'⟩ := (hmem _).1 h'
        · rw [(hold x (hfar hxs 1)).1, squashDisc_of_ge (hfar hxs 2)] at h'
          exact hx (mem_iUnion.2 ⟨a, h'⟩)
        · exact hce a ((hold x (hfar hxs 1)).2 ▸ h')
  have hA : ∀ x, A x = 0 := fun x => Finset.sum_eq_zero fun a _ => by
    rw [hN₀]
    simp
  have hk₀ : (k : ℝ) = 0 := by
    have h1 := hpair
    rw [hN₀, map_zero] at h1
    linarith
  have hL₀ : cutValue F' (oldMap c x₁) q = 0 := by
    have h1 := eq_of_forall_exists_int L.continuous (fun x => by
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 ((hL x).trans (by rw [hA]; rfl))
      exact ⟨m, by simpa using hm.symm⟩) x₁ w
    refine (hV₁ x₁ hx₁).symm.trans (Eq.trans ?_ ((hV w hw).trans (mem_cutLifts.1 hq).2))
    rw [hA, hA, h1]
  -- the torus
  have hp : p = 0 := by
    refine hδG p M hM fun t ht => ?_
    refine ((hW₁ _ (torusCoordinates.point_mem 0)).trans hL₀).trans_le ?_
    by_cases hts : t ∈ (torusCoordinates.coord 0).source
    · exact ((hW₁ t hts).trans hL₀).ge
    · refine (hk₀.ge.trans (hle _ fun h' => ?_)).trans_eq (hW t hts).symm
      obtain ⟨a, h' | h'⟩ := (hmem _).1 h'
      · exact hpt a ((hnew t (hfar hts 1)).1 ▸ h')
      · rw [(hnew t (hfar hts 1)).2, squashDisc_of_ge (hfar hts 2)] at h'
        exact ht (mem_iUnion.2 ⟨a, h'⟩)
  funext a i
  induction i using Fin.lastCases with
  | last => exact congrFun hp a
  | cast i => exact congrFun (congrFun hN₀ a) i

end Guard

variable {E : PointedDiagram} (N : NeckPlace E) {c : BoundaryCoordinates E.Surface 1} {l : ℝ}
  (hc : IsShrunkCoordinate c N.coord l) {n : ℕ} {a : Fin n → CircleFamily E}
  {δ : Fin n → Circle → AngleTorus} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  {χ' : C(ModelSurface c, AddCircle (1 : ℝ)) →+ ℝ} {m : Fin E.k} {f : Flavour} {T T' : Set (Fin n)}

/-- **Guarded families with one more circle each on the torus** are guarded if the circles of the
torus are. -/
theorem AreGuarded.addCircle (h : AreGuarded χ m f a T T') (ha : ∀ i, N.Misses (a i))
    (hχ : IsPairingOver c χ χ') (hδ : AreTorusGuarded δ) (hδc : ∀ i, Continuous (δ i))
    (hδo : ∀ i t, δ i t ∉ (torusCoordinates.coord 0).source) :
    AreGuarded (E := N.model hc) χ' m f (fun i => N.addCircle hc (a i) (δ i)) T T' := by
  obtain ⟨F, hF, hg⟩ := h
  obtain ⟨G, hG, hp⟩ := hδ
  have hsub : ∀ x ∈ (c.coord 0).source, x ∈ (N.coord.coord 0).source := fun x hx =>
    ((hc.mem_source x).1 hx).1
  have hd : ∀ i, Disjoint (c.coord 0).source (F i).union := fun i => by
    rw [hF i]
    refine disjoint_left.2 fun x hx h => ?_
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
    exact ha i j t (hsub _ hx)
  refine ⟨fun i => sewnCuts hc.target (F i) (hd i) (hG i) (hδc i) (hδo i), fun i => ?_,
    hg.sewn hc.target hd hG hδc hδo ?_ hχ hp⟩
  · refine (union_sewnCuts hc.target (F i) (hd i) (hG i) (hδc i) (hδo i)).trans ?_
    rw [hF i]
    exact (iUnion_range_modelCircles E c (a i) (δ i)).symm
  · exact fun hs => disjoint_left.1 N.disjoint (hsub _ hs) (.inr (mem_range_self m))

end FurtherProofs.FloerNaturality

end
