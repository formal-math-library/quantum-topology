/-
Cobordisms carried by moving diffeomorphisms of space, and their unions.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.OfCobordism
import Canon.Lemmas.Lasagna.GlTwo.Natural.Image
import Canon.Lemmas.Lasagna.Pole.Push

/-!
# Carried cobordisms

A motion of space with a time profile carries a link cobordism height by height to another one,
with the orientation.  Carrying keeps unions.

## Main definitions and results

* `Lasagna.GlTwo.sweep`: the map of space-time, with `LevelFamily.isPositiveChart_sweep`.
* `Lasagna.GlTwo.IsCarried`, `exists_carried`: carried cobordisms exist;
* `IsUnionOf.of_common`, `IsCarried.isUnionOf`: unions.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- A shear along space keeps the determinant of four vectors of space-time. -/
theorem frameDet_shear (w : R3) (u v a b : R3 × ℝ) :
    frameDet (u.1 + u.2 • w, u.2) (v.1 + v.2 • w, v.2) (a.1 + a.2 • w, a.2) (b.1 + b.2 • w, b.2) =
      frameDet u v a b := by
  simp only [frameDet, minor, stCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The motion with a time profile, as a map of space-time. -/
def sweep (G : Motion) (r : ℝ → ℝ) (z : R3 × ℝ) : R3 × ℝ := (G.toFun (r z.2, z.1), z.2)

section Sweep

variable {G : Motion} {r : ℝ → ℝ}

theorem fderiv_sweep (hr : ContDiff ℝ ∞ r) {z : R3 × ℝ} (hz : (r z.2, z.1) ∈ G.source)
    (n : R3 × ℝ) : fderiv ℝ (sweep G r) z n =
      (G.spaceDeriv (r z.2, z.1) n.1 + n.2 • (deriv r z.2 • fderiv ℝ G.toFun (r z.2, z.1) (1, 0)),
        n.2) := by
  have h1 : HasFDerivAt (fun z : R3 × ℝ => (r z.2, z.1))
      (((ContinuousLinearMap.toSpanSingleton ℝ (deriv r z.2)).comp
        (ContinuousLinearMap.snd ℝ R3 ℝ)).prod (ContinuousLinearMap.fst ℝ R3 ℝ)) z :=
    ((hr.differentiable (by simp) z.2).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd).prodMk
      hasFDerivAt_fst
  have h2 : HasFDerivAt (sweep G r) _ z :=
    (((G.contDiffOn'.contDiffAt (G.isOpen_source'.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp z h1).prodMk hasFDerivAt_snd
  rw [h2.fderiv]
  refine Prod.ext ?_ rfl
  show fderiv ℝ G.toFun (r z.2, z.1) (n.2 • deriv r z.2, n.1) = _
  rw [smul_eq_mul, show ((n.2 * deriv r z.2, n.1) : ℝ × R3) =
    (0, n.1) + (n.2 * deriv r z.2) • (1, 0) by simp, map_add, map_smul, mul_smul]
  rfl

theorem contDiffOn_sweep (hr : ContDiff ℝ ∞ r) :
    ContDiffOn ℝ ∞ (sweep G r) {z | (r z.2, z.1) ∈ G.source} :=
  (G.contDiffOn'.comp ((hr.comp contDiff_snd).prodMk contDiff_fst).contDiffOn fun _ hz => hz).prodMk
    contDiff_snd.contDiffOn

theorem injOn_sweep : InjOn (sweep G r) {z | (r z.2, z.1) ∈ G.source} := by
  rintro ⟨x, t⟩ hx ⟨y, t'⟩ hy e
  obtain ⟨e1, rfl : t = t'⟩ := Prod.ext_iff.1 e
  exact Prod.ext (G.injOn' (r t) hx hy e1) rfl

/-- The image of an open piece is open in the image. -/
theorem exists_isOpen_sweep (hr : ContDiff ℝ ∞ r) {C O : Set (R3 × ℝ)}
    (hC : C ⊆ {z | (r z.2, z.1) ∈ G.source}) (hO : IsOpen O) :
    ∃ U, IsOpen U ∧ sweep G r '' (C ∩ O) = sweep G r '' C ∩ U := by
  set Ψ : R3 × ℝ → R3 × ℝ := fun z => (G.inv (r z.2, z.1), z.2)
  set N : Set (R3 × ℝ) := {z | (r z.2, z.1) ∈ G.target}
  have hc : Continuous fun z : R3 × ℝ => (r z.2, z.1) :=
    (hr.continuous.comp continuous_snd).prodMk continuous_fst
  have hΨ : ContinuousOn Ψ N :=
    (G.contDiffOn_inv.continuousOn.comp hc.continuousOn fun _ hz => hz).prodMk continuousOn_snd
  have hback : ∀ z ∈ C, Ψ (sweep G r z) = z ∧ sweep G r z ∈ N := fun z hz =>
    ⟨Prod.ext (G.inv_apply (hC hz)) rfl, G.mem_target (hC hz)⟩
  refine ⟨N ∩ Ψ ⁻¹' O, hΨ.isOpen_inter_preimage (G.isOpen_target.preimage hc) hO,
    Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem _ hz.1, (hback z hz.1).2, ?_⟩
    show Ψ _ ∈ O
    rw [(hback z hz.1).1]
    exact hz.2
  · rintro _ ⟨⟨z, hz, rfl⟩, -, hzO⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [← (hback z hz).1]
    exact hzO

end Sweep

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {G : Motion}
  {D : Set ℝ} {hD : IsOpen D}
  {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source}
  {r : ℝ → ℝ} {T : ℝ → Q}

/-- A swept positive frame is positive for the moved family. -/
theorem IsPositiveFrame.sweep (hr : ContDiff ℝ ∞ r) (hT : ContDiff ℝ ∞ T) {z : R3 × ℝ}
    (hzs : (r z.2, z.1) ∈ G.source) (hdet : 0 < spaceDet (G.spaceDeriv (r z.2, z.1)))
    {v w : R3 × ℝ} (h : W.IsPositiveFrame T z v w) :
    (moved W G D hD hA).IsPositiveFrame (fun t => (r t, T t)) (Lasagna.GlTwo.sweep G r z)
      (fderiv ℝ (Lasagna.GlTwo.sweep G r) z v) (fderiv ℝ (Lasagna.GlTwo.sweep G r) z w) := by
  rintro _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨hO, hU⟩ a b ha hb
  have hzU : pathPoint T z ∈ U := by
    simpa [pathPoint, Lasagna.GlTwo.sweep, moveBack, G.inv_apply hzs] using hU
  set f := G.spaceDeriv (r z.2, z.1)
  set p := deriv r z.2 • fderiv ℝ G.toFun (r z.2, z.1) (1, 0) with hp
  obtain ⟨e, hinv⟩ := ((LinearMap.injective_iff_surjective (f := f.toLinearMap)).1
    (G.injective_fderiv' _ hzs)).hasRightInverse
  have he : ∀ x, f (e x) = x := hinv
  let pre : R3 × ℝ → R3 × ℝ := fun n => (e (n.1 - n.2 • p), n.2)
  have hpre : ∀ n, (f (pre n).1 + (pre n).2 • p, (pre n).2) = n := fun n => by
    simp [pre, he]
  have hrule : ∀ n, fderiv ℝ (g ∘ pathPoint T) z (pre n) = fderiv ℝ ((g ∘ moveBack G) ∘
      pathPoint fun t => (r t, T t)) (Lasagna.GlTwo.sweep G r z) n := fun n => by
    rw [fderiv_comp_pathPoint hT hg hzU, fderiv_comp_pathPoint (W := moved W G D hD hA)
      (hr.prodMk hT) ⟨U, g, hg, rfl, rfl⟩ ⟨hO, hU⟩]
    have hder : deriv (fun t => (r t, T t)) z.2 = (deriv r z.2, deriv T z.2) :=
      ((hr.differentiable (by simp) z.2).hasDerivAt.prodMk
        (hT.differentiable (by simp) z.2).hasDerivAt).deriv
    have hg' := fderiv_moved_eqn (G := G) hg (u := r z.2) (y := z.1) (q := T z.2) hzs hzU
      (n.2 * deriv r z.2) (n.2 • deriv T z.2) (pre n).1
    have hw : fderiv ℝ G.toFun (r z.2, z.1) (n.2 * deriv r z.2, (pre n).1) = n.1 := by
      rw [show ((n.2 * deriv r z.2, (pre n).1) : ℝ × R3) =
        (0, (pre n).1) + (n.2 * deriv r z.2) • (1, 0) by simp, map_add, map_smul, mul_smul, ← hp]
      exact congrArg Prod.fst (hpre n)
    simp only [pathPoint, Lasagna.GlTwo.sweep]
    rw [hder, Prod.smul_mk, smul_eq_mul, ← hg', hw]
  have hpos := h U g hg hzU (pre a) (pre b) ((hrule a).trans ha) ((hrule b).trans hb)
  rw [fderiv_sweep hr hzs, fderiv_sweep hr hzs]
  have hm : frameDet (f v.1 + v.2 • p, v.2) (f w.1 + w.2 • p, w.2) a b =
      spaceDet f * frameDet v w (pre a) (pre b) := by
    conv_lhs => rw [← hpre a, ← hpre b]
    exact (frameDet_shear p (f v.1, v.2) (f w.1, w.2) (f (pre a).1, (pre a).2)
      (f (pre b).1, (pre b).2)).trans (frameDet_map f v w (pre a) (pre b))
  rw [hm]
  exact mul_pos hdet hpos

variable {L M L' M' : SpaceLink} {S : Knot.LinkCobordism L.2 M.2}
  {S' : Knot.LinkCobordism L'.2 M'.2}

/-- The levels of a moved path are the swept levels. -/
theorem carrier_sweep (hr : ∀ t, r t ∈ D) (hT : ∀ t, T t ∈ W.dom) (hS : W.IsPathCobordism T S)
    (hS' : (moved W G D hD hA).IsPathCobordism (fun t => (r t, T t)) S') :
    S'.carrier = Lasagna.GlTwo.sweep G r '' S.carrier := by
  rw [hS'.1, hS.1]
  ext ⟨x, t⟩
  refine (mem_moved_iff (hD := hD) (hA := hA) (hr t) (hT t)).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y, t), hy, rfl⟩
  · rintro ⟨⟨y, t'⟩, hy, he⟩
    obtain ⟨rfl, rfl : t' = t⟩ := Prod.ext_iff.1 he
    exact ⟨y, hy, rfl⟩

/-- A piece of a path cobordism is swept to a piece of the moved one. -/
theorem isPositiveChart_sweep (hr : ContDiff ℝ ∞ r) (hrD : ∀ t, r t ∈ D)
    (hT : W.IsTransversal T) (ht : (moved W G D hD hA).IsTransversal fun t => (r t, T t))
    (hS : W.IsPathCobordism T S)
    (hS' : (moved W G D hD hA).IsPathCobordism (fun t => (r t, T t)) S')
    (hdet : ∀ z ∈ S.carrier, 0 < spaceDet (G.spaceDeriv (r z.2, z.1)))
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ} (hφ : Knot.IsPositiveChart S.carrier S.coframe V φ) :
    Knot.IsPositiveChart S'.carrier S'.coframe V (Lasagna.GlTwo.sweep G r ∘ φ) := by
  have hsrc : S.carrier ⊆ {z | (r z.2, z.1) ∈ G.source} := fun z hz =>
    hA _ (hrD _) _ (hT.2.2.1 z.2) _ ((Set.ext_iff.1 hS.1 z).1 hz)
  have hmaps : MapsTo φ V {z | (r z.2, z.1) ∈ G.source} := fun q hq => hsrc (hφ.mapsTo hq)
  refine hS'.isPositiveChart ht hφ.isOpen ((contDiffOn_sweep hr).comp hφ.contDiffOn hmaps)
    (injOn_sweep.comp hφ.injOn hmaps) (fun V' hV' ho => ?_) fun q hq => ?_
  · obtain ⟨O, hO, hOe⟩ := hφ.exists_isOpen_image hV' ho
    obtain ⟨U, hU, hUe⟩ := exists_isOpen_sweep hr hsrc hO
    exact ⟨U, hU, by rw [image_comp, hOe, carrier_sweep hrD hT.2.2.1 hS hS', hUe]⟩
  · have hd : DifferentiableAt ℝ (Lasagna.GlTwo.sweep G r) (φ q) :=
      ((contDiffOn_sweep hr).contDiffAt ((G.isOpen_source'.preimage
        ((hr.continuous.comp continuous_snd).prodMk continuous_fst)).mem_nhds
          (hmaps hq))).differentiableAt (by simp)
    rw [fderiv_comp q hd (hφ.differentiableAt hq)]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    exact (hS.isPositiveFrame hT hφ hq).2.sweep hr hT.1 (hmaps hq) (hdet _ (hφ.mapsTo hq))

end LevelFamily

/-- The cobordism `S'` is `S` carried by `Φ`, orientations included. -/
structure IsCarried (Φ : R3 × ℝ → R3 × ℝ) {L M L' M' : SpaceLink}
    (S : Knot.LinkCobordism L.2 M.2) (S' : Knot.LinkCobordism L'.2 M'.2) : Prop where
  /-- The map is injective on `S`. -/
  injOn : InjOn Φ S.carrier
  /-- The points are the images. -/
  carrier : S'.carrier = Φ '' S.carrier
  /-- Positive pieces go to positive pieces. -/
  chart : ∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ →
    Knot.IsPositiveChart S'.carrier S'.coframe V (Φ ∘ φ)

section

variable {L M K N U U' : SpaceLink}

/-- The surface of a link cobordism is closed. -/
theorem isClosed_cobordism (S : Knot.LinkCobordism L.2 M.2) : IsClosed S.carrier := by
  refine isClosed_of_closure_subset fun z hz => ?_
  set I := Icc (z.2 - 1) (z.2 + 1)
  have hC := (LevelFamily.isCompact_carrier_inter S (isCompact_Icc (a := z.2 - 1) (b := z.2 + 1))).isClosed
  have h : z ∈ closure (S.carrier ∩ Prod.snd ⁻¹' Ioo (z.2 - 1) (z.2 + 1)) :=
    IsOpen.closure_inter (t := Prod.snd ⁻¹' Ioo (z.2 - 1) (z.2 + 1))
      (isOpen_Ioo.preimage continuous_snd) ⟨hz, by simp⟩
  refine (closure_minimal (t := Prod.swap ⁻¹' {p : ℝ × R3 | (p.2, p.1) ∈ S.carrier ∧ p.1 ∈ I})
    (fun w hw => ⟨hw.1, Ioo_subset_Icc_self hw.2⟩) (hC.preimage continuous_swap) h).1

/-- A piece of one part is a positive piece of the union if at every point some piece is. -/
theorem isPositiveChart_of_common {S : Knot.LinkCobordism L.2 M.2}
    {T : Knot.LinkCobordism U.2 U'.2} {C : Set (R3 × ℝ)} (hC : IsClosed C)
    (hcar : T.carrier = S.carrier ∪ C) (hd : Disjoint S.carrier C)
    (hcommon : ∀ p ∈ S.carrier, ∃ W ξ q, Knot.IsPositiveChart S.carrier S.coframe W ξ ∧
      Knot.IsPositiveChart T.carrier T.coframe W ξ ∧ q ∈ W ∧ ξ q = p)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ} (hφ : Knot.IsPositiveChart S.carrier S.coframe V φ) :
    Knot.IsPositiveChart T.carrier T.coframe V φ := by
  refine ⟨hφ.isOpen, hφ.contDiffOn, hφ.injOn, fun V' hV' ho => ?_, fun q hq => ?_⟩
  · obtain ⟨O, hO, hOe⟩ := hφ.exists_isOpen_image hV' ho
    refine ⟨O \ C, hO.sdiff hC, ?_⟩
    rw [hOe, hcar]
    ext z
    exact ⟨fun h => ⟨Or.inl h.1, h.2, disjoint_left.1 hd h.1⟩,
      fun h => ⟨h.1.resolve_right h.2.2, h.2.1⟩⟩
  · obtain ⟨W, ξ, r, hξ, hTξ, hr, hrp⟩ := hcommon _ (hφ.mapsTo hq)
    obtain ⟨a, b, c, d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq hξ hq hr hrp.symm
    have h := hTξ.wedge_pos hr
    rw [hrp] at h
    exact Pole.wedge_pos_of_combination (ContinuousLinearMap.id ℝ (R3 × ℝ)) hdet h1 h2 h

/-- A criterion for unions: at every point of a part some piece is positive for both. -/
theorem IsUnionOf.of_common {S : Knot.LinkCobordism L.2 M.2} {S' : Knot.LinkCobordism K.2 N.2}
    {T : Knot.LinkCobordism U.2 U'.2} (hcar : T.carrier = S.carrier ∪ S'.carrier)
    (hd : Disjoint S.carrier S'.carrier)
    (h₁ : ∀ p ∈ S.carrier, ∃ W ξ q, Knot.IsPositiveChart S.carrier S.coframe W ξ ∧
      Knot.IsPositiveChart T.carrier T.coframe W ξ ∧ q ∈ W ∧ ξ q = p)
    (h₂ : ∀ p ∈ S'.carrier, ∃ W ξ q, Knot.IsPositiveChart S'.carrier S'.coframe W ξ ∧
      Knot.IsPositiveChart T.carrier T.coframe W ξ ∧ q ∈ W ∧ ξ q = p) :
    IsUnionOf T S S' :=
  ⟨hcar, fun _ _ h => isPositiveChart_of_common (isClosed_cobordism S') hcar hd h₁ h,
    fun _ _ h => isPositiveChart_of_common (isClosed_cobordism S) (hcar.trans (union_comm _ _))
      hd.symm h₂ h⟩

theorem exists_common_of_carried {L' M' V' W' : SpaceLink} {Φ : R3 × ℝ → R3 × ℝ}
    {S : Knot.LinkCobordism L.2 M.2} {T : Knot.LinkCobordism U.2 U'.2}
    {Ŝ : Knot.LinkCobordism L'.2 M'.2} {T' : Knot.LinkCobordism V'.2 W'.2}
    (hS : IsCarried Φ S Ŝ) (hT : IsCarried Φ T T')
    (hch : ∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ →
      Knot.IsPositiveChart T.carrier T.coframe V φ) :
    ∀ p ∈ Ŝ.carrier, ∃ W ξ q, Knot.IsPositiveChart Ŝ.carrier Ŝ.coframe W ξ ∧
      Knot.IsPositiveChart T'.carrier T'.coframe W ξ ∧ q ∈ W ∧ ξ q = p := by
  intro p hp
  rw [hS.carrier] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨W, ξ, hξ, q, hq, hqx⟩ := S.exists_chart' x hx
  exact ⟨W, Φ ∘ ξ, q, hS.chart W ξ hξ, hT.chart W ξ (hch W ξ hξ), hq, congrArg Φ hqx⟩

/-- **Carrying keeps unions.** -/
theorem IsCarried.isUnionOf {L' M' K' N' V' W' : SpaceLink} {Φ : R3 × ℝ → R3 × ℝ}
    {S : Knot.LinkCobordism L.2 M.2} {S₂ : Knot.LinkCobordism K.2 N.2}
    {T : Knot.LinkCobordism U.2 U'.2} {Ŝ : Knot.LinkCobordism L'.2 M'.2}
    {Ŝ₂ : Knot.LinkCobordism K'.2 N'.2} {T' : Knot.LinkCobordism V'.2 W'.2}
    (hT : IsCarried Φ T T') (hS : IsCarried Φ S Ŝ) (hS₂ : IsCarried Φ S₂ Ŝ₂)
    (hU : IsUnionOf T S S₂) (hd : Disjoint S.carrier S₂.carrier) : IsUnionOf T' Ŝ Ŝ₂ := by
  refine IsUnionOf.of_common (by rw [hT.carrier, hU.1, image_union, hS.carrier, hS₂.carrier]) ?_
    (exists_common_of_carried hS hT hU.2.1) (exists_common_of_carried hS₂ hT hU.2.2)
  rw [hS.carrier, hS₂.carrier, disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  rw [hT.injOn (hU.1 ▸ Or.inr hy) (hU.1 ▸ Or.inl hx) e] at hy
  exact disjoint_left.1 hd hx hy

/-- The cylinder over a union is the union of the cylinders. -/
theorem isUnionOf_cylinder {L K : SpaceLink} (h : ∀ i j s t, L.2 i s ≠ K.2 j t) :
    IsUnionOf (U := ⟨L.1 + K.1, L.2.append K.2 h⟩) (U' := ⟨L.1 + K.1, L.2.append K.2 h⟩)
      (L := L) (L' := L) (K := K) (K' := K)
      (Knot.LinkCobordism.cylinder (L.2.append K.2 h)) (Knot.LinkCobordism.cylinder L.2)
      (Knot.LinkCobordism.cylinder K.2) := by
  have hc : ∀ x, x ∈ (L.2.append K.2 h).carrier ↔ x ∈ L.2.carrier ∨ x ∈ K.2.carrier := fun x => by
    simp only [Knot.Link.carrier, mem_iUnion, mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, t, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl ⟨j, t, (Knot.Link.append_castAdd L.2 K.2 h j t).symm⟩
      · exact Or.inr ⟨j, t, (Knot.Link.append_natAdd L.2 K.2 h j t).symm⟩
    · rintro (⟨j, t, rfl⟩ | ⟨j, t, rfl⟩)
      exacts [⟨_, t, Knot.Link.append_castAdd L.2 K.2 h j t⟩,
        ⟨_, t, Knot.Link.append_natAdd L.2 K.2 h j t⟩]
  have hd : Disjoint L.2.carrier K.2.carrier := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hx'
    exact h i j s t e.symm
  set T := Knot.LinkCobordism.cylinder (L.2.append K.2 h)
  have key : ∀ {N : SpaceLink} {C : Set R3}, IsClosed C → Disjoint N.2.carrier C →
      (∀ x, x ∈ (L.2.append K.2 h).carrier ↔ x ∈ N.2.carrier ∨ x ∈ C) →
      (∀ x ∈ N.2.carrier, (L.2.append K.2 h).velocityAt x = N.2.velocityAt x) →
      ∀ p ∈ (Knot.LinkCobordism.cylinder N.2).carrier, ∃ W ξ q,
        Knot.IsPositiveChart (Knot.LinkCobordism.cylinder N.2).carrier
          (Knot.LinkCobordism.cylinder N.2).coframe W ξ ∧
        Knot.IsPositiveChart T.carrier T.coframe W ξ ∧ q ∈ W ∧ ξ q = p := by
    intro N C hC hd hc' hv p hp
    obtain ⟨W, ξ, hξ, q, hq, hqp⟩ := (Knot.LinkCobordism.cylinder N.2).exists_chart' p hp
    refine ⟨W, ξ, q, hξ, hξ.of_inter_eq (U₀ := {z | z.1 ∉ C})
      (hC.preimage continuous_fst).isOpen_compl ?_ (fun r hr => ?_) (fun r hr => ?_), hq, hqp⟩
    · ext z
      exact ⟨fun hz => ⟨(hc' _).2 (Or.inl hz.1), hz.2⟩,
        fun hz => ⟨((hc' _).1 hz.1).resolve_right hz.2, hz.2⟩⟩
    · exact disjoint_left.1 hd (hξ.mapsTo hr)
    · exact congrArg Knot.collarCoframe (hv _ (hξ.mapsTo hr))
  refine IsUnionOf.of_common (Set.ext fun z => hc z.1)
    (disjoint_left.2 fun z hz hz' => disjoint_left.1 hd hz hz') (key K.2.isClosed_carrier hd hc ?_)
    (key L.2.isClosed_carrier hd.symm (fun x => (hc x).trans or_comm) ?_)
  · intro x hx
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    have e := (L.2.append K.2 h).velocityAt_apply (Fin.castAdd K.1 i) s
    rw [funext (Knot.Link.append_castAdd L.2 K.2 h i)] at e
    simpa only [L.2.velocityAt_apply] using e
  · intro x hx
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    have e := (L.2.append K.2 h).velocityAt_apply (Fin.natAdd L.1 i) s
    rw [funext (Knot.Link.append_natAdd L.2 K.2 h i)] at e
    simpa only [K.2.velocityAt_apply] using e

/-- **Carried cobordisms exist**: the ends are the images of the ends. -/
theorem exists_carried (S : Knot.LinkCobordism L.2 M.2) {G : Motion} {r : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrest : ∃ ε > 0, (∀ t < ε, r t = r 0) ∧ ∀ t > 1 - ε, r t = r 1)
    (hsrc : ∀ u, ∀ p ∈ S.carrier, (u, p.1) ∈ G.source)
    (hdet : ∀ u, ∀ p ∈ S.carrier, 0 < spaceDet (G.spaceDeriv (u, p.1)))
    {g₀ g₁ : S3 → S3} {L' M' : SpaceLink}
    (h₀ : ∀ y ∈ L.2.carrier, Knot.stereoInv (G.toFun (r 0, y)) = g₀ (Knot.stereoInv y))
    (h₁ : ∀ y ∈ M.2.carrier, Knot.stereoInv (G.toFun (r 1, y)) = g₁ (Knot.stereoInv y))
    (hL : RoundLink.IsImage g₀ L.round L'.round) (hM : RoundLink.IsImage g₁ M.round M'.round) :
    ∃ S' : Knot.LinkCobordism L'.2 M'.2, IsCarried (sweep G r) S S' := by
  obtain ⟨τ, -, -, -, -, -, -, -, hτ, hS⟩ := LevelFamily.exists_profile S
  have hA : ∀ u ∈ (univ : Set ℝ), ∀ q ∈ (LevelFamily.ofCobordism S).dom, ∀ y,
      (q, y) ∈ (LevelFamily.ofCobordism S).carrier → (u, y) ∈ G.source :=
    fun u _ q _ y hy => hsrc u (y, q) hy
  set W := LevelFamily.moved (LevelFamily.ofCobordism S) G univ isOpen_univ hA
  have ht : W.IsTransversal fun t => (r t, τ t) :=
    LevelFamily.isTransversal_moved hτ hr hrest fun _ => mem_univ _
  have hl₀ := hS.isLevelLink_zero hτ
  have hl₁ := hS.isLevelLink_one hτ
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism ht (L := L') (M := M')
    (LevelFamily.isLevelLink_moved_of_isImage (mem_univ _) (mem_univ _) hl₀ h₀ hL
      fun y hy => hdet _ (y, τ 0) ((Set.ext_iff.1 hl₀.1 y).1 hy))
    (LevelFamily.isLevelLink_moved_of_isImage (mem_univ _) (mem_univ _) hl₁ h₁ hM
      fun y hy => hdet _ (y, τ 1) ((Set.ext_iff.1 hl₁.1 y).1 hy))
  exact ⟨S', injOn_sweep.mono fun p hp => hsrc _ p hp,
    LevelFamily.carrier_sweep (fun _ => mem_univ _) hτ.2.2.1 hS hS', fun V φ hφ =>
      LevelFamily.isPositiveChart_sweep hr (fun _ => mem_univ _) hτ ht hS hS'
        (fun z hz => hdet _ z hz) hφ⟩

end

end Lasagna.GlTwo

end
