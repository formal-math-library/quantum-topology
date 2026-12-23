/-
A Y-clasper in a planar piece of a cobordism, with its surgery.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.FlatYSurgery
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryCollar
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable
import Canon.Lemmas.FiniteTypeFoundations.Topology.SmoothPiece
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists
import Canon.Lemmas.FurtherTheory.HomologyCylinders.HoledDouble
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeTransport

/-!
# Surgery along a flat Y-clasper in a cobordism

A thickened part of the plane in a cobordism is an oriented piece of it.  If it contains the disc
with three holes that the flat Y-clasper needs, then the image of this clasper is a Y-graph, and
surgery along it has a result.

## Main results

* `FurtherTheory.HomologyCylinders.exists_planarPiece`: the piece.
* `FurtherTheory.HomologyCylinders.exists_planarY`: the surgery.
-/

open AlgebraicTopology Set Topology TopManifold Clasper
open FundamentalGroup (circleLoop)
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FurtherTheory.HomologyCylinders

open FiniteTypeFoundations FiniteTypeFoundations.LocalDegree

variable {g f : ℕ}

/-- The heights between `-1` and `1` over a part of the plane. -/
def planarSlab (V : Set ℂ) : Set (ℝ × ℂ) := Ioo (-1 : ℝ) 1 ×ˢ V

/-- The map of a planar slab with the sense `s` of the heights. -/
def planarMap {X : Type*} (ψ : ℝ × ℂ → X) (s : ℝ) (p : ℝ × ℂ) : X := ψ (s * p.1, p.2)

theorem isOpen_planarSlab {V : Set ℂ} (hV : IsOpen V) : IsOpen (planarSlab V) :=
  isOpen_Ioo.prod hV

/-- **Planar pieces.**  A thickened connected part of the plane in a cobordism is an oriented piece
of it, after a reversal of the heights if necessary. -/
theorem exists_planarPiece (M : Cobordism g f) {V : Set ℂ} (hV : IsOpen V) (hVc : IsConnected V)
    {ψ : ℝ × ℂ → M.carrier} (hψ : ContinuousOn ψ (planarSlab V)) (hi : InjOn ψ (planarSlab V)) :
    ∃ (P : M.InteriorPiece) (s : ℝ) (J : ℝ × ℂ → P.space.carrier), (s = 1 ∨ s = -1) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J (planarSlab V) ∧ InjOn J (planarSlab V) ∧
      (∀ p ∈ planarSlab V, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt P.space.orientation J p) ∧
      ∀ p ∈ planarSlab V, P.map (J p) = ψ (s * p.1, p.2) := by
  have hM := M.isTopologicalManifold
  have : T2Space M.carrier := hM.2.1
  have : RegularSpace M.carrier := regularSpace_of_manifold hM
  let m := Clasper.modelToEuclidean
  let W : TopologicalSpace.Opens Space :=
    ⟨m.symm ⁻¹' planarSlab V, (isOpen_planarSlab hV).preimage m.symm.continuous⟩
  obtain ⟨ζ₀, hζ₀⟩ := hVc.nonempty
  have hne : Nonempty W := ⟨⟨m (0, ζ₀), by
    show m.symm (m _) ∈ planarSlab V
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨by norm_num, hζ₀⟩⟩⟩
  let φ : ℝ → Space → M.carrier := fun s x => ψ (s * (m.symm x).1, (m.symm x).2)
  have hflip : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ p ∈ planarSlab V, (s * p.1, p.2) ∈ planarSlab V := by
    rintro s (rfl | rfl) p ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hemb : ∀ s : ℝ, s = 1 ∨ s = -1 → IsOpenEmbedding ((W : Set Space).domRestrict (φ s)) ∧
      MapsTo (φ s) W (manifoldInterior 3 M.carrier) := by
    intro s hs
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hcont : ContinuousOn (φ s) W := hψ.comp (f := fun x => (s * (m.symm x).1, (m.symm x).2))
      (by fun_prop) fun x hx => hflip s hs _ hx
    have hinj : InjOn (φ s) W := fun a ha b hb e => by
      have e' := hi (hflip s hs _ ha) (hflip s hs _ hb) e
      simp only [Prod.mk.injEq] at e'
      exact m.symm.injective (Prod.ext (mul_left_cancel₀ hs0 e'.1) e'.2)
    obtain ⟨h1, h2⟩ := isOpenEmbedding_interior_of_injective hM (X := W)
      (fun w => ⟨W.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
      hcont.domRestrict hinj.injective
    exact ⟨h1, fun x hx => h2 ⟨x, hx⟩⟩
  have hWc : IsPreconnected (W : Set Space) := by
    have : (W : Set Space) = m '' planarSlab V := by
      rw [ContinuousLinearEquiv.image_eq_preimage_symm]
      rfl
    rw [this]
    exact (isPreconnected_Ioo.prod hVc.isPreconnected).image _ m.continuous.continuousOn
  have hfam := isFamilyOn_spaceClass.mono W.isOpen (subset_univ _)
  -- one of the two senses of the heights keeps the orientation
  obtain ⟨s, hs, hcar⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x ∈ (W : Set Space), Carries spaceClass (localClass M.orientation) (φ s) x := by
    rcases carries_or_carries_neg hfam (isFamilyOn_localClass M.orientation hM) hWc
        (hemb 1 (.inl rfl)).1 (hemb 1 (.inl rfl)).2 with h | h
    · exact ⟨1, .inl rfl, h⟩
    refine ⟨-1, .inr rfl, fun x hx => ?_⟩
    let F : ℝ × ℂ →L[ℝ] ℝ × ℂ := (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)
    let R : Space →L[ℝ] Space :=
      (m : (ℝ × ℂ) →L[ℝ] Space).comp (F.comp (m.symm : Space →L[ℝ] ℝ × ℂ))
    have hR : ∀ y, m.symm (R y) = (-(m.symm y).1, (m.symm y).2) := fun y => by
      simp [R, F, Prod.map]
    have hdet : R.det < 0 := by
      show LinearMap.det ((m.toLinearEquiv : ℝ × ℂ →ₗ[ℝ] Space) ∘ₗ
        ((F : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) ∘ₗ (m.toLinearEquiv.symm : Space →ₗ[ℝ] ℝ × ℂ))) < 0
      rw [LinearMap.det_conj]
      have : (F : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
          LinearMap.prodMap (-LinearMap.id) (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := rfl
      rw [this, LinearMap.det_prodMap, LinearMap.det_id, mul_one, ← neg_one_smul ℝ
        (LinearMap.id : ℝ →ₗ[ℝ] ℝ), LinearMap.det_smul, LinearMap.det_id]
      norm_num
    have hRx : R x ∈ W := by
      show m.symm (R x) ∈ planarSlab V
      rw [hR, ← neg_one_mul]
      exact hflip _ (.inr rfl) _ hx
    have hRi : InjOn R (W : Set Space) := fun a _ b _ e => m.symm.injective (by
      have e' := congrArg m.symm e
      rw [hR, hR] at e'
      simp only [Prod.mk.injEq, neg_inj] at e'
      exact Prod.ext e'.1 e'.2)
    have h1 := ((carries_spaceClass_of_hasFDerivAt W.isOpen hx R.continuous.continuousOn hRi
      R.hasFDerivAt).2 hdet).comp (h (R x) hRx).neg
    rw [neg_neg] at h1
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    show ψ _ = ψ _
    rw [hR]
    simp
  have hP := isOrientedPiece_of_carries M (hemb s hs).1 (hemb s hs).2 hcar
  let P : M.InteriorPiece :=
    ⟨⟨W, (Manifold.Orientation.euclidean 3).restrictOpens W⟩, _, hP⟩
  have hmaps : ∀ p ∈ planarSlab V, m p ∈ W := fun p hp => by
    show m.symm (m p) ∈ planarSlab V
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨P, s, Clasper.opensLift W m, hs, ?_, ?_, ?_, fun p hp => ?_⟩
  · exact Clasper.contMDiffOn_opensLift m.contDiff.contMDiff.contMDiffOn hmaps
  · intro a ha b hb e
    have e' := congrArg (Subtype.val : W → Space) e
    rw [Clasper.coe_opensLift (hmaps a ha), Clasper.coe_opensLift (hmaps b hb)] at e'
    exact m.injective e'
  · exact fun p hp => Clasper.preservesAt_opensLift (isOpen_planarSlab hV) hp
      m.contDiff.contMDiff.contMDiffOn hmaps (Clasper.preserves_modelToEuclidean p)
  · show φ s ((Clasper.opensLift W m p : W) : Space) = _
    rw [Clasper.coe_opensLift (hmaps p hp)]
    simp only [φ, ContinuousLinearEquiv.symm_apply_apply]

/-- A point of a strip is close to the origin. -/
theorem norm_lt_of_mem_stdStrip {p : ℝ × ℂ} (hp : p ∈ stdStrip) : |p.1| < 1 ∧ ‖p.2‖ < 17 / 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨h1, lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_⟩
  rw [abs_lt] at h4
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

theorem norm_lt_of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    |p.1| < 1 ∧ ‖p.2‖ < 17 / 4 :=
  hp.elim (fun h => ⟨h.1, h.2.trans (by norm_num)⟩) norm_lt_of_mem_stdStrip

theorem norm_lt_of_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    |p.1| < 1 ∧ ‖p.2‖ < 17 / 4 := by
  rcases hp with h | h
  · exact ⟨h.1, h.2.trans (by norm_num)⟩
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
    have := norm_lt_of_mem_stdStrip hq
    rwa [slotRot, norm_mul, norm_slotDir, one_mul]

/-- The flat Y-clasper lies over the disc with three holes. -/
theorem flatYChart_mem_planarSlab (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) : flatYChart c p ∈ planarSlab threeHoledDisc := by
  have h5 : ‖(26 / 5 : ℂ)‖ = 26 / 5 := by norm_num
  have hn : ∀ k : Fin 3, ‖26 / 5 * slotDir k‖ = 26 / 5 := fun k => by
    rw [norm_mul, norm_slotDir, mul_one, h5]
  rcases c with k | d | v
  · obtain ⟨hp1, hp2⟩ : p ∈ diskLeafDomain ∧ 2 / 5 < ‖p.2‖ := hp
    obtain ⟨h1, h2⟩ := norm_lt_of_mem_diskLeafDomain hp1
    have e : flatYChart (Sum.inl k) p = (p.1, 26 / 5 * slotDir k - slotDir k * p.2) := by
      show slotRot k (stdFlip false p) = _
      simp only [slotRot, stdFlip, Bool.false_eq_true, if_false]
      ring_nf
    have h3 : ‖slotDir k * p.2‖ = ‖p.2‖ := by rw [norm_mul, norm_slotDir, one_mul]
    rw [e]
    refine ⟨abs_lt.1 h1, ?_, fun j => ?_⟩
    · have := norm_sub_le (26 / 5 * slotDir k) (slotDir k * p.2)
      rw [hn, h3] at this
      exact this.trans_lt (by linarith)
    · by_cases hj : k = j
      · subst hj
        rwa [sub_sub_cancel_left, norm_neg, h3]
      · have h4 := one_le_norm_slotDir_sub hj
        have h6 := norm_sub_norm_le (26 / 5 * slotDir k - 26 / 5 * slotDir j) (slotDir k * p.2)
        rw [← mul_sub, norm_mul, h5, h3] at h6
        rw [sub_right_comm, ← mul_sub]
        linarith
  · exact d.elim0
  · obtain ⟨h1, h2⟩ := norm_lt_of_mem_nodeDomain hp
    refine ⟨abs_lt.1 h1, h2.trans (by norm_num), fun j => ?_⟩
    have := norm_sub_norm_le (26 / 5 * slotDir j) p.2
    rw [hn, norm_sub_rev] at this
    show 2 / 5 < ‖p.2 - _‖
    linarith

/-- **Surgery along a flat Y-clasper** in a thickened disc with three holes, and its effect on the
representations of class two which are trivial on the first leaf: on the boundary they change by the
commutator of the values on the two other leaves, to the winding of a function `Ψ` about the core of
the first leaf. -/
theorem exists_planarY (M : Cobordism g f) (hc : IsConnected threeHoledDisc)
    {ψ : ℝ × ℂ → M.carrier} (hψ : ContinuousOn ψ (planarSlab threeHoledDisc))
    (hi : InjOn ψ (planarSlab threeHoledDisc)) :
    ∃ (s : ℝ) (N : Cobordism g f), (s = 1 ∨ s = -1) ∧ M.IsYGraphSurgery N ∧
      ∀ Ψ : M.carrier → Circle,
        ContinuousOn Ψ {y | ∀ q, planarMap ψ s (stdFlip false (stdTube (q, 0))) ≠ y} →
        (∀ i (f : C(Circle, Circle)), (∀ z : Circle, f z = Ψ (planarMap ψ s
          (slotRot i (stdTube ((z : ℂ).arg, 1))))) → Circle.degree f = if i = 0 then 1 else 0) →
        ∃ Ψ₀ : C(modelSurface g f, Circle), (∀ p, Ψ₀ p = Ψ (M.param p)) ∧
          ∀ (H : Type) [Group H] (_ : ∀ a b c : H, ⁅⁅a, b⁆, c⁆ = 1) (t : PathTransport M.carrier H)
            (a : Fin 3 → H), (∀ i (ℓ : C(Circle, M.carrier)), (∀ z : Circle, ℓ z = planarMap ψ s
              (slotRot i (stdFlip false (stdTube ((z : ℂ).arg, 1))))) →
                t.toFun (circleLoop ℓ) = a i) → a 0 = 1 →
            ∃ t' : PathTransport N.carrier H, ∀ {p q : modelSurface g f} (γ : Path p q),
              (t'.comap N.param).toFun γ = (t.comap M.param).toFun γ *
                ⁅a 1, a 2⁆ ^ ((PathTransport.winding Ψ₀).toFun γ).toAdd := by
  obtain ⟨P, s, J, hs, hJ, hJi, hJo, hPJ⟩ :=
    exists_planarPiece M isOpen_threeHoledDisc hc hψ hi
  have hO := isOpen_planarSlab isOpen_threeHoledDisc
  have hflat := isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) fun _ _ => id
  have hat := hflat.mapOn (o' := P.space.orientation) (γ' := (∅ : Set P.space.carrier)) (j := J)
    (V := planarSlab threeHoledDisc) (fun c p hp => flatYChart_mem_planarSlab c hp)
    (fun p hp => hJ.contMDiffAt (hO.mem_nhds hp)) hJi hJo
    (fun p _ => BoundarylessManifold.isInteriorPoint) (fun p _ => Iff.rfl)
  rw [show (fun d : Fin 0 => J '' (d.elim0 : Set (ℝ × ℂ))) = fun d : Fin 0 => d.elim0 from
    funext fun d => d.elim0] at hat
  let G : GraphClasper P.space.orientation (∅ : Set P.space.carrier) :=
    { numLeaves := 3
      numDiskLeaves := 0
      numNodes := 1
      numEdges := 3
      leaf := fun k => J '' ((fun p => slotRot k (stdFlip false p)) '' stdAnnulus)
      diskLeaf := fun d => d.elim0
      node := fun _ => J '' stdDisc
      edge := fun k => J '' (slotRot k '' stdBand)
      exists_atlas' := ⟨flatYEnds, fun _ => false, _, hat⟩ }
  have hcar : G.carrier = J '' (flatY ∅ (fun _ _ _ => id) fun _ _ => id).carrier := by
    have hd : (⋃ d, G.diskLeaf d) = ∅ := iUnion_eq_empty.2 fun d => d.elim0
    have hn : (⋃ u, G.node u) = J '' stdDisc := iUnion_const _
    rw [GraphClasper.carrier, hd, hn, union_empty, flatY_carrier, image_union, image_union,
      image_iUnion, image_iUnion]
  have hcon : IsConnected G.carrier := by
    rw [hcar]
    refine isConnected_flatY_carrier.image _ (hJ.continuousOn.mono fun p hp => ?_)
    obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 (isSurgeryTube_flatY_slotTube.carrier_subset_tube hp)
    exact flatYChart_mem_planarSlab c hq
  have hκ : ∀ x (q : ℝ × ℂ), J (slotTube (flatYEnds x) q) =
      J (flatYChart (endConstituent x) (slotRot (endSlot x) (stdTube q))) := by
    rintro (k | d | ⟨v, k⟩) q
    · show J (slotRot k (stdFlip false (stdTube q))) =
        J (slotRot k (stdFlip false (slotRot 0 (stdTube q))))
      rw [slotRot_zero]
    · exact d.elim0
    · rfl
  have htube : G.IsSurgeryTube (⋃ c, (J ∘ flatYChart c) '' chartDomain c)
      fun i q => J (slotTube i q) :=
    ⟨flatYEnds, fun _ => false, _, hat, rfl, fun x t w _ => hκ x (t, w)⟩
  have hA := (GraphClasper.isAllowable_iff_of_isConnected hcon).2 ⟨rfl, Nat.one_pos⟩
  obtain ⟨N, hN⟩ := M.exists_isSurgeryAlong P htube.isFramedTubes
  have hmap : ∀ c, ∀ p ∈ chartDomain c,
      P.map (J (flatYChart c p)) = planarMap ψ s (flatYChart c p) :=
    fun c p hp => hPJ _ (flatYChart_mem_planarSlab c hp)
  have hleaf : ∀ (i : Fin 3) (q : ℝ) {w : ℂ}, ‖w‖ ≤ 2 →
      P.map (J (flatYChart (.inl i) (stdTube (q, w)))) =
        planarMap ψ s (slotRot i (stdFlip false (stdTube (q, w)))) := fun i q w hw =>
    hmap (.inl i) _ (stdTube_mem_leafDomain_of_norm_le_two q hw).1
  have hcore : ∀ q, P.map (J (slotTube (0, true) (q, 0))) =
      planarMap ψ s (stdFlip false (stdTube (q, 0))) := fun q => by
    have h := hleaf 0 q (w := 0) (by simp)
    rwa [slotRot_zero] at h
  refine ⟨s, N, hs, ⟨P, G, ⟨rfl, rfl, rfl, hcon⟩, _, _, htube, hN⟩, fun Ψ hΨ hdeg => ?_⟩
  have hΨ' : ContinuousOn Ψ (GraphClasper.tubeCores fun i q => P.map (J (slotTube i q)))ᶜ :=
    hΨ.mono fun y hy q hq => hy (mem_iUnion.2 ⟨((0 : Fin 3), true), q, (hcore q).trans hq⟩)
  refine ⟨⟨fun p => Ψ (M.param p), hΨ'.comp_continuous M.param.continuous hN.2.1⟩, fun _ => rfl,
    fun H _ hH t a ha ha0 => ?_⟩
  obtain ⟨t', ht'⟩ := hN.exists_transport_node htube hat (fun x t w _ => hκ x (t, w)) hcon hA rfl
    hH t (v := (0 : Fin 1)) (k := 0) (l := (id : Fin 3 → Fin 3)) (fun i => rfl) (a := a)
    (fun i ℓ hℓ => ha i ℓ fun z => (hℓ z).trans (hleaf i _ (by simp))) ha0 hΨ'
    (fun i f hf => hdeg i f fun z => (hf z).trans (congrArg Ψ (hmap (.inr (.inr 0)) _
      (slotRot_stdTube_mem_chartDomain_of_norm_le_two (.inr (.inr (0, i))) _ (by simp)))))
    (Ψ₀ := ⟨fun p => Ψ (M.param p), hΨ'.comp_continuous M.param.continuous hN.2.1⟩) fun _ => rfl
  exact ⟨t', fun γ => (ht' γ).trans (by simp [bandSign])⟩

end FurtherTheory.HomologyCylinders

end
