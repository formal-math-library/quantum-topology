/-
Collars of one boundary circle of a surface differ by an isotopy near the circle.
-/
import Canon.Lemmas.Manifold.OpensExtend
import Canon.Lemmas.OpenClosedTFT.Smoothing.Classification
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.BoundaryAngle
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Families
import Canon.Lemmas.StatementNotions.OpenModuli.CollarStraighten
import Canon.Lemmas.StatementNotions.OpenModuli.RelativeLoops

/-!
# Isotopies between collars of a boundary circle

Two collars of one boundary circle of a compact oriented surface differ, near the circle, by a
diffeomorphism of the surface. If they agree near a point of the circle, it can be taken isotopic to
the identity; the isotopy moves only the first collar, and no point near the given one.

## Main results

* `FurtherNotions.CircleCapping.exists_diffeomorph_collar_eq`.
* `FurtherNotions.CircleCapping.exists_move_collar_eq`.
-/

open Set Filter Function Topology Manifold OpenClosedTFT BordismB StatementNotions.OpenModuli
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {c c' : EuclideanHalfSpace 1 × Circle → S}

/-- **Uniqueness of collars**, with their boundary circle. -/
theorem exists_diffeomorph_collar_eq
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (ho : (halfLine.prod circle.orientation).Preserves o c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c') (hinj' : Injective c')
    (ho' : (halfLine.prod circle.orientation).Preserves o c') {z z' : EuclideanHalfSpace 1 × Circle}
    (h : c' z' = c z) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, o.Preserves o Φ ∧
      ∀ y, ∀ᶠ q in 𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × Circle), Φ (c q) = c' q := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have := preconnectedSpace_cylinder
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  -- the component of the circle
  let U : TopologicalSpace.Opens S := ⟨connectedComponent (c z), isOpen_connectedComponent⟩
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) U
  have key : ∀ {d : EuclideanHalfSpace 1 × Circle → S} (q₀),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ d → Injective d →
      (halfLine.prod circle.orientation).Preserves o d → d q₀ = c z →
      ∃ a : EuclideanHalfSpace 1 × Circle → U, (∀ q, (a q : S) = d q) ∧
        Nonempty (AdaptedCollar (o.restrictOpens U)
          (fun i : Empty => (i.elim : EuclideanHalfSpace 2 → U)) fun _ : Unit => a) := by
    intro d q₀ hd hdi hdo h0
    let a : EuclideanHalfSpace 1 × Circle → U := fun q => ⟨d q, (isPreconnected_range
      hd.contMDiff.continuous).subset_connectedComponent ⟨_, h0⟩ (mem_range_self q)⟩
    have ha : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ a := fun q =>
      isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _) (hd q)
    exact ⟨a, fun _ => rfl, nonempty_adaptedCollar _ (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun _ => ha)
      (fun _ q q' h => hdi (congrArg Subtype.val h))
      (fun _ q => Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
        (o.restrictOpens_preserves _ _) (hdo q) ((hval _).mdifferentiableAt hn)
        ((ha q).mdifferentiableAt hn)) (fun _ _ h => (h rfl).elim) fun i => i.elim⟩
  obtain ⟨a, ha, ⟨C⟩⟩ := key z hc hinj ho rfl
  obtain ⟨a', ha', ⟨C'⟩⟩ := key z' hc' hinj' ho' h
  obtain ⟨Φ, hΦ, -, hΦa⟩ := C.exists_diffeomorph C' (fun _ _ h => (h rfl).elim) (fun i => i.elim)
    (fun _ _ h => (h rfl).elim) (fun i => i.elim) (Subsingleton.elim _ _) rfl rfl
  obtain ⟨Ψ, hΨ, hΨU, -⟩ := exists_diffeomorph_extend_opens_preserves Φ hΦ isCompact_univ
    fun p hp => (hp (mem_univ p)).elim
  refine ⟨Ψ, hΨ, fun y => ?_⟩
  filter_upwards [hΦa () y] with q hq
  rw [← ha, hΨU, hq, ha']

/-- **Uniqueness of collars up to isotopy.** -/
theorem exists_move_collar_eq
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (ho : (halfLine.prod circle.orientation).Preserves o c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c') (hinj' : Injective c')
    (ho' : (halfLine.prod circle.orientation).Preserves o c') {y₀ : Circle}
    (h : ∀ᶠ z in 𝓝 (halfLineMk 0, y₀), c' z = c z) :
    ∃ (N : Move (𝓡∂ 2) ℝ S) (ε : ℝ), 0 < ε ∧ (∀ x, N.toFun (0, x) = x) ∧
      (∀ z : EuclideanHalfSpace 1 × Circle, halfLineCoord z.1 < ε → N.toFun (1, c z) = c' z) ∧
      (∀ t, ∀ x ∉ range c, N.toFun (t, x) = x) ∧
      ∀ᶠ x in 𝓝 (c (halfLineMk 0, y₀)), ∀ t, N.toFun (t, x) = x := by
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_diffeomorph_collar_eq hc hinj ho hc' hinj' ho' h.self_of_nhds
  have hfix : ∀ᶠ z in 𝓝 (halfLineMk 0, y₀), Φ (c z) = c z := by
    filter_upwards [h, hΦc y₀] with z hz hz'
    rw [hz', hz]
  -- the diffeomorphism turns the circle, and is undone near it
  obtain ⟨v, hv, hvΦ, hv0⟩ := exists_boundary_turn hc hinj hΦ hfix.self_of_nhds
  obtain ⟨N, ε, hε, hN0, hN1, hNoff, -, hNfix⟩ := exists_move_eq_self_near_end hc hinj
    (constMove (EuclideanSpace ℝ (Fin 0)) Φ) (R := 1)
    (fun p x hp => by
      rw [Subsingleton.elim p 0, norm_zero] at hp
      exact (not_le.2 one_pos hp).elim)
    (v := fun w => v w.2) (hv.comp continuous_snd) fun _ => hvΦ
  obtain ⟨δ, hδ, hδc⟩ := exists_forall_halfLineCoord_lt_mem
    (O := interior {z | Φ (c z) = c' z}) isOpen_interior
    fun y => mem_interior_iff_mem_nhds.2 (hΦc y)
  refine ⟨(N.comap (fun s : ℝ => (s, 0)) (contDiff_id.prodMk contDiff_const)).symm, min ε δ,
    lt_min hε hδ, fun x => ?_, fun z hz => ?_, fun t x hx => ?_, ?_⟩
  · exact invFun_eq_of_toFun_eq N (hN0 0 x)
  · refine Eq.trans ?_ (interior_subset (s := {z | Φ (c z) = c' z})
      (hδc z (hz.trans_le (min_le_right _ _))))
    show N.invFun ((1, 0), c z) = Φ (c z)
    conv_lhs => rw [← hN1 0 z (hz.trans_le (min_le_left _ _))]
    exact N.left_inv _ _
  · exact invFun_eq_of_toFun_eq N (hNoff _ x hx)
  · rw [← hc.isLocalHomeomorph.map_nhds_eq, eventually_map]
    filter_upwards [eventually_forall_le hfix] with z hz t
    exact invFun_eq_of_toFun_eq N (hNfix 0 z.1 z.2 (hv0 _ (hz _
      ((halfLineCoord_mk_of_nonneg le_rfl).trans_le (halfLineCoord_nonneg _)))) hz t)

end FurtherNotions.CircleCapping
