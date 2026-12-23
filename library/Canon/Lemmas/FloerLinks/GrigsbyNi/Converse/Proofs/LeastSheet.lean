/-
Lemmas only: the step sheet of a link exterior no worse than a given bounded sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceSheet
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet

/-!
# A step sheet of least complexity

In the exterior of a link the whole edge is in `R₊` away from the band of the sutures, so the
shifted maps of a sheet with any number of copies form one class.  A step sheet chosen in this
class has at least the Euler characteristic of the given sheet without its spheres, also after the
components away from the edge, which are no spheres, are dropped.

## Main results

* `FloerLinks.Detection.IsLinkExterior.exists_isLinkExterior_isStepSheet_of_eulerBound`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FloerLinks.Detection.IsLinkExterior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree} {φ ψ χ : SphereThree → ℂ}

/-- Where the whole edge is in `R₊` off the band, a map shifted by no copy is also shifted by any
number of copies for which some map is. -/
theorem isShifted_of_isShifted_zero (hX : IsLinkExterior L τ E φ) {o : SphereThree → ℝ} {k : ℕ}
    (hk : E.IsShifted φ 1 o k ψ) (h0 : E.IsShifted φ 1 o 0 χ) : E.IsShifted φ 1 o k χ := by
  obtain ⟨a, b, -, ha, hb, -, -, -⟩ := hk
  obtain ⟨a₀, b₀, u, ha₀, hb₀, hu, hχ, hue⟩ := h0
  refine ⟨a, b, fun x => u x + k, ha, hb, hu.add continuousOn_const, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [hχ x hx, mul_add, Circle.exp_add, mul_comm (2 * π) (k : ℝ), Circle.exp_natCast_mul,
      Circle.exp_two_pi, one_pow, mul_one]
  · show u x + k = _
    rw [hue x hx, hX.sign_eq, ha₀.eq_natCast 2 one_le_two, hb₀.eq_natCast _ (by norm_num),
      ha.eq_natCast 2 one_le_two, hb.eq_natCast _ (by norm_num)]
    push_cast
    ring

/-- The exterior has a step sheet, with the values of the given sheet on the edge, whose Euler
characteristic is at least minus any Euler bound of the given one. -/
theorem exists_isStepSheet_of_eulerBound (hX : IsLinkExterior L τ E φ)
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree)) {a : ℕ}
    (ha : Manifold3.DoubleSum.EulerBound (E.sheet φ) a) :
    ∃ ψ, E.IsSheet ψ ∧ E.IsStepSheet ψ ∧ EqOn ψ φ E.edge ∧
      ∃ c : ℤ, HasEulerChar (E.sheet ψ) c ∧ -c ≤ a := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hP := hX.isTaut hW
  have hs : E.IsStraight φ 1 := by
    refine ⟨one_pos, le_rfl, ∅, fun p => p.1, isOpen_empty, hX.sutures_eq.le,
      fun p hp => absurd hp.1 (notMem_empty p.1), ?_,
      fun x hx => absurd hx (by simp [hX.sutures_eq])⟩
    rw [hX.sutures_eq, show {x | E.height x = 0 ∧ |E.sign x| ≤ (1 : ℝ)} = ∅ from
      eq_empty_of_forall_notMem fun x hx => by
        have h : |E.sign x| ≤ 1 := hx.2
        norm_num [hX.sign_eq] at h, empty_prod]
    exact bijOn_empty _
  have ho : E.IsSideChoice 1 fun _ => 0 :=
    ⟨contMDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ _ _ => Or.inl (Eventually.of_forall fun _ => rfl)⟩
  obtain ⟨B, hB⟩ := Piece.exists_chi_le_of_isTaut hN hP hX.isSheet hs ho
  obtain ⟨k, ψ, -, hψ, hmax, hnext⟩ := Piece.exists_le_add_of_bound
    (Piece.exists_isRepresentative_of_spheresBoundBalls hP.spheresBoundBalls hX.isSheet one_pos ho)
    hB 0
  -- the given sheet without its spheres
  obtain ⟨φ₁, hφ₁, hfree, hsheet, -, -, θ, hθ, hθ0, hθ'⟩ :=
    hX.isSheet.exists_sphereFree_of_spheresBoundBalls hP.spheresBoundBalls
  have hrep : E.IsRepresentative φ 1 (fun _ => 0) k φ₁ :=
    ⟨hφ₁, hX.isShifted_of_isShifted_zero hψ.isShifted
      ((Piece.isShifted_self φ 1 _).of_lift_eq_zero hθ hθ0 hθ'), hfree⟩
  obtain ⟨c₁, hc₁, hc₁a⟩ := ha _ hφ₁.isCompact_sheet.isClosed
    ⟨_, (hX.isSheet.isCompact_setOf_component fun K => Nonempty
      (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).isClosed.isOpen_compl,
      hsheet.trans (sdiff_eq _ _)⟩
  -- the part away from the edge is dropped
  let p : Set SphereThree → Prop := fun K => Disjoint K E.edge
  set C := {x | x ∈ E.sheet ψ ∧ p (connectedComponentIn (E.sheet ψ) x)}
  have hC : C ⊆ E.sheet ψ := fun x hx => hx.1
  have hCc : IsCompact C := hψ.isSheet.isCompact_setOf_component p
  have hrest : IsCompact (E.sheet ψ \ C) := by
    convert hψ.isSheet.isCompact_setOf_component fun K => ¬ p K using 1
    ext x
    exact ⟨fun h => ⟨h.1, fun hp => h.2 ⟨h.1, hp⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  have hCe : Disjoint C E.edge := disjoint_left.2 fun x ⟨hx, hp⟩ he =>
    disjoint_left.1 hp (mem_connectedComponentIn hx) he
  obtain ⟨φ₂, ψ', hψ', heq, hψs, hedge, -, hnext'⟩ :=
    hψ.exists_drop_closedPart hN hP.spheresBoundBalls hnext hC hCc hrest hCe
  obtain ⟨-, g, -, -, -, -, -, -, -, hg, hgs, -⟩ :=
    hψ.isSheet.exists_turned_sheet_eq_diff hC hCc hrest hCe isOpen_univ (subset_univ C)
  obtain ⟨c, hc⟩ := hψ'.isSheet.exists_hasEulerChar hN
  have hrim : E.rim (fun x => -(g x : ℂ)) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    disjoint_left.1 hCe (hgs.le ⟨hx.1.ge, hx.2⟩) hx.1
  have hfin : (range (connectedComponent :
      E.rim (fun x => -(g x : ℂ)) → Set (E.rim fun x => -(g x : ℂ)))).Finite :=
    hg.finite_components_rim
  obtain ⟨d, hd, hd0⟩ := hg.exists_hasEulerChar_le hN
    (hgs.symm ▸ hψ.sphereFree.of_isClosed_diff hC hCc.isClosed hrest.isClosed) hfin
  have hd' : d ≤ 0 := by
    refine hd0.trans ?_
    have : IsEmpty (E.rim fun x => -(g x : ℂ)) := (isEmpty_subtype _).2 fun x hx =>
      eq_empty_iff_forall_notMem.1 hrim x hx
    simp [range_eq_empty]
  have hψc : eulerCharacteristic ↥(E.sheet ψ) = c + d := by
    have h := Manifold3.DoubleSum.hasEulerChar_union_of_disjoint hrest hCc disjoint_sdiff_left
      (hc.of_homeomorph (Homeomorph.setCongr hψs)) (hd.of_homeomorph (Homeomorph.setCongr hgs))
    rw [sdiff_union_of_subset hC] at h
    exact h.eulerCharacteristic_eq
  have hle := hmax _ hrep
  rw [hψc, hc₁.eulerCharacteristic_eq] at hle
  -- what is left is a step sheet
  have hφψ : EqOn ψ φ E.edge := fun x hx =>
    hψ.isShifted.eq_of_notMem_band zero_le_one hx (by norm_num [hX.sign_eq])
  have he : EqOn ψ' φ E.edge := fun x hx => (hedge hx).trans (hφψ hx)
  have hm : E.MeetsEdge ψ' := fun x hx => by
    rw [hψs] at hx ⊢
    obtain ⟨y, hy, hye⟩ := not_disjoint_iff.1 fun hd => hx.2 ⟨hx.1, hd⟩
    have hsub : connectedComponentIn (E.sheet ψ) x ⊆ E.sheet ψ \ C := fun z hz =>
      ⟨connectedComponentIn_subset _ _ hz,
        fun hzC => hx.2 ⟨hx.1, connectedComponentIn_eq hz ▸ hzC.2⟩⟩
    exact ⟨y, isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) hsub hy, hye⟩
  exact ⟨ψ', hψ'.isSheet, ⟨hm, hX.not_hasTrivialCircle he, φ₂, 1, _, k,
    hs.of_eqOn_edge heq, ho, hψ', hnext'⟩, he, c, hc, by linarith⟩

/-- **A link exterior in whose complement spheres bound balls has a step sheet, the angle near the
edge, of Euler characteristic at least minus any Euler bound of the given sheet.** -/
theorem exists_isLinkExterior_isStepSheet_of_eulerBound (hX : IsLinkExterior L τ E φ)
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree)) {a : ℕ}
    (ha : Manifold3.DoubleSum.EulerBound (Manifold3.DoubleSum.sheet E.height φ) a) :
    ∃ φ', IsLinkExterior L τ E φ' ∧ E.IsStepSheet φ' ∧
      ∃ c : ℤ, HasEulerChar (E.sheet φ') c ∧ -c ≤ a := by
  obtain ⟨ψ, hψ, hstep, he, c, hc, hca⟩ := hX.exists_isStepSheet_of_eulerBound hW ha
  obtain ⟨φ', hX', hs, ⟨θ⟩⟩ := hX.exists_isLinkExterior_of_isStepSheet hψ hstep he
  exact ⟨φ', hX', hs, c, hc.of_homeomorph θ.symm, hca⟩

end FloerLinks.Detection.IsLinkExterior

end
