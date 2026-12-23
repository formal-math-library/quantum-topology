/-
A product sheet from necks in a piece with a product filling.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.Layers
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.PartClass
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SheetParts
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Product sheets from necks

Let a taut piece with one filled suture have a filling with onto germs, and let a sheet of a class
that is not zero consist of annuli off the sutures and of discs which cross the sutures twice.  Then
the piece has a product sheet no circle of which is parallel to the filled suture: an annulus with
both ends in one part of the edge has the class zero.

## Main result

* `FurtherTheorems.ZeroSurgery.exists_productSheet_of_necks`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [NormalSpace N]
  [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {φ : N → ℂ}

omit [SigmaCompactSpace N] [NormalSpace N] [SimplyConnectedSpace N] [LocallyPathConnectedSpace N] in
/-- A map that is minus one about the filled sutures has a band rim if no circle is parallel to
them. -/
theorem hasBandRim_of_eventually (hflat : ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1)
    (hno : ∀ x, ¬ P.IsParallelToFilled φ x) : P.HasBandRim φ := by
  obtain ⟨δ, U, hδ, hδ1, -, hU, hUδ, -⟩ := P.exists_filledBand_off (K := closure {y | φ y ≠ -1})
    isClosed_closure (disjoint_left.2 fun y hy hyf => by
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hy _ (hflat y hyf)
      exact hz' hz)
  have h1 : Circle.exp π ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num [Circle.coe_exp] at this
  refine ⟨δ, hδ, hδ1, fun x hx => ⟨fun _ => π, monotoneOn_const, continuousOn_const, h1, h1,
    fun y hy => ?_⟩, fun x hx => (hno x hx).elim⟩
  have hy' : φ y = -1 := by_contra fun h =>
    disjoint_left.1 hUδ (hU (subset_closure h)) ⟨x, hx, hy⟩
  rw [hy', Circle.coe_exp, Complex.exp_pi_mul_I]

omit [NormalSpace N] [SimplyConnectedSpace N] [LocallyPathConnectedSpace N] in
/-- **A product annulus in a piece with a product filling** has no circle parallel to the filled
suture, if it runs in a band there. -/
theorem not_isParallelToFilled (hQ : IsFilling ι γ P Q) (hf : IsConnected P.filled)
    (hG : IsGermOnto Q.height Q.sign) (hφ : IsProductAnnulus P φ) (hb : P.HasBandRim φ) (x : N) :
    ¬ P.IsParallelToFilled φ x := by
  intro hx
  obtain ⟨hs, -, hne, hA, hd, hp, hm, -⟩ := hφ
  obtain ⟨e, -, -, hrim, hsign, hcc⟩ := hs.exists_annulus_ends hA hd hp hm
  obtain ⟨δ, hδ, hδ1, hbw⟩ := hb
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → ¬ ∀ y ∈ P.rim φ, 0 ≤ s * P.sign y →
      y ∈ connectedComponentIn (P.rim φ) x := fun s hs' h =>
    hne (hs.isNullSheet_iff.2 (hasLiftOn_side_of_part hQ hf hG hs.continuousOn_sheetClass hs'
      (hasLiftOn_part_of_band hs hf hδ hδ1 hbw hs' fun y hy hys =>
        hbw.2 y (hx.of_mem_component (h y hy hys)))))
  rcases hrim.le hx.1 with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · refine key 1 (Or.inl rfl) fun y hy hys => (hcc u).1.ge ((hrim.le hy).resolve_right ?_)
    rintro ⟨v, rfl⟩
    linarith [(hsign v).2]
  · refine key (-1) (Or.inr rfl) fun y hy hys => (hcc u).2.ge ((hrim.le hy).resolve_left ?_)
    rintro ⟨v, rfl⟩
    linarith [(hsign v).1]

/-- **A product sheet from necks.**  If some filling of the one filled suture of a taut piece has
onto germs and a sheet of annuli off the sutures and of discs that cross them twice has a class
that is not zero, then the piece has a product sheet no circle of which is parallel to the filled
suture. -/
theorem exists_productSheet_of_necks (hN : IsOrientableManifold 3 N)
    (o : ManifoldOrientation (𝓡 3) M) (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (hP : P.IsTaut) (hQ : IsFilling ι γ P Q) (hf : IsConnected P.filled)
    (hG : IsGermOnto Q.height Q.sign) (hφ : P.IsSheet φ) (hne : ¬ IsNullSheet P φ)
    (hneck : ∀ x ∈ P.sheet φ, IsNeck P (connectedComponentIn (P.sheet φ) x)) :
    ∃ ψ, IsProductSheet P ψ ∧ P.HasBandRim ψ ∧ ∀ x, ¬ P.IsParallelToFilled ψ x := by
  obtain ⟨O, V, hO, hV, hφO, hfV, hOV⟩ := SeparatedNhds.of_isCompact_isCompact hφ.isCompact_sheet
    (P.isCompact_sutures.of_isClosed_subset P.isClosed_filled P.filled_subset)
    (disjoint_left.2 fun x hx hxf => hφ.ne_one_of_filled x hxf hx.2)
  obtain ⟨x, hx, ψ, hψ, hsheet, hψO, hψn⟩ := exists_component_not_isNullSheet hφ hne hO hφO
  have hflat : ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, ψ y = -1 := fun x hx => by
    filter_upwards [hV.mem_nhds (hfV hx)] with y hy
    exact hψO y fun h => disjoint_left.1 hOV h hy
  have hconn : IsConnected (P.sheet ψ) := hsheet ▸ isConnected_connectedComponentIn_iff.2 hx
  -- the sheet reaches both parts of the edge, as its class would vanish otherwise
  have hpart : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ y ∈ P.rim ψ, 0 ≤ s * P.sign y := fun s hs => by
    by_contra! h
    exact hψn (hψ.isNullSheet_iff.2 (hasLiftOn_side_of_part hQ hf hG hψ.continuousOn_sheetClass hs
      (hψ.hasLiftOn_sheetClass.mono fun y hy => ⟨Piece.edge_subset_side hy.1, fun h' =>
        (h y ⟨hy.1, h'.2⟩).not_ge hy.2⟩)))
  have hcx := hneck x hx
  rw [← hsheet] at hcx
  rcases hcx with ⟨hA, hd⟩ | ⟨hD, htwo⟩
  · have hprod := hψ.isProductAnnulus hN hP (hf.nonempty.mono P.filled_subset) hconn hψn hA
      (hd.mono_left (show P.rim ψ ⊆ P.sheet ψ from fun y hy => ⟨hy.1.ge, hy.2⟩))
      (by
        obtain ⟨y, hy, hs⟩ := hpart 1 (Or.inl rfl)
        exact ⟨y, hy, hy.1, by simpa using hs⟩)
      (by
        obtain ⟨y, hy, hs⟩ := hpart (-1) (Or.inr rfl)
        exact ⟨y, hy, hy.1, by simpa using hs⟩)
    obtain ⟨φ', h₁, h₂, h₃⟩ := hprod.exists_normal_bandRim hflat fun h =>
      not_isFilling_of_parallel_annulus hM o hprod h ι Q hQ
    exact ⟨φ', h₁, h₂, not_isParallelToFilled hQ hf hG h₃ h₂⟩
  · have htwo' : (P.rim ψ ∩ P.sutures).ncard = 2 := by
      convert htwo using 2
      ext y
      exact ⟨fun h => ⟨⟨h.1.1.ge, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.2.1, h.1.2⟩, h.2⟩⟩
    have hno : ∀ x, ¬ P.IsParallelToFilled ψ x := fun x hx => by
      obtain ⟨f, hf, -, -, hfr⟩ := hψ.exists_disc_param hD
      have hc : IsPreconnected (P.rim ψ) := hfr ▸ (isPreconnected_sphere (by simp) 0 1).image f
        (hf.mono sphere_subset_closedBall)
      obtain ⟨y, hy, hys⟩ := nonempty_of_ncard_ne_zero (htwo'.trans_ne two_ne_zero)
      exact (hx.of_mem_component ((hc.connectedComponentIn hx.1).ge hy)).sign_ne_zero hys.2
    exact ⟨ψ, ⟨hψ.hasNormalRim_disc hN hP hD htwo' hψn, Or.inr ⟨hψ, hconn, hψn, hD, htwo'⟩⟩,
      hasBandRim_of_eventually hflat hno, hno⟩

end FurtherTheorems.ZeroSurgery

end
