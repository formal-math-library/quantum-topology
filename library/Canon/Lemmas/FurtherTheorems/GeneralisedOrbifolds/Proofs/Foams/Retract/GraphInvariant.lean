/-
Closed ribbon graphs coloured by pairs have one invariant.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.Closed
import Canon.Lemmas.CGP.Keychain.Value
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Figure
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Presented

/-!
# Closed ribbon graphs coloured by pairs have one invariant

A recoloured ribbon graph in a closed 3-manifold, coloured by pairs of an object and a retract of
it, has one invariant with the objects and with the retracts: the closed diagrams of a surgery
presentation, with the components of the link coloured by simple objects, have one value.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsRecoloured.presentation`: the diagram of a
  surgery presentation.
* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.exists_isGraphInvariant`: the invariants.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Metric
open scoped Manifold ContDiff Topology
open DefectTQFT DefectTQFT.RT DefectTQFT.RT.Recolour
open LatticeConjectures.Skein (mapGraph)

noncomputable section

universe v u w

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

section Presentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {T : InManifold (RetractPair C) o} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ Λ' : Diagram (Boundary.empty : Boundary (RetractPair C)) Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {X : Fin n → RetractPair C}

/-- **A surgery presentation of a recoloured graph**, with its annuli coloured by pairs of
isomorphic objects: every coupon is cut, and every ribbon with two different colours ends at a
coupon whose big colour is the extended small one. -/
theorem IsRecoloured.presentation (hT : IsRecoloured T.figure)
    (h : CGP.IsSurgeryPresentation Tb φ Λ κ T) (hΛ' : Λ.IsRecolouring κ X Λ')
    (hX : ∀ j, IsIso (X j).retract.i) :
    (∀ c, IsCut (Λ'.colouring.coupon c)) ∧
      ∀ r, ¬ IsIso (Λ'.colouring.ribbon r).retract.i →
        ∃ c top, ∃ b ∈ Λ'.graph.legs c top, b.1 = r ∧ IsExtended (Λ'.colouring.coupon c) := by
  classical
  obtain ⟨hφ, -, hκ, hfig⟩ := h
  obtain ⟨hcoup, hstr⟩ := hΛ'
  let ψ := φ ∘ CGP.sphereChart
  let N : Set (ℝ × ℝ × ℝ) := {p | ∀ i s, p ≠ Λ.strand (κ i) s}
  have hL : ∀ p ∈ N, CGP.sphereChart p ∈ L.complement := fun p hp =>
    CGP.sphereChart_mem_complement_of_forall_ne (fun i => (hκ i).2.2) hp
  have hinj : InjOn ψ N := hφ.injOn.comp CGP.sphereChart_injective.injOn hL
  have hcont : ContinuousOn ψ N := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hφ
    exact (continuousOn_iff_continuous_domRestrict.2 h.continuous).comp
      CGP.continuous_sphereChart.continuousOn hL
  -- the coupons
  refine ⟨fun c => ?_, fun r hr => ?_⟩
  · have hw : (ψ ∘ unitSquare.domRestrict (Λ'.plaque c),
        Arrow.mk (Λ'.colouring.coupon c)) ∈ T.figure.2 := by
      rw [hfig]
      exact ⟨_, hcoup.le ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
    exact hT.isCut _ hw
  -- the ribbons with two different colours are off the annuli
  have hperiod : ∀ {p : ℝ × ℝ × ℝ}, (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, p ≠ Λ.strand (κ i) s) → p ∈ N := by
    intro p hp i s e
    have hs := (Λ.annular_periodic (κ i) (hκ i).1).1.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at hs
    exact hp i (s - ⌊s⌋) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (e.trans hs.symm)
  have hN : ∀ r', ¬ IsIso (Λ'.colouring.ribbon r').retract.i → ∀ s ∈ Icc (0 : ℝ) 1,
      Λ'.strand r' s ∈ N := by
    intro r' hr' s hs
    obtain ⟨X₀, -, ⟨hne, -⟩ | ⟨i, -, -, -, e⟩⟩ :=
      hstr.le ⟨r', s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    · exact hperiod hne
    · exact absurd ((congrArg (fun Y : RetractPair C => IsIso Y.retract.i) e).mpr (hX i)) hr'
  let K : Fin Λ'.graph.ribbons → Set M := fun r' => ψ '' (Λ'.strand r' '' Icc 0 1)
  have hK : ∀ r', ¬ IsIso (Λ'.colouring.ribbon r').retract.i → IsClosed (K r') := fun r' hr' =>
    ((isCompact_Icc.image (Λ'.strand_contDiff r').continuous).image_of_continuousOn
      (hcont.mono (by rintro _ ⟨s, hs, rfl⟩; exact hN r' hr' s hs))).isClosed
  have hdiff : ∀ x ∈ differing T.figure,
      ∃ r', ¬ IsIso (Λ'.colouring.ribbon r').retract.i ∧ x ∈ K r' := by
    rintro _ ⟨z, hz, rfl, hiso⟩
    rw [hfig] at hz
    obtain ⟨z₀, ⟨hz₀, hz₀N⟩, rfl⟩ := hz
    obtain ⟨r', s, hs, a, ha, b, hb, c, rfl⟩ :=
      hstr.ge ⟨z₀.2.2.2, hz₀, Or.inl ⟨fun i s _ => hz₀N i s, rfl⟩⟩
    exact ⟨r', hiso, _, ⟨s, hs, rfl⟩, rfl⟩
  have hdisj : ∀ r₁ r₂, ¬ IsIso (Λ'.colouring.ribbon r₁).retract.i →
      ¬ IsIso (Λ'.colouring.ribbon r₂).retract.i → ∀ x ∈ K r₁, x ∈ K r₂ → r₁ = r₂ := by
    rintro r₁ r₂ h₁ h₂ _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨s', hs', rfl⟩, e⟩
    exact (Λ'.strand_injective r₁ r₂ s s' hs hs'
      (hinj (hN r₁ h₁ s hs) (hN r₂ h₂ s' hs') e.symm)).1
  by_contra hcon
  push Not at hcon
  -- the choice that is not made on the ribbon `r` only
  let b : M → Bool := fun x => !decide (x ∈ K r)
  have hb : ContinuousOn b (differing T.figure) := by
    intro x hx
    obtain ⟨r', hr', hxr'⟩ := hdiff x hx
    let B := ⋃ r'' ∈ {r'' | ¬ IsIso (Λ'.colouring.ribbon r'').retract.i ∧ r'' ≠ r'}, K r''
    have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun r'' h => hK r'' h.1
    have hxB : x ∉ B := fun hxB => by
      obtain ⟨r'', ⟨h₁, h₂⟩, hx''⟩ := mem_iUnion₂.1 hxB
      exact h₂ (hdisj r'' r' h₁ hr' x hx'' hxr')
    refine (continuousWithinAt_const (b := b x)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds hxB)] with y hy hyB
    have hyr' : y ∈ K r' := by
      obtain ⟨r₃, h₃, hy₃⟩ := hdiff y hy
      by_cases e : r₃ = r'
      · exact e ▸ hy₃
      · exact absurd (mem_iUnion₂.2 ⟨r₃, ⟨h₃, e⟩, hy₃⟩) hyB
    have key : y ∈ K r ↔ x ∈ K r :=
      ⟨fun h => hdisj r' r hr' hr y hyr' h ▸ hxr', fun h => hdisj r' r hr' hr x hxr' h ▸ hyr'⟩
    simp only [b, key]
  have hx : ψ (Λ'.strand r 0) ∈ differing T.figure := by
    obtain ⟨X₀, hX₀, ⟨-, e⟩ | ⟨i, -, -, -, e⟩⟩ :=
      hstr.le ⟨r, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩
    · refine ⟨_, hfig.ge.1 ⟨_, ⟨hX₀, hN r hr 0 (left_mem_Icc.2 zero_le_one)⟩, rfl⟩, rfl, ?_⟩
      exact fun h => hr ((congrArg (fun Y : RetractPair C => IsIso Y.retract.i) e).mpr h)
    · exact absurd ((congrArg (fun Y : RetractPair C => IsIso Y.retract.i) e).mpr (hX i)) hr
  have := hT.eq_true b hb (fun w hw hext q hq => ?_) _ hx
  · exact absurd this (by
      simp only [b, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      exact ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, rfl⟩)
  -- the ribbon `r` ends at no extended coupon
  simp only [b, Bool.not_eq_true', decide_eq_false_iff_not]
  rintro ⟨_, ⟨s, hs, rfl⟩, e⟩
  rw [hfig] at hw
  obtain ⟨_, ⟨c₀, rfl⟩, harr, ρ, hρ, -⟩ := hw
  obtain ⟨c, hc⟩ := hcoup.ge ⟨c₀, rfl⟩
  have hpl : ∀ q : unitSquare, Λ'.plaque c q = Λ.plaque c₀ q := fun q =>
    congrFun (congrArg Prod.fst hc) q
  have hq' : Λ.plaque c₀ (ρ q) ∈ N := fun i s e => by
    have hs := (Λ.annular_periodic (κ i) (hκ i).1).1.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at hs
    obtain ⟨e', top', hb, -⟩ := Λ.strand_plaque (κ i) c₀ (s - ⌊s⌋) (ρ q)
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (ρ q).2 (hs.trans e.symm)
    exact Bool.false_ne_true ((Λ.annular_eq_false_of_mem_legs hb).symm.trans (hκ i).1)
  have e' : Λ'.strand r s = Λ'.plaque c (ρ q) :=
    (hinj (hN r hr s hs) hq' (e.trans (hρ q))).trans (hpl (ρ q)).symm
  obtain ⟨e₁, top, hleg, -⟩ := Λ'.strand_plaque r c s (ρ q) hs (ρ q).2 e'
  refine hcon c top (r, e₁) hleg rfl ?_
  have harr' : w.2 = Arrow.mk (Λ'.colouring.coupon c) :=
    harr.trans (congrArg Prod.snd hc).symm
  exact (congrArg (fun a : Arrow (RetractPair C) => IsExtended a.hom) harr').mp hext

end Presentation

section Values

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The two images of a recoloured graph have one invariant.** -/
theorem exists_isGraphInvariant {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (T : InManifold (RetractPair C) o) (hT : IsRecoloured T.figure) :
    ∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D (mapGraph (isStrictOnObjects_small C) T) 0 z ∧
      ReshetikhinTuraev.IsGraphInvariant k θ D (mapGraph (isStrictOnObjects_big C) T) 0 z := by
  classical
  have := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨m, L, Tb, φ, Λ, κ, hΛ⟩ := CGP.exists_isSurgeryPresentation T
  choose Λ' hΛ' using fun col : Fin m → TensorCat.SimpleClass C =>
    Λ.exists_isRecolouring_of_annular κ hΛ.2.1 (fun j => (hΛ.2.2.1 j).1) fun j =>
      const.obj (col j).out
  have hP := fun col => hT.presentation hΛ (hΛ' col) fun j => inferInstanceAs (IsIso (𝟙 _))
  choose E E' hE hE' he using fun col => exists_isPresentedBy hθ (Λ' col) (hP col).1 (hP col).2
  let f : (Fin m → TensorCat.SimpleClass C) → k := fun col =>
    TensorCat.endScalar k (RibbonDiagramB.eval θ (E col) : 𝟙_ C ⟶ 𝟙_ C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  have hval : ∀ col, RibbonDiagramB.eval θ (E col) = f col • 𝟙 (𝟙_ C) := fun col =>
    (TensorCat.endScalar_smul_id_eq hu _).symm
  exact ⟨_, ⟨⟨hθ, fun Y _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k Y⟩, hD,
      inferInstance, m, L, Tb, φ, Recolour.closed (isStrictOnObjects_small C) Λ, κ, f,
      Recolour.isSurgeryPresentation _ hΛ (LatticeConjectures.Skein.figure_mapGraph _ T),
      fun col => ⟨Recolour.closed (isStrictOnObjects_small C) (Λ' col), E col,
        Recolour.isRecolouring (isStrictOnObjects_small C) (hΛ' col) _ _, hE col, hval col⟩,
      by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩,
    ⟨⟨hθ, fun Y _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k Y⟩, hD,
      inferInstance, m, L, Tb, φ, Recolour.closed (isStrictOnObjects_big C) Λ, κ, f,
      Recolour.isSurgeryPresentation _ hΛ (LatticeConjectures.Skein.figure_mapGraph _ T),
      fun col => ⟨Recolour.closed (isStrictOnObjects_big C) (Λ' col), E' col,
        Recolour.isRecolouring (isStrictOnObjects_big C) (hΛ' col) _ _, hE' col,
        (he col).symm.trans (hval col)⟩,
      by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩⟩

end Values

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
