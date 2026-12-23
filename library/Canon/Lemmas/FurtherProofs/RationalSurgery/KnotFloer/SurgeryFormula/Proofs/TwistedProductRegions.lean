/-
The reference triangles and their odd count from a factor at the meridian.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductTunnels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedRigid

/-!
# Reference triangles from a factor at the meridian

A factor at the meridian between the corner of a window and the corners of a window beside it,
away from the middle halves of the tunnels and from the basepoint, makes with the triangles in the
tunnels a product of factors at three corners.  Its class has index zero, vanishes in the tunnels
out of the waves, has the values of the factor beside the radius of the longitude and its
triangles are eventually odd in number along families that tend to the complex structure.

## Main definitions

* `KnotFloer.SurgeryFormula.IsTwistedSystem.IsMeridianFactor`: the factors at the meridian.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.IsMeridianFactor.exists_oddCount`: the reference
  triangle.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave periodic_wave)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}

namespace IsTwistedSystem

/-- *A factor at the meridian* from the corner of the window `w` to the corners of the residue
`k`, off the middle halves of the tunnels and off the basepoint `p`, that takes the points
beside the radius of the longitude as often as the values of the windows `w`, `v` say. -/
structure IsMeridianFactor (_D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (p : S)
    (k : Fin q) (w v : ℤ) (Ψ : ℂ → S) : Prop where
  /-- It is a factor. -/
  factor : IsTriangleFactor (circleSet (shiftedFamily F φ γ))
    (circleSet (fractionalFamily F δ)) (circleSet F.core) Ψ
  /-- Its sides turn as straight ones. -/
  turns : HasFactorTurns γ δ (F.core F.μ) Ψ
  /-- The first vertex. -/
  apply_x : Ψ (-Complex.I) = F.band F.μ (b + slotLevel q ε (n * w), cornerHeight m a c)
  /-- The second vertex. -/
  apply_y : Ψ (-1) = F.band F.μ (b + c + ε * (k : ℕ) - π * (2 * a + 1), 0)
  /-- The third vertex. -/
  apply_v : Ψ Complex.I = F.band F.μ (b + ε * (k : ℕ), 0)
  /-- It misses the middle halves of the tunnels. -/
  misses : ∀ j, j ≠ F.μ → ∀ r : ℝ × ℝ, |r.2| ≤ 1 / 2 → F.band j r ∉ Ψ '' closedBall 0 1
  /-- It misses the basepoint. -/
  base : p ∉ Ψ '' closedBall 0 1
  /-- It takes the point on the lower side as often as the first value says. -/
  value₁ : ∃ s : Finset ℂ,
    (∀ z, z ∈ s ↔ z ∈ closedBall (0 : ℂ) 1 ∧ Ψ z = F.band F.μ (F.s₀, -(1 / 4))) ∧
    (∀ z ∈ s, deriv (fun z => chartAt ℂ (F.band F.μ (F.s₀, -(1 / 4))) (Ψ z)) z ≠ 0) ∧
    (s.card : ℤ) = (cornerValues m a w v).1
  /-- It takes the point on the upper side as often as the second value says. -/
  value₂ : ∃ s : Finset ℂ,
    (∀ z, z ∈ s ↔ z ∈ closedBall (0 : ℂ) 1 ∧ Ψ z = F.band F.μ (F.s₀, 1 / 4)) ∧
    (∀ z ∈ s, deriv (fun z => chartAt ℂ (F.band F.μ (F.s₀, 1 / 4)) (Ψ z)) z ≠ 0) ∧
    (s.card : ℤ) = (cornerValues m a w v).2

variable {D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ}
  (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
  (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η)
  {k : Fin q} {w v : ℤ} {Ψμ : ℂ → S}

/-- **The reference triangle and its count.**  A factor at the meridian gives a reference
triangle whose classes have eventually oddly many triangles. -/
theorem IsMeridianFactor.exists_oddCount (h : D.IsMeridianFactor p k w v Ψμ)
    (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem Pf G))) :
    ∃ ψ₀ f₀, D.IsCornerReference p k w v ψ₀ f₀ ∧
      Surgery.HasOddCountAt Δ 1 2 3 (D.firstCorner (n * w)).1 (D.secondCorner k).1
        (D.thirdCorner k).1
        {u | u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
          circleSet F.core ∧ f₀ u = 0} := by
  classical
  have : T2Space S := F.isOfType.t2Space
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hp := D.base_notMem Pf G
  obtain ⟨ΨT, hT⟩ := D.exists_tunnelFactors
  have hA := D.isCurveFamily_first
  have hB : IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
  have hC := F.isCurveFamily_core
  set Ψ : Fin (t + 1) → ℂ → S := update ΨT F.μ Ψμ with hΨ
  have hμ : Ψ F.μ = Ψμ := update_self ..
  have hne : ∀ j, j ≠ F.μ → Ψ j = ΨT j := fun j hj => update_of_ne hj ..
  have hF : ∀ j, IsTriangleFactor (circleSet (shiftedFamily F φ γ))
      (circleSet (fractionalFamily F δ)) (circleSet F.core) (Ψ j) := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    exacts [hμ ▸ h.factor, hne j hj ▸ (hT j hj).1]
  have hturn : ∀ j, HasFactorTurns (shiftedFamily F φ γ j) (fractionalFamily F δ j) (F.core j)
      (Ψ j) := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [hμ, shiftedFamily_self, fractionalFamily_self]
      exact h.turns
    · rw [hne j hj]
      exact (hT j hj).2.1
  have himg : ∀ j, j ≠ F.μ → ∀ x ∈ Ψ j '' closedBall 0 1, ∃ r : ℝ × ℝ, |r.2| ≤ 1 / 4 ∧
      r.2 ∈ uIcc (wave (shiftWave φ) r.1) (wave (1 / 4, 0) r.1) ∧
      r.2 ∈ uIcc (wave (1 / 4, 0) r.1) (wave 0 r.1) ∧ F.band j r = x := fun j hj x hx => by
    obtain ⟨r, ⟨h₁, h₂, h₃⟩, hr⟩ := (hT j hj).2.2.1 (hne j hj ▸ hx)
    exact ⟨r, h₁, h₂, h₃, hr⟩
  have hsep : ∀ j, j ≠ F.μ → ∀ r : ℝ × ℝ, |r.2| < 1 → ∀ i, i ≠ j →
      (|r.2| ≤ 1 / 2 ∨ i ≠ F.μ) → F.band j r ∉ Ψ i '' closedBall 0 1 := by
    intro j hj r hr i hij hcase hmem
    rcases eq_or_ne i F.μ with rfl | hi
    · exact h.misses j hj r (hcase.resolve_right (not_not.2 rfl)) (hμ ▸ hmem)
    · obtain ⟨r', hr', -, -, he⟩ := himg i hi _ hmem
      exact hij (F.band_disjoint i j r' r (hr'.trans_lt (by norm_num)) hr he)
  have hdisj : Pairwise (onFun Disjoint fun j => Ψ j '' closedBall 0 1) := by
    intro i j hij
    refine disjoint_left.2 fun x hxi hxj => ?_
    rcases eq_or_ne i F.μ with rfl | hi
    · obtain ⟨r, hr, -, -, rfl⟩ := himg j (Ne.symm hij) x hxj
      exact hsep j (Ne.symm hij) r (hr.trans_lt (by norm_num)) F.μ hij
        (Or.inl (hr.trans (by norm_num))) hxi
    · obtain ⟨r, hr, -, -, rfl⟩ := himg i hi x hxi
      exact hsep i hi r (hr.trans_lt (by norm_num)) j (Ne.symm hij)
        (Or.inl (hr.trans (by norm_num))) hxj
  have hbase : ∀ j, p ∉ Ψ j '' closedBall 0 1 := fun j hmem => by
    rcases eq_or_ne j F.μ with rfl | hj
    · exact h.base (hμ ▸ hmem)
    · obtain ⟨r, hr, -, -, he⟩ := himg j hj p hmem
      exact base_band_ne Pf j r (hr.trans (by norm_num)) he
  have hx : (D.firstCorner (n * w)).1 =
      SymmetricProductSpace.mk fun j => Ψ j (-Complex.I) := by
    rw [D.firstCorner_eq]
    refine congrArg _ (funext fun j => ?_)
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self, hμ, h.apply_x]
    · rw [update_of_ne hj, hne j hj, (hT j hj).2.2.2.1]
  have hy : (D.secondCorner k).1 = SymmetricProductSpace.mk fun j => Ψ j (-1) := by
    rw [D.secondCorner_eq]
    refine congrArg _ (funext fun j => ?_)
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self, hμ, h.apply_y]
    · rw [update_of_ne hj, hne j hj, (hT j hj).2.2.2.2.1]
  have hv : (D.thirdCorner k).1 = SymmetricProductSpace.mk fun j => Ψ j Complex.I := by
    rw [D.thirdCorner_eq]
    refine congrArg _ (funext fun j => ?_)
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self, hμ, h.apply_v]
    · rw [update_of_ne hj, hne j hj, (hT j hj).2.2.2.2.2]
  obtain ⟨ψ₁, u, hu, huψ, hψ0, hzero⟩ := exists_factorClass (M := D.quadruple p hp) (i := 1)
    (j := 2) (l := 3) hF hturn hdisj hx hy hv
  let ψ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner (n * w)).1 (D.secondCorner k).1 (D.thirdCorner k).1 := ψ₁
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hconst, hmult, -⟩ := exists_triangle_edges hA hB hC ψ
  have hoff : ∀ {x : S}, x ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core → ∀ r, IsTriangleMultiplicity x ψ r ↔ r = f x := fun {x} hx => by
    simp only [mem_union, not_or] at hx
    exact hmult x hx.1.1 hx.1.2 hx.2
  obtain ⟨hW, hclass, -⟩ := id huψ
  -- the values beside the radius
  have hvalue : ∀ x₀ : ℝ, |x₀| = 1 / 4 → ∀ s : Finset ℂ,
      (∀ z, z ∈ s ↔ z ∈ closedBall (0 : ℂ) 1 ∧ Ψμ z = F.band F.μ (F.s₀, x₀)) →
      (∀ z ∈ s, deriv (fun z => chartAt ℂ (F.band F.μ (F.s₀, x₀)) (Ψμ z)) z ≠ 0) →
      f (F.band F.μ (F.s₀, x₀)) = s.card := by
    intro x₀ hx₀ s hs hd
    have h4 := D.segment_notMem hx₀.le
    simp only [mem_union, not_or] at h4
    have hcore := band_radius_notMem_core (F := F) (θ := x₀)
      (fun e => by rw [e] at hx₀; norm_num at hx₀) (hx₀.trans_lt (by norm_num))
    have hM := hasMultiplicity_factors (M := D.quadruple p hp) (i := 1) (j := 2) (l := 3)
      hF hu hW h4.1.2 h4.2 hcore F.μ s (fun z => by rw [hμ]; exact hs z)
      (fun z hz => by rw [hμ]; exact hd z hz) fun i hi hmem => by
        obtain ⟨r, hr, -, -, he⟩ := himg i hi _ hmem
        exact hi (F.band_disjoint i F.μ r _ (hr.trans_lt (by norm_num))
          (hx₀.trans_lt (by norm_num)) he)
    exact ((hoff (by simp [h4.1.2, h4.2, hcore]) _).1 ⟨u, hW, hclass, hM⟩).symm
  refine ⟨ψ, f, ⟨hψ0, fun x h₁ h₂ h₃ =>
    (hoff (x := x) (by simp [circleSet, h₁, h₂, h₃]) _).2 rfl, ?_,
    ?_, ?_⟩, ?_⟩
  · exact ((hoff (fun hm => hm.elim (fun hm => hm.elim (hp 1) (hp 2)) (hp 3)) _).1
      (hzero p hbase)).symm
  · obtain ⟨s₁, hs₁, hd₁, e₁⟩ := h.value₁
    obtain ⟨s₂, hs₂, hd₂, e₂⟩ := h.value₂
    exact Prod.ext ((hvalue _ (by norm_num) s₁ hs₁ hd₁).trans e₁)
      ((hvalue _ (by norm_num) s₂ hs₂ hd₂).trans e₂)
  · intro j hj s r hr hr₁ hr₂ hr₃ hull
    have hr1 : |(s, r).2| < 1 := hr.trans (by norm_num)
    have hoff' : F.band j (s, r) ∉ circleSet (shiftedFamily F φ γ) ∪
        circleSet (fractionalFamily F δ) ∪ circleSet F.core := by
      rw [← waveFamily_shifted, ← waveFamily_translate, ← waveFamily_core]
      rintro ((hm | hm) | hm) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      · exact hr₁ (eq_wave_of_mem_waveFamily (D.isMoveTriple_product.first.small.trans
          (by norm_num)) D.first.missesTunnels hj hr.le hi).2
      · exact hr₂ (eq_wave_of_mem_waveFamily (by norm_num) D.second.missesTunnels hj hr.le hi).2
      · exact hr₃ (eq_wave_of_mem_waveFamily (by norm_num)
          (missesTunnels_graphCircle (F := F) (h := fun _ => (0 : ℝ)) fun _ => by norm_num) hj
          hr.le hi).2
    refine ((hoff hoff' _).1 (hzero _ fun i hmem => ?_)).symm
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨r', hr', h₂, h₃, he⟩ := himg i hj _ hmem
      obtain ⟨e2, l, el⟩ := (F.isBand i).injective r' (s, r) (hr'.trans_lt (by norm_num)) hr1 he
      simp only at e2 el
      rw [show r'.1 = s + l * (2 * π) by linarith, e2, (periodic_wave _).int_mul l s,
        (periodic_wave _).int_mul l s] at h₂
      rw [show r'.1 = s + l * (2 * π) by linarith, e2, (periodic_wave _).int_mul l s,
        (periodic_wave _).int_mul l s] at h₃
      exact hull.elim (fun g => g h₂) fun g => g h₃
    · exact hsep j hj (s, r) hr1 i hij (Or.inl hr.le) hmem
  -- the count
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top (i := 1) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) 1
  have hcount := hasOddCountAt_factors (M := D.quadruple p hp) (i := 1) (j := 2) (l := 3) hF hturn
    hdisj hx hy hv hu huψ
    hzero (fun _ => hbase) (by decide) (by decide) (by decide) (D.isAdmissible_quadruple Pf G hp)
    Δ (r := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hfred hindex
  intro J hJ hlim L hfam hL
  filter_upwards [hcount J hJ hlim L hfam hL] with i hi
  refine Eq.subst ?_ hi
  refine congrArg Set.ncard (Set.ext fun w' => exists_congr fun ψ' => and_congr_left fun _ => ?_)
  set U := circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core
  have hclosed : ∀ {c' : Fin (t + 1) → Circle → S}, IsCurveFamily c' → IsClosed (circleSet c') :=
    fun hc' => isClosed_iUnion_of_finite fun i => (isCompact_range (hc'.continuous i)).isClosed
  have hUc : IsClosed U := ((hclosed hA).union (hclosed hB)).union (hclosed hC)
  let ψ₂ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner (n * w)).1 (D.secondCorner k).1 (D.thirdCorner k).1 := ψ'
  obtain ⟨g, sa', ea', sb', eb', sc', ec', hgconst, hgmult, -⟩ := exists_triangle_edges hA hB hC ψ₂
  have hgU : ∀ x ∈ Uᶜ, ∀ r, IsTriangleMultiplicity x ψ₂ r ↔ r = g x := fun x hx => by
    simp only [U, mem_compl_iff, mem_union, not_or] at hx
    exact hgmult x hx.1.1 hx.1.2 hx.2
  have hfour : ∀ {x : S}, (∀ i, x ∉ circleSet ((D.quadruple p hp).curve i)) → x ∈ Uᶜ :=
    fun {x} hx hm => hm.elim (fun hm => hm.elim (hx 1) (hx 2)) (hx 3)
  refine ⟨fun hD x ⟨hx, hfx⟩ => ?_, fun hD x hx => hD x ⟨hfour hx.1,
    ((hoff (hfour hx.1) 0).1 hx.2).symm⟩⟩
  have hopen : IsOpen (connectedComponentIn Uᶜ x) := hUc.isOpen_compl.connectedComponentIn
  obtain ⟨x', hx', hxC⟩ := (D.quadruple p hp).dense_compl_curves.inter_open_nonempty _ hopen
    ⟨x, mem_connectedComponentIn hx⟩
  have hxU : x' ∈ Uᶜ := connectedComponentIn_subset _ _ hx'
  have hx'4 : ∀ i, x' ∉ circleSet ((D.quadruple p hp).curve i) := fun i hm => by
    obtain ⟨c', hc'⟩ := mem_iUnion.1 hm
    exact hxC (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨c', hc'⟩⟩)
  have e := hD x' ⟨hx'4, (hoff hxU 0).2 (by rw [hconst x hx x' hx', hfx])⟩
  exact (hgU x hx 0).2 (by rw [← hgconst x hx x' hx']; exact (hgU x' hxU 0).1 e)

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
