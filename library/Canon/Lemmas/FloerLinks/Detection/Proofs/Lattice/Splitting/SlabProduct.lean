/-
A region between two copies of a sheet is a product relative to its signs.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Doubled.Transfer
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Frames

/-!
# A region between two copies of a sheet

Let the rounding of a region be a component of the nonnegative part of a function crossed, with
frames, with the cut of a piece along two copies of a sheet, and let it meet the window between
them.  If the suture function of this cut has the signs of the faces where only one sign is near,
the region is a product relative to its signs, the parts being those of the cut.

## Main results

* `FloerLinks.Lattice.isProductAt_of_frames`
* `FloerLinks.Lattice.isProductAt_of_window`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured FloerLinks.Detection
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A component of a compact side has a point inside. -/
theorem exists_pos_mem_connectedComponentIn [T2Space N] [CompactSpace N] {u : N → ℝ}
    (hu : Canon.Chartwise.IsCompactSide u) {x₀ : N} (hx₀ : 0 ≤ u x₀) :
    ∃ x ∈ connectedComponentIn {y | 0 ≤ u y} x₀, 0 < u x := by
  rcases hx₀.lt_or_eq with h | h
  · exact ⟨x₀, mem_connectedComponentIn (show x₀ ∈ {y | 0 ≤ u y} from hx₀), h⟩
  have : LocallyPathConnectedSpace {y : N | 0 ≤ u y} := hu.locallyPathConnectedSpace
  set x' : {y : N | 0 ≤ u y} := ⟨x₀, hx₀⟩
  obtain ⟨U, hU, hUC⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := x'))
  by_contra! hno
  have hmax : IsLocalMax u x₀ := by
    filter_upwards [hU.mem_nhds (show x₀ ∈ U from hUC.ge mem_connectedComponent)] with z hz
    rw [← h]
    by_contra! hz0
    refine (hno z ?_).not_gt hz0
    rw [connectedComponentIn_eq_image (show x₀ ∈ {y : N | 0 ≤ u y} from hx₀)]
    exact ⟨⟨z, hz0.le⟩, hUC.le hz, rfl⟩
  refine hu.regular x₀ h.symm ?_
  have hd := (hu.contMDiff x₀).mdifferentiableAt (by simp)
  rw [hd.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp]
  refine IsLocalExtr.fderiv_eq_zero (IsLocalExtr.comp_continuous ?_
    (continuousAt_extChartAt_symm x₀))
  rw [extChartAt_to_inv]
  exact .inr hmax

end FloerLinks.Detection

namespace FloerLinks.Lattice

/-- **A region between two copies of a sheet is a product relative to its signs.** -/
theorem isProductAt_of_frames {N : ℕ} {κ : ℝ} {P : Piece SphereThree} {φ : SphereThree → ℂ}
    {δ ε g₀ : ℝ} (hφ : P.IsSheet φ) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hψ : P.IsSheet (doubledMap δ ∘ φ)) (hadm : P.IsAdmissibleWidth (doubledMap δ ∘ φ) ε)
    (hcar : ∀ x, 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε x → 0 < (φ x).re → |(φ x).im| < δ →
      ∀ b : ℝ, b ^ 2 = 1 →
        IsLoopCarrier (connectedComponentIn {z | 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε z} x)
          {z ∈ connectedComponentIn {z | 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε z} x |
            P.cutHeight (doubledMap δ ∘ φ) ε z = 0 ∧ 0 ≤ b * P.cutSign (doubledMap δ ∘ φ) z})
    (hg₀ : 0 < g₀) {L : Layout} {c : Grid.Cubical.Vertex} {u : SphereThree → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    (hnonneg : ∀ x, 0 ≤ u x →
      0 ≤ P.height x ∧ g₀ < Piece.cutGauge (doubledMap δ ∘ φ) x)
    (hpos : ∀ x, 0 < u x → 0 < P.height x)
    (hraise : ∀ x, 0 < P.height x → 0 < Piece.cutGauge (doubledMap δ ∘ φ) x →
      u x * P.cutHeight (doubledMap δ ∘ φ) ε x ≤ 0 →
      ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧
        0 < mvfderiv (𝓡 3) (P.cutHeight (doubledMap δ ∘ φ) ε) x v)
    (hframe : ∀ x, P.cutSign (doubledMap δ ∘ φ) x = 0 → (u x = 0 ∨ (0 < P.height x ∧
        0 < Piece.cutGauge (doubledMap δ ∘ φ) x ∧
          u x * P.cutHeight (doubledMap δ ∘ φ) ε x ≤ 0)) →
      HasFrame P (doubledMap δ ∘ φ) ε u (fun _ => ⊤) x)
    {x₀ : SphereThree} (hx₀ : 0 ≤ u x₀)
    (hside : roundedSide N κ L.sheets c = connectedComponentIn {x | 0 ≤ u x} x₀)
    (hedge : frontier (roundedSide N κ L.sheets c) =
      connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0})
    (hmeet : (roundedSide N κ L.sheets c ∩ doubledWindow P φ δ).Nonempty)
    (hneg : ∀ y, Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets c) →
      IsPureAt N κ L y true → P.cutSign (doubledMap δ ∘ φ) (Canon.toSphereThree y) < 0)
    (hposSign : ∀ y, Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets c) →
      IsPureAt N κ L y false → 0 < P.cutSign (doubledMap δ ∘ φ) (Canon.toSphereThree y)) :
    IsProductAt N κ L c := by
  set ψ := doubledMap δ ∘ φ
  set w := P.cutHeight ψ ε
  set T := P.cutSign ψ
  obtain ⟨E, hE, -, hstay, -⟩ := exists_carriesSide_of_frames hψ hadm hg₀ hu hnonneg hpos hu0
    hraise (V := fun _ => ⊤)
    (M := {x | T x = 0 ∧ (u x = 0 ∨ (0 < P.height x ∧ 0 < Piece.cutGauge ψ x ∧
      u x * w x ≤ 0))})
    (fun x hs h => ⟨hs, h⟩) fun x hx h => hframe x hx.1 h
  have hside_u : Canon.Chartwise.IsCompactSide u :=
    ⟨hu, hu0, (isClosed_le continuous_const hu.continuous).isCompact⟩
  obtain ⟨x₁, hx₁, hpos₁⟩ := exists_pos_mem_connectedComponentIn hside_u hx₀
  set C := connectedComponentIn {x | 0 ≤ u x} x₁
  have hCeq : connectedComponentIn {x | 0 ≤ u x} x₀ = C := connectedComponentIn_eq hx₁
  rw [hCeq] at hside hedge
  -- the component of the cut lies in the window
  have hwin : E x₁ ∈ doubledWindow P φ δ := by
    set T' := connectedComponentIn {y | 0 < P.height y ∧ 0 < Piece.cutGauge ψ y} x₁
    have hx₁T : x₁ ∈ T' :=
      mem_connectedComponentIn ⟨hpos x₁ hpos₁, hg₀.trans (hnonneg x₁ hpos₁.le).2⟩
    refine subset_window_of_isPreconnected hφ hδ hδ₁ (S := C ∪ T')
      (IsPreconnected.union x₁ (mem_connectedComponentIn hpos₁.le) hx₁T
        isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn) ?_ ?_
      (.inr (hstay x₁ hpos₁))
    · rintro x (hx | hx)
      · have h := hnonneg x (connectedComponentIn_subset {z | 0 ≤ u z} _ hx :)
        exact ⟨h.1, hg₀.trans h.2⟩
      · have h := connectedComponentIn_subset _ _ hx
        exact ⟨h.1.le, h.2⟩
    · obtain ⟨x, hx, hxW⟩ := hmeet
      exact ⟨x, .inl (hside.le hx), hxW⟩
  intro b
  let a : ℝ := if b then -1 else 1
  have ha : a ^ 2 = 1 := by cases b <;> norm_num [a]
  have hloop := hE.isLoopCarrier hpos₁.le ha
    (hcar (E x₁) ((hE x₁).1.2 hpos₁).le hwin.2.1 hwin.2.2 a ha)
  rw [show connectedComponentIn {z | 0 ≤ u z} x₁ = roundedSide N κ L.sheets c from hside.symm]
    at hloop
  refine ⟨_, fun z hz => hedge ▸ ⟨hside.le hz.1, hz.2.1⟩, hloop.1, ?_, ?_, hloop.2⟩
  · rintro y ⟨hy, hy0, hyT⟩ hpure
    have hfr : Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets c) :=
      hedge ▸ ⟨hside.le hy, hy0⟩
    simp only [scaledSign, ← mul_assoc] at hyT
    replace hyT := (mul_nonneg_iff_of_pos_right (inv_pos.2 (boundedGauge_pos hg₀ ψ _))).1 hyT
    cases b
    · have := hneg y hfr hpure
      simp only [a, Bool.false_eq_true, if_false, one_mul] at hyT
      linarith
    · have := hposSign y hfr hpure
      simp only [a, if_true, neg_mul, one_mul, Left.nonneg_neg_iff] at hyT
      linarith
  · intro y hy hpure
    obtain ⟨hyC, hy0⟩ := hedge.le hy
    refine ⟨hside.ge hyC, hy0, ?_⟩
    simp only [scaledSign, ← mul_assoc]
    refine mul_nonneg ?_ (inv_pos.2 (boundedGauge_pos hg₀ ψ _)).le
    cases b
    · simpa [a] using (hposSign y hy hpure).le
    · simpa [a] using (hneg y hy hpure).le

/-- At a zero of an admissible cut with zero suture function the cut height has a frame against
itself, and at each of its zeros a vector raises it. -/
theorem hasFrame_cutHeight {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε : ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hε : P.IsAdmissibleWidth φ ε) {x : SphereThree}
    (hx : P.cutHeight φ ε x = 0) :
    (∃ v, 0 < mvfderiv (𝓡 3) (P.cutHeight φ ε) x v) ∧
    (P.cutSign φ x = 0 → HasFrame P φ ε (P.cutHeight φ ε) (fun _ => ⊤) x) := by
  have hside := hε.2 ε ⟨hε.1, le_rfl⟩
  refine ⟨?_, fun hs => ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, mvfderiv (𝓡 3) (P.cutHeight φ ε) x v ≠ 0 := by
      by_contra! h
      exact hside.1.regular x hx (ContinuousLinearMap.ext fun v => h v)
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨-v, by rw [map_neg]; exact neg_pos.2 h⟩
    · exact ⟨v, h⟩
  obtain ⟨hG, -⟩ := height_pos_and_gauge_pos hε.1 (P := P) hx.ge |>.symm
  have hd := hside.2 x hx hs
  have hcut : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (P.cutSign φ) x :=
    (Piece.contMDiff_cutSign hφ x).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) x :=
    (hside.1.contMDiff x).mdifferentiableAt (by simp)
  obtain ⟨W, hW, hWS⟩ := (Canon.surjective_mfderiv_pair_iff hh hcut).1 hd 0 1
  obtain ⟨v, hv, hvS⟩ := (Canon.surjective_mfderiv_pair_iff hh hcut).1 hd 1 0
  refine .inr ⟨W, trivial, hW, ?_, fun _ _ => ⟨v, ?_, ?_⟩⟩
  · rw [hs, zero_mul, sub_zero, hWS, mul_one]
    exact hG
  · rw [hv]; exact zero_le_one
  · rw [hv, hW, hWS, hvS]; norm_num

/-- Frames only see the function near the point. -/
theorem _root_.FloerLinks.Detection.HasFrame.congr {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N} {φ : N → ℂ} {δ : ℝ} {u u' : N → ℝ}
    {V : (x : N) → Submodule ℝ (TangentSpace (𝓡 3) x)} {x : N} (h : HasFrame P φ δ u V x)
    (e : u =ᶠ[𝓝 x] u') : HasFrame P φ δ u' V x := by
  have hd : ∀ v, mvfderiv (𝓡 3) u' x v = mvfderiv (𝓡 3) u x v := fun v =>
    congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) e.symm.mfderiv_eq
  simpa only [HasFrame, hd, ← e.eq_of_nhds] using h

/-- **A region in the window of a doubled sheet is a product**, from frames in the window. -/
theorem isProductAt_of_window {N : ℕ} {κ : ℝ} {P : Piece SphereThree} {φ : SphereThree → ℂ}
    {δ ε : ℝ} (hφ : P.IsSheet φ) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hψ : P.IsSheet (doubledMap δ ∘ φ)) (hadm : P.IsAdmissibleWidth (doubledMap δ ∘ φ) ε)
    (hcar : ∀ x, 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε x → 0 < (φ x).re → |(φ x).im| < δ →
      ∀ b : ℝ, b ^ 2 = 1 →
        IsLoopCarrier (connectedComponentIn {z | 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε z} x)
          {z ∈ connectedComponentIn {z | 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε z} x |
            P.cutHeight (doubledMap δ ∘ φ) ε z = 0 ∧ 0 ≤ b * P.cutSign (doubledMap δ ∘ φ) z})
    {L : Layout} {c : Grid.Cubical.Vertex} {u : SphereThree → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    (hwin : ∀ x, 0 ≤ u x → x ∈ doubledWindow P φ δ)
    (hpos : ∀ x, 0 < u x → 0 < P.height x)
    (hraise : ∀ x ∈ doubledWindow P φ δ, 0 < P.height x →
      u x * P.cutHeight (doubledMap δ ∘ φ) ε x ≤ 0 →
      ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧
        0 < mvfderiv (𝓡 3) (P.cutHeight (doubledMap δ ∘ φ) ε) x v)
    (hframe : ∀ x, P.cutSign (doubledMap δ ∘ φ) x = 0 → (u x = 0 ∨
        (x ∈ doubledWindow P φ δ ∧ 0 < P.height x ∧
          u x * P.cutHeight (doubledMap δ ∘ φ) ε x ≤ 0)) →
      HasFrame P (doubledMap δ ∘ φ) ε u (fun _ => ⊤) x)
    {x₀ : SphereThree} (hx₀ : 0 ≤ u x₀)
    (hside : roundedSide N κ L.sheets c = connectedComponentIn {x | 0 ≤ u x} x₀)
    (hedge : frontier (roundedSide N κ L.sheets c) =
      connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0})
    (hneg : ∀ y, Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets c) →
      IsPureAt N κ L y true → P.cutSign (doubledMap δ ∘ φ) (Canon.toSphereThree y) < 0)
    (hposSign : ∀ y, Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets c) →
      IsPureAt N κ L y false → 0 < P.cutSign (doubledMap δ ∘ φ) (Canon.toSphereThree y)) :
    IsProductAt N κ L c := by
  set ψ := doubledMap δ ∘ φ
  set w := P.cutHeight ψ ε
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w := Piece.contMDiff_cutHeight hψ.contMDiff ε
  have hc := hφ.contMDiff.continuous
  set O : Set SphereThree := {x | (φ x).re ≤ 0} ∪ {x | δ ≤ |(φ x).im|}
  have hO : IsClosed O := (isClosed_le (Complex.continuous_re.comp hc) continuous_const).union
    (isClosed_le continuous_const (Complex.continuous_im.comp hc).abs)
  -- the cut does not meet the border of the window
  have hborder : ∀ x, 0 ≤ w x → 0 ≤ (φ x).re → |(φ x).im| ≤ δ →
      0 < (φ x).re ∧ |(φ x).im| < δ := fun x hx hr hi => by
    obtain ⟨hH, hG⟩ := height_pos_and_gauge_pos hadm.1 (P := P) hx
    have hn := hφ.norm_eq_one x hH.le
    have hsq : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
    refine ⟨hr.lt_of_ne fun h => ?_, hi.lt_of_ne fun h => hG.ne' ?_⟩
    · rw [← h, mul_zero, zero_add, ← abs_mul_abs_self] at hsq
      nlinarith [abs_nonneg (φ x).im]
    · have hre : (φ x).re = doubledEnd δ := by
        rw [re_eq_sqrt hn hr, ← sq_abs, h, doubledEnd]
      exact Complex.normSq_eq_zero.2
        (sub_eq_zero.2 ((doubledMap_eq_one_iff hδ.ne' hn).2 hre))
  set A : Set SphereThree :=
    {x | 0 ≤ u x} ∪ ({x | 0 ≤ w x} ∩ ({x | 0 ≤ (φ x).re} ∩ {x | |(φ x).im| ≤ δ}))
  set B : Set SphereThree := {x | 0 ≤ w x} ∩ O
  have hAwin : ∀ x ∈ A, x ∈ doubledWindow P φ δ := fun x hx => by
    rcases hx with hx | ⟨hx, hr, hi⟩
    · exact hwin x hx
    · exact ⟨(height_pos_and_gauge_pos hadm.1 (P := P) hx).1.le, hborder x hx hr hi⟩
  have hcover : ∀ x, 0 ≤ w x → x ∈ A ∨ x ∈ B := fun x hx => by
    by_cases hin : 0 < (φ x).re ∧ |(φ x).im| < δ
    · exact .inl (.inr ⟨hx, hin.1.le, hin.2.le⟩)
    · rcases not_and_or.1 hin with h | h
      exacts [.inr ⟨hx, .inl (not_lt.1 h)⟩, .inr ⟨hx, .inr (not_lt.1 h)⟩]
  have hA : IsClosed A := (isClosed_le continuous_const hu.continuous).union
    ((isClosed_le continuous_const hw.continuous).inter
      ((isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
        (isClosed_le (Complex.continuous_im.comp hc).abs continuous_const)))
  have hB : IsClosed B := (isClosed_le continuous_const hw.continuous).inter hO
  have hAB : Disjoint A B := Set.disjoint_left.2 fun x hxA ⟨_, hxO⟩ => by
    obtain ⟨-, hr, hi⟩ := hAwin x hxA
    rcases hxO with h | h
    exacts [h.not_gt hr, h.not_gt hi]
  obtain ⟨U, hUo, hAU, hUB⟩ := normal_exists_closure_subset hA hB.isOpen_compl
    hAB.subset_compl_right
  obtain ⟨V, hVo, hBV, hVU⟩ := normal_exists_closure_subset hB isClosed_closure.isOpen_compl
    (subset_compl_comm.1 hUB)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3)
    (n := ⊤) isClosed_closure isClosed_closure
    (Set.disjoint_left.2 fun x hx hx' => hVU hx hx')
  set u' : SphereThree → ℝ := fun x => χ x * u x + (1 - χ x) * w x
  have hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u' :=
    (χ.contMDiff.mul hu).add ((contMDiff_const.sub χ.contMDiff).mul hw)
  have hnearA : ∀ x ∈ A, u =ᶠ[𝓝 x] u' := fun x hx => by
    filter_upwards [hUo.mem_nhds (hAU hx)] with z hz
    simp [u', hχ1 (subset_closure hz)]
  have hnearB : ∀ x ∈ B, w =ᶠ[𝓝 x] u' := fun x hx => by
    filter_upwards [hVo.mem_nhds (hBV hx)] with z hz
    simp [u', hχ0 (subset_closure hz)]
  have hmem : ∀ x, 0 ≤ u' x → x ∈ A ∨ x ∈ B := fun x hx => by
    by_contra! h
    have h1 : u x < 0 := not_le.1 fun hu => h.1 (.inl hu)
    have h2 : w x < 0 := not_le.1 fun hw => (hcover x hw).elim h.1 h.2
    obtain ⟨ha, hb⟩ := hχ x
    simp only [u'] at hx
    rcases ha.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_add, sub_zero, one_mul] at hx; linarith
    · linarith [mul_neg_of_pos_of_neg e h1, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hb) h2.le]
  have hzone : ∀ x, u' x * w x ≤ 0 → x ∈ A ∨ x ∈ B := fun x hx => by
    rcases le_or_gt 0 (w x) with h | h
    · exact hcover x h
    · exact hmem x (by by_contra! h'; exact hx.not_gt (mul_pos_of_neg_of_neg h' h))
  have hderiv : ∀ {f : SphereThree → ℝ} {x}, f =ᶠ[𝓝 x] u' → ∀ v,
      mvfderiv (𝓡 3) u' x v = mvfderiv (𝓡 3) f x v := fun {f x} e v =>
    congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) e.symm.mfderiv_eq
  have hgauge : ∀ x, 0 ≤ u' x → 0 ≤ P.height x ∧ 0 < Piece.cutGauge ψ x := fun x hx => by
    rcases hmem x hx with h | h
    · have hW := hAwin x h
      refine ⟨hW.1, ?_⟩
      rw [(cut_eq_of_mem_window hφ.norm_eq_one hδ (pow_le_one₀ hδ.le hδ₁.le) (P' := P) hW).1]
      exact (doubledGauge_bounds hδ (pow_le_one₀ hδ.le hδ₁.le) hW.2.2).1
    · obtain ⟨h1, h2⟩ := height_pos_and_gauge_pos hadm.1 (P := P) h.1
      exact ⟨h1.le, h2⟩
  obtain ⟨g₀, hg₀, hmin⟩ : ∃ g₀ > (0 : ℝ), ∀ x, 0 ≤ u' x → g₀ < Piece.cutGauge ψ x := by
    rcases ({x | 0 ≤ u' x} : Set SphereThree).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (Set.eq_empty_iff_forall_notMem.1 he x)⟩
    obtain ⟨z, hz, hzmin⟩ := (isClosed_le continuous_const hu'.continuous).isCompact.exists_isMinOn
      hne (Piece.contMDiff_cutGauge hψ.contMDiff).continuous.continuousOn
    exact ⟨Piece.cutGauge ψ z / 2, half_pos (hgauge z hz).2,
      fun x hx => (half_lt_self (hgauge z hz).2).trans_le (hzmin hx)⟩
  have hcomp : connectedComponentIn {x | 0 ≤ u' x} x₀ = connectedComponentIn {x | 0 ≤ u x} x₀ := by
    have hAeq : ∀ x ∈ A, u x = u' x := fun x hx => (hnearA x hx).eq_of_nhds
    have hxA : x₀ ∈ A := .inl hx₀
    refine Subset.antisymm ?_ (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx₀) fun x hx => ?_)
    · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (show 0 ≤ u' x₀ by rw [← hAeq x₀ hxA]; exact hx₀))
        fun x hx => ?_
      have hsplit : connectedComponentIn {x | 0 ≤ u' x} x₀ ⊆ U := by
        refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo hVo
          (Set.disjoint_left.2 fun z h₁ h₂ =>
            hVU (subset_closure h₂) (subset_closure h₁)) (fun z hz => ?_)
          ⟨x₀, mem_connectedComponentIn (show 0 ≤ u' x₀ by rw [← hAeq x₀ hxA]; exact hx₀), hAU hxA⟩
        exact (hmem z (connectedComponentIn_subset {x | 0 ≤ u' x} _ hz :)).imp (hAU ·) (hBV ·)
      have hxU := hsplit hx
      have h := connectedComponentIn_subset _ _ hx
      simp only [mem_ofPred_eq, u', hχ1 (subset_closure hxU), Pi.one_apply, one_mul, sub_self,
        zero_mul, add_zero] at h
      exact h
    · have h := connectedComponentIn_subset _ _ hx
      show 0 ≤ u' x
      rw [← hAeq x (.inl h)]
      exact h
  refine isProductAt_of_frames hφ hδ hδ₁ hψ hadm hcar hg₀ hu' (fun x hx => ?_)
    (fun x hx => ⟨(hgauge x hx).1, hmin x hx⟩) (fun x hx => ?_) (fun x hH hG hm => ?_)
    (fun x hs hx => ?_) (x₀ := x₀) ?_ (hside.trans hcomp.symm) ?_ ?_ hneg hposSign
  · rcases hmem x hx.ge with h | h
    · rw [(hnearA x h).symm.mfderiv_eq]
      exact hu0 x ((hnearA x h).eq_of_nhds.trans hx)
    · rw [(hnearB x h).symm.mfderiv_eq]
      exact (hadm.2 ε ⟨hadm.1, le_rfl⟩).1.regular x ((hnearB x h).eq_of_nhds.trans hx)
  · rcases hmem x hx.le with h | h
    · exact hpos x (by rwa [← (hnearA x h).eq_of_nhds] at hx)
    · exact (height_pos_and_gauge_pos hadm.1 (P := P) h.1).1
  · rcases hzone x hm with h | h
    · rw [← (hnearA x h).eq_of_nhds] at hm
      obtain ⟨v, hv, hv'⟩ := hraise x (hAwin x h) hH hm
      exact ⟨v, by rwa [hderiv (hnearA x h)], hv'⟩
    · rw [← (hnearB x h).eq_of_nhds] at hm
      have h0 : w x = 0 := mul_self_eq_zero.1 (le_antisymm hm (mul_self_nonneg _))
      obtain ⟨v, hv⟩ := (hasFrame_cutHeight hψ.contMDiff hadm h0).1
      exact ⟨v, by rw [hderiv (hnearB x h)]; exact hv.le, hv⟩
  · have hx' : x ∈ A ∨ x ∈ B := hx.elim (fun h => hmem x h.ge) fun h => hzone x h.2.2
    rcases hx' with h | h
    · refine (hframe x hs ?_).congr (hnearA x h)
      rw [(hnearA x h).eq_of_nhds]
      exact hx.imp id fun h' => ⟨hAwin x h, h'.1, h'.2.2⟩
    · refine ((hasFrame_cutHeight hψ.contMDiff hadm ?_).2 hs).congr (hnearB x h)
      rcases hx with hx | ⟨-, -, hm⟩
      · exact (hnearB x h).eq_of_nhds.trans hx
      · rw [← (hnearB x h).eq_of_nhds] at hm
        exact mul_self_eq_zero.1 (le_antisymm hm (mul_self_nonneg _))
  · rw [← (hnearA x₀ (.inl hx₀)).eq_of_nhds]
    exact hx₀
  · rw [hedge, hcomp]
    ext x
    refine and_congr_right fun hx => ?_
    show u x = 0 ↔ u' x = 0
    rw [(hnearA x (.inl (connectedComponentIn_subset {x | 0 ≤ u x} _ hx :))).eq_of_nhds]
  · refine ⟨x₀, hside.ge (mem_connectedComponentIn hx₀), hwin x₀ hx₀⟩

end FloerLinks.Lattice

end
