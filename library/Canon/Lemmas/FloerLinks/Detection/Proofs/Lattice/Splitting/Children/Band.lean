/-
The sign share of the old sheets on the band of a cut parent.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignDirection
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignField
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Refinement
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitFaces
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Assembly
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.SampledStraight

/-!
# The sign share on the band

Sixty four times the sign share of the sheets is a smooth function on the three-sphere.  At a
point of the edge of a rounding where a placed map is near one, a fine vertex is on at most two
coarse planes, so the old sector has a free axis there: the function has absolute value above
one next to one sign, and it grows along the tangents of the band along which the sign of any
model grows, which do not move the map.

## Main definitions

* `FloerLinks.Lattice.roundedSign`: the scaled sign share on the three-sphere.

## Main results

* `FloerLinks.Lattice.eventually_roundedSign_eq`: its local form.
* `FloerLinks.Lattice.IsPlacedSheet.exists_signBand`: its signs and growth on the band.
-/

noncomputable section

open Set Metric Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable (N : ℕ) (κ : ℝ)

/-- Sixty four times the sign share of the sheets, with the value zero at infinity. -/
def roundedSign (sheets : Set Square) (neg : Square → Bool) : SphereThree → ℝ :=
  Function.extend Canon.toSphereThree
    (fun y => 64 * overlapSign κ sheets neg (latticeCoords N y)) fun _ => 0

variable {N κ} {sheets : Set Square} {neg : Square → Bool}

/-- The scaled sign share at a point of space. -/
theorem roundedSign_toSphereThree (y : Space) :
    roundedSign N κ sheets neg (Canon.toSphereThree y) =
      64 * overlapSign κ sheets neg (latticeCoords N y) :=
  Canon.isOpenEmbedding_toSphereThree.injective.extend_apply _ _ y

/-- **The local form.** Near a point in a sector of share above seven eighths the scaled sign
share is that of the sector. -/
theorem eventually_roundedSign_eq (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    {v : Vertex} {o : Octant} {y : Space} (hv : IsNear v (latticeCoords N y))
    (h : 7 / 8 < sectorValue N κ sheets v o y) :
    (fun z => roundedSign N κ sheets neg (Canon.toSphereThree z)) =ᶠ[𝓝 y]
      fun z => 64 * signShare sheets neg v o (magnified N κ v z) := by
  filter_upwards [((contDiff_latticeCoords N).continuous.tendsto y).eventually
    (eventually_overlapSign_eq (neg := neg) (o := o) hκ hκ₁ hac hv h)] with z hz
  rw [roundedSign_toSphereThree, hz]
  rfl

/-- **The scaled sign share is smooth.** -/
theorem contMDiff_roundedSign (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (roundedSign N κ sheets neg) := by
  obtain ⟨r, hr⟩ := exists_radius_of_sectorValue_lt_one (κ := κ) hN hfin
  have hzero : ∀ y : Space, r < ‖y‖ →
      roundedSign N κ sheets neg (Canon.toSphereThree y) = 0 := fun y hy => by
    have hone : sectorValue N κ sheets (vertexNear N y) (octantOf N y) y = 1 :=
      le_antisymm (sectorFun_le_one _) (not_lt.1 fun h => hy.not_ge (hr y h))
    refine (eventually_roundedSign_eq (neg := neg) hκ hκ₁ hac (v := vertexNear N y)
      (o := octantOf N y) (isNear_nearestVertex _) (by rw [hone]; norm_num)).eq_of_nhds.trans ?_
    rw [signShare_eq_zero_of_eq_one (hac _) hone, mul_zero]
  intro x
  by_cases hx : x = SphereThree.northPole
  · subst hx
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((isCompact_closedBall (0 : Space) r).image
      Canon.continuous_toSphereThree).isClosed.isOpen_compl.mem_nhds
        fun ⟨z, _, hz⟩ => Canon.toSphereThree_ne_northPole z hz] with z hz
    by_cases hne : z = SphereThree.northPole
    · rw [hne, roundedSign, Function.extend_apply' _ _ _ fun ⟨y, hy⟩ =>
        Canon.toSphereThree_ne_northPole y hy]
    · obtain ⟨y, rfl⟩ : z ∈ range Canon.toSphereThree := by
        rw [Canon.range_toSphereThree]
        exact hne
      exact hzero y (lt_of_not_ge fun h => hz ⟨y, by simpa using h, rfl⟩)
  · have hg : ContDiff ℝ ∞ fun y : Space => 64 * overlapSign κ sheets neg (latticeCoords N y) :=
      contDiff_const.mul ((contDiff_overlapSign hκ hκ₁ hac).comp (contDiff_latticeCoords N))
    refine (hg.contMDiff.contMDiffAt.comp x (Canon.contMDiffOn_ofSphereThree.contMDiffAt
      (isOpen_compl_singleton.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    conv_lhs => rw [← Canon.toSphereThree_ofSphereThree hz]
    rw [roundedSign_toSphereThree]
    rfl

/-- Pure points have shares of one sign. -/
theorem isShareOfSign_iff_isPureAt {L : Layout} {v : Vertex} {o : Octant} {y : Space}
    (hv : vertexNear N y = v) (hs : SameSector L.sheets v o (octantOf N y)) (b : Bool) :
    IsShareOfSign L.sheets L.neg v o (magnified N κ v y) (if b then -1 else 1) ↔
      IsPureAt N κ L y b := by
  subst hv
  refine ⟨fun h a r ha he h₁ h₂ => ?_, fun h a r ha he h₁ h₂ => ?_⟩
  · have := h a r (hs.trans ha) he h₁ h₂
    simp only [faceUnit] at this
    cases b <;> by_cases hn : IsNegFace L.sheets L.neg (vertexNear N y) a r <;>
      simp [hn] at this ⊢ <;> norm_num at this
  · have := h a r (hs.symm.trans ha) he h₁ h₂
    simp only [faceUnit]
    cases b <;> simp_all

variable {M : ℕ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- At a fine vertex the sector of a subdivided layout is planar across an axis off the coarse
planes. -/
theorem isPlanarAt_refined (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w) (y : Space)
    {A B C : Plane} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hC : ¬OnCoarse M (vertexNear (N * M) y) C) :
    IsPlanarAt (L.refined M).sheets (L.refined M).neg (vertexNear (N * M) y)
      (octantOf (N * M) y) A B C := by
  have hext : L.IsExtension (L.refined M) M (cubeOf N y) := isExtension_refined hM
  have hC' : ¬(M : ℤ) ∣ normalCoord C (vertexNear (N * M) y) := by cases C <;> exact hC
  have hkey := fun a (r : Plane)
      (ha : SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y) a) =>
    exposed_and_neg_over_iff hext (.inr rfl) (y := y) (p := r) (isOver_vertexNear hM y)
      ((sameSector_octantOf_iff hext hac (.inr rfl) a).1 ha)
  refine ⟨hAB, hAC, hBC, fun a ha he => hC' ((hkey a C ha).1.1 he).1, fun a r ha _ => ?_⟩
  have ha' : SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y)
      (a.flip C) := by
    rw [sameSector_octantOf_iff hext hac (.inr rfl), overOctant_flip_of_not_dvd hC']
    exact (sameSector_octantOf_iff hext hac (.inr rfl) a).1 ha
  rw [(hkey _ r ha).2, (hkey _ r ha').2, overOctant_flip_of_not_dvd hC']

/-- A differential in magnified coordinates is one in space. -/
theorem fderiv_comp_magnified {G : ℝ × ℝ × ℝ → ℝ} {v : Vertex} {y : Space}
    (hG : DifferentiableAt ℝ G (magnified N κ v y)) (w : Space) :
    fderiv ℝ (fun z => G (magnified N κ v z)) y w =
      fderiv ℝ G (magnified N κ v y) (κ⁻¹ • latticeCoords N w) := by
  obtain ⟨T, hT, hd⟩ := exists_hasFDerivAt_magnified (N := N) (κ := κ) v y
  rw [fderiv_fun_comp y hG hd.differentiableAt, hd.fderiv, ContinuousLinearMap.comp_apply, hT]

/-- Magnifications about a vertex by inverse factors are inverse. -/
theorem magnifyAt_inv_magnifyAt {k : ℝ} (hk : k ≠ 0) (v : Vertex) (p : ℝ × ℝ × ℝ) :
    magnifyAt k⁻¹ v (magnifyAt k v p) = p :=
  ext_pointCoord fun r => by
    simp only [magnifyAt, pointCoord_ofCoord, add_sub_cancel_left, div_inv_eq_mul,
      div_mul_cancel₀ _ hk, add_sub_cancel]

/-- A sector with a share below one has an exposed face. -/
theorem exists_exposed_of_sectorFun_lt_one {v : Vertex} {o : Octant} {p : ℝ × ℝ × ℝ}
    (h : sectorFun sheets v o p < 1) :
    ∃ a r, SameSector sheets v o a ∧ IsExposed sheets v a r := by
  by_contra! hno
  have hflip : ∀ b r, SameSector sheets v o b → SameSector sheets v o (b.flip r) := fun b r hb =>
    hb.trans (SameSector.flip (hno b r hb))
  have hall : ∀ b, SameSector sheets v o b := by
    have h₀ : SameSector sheets v o o := .refl
    have h₁ := hflip _ .yz h₀
    have h₂ := hflip _ .xz h₀
    have h₃ := hflip _ .xz h₁
    have h₄ := hflip _ .xy h₀
    have h₅ := hflip _ .xy h₁
    have h₆ := hflip _ .xy h₂
    have h₇ := hflip _ .xy h₃
    intro ⟨b₁, b₂, b₃⟩
    obtain ⟨o₁, o₂, o₃⟩ := o
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases o₁ <;> cases o₂ <;> cases o₃ <;>
      simp only [Octant.flip, Bool.not_true, Bool.not_false] at * <;> assumption
  refine h.ne ?_
  rw [sectorFun, ← sum_octantWeight v p]
  exact Finset.sum_congr (Finset.eq_univ_of_forall fun b => mem_sector.2 (hall b)) fun _ _ => rfl

/-- A map to the circle whose imaginary part stands still along a vector stands still along it
where its real part is not zero. -/
theorem fderiv_eq_zero_of_im {f : Space → ℂ} {U : Set Space} (hU : IsOpen U) {y w : Space}
    (hy : y ∈ U) (hn : ∀ z ∈ U, ‖f z‖ = 1) (hd : DifferentiableAt ℝ f y) (hre : (f y).re ≠ 0)
    (him : fderiv ℝ (fun z => (f z).im) y w = 0) : fderiv ℝ f y w = 0 := by
  set D := fderiv ℝ f y w with hD
  have hre' : HasFDerivAt (fun z => (f z).re) (Complex.reCLM.comp (fderiv ℝ f y)) y :=
    Complex.reCLM.hasFDerivAt.comp y hd.hasFDerivAt
  have him' : HasFDerivAt (fun z => (f z).im) (Complex.imCLM.comp (fderiv ℝ f y)) y :=
    Complex.imCLM.hasFDerivAt.comp y hd.hasFDerivAt
  have hDim : D.im = 0 := by
    rw [him'.fderiv] at him
    exact him
  have h1 : HasFDerivAt (fun z => (f z).re * (f z).re + (f z).im * (f z).im) _ y :=
    (hre'.mul hre').add (him'.mul him')
  have hconst := congrArg (fun T : Space →L[ℝ] ℝ => T w) (h1.unique
    ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq ((hU.eventually_mem hy).mono fun z hz => by
      simp only [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn z hz, one_pow])))
  simp [← hD, hDim] at hconst
  refine Complex.ext ?_ hDim
  rw [Complex.zero_re]
  exact hconst.resolve_left hre

/-- A magnified vector along an axis. -/
theorem pointCoord_smul_latticeCoords (s : ℝ) (q : Plane) (w : Space) :
    pointCoord q (s • latticeCoords N w) = s * (w (axisIndex q) * N) := by
  cases q <;> rfl

/-- The points at the share fifteen sixteenths of the square about a fine vertex are on the edge
of a model, at that vertex. -/
theorem mem_edge_of_inSquare (hN : 0 < N) (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    {κ : ℝ} (hκ : 0 < κ) (hκM : κ * M ≤ 1)
    {e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (hm : IsModel N κ L c₀ P e') {y : Space}
    (hy : y ∈ roundedPart N κ L.sheets c₀) {A B C : Plane} (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) (q : ℝ × ℝ × ℝ)
    (hq : InSquare (vertexNear (N * M) y) A B C
      (magnified (N * M) (κ * M) (vertexNear (N * M) y) y) q)
    (hF : sectorFun (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y) q = 15 / 16) :
    e'.symm (Canon.toSphereThree
        (latticeSpace (N * M) (magnifyAt (κ * M : ℝ)⁻¹ (vertexNear (N * M) y) q))) ∈ P.edge ∧
      vertexNear (N * M) (latticeSpace (N * M) (magnifyAt (κ * M : ℝ)⁻¹ (vertexNear (N * M) y) q)) =
        vertexNear (N * M) y ∧
      SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y)
        (octantOf (N * M)
          (latticeSpace (N * M) (magnifyAt (κ * M : ℝ)⁻¹ (vertexNear (N * M) y) q))) := by
  set v := vertexNear (N * M) y with hv
  set o := octantOf (N * M) y with ho
  set k := κ * (M : ℝ) with hk
  have hκ₁ : κ ≤ 1 := (le_mul_of_one_le_right hκ.le (by exact_mod_cast hM)).trans hκM
  have hk0 : 0 < k := mul_pos hκ (by exact_mod_cast hM)
  have hNM : 0 < N * M := Nat.mul_pos hN hM
  obtain ⟨hqC, hqA, hqB⟩ := hq
  set y' := latticeSpace (N * M) (magnifyAt k⁻¹ v q) with hy'
  have hinv : magnified (N * M) k v y' = q := by
    rw [show magnified (N * M) k v y' = magnifyAt k v (latticeCoords (N * M) y') from rfl,
      hy', latticeCoords_latticeSpace hNM]
    refine ext_pointCoord fun r => ?_
    simp [magnifyAt, hk0.ne']
  have hcrd : ∀ r, y' (axisIndex r) * ((N * M : ℕ) : ℝ) =
      normalCoord r v + k * (pointCoord r q - normalCoord r v) := fun r => by
    rw [← pointCoord_latticeCoords r y', show latticeCoords (N * M) y' = magnifyAt k⁻¹ v q from
      latticeCoords_latticeSpace hNM _, magnifyAt, pointCoord_ofCoord, div_inv_eq_mul, mul_comm k]
  have hvy' : vertexNear (N * M) y' = v := ext_normalCoord fun r => by
    rw [normalCoord_vertexNear, hcrd]
    have hsmall : |pointCoord r q - normalCoord r v| ≤ 1 / 4 →
        ⌊(normalCoord r v : ℝ) + k * (pointCoord r q - normalCoord r v) + 1 / 2⌋ =
          normalCoord r v := fun h => by
      obtain ⟨h₁, h₂⟩ := abs_le.1 h
      rw [Int.floor_eq_iff]
      constructor <;> nlinarith
    rcases plane_cases hAB hAC hBC r with rfl | rfl | rfl
    · exact hsmall hqA
    · exact hsmall hqB
    · rw [hqC, magnified_sub, mul_div_cancel₀ _ hk0.ne', add_sub_cancel,
        ← normalCoord_vertexNear]
  have hnear : IsNear v (latticeCoords (N * M) y') := hvy' ▸ isNear_nearestVertex _
  have hF' : sectorValue (N * M) k (L.refined M).sheets v o y' = 15 / 16 := by
    rw [sectorValue, hinv, hF]
  obtain ⟨a, ha, hsa⟩ := exists_sameSector_of_mem_closedCube (o := o) hk0 hκM hnear
    (by rw [hF']; norm_num) (mem_closedCube_cubeOf (N * M) y')
  obtain rfl : a = octantOf (N * M) y' :=
    octantCube_injective v (ha.trans (by rw [cubeOf, hvy']))
  have hreg : SameRegion L.sheets (cubeOf N y) (cubeOf N y') := by
    have h' := (Layout.sameRegion_refined_iff hM).1 hsa.sameRegion
    rwa [show octantCube v o = cubeOf (N * M) y from rfl, ha, coarseCube_cubeOf hM,
      coarseCube_cubeOf hM] at h'
  have hext' : L.IsExtension (L.refined M) M (cubeOf N y') := isExtension_refined hM
  have hcoarse : sectorValue N κ L.sheets (vertexNear N y') (octantOf N y') y' = 15 / 16 := by
    rw [← (sectorValue_refine hext' hac hκ hκM (.inr rfl)).eq_of_nhds, hvy',
      sectorValue_eq_of_sameSector hsa, hF']
  have hfr := (toSphereThree_mem_frontier_roundedSide_iff hac hκ hκ₁).2
    ((mem_frontier_roundedPart_iff (c₀ := c₀) hN hac hκ hκ₁).2
      ⟨⟨hy.1.trans hreg, hcoarse.ge⟩, hcoarse⟩)
  obtain ⟨x, hx, hxe⟩ := hm.edge.ge hfr
  exact ⟨by rwa [← hxe, e'.symm_apply_apply], hvy', hsa⟩

/-- **The sign of a model has the signs of the faces across a band.**  At a point of the edge
whose fine vertex is off the coarse planes on `C`, the sign of a model, read in fine magnified
coordinates, has the signs of the faces on the square about the vertex. -/
theorem hasFaceSigns_model (hN : 0 < N) (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    {κ : ℝ} (hκ : 0 < κ) (hκM : κ * M ≤ 1)
    {e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (hm : IsModel N κ L c₀ P e') {y : Space}
    (hy : y ∈ roundedPart N κ L.sheets c₀) {A B C : Plane} (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) (hC : ¬OnCoarse M (vertexNear (N * M) y) C) :
    HasFaceSigns (L.refined M).sheets (L.refined M).neg (vertexNear (N * M) y)
      (octantOf (N * M) y) A B C (magnified (N * M) (κ * M) (vertexNear (N * M) y) y)
      (fun q => P.sign (e'.symm (Canon.toSphereThree
        (latticeSpace (N * M) (magnifyAt (κ * M)⁻¹ (vertexNear (N * M) y) q))))) := by
  set v := vertexNear (N * M) y with hv
  set o := octantOf (N * M) y with ho
  set k := κ * (M : ℝ) with hk
  have hκ₁ : κ ≤ 1 := (le_mul_of_one_le_right hκ.le (by exact_mod_cast hM)).trans hκM
  have hk0 : 0 < k := mul_pos hκ (by exact_mod_cast hM)
  have hNM : 0 < N * M := Nat.mul_pos hN hM
  have hext : L.IsExtension (L.refined M) M (cubeOf N y) := isExtension_refined hM
  have hacM : ∀ w, IsAcuteAt (L.refined M).sheets w := fun w =>
    (hac _).refine hM (Layout.mem_refined hM)
  have hplanar := isPlanarAt_refined (L := L) hM hac y hAB hAC hBC hC
  set T₀ : Space → ℝ := fun z => P.sign (e'.symm (Canon.toSphereThree z)) with hT₀
  have hT₀s : ContDiff ℝ ∞ T₀ :=
    ((P.contMDiff_sign.comp e'.symm.contMDiff).comp Canon.contMDiff_toSphereThree).contDiff
  set ψ : ℝ × ℝ × ℝ → Space := fun q => latticeSpace (N * M) (magnifyAt k⁻¹ v q) with hψ
  have hψs : ContDiff ℝ ∞ ψ := contDiff_latticeSpace.comp (contDiff_magnifyAt _ _)
  have hGd : ∀ q, DifferentiableAt ℝ (T₀ ∘ ψ) q := fun q =>
    ((hT₀s.comp hψs).differentiable (by simp)) q
  have hT := hplanar.hasFaceSigns_signShare (p := magnified (N * M) k v y) (hacM v)
  have hinv : ∀ q, magnified (N * M) k v (ψ q) = q := fun q => by
    rw [show magnified (N * M) k v (ψ q) = magnifyAt k v (latticeCoords (N * M) (ψ q)) from rfl,
      hψ, latticeCoords_latticeSpace hNM]
    refine ext_pointCoord fun r => ?_
    simp [magnifyAt, hk0.ne']
  have hinv' : ∀ z, ψ (magnified (N * M) k v z) = z := fun z => by
    rw [hψ, show magnified (N * M) k v z = magnifyAt k v (latticeCoords (N * M) z) from rfl]
    refine Eq.trans (congrArg _ (ext_pointCoord fun r => ?_))
      (latticeSpace_latticeCoords hNM z)
    simp [magnifyAt, hk0.ne']
  have hpt : ∀ q, InSquare v A B C (magnified (N * M) k v y) q →
      sectorFun (L.refined M).sheets v o q = 15 / 16 →
        e'.symm (Canon.toSphereThree (ψ q)) ∈ P.edge ∧ vertexNear (N * M) (ψ q) = v ∧
        SameSector (L.refined M).sheets v o (octantOf (N * M) (ψ q)) := fun q =>
    mem_edge_of_inSquare hN hM hac hκ hκM hm hy hAB hAC hBC q
  have hpure : ∀ q b, InSquare v A B C (magnified (N * M) k v y) q →
      sectorFun (L.refined M).sheets v o q = 15 / 16 →
      (IsShareOfSign (L.refined M).sheets (L.refined M).neg v o q (if b then -1 else 1) ↔
        IsPureAt N κ L (ψ q) b) := fun q b hq hF => by
    obtain ⟨-, hvy', hsa⟩ := hpt q hq hF
    rw [← isPureAt_refine_iff (isExtension_refined (c₀ := cubeOf N y) hM) hac hκ hκM (.inr rfl),
      ← isShareOfSign_iff_isPureAt hvy' hsa, hinv]
  refine ⟨fun q _ => hGd q, fun q hq hF hs => ?_, fun q hq hF hs => ?_,
    fun q hq hF hn hp u hu h0 => ?_⟩
  · exact hm.sign_neg _ (hpt q hq hF).1 _ (e'.apply_symm_apply _).symm
      ((hpure q true hq hF).1 hs)
  · exact hm.sign_pos _ (hpt q hq hF).1 _ (e'.apply_symm_apply _).symm
      ((hpure q false hq hF).1 hs)
  · obtain ⟨hedge, hvy', hsa⟩ := hpt q hq hF
    obtain ⟨w, hw, hwF, hwT, -⟩ := hm.transverse _ hedge _ (e'.apply_symm_apply _).symm
      (fun h => hn ((hpure q true hq hF).2 h)) fun h => hp ((hpure q false hq hF).2 h)
    set u' := k⁻¹ • latticeCoords (N * M) w with hu'
    have hover : ∀ r, w (axisIndex r) ≠ 0 → IsInOverlap N κ (ψ q) r := fun r hr =>
      by_contra fun h => hr (hw r h)
    have hGu : fderiv ℝ (T₀ ∘ ψ) q u' = fderiv ℝ T₀ (ψ q) w := by
      have h := fderiv_comp_magnified (N := N * M) (κ := k) (v := v) (y := ψ q) (hGd _) w
      simp only [Function.comp_apply, hinv'] at h
      rw [h, hinv]
    have hcomp : ∀ r, w (axisIndex r) = 0 → pointCoord r u' = 0 := fun r hr => by
      rw [hu', pointCoord_smul_latticeCoords, hr, zero_mul, mul_zero]
    have hin : ∀ r, pointCoord r u' ≠ 0 → |pointCoord r q - normalCoord r v| < 1 / 4 :=
      fun r hr => by
        have h := isInOverlap_refine (isExtension_refined (L := L) (c₀ := c₀) hM) hκ hκM
          (hover r fun e => hr (hcomp r e))
        rwa [IsInOverlap, hvy', hinv] at h
    have hu'T : IsLevelTangent (L.refined M).sheets v o A B C q u' := by
      refine ⟨hcomp C (by_contra fun hne => ?_), fun e0 => ?_, ?_, hin A, hin B⟩
      · have hd : ¬(M : ℤ) ∣ normalCoord C (vertexNear (N * M) (ψ q)) := by
          rw [hvy']; cases C <;> exact hC
        have hqr := quarter_lt_abs hκ hκM hM hd
        have ho' := hover C hne
        unfold IsInOverlap at ho'
        rw [magnified_sub, abs_lt] at ho'
        split_ifs at hqr <;> linarith
      · rw [e0, map_zero] at hGu
        exact hwT.ne hGu
      · rw [← (sectorValue_refine (isExtension_refined (c₀ := c₀) hM) hac hκ hκM
          (.inr rfl)).fderiv_eq, hvy', fderiv_sectorValue, hinv] at hwF
        rwa [show sectorFun (L.refined M).sheets v (octantOf (N * M) (ψ q)) =
          sectorFun (L.refined M).sheets v o from funext fun x => by
            rw [sectorFun, sectorFun, sector_eq_of_sameSector hsa]] at hwF
    set t := fderiv ℝ (signShare (L.refined M).sheets (L.refined M).neg v o) q u /
      fderiv ℝ (signShare (L.refined M).sheets (L.refined M).neg v o) q u' with ht
    have hne' := hT.regular q hq hF hn hp u' hu'T
    by_cases heq : u = t • u'
    · rw [heq, map_smul, smul_eq_mul, mul_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact hu.2.1 (by rw [heq, h0, zero_smul])
      · exact hwT.ne' (hGu.symm.trans h0)
    · obtain ⟨hC₁, -, hF₁, hA₁, hB₁⟩ := hu
      obtain ⟨hC₂, -, hF₂, hA₂, hB₂⟩ := hu'T
      have hsub : ∀ r, pointCoord r (u - t • u') = pointCoord r u - t * pointCoord r u' :=
        fun r => by cases r <;> rfl
      refine hT.regular q hq hF hn hp _ ⟨by rw [hsub, hC₁, hC₂, mul_zero, sub_zero],
        sub_ne_zero.2 heq, by rw [map_sub, map_smul, hF₁, hF₂, smul_zero, sub_zero],
        fun hne => ?_, fun hne => ?_⟩ ?_
      · by_cases h' : pointCoord A u = 0
        · exact hA₂ fun e0 => hne (by rw [hsub, h', e0, mul_zero, sub_zero])
        · exact hA₁ h'
      · by_cases h' : pointCoord B u = 0
        · exact hB₂ fun e0 => hne (by rw [hsub, h', e0, mul_zero, sub_zero])
        · exact hB₁ h'
      · rw [map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hne', sub_self]

/-- The tangents of a height with a rounding as side are tangents of the level of the share. -/
theorem fderiv_sectorValue_eq_zero_of_height {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w) {H : SphereThree → ℝ}
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hH0 : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    (hside : {x | 0 ≤ H x} = roundedSide N κ L.sheets c₀) {y w : Space}
    (hy : y ∈ roundedPart N κ L.sheets c₀)
    (hU : sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y = 15 / 16)
    (hHy : H (Canon.toSphereThree y) = 0)
    (hwH : fderiv ℝ (fun z => H (Canon.toSphereThree z)) y w = 0) :
    fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 := by
  set U := fun z => sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) z - 15 / 16
  have hHs : ContDiff ℝ ∞ fun z => H (Canon.toSphereThree z) :=
    (hH.comp Canon.contMDiff_toSphereThree).contDiff
  have hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => H (Canon.toSphereThree z)) y ≠ 0 := by
    intro hd
    rw [mfderiv_eq_fderiv] at hd
    refine hH0 _ hHy (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        pushForward y).toLinearMap)).1 (Canon.mfderiv_toSphereThree_injective y) v
    show mvfderiv (𝓡 3) H (Canon.toSphereThree y) (pushForward y u) = 0
    rw [← fderiv_comp_toSphereThree hH]
    exact congrArg (fun D : Space →L[ℝ] ℝ => D u) hd
  have hUs : ContDiff ℝ ∞ U := contDiff_sectorValue.sub contDiff_const
  obtain ⟨c, -, hc⟩ := Canon.Chartwise.exists_nonneg_smul_fderiv_eq
    (f := fun z => H (Canon.toSphereThree z)) (g := U) (y := y)
    ((hHs.differentiable (by simp)) y).mdifferentiableAt
    ((hUs.differentiable (by simp)) y).mdifferentiableAt
    hHy (sub_eq_zero.2 hU) hreg ((eventually_mem_roundedPart_iff hac hκ hκ₁ hy).mono
      fun z hz hpos => sub_nonneg.2 (hz.1.1
        ((toSphereThree_mem_roundedSide_iff hac hκ hκ₁).1 (hside.le (show
          Canon.toSphereThree z ∈ {x | 0 ≤ H x} from hpos.le)))))
  rw [chartAt_self_eq] at hc
  change fderiv ℝ U y = c • fderiv ℝ (fun z => H (Canon.toSphereThree z)) y at hc
  have := congrArg (fun D : Space →L[ℝ] ℝ => D w) hc
  simpa [U, fderiv_sub_const, hwH] using this

/-- **The band of a cut parent.**  In fine samplings, at a point of the edge of a model where the
map is near one, the scaled sign share of the subdivided old sheets is below minus one or above
one next to one sign and grows along the tangents of the band along which the sign of the model
grows, and the map does not move along them. -/
theorem IsPlacedSheet.exists_signBand (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ∃ γ : ℝ, 0 < γ ∧ HoldsForFineSamplings N L c₀ g fun M _R _δ _l =>
      ∀ κ' : ℝ, 0 < κ' → κ' * M ≤ 1 → ∀ e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
        IsModel N κ' L c₀ P e' → ∀ H : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H →
        (∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) →
        {x | 0 ≤ H x} = roundedSide N κ' L.sheets c₀ →
        let σ := roundedSign (N * M) (κ' * M) (L.refined M).sheets (L.refined M).neg
        ∀ y, H (Canon.toSphereThree y) = 0 → Complex.normSq (g y - 1) < γ →
          (IsPureAt (N * M) (κ' * M) (L.refined M) y true → σ (Canon.toSphereThree y) < -1) ∧
          (IsPureAt (N * M) (κ' * M) (L.refined M) y false → 1 < σ (Canon.toSphereThree y)) ∧
          (¬IsPureAt N κ' L y true → ¬IsPureAt N κ' L y false →
            ∀ w : Space, (∀ p, ¬IsInOverlap N κ' y p → w (axisIndex p) = 0) →
              fderiv ℝ (fun z => H (Canon.toSphereThree z)) y w = 0 →
              0 < fderiv ℝ (fun z => P.sign (e'.symm (Canon.toSphereThree z))) y w →
              0 < fderiv ℝ (fun z => σ (Canon.toSphereThree z)) y w ∧ fderiv ℝ g y w = 0) := by
  obtain ⟨γ₀, hγ₀, R₀, hstraight⟩ := h.straight_near_line hN hac
  refine ⟨min γ₀ (1 / 2), lt_min hγ₀ (by norm_num), R₀, fun R hR => ?_⟩
  obtain ⟨δ₀, hδ₀, hstraight⟩ := hstraight R hR
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, hstraight⟩ := hstraight δ hδ
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨M₀, hstraight⟩ := hstraight ε hε
  refine ⟨M₀, fun M hMM l hl₁ hl₂ hgood κ hκ hκM e' hm H hH hH0 hside => ?_⟩
  intro σ y hHy hgauge
  have hM : 0 < M := hgood.pos
  have hκ₁ : κ ≤ 1 := (le_mul_of_one_le_right hκ.le (by exact_mod_cast hM)).trans hκM
  have hk0 : 0 < κ * M := mul_pos hκ (by exact_mod_cast hM)
  have hNM : 0 < N * M := Nat.mul_pos hN hM
  set v := vertexNear (N * M) y with hv
  set o := octantOf (N * M) y with ho
  have hacM : ∀ w, IsAcuteAt (L.refined M).sheets w := fun w =>
    (hac _).refine hM (Layout.mem_refined hM)
  -- the point is on the level in both lattices
  have hy : y ∈ roundedPart N κ L.sheets c₀ :=
    (toSphereThree_mem_roundedSide_iff hac hκ hκ₁).1 (hside.le hHy.ge)
  have hU : sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y = 15 / 16 := by
    have hcs : Canon.Chartwise.IsCompactSide H :=
      ⟨hH, hH0, (isClosed_le continuous_const hH.continuous).isCompact⟩
    refine ((mem_frontier_roundedPart_iff hN hac hκ hκ₁).1
      ((toSphereThree_mem_frontier_roundedSide_iff (c₀ := c₀) hac hκ hκ₁).1 ?_)).2
    rw [← hside, frontier, (isClosed_le continuous_const hH.continuous).closure_eq,
      hcs.interior_eq]
    exact ⟨show 0 ≤ H _ from hHy.ge, fun h' => (show 0 < H _ from h').ne' hHy⟩
  have hrefine := sectorValue_refine (N := N) (y := y)
    (isExtension_refined (c₀ := c₀) hM) hac hκ hκM (.inr rfl)
  have hF : sectorFun (L.refined M).sheets v o (magnified (N * M) (κ * M) v y) = 15 / 16 :=
    hrefine.eq_of_nhds.trans hU
  have hloc := eventually_roundedSign_eq (neg := (L.refined M).neg) hk0 hκM hacM
    (v := v) (o := o) (y := y) (isNear_nearestVertex _) (by rw [sectorValue, hF]; norm_num)
  -- the fine vertex is on one or two coarse planes
  have hg1 : Complex.normSq (g y - 1) < γ₀ := hgauge.trans_le (min_le_left _ _)
  have hopen : y ∈ openRegion N L.sheets c₀ := roundedPart_subset_openRegion hac hκ hκ₁ hy
  obtain ⟨a, p, ha, hap⟩ := exists_exposed_of_sectorFun_lt_one
    (show sectorFun (L.refined M).sheets v o (magnified (N * M) (κ * M) v y) < 1 by
      rw [hF]; norm_num)
  have hon : OnCoarse M v p := Layout.onCoarse_of_isExposed hM hap
  obtain ⟨C, hC⟩ : ∃ C, ¬OnCoarse M v C := by
    by_contra! hall
    obtain ⟨r, -, -, hr, -⟩ := hstraight M hMM l hl₁ hl₂ hgood y hopen v o a p .xy .xz
      (mem_closedCube_cubeOf (N * M) y) ha hap (by decide) (hall _) (hall _) hg1
    exact hr (hall r)
  obtain ⟨B, hpB, hCB⟩ := exists_plane_ne p C
  have hpC : p ≠ C := fun e0 => hC (e0 ▸ hon)
  have hplanar := isPlanarAt_refined (L := L) hM hac y hpB hpC hCB.symm hC
  have hpb : ∀ b, IsShareOfSign (L.refined M).sheets (L.refined M).neg v o
      (magnified (N * M) (κ * M) v y) (if b then -1 else 1) ↔
        IsPureAt (N * M) (κ * M) (L.refined M) y b := fun b =>
    isShareOfSign_iff_isPureAt rfl .refl b
  have hσy : σ (Canon.toSphereThree y) =
      64 * signShare (L.refined M).sheets (L.refined M).neg v o
        (magnified (N * M) (κ * M) v y) := hloc.eq_of_nhds
  refine ⟨fun hp => ?_, fun hp => ?_, fun hn hp w hw hwH hwT => ?_⟩
  · linarith [hplanar.signShare_le_of_sign (hacM v) hF ((hpb true).2 hp)]
  · linarith [hplanar.le_signShare_of_sign (hacM v) hF ((hpb false).2 hp)]
  -- the vector is a tangent of the level
  have hwU := fderiv_sectorValue_eq_zero_of_height hκ hκ₁ hac hH hH0 hside hy hU hHy hwH
  have hwon : ∀ r, ¬OnCoarse M v r → w (axisIndex r) = 0 := fun r hr => hw r fun hov => by
    have hd : ¬(M : ℤ) ∣ normalCoord r (vertexNear (N * M) y) := by
      cases r <;> exact hr
    have hqr := quarter_lt_abs hκ hκM hM hd
    unfold IsInOverlap at hov
    rw [magnified_sub, abs_lt] at hov
    split_ifs at hqr <;> linarith
  set u := (κ * (M : ℝ))⁻¹ • latticeCoords (N * M) w with hu
  have huC : pointCoord C u = 0 := by
    rw [hu, pointCoord_smul_latticeCoords, hwon C hC, zero_mul, mul_zero]
  have hlevel : fderiv ℝ (sectorFun (L.refined M).sheets v o)
      (magnified (N * M) (κ * M) v y) u = 0 := by
    rw [← fderiv_sectorValue, hrefine.fderiv_eq, hwU]
  have hnS : ¬IsShareOfSign (L.refined M).sheets (L.refined M).neg v o
      (magnified (N * M) (κ * M) v y) (-1) := fun hs => hn
    ((isPureAt_refine_iff (isExtension_refined (c₀ := c₀) hM) hac hκ hκM (.inr rfl) true).1
      ((hpb true).1 hs))
  have hpS : ¬IsShareOfSign (L.refined M).sheets (L.refined M).neg v o
      (magnified (N * M) (κ * M) v y) 1 := fun hs => hp
    ((isPureAt_refine_iff (isExtension_refined (c₀ := c₀) hM) hac hκ hκM (.inr rfl) false).1
      ((hpb false).1 hs))
  have hA := hplanar.abs_lt_of_mixed (hacM v) hF hnS hpS
  have hB := hplanar.swap.abs_lt_of_mixed (hacM v) hF hnS hpS
  have hsign := hasFaceSigns_model hN hM hac hκ hκM hm hy hpB hpC hCB.symm hC
  have hG : fderiv ℝ (fun q => P.sign (e'.symm (Canon.toSphereThree
      (latticeSpace (N * M) (magnifyAt (κ * M : ℝ)⁻¹ v q)))))
      (magnified (N * M) (κ * M) v y) u =
        fderiv ℝ (fun z => P.sign (e'.symm (Canon.toSphereThree z))) y w := by
    rw [← fderiv_comp_magnified
      (hsign.differentiable _ ⟨rfl, hA.le, hB.le⟩) w]
    congr 2
    funext z
    congr
    exact (congrArg _ (magnifyAt_inv_magnifyAt hk0.ne' v (latticeCoords (N * M) z))).trans
      (latticeSpace_latticeCoords hNM z)
  have hgrow : 0 < fderiv ℝ (signShare (L.refined M).sheets (L.refined M).neg v o)
      (magnified (N * M) (κ * M) v y) u :=
    (hplanar.fderiv_pos_iff_signShare_pos (hacM v) hsign hF hnS hpS hA hB huC hlevel).1
      (hG.symm ▸ hwT)
  refine ⟨?_, ?_⟩
  · rw [hloc.fderiv_eq, fderiv_comp_magnified
      ((contDiff_signShare.differentiable (by simp)).differentiableAt.const_mul 64),
      fderiv_const_mul ((contDiff_signShare.differentiable (by simp)).differentiableAt),
      smul_apply, smul_eq_mul]
    exact mul_pos (by norm_num) hgrow
  -- the vector has two coarse axes, along which the map is still
  by_cases hBon : OnCoarse M v B
  · obtain ⟨r, hrp, hrB, -, -, hzero⟩ := hstraight M hMM l hl₁ hl₂ hgood y hopen v o a p p B
      (mem_closedCube_cubeOf (N * M) y) ha hap hpB hon hBon hg1
    have hrC : r = C :=
      ((plane_cases hpB hpC hCB.symm r).resolve_left hrp).resolve_left hrB
    have him : fderiv ℝ (fun z => (g z).im) y w = 0 := by
      rw [fderiv_im_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : q = C
      · rw [hq, hwon C hC, zero_mul]
      · rw [hzero q (hrC ▸ hq), mul_zero]
    refine fderiv_eq_zero_of_im (isOpen_openRegion hac) hopen h.norm_eq_one
      ((h.contDiffOn.differentiableOn (by simp)).differentiableAt
        ((isOpen_openRegion hac).mem_nhds hopen)) ?_ him
    have hsq : Complex.normSq (g y) = 1 := by
      rw [Complex.normSq_eq_norm_sq, h.norm_eq_one y hopen, one_pow]
    have h2 := hgauge.trans_le (min_le_right γ₀ (1 / 2))
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero] at h2
    rw [Complex.normSq_apply] at hsq
    intro h0
    rw [h0] at h2 hsq
    linarith
  · -- one coarse axis carries no tangent
    exfalso
    have huB : pointCoord B u = 0 := by
      rw [hu, pointCoord_smul_latticeCoords, hwon B hBon, zero_mul, mul_zero]
    have := hplanar.abs_fderiv_signShare_le (p := magnified (N * M) (κ * M) v y) (hacM v)
      (w := u) (fun r hr => ?_) (.inl ⟨a, ha, hap⟩)
    · rw [hlevel, abs_zero, mul_zero] at this
      exact hgrow.ne' (abs_nonpos_iff.1 this)
    · rcases (plane_cases hpB hpC hCB.symm r).resolve_left hr with rfl | rfl
      exacts [huB, huC]

end FloerLinks.Lattice

end
