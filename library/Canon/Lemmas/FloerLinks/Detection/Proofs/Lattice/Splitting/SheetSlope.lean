/-
Lemmas only: the slope of a placed sheet near its zeros.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SheetClose

/-!
# The slope of a placed sheet near its zeros

On a closed cube of the region the zeros of an extension are regular, and on the part of it where
the coordinates across some planes are those of a vertex with an exposed face among these planes
they are regular along the other axes.  So near the zeros some partial derivative along those axes
has a bound below.

## Main definitions

* `FloerLinks.Lattice.imPartial`

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.exists_regularExtensions`
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open FloerLinks.Sampling (vertexVector)
open Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The partial derivative of the imaginary part along the axis normal to a plane. -/
def imPartial (G : Space → ℂ) (y : Space) (q : Plane) : ℝ :=
  fderiv ℝ (fun z => (G z).im) y (EuclideanSpace.single (axisIndex q) (1 : ℝ))

/-- The differential from the partial derivatives. -/
theorem fderiv_im_apply (G : Space → ℂ) (y w : Space) :
    fderiv ℝ (fun z => (G z).im) y w = ∑ q ∈ planes, w (axisIndex q) * imPartial G y q := by
  have hw : w = ∑ q ∈ planes, w (axisIndex q) • EuclideanSpace.single (axisIndex q) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [planes, axisIndex]
  conv_lhs => rw [hw]
  simp [imPartial, map_sum]

/-- A number of modulus one with no imaginary part and no negative real part is one. -/
theorem eq_one_of_im_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (hi : z.im = 0) (hr : 0 ≤ z.re) : z = 1 := by
  have := Complex.abs_re_eq_norm.2 hi
  rw [hz, abs_of_nonneg hr] at this
  exact Complex.ext this hi

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- **Zeros on a cube are regular.**  An extension over a cube of the region has no critical zero
on it. -/
theorem IsPlacedSheet.exists_imPartial_ne_zero (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) {c : Vertex}
    (hc : SameRegion L.sheets c₀ c)
    (hGg : ∀ x ∈ closedCube c, latticeSpace N x ∈ openRegion N L.sheets c₀ →
      G (latticeSpace N x) = g (latticeSpace N x))
    {x : ℝ × ℝ × ℝ} (hx : x ∈ closedCube c) (h1 : G (latticeSpace N x) = 1) :
    ∃ q, imPartial G (latticeSpace N x) q ≠ 0 := by
  by_contra hall
  push Not at hall
  have hD : fderiv ℝ (fun z => (G z).im) (latticeSpace N x) = 0 :=
    ContinuousLinearMap.ext fun w => by simp [fderiv_im_apply, hall]
  classical
  -- the corner of the cube on the coordinates of the point that are at an end
  let up : Plane → Bool := fun q => decide (pointCoord q x < normalCoord q c + 1)
  let w : Vertex := ⟨c.x + if up .yz then 0 else 1, c.y + if up .xz then 0 else 1,
    c.z + if up .xy then 0 else 1⟩
  let o : Octant := (up .yz, up .xz, up .xy)
  have hoc : octantCube w o = c := by simp [octantCube, w, o]
  have hwq : ∀ q, normalCoord q w = normalCoord q c + if o.side q then 0 else 1 := fun q => by
    cases q <;> rfl
  set B : Set Octant := {b | ∀ q, pointCoord q x ≠ normalCoord q w → b.side q = o.side q}
  have hB : ∀ b ∈ B, x ∈ closedCube (octantCube w b) := by
    intro b hb q
    by_cases hq : pointCoord q x = normalCoord q w
    · rw [normalCoord_octantCube, hq]
      split <;> simp
    · rw [normalCoord_octantCube, hb q hq, hwq]
      convert hx q using 3 <;> push_cast <;> ring
  have hreg : SameRegion L.sheets c₀ (octantCube w o) := hoc.symm ▸ hc
  obtain ⟨G', hG', hG'g, -, -, hface, -⟩ := h.sector w o hreg
  have hU : EqOn G G' (latticeCoords N ⁻¹' openCube c) := fun z hz => by
    have hzc : latticeCoords N z ∈ closedCube c := fun q => ⟨(hz q).1.le, (hz q).2.le⟩
    have hop : z ∈ openRegion N L.sheets c₀ := by
      rw [openRegion_eq hac]
      exact openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c}) hc hz
    have h₁ := hGg _ hzc (by rwa [latticeSpace_latticeCoords hN])
    rw [latticeSpace_latticeCoords hN] at h₁
    have hbox := (latticeSpace_mem_octantBox_iff (v := w) (o := o) hN).2 (hoc.symm ▸ hzc)
    rw [latticeSpace_latticeCoords hN] at hbox
    rw [h₁, hG'g ⟨mem_biUnion (show o ∈ {o' | SameSector L.sheets w o o'} from .refl) hbox, hop⟩]
  have hxc : latticeCoords N (latticeSpace N x) ∈ closedCube c := by
    rwa [latticeCoords_latticeSpace hN]
  have hval : G' (latticeSpace N x) = 1 :=
    h1 ▸ (eq_of_eqOn_openCube hN hU hxc hG.continuous.continuousAt
      hG'.continuous.continuousAt).symm
  have hD' : fderiv ℝ (fun z => (G' z).im) (latticeSpace N x) = 0 := by
    refine (eq_of_eqOn_openCube hN (f := fderiv ℝ fun z => (G z).im)
      (f' := fderiv ℝ fun z => (G' z).im) (fun z hz => ?_) hxc
      ((Complex.imCLM.contDiff.comp hG).continuous_fderiv (by simp)).continuousAt
      ((Complex.imCLM.contDiff.comp hG').continuous_fderiv (by simp)).continuousAt).symm.trans hD
    exact (eventuallyEq_of_mem ((isOpen_preimage_openCube c).mem_nhds hz) fun z' hz' => by
      simp only [hU hz']).fderiv_eq
  by_cases hexp : ∃ b ∈ B, SameSector L.sheets w o b ∧
      ∃ p, pointCoord p x = normalCoord p w ∧ IsExposed L.sheets w b p
  · obtain ⟨b, hbB, hs, p, hp, hbp⟩ := hexp
    obtain ⟨u, -, hu⟩ := hface b p hs hbp (latticeSpace N x)
      ⟨(latticeSpace_mem_octantBox_iff hN).2 (hB b hbB), by
        rw [latticeSpace_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne'), hp]⟩ hval
    exact hu (by rw [hD']; rfl)
  push Not at hexp
  have hflip : ∀ a, a ∈ B → SameSector L.sheets w o a → ∀ q, pointCoord q x = normalCoord q w →
      a.flip q ∈ B ∧ SameSector L.sheets w o (a.flip q) := fun a ha hs q hq =>
    ⟨fun r hr => by
      rw [a.side_flip_of_ne fun e => hr (by subst e; exact hq)]
      exact ha r hr,
      hs.trans (SameSector.flip (hexp a ha hs q hq))⟩
  have hsec : ∀ b ∈ B, SameSector L.sheets w o b := by
    intro b hb
    have step : ∀ a, a ∈ B → SameSector L.sheets w o a → ∀ q, ∃ a', a' ∈ B ∧
        SameSector L.sheets w o a' ∧ a'.side q = b.side q ∧ ∀ r, r ≠ q → a'.side r = a.side r := by
      intro a ha hs q
      by_cases e : a.side q = b.side q
      · exact ⟨a, ha, hs, e, fun _ _ => rfl⟩
      have hq : pointCoord q x = normalCoord q w :=
        by_contra fun hn => e ((ha q hn).trans (hb q hn).symm)
      refine ⟨a.flip q, (hflip a ha hs q hq).1, (hflip a ha hs q hq).2, ?_,
        fun r hr => a.side_flip_of_ne hr⟩
      rw [Octant.side_flip_self]
      revert e
      cases a.side q <;> cases b.side q <;> simp
    obtain ⟨a₁, ha₁, hs₁, e₁, r₁⟩ := step o (fun _ _ => rfl) .refl .yz
    obtain ⟨a₂, ha₂, hs₂, e₂, r₂⟩ := step a₁ ha₁ hs₁ .xz
    obtain ⟨a₃, ha₃, hs₃, e₃, r₃⟩ := step a₂ ha₂ hs₂ .xy
    rwa [show b = a₃ from Octant.ext_side fun q => by
      cases q
      · exact e₃.symm
      · rw [r₃ _ (by decide), e₂]
      · rw [r₃ _ (by decide), r₂ _ (by decide), e₁]]
  have hop : latticeSpace N x ∈ openRegion N L.sheets c₀ := by
    have key : ∀ v a, latticeSpace N x ∈ octantBox N v a → ∃ b, SameSector L.sheets w o b ∧
        octantCube w b = octantCube v a := by
      intro v a ha
      rw [latticeSpace_mem_octantBox_iff hN] at ha
      have hone : ∀ q, (normalCoord q (octantCube v a) = normalCoord q w ∨
          normalCoord q (octantCube v a) = normalCoord q w - 1) ∧
            (pointCoord q x ≠ normalCoord q w →
              normalCoord q (octantCube v a) = normalCoord q c) := by
        intro q
        obtain ⟨h₁, h₂⟩ := ha q
        obtain ⟨h₃, h₄⟩ := hx q
        set d := normalCoord q (octantCube v a)
        have hw' := hwq q
        have a₁ : d ≤ normalCoord q c + 1 := by
          have : (d : ℝ) ≤ normalCoord q c + 1 := by linarith
          exact_mod_cast this
        have a₂ : normalCoord q c ≤ d + 1 := by
          have : (normalCoord q c : ℝ) ≤ d + 1 := by linarith
          exact_mod_cast this
        have hup : o.side q = decide (pointCoord q x < normalCoord q c + 1) := by
          cases q <;> rfl
        rw [hup] at hw'
        by_cases hlt : pointCoord q x < normalCoord q c + 1
        · simp only [hlt, decide_true, if_true, add_zero] at hw'
          have a₃ : d < normalCoord q c + 1 := by
            have : (d : ℝ) < normalCoord q c + 1 := by linarith
            exact_mod_cast this
          refine ⟨by omega, fun hne => ?_⟩
          rw [hw'] at hne
          have a₄ : normalCoord q c < d + 1 := by
            have : (normalCoord q c : ℝ) < d + 1 := by linarith [lt_of_le_of_ne h₃ (Ne.symm hne)]
            exact_mod_cast this
          omega
        · simp only [hlt, decide_false, Bool.false_eq_true, if_false] at hw'
          have e : pointCoord q x = normalCoord q c + 1 := le_antisymm h₄ (not_lt.1 hlt)
          have a₃ : normalCoord q c ≤ d := by
            have : (normalCoord q c : ℝ) + 1 ≤ d + 1 := by linarith
            have : (normalCoord q c : ℝ) ≤ d := by linarith
            exact_mod_cast this
          refine ⟨by omega, fun hne => absurd ?_ hne⟩
          rw [e, hw']
          push_cast
          rfl
      obtain ⟨b, hb⟩ := exists_eq_octantCube fun q => (hone q).1
      refine ⟨b, hsec b fun q hq => ?_, hb.symm⟩
      have e₁ := (hone q).2 hq
      rw [hb, normalCoord_octantCube, hwq] at e₁
      revert e₁
      cases b.side q <;> cases o.side q <;> simp
    intro v a ha
    obtain ⟨b, hb, hbe⟩ := key v a ha
    refine ⟨hbe ▸ hreg.trans hb.sameRegion, fun a' ha' => ?_⟩
    obtain ⟨b', hb', hbe'⟩ := key v a' ha'
    exact sameSector_of_octantCube_eq (hac w) (hb.symm.trans hb') hbe hbe'
  refine h.regular _ hop ((hGg x hx hop).symm.trans h1) ?_
  rw [← h.fderiv_im_eq hN hac hG hc hGg hop hxc, hD]

/-- **Slopes near the zeros.**  The extensions over the sectors can be chosen so that on the cube
of each octant, either everywhere or on the coordinates of the vertex across planes with an
exposed face among them, near the zeros some partial derivative along the other axes has a bound
below. -/
theorem IsPlacedSheet.exists_regularExtensions (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ∃ G : Vertex → Octant → Space → ℂ, (∀ w o, SameRegion L.sheets c₀ (octantCube w o) →
      ContDiff ℝ ∞ (G w o) ∧ ∀ o' x, SameSector L.sheets w o o' →
        x ∈ closedCube (octantCube w o') → latticeSpace N x ∈ openRegion N L.sheets c₀ →
          G w o (latticeSpace N x) = g (latticeSpace N x)) ∧
      ∀ w o, SameRegion L.sheets c₀ (octantCube w o) → ∃ m, 0 < m ∧ ∀ Q : Plane → Bool,
        ((∀ q, Q q = true) ∨ ∃ p, Q p = false ∧ IsExposed L.sheets w o p) →
          ∀ x ∈ closedCube (octantCube w o),
            (∀ q, Q q = false → pointCoord q x = normalCoord q w) →
              m ≤ |(G w o (latticeSpace N x)).im| ∨ (G w o (latticeSpace N x)).re ≤ 0 ∨
                ∃ q, Q q = true ∧ m ≤ |imPartial (G w o) (latticeSpace N x) q| := by
  choose! G hG hGg hGn hGv hGf hGc using h.sector
  have hbox : ∀ w o o' x, SameSector L.sheets w o o' → x ∈ closedCube (octantCube w o') →
      latticeSpace N x ∈ sectorBox N L.sheets w o := fun w o o' x hs hx =>
    mem_biUnion hs ((latticeSpace_mem_octantBox_iff hN).2 hx)
  refine ⟨G, fun w o ho => ⟨hG w o ho, fun o' x hs hx hy => hGg w o ho ⟨hbox w o o' x hs hx, hy⟩⟩,
    fun w o ho => ?_⟩
  have : Fintype Plane := ⟨planes, mem_planes⟩
  have hQ : ∀ Q : Plane → Bool, ∃ m, 0 < m ∧
      (((∀ q, Q q = true) ∨ ∃ p, Q p = false ∧ IsExposed L.sheets w o p) →
        ∀ x ∈ closedCube (octantCube w o),
          (∀ q, Q q = false → pointCoord q x = normalCoord q w) →
            m ≤ |(G w o (latticeSpace N x)).im| ∨ (G w o (latticeSpace N x)).re ≤ 0 ∨
              ∃ q, Q q = true ∧ m ≤ |imPartial (G w o) (latticeSpace N x) q|) := by
    intro Q
    by_cases hcase : (∀ q, Q q = true) ∨ ∃ p, Q p = false ∧ IsExposed L.sheets w o p
    swap
    · exact ⟨1, one_pos, fun hc => absurd hc hcase⟩
    set S := closedCube (octantCube w o) ∩
      {x | ∀ q, Q q = false → pointCoord q x = normalCoord q w}
    have hS : IsCompact S := (isCompact_closedCube _).inter_right (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun q => isClosed_iInter fun _ =>
        isClosed_eq (contDiff_pointCoord q).continuous continuous_const)
    have hzero : ∀ x ∈ S, G w o (latticeSpace N x) = 1 →
        ∃ q, Q q = true ∧ imPartial (G w o) (latticeSpace N x) q ≠ 0 := by
      rintro x ⟨hx, hxQ⟩ h1
      rcases hcase with hall | ⟨p, hp, hpe⟩
      · obtain ⟨q, hq⟩ := h.exists_imPartial_ne_zero hN hac (hG w o ho) ho
          (fun z hz hzo => hGg w o ho ⟨hbox w o o z .refl hz, hzo⟩) hx h1
        exact ⟨q, hall q, hq⟩
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      have hface : latticeSpace N x ∈ faceBox N w o p :=
        ⟨(latticeSpace_mem_octantBox_iff hN).2 hx, by
          rw [latticeSpace_apply, div_mul_cancel₀ _ hN', hxQ p hp]⟩
      by_cases htwo : ∀ q, q ≠ p → Q q = true
      · obtain ⟨u, hu₀, hu⟩ := hGf w o ho o p .refl hpe _ hface h1
        rw [fderiv_im_apply] at hu
        obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
        exact ⟨q, htwo q fun e => hq (by rw [e, hu₀, zero_mul]), right_ne_zero_of_mul hq⟩
      push Not at htwo
      obtain ⟨s, hsp, hs⟩ := htwo
      replace hs : Q s = false := by simpa using hs
      obtain ⟨r, hpr, hsr⟩ := exists_plane_ne p s
      have hfix : ∀ q, q ≠ r → Q q = false := fun q hq => by
        rcases plane_cases hsp.symm hpr hsr q with rfl | rfl | rfl
        exacts [hp, hs, absurd rfl hq]
      cases hr : Q r
      · have hxw : x = vertexVector w := by
          have key : ∀ q, pointCoord q x = normalCoord q w := fun q =>
            hxQ q ((eq_or_ne q r).elim (fun e => e ▸ hr) (hfix q))
          exact Prod.ext (key .yz) (Prod.ext (key .xz) (key .xy))
        rw [hxw, latticeSpace_vertexVector] at h1
        exact absurd h1 (hGv w o ho ⟨o, p, .refl, hpe⟩)
      · obtain ⟨hne, -⟩ := hGc w o ho o p r .refl hpe hpr.symm _ hface
          (fun q hq => by rw [latticeSpace_apply, div_mul_cancel₀ _ hN', hxQ q (hfix q hq)]) h1
        exact ⟨r, hr, hne⟩
    let F : ℝ × ℝ × ℝ → ℝ := fun x =>
      max (max |(G w o (latticeSpace N x)).im| (-(G w o (latticeSpace N x)).re))
        (∑ q, if Q q then |imPartial (G w o) (latticeSpace N x) q| else 0)
    have hFc : Continuous F := by
      have hc : Continuous fun x => G w o (latticeSpace N x) :=
        (hG w o ho).continuous.comp contDiff_latticeSpace.continuous
      refine ((continuous_abs.comp (Complex.continuous_im.comp hc)).max
        (Complex.continuous_re.comp hc).neg).max (continuous_finsetSum _ fun q _ => ?_)
      cases Q q
      · exact continuous_const
      · exact continuous_abs.comp ((((Complex.imCLM.contDiff.comp (hG w o ho)).continuous_fderiv
          (by simp)).comp contDiff_latticeSpace.continuous).clm_apply continuous_const)
    obtain ⟨m, hm, hmin⟩ : ∃ m, 0 < m ∧ ∀ x ∈ S, m ≤ F x := by
      rcases S.eq_empty_or_nonempty with hempty | hne
      · exact ⟨1, one_pos, by simp [hempty]⟩
      obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hne hFc.continuousOn
      refine ⟨F x, ?_, fun z hz => hmin hz⟩
      by_contra hle
      simp only [F, not_lt, max_le_iff, neg_nonpos, abs_nonpos_iff] at hle
      obtain ⟨q, hq, hne'⟩ := hzero x hx (eq_one_of_im_eq_zero
        (hGn w o ho _ (hbox w o o x .refl hx.1)) hle.1.1 hle.1.2)
      have := Finset.single_le_sum (s := Finset.univ)
        (f := fun q => if Q q then |imPartial (G w o) (latticeSpace N x) q| else 0)
        (fun q _ => by split <;> simp) (Finset.mem_univ q)
      simp only [hq, if_true] at this
      exact hne' (abs_nonpos_iff.1 (this.trans hle.2))
    refine ⟨m / 4, by positivity, fun _ x hx hxQ => ?_⟩
    rcases le_max_iff.1 (hmin x ⟨hx, hxQ⟩) with h' | h'
    · rcases le_max_iff.1 h' with h'' | h''
      exacts [.inl (by linarith), .inr (.inl (by linarith))]
    refine .inr (.inr ?_)
    by_contra hno
    push Not at hno
    have hsum := Finset.sum_le_card_nsmul Finset.univ
      (fun q => if Q q then |imPartial (G w o) (latticeSpace N x) q| else 0) (m / 4) fun q _ => by
        cases hq : Q q <;> simp
        · positivity
        · exact (hno q hq).le
    have hcard : (Finset.univ : Finset Plane).card = 3 := by
      rw [show (Finset.univ : Finset Plane) = planes by ext; simp]
      rfl
    rw [hcard, nsmul_eq_mul] at hsum
    push_cast at hsum
    linarith
  choose m hm hmQ using hQ
  obtain ⟨Q₀, hQ₀⟩ := Finite.exists_min m
  exact ⟨m Q₀, hm Q₀, fun Q hQ x hx hxQ => (hmQ Q hQ x hx hxQ).imp (hQ₀ Q).trans
    (·.imp_right fun ⟨q, hq, hle⟩ => ⟨q, hq, (hQ₀ Q).trans hle⟩)⟩

end FloerLinks.Lattice

end
