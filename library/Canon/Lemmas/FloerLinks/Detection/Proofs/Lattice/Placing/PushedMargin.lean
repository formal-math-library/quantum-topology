/-
Lemmas only: the balance at the ends of the lines of the field from shrunk sutures.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.MixedMargin
import Canon.Lemmas.FloerLinks.Detection.Collar.Outside
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CollarMotion
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.MiddleSlab
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.SignBalance

/-!
# Margins of pushed sutures

A neighbourhood of the sutures of a model is shrunk to narrower overlaps.  There it lies outside
the rounding or on it, and where the lines of the field from it reach the rounding or stay outside
the balance of the signs stays below one constant less than one: for the overlaps down to a
positive one by compactness, for the smaller ones by the margin at very narrow overlaps.

## Main results

* `FloerLinks.Lattice.exists_pushedMargin`
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree toSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- Off the two pure kinds of points faces of both signs are weighted on both sides. -/
theorem exists_sectorFaces_of_not_isPureAt {y : Space} (h : ∀ β, ¬IsPureAt N κ L y β) :
    ∀ s ∈ ({1, -1} : Set ℝ), ∃ o p,
      (o, p) ∈ sectorFaces L.sheets (vertexNear N y) (octantOf N y) ∧
      faceUnit L.sheets L.neg (vertexNear N y) o p = s ∧
      faceWeight (vertexNear N y) o p (magnified N κ (vertexNear N y) y) ≠ 0 := by
  intro s hs
  rcases hs with rfl | rfl
  · have h' := h true
    simp only [IsPureAt, iff_true, not_forall] at h'
    obtain ⟨o, p, ho, he, hw, hw', hn⟩ := h'
    exact ⟨o, p, mem_sectorFaces.2 ⟨ho, he⟩, if_neg hn, faceWeight_ne_zero_iff.2 ⟨hw, hw'⟩⟩
  · have h' := h false
    simp only [IsPureAt, Bool.false_eq_true, iff_false, not_forall, not_not] at h'
    obtain ⟨o, p, ho, he, hw, hw', hn⟩ := h'
    exact ⟨o, p, mem_sectorFaces.2 ⟨ho, he⟩, if_pos hn, faceWeight_ne_zero_iff.2 ⟨hw, hw'⟩⟩

/-- **The margin of pushed sutures.**  A neighbourhood of the sutures has one bound less than one
for the balance at the ends of the lines of the field from all its shrunk images. -/
theorem exists_pushedMargin (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hm : IsModel N κ L c₀ P e) (hκ₁ : κ ≤ 1 / 16)
    {S : ℝ → Space → Space} (hS : ContDiff ℝ ∞ fun p : ℝ × Space => S p.1 p.2)
    (hSb : ∀ b ∈ Ioc (0 : ℝ) 1, ∃ (_ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (_ : Space → Space),
      (∀ y, vertexNear N (S b y) = vertexNear N y ∧ octantOf N (S b y) = octantOf N y) ∧
      (∀ y o, ∀ᶠ z in 𝓝 y, sectorValue N (b * κ) L.sheets (vertexNear N y) o (S b z) =
        sectorValue N κ L.sheets (vertexNear N y) o z) ∧
      (∀ c y, S b y ∈ roundedPart N (b * κ) L.sheets c ↔ y ∈ roundedPart N κ L.sheets c) ∧
      ∀ y β, IsPureAt N (b * κ) L (S b y) β ↔ IsPureAt N κ L y β) :
    ∃ c, c < 1 ∧ ∃ O, IsOpen O ∧ {y | readHeight P e y = 0 ∧ readSign P e y = 0} ⊆ O ∧
      ∀ b ∈ Ioc (0 : ℝ) 1, ∀ x ∈ O, readHeight P e x = 0 →
        spaceValue N κ L.sheets (S b x) ≤ 15 / 16 ∧
        ∀ (γ : ℝ → ℝ × ℝ × ℝ) (τ : ℝ), 0 ≤ τ → γ 0 = latticeCoords N (S b x) →
          (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells L.sheets {a | SameRegion L.sheets c₀ a} ∧
            ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) →
          cellValue L.sheets κ (γ τ) ≤ 15 / 16 →
          ∀ z, latticeCoords N z = γ τ → IsBalancedWithin N κ L c z := by
  classical
  have hκ := hm.pos
  obtain ⟨hiff, hedge⟩ := readHeight_spaceValue hN hac hm
  have hshrunk := (exists_shrunk_bound hN hac hm one_pos le_rfl hS fun b hb => by
    obtain ⟨Φ, H, h₁, h₂, h₃, -⟩ := hSb b hb
    exact ⟨Φ, H, h₁, h₂, h₃⟩).1
  set Z := {y | readHeight P e y = 0}
  have hZc : IsCompact Z :=
    (isCompact_spaceBand (c₀ := c₀) hN hac hκ hm.le_one (a := 15 / 16) (c := 15 / 16)
      (by norm_num) (by norm_num)).of_isClosed_subset
        (isClosed_eq contDiff_readHeight.continuous continuous_const)
        fun y hy => ⟨(hedge y hy).1, (hedge y hy).2.1.ge, (hedge y hy).2.1.le⟩
  have hval : ∀ y ∈ Z, sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y = 15 / 16 :=
    fun y hy => (hedge y hy).2.1
  have h78 : ∀ y ∈ Z, 7 / 8 < sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y :=
    fun y hy => by rw [hval y hy]; norm_num
  have h1 : ∀ y ∈ Z, sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y < 1 :=
    fun y hy => by rw [hval y hy]; norm_num
  have hpos : ∀ y ∈ Z, 0 < faceShare L.sheets (vertexNear N y) (octantOf N y)
      (magnified N κ (vertexNear N y) y) := fun y hy =>
    faceShare_pos ((by norm_num : (0 : ℝ) < 7 / 8).trans (h78 y hy)) (h1 y hy)
  -- where the balance is less than one in size the point is mixed
  set β := signBalance N κ L
  have hmixed : ∀ y ∈ Z, |β y| < 1 ↔ ∀ i, ¬IsPureAt N κ L y i := fun y hy => by
    obtain ⟨e₁, e₂⟩ := signBalance_eq_one_iff (hpos y hy)
    rw [lt_iff_le_and_ne, and_iff_right (abs_signBalance_le_one (hpos y hy)), Ne,
      abs_eq zero_le_one, e₁, e₂, Bool.forall_bool, not_or]
  set O₁ : Set Space := {y | ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ β z}
  have hO₁ : IsOpen O₁ := isOpen_setOfPred_eventually_nhds
  have hβ : ContinuousOn β O₁ := fun y hy =>
    (Eventually.self_of_nhds hy).continuousAt.continuousWithinAt
  have hZO : Z ⊆ O₁ := fun y hy => (fderiv_signBalance hκ hm.le_one hac (h78 y hy) (h1 y hy)).1
  have hsut : IsCompact {y | readHeight P e y = 0 ∧ readSign P e y = 0} :=
    hZc.inter_right (isClosed_eq contDiff_readSign.continuous continuous_const)
  obtain ⟨d, hd, hlt⟩ : ∃ d < 1, ∀ y, readHeight P e y = 0 ∧ readSign P e y = 0 → |β y| < d := by
    have hlt : ∀ y, readHeight P e y = 0 ∧ readSign P e y = 0 → |β y| < 1 := fun y hy => by
      refine (hmixed y hy.1).2 fun i hp => ?_
      have hxy : toSphereThree y = e (e.symm (toSphereThree y)) := (e.apply_symm_apply _).symm
      cases i
      · exact (hm.sign_pos _ hy.1 y hxy hp).ne' hy.2
      · exact (hm.sign_neg _ hy.1 y hxy hp).ne hy.2
    rcases {y | readHeight P e y = 0 ∧ readSign P e y = 0}.eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, fun y hy => (h.le hy).elim⟩
    obtain ⟨y₀, hy₀, hmax⟩ := hsut.exists_isMaxOn h
      ((hβ.mono fun y hy => hZO hy.1).abs)
    refine ⟨(|β y₀| + 1) / 2, by linarith [hlt y₀ hy₀], fun y hy => ?_⟩
    have h₁ : |β y| ≤ |β y₀| := hmax hy
    linarith [hlt y₀ hy₀]
  set K := Z ∩ β ⁻¹' Icc (-d) d
  have hK : IsCompact K := hZc.of_isClosed_subset
    ((hβ.mono hZO).preimage_isClosed_of_isClosed hZc.isClosed isClosed_Icc) inter_subset_left
  obtain ⟨η, b₁, hη, hb₁, hfine⟩ := exists_balanceMargin_fine
  set a₀ := min η 1
  have ha₀ : 0 < a₀ := lt_min hη one_pos
  -- both kinds of faces at the shrunk points
  have hfaces : ∀ b ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∀ s ∈ ({1, -1} : Set ℝ), ∃ o p,
      (o, p) ∈ sectorFaces L.sheets (vertexNear N (S b x)) (octantOf N (S b x)) ∧
      faceUnit L.sheets L.neg (vertexNear N (S b x)) o p = s ∧
      faceWeight (vertexNear N (S b x)) o p
        (magnified N (b * κ) (vertexNear N (S b x)) (S b x)) ≠ 0 := fun b hb x hx => by
    obtain ⟨-, -, -, -, -, hpure⟩ := hSb b hb
    refine exists_sectorFaces_of_not_isPureAt fun i => ?_
    rw [hpure]
    exact (hmixed x hx.1).1 (abs_lt.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩) i
  set C := (fun q : ℝ × Space => (q.1 * κ, latticeCoords N (S q.1 q.2))) '' (Icc a₀ 1 ×ˢ K)
  have hC : IsCompact C := by
    obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
    refine (isCompact_Icc.prod hK).image ((continuous_fst.mul continuous_const).prodMk ?_)
    rw [← hT]
    exact T.continuous.comp hS.continuous
  obtain ⟨b₂, hb₂, hcpt⟩ := exists_balanceMargin (neg := L.neg) (sheets := L.sheets)
    (R := {a | SameRegion L.sheets c₀ a}) hac hκ hκ₁ hC
    (fun c ⟨q, ⟨hq₁, hq₂⟩, he⟩ => by
      have hb : q.1 ∈ Ioc (0 : ℝ) 1 := ⟨ha₀.trans_le hq₁.1, hq₁.2⟩
      obtain ⟨hU, hv, -⟩ := hshrunk _ hb _ hq₂.1
      rw [openRegion_eq hac] at hU
      subst he
      exact ⟨mul_pos hb.1 hκ, mul_le_of_le_one_left hκ.le hb.2, hU, hv.ge⟩)
    (fun c ⟨q, ⟨hq₁, hq₂⟩, he⟩ s hs => by
      subst he
      exact hfaces q.1 ⟨ha₀.trans_le hq₁.1, hq₁.2⟩ q.2 hq₂ s hs)
  refine ⟨max b₁ b₂, max_lt hb₁ hb₂, O₁ ∩ β ⁻¹' Ioo (-d) d,
    hβ.isOpen_inter_preimage hO₁ isOpen_Ioo, fun y hy => ⟨hZO hy.1, abs_lt.1 (hlt y hy)⟩,
    fun b hb x hx hxZ => ?_⟩
  have hxK : x ∈ K := ⟨hxZ, hx.2.1.le, hx.2.2.le⟩
  obtain ⟨hU, hv, -⟩ := hshrunk b hb x hxZ
  refine ⟨cellValue_le_of_le (mul_pos hb.1 hκ) (mul_le_of_le_one_left hκ.le hb.2) (by norm_num)
    hv.le, fun γ τ hτ hγ0 hγ hend z hz => ?_⟩
  have key : |signShare L.sheets L.neg (vertexNear N z) (octantOf N z)
      (magnified N κ (vertexNear N z) z)| ≤ max b₁ b₂ *
        faceShare L.sheets (vertexNear N z) (octantOf N z) (magnified N κ (vertexNear N z) z) := by
    have hnn : 0 ≤ faceShare L.sheets (vertexNear N z) (octantOf N z)
        (magnified N κ (vertexNear N z) z) := Finset.sum_nonneg fun _ _ => faceWeight_nonneg
    have hnear : IsNear (vertexNear N z) (γ τ) := hz ▸ isNear_nearestVertex _
    have hmem : octantCube (vertexNear N z) (octantOf N z) ∈ cubesAt (γ τ) :=
      hz ▸ nearOctant_mem _
    rcases lt_or_ge b a₀ with hb' | hb'
    · have h := hfine (sheets := L.sheets) (neg := L.neg) (κ := κ) (κ' := b * κ)
        (v := vertexNear N (S b x)) (o₀ := octantOf N (S b x)) hac hκ hκ₁ (mul_pos hb.1 hκ)
        (mul_le_mul_of_nonneg_right (hb'.le.trans (min_le_left _ _)) hκ.le) hτ hγ hend
        (fun r => by rw [hγ0]; exact (abs_sub_nearestVertex _ r).trans (by norm_num))
        (by rw [hγ0]; exact nearOctant_mem _)
        (by rw [hγ0]; exact hfaces b hb x hxK) _ _ hnear hmem
      rw [← hz] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
    · have h := hcpt _ ⟨(b, x), ⟨⟨hb', hb.2⟩, hxK⟩, rfl⟩ γ τ hτ hγ0 hγ hend _ _ hnear hmem
      rw [← hz] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
  exact key

end FloerLinks.Lattice

end
