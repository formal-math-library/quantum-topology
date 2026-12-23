/-
Lemmas only: what spreads over the faces of a region with a reaching rim is all of them.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FacesInduction

/-!
# Filled faces

An inner point of a face that is no zero is seen alone by a point of a small rounding, so the
induction over the edge reaches it.  Border points follow as the property is locally constant off
the zeros, and zeros as it crosses them from the side of the push.

## Main results

* `FloerLinks.Lattice.IsInsertable.carrier_subset`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The corners of a square in the coordinates along it. -/
theorem mem_carrier_bounds {s : Square} {z : ℝ × ℝ × ℝ} (hz : z ∈ s.carrier) {q : Plane}
    (hq : q ≠ s.plane) : (normalCoord q s.base : ℝ) ≤ pointCoord q z ∧
      pointCoord q z ≤ normalCoord q s.base + 1 := by
  obtain ⟨h₁, h₂⟩ := (mem_carrier_iff.1 hz).1 q
  obtain ⟨b, p⟩ := s
  cases p <;> cases q <;>
    first
      | exact absurd rfl hq
      | simpa [Square.cubeOn, normalCoord, Plane.normal] using And.intro h₁ h₂

/-- The middle of a square. -/
def middlePoint (s : Square) : ℝ × ℝ × ℝ :=
  ofCoord fun q => (normalCoord q s.base : ℝ) + if q = s.plane then 0 else 1 / 2

/-- The middle is in the square. -/
theorem middlePoint_mem (s : Square) : middlePoint s ∈ s.carrier := by
  refine mem_carrier_iff.2 ⟨fun q => ?_, fun q => ?_⟩ <;> obtain ⟨b, p⟩ := s <;> cases p <;>
    cases q <;>
    simp [middlePoint, Square.cubeOn, normalCoord, Plane.normal, pointCoord, ofCoord] <;>
    norm_num

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {G : Vertex → ℝ × ℝ × ℝ → ℂ} {Q : Square → Bool → Set (ℝ × ℝ × ℝ)}

/-- **What spreads over the faces fills them.** -/
theorem IsInsertable.carrier_subset (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hG : ∀ C, SameRegion L.sheets c₀ C → IsCubeExtension N g C (G C))
    (hQ : L.SpreadsOverFaces c₀ G Q) {s : Square} {up : Bool} (hs : L.IsFaceOf c₀ s up) :
    s.carrier ⊆ Q s up := by
  have hac := hi.regular.acute
  have hN := hi.pos
  have hp := hi.placed
  obtain ⟨ρ, hρ, ν, hν, hν1, hgood⟩ := hi.exists_goodRadius hG hQ
  set f := G (s.cubeOn up) with hf
  have hnorm : ∀ z ∈ s.carrier, ‖f z‖ = 1 := fun z hz => by
    obtain ⟨G₀, hG₀, hn⟩ := hp.exists_cubeExtension hN hac hs.2
    have hzC := mem_closedCube_of_mem_carrier hz up
    rw [hf, (eq_and_fderiv_eq_of_eqOn_cube isOpen_univ (hG _ hs.2).contDiff.contDiffOn
      hG₀.contDiff.contDiffOn (fun w hw => ((hG _ hs.2).eqOn hw.2).trans (hG₀.eqOn hw.2).symm)
      (mem_univ z) hzC).1]
    exact hn z hzC
  -- inner points that are no zeros
  have hinner : ∀ z ∈ s.carrier, (∀ q, q ≠ s.plane → (normalCoord q s.base : ℝ) < pointCoord q z ∧
      pointCoord q z < normalCoord q s.base + 1) → f z ≠ 1 → z ∈ Q s up := by
    intro z hz hin h1
    obtain ⟨ε₃, hε₃, hε₃re, hε₃im⟩ : ∃ ε₃ : ℝ, 0 < ε₃ ∧ ε₃ ≤ 1 / 2 ∧
        ((f z).im ≠ 0 → ε₃ ≤ |(f z).im|) := by
      by_cases him : (f z).im = 0
      · exact ⟨1 / 2, by norm_num, le_rfl, fun h' => absurd him h'⟩
      · exact ⟨min (1 / 2) |(f z).im|, lt_min (by norm_num) (abs_pos.2 him), min_le_left _ _,
          fun _ => min_le_right _ _⟩
    obtain ⟨ρ₃, hρ₃, -, hmod⟩ := hp.exists_faceModulus hN hac hG hε₃
    obtain ⟨νz, hνz, hfr⟩ := exists_frontier_near (N := N) hN hac hs hz hin
    set κ' := min ν (min νz (min ρ ρ₃))
    have hκ' : 0 < κ' := lt_min hν (lt_min hνz (lt_min hρ hρ₃))
    have hle : κ' ≤ ν ∧ κ' ≤ νz ∧ κ' ≤ ρ ∧ κ' ≤ ρ₃ := ⟨min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
    obtain ⟨y, hy, hd, hsec, hpure⟩ := hfr κ' ⟨hκ', hle.2.1⟩
    rw [norm_sub_rev] at hd
    have hnear : IsNearFace N L c₀ κ' y ⟨s, hs.1⟩ up := ⟨hs, hsec, z, hz, hd⟩
    refine hgood κ' ⟨hκ', hle.1⟩ y hy ⟨s, hs.1⟩ up hnear hpure z hz (hd.trans hle.2.2.1) h1
      fun hre => ?_
    have hκ₁ : κ' ≤ 1 := hle.1.trans hν1
    have hopen : y ∈ openRegion N L.sheets c₀ := roundedPart_subset_openRegion hac hκ' hκ₁
      ((isClosed_roundedPart hac hκ' hκ₁).frontier_subset hy)
    have hdist : ‖f z - g y‖ < ε₃ := hmod y hopen ⟨s, hs.1⟩ up (hnear.mono hle.2.2.2) z hz
      (hd.trans hle.2.2.2)
    change 0 < (g y).im * (f z).im
    have dre := (Complex.abs_re_le_norm (f z - g y)).trans_lt hdist
    have dim := (Complex.abs_im_le_norm (f z - g y)).trans_lt hdist
    rw [Complex.sub_re] at dre
    rw [Complex.sub_im] at dim
    have him : (f z).im ≠ 0 := fun e0 => by
      have hsq := Complex.sq_norm (f z)
      rw [hnorm z hz, Complex.normSq_apply, e0] at hsq
      have : (f z).re = 1 ∨ (f z).re = -1 := by
        rcases mul_self_eq_one_iff.1 (show (f z).re * (f z).re = 1 by linarith) with h' | h'
        exacts [.inl h', .inr h']
      rcases this with h' | h'
      · exact h1 (Complex.ext h' e0)
      · linarith [(abs_lt.1 dre).1]
    have := hε₃im him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · rw [abs_of_neg hneg] at this
      exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.1 dim).1]) hneg
    · rw [abs_of_pos hpos] at this
      exact mul_pos (by linarith [(abs_lt.1 dim).2]) hpos
  -- all points that are no zeros
  have hne : ∀ z ∈ s.carrier, f z ≠ 1 → z ∈ Q s up := by
    intro z hz h1
    have hoff := eventually_nhdsWithin_iff.1 (hQ.off s up hs z hz h1)
    have hne1 : ∀ᶠ w in 𝓝 z, f w ≠ 1 :=
      (hG _ hs.2).contDiff.continuous.continuousAt.eventually_ne h1
    have hlim : Tendsto (fun t : ℝ => z + t • (middlePoint s - z)) (𝓝[>] 0) (𝓝 z) := by
      have := (((continuous_id.smul continuous_const).const_add z).tendsto (0 : ℝ)
        (f := fun t : ℝ => z + t • (middlePoint s - z)))
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht0, ht1⟩, hiff, hw1⟩ :=
      ((eventually_of_mem (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))) fun _ h => h).and
      (hlim.eventually (hoff.and hne1))).exists
    have hconv : Convex ℝ s.carrier :=
      (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
    have hmem : z + t • (middlePoint s - z) ∈ s.carrier :=
      hconv.segment_subset hz (middlePoint_mem s) (by
        rw [segment_eq_image']
        exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩)
    refine (hiff hmem).1 (hinner _ hmem (fun q hq => ?_) hw1)
    obtain ⟨b₁, b₂⟩ := mem_carrier_bounds hz hq
    have e : pointCoord q (z + t • (middlePoint s - z)) =
        pointCoord q z + t * ((normalCoord q s.base + 1 / 2) - pointCoord q z) := by
      rw [show pointCoord q (z + t • (middlePoint s - z)) =
        pointCoord q z + t * (pointCoord q (middlePoint s) - pointCoord q z) by
          cases q <;> rfl, middlePoint, pointCoord_ofCoord, if_neg hq]
    rw [e]
    constructor <;> nlinarith
  intro z hz
  by_cases h1 : f z = 1
  swap
  · exact hne z hz h1
  obtain ⟨r, n, -, -, hline, -⟩ := hp.exists_zeroBox hN hac hs (hG _ hs.2) hz h1
  have ha : -L.sideFactor s up = 1 ∨ -L.sideFactor s up = -1 := by
    rcases L.sideFactor_eq_or s up with e1 | e1 <;> simp [e1]
  refine (hQ.rim s up hs z hz h1 (frequently_nhdsWithin_iff.2
    (frequently_iff.2 fun {W} hW => ?_))).self_of_nhdsWithin hz
  obtain ⟨w, hw, hwσ, hwall⟩ := hline _ ha W hW
  refine ⟨w, hw, ⟨?_, hne w (hwall s hz) fun e1 => by simp [hf] at e1; simp [e1] at hwσ⟩,
    hwall s hz⟩
  linarith

end FloerLinks.Lattice

end
