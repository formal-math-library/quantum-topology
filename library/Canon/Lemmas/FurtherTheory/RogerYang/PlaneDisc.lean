/-
Links over curves whose heights over a disc are given.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneTransport
import Canon.Lemmas.Skein.Fibred.Implant

/-!
# Heights over a disc

A function of the coordinates of a disc in a surface is the restriction of a smooth function on the
surface.  Curves without multiple points in a closed set carry a link whose heights over this set
are given by such a function, and so do curves that run simply along a set in the disc and agree
outside the disc with the curves of a given link.

## Main definitions and results

* `FurtherTheory.RogerYang.IsSmoothed K ψ S`: in the disc `ψ` the curves run simply along `S`.
* `FurtherTheory.RogerYang.exists_contMDiff_eq_of_disc`: functions of the coordinates of a disc.
* `FurtherTheory.RogerYang.IsShadow.exists_isLift_eq`: a link with given heights.
* `FurtherTheory.RogerYang.IsLift.exists_isLift_of_isSmoothed`: a link changed in a disc.
* `FurtherTheory.RogerYang.IsLift.link_inter_image_standardBall`: the link in the ball over a disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m n' m' : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {H : Fin n ⊕ Fin m → ℝ → ℝ}
  {K' : Fin n' ⊕ Fin m' → ℝ → Sbar} {H' : Fin n' ⊕ Fin m' → ℝ → ℝ} {ψ : ℝ × ℝ → Sbar}
  {S : Set (ℝ × ℝ)} {r : ℝ}

/-- The square of the points with both coordinates in `[-a, a]`. -/
def planeSquare (a : ℝ) : Set (ℝ × ℝ) :=
  Icc (-a) a ×ˢ Icc (-a) a

/-- In the disc `ψ` the curves run simply along the set `S` of the square of half-side `3`. -/
structure IsSmoothed (K : Fin n ⊕ Fin m → ℝ → Sbar) (ψ : ℝ × ℝ → Sbar) (S : Set (ℝ × ℝ)) :
    Prop where
  image : ∀ p ∈ planeSquare 3, (∃ κ, ∃ t ∈ coreDom (n := n) (m := m) κ, K κ t = ψ p) ↔ p ∈ S
  simple : ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
    K κ t = K κ' t' → K κ t ∈ ψ '' planeSquare 3 → SameParam κ κ' t t'

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}

/-- The points of a link over curves, by the heights of the strands. -/
theorem IsLift.mem_link_iff_heightsOver (hK : IsShadow V K) (h : IsLift K H r) {p : Sbar × ℝ} :
    p ∈ (h.link hK).1 ↔ ∃ z ∈ heightsOver K H p.1, |p.2 - z| ≤ r := by
  have hr := h.pos
  rw [h.mem_link hK]
  constructor
  · rintro ⟨κ, t, ht, y, hy, rfl⟩
    refine ⟨_, ⟨κ, t, ht, rfl, rfl⟩, ?_⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.2 hy)
  · rintro ⟨_, ⟨κ, t, ht, e, rfl⟩, hz⟩
    refine ⟨κ, t, ht, (p.2 - H κ t) / r, abs_le.1 ?_, Prod.ext e.symm ?_⟩
    · rw [abs_div, abs_of_pos hr]
      exact (div_le_one hr).2 hz
    · simp only
      field_simp
      ring

theorem mem_planeSquare_of_mem_standardBall {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) :
    (q 0, q 1) ∈ planeSquare 3 :=
  ⟨abs_le.1 (hq 0), abs_le.1 (hq 1)⟩

/-- The part of a link in the ball over a disc, by the heights of the strands over the disc. -/
theorem IsLift.link_inter_image_standardBall (hK : IsShadow V K) (h : IsLift K H r)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : ∀ q ∈ standardBall,
      q ∈ T ↔ ∃ z ∈ heightsOver K H (ψ (q 0, q 1)), |q 2 - z| ≤ r) :
    (h.link hK).1 ∩ (fun q : EuclideanSpace ℝ (Fin 3) => (ψ (q 0, q 1), q 2)) '' standardBall =
      (fun q => (ψ (q 0, q 1), q 2)) '' (T ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨hx, q, hq, rfl⟩
    exact ⟨q, ⟨(hT q hq).2 ((h.mem_link_iff_heightsOver hK).1 hx), hq⟩, rfl⟩
  · rintro ⟨q, ⟨hqT, hq⟩, rfl⟩
    exact ⟨(h.mem_link_iff_heightsOver hK).2 ((hT q hq).1 hqT), q, hq, rfl⟩

/-- Links over curves with the same heights off a disc agree off the ball over this disc. -/
theorem IsLift.link_diff_image_standardBall_subset (hK : IsShadow V K) (hK' : IsShadow V K')
    (h : IsLift K H r) (h' : IsLift K' H' r)
    (hoff : ∀ x ∉ ψ '' planeSquare 2, heightsOver K H x = heightsOver K' H' x)
    (hin : ∀ x ∈ ψ '' planeSquare 2, ∀ z ∈ heightsOver K H x, |z| + r ≤ 3) :
    (h.link hK).1 \ (fun q : EuclideanSpace ℝ (Fin 3) => (ψ (q 0, q 1), q 2)) '' standardBall ⊆
      (h'.link hK').1 \ (fun q => (ψ (q 0, q 1), q 2)) '' standardBall := by
  rintro x ⟨hx, hxb⟩
  obtain ⟨z, hz, hzr⟩ := (h.mem_link_iff_heightsOver hK).1 hx
  refine ⟨(h'.mem_link_iff_heightsOver hK').2 ⟨z, ?_, hzr⟩, hxb⟩
  rw [← hoff x.1 fun hx1 => hxb ?_]
  · exact hz
  · obtain ⟨p, hp, e⟩ := hx1
    have h1 := abs_le.2 hp.1
    have h2 := abs_le.2 hp.2
    have h3 := hin _ ⟨p, hp, e⟩ z hz
    have h4 := abs_sub_abs_le_abs_sub x.2 z
    refine ⟨!₂[p.1, p.2, x.2], fun k => ?_, Prod.ext (by simpa using e) (by simp)⟩
    fin_cases k <;> simp <;> linarith

/-- The smaller squares of a disc are closed. -/
theorem isClosed_image_planeSquare
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2)) (a : ℝ) :
    IsClosed (ψ '' planeSquare a) := by
  have h1 : Continuous fun p : ℝ × ℝ => (!₂[p.1, p.2, 0] : EuclideanSpace ℝ (Fin 3)) := by fun_prop
  have h2 : Continuous ψ := (continuous_fst.comp (hψ.1.continuous.comp h1)).congr fun p => by simp
  exact ((isCompact_Icc.prod isCompact_Icc).image h2).isClosed

omit [T2Space Sbar] in
/-- A disc is an open map. -/
theorem isOpen_image_disc
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2)) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) : IsOpen (ψ '' U) := by
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1) := by fun_prop
  have h2 := isOpenMap_fst _ ((isLocalDiffeomorph_of_preserves hψ.1 hψ.2.1).isOpenMap _
    (hU.preimage h1))
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨!₂[p.1, p.2, 0], by simpa using hp, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, hp, rfl⟩

omit [T2Space Sbar] in
/-- A disc is injective. -/
theorem injOn_disc
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2)) :
    InjOn ψ (planeSquare 3) := by
  intro p hp q hq e
  have h : ∀ p ∈ planeSquare 3, (!₂[p.1, p.2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
    fun p hp k => by
      have h1 := abs_le.2 hp.1
      have h2 := abs_le.2 hp.2
      fin_cases k <;> simp [h1, h2]
  have h3 := hψ.2.2 (h p hp) (h q hq) (by simp [e])
  exact Prod.ext (by simpa using congrArg (· 0) h3) (by simpa using congrArg (· 1) h3)

variable [SigmaCompactSpace Sbar]

/-- A function of the coordinates of a disc is the restriction of a smooth function. -/
theorem exists_contMDiff_eq_of_disc
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2)) {G : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) :
    ∃ g : Sbar → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ p ∈ planeSquare 3, g (ψ p) = G p := by
  obtain ⟨φ, hφ, hinj, hφψ⟩ := hψ.exists_injective
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ :=
    isLocalDiffeomorph_of_preserves hφ.1 hφ.2.1
  let e : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => !₂[p.1, p.2, 0]
  have he : ∀ p ∈ planeSquare 3, φ (e p) = (ψ p, 0) := fun p hp => by
    rw [hφψ (e p) fun k => ?_]
    · simp [e]
    · have h1 := abs_le.2 hp.1
      have h2 := abs_le.2 hp.2
      fin_cases k <;> simp [e, h1, h2]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓡 2) (M := Sbar)
    (n := (⊤ : ℕ∞)) (t := fun x => {c : ℝ | ∀ p ∈ planeSquare 3, ψ p = x → c = G p}) (fun x => by
      intro a ha b hb s t hs ht hst p hp hx
      rw [ha p hp hx, hb p hp hx, ← add_smul, hst, one_smul]) (fun x => by
      by_cases hx : x ∈ ψ '' planeSquare 3
      · obtain ⟨p, hp, rfl⟩ := hx
        have hl := hloc (e p)
        have h1 : Continuous fun y : Sbar => (y, (0 : ℝ)) := by fun_prop
        have h0 : (ψ p, (0 : ℝ)) ∈ hl.localInverse.source := he p hp ▸ hl.localInverse_mem_source
        refine ⟨_, (hl.localInverse_open_source.preimage h1).mem_nhds h0,
          fun y => G (hl.localInverse (y, 0) 0, hl.localInverse (y, 0) 1), ?_, fun y hy q hq h => ?_⟩
        · have h2 : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun y : Sbar => (y, (0 : ℝ)) :=
            contMDiff_id.prodMk contMDiff_const
          have h3 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => G (q 0, q 1) :=
            hG.comp (by fun_prop)
          exact h3.contMDiff.comp_contMDiffOn (hl.localInverse_contMDiffOn.comp h2.contMDiffOn
            fun y hy => hy)
        · have h2 : hl.localInverse (y, 0) = e q :=
            hinj ((hl.localInverse_right_inv hy).trans (h ▸ (he q hq).symm))
          simp [h2, e]
      · exact ⟨_, (isClosed_image_planeSquare hψ 3).isOpen_compl.mem_nhds hx, fun _ => 0,
          contMDiffOn_const, fun y hy p hp h => absurd ⟨p, hp, h⟩ hy⟩)
  exact ⟨g, g.contMDiff, fun p hp => hg (ψ p) p hp rfl⟩

/-- Curves without multiple points in a closed set carry a link whose heights over this set are
given by a smooth function. -/
theorem IsShadow.exists_isLift_eq (hK : IsShadow V K) (hf : (multiplePoints K).Finite) {C : Set Sbar}
    (hC : IsClosed C) (hdis : Disjoint C (multiplePoints K)) {g : Sbar → ℝ}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g) (hr : 0 < r) :
    ∃ H, IsLift K H r ∧ ∀ κ t, K κ t ∈ C → H κ t = g (K κ t) := by
  obtain ⟨H, r₀, h⟩ := hK.exists_isLift hf
  have hr₀ := h.pos
  obtain ⟨β, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 2) hC
    hf.isClosed hdis
  have hs : ∀ κ, ContDiffOn ℝ ∞ (fun t => g (K κ t) + β (K κ t) * (r / r₀ * H κ t))
      (coreDom (n := n) (m := m) κ) := fun κ =>
    (hg.comp_contMDiffOn (hK.contMDiffOn κ)).contDiffOn.add
      ((β.contMDiff.comp_contMDiffOn (hK.contMDiffOn κ)).contDiffOn.mul
        (contDiffOn_const.mul (h.contDiffOn_coreDom κ)))
  refine ⟨fun κ t => g (K κ t) + β (K κ t) * (r / r₀ * H κ t), ⟨hr, fun i =>
    contDiffOn_univ.1 (hs (.inl i)), fun i t => ?_, fun j => hs (.inr j),
    fun κ κ' t ht t' ht' e hne => ?_⟩, fun κ t ht => ?_⟩
  · simp only [hK.periodic i t, h.periodic i t]
  · have h2 : β (K κ t) = 1 := h1 ⟨κ, κ', t, ht, t', ht', rfl, e.symm, hne⟩
    simp only [← e, h2, one_mul]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc 2 * r = r / r₀ * (2 * r₀) := by field_simp
      _ < _ := by gcongr; exact h.separated κ κ' t ht t' ht' e hne
  · have h2 : β (K κ t) = 0 := h0 ht
    simp [h2]

omit [SigmaCompactSpace Sbar] in
/-- **A link changed in a disc.**  The curves `K` run simply along a set in the disc `ψ` and agree
with the curves `K'` outside the smaller square.  A lift of `K'` whose heights in the disc near its
boundary are those of a smooth function `g` gives a lift of `K` with these heights in the disc. -/
theorem IsLift.exists_isLift_of_isSmoothed
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2))
    (h' : IsLift K' H' r) (hK : IsShadow V K) (hK' : IsShadow V K')
    (hf : (multiplePoints K).Finite) (hf' : (multiplePoints K').Finite) (hs : IsSmoothed K ψ S)
    (h : RunsAlong (ψ '' planeSquare 2) K K') (hr : RunsAlong (ψ '' planeSquare 2) K' K)
    {g : Sbar → ℝ} (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g)
    (hH : ∀ x ∈ ψ '' planeSquare 3, x ∉ ψ '' planeSquare 2 → ∀ z ∈ heightsOver K' H' x, z = g x) :
    ∃ H, IsLift K H r ∧ (∀ x ∈ ψ '' planeSquare 3, ∀ z ∈ heightsOver K H x, z = g x) ∧
      ∀ x ∉ ψ '' planeSquare 2, heightsOver K H x = heightsOver K' H' x := by
  have hO : IsOpen (ψ '' (Ioo (-3) 3 ×ˢ Ioo (-3) 3)) :=
    isOpen_image_disc hψ (isOpen_Ioo.prod isOpen_Ioo)
  have h2O : ψ '' planeSquare 2 ⊆ ψ '' (Ioo (-3) 3 ×ˢ Ioo (-3) 3) :=
    image_mono (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
      (Icc_subset_Ioo (by norm_num) (by norm_num)))
  have hO3 : ψ '' (Ioo (-3) 3 ×ˢ Ioo (-3) 3) ⊆ ψ '' planeSquare 3 :=
    image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  obtain ⟨H, h1, h2, h3⟩ := h'.exists_transport hK hK' hf hf' (isClosed_image_planeSquare hψ 2) h hr
    (P := fun κ t => g (K κ t)) (fun κ t ht htD => ⟨(hg.comp_contMDiffOn
      (hK.contMDiffOn κ)).contDiffOn t ht, (((hK.contMDiffOn κ).continuousOn t ht).eventually
        (hO.mem_nhds (h2O htD))).mono fun s hs hsD => hH _ (hO3 hs) hsD⟩)
    (fun i t => by rw [hK.periodic i t])
    fun κ κ₂ t ht t₂ ht₂ e hne htD =>
      absurd (hs.simple κ κ₂ t ht t₂ ht₂ e (hO3 (h2O htD))) hne
  refine ⟨H, h1, fun x hx z hz => ?_, h3⟩
  by_cases hxD : x ∈ ψ '' planeSquare 2
  · obtain ⟨κ, t, ht, rfl, rfl⟩ := hz
    exact h2 κ t hxD
  · exact hH x hx hxD z (h3 x hxD ▸ hz)

end FurtherTheory.RogerYang
