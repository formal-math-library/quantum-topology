/-
Straightening an arc of the plane that agrees with the real axis outside a compact set.
-/
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Topology.AlexanderStar
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Straightening a line of the plane

A homeomorphism of the plane that moves no point off the interior of a compact convex set is
joined to the identity by a family of such homeomorphisms (the Alexander trick).  Together
with the homeomorphism exchanging two crosscuts of a convex cell, this straightens a properly
embedded line which agrees with the real axis outside a compact set:

* `Jordan.exists_family_of_convex`: the Alexander family in a compact convex set.
* `Jordan.exists_family_straighten_strip`: a line `γ : ℝ → ℂ` which is the real axis for large
  parameters and stays in the strip `|im| < ε` is carried onto the real axis by the end of a
  family of homeomorphisms supported in a rectangle `[-R, R] × [-ε', ε']` with `ε' < ε`.
-/

open Set Metric Topology

open scoped unitInterval

namespace Jordan

/-- **The Alexander trick in a convex cell**, as a family of homeomorphisms.  A homeomorphism
of the plane that moves no point off the interior of a bounded convex set `A` is the end of a
jointly continuous family of homeomorphisms, indexed by the unit interval and starting at the
identity, none of which moves a point off the interior of `A`. -/
theorem exists_family_of_convex {A : Set ℂ} (hA : Convex ℝ A) (hAb : Bornology.IsBounded A)
    (Φ : ℂ ≃ₜ ℂ) (hΦ : ∀ z, z ∉ interior A → Φ z = z) :
    ∃ Ψ : I → ℂ ≃ₜ ℂ, Continuous (fun q : I × ℂ => Ψ q.1 q.2) ∧ Ψ 0 = Homeomorph.refl ℂ ∧
      Ψ 1 = Φ ∧ ∀ t z, z ∉ interior A → Ψ t z = z := by
  rcases (interior A).eq_empty_or_nonempty with hempty | ⟨c, hc⟩
  · have hid : Φ = Homeomorph.refl ℂ := by
      ext z
      exact hΦ z (by rw [hempty]; exact notMem_empty z)
    refine ⟨fun _ => Homeomorph.refl ℂ, continuous_snd, rfl, hid.symm, fun _ _ _ => rfl⟩
  · obtain ⟨F, h0, h1, hF, hsupp⟩ := Homeomorph.exists_isotopy_of_starConvex
      (hA.interior.starConvex hc) (hAb.subset interior_subset) Φ hΦ
    refine ⟨fun t => (hF t).homeomorph, F.continuous, ?_, ?_, fun t z hz => hsupp t z hz⟩
    · ext z
      exact h0 z
    · ext z
      exact h1 z

/-- The real axis between `-R` and `R` is an arc. -/
theorem isArc_ofReal_Icc {R : ℝ} (hR : 0 < R) :
    IsArc ((fun s : ℝ => (s : ℂ)) '' Icc (-R) R) ((-R : ℝ) : ℂ) ((R : ℝ) : ℂ) :=
  IsArc.of_Icc (by linarith) Complex.continuous_ofReal.continuousOn
    Complex.ofReal_injective.injOn

/-- **Straightening a line in a strip.**  Let `γ : ℝ → ℂ` be continuous and injective, equal to
the inclusion of the real axis for the parameters of absolute value at least `R₀`, and with
values in the strip `|im| < ε`.  Then there are a rectangle `[-R, R] × [-ε', ε']` with
`0 < ε' < ε` and a jointly continuous family of homeomorphisms of the plane, starting at the
identity, which fix every point outside the open rectangle and whose end carries the image of
`γ` onto the real axis. -/
theorem exists_family_straighten_strip {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) {R₀ ε : ℝ} (hγR : ∀ s : ℝ, R₀ ≤ |s| → γ s = (s : ℂ))
    (hγε : ∀ s : ℝ, |(γ s).im| < ε) :
    ∃ (R ε' : ℝ) (Ψ : I → ℂ ≃ₜ ℂ), 0 < R ∧ 0 < ε' ∧ ε' < ε ∧
      Continuous (fun q : I × ℂ => Ψ q.1 q.2) ∧ Ψ 0 = Homeomorph.refl ℂ ∧
      (∀ t z, (R ≤ |z.re| ∨ ε' ≤ |z.im|) → Ψ t z = z) ∧
      Ψ 1 '' range γ = {z : ℂ | z.im = 0} := by
  have hε : 0 < ε := (abs_nonneg _).trans_lt (hγε 0)
  -- bounds for the compact piece of the line
  have hcomp : IsCompact (γ '' Icc (-|R₀|) |R₀|) := isCompact_Icc.image hγ
  obtain ⟨M, hM⟩ := hcomp.isBounded.exists_norm_le
  obtain ⟨ε₁, hε₁, hε₁ε, hε₁b⟩ : ∃ ε₁ : ℝ, 0 ≤ ε₁ ∧ ε₁ < ε ∧
      ∀ s ∈ Icc (-|R₀|) |R₀|, |(γ s).im| ≤ ε₁ := by
    have hne : (Icc (-|R₀|) |R₀|).Nonempty := ⟨0, by simp⟩
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
      (show ContinuousOn (fun s => |(γ s).im|) (Icc (-|R₀|) |R₀|) from
        (continuous_abs.comp (Complex.continuous_im.comp hγ)).continuousOn)
    exact ⟨|(γ s₀).im|, abs_nonneg _, hγε s₀, fun s hs => hmax hs⟩
  -- the rectangle
  set ε' : ℝ := (ε₁ + ε) / 2 with hε'def
  have hε'₁ : ε₁ < ε' := by rw [hε'def]; linarith
  have hε'ε : ε' < ε := by rw [hε'def]; linarith
  have hε'0 : 0 < ε' := hε₁.trans_lt hε'₁
  set R : ℝ := max M |R₀| + 1 with hRdef
  have hRM : M < R := by rw [hRdef]; linarith [le_max_left M |R₀|]
  have hRR₀ : |R₀| < R := by rw [hRdef]; linarith [le_max_right M |R₀|]
  have hR0 : 0 < R := (abs_nonneg R₀).trans_lt hRR₀
  set A : Set ℂ := Icc (-R) R ×ℂ Icc (-ε') ε' with hAdef
  have hAconv : Convex ℝ A := by
    have h : A = Complex.reLm ⁻¹' Icc (-R) R ∩ Complex.imLm ⁻¹' Icc (-ε') ε' := rfl
    rw [h]
    exact ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
  have hAcomp : IsCompact A := isCompact_Icc.reProdIm isCompact_Icc
  have hint : interior A = Ioo (-R) R ×ℂ Ioo (-ε') ε' := by
    rw [hAdef, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hmem_int : ∀ z : ℂ, |z.re| < R → |z.im| < ε' → z ∈ interior A := by
    intro z h1 h2
    rw [hint]
    exact ⟨abs_lt.1 h1, abs_lt.1 h2⟩
  have hnot_int : ∀ z : ℂ, (R ≤ |z.re| ∨ ε' ≤ |z.im|) → z ∉ interior A := by
    intro z h hz
    rw [hint] at hz
    rcases h with h | h
    · exact absurd (abs_lt.2 hz.1) (not_lt.2 h)
    · exact absurd (abs_lt.2 hz.2) (not_lt.2 h)
  -- the values of the line at large parameters
  have hγs : ∀ s : ℝ, |R₀| ≤ |s| → γ s = (s : ℂ) := fun s hs => hγR s ((le_abs_self R₀).trans hs)
  -- the end points
  have hp : ((-R : ℝ) : ℂ) ∈ frontier A := by
    refine ⟨subset_closure ⟨?_, ?_⟩, hnot_int _ (Or.inl ?_)⟩
    · simp [hR0.le]
    · simp [hε'0.le]
    · simp [abs_of_pos hR0]
  have hx : ((R : ℝ) : ℂ) ∈ frontier A := by
    refine ⟨subset_closure ⟨?_, ?_⟩, hnot_int _ (Or.inl ?_)⟩
    · simp [hR0.le]
    · simp [hε'0.le]
    · simp [abs_of_pos hR0]
  -- the two crosscuts
  have harc' : IsArc (γ '' Icc (-R) R) ((-R : ℝ) : ℂ) ((R : ℝ) : ℂ) := by
    have h := IsArc.of_Icc (a := -R) (b := R) (by linarith) hγ.continuousOn hinj.injOn
    rwa [hγs (-R) (by rw [abs_neg, abs_of_pos hR0]; exact hRR₀.le),
      hγs R (by rw [abs_of_pos hR0]; exact hRR₀.le)] at h
  have hsub' : γ '' Icc (-R) R ⊆ interior A ∪ {((-R : ℝ) : ℂ), ((R : ℝ) : ℂ)} := by
    rintro _ ⟨s, hs, rfl⟩
    rcases lt_or_ge |s| R with hlt | hge
    · left
      rcases le_or_gt |s| |R₀| with hle | hgt
      · have hsI : s ∈ Icc (-|R₀|) |R₀| := abs_le.1 hle
        refine hmem_int _ ?_ ((hε₁b s hsI).trans_lt hε'₁)
        exact ((Complex.abs_re_le_norm _).trans (hM _ (mem_image_of_mem γ hsI))).trans_lt hRM
      · rw [hγs s hgt.le]
        exact hmem_int _ (by simpa using hlt) (by simpa using hε'0)
    · right
      have hsR : |s| = R := le_antisymm (abs_le.2 hs) hge
      rw [hγs s (hRR₀.le.trans hge)]
      rcases abs_eq hR0.le |>.1 hsR with h | h
      · right
        rw [mem_singleton_iff, h]
      · left
        rw [h]
  have hsub : (fun s : ℝ => (s : ℂ)) '' Icc (-R) R ⊆
      interior A ∪ {((-R : ℝ) : ℂ), ((R : ℝ) : ℂ)} := by
    rintro _ ⟨s, hs, rfl⟩
    rcases lt_or_ge |s| R with hlt | hge
    · exact Or.inl (hmem_int _ (by simpa using hlt) (by simpa using hε'0))
    · right
      have hsR : |s| = R := le_antisymm (abs_le.2 hs) hge
      rcases abs_eq hR0.le |>.1 hsR with h | h
      · right
        rw [mem_singleton_iff, h]
      · left
        rw [h]
  obtain ⟨Φ, hΦfix, hΦimg⟩ := exists_homeomorph_crosscut_of_convex hAconv hAcomp harc'
    (isArc_ofReal_Icc hR0) hp hx hsub' hsub
  obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨsupp⟩ := exists_family_of_convex hAconv hAcomp.isBounded Φ hΦfix
  refine ⟨R, ε', Ψ, hR0, hε'0, hε'ε, hΨc, hΨ0, fun t z hz => hΨsupp t z (hnot_int z hz), ?_⟩
  rw [hΨ1]
  -- the image of the line is the real axis
  have hout : ∀ s : ℝ, R < |s| → Φ (γ s) = (s : ℂ) := by
    intro s hs
    rw [hγs s (hRR₀.le.trans hs.le)]
    exact hΦfix _ (hnot_int _ (Or.inl (by simpa using hs.le)))
  ext z
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    rcases le_or_gt |s| R with hle | hgt
    · have h : Φ (γ s) ∈ Φ '' (γ '' Icc (-R) R) :=
        mem_image_of_mem Φ (mem_image_of_mem γ (abs_le.1 hle))
      rw [hΦimg] at h
      obtain ⟨s', -, hs'⟩ := h
      change (Φ (γ s)).im = 0
      rw [← hs']
      exact Complex.ofReal_im s'
    · change (Φ (γ s)).im = 0
      rw [hout s hgt]
      exact Complex.ofReal_im s
  · intro hz
    have hzre : z = ((z.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hz
    rcases le_or_gt |z.re| R with hle | hgt
    · have h : z ∈ (fun s : ℝ => (s : ℂ)) '' Icc (-R) R := ⟨z.re, abs_le.1 hle, hzre.symm⟩
      rw [← hΦimg] at h
      obtain ⟨_, ⟨s, -, rfl⟩, hs⟩ := h
      exact ⟨γ s, mem_range_self s, hs⟩
    · exact ⟨γ z.re, mem_range_self _, (hout z.re hgt).trans hzre.symm⟩

end Jordan
