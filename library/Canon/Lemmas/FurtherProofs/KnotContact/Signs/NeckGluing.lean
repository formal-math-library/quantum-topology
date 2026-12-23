/-
Discs near a building as linear problems that are glued from those of its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscNests
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GluedSign
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LevelFields
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarLevels

/-!
# Linear problems near a building

The linear problem of a disc near a building is glued from those of the discs of the building.  Its
unknowns are motions of the domain, cut off about the punctures of the building and about the places
of the hanging discs.  So its sign is the product of the signs of the discs of the building, up to
the sign of the determinant of their equations on the solutions and on the motions of the hanging
discs.

## Main definitions

* `KnotContact.starGluing`: the problems of the discs that hang at the problem of a disc.
* `KnotContact.IsNearStar`: discs that converge to a building.
* `KnotContact.IsSignedStar`: a building of discs with signs.

## Main results

* `KnotContact.IsNearStar.exists_isGlued`
* `KnotContact.IsSignedStar.exists_sign_eq`

Role: lemma.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type*} {k K m n : ℕ} {k' n' : Fin m → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : Fin m → Fin k} {j : Fin K ≃ StarIndex p k'}
  {c : ν} {e : Fin k → ν} {e' : ∀ i, Fin (k' i) → ν} {α : ν → ℝ}

/-- The linear problems of the discs `E i` hang at that of the disc `D`.  The added unknowns are
motions of the domain, cut off about the punctures; `α` gives the exponents of the ends. -/
def starGluing (G : FramedTarget) (G' : Fin m → FramedTarget) (D : MarkedDisc k n)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (hE : ∀ i, StrictMono (E i).point) (hp : StrictMono p)
    (j : Fin K ≃ StarIndex p k')
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (α : ν → ℝ) (c : ν) (e : Fin k → ν) (e' : ∀ i, Fin (k' i) → ν) (ρ : ℝ) (r : Vec)
    (r' : Fin k → Vec) : DiscProblem.Gluing
      (G.cutProblem (fun o => α (o.elim c e)) D.point ρ D.point D.map r) m where
  lower i := (G' i).cutProblem (fun o => α (o.elim (e (p i)) (e' i))) (E i).point ρ (E i).point
    (E i).map (r' (p i))
  place := p
  arity := K
  source l := source p k' (j l)
  index i l := j.symm (.inr ⟨i, l⟩)
  place_strictMono := hp
  source_monotone x y h := h.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h =>
    (hj x y h).elim le_of_lt fun h => h.1.le
  existsUnique _ := existsUnique_source j
  index_strictMono := strictMono_symm_inr hE hj
  range_index := range_symm_inr hp.injective j

variable {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ν} {N : Phase → Phase}
  {T : ℝ → Target} {F G : FramedTarget} {G' : Fin m → FramedTarget} {T₀ : Target} {e₀ : Fin K → ν}
  {x : ℕ → Fin K → ℝ} {u : ℕ → ℂ → Phase} {σ s : ℕ → ℝ} {q t w : ℕ → Fin k → ℝ} {ρ : ℝ} {r : Vec}
  {r' : Fin k → Vec}

/-- The discs `u l` of the target `T₀` with the punctures `x l` converge to the discs `D` and `E i`:
to `D` with their covectors multiplied by `σ l`, and to `E i` in the coordinate
`(z - q l (p i)) / t l (p i)` with the covectors multiplied by `exp (s l) * σ l`.  There the target
`F` matches the targets `G` and `G' i`. -/
structure IsNearStar (T₀ : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ν) (D : MarkedDisc k n)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (j : Fin K ≃ StarIndex p k') (c : ν) (e : Fin k → ν)
    (e' : ∀ i, Fin (k' i) → ν) (F G : FramedTarget) (G' : Fin m → FramedTarget) (x : ℕ → Fin K → ℝ)
    (u : ℕ → ℂ → Phase) (σ s : ℕ → ℝ) (q t w : ℕ → Fin k → ℝ) : Prop where
  acs_eq : EqOn T₀.acs F.acs punctured
  strictMono : ∀ l, StrictMono (x l)
  isEndDisc : ∀ l, IsEndDisc T₀ L R V (x l) c (fun a => starEnds p e e' (j a)) (u l)
  tendstoStar : TendstoStar (source p k') (range p) (fun l y => x l (j.symm y))
    (fun l z => scaleFibre (σ l) (u l z)) D.point D.map (starPoint p E) (lowerMap p E) q t
    (fun l _ => Real.exp (s l)) w
  top : F.TendstoLevel G L x u (fun _ => 1) (fun _ => 0) σ
    (fun l => {z | ∀ i ∈ range p, w l i ≤ ‖z - q l i‖}) q D.point D.map
  lower : ∀ i, F.TendstoLevel (G' i) L x u (fun l => t l (p i)) (fun l => q l (p i))
    (fun l => Real.exp (s l) * σ l) (fun l => {z | t l (p i) * ‖z‖ ≤ w l (p i)})
    (fun l a => (x l (j.symm (.inr ⟨i, a⟩)) - q l (p i)) / t l (p i)) (E i).point (E i).map

/-- Discs converge to a star if they do so with half circles of any size between the levels, and if
the targets match on both sides. -/
theorem isNearStar_of_matchesAt (hp : Function.Injective p) (hD : Function.Injective D.point)
    (hT₀ : EqOn T₀.acs F.acs punctured) (hx : ∀ l, StrictMono (x l))
    (hu : ∀ l, IsEndDisc T₀ L R V (x l) c (fun a => starEnds p e e' (j a)) (u l))
    (hσ : ∀ l, 0 < σ l) (hstar : ∀ Λ > 0, TendstoStar (source p k') (range p)
      (fun l y => x l (j.symm y)) (fun l z => scaleFibre (σ l) (u l z)) D.point D.map
      (starPoint p E) (lowerMap p E) q t (fun l _ => Real.exp (s l)) fun l i => Λ * w l i)
    (hup : ∀ᶠ l in atTop, ∀ z ∈ upperHalf, (∀ i, z ≠ x l i) →
      (∀ i, 1 / 2 * w l (p i) ≤ ‖z - q l (p i)‖) → F.MatchesAt L G (σ l) (u l z))
    (hlow : ∀ i, ∀ᶠ l in atTop, ∀ z ∈ upperHalf, (∀ i, z ≠ x l i) →
      ‖z - q l (p i)‖ ≤ 2 * w l (p i) → F.MatchesAt L (G' i) (Real.exp (s l) * σ l) (u l z)) :
    IsNearStar T₀ L R V D E j c e e' F G G' x u σ s q t w where
  acs_eq := hT₀
  strictMono := hx
  isEndDisc := hu
  tendstoStar := by simpa only [one_mul] using hstar 1 one_pos
  top := by
    refine (hstar (1 / 2) (by norm_num)).tendstoLevel_top hσ (fun l i => ⟨j i, by simp⟩) ?_
    filter_upwards [hup] with l hl z hz h1 h2
    exact hl z hz (fun i => by simpa using h1 (j i)) fun i => h2 _ ⟨i, rfl⟩
  lower i := by
    refine tendstoLevel_lower hp hD (hstar 2 two_pos) hσ (fun l i => ⟨j i, by simp⟩) i ?_
    filter_upwards [hlow i] with l hl z hz h1 h2
    exact hl z hz (fun i => by simpa using h1 (j i)) h2

/-- **Discs near a building are glued** from its discs, with motions of the domain as unknowns. -/
theorem IsNearStar.exists_isGlued (hu : IsNearStar T₀ L R V D E j c e e' F G G' x u σ s q t w)
    (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V) (hF : F.IsComplex)
    (hG : G.IsTame L) (hG' : ∀ i, (G' i).IsTame L) (hD : EqOn D.target.acs G.acs punctured)
    (hE : ∀ i, EqOn (E i).target.acs (G' i).acs punctured) (hα : ∀ i, α i ≠ 0)
    (hw : G.translationField D.point D.map ≠ 0)
    (hw' : ∀ i, (G' i).translationField (E i).point (E i).map ≠ 0) (hp : StrictMono p)
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (hρ : 0 < ρ) (hρD : ∀ i i', i ≠ i' → 4 * ρ < |D.point i - D.point i'|)
    (hρE : ∀ l i i', i ≠ i' → 4 * ρ < |(E l).point i - (E l).point i'|) :
    ∃ t₀ > 0, ∀ t₁ ∈ Ioo 0 t₀, ∀ η > 0, ∀ᶠ l in atTop,
      let Θ := F.starMotion D E j α e e' ρ (q l) (t l) (x l) (u l)
      (starGluing G G' D E (fun i => (h.isSpread_lower i).2) hp j hj α c e e' ρ r r').IsGlued
        D.marks (fun i => (E i).marks) t₁ η (q l) (fun i => t l (p i)) (fun i => w l (p i)) (x l)
        (F.boundaryFrame (u l)) (F.potential (u l))
        (fun a => dbarOperator (x l) (F.potential (u l)) (Θ (.inl a.divNat) a.modNat))
        fun i a => dbarOperator (x l) (F.potential (u l)) (Θ (.inr ⟨i, a.divNat⟩) a.modNat) := by
  have hup' := hu.top
  have hlow' := hu.lower
  have hT₀ := hu.acs_eq
  have h1 := hu.tendstoStar
  have hbounded (l) := (hu.isEndDisc l).isBoundedCurve
  have hmarks {k n : ℕ} (D : MarkedDisc k n) (G : FramedTarget) :
      (G.problem D.point D.map r).IsMarkedBy D.marks :=
    ⟨D.isMarking, fun a => D.ofReal_mem_marks.trans (exists_congr fun i => eq_comm)⟩
  obtain ⟨C, hC⟩ := h.isEndDisc.2.exists_isBoundedMap hV h.isEndDisc.1
  choose C' hC' using fun i =>
    (h.isEndDisc_lower i).2.exists_isBoundedMap hV (h.isEndDisc_lower i).1
  obtain ⟨t₀, ht₀, hnear⟩ := hup'.eventually_isNearOn hF hG hV.isFamily hV.isLagrangianCone hT₀
    hbounded h.isEndDisc.1 hD h.isSpread.2.injective h.isEndDisc.2.isBoundedCurve (hmarks D G) hC
  choose t' ht' hnear' using fun i => (hlow' i).eventually_isNearOn hF (hG' i) hV.isFamily
    hV.isLagrangianCone hT₀ hbounded (h.isEndDisc_lower i).1 (hE i)
    (h.isSpread_lower i).2.injective (h.isEndDisc_lower i).2.isBoundedCurve (hmarks (E i) (G' i))
    (hC' i)
  have hdisc (l) := (hu.isEndDisc l).isDisc_self (hu.strictMono l) hT₀
  have hq (i) : Tendsto (fun l => q l i) atTop (𝓝 (D.point i)) := by
    obtain ⟨_, h1, _⟩ := hup'.exists_tendstoDisc
    exact h1.tendsto_point i
  have hq' (i) (a) : Tendsto (fun l => (x l (j.symm (.inr ⟨i, a⟩)) - q l (p i)) / t l (p i)) atTop
      (𝓝 ((E i).point a)) := by
    obtain ⟨_, h1, _⟩ := (hlow' i).exists_tendstoDisc
    exact h1.tendsto_point a
  have hr (i) := h1.tendsto_radius _ (mem_range_self i)
  have hO (i) : ∀ᶠ l in atTop, {z : ℂ | ρ ≤ ‖z - D.point i‖ ∧ ‖z - D.point i‖ ≤ 2 * ρ} ⊆
      {z | ∀ i ∈ range p, w l i ≤ ‖z - q l i‖} := by
    have h2 (i') : ∀ᶠ l in atTop, |q l (p i') - D.point (p i')| < ρ / 2 := by
      have h2 := ((hq (p i')).sub_const (D.point (p i'))).abs
      rw [sub_self, abs_zero] at h2
      exact h2.eventually_lt_const (by positivity)
    filter_upwards [eventually_all.2 h2, eventually_all.2 fun i' =>
      (hr i').1.eventually_lt_const (half_pos hρ)] with l h2 h3
    rintro z ⟨hz, hz'⟩ _ ⟨i', rfl⟩
    have h4 : ‖z - D.point (p i')‖ ≤ ‖z - q l (p i')‖ + |q l (p i') - D.point (p i')| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h5 : ρ ≤ ‖z - D.point (p i')‖ := by
      by_cases hi : p i' = i
      · rwa [hi]
      · have h6 := norm_sub_le_norm_sub_add_norm_sub (D.point (p i') : ℂ) z (D.point i)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev _ z] at h6
        linarith [hρD _ _ hi]
    linarith [h2 i', h3 i']
  have hO' (i) (a) : ∀ᶠ l in atTop,
      {z : ℂ | ρ ≤ ‖z - (E i).point a‖ ∧ ‖z - (E i).point a‖ ≤ 2 * ρ} ⊆
        {z | t l (p i) * ‖z‖ ≤ w l (p i)} := by
    filter_upwards [(hr i).2.eventually_ge_atTop (2 * ρ + |(E i).point a|)] with l hl z hz
    have h2 := norm_le_norm_sub_add z ((E i).point a : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    have h3 := (le_div_iff₀ (h1.pos l _ ⟨i, rfl⟩).1).1 hl
    exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right (h2.trans (by linarith [hz.2]))
      (h1.pos l _ ⟨i, rfl⟩).1.le).trans h3)
  have himage (i ε) {η : ℝ} (hη : 0 < η) := hup'.eventually_isNearImage_cutMotion hF hG hV.isFamily
    hV.isLagrangianCone hT₀ hbounded h.isEndDisc.1 hD h.isSpread.2.injective
    h.isEndDisc.2.isBoundedCurve (hmarks D G) hC hdisc (h.isEndDisc.2.isDisc_self h.isSpread.2 hD)
    hw
    (i := i) hρ (fun i' hi' => by linarith [hρD i' i hi']) (hO i) (y := fun l => q l i)
    (by simpa using hq i) (κ := fun o => α (o.elim c e)) (hα _) ε hη
  have himage' (i a ε) {η : ℝ} (hη : 0 < η) := (hlow' i).eventually_isNearImage_cutMotion hF (hG' i)
    hV.isFamily hV.isLagrangianCone hT₀ hbounded (h.isEndDisc_lower i).1 (hE i)
    (h.isSpread_lower i).2.injective (h.isEndDisc_lower i).2.isBoundedCurve (hmarks (E i) (G' i))
    (hC' i) hdisc ((h.isEndDisc_lower i).2.isDisc_self (h.isSpread_lower i).2 (hE i)) (hw' i)
    (i := a) hρ (fun i' hi' => by linarith [hρE i i' a hi']) (hO' i a)
    (y := fun l => x l (j.symm (.inr ⟨i, a⟩))) (hq' i a)
    (κ := fun o => α (o.elim (e (p i)) (e' i))) (hα _) ε hη
  obtain ⟨t₁, ht₁, ht₁'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ht₀)
    (eventually_all.2 fun i => Ioo_mem_nhdsGT (ht' i))).exists
  refine ⟨t₁, ht₁.1, fun τ hτ η hη => ?_⟩
  filter_upwards [hnear τ ⟨hτ.1, hτ.2.trans ht₁.2⟩ η hη,
    eventually_all.2 fun i => hnear' i τ ⟨hτ.1, hτ.2.trans (ht₁' i).2⟩ η hη,
    eventually_all.2 fun i => eventually_all.2 fun ε => himage i ε hη,
    eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 fun ε => himage' i a ε hη,
    eventually_all.2 fun i => (hr i).1.eventually_le_const hη,
    eventually_all.2 fun i => (hr i).2.eventually_ge_atTop η⁻¹] with l h2 h3 h4 h5 h6 h7
  have hpos (i) := h1.pos l _ (mem_range_self i)
  refine ⟨hu.strictMono l, fun i => (hpos i).1, fun i => ?_, h6, fun a ha => ?_, ?_, fun i => ?_,
    fun a => ?_, fun i a => ?_⟩
  · exact (div_le_iff₀' hη).1 ((div_eq_inv_mul _ _).trans_le ((le_div_iff₀ (hpos i).1).1 (h7 i)))
  · exact (h1.free (j a) ha l).1.trans (congrArg (x l) (j.symm_apply_apply a))
  · have h8 := h2.1
    simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add, one_smul,
      forall_mem_range] at h8
    exact ⟨h8.abs_sub_le, h8.away, h8.near⟩
  · exact ⟨(h3 i).1.abs_sub_le, (h3 i).1.away, (h3 i).1.near⟩
  · have h8 := h4 a.divNat a.modNat
    simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add] at h8
    rwa [show finProdFinEquiv (a.divNat, a.modNat) = a from finProdFinEquiv.apply_symm_apply a]
      at h8
  · have h8 := h5 i a.divNat a.modNat
    rwa [show finProdFinEquiv (a.divNat, a.modNat) = a from finProdFinEquiv.apply_symm_apply a]
      at h8

/-- A star of discs `D` and `E i` with the signs `σ` and `σ' i`, for the targets `G` and `G' i` and
for the operators `C₀`, `C i` and `C' i l` at the ends. -/
structure IsSignedStar (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ν)
    (N : Phase → Phase) (δ : ℝ) (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (p : Fin m → Fin k) (c : ν) (e : Fin k → ν) (e' : ∀ i, Fin (k' i) → ν) (T : ℝ → Target)
    (G : FramedTarget) (G' : Fin m → FramedTarget) (r : Vec) (r' : Fin k → Vec) (C₀ : EndOperator)
    (C : Fin k → EndOperator) (C' : ∀ i, Fin (k' i) → EndOperator) (σ : ℤˣ) (σ' : Fin m → ℤˣ) :
    Prop extends IsStar 𝒯 L R V N δ D E p c e e' T where
  isSetting : IsSetting 𝒯 L R V
  isRetraction : IsRetraction L N
  strictMono : StrictMono p
  isTame : G.IsTame L ∧ G.SpansVelocities L
  isTame_lower : ∀ i, (G' i).IsTame L ∧ (G' i).SpansVelocities L
  isCap : C₀.IsCap r ∧ (∀ i, (C i).IsCap (r' i)) ∧ ∀ i l, ∃ v, (C' i l).IsCap v
  isSigned : 1 < n ∧ D.IsSigned G r C₀ C σ
  isSigned_lower : ∀ i, 1 < n' i ∧ (E i).IsSigned (G' i) (r' (p i)) (C (p i)) (C' i) (σ' i)

/-- If the equations of a disc tell its symmetries apart, it is not constant. -/
theorem Gluing.MarkedDisc.translationField_ne_zero (hn : 1 < n)
    (h : (Matrix.of fun i j => D.read G i (G.symmetries D.point D.map n j)).det ≠ 0) :
    G.translationField D.point D.map ≠ 0 := fun h0 => by
  obtain ⟨j, hj⟩ : ∃ j, G.symmetries D.point D.map n j = 0 := by
    rw [← h0]
    by_cases hn3 : n = 3
    · subst hn3
      exact ⟨0, rfl⟩
    · exact ⟨⟨1, hn⟩, if_neg hn3⟩
  exact h (Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [hj, MarkedDisc.read])

section Signs

variable {C₀ : EndOperator} {C : Fin k → EndOperator} {C' : ∀ i, Fin (k' i) → EndOperator}
  {σD : ℤˣ} {σE : Fin m → ℤˣ} {v : ℕ → ℂ → Vec} {v' : ℕ → Fin m → ℂ → Vec}

/-- **The signs of discs near a building.**  For fields `Θ` that move the places of the discs `E i`
and dilate about them, the sign of a disc near the building is the product of those of its discs and
of that of the determinant of the equations of the discs. -/
theorem IsSignedStar.exists_sign_eq
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T G G' r r' C₀ C C' σD σE)
    (hF : F.IsTame L ∧ F.SpansVelocities L) (hT₀ : T₀ ∈ 𝒯)
    (hu : IsNearStar T₀ L R V D E j c e e' F G G' x u σ s q t w)
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (hv : ∀ z ∈ D.readPoints, Tendsto (fun l => v l z) atTop (𝓝 0))
    (hv' : ∀ i, ∀ z ∈ (E i).readPoints, Tendsto (fun l => v' l i z) atTop (𝓝 0)) {τD : ℤˣ}
    (hτD : 0 < ((τD : ℤ) : ℝ) *
      (Matrix.of fun i j => D.read G i (G.symmetries D.point D.map n j)).det) {τE : Fin m → ℤˣ}
    (hτE : ∀ i, 0 < ((τE i : ℤ) : ℝ) * (Matrix.of fun a b => (E i).read (G' i) a
      ((G' i).symmetries (E i).point (E i).map (n' i) b)).det) :
    ∀ᶠ l in atTop, let Q := D.levelForm N G (v l) (u l) 1 0 (σ l)
      let Q' i := (E i).levelForm N (G' i) (v' l i) (u l) (t l (p i)) (q l (p i))
        (Real.exp (s l) * σ l)
      ∃ Θ : Fin m → Fin 2 → ℂ → Vec, (∀ a ε i, Q i (Θ a ε) = 0) ∧
        (∀ a ε b, b ≠ a → ∀ i, Q' b i (Θ a ε) = 0) ∧ (∀ a, ∃ κ > 0, ∀ i,
          Q' a i (Θ a 0) = κ * Q' a i (F.motionField (x l) (u l) fun y => y - q l (p a)) ∧
            Q' a i (Θ a 1) = Q' a i (F.translationField (x l) (u l))) ∧
        ∀ (M : ℕ) (W : Fin M → ℂ → Vec) (τ : ℤˣ) (hM : n + ∑ i, n' i = M + m * 2),
          let C₁ a := Sum.elim (fun i : {i // i ∉ range p} => C i) (fun y => C' y.1 y.2) (j a)
          F.HasSign (x l) (u l) r W C₀ C₁ τ → (F.problem (x l) (u l) r).HasIndex M →
          (F.problem (x l) (u l) r).HasEnds C₀ C₁ → (∀ i, F.IsSolution (x l) (u l) r (W i)) →
          F.IsSolution (x l) (u l) r (F.scalingField (x l) (u l)) →
          let A := Matrix.of fun i a => Fin.append Q
            (fun y => Q' (finSigmaFinEquiv.symm y).1 (finSigmaFinEquiv.symm y).2) i
              (Fin.append W (fun b => Θ b.divNat b.modNat) (Fin.cast hM a))
          A.det ≠ 0 ∧ ∀ τ₁ : ℤˣ, 0 < ((τ₁ : ℤ) : ℝ) * A.det →
            (∏ i, (-1) ^ (n' i * ∑ a with source p k' (j a) < p i, (C₁ a).index)) *
              (σD * τD * ∏ i, σE i * τE i) = τ * τ₁ := by
  obtain ⟨α, hα⟩ := h.isSetting.exists_isConicMap h.exists_exponent
  have hκ (i : ν) : α i ≠ 0 ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map i (a * z) = scaleFibre (a ^ α i) (V.map i z) :=
    ⟨left_ne_zero_of_mul (hα i).1.ne', (hα i).2.map_mul⟩
  choose s' hs' using h.isCap.2.2
  obtain ⟨hdet, ρ₁, hρ₁, hcut⟩ := h.isSigned.2.exists_cutProblem (zero_lt_one.trans h.isSigned.1)
    h.isSetting h.isTame.1 h.isTame.2 h.isEndDisc.1 h.isSpread.2 h.isEndDisc.2
    (κ := fun o => α (o.elim c e)) (fun i => hκ (e i)) h.isCap.1 h.isCap.2.1
  choose hdet' ρ' hρ' hcut' using fun i => (h.isSigned_lower i).2.exists_cutProblem
    (zero_lt_one.trans (h.isSigned_lower i).1) h.isSetting (h.isTame_lower i).1 (h.isTame_lower i).2
    (h.isEndDisc_lower i).1 (h.isSpread_lower i).2 (h.isEndDisc_lower i).2
    (κ := fun o => α (o.elim (e (p i)) (e' i))) (fun l => hκ (e' i l)) (h.isCap.2.1 (p i)) (hs' i)
  obtain ⟨f, hf, hf'⟩ := D.exists_readForm G
  choose g hg hg' using fun i => (E i).exists_readForm (G' i)
  have hrD := FramedTarget.cutoffRadius_pos h.isSpread.2.injective
  have hrE (i) := FramedTarget.cutoffRadius_pos (h.isSpread_lower i).2.injective
  obtain ⟨ρ, h1, h2, h3, h4⟩ : ∃ ρ, ρ ∈ Ioo 0 ρ₁ ∧ (∀ i, ρ ∈ Ioo 0 (ρ' i)) ∧
      ρ ∈ Ioo 0 (FramedTarget.cutoffRadius D.point) ∧
        ∀ i, ρ ∈ Ioo 0 (FramedTarget.cutoffRadius (E i).point) := by
    refine Eventually.exists (f := 𝓝[>] 0) ?_
    filter_upwards [Ioo_mem_nhdsGT hρ₁, eventually_all.2 fun i => Ioo_mem_nhdsGT (hρ' i),
      Ioo_mem_nhdsGT hrD, eventually_all.2 fun i => Ioo_mem_nhdsGT (hrE i)] with ρ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨hP, hends, hframed, hsign⟩ := hcut ρ h1
  let C₁ a := Sum.elim (fun i : {i // i ∉ range p} => C i) (fun y => C' y.1 y.2) (j a)
  have hC₁ (i) : (fun l => C₁ (j.symm (.inr ⟨i, l⟩))) = C' i := funext fun l => by simp [C₁]
  have hcap (a) : ∃ v, (C₁ a).IsCap v := by
    simp only [C₁]
    rcases j a with i | y
    exacts [⟨_, h.isCap.2.1 i⟩, h.isCap.2.2 _ _]
  have hread : (fun j ξ => (f j).sum fun z ℓ => ℓ (ξ z)) = D.read G :=
    funext₂ fun j ξ => (hf' j ξ).symm
  have hread' (i) : (fun b ξ => (g i b).sum fun z ℓ => ℓ (ξ z)) = (E i).read (G' i) :=
    funext₂ fun b ξ => (hg' i b ξ).symm
  have hmarks {k n : ℕ} (D : MarkedDisc k n) (P : DiscProblem) (hP : P.arity = k)
      (hP' : ∀ i, P.puncture i = D.point (Fin.cast hP i)) : P.IsMarkedBy D.marks := by
    subst hP
    exact ⟨D.isMarking, fun a => D.ofReal_mem_marks.trans
      (exists_congr fun i => by rw [hP', eq_comm]; rfl)⟩
  have hsupp {k n : ℕ} {D : MarkedDisc k n} {G : FramedTarget} (hD : D.IsSpread)
      {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)} (hf : ∀ j z, f j z = (D.form j z).comp
        ((complexFrame D.target.acs (D.map z)).inverse.comp (G.frame (D.map z)))) (j) :
      ∀ z ∈ (f j).support, z ∈ puncturedHalf D.point := fun z hz => by
    have h5 : z ∈ (D.form j).support := by
      rw [Finsupp.mem_support_iff] at hz ⊢
      exact fun h6 => hz (by rw [hf, h6, ContinuousLinearMap.zero_comp])
    have h6 := hD.form_mem j z h5
    refine ⟨h6.1.le, fun i hi => ?_⟩
    simp [hi] at h6
  have hfree (a) (ha : source p k' (j a) ∉ range p) : C₁ a = C (source p k' (j a)) := by
    simp only [C₁]
    rcases hja : j a with i | y
    · rfl
    · exact (ha ⟨y.1, by rw [hja]; rfl⟩).elim
  let Z (i) : DiscProblem := (G' i).cutProblem (fun o => α (o.elim (e (p i)) (e' i))) (E i).point ρ
    (E i).point (E i).map (r' (p i))
  have hlower (i) : (∃ N, (Z i).HasIndex N) ∧ (Z i).radial = r' (p i) ∧
      (Z i).HasEnds (C (p i)) (fun l => C₁ (j.symm (.inr ⟨i, l⟩))) ∧
      (Z i).IsFramedBy (fun b ξ => (g i b).sum fun z ℓ => ℓ (ξ z)) ∧ Even (Z i).unknowns ∧
      (Z i).HasSign (C (p i)) (fun l => C₁ (j.symm (.inr ⟨i, l⟩)))
        (fun b ξ => (g i b).sum fun z ℓ => ℓ (ξ z)) (σE i * τE i) ∧
          (Z i).IsMarkedBy (E i).marks := by
    obtain ⟨h5, h6, h7, h8⟩ := hcut' i ρ (h2 i)
    exact ⟨⟨_, h5⟩, rfl, (congrArg (fun c : Fin (k' i) → EndOperator => (Z i).HasEnds (C (p i)) c)
      (hC₁ i)).mpr h6, (congrArg (Z i).IsFramedBy (hread' i)).mpr h7, ⟨k' i, mul_two _⟩,
      (congrArg₂ (fun (c : Fin (k' i) → EndOperator) Q => (Z i).HasSign (C (p i)) c Q
        (σE i * τE i)) (hC₁ i) (hread' i)).mpr (h8 _ (hτE i)), hmarks (E i) _ rfl fun i => rfl⟩
  obtain ⟨t₁, ht₁, hglue⟩ := (starGluing G G' D E (fun i => (h.isSpread_lower i).2) h.strictMono j
    hj α c e e' ρ r r').exists_hasSign hP h.isCap.1 h.isCap.2.1 hends (hsupp h.isSpread.1 hf)
    (by rw [hread]; exact hframed) (by rw [hread]; exact hsign τD hτD) (hmarks D _ rfl fun i => rfl)
    (C := C₁) hcap hfree (fun i => hsupp (h.isSpread_lower i).1 (hg i))
    (τ := fun i => σE i * τE i) (Y := fun i => (E i).marks) hlower
  have hρD (i i') (hi : i ≠ i') : 4 * ρ < |D.point i - D.point i'| := by
    linarith [FramedTarget.four_mul_cutoffRadius_lt h.isSpread.2.injective i i' hi, h3.2]
  have hρE (l i i') (hi : i ≠ i') : 4 * ρ < |(E l).point i - (E l).point i'| := by
    linarith [FramedTarget.four_mul_cutoffRadius_lt (h.isSpread_lower l).2.injective i i' hi,
      (h4 l).2]
  obtain ⟨t₀, ht₀, hnear⟩ := hu.exists_isGlued h.toIsStar h.isSetting hF.1.toIsComplex h.isTame.1
    (fun i => (h.isTame_lower i).1) h.isSigned.2.acs_eq (fun i => (h.isSigned_lower i).2.acs_eq)
    (fun i => (hκ i).1) (MarkedDisc.translationField_ne_zero h.isSigned.1 hdet)
    (fun i => MarkedDisc.translationField_ne_zero (h.isSigned_lower i).1 (hdet' i)) h.strictMono hj
    h1.1 hρD hρE (r := r) (r' := r')
  obtain ⟨t₂, ht₂, ht₂'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ht₀) (Ioo_mem_nhdsGT ht₁)).exists
  obtain ⟨η, hη, hglue⟩ := hglue t₂ ht₂'
  have hstar' := hu.tendstoStar
  have him {k n : ℕ} {D : MarkedDisc k n} (hD : D.IsSpread) {z : ℂ} (hz : z ∈ D.readPoints) :
      0 < z.im ∧ ∀ i, z ≠ D.point i := by
    obtain ⟨j, hj⟩ := MarkedDisc.mem_readPoints.1 hz
    have h5 := (hD.form_mem j z hj).1
    exact ⟨h5, fun i hi => by simp [hi] at h5⟩
  have h0 (z) (hz : z ∈ D.readPoints) : (D.map z).2 ≠ 0 :=
    h.isEndDisc.2.isBoundedCurve.toIsCurve.mapsTo
      ⟨(him h.isSpread.1 hz).2, (him h.isSpread.1 hz).1.le⟩
  have h0' (i z) (hz : z ∈ (E i).readPoints) : ((E i).map z).2 ≠ 0 :=
    (h.isEndDisc_lower i).2.isBoundedCurve.toIsCurve.mapsTo
      ⟨(him (h.isSpread_lower i).1 hz).2, (him (h.isSpread_lower i).1 hz).1.le⟩
  have hfar {k n : ℕ} {D : MarkedDisc k n} {G : FramedTarget} {r : Vec} {C₀ : EndOperator}
      {C : Fin k → EndOperator} {σ : ℤˣ} (hD : D.IsSigned G r C₀ C σ)
      (hρ : ρ < FramedTarget.cutoffRadius D.point) :
      ∀ z ∈ D.readPoints, ∀ i, 2 * ρ < ‖z - D.point i‖ := fun z hz i => by
    obtain ⟨j, hj⟩ := MarkedDisc.mem_readPoints.1 hz
    linarith [hD.form_mem j z hj i]
  filter_upwards [hnear t₂ ht₂ η hη,
    hstar'.eventually_isPlaced h.injective h1.1 hρD hρE,
    MarkedDisc.eventually_isNearForm h.isSetting.isFamily h.isRetraction h.isEndDisc.1
      h.isTame.1.toIsComplex h0 hv (fun z hz => (hstar'.tendsto_apply h.injective
        (him h.isSpread.1 hz).1).1 (h0 z hz)) hf hη,
    eventually_all.2 fun i => MarkedDisc.eventually_isNearForm h.isSetting.isFamily h.isRetraction
      (h.isEndDisc_lower i).1 (h.isTame_lower i).1.toIsComplex (h0' i) (hv' i)
      (w := fun l z => scaleFibre (Real.exp (s l) * σ l) (u l (q l (p i) + t l (p i) * z)))
      (fun z hz => by
        simpa only [scaleFibre, smul_smul] using (hstar'.tendsto_apply h.injective
          (him (h.isSpread_lower i).1 hz).1).2 i (h0' i z hz)) (hg i) hη,
    hstar'.eventually_starMotion_eq h.injective h1.1 hρD (hfar h.isSigned.2 h3.2)
      (fun i => hfar (h.isSigned_lower i).2 (h4 i).2) F α e e']
    with l hl hplaced hform hform' hread Q Q'
  have hread₀ (y ε) (i : Fin n) :
      Q i (F.starMotion D E j α e e' ρ (q l) (t l) (x l) (u l) y ε) = 0 :=
    (MarkedDisc.levelForm_congr (ξ' := 0) (fun z hz => by
      simpa using (hread (x l) (u l) ε).1 z hz y) i).trans (map_zero _)
  have hread₁ (a y ε) (hy : y ≠ .inl (p a)) (i : Fin (n' a)) :
      Q' a i (F.starMotion D E j α e e' ρ (q l) (t l) (x l) (u l) y ε) = 0 :=
    (MarkedDisc.levelForm_congr (ξ' := 0) (fun z hz =>
      ((hread (x l) (u l) ε).2 a z hz).1 y hy) i).trans (map_zero _)
  refine ⟨fun a => F.starMotion D E j α e e' ρ (q l) (t l) (x l) (u l) (.inl (p a)),
    fun a ε i => hread₀ _ _ _, fun a ε b hab i => hread₁ b _ ε
      (fun h5 => hab (h.injective (Sum.inl_injective h5).symm)) i,
    fun a => ⟨(α (e (p a)))⁻¹, inv_pos.2 (pos_of_mul_pos_left (hα _).1 (h.action_pos.2 a).le),
      fun i => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [← smul_eq_mul, ← map_smul, ← FramedTarget.motionField_smul]
    exact MarkedDisc.levelForm_congr (fun z hz => ((hread (x l) (u l) 0).2 a z hz).2) i
  · exact MarkedDisc.levelForm_congr (fun z hz => ((hread (x l) (u l) 1).2 a z hz).2) i
  intro M W τ hM C₁ hsgn hind hends hsol hscal
  have hdisc := (hu.isEndDisc l).isDisc_self (hu.strictMono l) hu.acs_eq
  have hF' := hF.1.toIsComplex
  have hκ' (a) : α (starEnds p e e' (j a)) ≠ 0 ∧ IsExpDecaying (-1) fun w =>
      F.field (x l) (u l) (fun z => fderivWithin ℝ (u l) upperHalf z (z - x l a))
        (x l a + Complex.exp w) -
          α (starEnds p e e' (j a)) • F.radialField (x l) (u l) (x l a + Complex.exp w) := by
    exact ⟨(hκ _).1, (hu.isEndDisc l).isExpDecaying_dilation h.isSetting hT₀ hF.1 hscal (hκ _).2
      (hκ _).1⟩
  have hends' := hplaced.hasEnds_starProblem (α := α) (e := e) (e' := e') hdisc hF' h1.1 hends
  have hΘ (a ε) := hplaced.starMotion_sub_mem (r := r) hdisc hF' h1.1 hF.2
    h.isSetting.isLagrangianCone hκ' a ε
  have hΘ' (i : Fin m) (ε) := hplaced.exists_starMotion_sub_mem (r := r) hdisc hF' h1.1 hF.2
    h.isSetting.isLagrangianCone hκ' (.inl (p i)) ε
  have hs (a) := hdisc.contDiffOn_endVariation hF' a
  obtain ⟨hfr, hsg⟩ := hglue _ _ _ _ _ _ _ _ hl (hplaced.exists_hasIndex_starProblem hdisc hF' h1.1
    hind) hends' (hsgn.isRegular_starProblem hs j hΘ) (fun i => Q i) (fun i b => Q' i b)
    (fun i => by simpa [Q, MarkedDisc.levelForm] using hform i 0 1) fun i b => hform' i b _ _
  have hS : (Fin.append (fun i => ⇑(Q i)) fun y => ⇑(Q' (finSigmaFinEquiv.symm y).1
      (finSigmaFinEquiv.symm y).2)) = fun i => ⇑(Fin.append Q (fun y =>
        Q' (finSigmaFinEquiv.symm y).1 (finSigmaFinEquiv.symm y).2) i) :=
    funext fun i => i.addCases (by simp) (by simp)
  rw [hS] at hfr hsg
  choose s'' hs'' using hcap
  refine hsgn.eq_starProblem hind h.isCap.1 hs'' hends hs hsol h.injective j hΘ hΘ' hM
    (fun i a ε => ?_) hends' hfr hsg
  refine i.addCases (fun i => ?_) fun y => ?_
  · rw [Fin.append_left]
    exact hread₀ _ _ _
  · rw [Fin.append_right]
    refine hread₁ _ _ _ (fun h5 => ?_) _
    rcases hja : j a with i | i <;> rw [hja] at h5
    · exact i.2 ⟨_, (Sum.inl_injective h5).symm⟩
    · cases h5

end Signs

end KnotContact

end
