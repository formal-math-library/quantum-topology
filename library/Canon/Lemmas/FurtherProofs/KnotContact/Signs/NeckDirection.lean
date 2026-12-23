/-
The directions of the necks of discs near a building, from the signs of its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LevelSizes
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.MovedVelocities
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckSigns

/-!
# The directions of necks

Discs with one parameter near a building have a neck, and the signs of the discs direct the arcs
that they form.  The direction in which the neck gets longer is a product of the signs of the discs
of the building.

For discs nearer and nearer to a building the equations of its discs are zero on the velocity of the
arc, up to velocities of symmetries that differ by how fast the neck gets longer.  So this number
has the sign of the determinant of the equations on the symmetries and on the velocity of the arc,
which the sign of the disc gives.

## Main results

* `KnotContact.IsSignedStar.isNeckDirection_hanging`: one disc hangs at another one.
* `KnotContact.IsSignedStar.isNeckDirection_covered`: discs hang at all punctures.

Role: lemma.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type*} {k K m n : ℕ} {k' n' : Fin m → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : Fin m → Fin k} {j : Fin K ≃ StarIndex p k'}
  {c : ν} {e : Fin k → ν} {e' : ∀ i, Fin (k' i) → ν} {𝒯 : Set Target} {L : Set Phase} {R δ ρ M : ℝ}
  {V : Cylinders ν} {N : Phase → Phase} {T : ℝ → Target} {F G : FramedTarget}
  {G' : Fin m → FramedTarget} {T₀ : Target} {r : Vec}
  {r' : Fin k → Vec} {C₀ : EndOperator} {C : Fin k → EndOperator}
  {C' : ∀ i, Fin (k' i) → EndOperator} {σD : ℤˣ} {σE : Fin m → ℤˣ} {S₀ S₁ : Subgroup ℝˣ}
  {x : ℕ → Fin K → ℝ} {u W : ℕ → ℂ → Phase} {ε s t b a : ℕ → ℝ} {a' b' : ℕ → Fin m → ℝ}
  {γ : ℕ → ℝ → HalfMap}

/-- **Discs nearer and nearer to a building**, whose necks get longer with the velocities `a`. -/
theorem IsSignedStar.exists_isNearStar
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T G G' r r' C₀ C C' σD σE) (hT₀ : T₀ ∈ 𝒯)
    (hT₀F : EqOn T₀.acs F.acs punctured) (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (hup : (∀ s > 0, (S₀ = ⊥ → s = 1) → ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L G s y) ∨
      S₁ = ⊥ ∧ (∀ i ∉ range p, V.action (e i) < 0) ∧
        ∃ M, ∀ s > 0, ∀ y : Phase, M < ‖y.2‖ → F.MatchesAt L G s y)
    (hlow : ∀ i, (∀ s > 0, (S₁ = ⊥ → s = 1) → ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L (G' i) s y) ∨
      S₀ = ⊥ ∧ (∀ l, 0 < V.action (e' i l)) ∧
        ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → F.MatchesAt L (G' i) s y)
    (hx : ∀ l, StrictMono (x l))
    (hu : ∀ l, IsEndDisc T₀ L R V (x l) c (fun a => starEnds p e e' (j a)) (u l))
    (hε : ∀ l, 0 < ε l) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hn : ∀ l, HasNeckAt N ρ D E p S₀ S₁ (ε l) (γ l (t l)) (s l) 0 0 (b l) (a' l) (b' l))
    (huW : ∀ l (z : ℍ), γ l (t l) z = u l z ∧ arcVelocity (γ l) (t l) z = W l z) :
    ∃ q t w : ℕ → Fin k → ℝ, (∀ l i, q l (p i) = b' l i ∧ t l (p i) = Real.exp (a' l i)) ∧
      IsNearStar T₀ L R V D E j c e e' F G G' x u (fun l => Real.exp (b l)) s q t w := by
  obtain ⟨hs, -, q, t', w, hq, hstar⟩ := h.exists_tendstoStar_of_hasNeckAt h.isSetting hT₀ hT j
    (e₀ := fun a => starEnds p e e' (j a)) (fun _ => rfl) hj hx hu (fun l z => (huW l z).1) hε hε₀
      hn
  simp only [sub_zero, Real.exp_zero, div_one, Complex.ofReal_zero, zero_add, Complex.ofReal_one,
    one_mul] at hstar
  obtain ⟨α, hα⟩ := h.isSetting.exists_isConicMap h.exists_exponent
  have hpos {i} (hi : 0 < V.action i) : 0 < α i := pos_of_mul_pos_left (hα i).1 hi.le
  have hlower := h.isEndDisc_lowerMap
    (T' := Function.extend p (fun i => (E i).target) fun _ => D.target)
      fun i => h.injective.extend_apply _ _ i
  have hne (l) {z : ℂ} (hz : z ∈ upperHalf) (hz' : ∀ i, z ≠ x l i) : (u l z).2 ≠ 0 :=
    (hu l).isBoundedCurve.toIsCurve.mapsTo ⟨hz', hz⟩
  refine ⟨q, t', w, hq, isNearStar_of_matchesAt h.injective h.isSpread.2.injective hT₀F hx hu
    (fun l => Real.exp_pos _) hstar ?_ fun i => ?_⟩
  · rcases hup with hup | ⟨hS₁, he, M, hM⟩
    · exact .of_forall fun l z hz hz' _ => hup _ (Real.exp_pos _) (fun h0 => by
        rw [(hn l).eq_zero h0, Real.exp_zero]) _ (hne l hz hz')
    · have h1 := hstar (1 / 2) (by norm_num)
      have h2 : ∀ i ∈ range p, 0 < α (e i) := forall_mem_range.2 fun i => hpos (h.action_pos.2 i)
      have h3 : ∀ i ∉ range p, α (e i) < 0 := fun i hi => neg_of_mul_pos_left (hα _).1 (he i hi).le
      filter_upwards [h1.eventually_lt_norm_top h.isEndDisc.2 (fun i hi => (hlower i hi).2)
        (fun i => (hα i).2) (hpos h.action_pos.1) h2 h3 (Real.tendsto_exp_atTop.comp hs)
          (fun l i _ => rfl) M] with l hl z hz hz' hw
      refine hM _ (Real.exp_pos _) _
        ((hl z hz (fun i hi => ?_) (forall_mem_range.2 hw)).trans_eq ?_)
      · by_cases hip : i ∈ range p
        · obtain ⟨i, rfl⟩ := hip
          exact ((h1.pos l _ ⟨i, rfl⟩).2.2.trans_le (hw i)).ne' (by rw [hi, sub_self, norm_zero])
        · obtain ⟨y, rfl⟩ := (h1.existsUnique i hip).exists
          exact hz' _ (hi.trans (congrArg _ (h1.free y hip l).1))
      · change Real.exp (s l) * ‖Real.exp (b l) • (u l z).2‖ = _
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
          add_comm, (hn l).add_eq_zero hS₁, Real.exp_zero, one_mul]
  · rcases hlow i with hlow | ⟨hS₀, he, M, hM, hM'⟩
    · exact .of_forall fun l z hz hz' _ => hlow _ (by positivity) (fun h0 => by
        rw [← Real.exp_add, add_comm, (hn l).add_eq_zero h0, Real.exp_zero]) _ (hne l hz hz')
    · have h1 := hstar 2 two_pos
      have h2 : ∀ y, source p k' y = p i → 0 < α (starEnds p e e' y) := by
        rintro (y | ⟨i', y⟩) hy
        · exact (y.2 ⟨i, hy.symm⟩).elim
        · obtain rfl := h.injective hy
          exact hpos (he y)
      filter_upwards [h1.eventually_norm_lower_lt h.isEndDisc.2 ⟨i, rfl⟩ (hlower _ ⟨i, rfl⟩).2
        (fun i => (hα i).2) (hpos (h.action_pos.2 i)) h2 hM] with l hl z hz hz' hw
      refine hM' _ (by positivity) _ (hne l hz hz') ((hl z hz (fun y _ => hz' _) hw).trans_eq' ?_)
      rw [(hn l).eq_zero hS₀, Real.exp_zero]
      simp [scaleFibre]

/-- **The equations of the discs along the velocities of discs near a building.** -/
theorem IsSignedStar.exists_levelForm_eq_zero {M' : Fin m → ℝ} {q t' w : ℕ → Fin k → ℝ}
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T G G' r r' C₀ C C' σD σE) (hF : F.IsComplex)
    (hρ : ∀ z ∈ D.readPoints, ∀ v, ‖v‖ ≤ ρ →
      ‖v‖ ≤ M * ‖nearby N D.target.acs (D.map z) v - D.map z‖)
    (hρ' : ∀ i, ∀ z ∈ (E i).readPoints, ∀ v, ‖v‖ ≤ ρ →
      ‖v‖ ≤ M' i * ‖nearby N (E i).target.acs ((E i).map z) v - (E i).map z‖)
    (hu : IsNearStar T₀ L R V D E j c e e' F G G' x u (fun l => Real.exp (b l)) s q t' w)
    (hq : ∀ l i, q l (p i) = b' l i ∧ t' l (p i) = Real.exp (a' l i))
    (hγ : ∀ l, IsSmoothArcAt (γ l) (t l))
    (huW : ∀ l (z : ℍ), γ l (t l) z = u l z ∧ arcVelocity (γ l) (t l) z = W l z)
    (hv : ∀ l, IsNeckVelocity N ρ D E S₀ S₁ (γ l) (t l) (s l) 0 0 (b l) (a' l) (b' l) (a l)) :
    ∃ (v : ℕ → ℂ → Vec) (v' : ℕ → Fin m → ℂ → Vec),
      (∀ z ∈ D.readPoints, Tendsto (fun l => v l z) atTop (𝓝 0)) ∧
      (∀ i, ∀ z ∈ (E i).readPoints, Tendsto (fun l => v' l i z) atTop (𝓝 0)) ∧
      ∀ᶠ l in atTop, ∃ (α β χ : ℝ) (α' β' : Fin m → ℝ), (S₀ = ⊥ → χ = 0) ∧ (S₁ = ⊥ → χ + a l = 0) ∧
        (∀ i, D.levelForm N G (v l) (u l) 1 0 (Real.exp (b l)) i (F.field (x l) (u l) (W l) +
          α • F.scalingField (x l) (u l) + β • F.translationField (x l) (u l) +
            χ • F.radialField (x l) (u l)) = 0) ∧
        ∀ y i, (E y).levelForm N (G' y) (v' l y) (u l) (t' l (p y)) (q l (p y))
          (Real.exp (s l) * Real.exp (b l)) i (F.field (x l) (u l) (W l) +
            α' y • F.scalingField (x l) (u l) + β' y • F.translationField (x l) (u l) +
              (χ + a l) • F.radialField (x l) (u l)) = 0 := by
  choose α β χ α' β' hχ hχ' hD hE using hv
  choose v hv hv₀ using fun l =>
    (hD l).exists_levelForm_eq_zero h.isSpread.1 (hγ l) (huW l) F G (x l)
  choose v' hv' hv₀' using fun l i =>
    (hE l i).exists_levelForm_eq_zero (h.isSpread_lower i).1 (hγ l) (huW l) F (G' i) (x l)
  simp only [Real.exp_zero, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add, mul_zero,
    sub_zero, add_zero] at hv hv₀ hv' hv₀'
  have him {k n : ℕ} {D : MarkedDisc k n} (hD : D.IsSpread) {z} (hz : z ∈ D.readPoints) :
      0 < z.im := by
    obtain ⟨j, hj⟩ := MarkedDisc.mem_readPoints.1 hz
    exact (hD.form_mem j z hj).1
  have hne {k n : ℕ} {D : MarkedDisc k n} {c : ν} {e : Fin k → ν} (hD : D.IsSpread)
      (hd : IsEndDisc D.target L R V D.point c e D.map) {z} (hz : z ∈ D.readPoints) :
      (D.map z).2 ≠ 0 := hd.isBoundedCurve.toIsCurve.mapsTo
    ⟨fun i hi => (him hD hz).ne' (by rw [hi, Complex.ofReal_im]), (him hD hz).le⟩
  have hlim (M : ℝ) {f : ℕ → Vec} {g : ℕ → Phase} {y : Phase} (hf : ∀ l, ‖f l‖ ≤ M * ‖g l - y‖)
      (hg : Tendsto g atTop (𝓝 y)) : Tendsto f atTop (𝓝 0) :=
    squeeze_zero_norm hf (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hg).const_mul M)
  refine ⟨v, v', fun z hz => ?_, fun i z hz => ?_, ?_⟩
  · refine hlim M (fun l => ?_) ((hu.tendstoStar.tendsto_apply h.injective
      (him h.isSpread.1 hz)).1 (hne h.isSpread.1 h.isEndDisc.2 hz))
    rw [← (hv l z hz).2]
    exact hρ z hz _ (hv l z hz).1
  · refine hlim (M' i) (fun l => ?_) ((hu.tendstoStar.tendsto_apply h.injective
      (him (h.isSpread_lower i).1 hz)).2 i (hne (h.isSpread_lower i).1 (h.isEndDisc_lower i).2 hz))
    have h1 := hv' l i z hz
    rw [Real.exp_add, ← (hq l i).1, ← (hq l i).2] at h1
    have h2 (y : Phase) : scaleFibre (Real.exp (s l)) (scaleFibre (Real.exp (b l)) y) =
        scaleFibre (Real.exp (b l) * Real.exp (s l)) y := by
      simp [scaleFibre, smul_smul, mul_comm]
    rw [h2, ← h1.2]
    exact hρ' i z hz _ h1.1
  · have h1 : ∀ᶠ l in atTop, ∀ z ∈ D.readPoints, ∀ X : ℂ → Phase,
        G.frame (scaleFibre (Real.exp (b l)) (u l z)) (F.field (x l) (u l) X z) =
          scaleFibre (Real.exp (b l)) (X z) :=
      (eventually_all_finset _).2 fun z hz => by
        have h2 : ∀ᶠ l in atTop, ∀ i, w l i ≤ z.im := eventually_all.2 fun i =>
          (hu.tendstoStar.tendsto_radius_zero i).eventually_le_const (him h.isSpread.1 hz)
        simpa using hu.top.eventually_frame_field hF h.isTame.1.toIsComplex (him h.isSpread.1 hz)
          (h2.mono fun l hl i _ => (hl i).trans (by simpa using Complex.im_le_norm (z - q l i)))
          (hne h.isSpread.1 h.isEndDisc.2 hz)
    have h2 (i) : ∀ᶠ l in atTop, ∀ z ∈ (E i).readPoints, ∀ X : ℂ → Phase,
        let y := q l (p i) + t' l (p i) * z
        (G' i).frame (scaleFibre (Real.exp (s l) * Real.exp (b l)) (u l y))
          (F.field (x l) (u l) X y) = scaleFibre (Real.exp (s l) * Real.exp (b l)) (X y) :=
      (eventually_all_finset _).2 fun z hz => by
        refine (hu.lower i).eventually_frame_field hF (h.isTame_lower i).1.toIsComplex
          (him (h.isSpread_lower i).1 hz) ?_ (hne (h.isSpread_lower i).1 (h.isEndDisc_lower i).2 hz)
        filter_upwards [(hu.tendstoStar.tendsto_radius _ ⟨i, rfl⟩).2.eventually_ge_atTop ‖z‖]
          with l hl
        exact (mul_comm _ _).trans_le ((le_div_iff₀ (hu.tendstoStar.pos l _ ⟨i, rfl⟩).1).1 hl)
    filter_upwards [h1, eventually_all.2 h2] with l h1 h2
    refine ⟨α l, β l, χ l, α' l, fun i => t' l (p i) * β' l i - α' l i * q l (p i), hχ l, hχ' l,
      hv₀ l h1, fun i => ?_⟩
    have h3 := hv₀' l i
    rw [Real.exp_add, mul_comm (Real.exp (b l)), ← (hq l i).1, ← (hq l i).2] at h3
    exact h3 (h2 i)

/-- **The direction of a neck** is known when discs near the building have necks that get longer in
it. -/
theorem IsSignedStar.isNeckDirection_of_eventually {n₀ : ℕ} {σ : ℤˣ} {A : Set HalfMap}
    {κ : HalfMap → (ℍ → Phase) → ℤ} {C₁ : Fin K → EndOperator}
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T G G' r r' C₀ C C' σD σE) (hF : F.IsComplex)
    (hT₀ : T₀ ∈ 𝒯) (hT₀F : EqOn T₀.acs F.acs punctured)
    (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (hup : (∀ s > 0, (S₀ = ⊥ → s = 1) → ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L G s y) ∨
      S₁ = ⊥ ∧ (∀ i ∉ range p, V.action (e i) < 0) ∧
        ∃ M, ∀ s > 0, ∀ y : Phase, M < ‖y.2‖ → F.MatchesAt L G s y)
    (hlow : ∀ i, (∀ s > 0, (S₁ = ⊥ → s = 1) → ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L (G' i) s y) ∨
      S₀ = ⊥ ∧ (∀ l, 0 < V.action (e' i l)) ∧
        ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → F.MatchesAt L (G' i) s y)
    (hA : HasSlices (S₀ ⊓ S₁) A) (hκ : IsDirection (S₀ ⊓ S₁) A κ)
    (hdir : F.Directs (S₀ ⊓ S₁) A
      (fun x u => IsEndDisc T₀ L R V x c (fun a => starEnds p e e' (j a)) u) r n₀ C₀ C₁ κ)
    (H : ∀ (x : ℕ → Fin K → ℝ) (u : ℕ → ℂ → Phase) (b s : ℕ → ℝ) (q t w : ℕ → Fin k → ℝ)
      (v : ℕ → ℂ → Vec) (v' : ℕ → Fin m → ℂ → Vec),
      IsNearStar T₀ L R V D E j c e e' F G G' x u b s q t w →
      (∀ z ∈ D.readPoints, Tendsto (fun l => v l z) atTop (𝓝 0)) →
      (∀ i, ∀ z ∈ (E i).readPoints, Tendsto (fun l => v' l i z) atTop (𝓝 0)) →
      ∀ᶠ l in atTop, ∀ (ξ : ℂ → Vec) (τ : ℤˣ) (α β χ a : ℝ) (α' β' : Fin m → ℝ), (S₀ = ⊥ → χ = 0) →
        (S₁ = ⊥ → χ + a = 0) →
        (∀ i, D.levelForm N G (v l) (u l) 1 0 (b l) i (ξ + α • F.scalingField (x l) (u l) +
          β • F.translationField (x l) (u l) + χ • F.radialField (x l) (u l)) = 0) →
        (∀ y i, (E y).levelForm N (G' y) (v' l y) (u l) (t l (p y)) (q l (p y))
          (Real.exp (s l) * b l) i (ξ + α' y • F.scalingField (x l) (u l) +
            β' y • F.translationField (x l) (u l) +
              (χ + a) • F.radialField (x l) (u l)) = 0) →
        F.HasSign (x l) (u l) r (Fin.snoc (α := fun _ => ℂ → Vec) (F.symmetries (x l) (u l) n₀) ξ)
          C₀ C₁ τ → (F.problem (x l) (u l) r).HasIndex (n₀ + 1) →
        (F.problem (x l) (u l) r).HasEnds C₀ C₁ →
        (∀ i, F.IsSolution (x l) (u l) r (F.symmetries (x l) (u l) n₀ i)) →
        F.IsSolution (x l) (u l) r ξ → 0 < (((σ * τ : ℤˣ) : ℤ) : ℝ) * a) :
    IsNeckDirection N D E p S₀ S₁ A κ σ := by
  have hne {k n : ℕ} {D : MarkedDisc k n} {c : ν} {e : Fin k → ν} (hD : D.IsSpread)
      (hd : IsEndDisc D.target L R V D.point c e D.map) (z) (hz : z ∈ D.readPoints) :
      (D.map z).2 ≠ 0 := by
    obtain ⟨j, hj⟩ := MarkedDisc.mem_readPoints.1 hz
    have him := (hD.form_mem j z hj).1
    exact hd.isBoundedCurve.toIsCurve.mapsTo
      ⟨fun i hi => him.ne' (by rw [hi, Complex.ofReal_im]), him.le⟩
  obtain ⟨ρ₀, hρ₀, M, hM⟩ := MarkedDisc.exists_norm_le_mul h.isSetting.isFamily h.isRetraction
    h.isEndDisc.1 (hne h.isSpread.1 h.isEndDisc.2)
  choose ρ' hρ' M' hM' using fun i => MarkedDisc.exists_norm_le_mul h.isSetting.isFamily
    h.isRetraction (h.isEndDisc_lower i).1 (hne (h.isSpread_lower i).1 (h.isEndDisc_lower i).2)
  refine isNeckDirection_of_affine h.isSpread.1 (fun i => (h.isSpread_lower i).1) hA hκ ?_
  filter_upwards [Ioo_mem_nhdsGT hρ₀, eventually_all.2 fun i => Ioo_mem_nhdsGT (hρ' i)]
    with ρ hρ hρ'
  by_contra hcon
  obtain ⟨ε, hε, hcon⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually self_mem_nhdsWithin)
  push Not at hcon
  choose hcon hε₀ using hcon
  choose γ t s b a' b' a hγ hγA hcr hn hv hcon using hcon
  choose x u W τ hx hu huW hind hends hsym hsol hsgn hτ using fun l =>
    hdir (γ l) (t l) (hγ l) (hγA l) (hcr l)
  obtain ⟨q, t', w, hq, hstar⟩ := h.exists_isNearStar hT₀ hT₀F hT hj hup hlow hx hu hε₀
    (tendsto_nhdsWithin_iff.1 hε).1 hn huW
  obtain ⟨v, v', hv₀, hv₀', hform⟩ := h.exists_levelForm_eq_zero hF
    (fun z hz v hv' => hM z hz v (hv'.trans hρ.2.le))
    (fun i z hz v hv => hM' i z hz v (hv.trans (hρ' i).2.le)) hstar hq hγ huW hv
  obtain ⟨l, ⟨α, β, χ, α', β', hχ, hχ', hQ, hQ'⟩, hl⟩ :=
    (hform.and (H x u _ s q t' w v v' hstar hv₀ hv₀')).exists
  have h1 := hl _ (τ l) α β χ (a l) α' β' hχ hχ' hQ hQ' (hsgn l) (hind l) (hends l) (hsym l)
    (hsol l)
  refine (hcon l).not_gt ?_
  rw [hτ l]
  exact_mod_cast h1

/-- **The direction of the neck of a building with discs at all punctures.** -/
theorem IsSignedStar.isNeckDirection_covered {D : MarkedDisc k 3} {E : ∀ i, MarkedDisc (k' i) 2}
    {A : Set HalfMap} {κ : HalfMap → (ℍ → Phase) → ℤ}
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T G G' r r' C₀ C C' σD σE)
    (hF : F.IsTame L ∧ F.SpansVelocities L) (hT₀ : T₀ ∈ 𝒯) (hT₀F : EqOn T₀.acs F.acs punctured)
    (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (hS₁ : S₁ = ⊥) (hp : ∀ i ∉ range p, V.action (e i) < 0)
    (hup : ∃ M, ∀ s > 0, ∀ y : Phase, M < ‖y.2‖ → F.MatchesAt L G s y)
    (hlow : ∀ i, G' i = F) (hA : HasSlices ⊥ A) (hκ : IsDirection ⊥ A κ)
    (hdir : F.Directs ⊥ A
      (fun x u => IsEndDisc T₀ L R V x c (fun a => starEnds p e e' (j a)) u) r 2 C₀
        (fun a => Sum.elim (fun i : {i // i ∉ range p} => C i) (fun y => C' y.1 y.2) (j a)) κ) :
    IsNeckDirection N D E p S₀ S₁ A κ (-(σD * ∏ i, σE i) : ℤˣ) := by
  subst hS₁
  rw [← inf_bot_eq S₀] at hA hκ hdir
  refine h.isNeckDirection_of_eventually hF.1.toIsComplex hT₀ hT₀F hT hj (.inr ⟨rfl, hp, hup⟩)
    (fun i => .inl fun s _ hs y _ => ?_) hA hκ hdir
      fun x u b s q t w v v' hu hv hv' => ?_
  · rw [hs rfl, hlow]
    exact F.matchesAt_one L y
  · filter_upwards [h.eventually_pos_covered hF hT₀ hu hj hv hv']
      with l hl ξ τ α β χ a α' β' _ hχ hQ _ hsgn hind hends hsym hsol
    rw [neg_mul]
    refine hl ξ τ α β a (fun i => ?_) hsgn hind hends hsym hsol
    rw [sub_eq_add_neg, ← _root_.neg_smul, ← eq_neg_of_add_eq_zero_left (hχ rfl)]
    exact hQ i

section Hanging

variable {ν : Type*} {k K n : ℕ} {k' : Fin 1 → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) 3} {p : Fin 1 → Fin k} {j : Fin K ≃ StarIndex p k'}
  {c : ν} {e : Fin k → ν} {e' : ∀ i, Fin (k' i) → ν} {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ}
  {V : Cylinders ν} {N : Phase → Phase} {T : ℝ → Target} {F : FramedTarget}
  {G' : Fin 1 → FramedTarget} {T₀ : Target} {r : Vec} {r' : Fin k → Vec} {C₀ : EndOperator}
  {C : Fin k → EndOperator} {C' : ∀ i, Fin (k' i) → EndOperator} {σD : ℤˣ} {σE : Fin 1 → ℤˣ}
  {S₀ S₁ : Subgroup ℝˣ} {A : Set HalfMap} {κ : HalfMap → (ℍ → Phase) → ℤ}

/-- The punctures of a building before the one where a disc hangs are those of the upper disc. -/
theorem Gluing.sum_source_lt (j : Fin K ≃ StarIndex p k') {f : StarIndex p k' → ℕ} {g : Fin k → ℕ}
    (h : ∀ i, f (.inl i) = g i) :
    ∑ a with source p k' (j a) < p 0, f (j a) = ∑ i with i < p 0, g i := by
  have hne {i} (hi : i < p 0) : i ∉ range p := fun ⟨i', h⟩ => by
    rw [Subsingleton.elim i' 0] at h
    exact hi.ne' h
  refine Finset.sum_nbij (fun a => source p k' (j a)) (fun a ha => by simpa using ha)
    (fun a ha a' _ h1 => ?_) (fun i hi => ?_) fun a ha => ?_
  · have ha : source p k' (j a) < p 0 := by simpa using ha
    exact (existsUnique_source j (hne ha)).unique rfl h1.symm
  · have hi : i < p 0 := by simpa using hi
    obtain ⟨a, h1⟩ := (existsUnique_source j (hne hi)).exists
    exact ⟨a, by simpa [h1] using hi, h1⟩
  · have ha := (Finset.mem_filter_univ _).1 ha
    rcases hja : j a with i | ⟨i, x⟩ <;> rw [hja] at ha
    · exact h i
    · obtain rfl := Subsingleton.elim 0 i
      exact (lt_irrefl _ ha).elim

/-- **The direction of the neck of a building with one disc hanging.** -/
theorem IsSignedStar.isNeckDirection_hanging
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T F G' r r' C₀ C C' σD σE)
    (hF : F.IsTame L ∧ F.SpansVelocities L) (hT₀ : T₀ ∈ 𝒯) (hT₀F : EqOn T₀.acs F.acs punctured)
    (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (hS₀ : S₀ = ⊥ ∧ n = 2 ∨ S₀ ≠ ⊥ ∧ n = 3 ∧ F.IsConic L)
    (hlow : (∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L (G' 0) s y) ∨
      S₀ = ⊥ ∧ (∀ l, 0 < V.action (e' 0 l)) ∧
        ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → F.MatchesAt L (G' 0) s y)
    (hA : HasSlices (S₀ ⊓ S₁) A) (hκ : IsDirection (S₀ ⊓ S₁) A κ)
    (hdir : F.Directs (S₀ ⊓ S₁) A
      (fun x u => IsEndDisc T₀ L R V x c (fun a => starEnds p e e' (j a)) u) r n C₀
        (fun a => Sum.elim (fun i : {i // i ∉ range p} => C i) (fun y => C' y.1 y.2) (j a)) κ) :
    IsNeckDirection N D E p S₀ S₁ A κ
      ((-1) ^ (∑ i with i < p 0, (C i).index) * (σD * σE 0) : ℤˣ) := by
  rw [← sum_source_lt j (f := fun a => (Sum.elim (fun i : {i // i ∉ range p} => C i)
    (fun y => C' y.1 y.2) a).index) fun _ => rfl]
  have hn : n = 2 ∨ n = 3 := hS₀.imp And.right fun h => h.2.1
  refine h.isNeckDirection_of_eventually hF.1.toIsComplex hT₀ hT₀F hT hj
    (.inl fun s hs hs' y hy => ?_) (Fin.forall_fin_one.2 (hlow.imp_left fun h s hs _ => h s hs))
      hA hκ hdir fun x u b s q t w v v' hu hv hv' => ?_
  · obtain ⟨h0, -⟩ | ⟨-, -, hF⟩ := hS₀
    · rw [hs' h0]
      exact F.matchesAt_one L y
    · exact hF.matchesAt hs hy
  · filter_upwards [h.eventually_pos_hanging hn hF hT₀ hu hj hv hv']
      with l hl ξ τ α β χ a α' β' hχ _ hQ hQ' hsgn hind hends hsym hsol
    rw [mul_assoc]
    refine hl ξ τ α β (α' 0) (β' 0) χ a (fun hn => hχ ?_) hQ (hQ' 0) hsgn hind hends hsym hsol
    exact (hS₀.resolve_right fun h => by simp [hn] at h).1

end Hanging

end KnotContact

end
