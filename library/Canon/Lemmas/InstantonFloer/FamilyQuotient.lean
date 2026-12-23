/-
The moduli space over a family of translated pieces as a quotient by simultaneous translations.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear
import Canon.Lemmas.FurtherProofs.SingularCube.MovedPieces

/-!
# Simultaneous translations of the pieces

Over a family of cobordisms whose pieces are translated against each other, the translations of all
pieces by one time act on the solutions of the equations.  The moduli space over the translation
vectors of sum zero is the quotient by this action.

## Main result

* `SingularInstanton.TranslationFamily.exists_quotient_moduliSpace`: **the quotient.**
-/

open Set Filter Topology SingularInstanton TranslationFamily FurtherProofs.SingularCobordism
open FurtherProofs.SingularCube
open scoped ContDiff Quaternion

noncomputable section

namespace SingularInstanton

variable {S R : Set (ℝ × ℍ[ℝ])} {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {P P' : ℝ → Form → Form}
  {A u : PairPath} {c : ℝ}

/-! ### Translated data -/

private theorem slide_const (c : ℝ) (A : PairPath) : slide (fun _ => c) A = shift c A := by
  funext t
  simp [slide, shift, frameDeriv_const]

private theorem isSmoothSection_shift (h : IsSmoothSection W u) :
    IsSmoothSection (fun t => W (t - c)) (shift c u) :=
  ⟨h.1.comp (f := fun p : ℝ × ℍ[ℝ] => (p.1 - c, p.2)) (by fun_prop) fun _ hp => hp,
    fun a => (h.2.1 a).comp (f := fun p : ℝ × ℍ[ℝ] => (p.1 - c, p.2)) (by fun_prop) fun _ hp => hp,
    fun t => h.2.2 (t - c)⟩

private theorem isSurfaceFunctionOn_shift {U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
    (h : IsSurfaceFunctionOn S U ζ) (hS : ∀ p ∈ S, ‖p.2‖ = 1) :
    IsSurfaceFunctionOn (shearSet (fun _ => c) S) (shearSet (fun _ => c) U) fun t => ζ (t - c) :=
  h.shear hS contDiff_const

private theorem isSurface_shift (h : IsSurface S) : IsSurface (shearSet (fun _ => c) S) :=
  ⟨fun p hp => h.1 (p.1 - c, p.2) hp, fun t x hx => by
    obtain ⟨U, ζ, hU, hζ⟩ := h.2 (t - c) x hx
    exact ⟨_, _, hU, isSurfaceFunctionOn_shift hζ h.1⟩⟩

private theorem isSheet_shift (hS : IsSurface S) (h : IsSheet S R) :
    IsSheet (shearSet (fun _ => c) S) (shearSet (fun _ => c) R) := by
  have hc : Continuous fun p : ℝ × ℍ[ℝ] => (p.1 - c, p.2) := by fun_prop
  refine ⟨h.1.preimage hc, fun p hp => h.2.1 (p.1 - c, p.2) hp, fun p hp => ?_⟩
  obtain ⟨φ, U, ε, hε, hU, hpU, hφ, hφ0, hi, hinj, hR⟩ := h.2.2 (p.1 - c, p.2) hp
  have e : shearSet (fun _ => -c) (shearSet (fun _ => c) S) = S := by
    ext q
    simp [shearSet]
  have hd : fderiv ℝ (fun v => ((φ v).1 + c, (φ v).2)) 0 = fderiv ℝ φ 0 := by
    have : (fun v => ((φ v).1 + c, (φ v).2)) = fun v => φ v + (c, 0) := by
      funext v
      simp [Prod.ext_iff]
    rw [this, fderiv_add_const]
  have him {T : Set (ℝ × ℝ)} (hT : R ∩ U = φ '' T ∩ U) : shearSet (fun _ => c) R ∩
      shearSet (fun _ => c) U = (fun v => ((φ v).1 + c, (φ v).2)) '' T ∩
        shearSet (fun _ => c) U := by
    ext q
    have := Set.ext_iff.1 hT (q.1 - c, q.2)
    simp only [mem_inter_iff, mem_image, Prod.ext_iff] at this
    simp only [mem_inter_iff, mem_image, shearSet, mem_ofPred_eq, Prod.ext_iff, this,
      eq_sub_iff_add_eq]
  have hV {V ζ} (hp : p ∈ V) (hζ : IsSurfaceFunctionOn (shearSet (fun _ => c) S) V ζ) :
      (p.1 - c, p.2) ∈ shearSet (fun _ => -c) V ∧
        IsSurfaceFunctionOn S (shearSet (fun _ => -c) V) fun t => ζ (t - -c) :=
    ⟨by simpa [shearSet] using hp, by
      have := isSurfaceFunctionOn_shift (c := -c) hζ (isSurface_shift hS).1
      rwa [e] at this⟩
  refine ⟨fun v => ((φ v).1 + c, (φ v).2), shearSet (fun _ => c) U, ε, hε, hU.preimage hc, hpU,
    (hφ.fst.add contDiff_const).prodMk hφ.snd, by simp [hφ0], by rwa [hd], fun v hv w hw h => ?_,
    hR.imp (fun ⟨h1, h2⟩ => ⟨him h1, fun hpS => ⟨?_, fun V ζ hp hζ => ?_⟩⟩)
      fun ⟨h1, h2, h3⟩ => ⟨him h1, fun v hv => ?_, fun V ζ hp hζ => ?_⟩⟩
  · simp only [Prod.ext_iff, add_left_inj] at h
    exact hinj hv hw (Prod.ext h.1 h.2)
  · ext q
    have := Set.ext_iff.1 (h2 hpS).1 (q.1 - c, q.2)
    simpa [shearSet, Prod.ext_iff] using this
  · simpa using (h2 hpS).2 _ _ (hV hp hζ).1 (hV hp hζ).2
  · simpa [shearSet] using h2 v hv
  · simpa using h3 _ _ (hV hp hζ).1 (hV hp hζ).2

private theorem isSmoothOnCover_shift {U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
    (h : IsSmoothOnCover G U ζ) :
    IsSmoothOnCover (fun t => G (t - c)) (shearSet (fun _ => c) U) fun t => ζ (t - c) := by
  obtain ⟨Q, hQ, hQ2, hQG, hQ0⟩ := h
  refine ⟨fun q => Q ((q.1.1 - c, q.1.2), q.2), by fun_prop, fun p ξ r => hQ2 _ _ _,
    fun t x w hq hw v => ?_, fun t x w hq v z hz => ?_⟩
  · rw [surfaceDeriv_sub]
    exact hQG (t - c) x w hq hw v
  · rw [surfaceDeriv_sub] at hz
    exact hQ0 (t - c) x w hq v z hz

private theorem isOrbifoldMetricAlong_shift (hS : IsSurface S) (h : IsOrbifoldMetricAlong S G) :
    IsOrbifoldMetricAlong (shearSet (fun _ => c) S) fun t => G (t - c) := by
  refine ⟨fun t x hx hp => h.1 (t - c) x hx hp, fun t x hx => ?_⟩
  obtain ⟨U, ζ, Q, hU, hζ, hQ⟩ := h.2 (t - c) x hx
  obtain ⟨Q', hQ'⟩ := isSmoothOnCover_shift (c := c) ⟨Q, hQ⟩
  exact ⟨_, _, Q', hU, isSurfaceFunctionOn_shift hζ hS.1, hQ'⟩

private theorem isOrbifoldForm_shift {A₀ : PairPath} (hS : IsSurface S)
    (h : IsOrbifoldForm S W G A₀ u) :
    IsOrbifoldForm (shearSet (fun _ => c) S) (fun t => W (t - c)) (fun t => G (t - c)) (shift c A₀)
      (shift c u) := by
  intro t x hx
  obtain ⟨U, ζ, m, n, Λ, Ω, hU, hζ, hG, hΛ, hΩ, h⟩ := h (t - c) x hx
  refine ⟨_, _, m, fun i q => n i (q.1 - c, q.2), fun i q => Λ i (q.1 - c, q.2),
    fun i j q => Ω i j (q.1 - c, q.2), hU, isSurfaceFunctionOn_shift hζ hS.1,
    isSmoothOnCover_shift hG, fun i => (hΛ i).comp (by fun_prop), fun i j => (hΩ i j).comp
      (by fun_prop), fun t x w hq hx => ?_⟩
  have h' := h (t - c) x w hq hx
  have e (q : ℝ × ℍ[ℝ] × ℂ) : (q.1 - c, q.2) = q - (c, 0) := by simp [Prod.ext_iff]
  refine ⟨fun i => ⟨(h'.1 i).1, (h'.1 i).2.1, ?_⟩, fun v => ?_⟩
  · exact (h'.1 i).2.2.comp (f := fun q : ℝ × ℍ[ℝ] × ℂ => (q.1 - c, q.2)) _ (by fun_prop)
  · rw [surfaceDeriv_sub]
    refine ⟨(h'.2 v).1, fun i => ?_⟩
    have hd : fderiv ℝ (fun q : ℝ × ℍ[ℝ] × ℂ => n i (q.1 - c, q.2)) (t, x, w) =
        fderiv ℝ (n i) (t - c, x, w) := by
      simp only [e]
      rw [fderiv_comp_sub, ← e]
    rw [hd]
    exact (h'.2 v).2 i

private theorem isDecaying_shift {N N' : PairPath → ℝ → ℍ[ℝ] → ℝ}
    (hN : ∀ t x, N' (shift c u) t x = N u (t - c) x) (h : IsDecaying W N u) :
    IsDecaying (fun t => W (t - c)) N' (shift c u) := by
  obtain ⟨δ, hδ, C, hC⟩ := h
  refine ⟨δ, hδ, |C| * Real.exp (δ * |c|), fun t x hx => (hN t x).trans_le ?_⟩
  refine (hC _ x hx).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans ?_)
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  nlinarith [abs_sub_abs_le_abs_sub t c]

private theorem cobordismOperator_shift
    (hP : ∀ t b k, ∀ x ∈ W (t - c), P' t b k x = P (t - c) b k x) (A u : PairPath) :
    cobordismOperator (fun t => W (t - c)) (fun t => G (t - c)) P' (shift c A) (shift c u) =
      shift c (cobordismOperator W G P A u) := by
  funext t
  have hd (f : ℝ → ℍ[ℝ]) : deriv (fun s => f (s - c)) t = deriv f (t - c) :=
    deriv_comp_sub_const (f := f) ..
  refine Prod.ext (congrArg (W (t - c)).indicator (funext fun x => ?_)) (funext fun k =>
    indicator_congr fun x hx => ?_)
  · simp only [divergence, raise, shift]
    rw [hd fun s => Real.sqrt (G s x).det •
      ((G s x)⁻¹ 0 0 • (u s).1 x + ∑ l : Fin 3, (G s x)⁻¹ 0 l.succ • (u s).2 l x)]
    rfl
  · simp only [selfDualPart, electric, shift, hP _ _ _ x hx]
    simp only [fun k => hd fun s => (u s).2 k x]

private theorem mem_cobordismSections_shift
    (hP : ∀ t b k, ∀ x ∈ W (t - c), P' t b k x = P (t - c) b k x)
    (h : u ∈ cobordismSections W G P A) :
    shift c u ∈ cobordismSections (fun t => W (t - c)) (fun t => G (t - c)) P' (shift c A) := by
  refine ⟨isSmoothSection_shift h.1, isDecaying_shift (fun _ _ => rfl) h.2.1, ?_⟩
  rw [cobordismOperator_shift hP]
  exact ⟨isSmoothSection_shift h.2.2.1, isDecaying_shift (fun _ _ => rfl) h.2.2.2⟩

private theorem mem_cobordismGaugeOrbit_shift (h : u ∈ cobordismGaugeOrbit W A) :
    shift c u ∈ cobordismGaugeOrbit (fun t => W (t - c)) (shift c A) := by
  obtain ⟨g, hg, hn, h⟩ := h
  refine ⟨fun t => g (t - c), hg.comp (f := fun p : ℝ × ℍ[ℝ] => (p.1 - c, p.2)) (by fun_prop)
    fun _ hp => hp, fun t => hn (t - c), fun t x hx => ?_⟩
  rw [deriv_comp_sub_const (f := fun s => g s x)]
  exact h (t - c) x hx

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀}

private theorem isSingularCobordism_shift {s₁ s₀ : ℝ}
    (h : IsSingularCobordism W G P A S s₁ s₀ a₁ a₀) :
    IsSingularCobordism (fun t => W (t - c)) (fun t => G (t - c)) (fun t => P (t - c)) (shift c A)
      (shearSet (fun _ => c) S) (s₁ + c) (s₀ + c) a₁ a₀ := by
  obtain ⟨R, f₁, f₀, ⟨hs, hW⟩, ⟨hS, hR, hA, hG⟩, hf, h⟩ := h
  refine ⟨shearSet (fun _ => c) R, f₁, f₀, ⟨by gcongr, ?_⟩, ⟨isSurface_shift hS,
    isSheet_shift hS hR, ?_, isOrbifoldMetricAlong_shift hS hG⟩, hf, fun t => ?_⟩
  · rw [hW]
    rfl
  · rw [← slide_const]
    exact hA.shear hS.isClosed hR.1 (fun p hp => hp.elim (hS.1 p) (hR.2.1 p)) contDiff_const
  · have h' := h (t - c)
    rw [show s₁ - (t - c) = s₁ + c - t by ring, show t - c - s₀ = t - (s₀ + c) by ring] at h'
    exact ⟨fun ht => h'.1 (by linarith), fun ht => h'.2.1 (by linarith),
      fun h1 h2 => h'.2.2 (by linarith) (by linarith)⟩

namespace TranslationFamily

variable {N : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}
  {τ : Fin N → ℝ} {β₁ β₀ : Form}

private theorem slice_translate (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) (c : ℝ) (τ : Fin N → ℝ) :
    W (translate I c τ) = fun t => W τ (t - c) := by
  obtain ⟨B, S, ⟨-, hB, g₁, g₀, hS⟩, -, hW, -⟩ := h
  have hm (τ : Fin N → ℝ) (t : ℝ) {x : ℍ[ℝ]} {i : Fin N} (hi : i ∈ I) (hx : x ∈ B i) :
      movedTime B I τ t x = t - τ i := by
    rw [movedTime, Finset.sum_eq_single_of_mem i hi fun j hj hji => indicator_of_notMem
      (disjoint_right.1 (hB hj hi hji) hx) _, indicator_of_mem hx]
  funext t
  rw [(hW _).1, (hW _).1]
  ext x
  refine and_congr_right fun hx => and_congr_left' (not_congr ?_)
  change (movedTime B I _ t x, x) ∈ S ↔ (movedTime B I τ (t - c) x, x) ∈ S
  by_cases hxB : ∃ i ∈ I, x ∈ B i
  · obtain ⟨i, hi, hxi⟩ := hxB
    rw [hm _ _ hi hxi, hm _ _ hi hxi, translate, if_pos hi, sub_sub, add_comm c]
  · push Not at hxB
    exact (((hS _ x hx).1 (.inr hxB)).1).trans (((hS _ x hx).1 (.inr hxB)).1).symm

private theorem isSolution_translate (h : IsFamilyBetween I hI W G P A₀ a₁ a₀)
    (hG : ∀ τ c t, G (translate I c τ) (t + c) = G τ t)
    (hA₀ : ∀ τ c t, A₀ (translate I c τ) (t + c) = A₀ τ t) {A : PairPath}
    (hA : IsSolution I hI W G P A₀ a₁ a₀ τ β₁ β₀ A) (c : ℝ) :
    IsSolution I hI W G P A₀ a₁ a₀ (translate I c τ) β₁ β₀ (shift c A) := by
  have hW' := slice_translate h c τ
  have hG' : G (translate I c τ) = fun t => G τ (t - c) := funext fun t => by
    rw [← hG τ c, sub_add_cancel]
  have hA' : A₀ (translate I c τ) = shift c (A₀ τ) := funext fun t => by
    rw [shift, ← hA₀ τ c, sub_add_cancel]
  have hP' (t b k) : ∀ x ∈ W τ (t - c), P (translate I c τ) t b k x = P τ (t - c) b k x :=
    fun x hx => by
      obtain ⟨-, -, -, -, -, -, hP, -⟩ := h
      rw [← hP τ c (t - c) b k x hx, sub_add_cancel]
  have hl : lower I hI (translate I c τ) = lower I hI τ + c :=
    ((map_finset_inf' (OrderIso.addRight c) hI τ).trans
      (Finset.inf'_congr hI rfl fun i hi => (if_pos hi).symm)).symm
  have hu : upper I hI (translate I c τ) = upper I hI τ + c := by
    rw [upper, upper, add_right_comm]
    exact congrArg (· + 1) ((map_finset_sup' (OrderIso.addRight c) hI τ).trans
      (Finset.sup'_congr hI rfl fun i hi => (if_pos hi).symm)).symm
  have hr (t : ℝ) : TranslationFamily.reference I hI A₀ (translate I c τ) M₁ M₀ β₁ β₀ t =
      TranslationFamily.reference I hI A₀ τ M₁ M₀ β₁ β₀ (t - c) := by
    simp only [TranslationFamily.reference, hA', hl, hu, shift, sub_add_eq_sub_sub_swap,
      sub_sub_eq_add_sub, sub_right_comm t c]
  obtain ⟨⟨S, P', hS, hform⟩, hs, hd, he⟩ := hA
  obtain ⟨-, -, -, -, ⟨hS', -⟩, -⟩ := id hS
  simp only [IsSolution, hW', hG', hA', hl, hu, hr]
  refine ⟨⟨_, _, isSingularCobordism_shift hS, isOrbifoldForm_shift hS' hform⟩,
    isSmoothSection_shift hs, mem_cobordismSections_shift hP' hd, fun t k x hx => ?_⟩
  have := he (t - c) k x hx
  simp only [equation, selfDualPart, curvatureElectric, shift, hP' _ _ _ x hx] at this ⊢
  simpa only [fun k => deriv_comp_sub_const (f := fun s => (A s).2 k x)] using this

private theorem sum_translate (τ : Fin N → ℝ) (c : ℝ) :
    ∑ i, translate I c τ i = ∑ i, τ i + I.card * c := by
  have e (i : Fin N) : translate I c τ i = τ i + if i ∈ I then c else 0 := by
    rw [translate]
    split_ifs <;> simp
  simp [e, Finset.sum_add_distrib]

/-- **The moduli space `M̆(β₁, β₀)` is the quotient of `M(β₁, β₀)` by `ℝ`.**  Let a family of
cobordisms be given for all translation vectors, such that translations of all pieces by one time
carry the metrics and the model connections along.  Let `M` be the set of the pairs `(τ, [A])` of a
translation vector `τ` of the pieces in `I` and the gauge class of a solution `A` at `τ` between
gauge representatives of `β₁` and `β₀`, and let `σ c` translate the pieces and the connections by
the time `c`.  Then translations map `M` onto `M̆(β₁, β₀)`, and two points of `M` have one image if
and only if a translation carries one to the other. -/
theorem exists_quotient_moduliSpace (h : IsFamilyBetween I hI W G P A₀ a₁ a₀)
    (hG : ∀ τ c t, G (translate I c τ) (t + c) = G τ t)
    (hA₀ : ∀ τ c t, A₀ (translate I c τ) (t + c) = A₀ τ t)
    {M : Set ((Fin N → ℝ) × Set PairPath)}
    (hM : ∀ τ O, (τ, O) ∈ M ↔ (∀ i, i ∉ I → τ i = 0) ∧ ∃ B₁ ∈ a₁.gaugeClass β₁,
      ∃ B₀ ∈ a₀.gaugeClass β₀, ∃ A, IsSolution I hI W G P A₀ a₁ a₀ τ B₁ B₀ A ∧
        O = cobordismGaugeOrbit (W τ) A)
    {σ : ℝ → (Fin N → ℝ) × Set PairPath → (Fin N → ℝ) × Set PairPath}
    (hσ : ∀ c τ O, σ c (τ, O) = (translate I c τ, shift c '' O)) :
    ∃ q : M → moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀, q.Surjective ∧
      (∀ p, ∃ c, ((q p).1.1.1, (q p).1.2) = σ c p) ∧ ∀ p p', q p = q p' ↔ ∃ c, σ c p = p' := by
  have hn : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hI.card_ne_zero
  have hsh (c d : ℝ) (A : PairPath) : shift c (shift d A) = shift (c + d) A := funext fun t =>
    congrArg A (by ring)
  have hs0 (A : PairPath) : shift 0 A = A := funext fun t => congrArg A (sub_zero t)
  have hadd (c d p) : σ c (σ d p) = σ (c + d) p := by
    obtain ⟨τ, O⟩ := p
    rw [hσ, hσ, hσ, image_image]
    refine Prod.ext (funext fun i => ?_) (by simp only [hsh])
    simp only [translate]
    split_ifs <;> ring
  have hzero (p) : σ 0 p = p := by
    obtain ⟨τ, O⟩ := p
    rw [hσ]
    exact Prod.ext (funext fun i => by simp [translate]) (by simp [hs0])
  have horb (c : ℝ) (τ : Fin N → ℝ) (A : PairPath) : shift c '' cobordismGaugeOrbit (W τ) A =
      cobordismGaugeOrbit (W (translate I c τ)) (shift c A) := by
    rw [slice_translate h]
    refine Subset.antisymm (image_subset_iff.2 fun u hu => mem_cobordismGaugeOrbit_shift hu)
      fun u hu => ⟨shift (-c) u, ?_, by simp [hsh, hs0]⟩
    simpa [hsh, hs0] using mem_cobordismGaugeOrbit_shift (c := -c) hu
  have hσM (c) {p} (hp : p ∈ M) : σ c p ∈ M := by
    obtain ⟨τ, O⟩ := p
    obtain ⟨hτ, B₁, h₁, B₀, h₀, A, hA, rfl⟩ := (hM _ _).1 hp
    rw [hσ, hM]
    exact ⟨fun i hi => by rw [translate, if_neg hi, hτ i hi], B₁, h₁, B₀, h₀, shift c A,
      isSolution_translate h hG hA₀ hA c, horb c τ A⟩
  have hmem (O) : O ∈ moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ ↔ (↑O.1, O.2) ∈ M :=
    ⟨fun hO => (hM _ _).2 ⟨O.1.2.1, hO.2⟩, fun hO => ⟨h, ((hM _ _).1 hO).2⟩⟩
  have hex (p : M) :
      ∃ O : moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀, ∃ c, (O.1.1.1, O.1.2) = σ c p := by
    obtain ⟨⟨τ, O⟩, hp⟩ := p
    let c := -(∑ i, τ i) / I.card
    have hc : translate I c τ ∈ parameterSpace I :=
      ⟨fun i hi => by rw [translate, if_neg hi, ((hM _ _).1 hp).1 i hi], by
        rw [sum_translate, mul_div_cancel₀ _ hn, add_neg_cancel]⟩
    exact ⟨⟨(⟨_, hc⟩, shift c '' O), (hmem _).2 (hσ c τ O ▸ hσM c hp)⟩, c, (hσ c τ O).symm⟩
  have huniq {O O' : moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀} {c}
      (e : (O'.1.1.1, O'.1.2) = σ c (O.1.1.1, O.1.2)) : O' = O := by
    have hc : c = 0 := by
      have := sum_translate (I := I) O.1.1.1 c
      rw [hσ] at e
      rw [← (Prod.mk.inj e).1, O'.1.1.2.2, O.1.1.2.2, zero_add] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hn
    rw [hc, hzero] at e
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  choose q c hq using hex
  refine ⟨q, fun O => ⟨⟨_, (hmem _).1 O.2⟩, huniq (hq _)⟩, fun p => ⟨_, hq p⟩, fun p p' =>
    ⟨fun e => ⟨-c p' + c p, ?_⟩, fun ⟨d, hd⟩ => huniq (c := c p - d - c p') ?_⟩⟩
  · rw [← hadd, ← hq, e, hq, hadd, neg_add_cancel, hzero]
  · rw [hq, hq, hadd, ← hd, hadd]
    congr 1
    ring

end TranslationFamily

end SingularInstanton
