/-
Potentials of rectangles under the turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.GluedPotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndRates
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Ends
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Fields

/-!
# Turned potentials

For the structure `i` the turned term is the term at the turned point times the conjugate of the
derivative of the turn.  Its four ends are those of the term, permuted cyclically, and the two that
change between an end of the strip and a puncture change their sign.  The limits are uniform when
the height varies, so families of terms with limits at their ends turn to such families.

## Main definitions

* `FloerTheory.RectangleSigns.turnedEnds`: the turned ends.
* `FloerTheory.RectangleSigns.turnedPotential`: the turned term for the structure `i`.
* `FloerTheory.RectangleSigns.HasEndLimits`: families of terms with limits at the four ends.

## Main results

* `FloerTheory.RectangleSigns.HasEndLimits.turned`: the limits of turned families.
* `FloerTheory.RectangleSigns.isRectanglePotential_turned`: **turned potentials are potentials**.
* `FloerTheory.RectangleSigns.rectangleModelMap_turned`: **their operators correspond**.
-/

open scoped ComplexConjugate
open MeasureTheory Set Filter Topology FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation Complex
open FloerAnalysis.Gauge (mulI mulI_apply)
open HeegaardFloer (strip)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {k : ℝ} {φ : Fin 4 → Fin d → ℝ}

/-- The four ends of a turned potential. -/
def turnedEnds (φ : Fin 4 → Fin d → ℝ) : Fin 4 → Fin d → ℝ :=
  ![φ 1, φ 2, -φ 3, -φ 0]

/-- Generic ends turn to generic ends. -/
theorem isGenericEnds_turnedEnds (hφ : IsGenericEnds φ) : IsGenericEnds (turnedEnds φ) := by
  intro i j n
  fin_cases i
  · simpa [turnedEnds] using hφ 1 j n
  · simpa [turnedEnds] using hφ 2 j n
  all_goals
    intro h
    simp only [turnedEnds] at h
  · exact hφ 3 j (-n) (by simp at h ⊢; linarith)
  · exact hφ 0 j (-n) (by simp at h ⊢; linarith)

/-- The term of order zero at the turned points, for the structure `i`. -/
def turnedPotential (k : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  turnedTerm (turnStrip k) (turnDeriv k) (fun _ => mulI d) B

/-- It is the term at the turned point times the conjugate of the derivative. -/
theorem turnedPotential_apply (k : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    turnedPotential k B x =
      conj (turnDeriv k (equivRealProdCLM.symm x)) • B (holoMap (turnStrip k) x) := by
  ext v i
  simp [turnedPotential, turnedTerm, Complex.ext_iff, sub_eq_add_neg]

/-- In the coordinate at a puncture a term is multiplied by the conjugate of a rate. -/
theorem cornerPullTerm_mulI (c : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (w : ℝ × ℝ) :
    cornerPullTerm c (fun _ => mulI d) B w =
      conj (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)))⁻¹ •
        B (holoMap (cornerInv c) w) := by
  ext v i
  simp [cornerPullTerm, cornerFactor_apply, Complex.ext_iff, sub_eq_add_neg, neg_div]

/-- Terms with limits at the four ends of the strips of a family of heights, uniformly along a
filter of parameters. -/
structure HasEndLimits {ι : Type*} (H : ι → ℝ) (φ : Fin 4 → Fin d → ℝ)
    (B : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (l : Filter ι) : Prop where
  top : Tendsto (fun q : ι × ℝ × ℝ => B q.1 q.2) (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ atTop))
    (𝓝 (diagI (φ 3)))
  bot : Tendsto (fun q : ι × ℝ × ℝ => B q.1 q.2) (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot))
    (𝓝 (diagI (φ 0)))
  first : Tendsto (fun q : ι × ℝ × ℝ => cornerPullTerm 0 (fun _ => mulI d) (B q.1) q.2)
    (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot)) (𝓝 (diagI (φ 1)))
  second : Tendsto (fun q : ι × ℝ × ℝ => cornerPullTerm (H q.1) (fun _ => mulI d) (B q.1) q.2)
    (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot)) (𝓝 (diagI (φ 2)))

/-- Limits at each abscissa are uniform on the compact interval. -/
theorem tendsto_principal_prod_of_forall {α : Type*} {A : ℝ × ℝ → α} {y : Filter α}
    {l : Filter ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto A ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) y) :
    Tendsto A (𝓟 (Icc (0 : ℝ) 1) ×ˢ l) y := by
  intro U hU
  rw [mem_map]
  suffices ∃ V ∈ l, Icc (0 : ℝ) 1 ×ˢ V ⊆ A ⁻¹' U by
    obtain ⟨V, hV, hs⟩ := this
    exact mem_of_superset (prod_mem_prod (mem_principal_self _) hV) hs
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).induction_on
    (p := fun S => ∃ V ∈ l, S ×ˢ V ⊆ A ⁻¹' U) ⟨univ, univ_mem, by simp⟩ ?_ ?_ fun s hs => ?_
  · rintro S S' hSS ⟨V, hV, hs⟩
    exact ⟨V, hV, (prod_mono hSS le_rfl).trans hs⟩
  · rintro S S' ⟨V, hV, hs⟩ ⟨V', hV', hs'⟩
    refine ⟨V ∩ V', inter_mem hV hV', ?_⟩
    rintro ⟨a, b⟩ ⟨ha | ha, hb, hb'⟩
    · exact hs ⟨ha, hb⟩
    · exact hs' ⟨ha, hb'⟩
  · obtain ⟨S, hS, V, hV, hsub⟩ := mem_prod_iff.1 (h s hs hU)
    exact ⟨S, hS, V, hV, hsub⟩

/-- A potential has its limits, along every filter of parameters. -/
theorem IsRectanglePotential.hasEndLimits {h : ℝ}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsRectanglePotential h φ B) (hh : h ≠ 0)
    {ι : Type*} (l : Filter ι) : HasEndLimits (fun _ : ι => h) φ (fun _ => B) l := by
  obtain ⟨_, ht⟩ := hB.top
  obtain ⟨_, hb⟩ := hB.bot
  obtain ⟨_, h₁⟩ := hB.corner ⟨0, by simp⟩
  obtain ⟨_, h₂⟩ := hB.corner ⟨h, by simp⟩
  exact ⟨(tendsto_principal_prod_of_forall ht.tendsto_term).comp tendsto_snd,
    (tendsto_principal_prod_of_forall hb.tendsto_term).comp tendsto_snd,
    (tendsto_principal_prod_of_forall (by simpa [cornerEnds, diagI] using h₁.tendsto_term)).comp
      tendsto_snd,
    (tendsto_principal_prod_of_forall (by simpa [cornerEnds, hh, diagI] using h₂.tendsto_term)).comp
      tendsto_snd⟩

/-- A continuous term with the limits is a potential. -/
theorem HasEndLimits.isRectanglePotential {ι : Type*} {l : Filter ι} [l.NeBot] {h : ℝ}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : HasEndLimits (fun _ : ι => h) φ (fun _ => B) l)
    (hc : ContinuousOn B (puncturedStrip ({0, h} : Finset ℝ))) : IsRectanglePotential h φ B := by
  have key : ∀ {l' : Filter ℝ} {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      Tendsto (fun q : ι × ℝ × ℝ => A q.2) (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ l')) (𝓝 L) →
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto A ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l') (𝓝 L) := by
    intro l' A L hA s _
    refine Tendsto.mono_left ?_ (prod_mono (show 𝓝[Icc (0 : ℝ) 1] s ≤ 𝓟 (Icc 0 1) from
      inf_le_right) le_rfl)
    intro U hU
    obtain ⟨P, hP, V, hV, hsub⟩ := mem_prod_iff.1 (hA hU)
    obtain ⟨i, hi⟩ := Filter.nonempty_of_mem hP
    exact mem_map.2 (mem_of_superset hV fun x hx =>
      show (fun q : ι × ℝ × ℝ => A q.2) (i, x) ∈ U from hsub (mk_mem_prod hi hx))
  refine
    { sq := fun _ _ _ _ v => by simp [smul_smul]
      start := fun _ => rfl
      tamed := fun _ _ _ _ => ⟨standardForm d, fun v hv => ⟨(isTamingForm_standardForm d).pos v hv,
        by simpa using (isTamingForm_standardForm d).pos v hv⟩,
        fun _ u w hu hw => standardForm_real hu hw⟩
      contDiffOn := contDiffOn_const
      continuousOn_term := hc
      top := ⟨_, isTurnedEnd_mulI (key hB.top)⟩
      bot := ⟨_, isTurnedEnd_mulI (key hB.bot)⟩
      corner := fun c => ⟨_, isTurnedEnd_mulI ?_⟩ }
  rcases c with ⟨c, hc⟩
  rcases Finset.mem_insert.1 hc with rfl | hc'
  · simpa [cornerEnds] using key hB.first
  · obtain rfl := Finset.mem_singleton.1 hc'
    by_cases h0 : c = 0
    · simpa [cornerEnds, h0] using key (A := cornerPullTerm 0 (fun _ => mulI d) B) hB.first
    · simpa [cornerEnds, h0] using key hB.second

section Turned

variable {ι : Type*} {l : Filter ι} {K : ι → ℝ} {k₀ : ℝ}
  {B : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Eventually in an end the abscissa is in the interval. -/
theorem eventually_abscissa_mem (m : Filter ℝ) :
    ∀ᶠ q : ι × ℝ × ℝ in l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ m), q.2.1 ∈ Icc (0 : ℝ) 1 :=
  (tendsto_fst.comp tendsto_snd).eventually (mem_principal_self _)

/-- The height in an end runs along its filter. -/
theorem tendsto_height (m : Filter ℝ) :
    Tendsto (fun q : ι × ℝ × ℝ => q.2.2) (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ m)) m :=
  tendsto_snd.comp tendsto_snd

/-- A family is carried along a map of the points that keeps the abscissas in the interval. -/
theorem tendsto_end_point {m m' : Filter ℝ} {f : ι × ℝ × ℝ → ℝ × ℝ}
    (h₁ : ∀ᶠ q in l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ m), (f q).1 ∈ Icc (0 : ℝ) 1)
    (h₂ : Tendsto (fun q => (f q).2) (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ m)) m') :
    Tendsto (fun q => (q.1, f q)) (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ m))
      (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ m')) :=
  tendsto_fst.prodMk ((tendsto_principal.2 h₁).prodMk h₂)

/-- **The limits at the ends of a turned family.** -/
theorem HasEndLimits.turned (hK : Tendsto K l (𝓝 k₀)) (hk₀ : 0 < k₀)
    (hB : HasEndLimits (fun i => dualHeight (K i)) φ B l) :
    HasEndLimits K (turnedEnds φ) (fun i => turnedPotential (K i) (B i)) l := by
  have key : ∀ j : Fin 4, Tendsto
      (fun q : ι × ℝ × ℝ => rectangleEndTerm (K q.1) (fun _ => mulI d)
        (turnedPotential (K q.1) (B q.1)) j q.2)
      (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j))
      (𝓝 (turnEndSign j • diagI (φ (j + 1)))) := fun j =>
    tendsto_turnedTerm_ends (M := ‖mulI d‖) (L := fun _ _ => mulI d) (B := B)
      (A := fun j => diagI (φ j)) hK hk₀ j
      (Eventually.of_forall fun _ => ⟨le_rfl, fun u => by simp [smul_smul]⟩) (by
        fin_cases j
        exacts [hB.first, hB.second, hB.top, hB.bot])
  have hneg : ∀ a : Fin d → ℝ, (-1 : ℝ) • diagI a = diagI (-a) := fun a => by
    ext v i
    simp [diagI]
  exact
    { top := by
        simpa [rectangleEndTerm, rectangleEndFilter, turnEndSign, turnedEnds, hneg] using key 3
      bot := by simpa [rectangleEndTerm, rectangleEndFilter, turnEndSign, turnedEnds] using key 0
      first := by
        simpa [rectangleEndTerm, rectangleEndFilter, turnEndSign, turnedEnds] using key 1
      second := by
        simpa [rectangleEndTerm, rectangleEndFilter, turnEndSign, turnedEnds, hneg] using key 2 }

end Turned

/-- The turned points are continuous in the height and the point. -/
theorem continuousOn_turnStrip_family :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => holoMap (turnStrip p.1) p.2)
      {p | p.2 ∈ puncturedStrip ({0, p.1} : Finset ℝ)} := by
  refine equivRealProdCLM.continuous.comp_continuousOn
    ((continuousOn_cornerInv (c := 0)).comp (f := fun p : ℝ × ℝ × ℝ =>
      equivRealProdCLM.symm p.2 - p.1 * I) (by fun_prop) fun p hp => ⟨?_, ?_⟩)
  · simpa [equivRealProdCLM_symm_apply] using hp.1.1
  · rw [cexp_neg_eq_inv_cornerExp]
    exact fun h => cornerExp_ne_one_of_mem hp (by simp) (inv_eq_one.1 h)

/-- So is the derivative of the turn. -/
theorem continuousOn_turnDeriv_family :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => turnDeriv p.1 (equivRealProdCLM.symm p.2))
      {p | p.2 ∈ puncturedStrip ({0, p.1} : Finset ℝ)} := by
  have hE : Continuous fun p : ℝ × ℝ × ℝ => cornerExp p.1 (equivRealProdCLM.symm p.2) := by
    simp only [cornerExp]
    fun_prop
  simp only [turnDeriv, cornerDeriv]
  exact (continuousOn_const.add (hE.continuousOn.div (continuousOn_const.sub hE.continuousOn)
    fun p hp => sub_ne_zero.2 (cornerExp_ne_one_of_mem hp (by simp)).symm)).neg

/-- **A turned potential is a potential** with the turned ends. -/
theorem isRectanglePotential_turned (hk : 0 < k)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsRectanglePotential (dualHeight k) φ B) :
    IsRectanglePotential k (turnedEnds φ) (turnedPotential k B) := by
  have h₀ : HasEndLimits (fun i : Unit => dualHeight ((fun _ : Unit => k) i)) φ (fun _ => B)
      (pure ()) := hB.hasEndLimits (dualHeight_pos hk).ne' _
  have h₁ : HasEndLimits (fun _ : Unit => k) (turnedEnds φ) (fun _ => turnedPotential k B)
      (pure ()) := h₀.turned (K := fun _ : Unit => k) (k₀ := k) tendsto_const_nhds hk
  refine h₁.isRectanglePotential ?_
  have hmap : MapsTo (fun x => ((k, x) : ℝ × ℝ × ℝ)) (puncturedStrip ({0, k} : Finset ℝ))
      {p | p.2 ∈ puncturedStrip ({0, p.1} : Finset ℝ)} := fun x hx => hx
  refine ContinuousOn.congr ?_ fun x _ => turnedPotential_apply k B x
  have hin : ContinuousOn (fun x => ((k, x) : ℝ × ℝ × ℝ))
      (puncturedStrip ({0, k} : Finset ℝ)) := (continuous_const.prodMk continuous_id).continuousOn
  have hd := continuousOn_turnDeriv_family.comp hin hmap
  simp only [Function.comp_def] at hd
  have h₁ : ContinuousOn (fun x : ℝ × ℝ => conj (turnDeriv k (equivRealProdCLM.symm x)))
      (puncturedStrip ({0, k} : Finset ℝ)) :=
    Continuous.comp_continuousOn (g := fun z : ℂ => conj z) continuous_conj hd
  have ht := continuousOn_turnStrip_family.comp hin hmap
  simp only [Function.comp_def] at ht
  have hBc : ContinuousOn B (puncturedStrip ({0, dualHeight k} : Finset ℝ)) :=
    hB.continuousOn_term
  have h₂ : ContinuousOn (fun x : ℝ × ℝ => B (holoMap (turnStrip k) x))
      (puncturedStrip ({0, k} : Finset ℝ)) :=
    ContinuousOn.comp (g := B) (f := fun x => holoMap (turnStrip k) x) hBc ht
      (mapsTo_turnStrip_puncturedStrip hk)
  exact h₁.smul h₂

/-- The constant structure `i` is one. -/
theorem mulI_field_props (d : ℕ) :
    (IsPuncturedTerm fun _ : ℝ × ℝ => mulI d - mulI d) ∧
      ∀ x ∈ interior (strip : Set (ℝ × ℝ)), ∀ v, (fun _ : ℝ × ℝ => mulI d) x (mulI d v) = -v :=
  ⟨⟨continuousOn_const, ‖mulI d - mulI d‖, fun _ _ => le_rfl⟩, fun _ _ v => by simp [smul_smul]⟩

/-- The turn on the right-hand sides for the structure `i`. -/
def turnTarget (hk : 0 < k) : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k :=
  turnFields hk (A := fun _ => mulI d) (A' := fun _ => mulI d) (mulI_field_props d).1
    (mulI_field_props d).1 (mulI_field_props d).2 (mulI_field_props d).2 fun _ _ => rfl

/-- **The operators of a potential and of the turned one correspond.** -/
theorem rectangleModelMap_turned {hh : 1 / 5 ≤ k} {hh' : 1 / 5 ≤ dualHeight k}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsRectanglePotential (dualHeight k) φ B) (ξ : RectangleW d hh') :
    rectangleModelMap hh (turnedPotential k B) (turnSections hh hh' ξ) =
      turnTarget (pos_of_fifth_le hh) (rectangleModelMap hh' B ξ) := by
  rw [← rectangleFieldMap_mulI hh _
      ((isRectanglePotential_turned (pos_of_fifth_le hh) hB).isPuncturedTerm hh),
    ← rectangleFieldMap_mulI hh' B (hB.isPuncturedTerm hh')]
  exact rectangleFieldMap_turn _ _ _ _ _ (hB.isPuncturedTerm hh')
    ((isRectanglePotential_turned (pos_of_fifth_le hh) hB).isPuncturedTerm hh) ξ

end FloerTheory.RectangleSigns

end
