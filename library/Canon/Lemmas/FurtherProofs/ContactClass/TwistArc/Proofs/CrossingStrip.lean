/-
A strip of a page that crosses a twist annulus.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Feet
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.RingStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.StripDirection

/-!
# A strip across a twist annulus

Two disjoint connected parts of a page lie beside the two circles of a twist annulus and reach the
binding.  Then a strip crosses the first part, the annulus and the second part.

## Main results

* `FurtherProofs.ContactClass.IsTwistAnnulus.exists_crossingStrip`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **A strip across a twist annulus.**  The part `U` of the page lies outside the annulus and `V`
inside it, and both reach the binding.  Then a strip runs from the binding through `V` to the
annulus, across it along the radii and through `U` to the binding. -/
theorem IsTwistAnnulus.exists_crossingStrip {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {A : ℂ → M} (hA : IsTwistAnnulus o L π A) {U V W W' : Set M} (hW : IsOpen W)
    (hUW : U = W ∩ openPage L π) (hU : IsPreconnected U) (hW' : IsOpen W')
    (hVW : V = W' ∩ openPage L π) (hV : IsPreconnected V) (hUV : Disjoint U V)
    (hUR : Disjoint U (A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}))
    (hVR : Disjoint V (A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2)
    (hAU : A '' {z | 2 < ‖z‖ ∧ ‖z‖ < 2 + η} ⊆ U) (hAV : A '' {z | 1 - η < ‖z‖ ∧ ‖z‖ < 1} ⊆ V)
    {j j' : Fin n} {t t' : ℝ}
    (hUT : ∀ s r : ℝ, |s - t| < η → 0 < r → r < η → T j (s, ((-r : ℝ) : ℂ)) ∈ U)
    (hVT : ∀ s r : ℝ, |s - t'| < η → 0 < r → r < η → T j' (s, ((-r : ℝ) : ℂ)) ∈ V) :
    ∃ (F : ℝ × ℝ → M) (δ e : ℝ), 0 < e ∧ e ≤ 1 ∧ IsStripSystem π T δ (fun _ : Unit => F) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F p ∈ U ∪ V ∪ A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) ∧
      (∀ p : ℝ × ℝ, 1 / 3 ≤ p.1 → p.1 ≤ 2 / 3 → F p = polarStrip A 0 3 e p) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → F p = A z →
        p.1 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  set R : Set M := A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  have hUp : U ⊆ openPage L π := hUW.trans_subset inter_subset_right
  have hVp : V ⊆ openPage L π := hVW.trans_subset inter_subset_right
  have hRp : R ⊆ openPage L π := by
    rintro _ ⟨z, hz, rfl⟩
    exact hA.mem_openPage ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩
  have hnorm : ∀ {a b c : ℝ} {p : ℝ × ℝ}, 0 ≤ a + b * p.1 →
      ‖((a + b * p.1 : ℝ) : ℂ) * Complex.exp ((c * p.2 : ℝ) * Complex.I)‖ = a + b * p.1 :=
    fun h => norm_mul_exp h _
  -- the strips to the binding on either side
  obtain ⟨ε₁, hε₁, hJ₁⟩ := hA.exists_ringStrip hsm hπ hW hUW hU (a := 2) (b := 1) (by simp) hη
    hη2.le (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) (fun s hs u => by
      refine ⟨fun h => ?_, fun h => hAU ⟨_, ?_, rfl⟩⟩
      · by_contra! h'
        refine disjoint_left.1 hUR h ⟨_, ?_, rfl⟩
        rw [mem_ofPred_eq, hnorm (by linarith [hs.1])]
        exact ⟨by linarith [hs.1], by linarith⟩
      · rw [mem_ofPred_eq, hnorm (add_nonneg zero_le_two (mul_nonneg zero_le_one h.le))]
        exact ⟨lt_add_of_pos_right _ (mul_pos zero_lt_one h), by linarith [hs.2]⟩) hUT
  obtain ⟨ε₂, hε₂, hJ₂⟩ := hA.exists_ringStrip hsm hπ hW' hVW hV (a := 1) (b := -1) (by simp) hη
    hη2.le (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) (fun s hs u => by
      refine ⟨fun h => ?_, fun h => hAV ⟨_, ?_, rfl⟩⟩
      · by_contra! h'
        refine disjoint_left.1 hVR h ⟨_, ?_, rfl⟩
        rw [mem_ofPred_eq, hnorm
            (add_nonneg zero_le_one (mul_nonneg_of_nonpos_of_nonpos (by norm_num) h'))]
        exact ⟨le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (by norm_num) h'), by linarith
            [hs.1]⟩
      · rw [mem_ofPred_eq, hnorm (by linarith [hs.2])]
        exact ⟨by linarith [hs.2], by linarith⟩) hVT
  set e : ℝ := min 1 (min ε₁ ε₂)
  have he : 0 < e := lt_min one_pos (lt_min hε₁ hε₂)
  obtain ⟨J, δ₁, t₁, c₁, k₁, hδ₁, hδ₁4, hc₁, hk₁, hk₁3, hJc, hJi, hJU, hJs, hJd, hJ0, hJ1⟩ :=
    hJ₁ e he ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨J', δ₂, t₂, c₂, k₂, hδ₂, hδ₂4, hc₂, hk₂, hk₂3, hJ'c, hJ'i, hJ'V, hJ's, hJ'd, hJ'0,
    hJ'1⟩ := hJ₂ e he ((min_le_right _ _).trans (min_le_right _ _))
  have hJF : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, J p ∈ withFeet T U := fun p hp => by
    rcases hp.1.2.lt_or_eq with h | h
    · exact subset_withFeet (hJU p ⟨⟨hp.1.1, h⟩, hp.2⟩)
    · rw [show p = (1, p.2) from Prod.ext h rfl]
      exact mem_withFeet_of_straight_end (γ := fun s => J (s, p.2)) (fun s hs => hJU _ ⟨hs, hp.2⟩)
        hδ₁ (hδ₁4.trans (by norm_num)) hk₁ fun s hs => hJ1 s hs _ hp.2
  have hJ'F : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, J' p ∈ withFeet T V := fun p hp => by
    rcases hp.1.2.lt_or_eq with h | h
    · exact subset_withFeet (hJ'V p ⟨⟨hp.1.1, h⟩, hp.2⟩)
    · rw [show p = (1, p.2) from Prod.ext h rfl]
      exact mem_withFeet_of_straight_end (γ := fun s => J' (s, p.2)) (fun s hs => hJ'V _ ⟨hs, hp.2⟩)
        hδ₂ (hδ₂4.trans (by norm_num)) hk₂ fun s hs => hJ'1 s hs _ hp.2
  have hJA : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → J p ≠ A z :=
    fun p hp z h1 h2 h => disjoint_left.1 (disjoint_withFeet hUp hRp hUR) (hJF p hp)
      (subset_withFeet ⟨z, ⟨h1, h2⟩, h.symm⟩)
  have hJ'A : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → J' p ≠ A z :=
    fun p hp z h1 h2 h => disjoint_left.1 (disjoint_withFeet hVp hRp hVR) (hJ'F p hp)
      (subset_withFeet ⟨z, ⟨h1, h2⟩, h.symm⟩)
  -- the strip across the annulus
  obtain ⟨F, hFc, hFi, hFs, hFd, hF1, hF2, hF3⟩ := hA.exists_pastedStrip he (min_le_left _ _)
    (lt_min hδ₁ hδ₂) ((min_le_left _ _).trans hδ₁4) hJc hJ'c hJi hJ'i hJs hJ's hJd hJ'd
    (fun s hs u hu => by rw [hJ0 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ u hu, one_mul])
    (fun s hs u hu => by rw [hJ'0 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ u hu, neg_one_mul])
    hJA hJ'A fun p hp q hq h => disjoint_left.1 (disjoint_withFeet hUp hVp hUV) (hJF p hp)
      (h ▸ hJ'F q hq)
  have hFX : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F p ∈ U ∪ V ∪ R := fun p hp => by
    rcases lt_or_ge p.1 (1 / 3) with h | h
    · rw [hF1 p h]
      exact Or.inl (Or.inr (hJ'V _ ⟨⟨by linarith, by linarith [hp.1.1]⟩, by linarith [hp.2.2],
        by linarith [hp.2.1]⟩))
    rcases lt_or_ge (2 / 3) p.1 with h' | h'
    · rw [hF3 p h']
      exact Or.inl (Or.inl (hJU _ ⟨⟨by linarith, by linarith [hp.1.2]⟩, by linarith [hp.2.1],
        mul_le_of_le_one_right zero_le_one hp.2.2⟩))
    · rw [hF2 p h h']
      refine Or.inr ⟨_, ?_, rfl⟩
      rw [mem_ofPred_eq, hnorm (by linarith)]
      constructor <;> linarith
  have hpage : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, π (F p) = -1 ∧ F p ∉ ⋃ i, range (L i) :=
    fun p hp => union_subset (union_subset hUp hVp) hRp (hFX p hp)
  have hpage' : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, π (F p) = -1 ∧ F p ∉ ⋃ i, range (L i) :=
    fun p hp => hpage p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  -- it is straight at its ends
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, 3 * δ ≤ δ₁ ∧ 3 * δ ≤ δ₂ :=
    ⟨min δ₁ δ₂ / 3, div_pos (lt_min hδ₁ hδ₂) three_pos, by linarith [min_le_left δ₁ δ₂],
      by linarith [min_le_right δ₁ δ₂]⟩
  have hend1 : ∀ s ∈ Icc (1 - δ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      F (s, u) = T j (t₁ + c₁ * u, ((-(3 * k₁ * (1 - s)) : ℝ) : ℂ)) := fun s hs u hu => by
    rw [hF3 (s, u) (by linarith [hs.1]), hJ1 (-2 + 3 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (1 * u) (by rwa [one_mul]), one_mul, show k₁ * (1 - (-2 + 3 * s)) = 3 * k₁ * (1 - s) by ring]
  have hend0 : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1,
      F (s, u) = T j' (t₂ + -c₂ * u, ((-(3 * k₂ * s) : ℝ) : ℂ)) := fun s hs u hu => by
    rw [hF1 (s, u) (by linarith [hs.2]), hJ'1 (1 + -3 * s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (-1 * u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      show k₂ * (1 - (1 + -3 * s)) = 3 * k₂ * s by ring, show c₂ * (-1 * u) = -c₂ * u by ring]
  have hc₁0 : 0 < c₁ := hA.pos_of_straight_end hT hsm hπ hδ (by linarith) he hFs hFd hpage'
    (by
      filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
        (show ((1 / 2, 0) : ℝ × ℝ).1 ∈ Ioo (1 / 3 : ℝ) (2 / 3) by norm_num)] with p hp
      rw [hF2 p hp.1.le hp.2.le, polarStrip, zero_add]) hc₁ (mul_pos zero_lt_three hk₁)
          (by nlinarith)
    fun s hs u hu => hend1 s (Ioo_subset_Icc_self hs) u (Ioo_subset_Icc_self hu)
  have hc₂0 : 0 < c₂ := by
    have h := mul_neg_of_straight_ends hT hsm hπ one_pos hδ (by linarith) hFs hFd hpage' hc₁
      (neg_ne_zero.2 hc₂) (show 0 < 3 * k₁ from mul_pos zero_lt_three hk₁)
          (show 0 < 3 * k₂ from mul_pos zero_lt_three
          hk₂) (by nlinarith)
      (by nlinarith) (fun s hs u hu => hend1 s (Ioo_subset_Icc_self hs) u (Ioo_subset_Icc_self hu))
      fun s hs u hu => hend0 s (Ioo_subset_Icc_self hs) u (Ioo_subset_Icc_self hu)
    nlinarith
  refine ⟨F, δ, e, he, min_le_left _ _, ⟨hδ, by linarith, fun _ => hFc, fun _ => hFi,
    fun i l hil => absurd rfl hil, fun _ => hpage, fun _ => hFs, fun _ => hFd,
    fun _ => ⟨j, t₁, c₁, 3 * k₁, hc₁0, mul_pos zero_lt_three hk₁, by linarith, hend1⟩,
    fun _ => ⟨j', t₂, c₂, 3 * k₂, hc₂0, mul_pos zero_lt_three hk₂, by linarith, fun s hs u hu => by
      rw [hend0 s hs u hu, neg_mul, ← sub_eq_add_neg]⟩⟩, hFX, hF2, fun p hp z h1 h2 h => ⟨?_, ?_⟩⟩
  · by_contra! h'
    exact hJ'A _ ⟨⟨by linarith, by linarith [hp.1.1]⟩, by linarith [hp.2.2],
      by linarith [hp.2.1]⟩ z h1 h2 ((hF1 p h').symm.trans h)
  · by_contra! h'
    exact hJA _ ⟨⟨by linarith, by linarith [hp.1.2]⟩, by linarith [hp.2.1],
      mul_le_of_le_one_right zero_le_one hp.2.2⟩ z h1 h2 ((hF3 p h').symm.trans h)

end FurtherProofs.ContactClass

end
