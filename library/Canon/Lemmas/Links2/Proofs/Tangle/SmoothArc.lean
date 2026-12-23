/-
Smooth parametrisations of the strands of a tangle over a disc.
-/
import Canon.Lemmas.Links2.Proofs.Tangle.Corner
import Canon.Lemmas.Links2.Proofs.Tangle.TangencyMove

/-!
# Smooth parametrisations of strands

An official strand over a disc is only continuous, but it runs along a smooth tangle.  So its
projection has a differentiable parametrisation, and the strands of a tangle in generic position
cross transversally.

## Main definitions and results

* `Published2.Links.TangleBox.SmoothArc`: the differentiable parametrisations.
* `Published2.Links.TangleBox.exists_smoothArc`: the strands have them.
* `Published2.Links.TangleBox.exists_parity_strands`: the parity of the number of crossings of a
  strand with a path that turns a corner at a crossing of two others.
-/

open Canon Set

noncomputable section

namespace Published2.Links.TangleBox

/-- The map `P` parametrises the projection of the arc `α`, along which the tangle `T` runs, by the
change `g` of the parameter, and its velocity is that of `T` up to sign. -/
structure SmoothArc {a c : ℕ} (T : TangleB a c) (α : ℝ → ℝ × ℝ × ℝ) (P : ℝ → ℝ × ℝ) (g : ℝ → ℝ) :
    Prop where
  differentiable : Differentiable ℝ P
  strictMonoOn : StrictMonoOn g (Icc 0 1)
  image_eq : g '' Icc 0 1 = Icc (g 0) (g 1)
  apply_eq : ∀ u ∈ Icc (0 : ℝ) 1, P (g u) = TangleB.proj (α u)
  deriv_eq : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v, (α u, v) ∈ T.jets ∧
    (deriv P (g u) = TangleB.proj v ∨ deriv P (g u) = -TangleB.proj v)

variable {n m : ℕ} {T : Tangle n m} {s w b : ℝ}

/-- The projection of a component is differentiable. -/
theorem hasDerivAt_proj_toBox (c : T.Component) (t : ℝ) :
    HasDerivAt (fun t => TangleB.proj (toBox s b (T.curve c t)))
      (TangleB.proj (deriv (fun t => toBox s b (T.curve c t)) t)) t := by
  have h := ((contDiff_toBox (s := s) (b := b) c).differentiable (by simp) t).hasDerivAt
  exact h.fst.prodMk h.snd.snd

theorem mem_jets_of_isShort (h : Fits T s w b) {σ : T.Strand} (hσ : IsShort T σ) {t : ℝ}
    (ht : t ∈ Icc σ.2.1 σ.2.2) :
    (toBox s b (T.curve σ.1 t), deriv (fun t => toBox s b (T.curve σ.1 t)) t) ∈ (box T h).jets := by
  obtain ⟨i | i, t₀, t₁⟩ := σ
  · exact Or.inl ⟨i, t, hσ.mem_Icc ht i rfl, rfl⟩
  · exact Or.inr ⟨i, t, rfl⟩

/-- An arc that runs over a strand has a differentiable parametrisation. -/
theorem exists_smoothArc (h : Fits T s w b) {σ : T.Strand} (hσ : IsShort T σ)
    {α : ℝ → ℝ × ℝ × ℝ} (hα : RunsOver T s b σ α) : ∃ P g, SmoothArc (box T h) α P g := by
  obtain ⟨f, -, hf, hf', hfα⟩ := hα
  have hd (t : ℝ) := hasDerivAt_proj_toBox (s := s) (b := b) σ.1 t
  have hI {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : f u ∈ Icc σ.2.1 σ.2.2 := hf' ▸ mem_image_of_mem f hu
  rcases hf with ⟨hf, h₀, h₁⟩ | ⟨hf, h₀, h₁⟩
  · refine ⟨fun t => TangleB.proj (toBox s b (T.curve σ.1 t)), f, fun t => (hd t).differentiableAt,
      hf, by rw [hf', h₀, h₁], fun u hu => congrArg TangleB.proj (hfα u hu), fun u hu =>
      ⟨_, hfα u hu ▸ mem_jets_of_isShort h hσ (hI hu), Or.inl (hd _).deriv⟩⟩
  · refine ⟨fun t => TangleB.proj (toBox s b (T.curve σ.1 (-t))), fun u => -f u,
      fun t => ((hd (-t)).scomp t (hasDerivAt_neg t)).differentiableAt, hf.neg, ?_, fun u hu => ?_,
      fun u hu => ⟨_, hfα u hu ▸ mem_jets_of_isShort h hσ (hI hu), Or.inr ?_⟩⟩
    · rw [h₀, h₁, ← image_neg_Icc, ← hf', image_image]
    · rw [neg_neg, hfα u hu]
    · have := (hd (- -f u)).scomp (-f u) (hasDerivAt_neg (-f u))
      rw [neg_neg] at this
      rw [show (fun t => TangleB.proj (toBox s b (T.curve σ.1 (-t)))) =
        (fun t => TangleB.proj (toBox s b (T.curve σ.1 t))) ∘ Neg.neg from rfl, this.deriv,
        neg_one_smul]

section Parity

variable {a c : ℕ} {S : TangleB a c} {α β γ : ℝ → ℝ × ℝ × ℝ} {P Q : ℝ → ℝ × ℝ} {f g : ℝ → ℝ}
  {z : ℝ × ℝ} {r : ℝ}

/-- The parametrisation of an arc run through backwards. -/
theorem SmoothArc.reverse (h : SmoothArc S α P f) :
    SmoothArc S (fun t => α (1 - t)) (fun t => P (-t)) fun u => -f (1 - u) := by
  have hI {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨h.differentiable.comp differentiable_neg, fun x hx y hy hxy =>
    neg_lt_neg (h.strictMonoOn (hI hy) (hI hx) (by linarith)), ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [sub_zero, sub_self, ← image_neg_Icc, ← h.image_eq, image_image]
    have := image_const_sub_Icc (1 : ℝ) 0 1
    rw [sub_self, sub_zero] at this
    conv_rhs => rw [← this, image_image]
  · rw [neg_neg, h.apply_eq _ (hI hu)]
  · obtain ⟨v, hv, hv'⟩ := h.deriv_eq _ (hI hu)
    refine ⟨v, hv, ?_⟩
    have := (h.differentiable (- -f (1 - u))).hasDerivAt.scomp (-f (1 - u)) (hasDerivAt_neg _)
    rw [show (fun t => P (-t)) = P ∘ Neg.neg from rfl, this.deriv, neg_one_smul, neg_neg,
      neg_eq_iff_eq_neg, neg_inj]
    exact hv'.symm

/-- The strands of a tangle in generic position cross transversally. -/
theorem SmoothArc.planeCross_ne_zero (hS : S.HasGenericProjection) (hα : SmoothArc S α P f)
    (hβ : SmoothArc S β Q g) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hne : α t ≠ β u) (e : TangleB.proj (α t) = TangleB.proj (β u)) :
    Link.planeCross (deriv P (f t)) (deriv Q (g u)) ≠ 0 := by
  obtain ⟨v, hv, hv'⟩ := hα.deriv_eq t ht
  obtain ⟨w, hw, hw'⟩ := hβ.deriv_eq u hu
  have := hS.2.1 _ hv _ hw hne e
  simp only [TangleB.det2] at this
  rcases hv' with h | h <;> rcases hw' with h' | h' <;> rw [h, h', Link.planeCross]
  · exact this
  · contrapose! this
    simp only [Prod.fst_neg, Prod.snd_neg] at this
    linarith
  · contrapose! this
    simp only [Prod.fst_neg, Prod.snd_neg] at this
    linarith
  · contrapose! this
    simp only [Prod.fst_neg, Prod.snd_neg] at this
    linarith

/-- The parameters of a part of an arc. -/
theorem SmoothArc.exists_eq (h : SmoothArc S α P f) {x y t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (f x) (f y)) : ∃ u ∈ Icc x y, f u = t := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨u, hu, rfl⟩ := h.image_eq.symm.subset
    ⟨(h.strictMonoOn.monotoneOn h₀ hx hx.1).trans ht.1,
      ht.2.trans (h.strictMonoOn.monotoneOn hy h₁ hy.2)⟩
  exact ⟨u, ⟨(h.strictMonoOn.le_iff_le hx hu).1 ht.1, (h.strictMonoOn.le_iff_le hu hy).1 ht.2⟩, rfl⟩

theorem IsStrandOver.mem_disc (h : IsStrandOver (disc z r) (openDisc z r) α) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : TangleB.proj (α t) ∈ disc z r := by
  rcases ht.1.eq_or_lt with rfl | h₀
  · exact h.2.2.2.1.1
  · rcases ht.2.eq_or_lt with rfl | h₁
    · exact h.2.2.2.2.1
    · have h' : Tangle.discSq z (TangleB.proj (α t)) < r ^ 2 := h.2.2.1 t ⟨h₀, h₁⟩
      exact h'.le

/-- The number of crossings of the strand `γ` with the path that runs along `α` up to a crossing
with `β`, and then along `β`, has a parity that depends on the ends only. -/
theorem exists_parity_strands (hS : S.HasGenericProjection)
    (hα : IsStrandOver (disc z r) (openDisc z r) α) (hβ : IsStrandOver (disc z r) (openDisc z r) β)
    (hγ : IsStrandOver (disc z r) (openDisc z r) γ) (sα : ∃ P g, SmoothArc S α P g)
    (sβ : ∃ P g, SmoothArc S β P g) (sγ : ∃ P g, SmoothArc S γ P g)
    (dα : Disjoint (α '' Icc 0 1) (γ '' Icc 0 1)) (dβ : Disjoint (β '' Icc 0 1) (γ '' Icc 0 1))
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxy : TangleB.proj (α x) = TangleB.proj (β y)) {A B : Finset (ℝ × ℝ)}
    (hA : ∀ p ∈ A, p ∈ Ioo 0 x ×ˢ Ioo 0 1) (hB : ∀ p ∈ B, p ∈ Ioo y 1 ×ˢ Ioo 0 1)
    (hA' : ∀ t ∈ Icc 0 x, ∀ u ∈ Icc (0 : ℝ) 1,
      TangleB.proj (α t) = TangleB.proj (γ u) ↔ (t, u) ∈ A)
    (hB' : ∀ t ∈ Icc y 1, ∀ u ∈ Icc (0 : ℝ) 1,
      TangleB.proj (β t) = TangleB.proj (γ u) ↔ (t, u) ∈ B) :
    ∃ k : ℤ, arcSide z (TangleB.proj (γ 0)) (TangleB.proj (γ 1)) (TangleB.proj (α 0)) -
        arcSide z (TangleB.proj (γ 0)) (TangleB.proj (γ 1)) (TangleB.proj (β 1)) = k ∧
      (Even k ↔ Even (A.card + B.card)) := by
  classical
  obtain ⟨P, f, sα⟩ := sα
  obtain ⟨Q, g, sβ⟩ := sβ
  obtain ⟨R, h, sγ⟩ := sγ
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the crossings in the new parameters
  have himg {α : ℝ → ℝ × ℝ × ℝ} {P : ℝ → ℝ × ℝ} {f : ℝ → ℝ} (sα : SmoothArc S α P f)
      (dα : Disjoint (α '' Icc 0 1) (γ '' Icc 0 1)) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
      (hy : y ∈ Icc (0 : ℝ) 1) {A : Finset (ℝ × ℝ)} (hA : ∀ p ∈ A, p ∈ Ioo x y ×ˢ Ioo 0 1)
      (hA' : ∀ t ∈ Icc x y, ∀ u ∈ Icc (0 : ℝ) 1,
        TangleB.proj (α t) = TangleB.proj (γ u) ↔ (t, u) ∈ A) :
      (∀ s ∈ A.image (Prod.map f h), s ∈ Ioo (f x) (f y) ×ˢ Ioo (h 0) (h 1) ∧
        Link.planeCross (deriv P s.1) (deriv R s.2) ≠ 0) ∧
      (∀ t ∈ Icc (f x) (f y), ∀ u ∈ Icc (h 0) (h 1),
        P t = R u ↔ (t, u) ∈ A.image (Prod.map f h)) ∧ (A.image (Prod.map f h)).card = A.card := by
    have hI {p : ℝ × ℝ} (hp : p ∈ A) : p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨⟨hx.1.trans (hA p hp).1.1.le, (hA p hp).1.2.le.trans hy.2⟩, Ioo_subset_Icc_self (hA p hp).2⟩
    have hinj {p q : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (e : Prod.map f h p = Prod.map f h q) : p = q :=
      Prod.ext (sα.strictMonoOn.injOn hp.1 hq.1 (Prod.ext_iff.1 e).1)
        (sγ.strictMonoOn.injOn hp.2 hq.2 (Prod.ext_iff.1 e).2)
    refine ⟨fun s hs => ?_, fun t ht u hu => ?_,
      Finset.card_image_of_injOn fun p hp q hq => hinj (hI hp) (hI hq)⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      have hp' := hA p hp
      have e := (hA' p.1 (Ioo_subset_Icc_self hp'.1) p.2 (hI hp).2).2 hp
      exact ⟨⟨⟨sα.strictMonoOn hx (hI hp).1 hp'.1.1, sα.strictMonoOn (hI hp).1 hy hp'.1.2⟩,
        sγ.strictMonoOn h₀ (hI hp).2 hp'.2.1, sγ.strictMonoOn (hI hp).2 h₁ hp'.2.2⟩,
        sα.planeCross_ne_zero hS sγ (hI hp).1 (hI hp).2 (fun e => dα.le_bot
          ⟨mem_image_of_mem _ (hI hp).1, e ▸ mem_image_of_mem _ (hI hp).2⟩) e⟩
    · obtain ⟨t, ht₀, rfl⟩ := sα.exists_eq hx hy ht
      obtain ⟨u, hu₀, rfl⟩ := sγ.exists_eq h₀ h₁ hu
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht₀.1, ht₀.2.trans hy.2⟩
      rw [sα.apply_eq t ht', sγ.apply_eq u hu₀, hA' t ht₀ u hu₀]
      refine ⟨fun hp => Finset.mem_image_of_mem (Prod.map f h) hp, fun hp => ?_⟩
      obtain ⟨p, hp, e⟩ := Finset.mem_image.1 hp
      rwa [← hinj (q := (t, u)) (hI hp) ⟨ht', hu₀⟩ e]
  obtain ⟨a₁, a₂, a₃⟩ := himg sα dα h₀ hx hA hA'
  obtain ⟨b₁, b₂, b₃⟩ := himg sβ dβ hy h₁ hB hB'
  have hd {α : ℝ → ℝ × ℝ × ℝ} {P : ℝ → ℝ × ℝ} {f : ℝ → ℝ} (sα : SmoothArc S α P f)
      (hα : IsStrandOver (disc z r) (openDisc z r) α) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
      (hy : y ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (f x) (f y)) : P t ∈ roundDisc z r := by
    obtain ⟨u, hu, rfl⟩ := sα.exists_eq hx hy ht
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩
    rw [sα.apply_eq u hu']
    exact hα.mem_disc hu'
  have hmain := exists_parity_corner (c := z) (r := r) (sα.strictMonoOn.monotoneOn h₀ hx hx.1)
    (sβ.strictMonoOn.monotoneOn hy h₁ hy.2) (sγ.strictMonoOn.monotoneOn h₀ h₁ zero_le_one)
    sα.differentiable sβ.differentiable sγ.differentiable (hd sα hα h₀ hx) (hd sβ hβ hy h₁)
    (hd sγ hγ h₀ h₁) (by rw [sα.apply_eq 0 h₀]; exact hα.2.2.2.1.2)
    (by rw [sβ.apply_eq 1 h₁]; exact hβ.2.2.2.2.2) (by
      rintro u (rfl | rfl)
      · rw [sγ.apply_eq 0 h₀]
        exact hγ.2.2.2.1.2
      · rw [sγ.apply_eq 1 h₁]
        exact hγ.2.2.2.2.2) (by rw [sα.apply_eq x hx, sβ.apply_eq y hy, hxy]) a₁ b₁ a₂ b₂
  rwa [a₃, b₃, sα.apply_eq 0 h₀, sβ.apply_eq 1 h₁, sγ.apply_eq 0 h₀, sγ.apply_eq 1 h₁] at hmain

end Parity

end Published2.Links.TangleBox
