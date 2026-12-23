/-
Values of isotopies that forget loops of poles off a link.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.View
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Forgetting loops of poles

For a link of the sphere and a loop of turned poles off it, the views give a loop of links of
space.  When the values of isotopies forget all these loops, moving the pole gives between two
views one morphism, and this morphism commutes with every motion of the link in the sphere that
keeps both poles off it, though the path of poles between them need not stay off it throughout.

## Main definitions and results

* `FloerLinks.Ball.ForgetsPoleLoops`, `FloerLinks.Ball.segTo_eq_of_loops`;
* `FloerLinks.Ball.ForgetsPoleLoops.segTo_eq`, `.changeView_eq`, `.changeView_comp`;
* `FloerLinks.Ball.ForgetsPoleLoops.changeView_comp_segTo`.
-/

open scoped Manifold ContDiff Topology
open Knot Metric Set CategoryTheory Filter

noncomputable section

namespace FloerLinks.Ball

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- The values forget every loop of views of one link of the sphere from a loop of poles. -/
def ForgetsPoleLoops : Prop :=
  ∀ (L : Link (𝓡 3) S₃ n) (γ : ℝ → E₃) (Q : ℝ → Link (𝓡 3) E₃ n) (hQ : Link.IsLinkFamily Q),
    ContDiff ℝ ∞ γ → (∀ u, Lasagna.IsView L (γ u) (Q u)) → γ 0 = γ 1 →
      ∀ {M : Link (𝓡 3) E₃ n} (h0 : Q 0 = M) (h1 : Q 1 = M), Ψ.segTo hQ 0 1 h0 h1 = 𝟙 _

variable {Ψ}

/-- The value of a family along a reparametrised segment of time. -/
theorem segTo_reparam {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : P → Link (𝓡 3) E₃ n} (hQ : Link.IsLinkFamily Q) {Q' : ℝ → Link (𝓡 3) E₃ n}
    (hQ' : Link.IsLinkFamily Q') {φ : ℝ → P} (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ u, Q' u = Q (φ u)) {a b : P} (ha : φ 0 = a) (hb : φ 1 = b)
    {M M' : Link (𝓡 3) E₃ n} (hM : Q a = M) (hM' : Q b = M')
    (hN : Q' 0 = M) (hN' : Q' 1 = M') :
    Ψ.segTo hQ' 0 1 hN hN' = Ψ.segTo hQ a b hM hM' := by
  subst ha hb
  rw [← Ψ.segTo_comp_path hQ hφ hM hM']
  exact Ψ.segTo_congr hQ' (hQ.comp hφ) (fun s => h _) hN hN' hM hM'

/-- Near a parameter whose link misses a compact set of turned poles every link misses it. -/
theorem eventually_poleOff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : P → Link (𝓡 3) S₃ n} (hU : Link.IsLinkFamily U) {K : Set E₃} (hK : IsCompact K) {p : P}
    (h : ∀ c ∈ K, ∀ i t, U p i t ≠ Lasagna.turnedPole c) :
    ∀ᶠ q in 𝓝 p, ∀ c ∈ K, ∀ i t, U q i t ≠ Lasagna.turnedPole c := by
  have key : ∀ i, ∀ᶠ q in 𝓝 p, ∀ x ∈ K ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      (U q i x.2 : EuclideanSpace ℝ (Fin 4)) ≠ Lasagna.turnedPole x.1 := fun i => by
    refine (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : Continuous fun z : P × E₃ × ℝ =>
        ((U z.1 i z.2.2 : EuclideanSpace ℝ (Fin 4)) -
          (Lasagna.turnedPole z.2.1 : EuclideanSpace ℝ (Fin 4))) :=
      ((continuous_subtype_val.comp (hU i).continuous).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
        (Lasagna.contDiff_coe_turnedPole.continuous.comp (continuous_fst.comp continuous_snd))
    have hne := sub_ne_zero.2 fun e => h x.1 hx.1 i x.2 (Subtype.ext e)
    exact (hc.continuousAt.eventually_ne hne).mono fun z hz e => hz (sub_eq_zero.2 e)
  filter_upwards [eventually_all.2 key] with q hq c hc i t e
  obtain ⟨s, hs, es⟩ := Function.Periodic.exists_mem_Ico₀ ((U q).periodic i) Real.two_pi_pos t
  exact hq i (c, s) ⟨hc, Ico_subset_Icc_self hs⟩ (congrArg Subtype.val (es.symm.trans e))

variable {L : Link (𝓡 3) S₃ n} {c c' c'' : E₃} {M M' M'' : Link (𝓡 3) E₃ n}

/-- Views of one link along two paths of poles, one after the other, are views along the joined
path, with the composite value. -/
theorem exists_views_twoPath {Q₁ Q₂ : ℝ → Link (𝓡 3) E₃ n} (h₁ : Link.IsLinkFamily Q₁)
    (h₂ : Link.IsLinkFamily Q₂) {γ₁ γ₂ : ℝ → E₃} (d₁ : ContDiff ℝ ∞ γ₁) (d₂ : ContDiff ℝ ∞ γ₂)
    (v₁ : ∀ u, Lasagna.IsView L (γ₁ u) (Q₁ u)) (v₂ : ∀ u, Lasagna.IsView L (γ₂ u) (Q₂ u))
    (hj : γ₁ 1 = γ₂ 0) (a₁ : Q₁ 0 = M) (b₁ : Q₁ 1 = M') (a₂ : Q₂ 0 = M') (b₂ : Q₂ 1 = M'') :
    ∃ (Q : ℝ → Link (𝓡 3) E₃ n) (hQ : Link.IsLinkFamily Q) (δ : ℝ → E₃) (h0 : Q 0 = M)
      (h1 : Q 1 = M''), ContDiff ℝ ∞ δ ∧ δ 0 = γ₁ 0 ∧ δ 1 = γ₂ 1 ∧
        (∀ u, Lasagna.IsView L (δ u) (Q u)) ∧ (∀ u, δ u ∈ range γ₁ ∪ range γ₂) ∧
        Ψ.segTo hQ 0 1 h0 h1 = Ψ.segTo h₁ 0 1 a₁ b₁ ≫ Ψ.segTo h₂ 0 1 a₂ b₂ := by
  have p0 : Link.Isotopy.profile 0 = 0 := Link.Isotopy.profile_of_le (by norm_num)
  have p1 : Link.Isotopy.profile 1 = 1 := Link.Isotopy.profile_of_ge (by norm_num)
  let δ : ℝ → E₃ := Link.Isotopy.twoPath γ₁ γ₂
  have hlo : ∀ t ≤ (1 / 2 : ℝ), δ t = γ₁ (Link.Isotopy.profile (2 * t)) := fun t ht =>
    Link.Isotopy.twoPath_of_le ht
  have hhi : ∀ t, (1 / 2 : ℝ) ≤ t → δ t = γ₂ (Link.Isotopy.profile (2 * t - 1)) :=
    fun t ht => Link.Isotopy.twoPath_of_ge hj ht
  have hoff : ∀ t i s, L i s ≠ Lasagna.turnedPole (δ t) := fun t i s => by
    rcases le_total t (1 / 2) with ht | ht
    · rw [hlo t ht]
      exact (v₁ _).poleOff.1 i s
    · rw [hhi t ht]
      exact (v₂ _).poleOff.1 i s
  have hδ : ContDiff ℝ ∞ δ := Link.Isotopy.contDiff_twoPath d₁ d₂
  obtain ⟨Q, hQ, hv⟩ := Lasagna.exists_view_family (P := ℝ) (U := fun _ => L)
    (fun i => (L.contMDiff i).comp contMDiff_snd) (γ := δ) hδ hoff
  have q0 : δ 0 = γ₁ 0 := by rw [hlo 0 (by norm_num), mul_zero, p0]
  have qh : δ (1 / 2) = γ₁ 1 := by rw [hlo _ le_rfl, mul_one_div_cancel two_ne_zero, p1]
  have q1 : δ 1 = γ₂ 1 := by
    rw [hhi 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, p1]
  have k0 : Q 0 = M := a₁ ▸ (hv 0).unique (by rw [q0]; exact v₁ 0)
  have kh : Q (1 / 2) = M' := b₁ ▸ (hv _).unique (by rw [qh]; exact v₁ 1)
  have k1 : Q 1 = M'' := b₂ ▸ (hv 1).unique (by rw [q1]; exact v₂ 1)
  refine ⟨Q, hQ, δ, k0, k1, hδ, q0, q1, hv, fun u => ?_, ?_⟩
  · rcases le_total u (1 / 2) with hu | hu
    · exact Or.inl ⟨_, (hlo u hu).symm⟩
    · exact Or.inr ⟨_, (hhi u hu).symm⟩
  rw [← Ψ.segTo_comp hQ k0 kh k1]
  congr 1
  · have hp := h₁.comp (φ := Link.Isotopy.profile) Link.Isotopy.contDiff_profile
    rw [← segTo_reparam (Ψ := Ψ) h₁ hp Link.Isotopy.contDiff_profile (fun _ => rfl) p0 p1 a₁ b₁
      (by rw [p0]; exact a₁) (by rw [p1]; exact b₁)]
    refine Ψ.segTo_congr_Icc hQ hp (fun s hs => (hv _).unique ?_) _ _ _ _
    rw [hlo _ (by simp; linarith [hs.2])]
    simp only [zero_add, sub_zero, smul_eq_mul, mul_one]
    rw [show (2 : ℝ) * (s * (1 / 2)) = s by ring]
    exact v₁ _
  · have hp := h₂.comp (φ := Link.Isotopy.profile) Link.Isotopy.contDiff_profile
    rw [← segTo_reparam (Ψ := Ψ) h₂ hp Link.Isotopy.contDiff_profile (fun _ => rfl) p0 p1 a₂ b₂
      (by rw [p0]; exact a₂) (by rw [p1]; exact b₂)]
    refine Ψ.segTo_congr_Icc hQ hp (fun s hs => (hv _).unique ?_) _ _ _ _
    simp only [zero_add, sub_zero, smul_eq_mul, mul_one]
    rw [hhi _ (by linarith [hs.1]), show (2 : ℝ) * (1 / 2 + s * (1 - 1 / 2)) - 1 = s by ring]
    exact v₂ _

/-- Families of views from poles in a set with the same ends have one value, when the loops of
poles in the set are forgotten. -/
theorem segTo_eq_of_loops {W : Set E₃}
    (hW : ∀ (γ : ℝ → E₃) (Q : ℝ → Link (𝓡 3) E₃ n) (hQ : Link.IsLinkFamily Q), ContDiff ℝ ∞ γ →
      (∀ u, Lasagna.IsView L (γ u) (Q u)) → γ 0 = γ 1 → (∀ u, γ u ∈ W) →
        ∀ {M : Link (𝓡 3) E₃ n} (h0 : Q 0 = M) (h1 : Q 1 = M), Ψ.segTo hQ 0 1 h0 h1 = 𝟙 _)
    {Q₁ Q₂ : ℝ → Link (𝓡 3) E₃ n} (h₁ : Link.IsLinkFamily Q₁)
    (h₂ : Link.IsLinkFamily Q₂) {γ₁ γ₂ : ℝ → E₃} (d₁ : ContDiff ℝ ∞ γ₁) (d₂ : ContDiff ℝ ∞ γ₂)
    (v₁ : ∀ u, Lasagna.IsView L (γ₁ u) (Q₁ u)) (v₂ : ∀ u, Lasagna.IsView L (γ₂ u) (Q₂ u))
    (w₁ : ∀ u, γ₁ u ∈ W) (w₂ : ∀ u, γ₂ u ∈ W)
    (e₀ : γ₁ 0 = γ₂ 0) (e₁ : γ₁ 1 = γ₂ 1) (a₁ : Q₁ 0 = M) (b₁ : Q₁ 1 = M') (a₂ : Q₂ 0 = M)
    (b₂ : Q₂ 1 = M') :
    Ψ.segTo h₁ 0 1 a₁ b₁ = Ψ.segTo h₂ 0 1 a₂ b₂ := by
  have hw : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  obtain ⟨Q, hQ, δ, k0, k1, hδ, q0, q1, hv, hrange, hval⟩ :=
    exists_views_twoPath (Ψ := Ψ) h₁ (h₂.comp hw) d₁ (d₂.comp hw) v₁ (fun u => v₂ (1 - u))
      (by simpa using e₁) a₁ b₁ (by simpa using b₂) (by simpa using a₂)
  have hmem : ∀ u, δ u ∈ W := fun u => by
    rcases hrange u with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    · exact w₁ r
    · exact w₂ _
  have hloop := hW δ Q hQ hδ hv (by simp [q0, q1, e₀]) hmem k0 k1
  rw [hval, segTo_reparam (Ψ := Ψ) h₂ (h₂.comp hw) hw (fun _ => rfl) (sub_zero 1) (sub_self 1)
    b₂ a₂] at hloop
  simpa [Category.assoc, Link.IsotopyFunctor.segTo_comp, Link.IsotopyFunctor.segTo_self] using
    congrArg (fun m => m ≫ Ψ.segTo h₂ 0 1 a₂ b₂) hloop

variable (hΨ : ForgetsPoleLoops Ψ)

include hΨ

/-- **Families of views of one link from poles with the same ends have one value.** -/
theorem ForgetsPoleLoops.segTo_eq {Q₁ Q₂ : ℝ → Link (𝓡 3) E₃ n} (h₁ : Link.IsLinkFamily Q₁)
    (h₂ : Link.IsLinkFamily Q₂) {γ₁ γ₂ : ℝ → E₃} (d₁ : ContDiff ℝ ∞ γ₁) (d₂ : ContDiff ℝ ∞ γ₂)
    (v₁ : ∀ u, Lasagna.IsView L (γ₁ u) (Q₁ u)) (v₂ : ∀ u, Lasagna.IsView L (γ₂ u) (Q₂ u))
    (e₀ : γ₁ 0 = γ₂ 0) (e₁ : γ₁ 1 = γ₂ 1) (a₁ : Q₁ 0 = M) (b₁ : Q₁ 1 = M') (a₂ : Q₂ 0 = M)
    (b₂ : Q₂ 1 = M') :
    Ψ.segTo h₁ 0 1 a₁ b₁ = Ψ.segTo h₂ 0 1 a₂ b₂ :=
  segTo_eq_of_loops (W := univ) (fun γ Q hQ hγ hv e _ _ h0 h1 => hΨ L γ Q hQ hγ hv e h0 h1)
    h₁ h₂ d₁ d₂ v₁ v₂ (fun _ => mem_univ _) (fun _ => mem_univ _) e₀ e₁ a₁ b₁ a₂ b₂

/-- Every path of views has the value of the change of view. -/
theorem ForgetsPoleLoops.changeView_eq {Q : ℝ → Link (𝓡 3) E₃ n} (hQ : Link.IsLinkFamily Q)
    {γ : ℝ → E₃} (hγ : ContDiff ℝ ∞ γ) (hv : ∀ u, Lasagna.IsView L (γ u) (Q u)) (h0 : γ 0 = c)
    (h1 : γ 1 = c') (hM : Q 0 = M) (hM' : Q 1 = M') (h : Lasagna.IsView L c M)
    (h' : Lasagna.IsView L c' M') :
    Lasagna.changeView Ψ h h' = Ψ.segTo hQ 0 1 hM hM' := by
  obtain ⟨-, -, -, dγ, e0, e1, hv'⟩ :=
    (Lasagna.exists_family_views h h').choose_spec.choose_spec
  exact hΨ.segTo_eq _ hQ dγ hγ hv' hv (e0.trans h0.symm) (e1.trans h1.symm) _ _ _ _

/-- The change from a view to itself is the identity. -/
theorem ForgetsPoleLoops.changeView_self (h h' : Lasagna.IsView L c M) :
    Lasagna.changeView Ψ h h' = 𝟙 _ := by
  have hc : Link.IsLinkFamily fun _ : ℝ => M := fun i => (M.contMDiff i).comp contMDiff_snd
  rw [hΨ.changeView_eq hc (γ := fun _ => c) contDiff_const (fun _ => h) rfl rfl rfl rfl h h',
    Ψ.segTo_const hc fun _ => rfl]

/-- Changes of view compose. -/
theorem ForgetsPoleLoops.changeView_comp (h : Lasagna.IsView L c M)
    (h' : Lasagna.IsView L c' M') (h'' : Lasagna.IsView L c'' M'') :
    Lasagna.changeView Ψ h h' ≫ Lasagna.changeView Ψ h' h'' = Lasagna.changeView Ψ h h'' := by
  obtain ⟨Q₁, γ₁, hQ₁, a₁, b₁, d₁, s₁, f₁, v₁⟩ := Lasagna.exists_family_views h h'
  obtain ⟨Q₂, γ₂, hQ₂, a₂, b₂, d₂, s₂, f₂, v₂⟩ := Lasagna.exists_family_views h' h''
  obtain ⟨Q, hQ, δ, k0, k1, hδ, q0, q1, hv, -, hval⟩ :=
    exists_views_twoPath (Ψ := Ψ) hQ₁ hQ₂ d₁ d₂ v₁ v₂ (f₁.trans s₂.symm) a₁ b₁ a₂ b₂
  rw [hΨ.changeView_eq hQ hδ hv (q0.trans s₁) (q1.trans f₂) k0 k1 h h'', hval,
    hΨ.changeView_eq hQ₁ d₁ v₁ s₁ f₁ a₁ b₁ h h', hΨ.changeView_eq hQ₂ d₂ v₂ s₂ f₂ a₂ b₂ h' h'']

/-- **Changes of view commute with motions of the link.**  Each of the two poles stays off the
link; the path of poles between them may be chosen anew at each time. -/
theorem ForgetsPoleLoops.changeView_comp_segTo {U : ℝ → Link (𝓡 3) S₃ n}
    (hU : Link.IsLinkFamily U) {a b : E₃} {A B : ℝ → Link (𝓡 3) E₃ n} (hA : Link.IsLinkFamily A)
    (hB : Link.IsLinkFamily B) (va : ∀ u, Lasagna.IsView (U u) a (A u))
    (vb : ∀ u, Lasagna.IsView (U u) b (B u)) {N N' : Link (𝓡 3) E₃ n} (hM : A 0 = M)
    (hM' : A 1 = M') (hN : B 0 = N) (hN' : B 1 = N') {L₀ L₁ : Link (𝓡 3) S₃ n} (e₀ : U 0 = L₀)
    (e₁ : U 1 = L₁) (h : Lasagna.IsView L₀ a M) (h' : Lasagna.IsView L₁ a M')
    (k : Lasagna.IsView L₀ b N) (k' : Lasagna.IsView L₁ b N') :
    Lasagna.changeView Ψ h k ≫ Ψ.segTo hB 0 1 hN hN' =
      Ψ.segTo hA 0 1 hM hM' ≫ Lasagna.changeView Ψ h' k' := by
  subst hM hM' hN hN' e₀ e₁
  -- at each time a compact path of poles from `a` to `b` off the link, good nearby
  choose γ hγ hγa hγb hγoff using fun u =>
    Lasagna.exists_path_poleOff (L := U u) finite_empty (va u).poleOff (vb u).poleOff
  let O : ℝ → Set ℝ := fun u =>
    {v | ∀ᶠ w in 𝓝 v, ∀ x ∈ γ u '' Icc 0 1, ∀ i t, U w i t ≠ Lasagna.turnedPole x}
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := O) (fun u => isOpen_setOfPred_eventually_nhds) fun u _ => mem_iUnion.2 ⟨u,
      eventually_poleOff hU (isCompact_Icc.image (hγ u).continuous)
        (by rintro _ ⟨r, -, rfl⟩; exact (hγoff u r).1)⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  set ρ : ℝ → ℝ := Real.smoothTransition with hρ
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hρI : ∀ x, ρ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hρ0 : ρ 0 = 0 := Real.smoothTransition.zero
  have hρ1 : ρ 1 = 1 := Real.smoothTransition.one
  let T : ℕ → ℝ := fun j => j / (m + 1 : ℝ)
  have key : ∀ j ≤ m + 1,
      Lasagna.changeView Ψ h k ≫ Ψ.segTo hB 0 (T j) rfl rfl =
        Ψ.segTo hA 0 (T j) rfl rfl ≫ Lasagna.changeView Ψ (va (T j)) (vb (T j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : T 0 = 0 := by simp [T]
      rw [e, Ψ.segTo_self, Ψ.segTo_self, Category.comp_id, Category.id_comp]
    | succ j ih =>
      intro hj
      have hT : T (j + 1) - T j = 1 / (m + 1 : ℝ) := by
        simp only [T]; push_cast; ring
      have hTle : T (j + 1) ≤ 1 := by
        simp only [T]; rw [div_le_one (by positivity)]; exact_mod_cast hj
      have hT0 : 0 ≤ T j := by positivity
      have hstep : 0 < 1 / (m + 1 : ℝ) := by positivity
      obtain ⟨u, hu⟩ := hball (T j) ⟨hT0, by linarith⟩
      let φ : ℝ → ℝ := fun x => T j + ρ x * (T (j + 1) - T j)
      have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (hρs.mul contDiff_const)
      have φ0 : φ 0 = T j := by simp [φ, hρ0]
      have φ1 : φ 1 = T (j + 1) := by simp [φ, hρ1]
      have hφO : ∀ x, φ x ∈ O u := fun x => hu (by
        rw [mem_ball, Real.dist_eq]
        simp only [φ, hT, add_sub_cancel_left]
        rw [abs_of_nonneg (mul_nonneg (hρI x).1 hstep.le)]
        nlinarith [(hρI x).2])
      obtain ⟨R, hR, vR⟩ := Lasagna.exists_view_family (U := fun p : ℝ × ℝ => U (φ p.1))
        (hU.comp (φ := fun p : ℝ × ℝ => φ p.1) (hφ.comp contDiff_fst))
        (γ := fun p : ℝ × ℝ => γ u (ρ p.2)) ((hγ u).comp (hρs.comp contDiff_snd))
        fun p i t => (hφO p.1).self_of_nhds _ ⟨_, hρI _, rfl⟩ i t
      have ea : γ u (ρ 0) = a := by rw [hρ0, hγa]
      have eb : γ u (ρ 1) = b := by rw [hρ1, hγb]
      have R00 : R (0, 0) = A (T j) := (vR (0, 0)).unique (by
        show Lasagna.IsView (U (φ 0)) (γ u (ρ 0)) _; rw [φ0, ea]; exact va _)
      have R01 : R (0, 1) = B (T j) := (vR (0, 1)).unique (by
        show Lasagna.IsView (U (φ 0)) (γ u (ρ 1)) _; rw [φ0, eb]; exact vb _)
      have R10 : R (1, 0) = A (T (j + 1)) := (vR (1, 0)).unique (by
        show Lasagna.IsView (U (φ 1)) (γ u (ρ 0)) _; rw [φ1, ea]; exact va _)
      have R11 : R (1, 1) = B (T (j + 1)) := (vR (1, 1)).unique (by
        show Lasagna.IsView (U (φ 1)) (γ u (ρ 1)) _; rw [φ1, eb]; exact vb _)
      -- the four sides
      have hh : ∀ y : ℝ, ContDiff ℝ ∞ fun x : ℝ => (x, y) := fun y =>
        contDiff_id.prodMk contDiff_const
      have hv' : ∀ x : ℝ, ContDiff ℝ ∞ fun y : ℝ => (x, y) := fun x =>
        contDiff_const.prodMk contDiff_id
      have sA : Ψ.segTo hR (0, 0) (1, 0) R00 R10 = Ψ.segTo hA (T j) (T (j + 1)) rfl rfl := by
        rw [← segTo_reparam (Ψ := Ψ) hR (hR.comp (hh 0)) (hh 0) (fun _ => rfl) rfl rfl R00 R10
            R00 R10,
          ← segTo_reparam (Ψ := Ψ) hA (hR.comp (hh 0)) hφ (fun x => (vR (x, 0)).unique (by
            show Lasagna.IsView (U (φ x)) (γ u (ρ 0)) _; rw [ea]; exact va _)) φ0 φ1 rfl rfl
            R00 R10]
      have sB : Ψ.segTo hR (0, 1) (1, 1) R01 R11 = Ψ.segTo hB (T j) (T (j + 1)) rfl rfl := by
        rw [← segTo_reparam (Ψ := Ψ) hR (hR.comp (hh 1)) (hh 1) (fun _ => rfl) rfl rfl R01 R11
            R01 R11,
          ← segTo_reparam (Ψ := Ψ) hB (hR.comp (hh 1)) hφ (fun x => (vR (x, 1)).unique (by
            show Lasagna.IsView (U (φ x)) (γ u (ρ 1)) _; rw [eb]; exact vb _)) φ0 φ1 rfl rfl
            R01 R11]
      have s₀ : Ψ.segTo hR (0, 0) (0, 1) R00 R01 =
          Lasagna.changeView Ψ (va (T j)) (vb (T j)) := by
        rw [hΨ.changeView_eq (L := U (T j)) (hR.comp (hv' 0)) ((hγ u).comp hρs)
            (fun y => by simpa only [φ0, Function.comp] using vR (0, y)) ea eb R00 R01]
        exact (segTo_reparam hR (hR.comp (hv' 0)) (hv' 0) (fun _ => rfl) rfl rfl R00 R01
          R00 R01).symm
      have s₁ : Ψ.segTo hR (1, 0) (1, 1) R10 R11 =
          Lasagna.changeView Ψ (va (T (j + 1))) (vb (T (j + 1))) := by
        rw [hΨ.changeView_eq (L := U (T (j + 1))) (hR.comp (hv' 1)) ((hγ u).comp hρs)
            (fun y => by simpa only [φ1, Function.comp] using vR (1, y)) ea eb R10 R11]
        exact (segTo_reparam hR (hR.comp (hv' 1)) (hv' 1) (fun _ => rfl) rfl rfl R10 R11
          R10 R11).symm
      rw [← Ψ.segTo_comp hB (a := 0) (b := T j) (c := T (j + 1)) rfl rfl rfl, ← Category.assoc,
        ih (by omega), Category.assoc,
        ← Ψ.segTo_comp hA (a := 0) (b := T j) (c := T (j + 1)) rfl rfl rfl, Category.assoc, ← s₀,
        ← s₁,
        ← sA, ← sB, Ψ.segTo_comp hR, Ψ.segTo_comp hR]
  have e : T (m + 1) = 1 := by simp only [T]; push_cast; field_simp
  have := key (m + 1) le_rfl
  revert this
  generalize T (m + 1) = x at e
  subst e
  exact id

end FloerLinks.Ball

end
