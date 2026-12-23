/-
The winding frame of a marked Heegaard diagram.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.FrameLongitude
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.UpperParameters
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ZeroTriple
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.FrameOfCurves
import Canon.Lemmas.Topology.CircleInvolution

/-!
# The winding frame of a marked diagram

A winding frame is built on each marked diagram: bands about the upper circles in which the lower
circles are radii, with a longitude through the marked point.  It exists as soon as a map to the
circle is constant on the lower circles and reads the meridian alone among the upper ones.

The meridian gets a new parameter.  It starts at the marked point, it has the second basepoint on
its left, and its opposite point is off the lower circles.

## Main results

* `FurtherNotions.KnotFloer.exists_circle_from`: a circle from a given point on, in either direction.
* `FurtherNotions.KnotFloer.exists_windingFrame_of_curves`: the frame of a longitude.
* `FurtherNotions.KnotFloer.exists_windingFrame_of_mark`: the frame of a marked diagram.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)
open FurtherProofs.OpenBook (exists_phase)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- A map of degree zero on a circle has degree zero on each closed curve along it. -/
theorem periodic_of_range_subset {u : C(S, Circle)} {c γ : Circle → S}
    (hc : Topology.IsEmbedding c) (hγ : Continuous γ) (hr : range γ ⊆ range c)
    (huc : ∀ H, IsCircleLift u c H → Periodic H (2 * π)) {H : ℝ → ℝ} (hH : IsCircleLift u γ H) :
    Periodic H (2 * π) := fun s => by
  have hmem : ∀ v, γ v ∈ range c := fun v => hr (mem_range_self v)
  let ρ : C(Circle, Circle) := ⟨fun v => hc.toHomeomorph.symm ⟨γ v, hmem v⟩,
    hc.toHomeomorph.symm.continuous.comp (hγ.subtype_mk _)⟩
  have hρ : ∀ v, c (ρ v) = γ v := fun v =>
    congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨γ v, hmem v⟩)
  let f : C(Circle, Circle) := u.comp ⟨c, hc.continuous⟩
  obtain ⟨H₀, hH₀⟩ := Circle.exists_lift f
  have h0 : Circle.degree f = 0 := Circle.degree_eq_of_lift H₀.continuous hH₀ (t := 0) (by
    rw [huc H₀ ⟨H₀.continuous, hH₀⟩]
    simp)
  have h := Circle.lift_add_two_pi (f := f.comp ρ) hH.1 (fun t => by
    rw [hH.2, ← hρ]
    rfl) s
  rw [h, Circle.degree_comp, h0]
  simp

omit [CompactSpace S] in
/-- **A circle from a given point on**, in a given direction, with the opposite point off a set that
meets the circle in finitely many points. -/
theorem exists_circle_from {γ : Circle → S} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    {A : Set S} (hA : (range γ ∩ A).Finite) (s : Circle) (ε : ℤˣ) :
    ∃ ρ : C(Circle, Circle), Circle.degree ρ = ε ∧ ρ 1 = s ∧ γ (ρ (-1)) ∉ A ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ ∘ ρ) ∧ range (γ ∘ ρ) = range γ ∧
      velocity (γ ∘ ρ) 1 = (ε : ℤ) * velocity γ s := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  have he2 : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
    exact_mod_cast Int.isUnit_mul_self ε.isUnit
  have he0 : ((ε : ℤ) : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one he2
  obtain ⟨hγs, hγp, hγd, hγi⟩ := hγ.comp_circleExp (by simp)
  -- the bend of the circle
  obtain ⟨r, ⟨hr0, hr1⟩, hrA⟩ : ∃ r ∈ Ioo (0 : ℝ) 1,
      γ (Circle.exp (θ + (ε : ℤ) * (π + 2 * r))) ∉ A := by
    by_contra! h
    refine Ioo_infinite (zero_lt_one' ℝ) (Finite.of_finite_image (f := fun r : ℝ =>
      γ (Circle.exp (θ + (ε : ℤ) * (π + 2 * r)))) (hA.subset ?_) fun r hr r' hr' hrr => ?_)
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨mem_range_self _, h r hr⟩
    · obtain ⟨k, hk⟩ := hγi _ _ hrr
      have hk' : r - r' = ((ε * k : ℤ) : ℝ) * π := by
        push_cast
        linear_combination ((ε : ℤ) / 2 : ℝ) * hk - (r - r') * he2
      have h0 : (ε * k : ℤ) = 0 := by
        have h3 := Real.pi_gt_three
        have h1 : ((-1 : ℤ) : ℝ) < (ε * k : ℤ) := by push_cast at hk' ⊢; nlinarith [hr.1, hr'.2]
        have h2 : ((ε * k : ℤ) : ℝ) < (1 : ℤ) := by push_cast at hk' ⊢; nlinarith [hr.2, hr'.1]
        have := Int.cast_lt.1 h1
        have := Int.cast_lt.1 h2
        omega
      rw [h0] at hk'
      simpa [sub_eq_zero] using hk'
  set ψ : ℝ → ℝ := fun x => x + r * (1 - Real.cos x) with hψ
  set φ : ℝ → ℝ := fun x => θ + (ε : ℤ) * ψ x with hφ
  have hψs : ContDiff ℝ ∞ ψ := by fun_prop
  have hφs : ContDiff ℝ ∞ φ := by fun_prop
  have hψd : ∀ x, HasDerivAt ψ (1 + r * Real.sin x) x := fun x =>
    ((hasDerivAt_id x).add (((Real.hasDerivAt_cos x).const_sub 1).const_mul r)).congr_deriv
      (by simp)
  have hpos : ∀ x, 0 < 1 + r * Real.sin x := fun x => by nlinarith [Real.neg_one_le_sin x]
  have hmono : StrictMono ψ := strictMono_of_deriv_pos fun x => by rw [(hψd x).deriv]; exact hpos x
  have hψk : ∀ x (k : ℤ), ψ (x + k * (2 * π)) = ψ x + k * (2 * π) := fun x k => by
    simp only [hψ, Real.cos_add_int_mul_two_pi]
    ring
  have hφp : ∀ x, φ (x + 2 * π) = φ x + (ε : ℤ) * (2 * π) := fun x => by
    have := hψk x 1
    simp only [Int.cast_one, one_mul] at this
    simp only [hφ, this]
    ring
  have hexp : Periodic (Circle.exp ∘ φ) (2 * π) := fun x => by
    simp only [comp_apply, hφp]
    exact Circle.exp_eq_exp.2 ⟨ε, rfl⟩
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ ((γ ∘ Circle.exp) ∘ φ) := hγs.comp hφs.contMDiff
  have hφd : ∀ x, HasDerivAt φ ((ε : ℤ) * (1 + r * Real.sin x)) x := fun x =>
    ((hψd x).const_mul _).const_add θ
  have hφ0 : φ 0 = θ := by simp [hφ, hψ]
  let ρ : C(Circle, Circle) := ⟨Manifold.circleDescent (Circle.exp ∘ φ),
    (Manifold.contMDiff_circleDescent (contMDiff_circleExp.comp hφs.contMDiff) hexp).continuous⟩
  have hρ : ∀ t, ρ (Circle.exp t) = Circle.exp (φ t) := Manifold.circleDescent_exp hexp
  have hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ ∘ ρ) := by
    refine Manifold.isSmoothEmbedding_circleDescent (γ := (γ ∘ Circle.exp) ∘ φ) (by simp) hg
      (hexp.comp γ) (fun x h => ?_) fun x y h => ?_
    · rw [mfderiv_comp x ((hγs _).mdifferentiableAt (by simp))
        (hφs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h
      refine hγd (φ x) (ContinuousLinearMap.ext_ring ?_)
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ ∘ Circle.exp) (φ x) (fderiv ℝ φ x 1) = 0 :=
        DFunLike.congr_fun h (1 : ℝ)
      rw [fderiv_apply_one_eq_deriv, (hφd x).deriv] at h1
      have h2 := (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ ∘ Circle.exp) (φ x)).map_smul
        ((ε : ℤ) * (1 + r * Real.sin x) : ℝ) (1 : ℝ)
      exact (smul_eq_zero.1 (h2.symm.trans ((congrArg _ (mul_one _)).trans h1))).resolve_left
        (mul_ne_zero he0 (hpos x).ne')
    · obtain ⟨k, hk⟩ := hγi _ _ h
      refine ⟨ε * k, ?_⟩
      have h1 : ψ x = ψ (y + (ε * k : ℤ) * (2 * π)) := by
        rw [hψk]
        simp only [hφ] at hk
        push_cast
        linear_combination ((ε : ℤ) : ℝ) * hk - (ψ x - ψ y) * he2
      rw [hmono.injective h1]
      ring
  refine ⟨ρ, Circle.degree_eq_of_lift hφs.continuous (fun t => (hρ t).symm) (hφp 0), ?_, ?_, hemb,
    ?_, ?_⟩
  · rw [← Circle.exp_zero, hρ, hφ0]
  · rw [← Circle.exp_pi, hρ]
    convert hrA using 4
    simp only [hφ, hψ, Real.cos_pi]
    ring
  · have hsurj : Surjective ψ := hψs.continuous.surjective
      (tendsto_atTop_mono (fun x => by simp only [hψ, id]; nlinarith [Real.cos_le_one x])
        tendsto_id)
      (tendsto_atBot_mono (fun x => by simp only [hψ, id]; nlinarith [Real.neg_one_le_cos x])
        (tendsto_atBot_add_const_right _ 2 tendsto_id))
    refine Surjective.range_comp (fun v => ?_) γ
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    obtain ⟨x, hx⟩ := hsurj ((ε : ℤ) * (t - θ))
    refine ⟨Circle.exp x, (hρ x).trans (congrArg Circle.exp ?_)⟩
    simp only [hφ, hx]
    linear_combination (t - θ) * he2
  · have hd : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c → ∀ t : ℝ,
        HasDerivAt (fun u => chartAt ℂ (c (Circle.exp t)) (c (Circle.exp u)))
          (velocity c (Circle.exp t)) t := fun hc t =>
      CurveFamily.hasDerivAt_velocity ((hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)) t
    have h1 := hd hemb 0
    simp only [comp_apply, hρ, hφ0] at h1
    have h2 := (hd hγ θ).scomp_of_eq 0 (hφd 0) hφ0.symm
    rw [← Circle.exp_zero, h1.unique h2]
    simp

/-- **A winding frame from curves.**  It needs a longitude that meets the upper circles once, in the
circle `b μ`, and a map to the circle, `1` on the lower circles, that reads the circle `b μ` alone
among the upper circles and has degree zero on the longitude. -/
theorem exists_windingFrame_of_curves (hS : _root_.Surface.IsOfType S d 0 0)
    {a b : Fin d → Circle → S} {w : S} (ha : IsAttachingFamily a w) (hb : IsAttachingFamily b w)
    (hab : IsTransversePair a b) {μ : Fin d} {m : Circle} (hm : b μ m ∉ circleSet a)
    (hm' : b μ (-m) ∉ circleSet a) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hcm : range c ∩ range (b μ) = {b μ m})
    (hcb : ∀ s t, c s = b μ t → (conj (velocity c s) * velocity (b μ) t).im ≠ 0)
    (hcd : ∀ j ≠ μ, Disjoint (range c) (range (b j)))
    (hac : ∀ i s t, a i s = c t → (conj (velocity (a i) s) * velocity c t).im ≠ 0)
    (hcc : IsPreconnected (circleSet (update b μ c))ᶜ) {u : C(S, Circle)}
    (hua : ∀ i v, u (a i v) = 1)
    (hub : ∀ j H, IsCircleLift u (b j) H → ∀ s, H (s + 2 * π) = H s + if j = μ then 2 * π else 0)
    (huc : ∀ H, IsCircleLift u c H → Periodic H (2 * π)) :
    ∃ (F : WindingFrame S d) (ζ : Fin d → Circle), F.lower = a ∧ F.μ = μ ∧
      (∀ j v, F.core j v = b j (ζ j * v)) ∧ ζ μ * Circle.exp F.s₀ = m ∧ range F.long = range c := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by have := μ.pos; omega⟩
  have hbi : ∀ {j u v}, b j u = b j v → u = v := fun {j u v} e => hb.isCurveFamily.injective j e
  -- bands about the upper circles
  obtain ⟨G, hG, hG0, -, hGd⟩ := FloerTheory.TorsionNonvanishing.exists_familyBands hb
    (Function.Embedding.refl _) isClosed_empty fun _ => disjoint_empty _
  replace hG0 : ∀ j s, G j (s, 0) = b j (Circle.exp s) := hG0
  obtain ⟨θ, hθ⟩ := exists_phase hG (D := circleSet a) fun j =>
    (finite_curves_inter ha.isCurveFamily hb.isCurveFamily hab.crosses).subset
      (inter_subset_inter_right _ (range_subset_iff.2 fun s =>
        mem_iUnion.2 ⟨j, Circle.exp s, (hG0 j s).symm⟩))
  obtain ⟨s₁, rfl⟩ := Circle.exp_surjective m
  set φ : Fin (t + 1) → ℝ := fun j => if j = μ then s₁ else θ with hφ
  have hφμ : φ μ = s₁ := if_pos rfl
  choose B hB hBpos hB0 hBG using fun j =>
    FloerTheory.TorsionNonvanishing.exists_positive_sameCore (INV.isBand_shift (hG j) (φ j))
  have hcore : ∀ j s, B j (s, 0) = b j (Circle.exp (s + φ j)) := fun j s =>
    (hB0 j s).trans (hG0 j _)
  have hrB : ∀ j, range (graphCircle (B j) 0) = range (b j) := fun j => by
    rw [range_graphCircle ((hB j).periodic_graph fun _ => rfl),
      ← Circle.exp_surjective.range_comp (b _),
      ← (Equiv.addRight (φ j)).surjective.range_comp (b _ ∘ Circle.exp)]
    exact congrArg range (funext (hcore j))
  have hBe : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B j) 0) := fun j =>
    (hB j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  -- the longitude meets the upper circles in one point
  have hcB : ∀ j s, B j (s, 0) ∈ range c ↔ j = μ ∧ ∃ k : ℤ, s = k * (2 * π) := fun j s => by
    rw [hcore]
    constructor
    · intro h
      by_cases hj : j = μ
      · subst hj
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hbi (hcm.subset ⟨h, mem_range_self _⟩ : _ = _))
        exact ⟨rfl, k, by linarith⟩
      · exact absurd (mem_range_self _) (disjoint_left.1 (hcd j hj) h)
    · rintro ⟨rfl, k, rfl⟩
      rw [hφμ, Circle.exp_eq_exp.2 ⟨k, add_comm _ _⟩]
      exact (hcm.symm.subset rfl).1
  -- the radii
  set e : Option (Fin (t + 1)) → Circle → S := fun o => o.elim c a with he
  have hes : ∀ o, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e o) := fun o => by
    cases o; exacts [hc, ha.1 _]
  have hnot : ∀ {j s k}, B j (s, 0) ∈ range c → B j (s, 0) ∉ range (a k) := fun {j s k} h h' => by
    obtain ⟨rfl, l, rfl⟩ := (hcB j s).1 h
    rw [hcore, hφμ, Circle.exp_eq_exp.2 ⟨l, add_comm _ _⟩] at h'
    exact hm (mem_iUnion.2 ⟨k, h'⟩)
  choose η hη hη1 σ B' hB' hB'pos hB'0 hσ hσ2 hσ0 hB'σ hrad using fun j =>
    exists_positive_straighten (hB j) (hBpos j) (c := e) hes
      (fun o o' s h h' => by
        cases o <;> cases o'
        · rfl
        · exact absurd h' (hnot h)
        · exact absurd h (hnot h')
        · exact congrArg some (by_contra fun hne => disjoint_left.1 (ha.2.1 hne) h h'))
      (fun o x v hx => HS.transverse_of_range_eq (hes o) (hb.1 j) (hBe j) (hrB j)
        (fun s r hsr => by
          cases o
          · by_cases hj : j = μ
            · subst hj
              exact hcb s r hsr
            · exact absurd ⟨r, hsr.symm⟩ (disjoint_left.1 (hcd j hj) (mem_range_self s))
          · exact hab.crosses _ j s r hsr) hx)
  have hhalf : ∀ {x : ℝ}, |x| < 1 → |1 / 2 * x| < 1 := fun hx =>
    abs_mul_lt (by norm_num) (by norm_num) hx
  have hcD : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
      (B' j p ∈ range c ↔ j = μ ∧ ∃ k : ℤ, p.1 = k * (2 * π)) := fun j p hp =>
    ((hrad j).mem_iff none p hp).trans (hcB j p.1)
  -- the parameter of the longitude
  have hup : ∀ {j}, j ≠ μ → update b μ c j = b j := fun hj => update_of_ne hj _ _
  have hne : b μ (-Circle.exp s₁) ≠ b μ (Circle.exp s₁) := fun h => by
    have := congrArg ((↑) : Circle → ℂ) (hbi h)
    rw [Circle.coe_neg] at this
    exact (Circle.exp s₁).coe_ne_zero (self_eq_neg.1 this.symm)
  have hfam : IsAttachingFamily (update b μ c) (b μ (-Circle.exp s₁)) := by
    refine ⟨fun j => ?_, fun i j hij => ?_, hcc, fun h => ?_⟩
    · by_cases hj : j = μ
      · subst hj; rwa [update_self]
      · rw [hup hj]; exact hb.1 j
    · simp only [onFun, comp_apply]
      by_cases hi : i = μ
      · subst hi
        rw [update_self, hup hij.symm]
        exact hcd j hij.symm
      · rw [hup hi]
        by_cases hj : j = μ
        · subst hj
          rw [update_self]
          exact (hcd i hi).symm
        · rw [hup hj]
          exact hb.2.1 hij
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_cases hjμ : j = μ
      · subst hjμ
        rw [update_self] at hj
        exact hne (hcm.subset ⟨hj, mem_range_self _⟩)
      · rw [hup hjμ] at hj
        exact disjoint_left.1 (hb.2.1 hjμ) hj (mem_range_self _)
  obtain ⟨γ, hγr, hγ⟩ := exists_isBandRadius hfam (j := μ) (hB' μ) fun p hp => by
    rw [update_self, hcD μ p hp, and_iff_right rfl]
  rw [update_self] at hγr
  set D : Fin (t + 1) → ℝ × ℝ → S := fun j p => B' j (p.1, 1 / 2 * p.2) with hD
  have hDb : ∀ j, IsBand (D j) := fun j => isBand_scale (hB' j) (by norm_num) (by norm_num)
  have hD0 : ∀ j s, D j (s, 0) = b j (Circle.exp (s + φ j)) := fun j s => by
    simp only [hD, mul_zero, hB'0, hcore]
  have hDd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → D i p = D j q → i = j := by
    intro i j p q hp hq h
    have key : ∀ j (p : ℝ × ℝ), |p.2| < 1 → ∃ q : ℝ × ℝ, |q.2| < 1 ∧ D j p = G j q := by
      intro j p hp
      obtain ⟨q, hq, e⟩ := hBG j (σ j (p.1, 1 / 2 * p.2), η j * (1 / 2 * p.2))
      refine ⟨(q.1 + φ j, q.2), ?_, (hB'σ j _ (hhalf hp)).trans e⟩
      simp only at hq ⊢
      rw [hq]
      exact abs_mul_lt (hη j) (hη1 j).le (hhalf hp)
    obtain ⟨p', hp', ep⟩ := key i p hp
    obtain ⟨q', hq', eq⟩ := key j q hq
    exact hGd i j p' q' hp' hq' (ep.symm.trans (h.trans eq))
  have hDγ : ∀ {j} (p : ℝ × ℝ), j ≠ μ → |p.2| < 1 → D j p ∉ range γ := fun {j} p hj hp h =>
    hj ((hcD j (p.1, 1 / 2 * p.2) (hhalf hp)).1 (hγr ▸ h)).1
  have hgr : ∀ j, range (graphCircle (D j) 0) = range (b j) := fun j =>
    (congrArg range (graphCircle_zero_congr fun s => by rw [hD0, hcore])).trans (hrB j)
  have hexp : ∀ j s, graphCircle (D j) 0 (Circle.exp s) = b j (Circle.exp (s + φ j)) := fun j s =>
    (graphCircle_zero_exp (hDb j) s).trans (hD0 j s)
  let F : WindingFrame S (t + 1) :=
    { lower := a
      band := D
      μ := μ
      long := γ
      level := fun j i => {s | B j (s, 0) ∈ range (a i)}
      s₀ := 0
      map := u
      isOfType := hS
      lower_isSmoothEmbedding := ha.1
      lower_disjoint := ha.2.1
      isBand := hDb
      band_pos := fun j => signedArea_pos_of_change (hB' j) (hDb j) (σ := Prod.fst)
        (c := 1 / 2) (by norm_num) contDiff_fst (fun _ => rfl) (fun _ _ => rfl) (hB'pos j)
      band_disjoint := hDd
      isRadial := fun j => IsRadialFamily.scale (c := 1 / 2)
        ⟨fun i => (hrad j).isSmoothEmbedding (some i), fun i => (hrad j).mem_iff (some i),
          fun i => (hrad j).discrete (some i)⟩ (by norm_num) (by norm_num)
      zero_notMem := fun j i k hj h => by
        refine hθ j (k * π) (Or.inl (Real.sin_int_mul_pi k)) (mem_iUnion.2 ⟨i, ?_⟩)
        rw [hG0]
        simpa only [mem_ofPred_eq, hcore, hφ, if_neg hj] using h
      radius_notMem := fun i k h => by
        simp only [mem_ofPred_eq, hcore, hφμ, zero_add] at h
        obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' k
        · rw [Circle.exp_eq_exp.2 ⟨l, (by push_cast; ring : _ = s₁ + l * (2 * π))⟩] at h
          exact hm (mem_iUnion.2 ⟨i, h⟩)
        · rw [Circle.exp_eq_exp.2 ⟨l, (by push_cast; ring : _ = π + s₁ + l * (2 * π))⟩,
            Circle.exp_add, Circle.exp_pi, neg_one_mul] at h
          exact hm' (mem_iUnion.2 ⟨i, h⟩)
      isRadius := hγ
      long_notMem_band := fun j p v hj hp h => hDγ p hj hp (h ▸ mem_range_self v)
      long_transverse := fun i s v h =>
        HS.transverse_of_range_eq (ha.1 i) hc hγ.isSmoothEmbedding hγr (hac i) h
      lower_isPreconnected := ha.2.2.1
      core_isPreconnected := by
        simpa only [circleSet, hgr] using hb.2.2.1
      long_isPreconnected := by
        have hset : ∀ (f : Fin (t + 1) → Circle → S) (g : Circle → S), circleSet (update f μ g) =
            (⋃ i, range (f (μ.succAbove i))) ∪ range g := fun f g => by
          ext y
          simp only [circleSet, mem_union, mem_iUnion, Fin.exists_iff_succAbove μ, update_self,
            update_of_ne (μ.succAbove_ne _)]
          exact or_comm
        have hstrip := isPreconnected_diff_strips (fun i => hDb (μ.succAbove i))
          (fun i j p q hp hq h => Fin.succAbove_right_injective (hDd _ _ p q hp hq h))
          (D := range γ) (fun i p hp => hDγ p (μ.succAbove_ne i) hp) (a := 1 / 2) (by norm_num)
          (by norm_num) (by
            rw [hset, ← hγr] at hcc
            convert hcc using 5 with i
            rw [← hgr]
            exact (range_graphCircle ((hDb _).periodic_graph fun _ => rfl)).symm)
        have h := isPreconnected_diff_graphs (fun i => hDb (μ.succAbove i))
          (fun i j p q hp hq h => Fin.succAbove_right_injective (hDd _ _ p q hp hq h))
          (D := range γ) (fun i p hp => hDγ p (μ.succAbove_ne i) hp) (a := 1 / 2) (by norm_num)
          (h := fun _ => translateHeight) (fun _ => translateHeight_spec.2.1)
          (fun _ s => (translateHeight_spec.2.2 s).trans_lt (by norm_num)) hstrip
        rw [hset]
        convert h using 5 with i
        exact range_graphCircle ((hDb _).periodic_graph translateHeight_spec.2.1)
      map_lower := hua
      degree_core := fun j H hH s => by
        have h := hub j (fun s => H (s - φ j)) ⟨hH.1.comp (by fun_prop), fun s => by
          rw [hH.2, hexp, sub_add_cancel]⟩ (s + φ j)
        simpa [add_right_comm _ (φ j)] using h
      degree_long := fun H hH => periodic_of_range_subset hc.isEmbedding
        hγ.isSmoothEmbedding.isEmbedding.continuous hγr.subset huc hH }
  refine ⟨F, fun j => Circle.exp (φ j), rfl, rfl, fun j v => ?_, ?_, hγr⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    exact (hexp j s).trans (congrArg (b j) (by rw [Circle.exp_add, mul_comm]))
  · simp [F, hφμ]

/-- **The winding frame of a marked diagram.**  Let the points `w` and `z` lie on the two sides of
the upper circle `b μ` at a point off the lower circles, up to moves off all circles, and let a map
to the circle be `1` on the lower circles and have degree one on `b μ` and zero on the other upper
circles.  Then there is a winding frame with these circles whose basepoints lie in the regions of
`w` and `z`. -/
theorem exists_windingFrame_of_mark (hS : _root_.Surface.IsOfType S d 0 0)
    {a b : Fin d → Circle → S} {w z : S} (ha : IsAttachingFamily a w) (hb : IsAttachingFamily b w)
    (hab : IsTransversePair a b) {μ : Fin d} {s : Circle} {ε : ℤˣ} (hs : b μ s ∉ circleSet a)
    (hside : ∀ᶠ r : ℝ in 𝓝[>] 0,
      besideCurve (b μ) s ((ε : ℤ) * r) ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ w ∧
        besideCurve (b μ) s (-((ε : ℤ) * r)) ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ z)
    {u : C(S, Circle)} (hua : ∀ i v, u (a i v) = 1)
    (hub : ∀ j, Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) =
      if j = μ then 1 else 0) :
    ∃ F : WindingFrame S d, F.lower = a ∧ (∀ j, range (F.core j) = range (b j)) ∧
      F.wPoint ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ w ∧
      F.zPoint ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ z := by
  obtain ⟨ρ, hρ, hρ1, hρ2, hγ, hγr, hγv⟩ := exists_circle_from (hb.1 μ) (A := circleSet a)
    ((finite_curves_inter ha.isCurveFamily hb.isCurveFamily hab.crosses).subset (by
      rw [inter_comm]
      exact inter_subset_inter_right _ (subset_iUnion (fun i => range (b i)) μ))) s (-ε)
  set b' := update b μ (b μ ∘ ρ)
  have hself : b' μ = b μ ∘ ρ := update_self _ _ _
  have hne : ∀ {j}, j ≠ μ → b' j = b j := fun hj => update_of_ne hj _ _
  have hb's : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' j) := fun j => by
    rcases eq_or_ne j μ with rfl | hj
    exacts [hself ▸ hγ, hne hj ▸ hb.1 j]
  have hb'r : ∀ j, range (b' j) = range (b j) := fun j => by
    rcases eq_or_ne j μ with rfl | hj
    exacts [hself ▸ hγr, by rw [hne hj]]
  have hB := isAttachingFamily_of_range_eq hb's hb'r hb
  have hab' := isTransversePair_of_range_eq hb's hb'r hb.1 hab
  -- the map to the circle, in the direction of the new meridian
  obtain ⟨u', hua', hub'⟩ : ∃ u' : C(S, Circle), (∀ i v, u' (a i v) = 1) ∧
      ∀ j, Circle.degree (u'.comp ⟨b' j, (hb's j).isEmbedding.continuous⟩) =
        if j = μ then 1 else 0 := by
    refine ⟨ContinuousMap.comp ⟨fun v => v ^ ((-ε : ℤˣ) : ℤ), continuous_zpow _⟩ u, fun i v => ?_,
      fun j => ?_⟩
    · simp [hua]
    · rw [ContinuousMap.comp_assoc, Circle.degree_comp, Circle.degree_zpow]
      rcases eq_or_ne j μ with rfl | hj
      · have e : u.comp ⟨b' j, (hb's j).isEmbedding.continuous⟩ =
            (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩).comp ρ :=
          ContinuousMap.ext fun v => congrArg u (congrFun hself v)
        rw [e, Circle.degree_comp, hub, if_pos rfl, hρ, one_mul]
        exact Int.isUnit_mul_self (-ε).isUnit
      · have e : u.comp ⟨b' j, (hb's j).isEmbedding.continuous⟩ =
            u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩ :=
          ContinuousMap.ext fun v => congrArg u (congrFun (hne hj) v)
        rw [e, hub, if_neg hj, mul_zero]
  have hlift : ∀ j H, IsCircleLift u' (b' j) H →
      ∀ t, H (t + 2 * π) = H t + if j = μ then 2 * π else 0 := fun j H hH t => by
    rw [Circle.lift_add_two_pi (f := u'.comp ⟨b' j, (hb's j).isEmbedding.continuous⟩) hH.1 hH.2 t,
      hub']
    split_ifs <;> simp
  obtain ⟨L, hL⟩ := Circle.exists_lift (u'.comp ⟨b' μ, (hb's μ).isEmbedding.continuous⟩)
  have h1 : b' μ 1 ∉ circleSet a := by rwa [hself, comp_apply, hρ1]
  obtain ⟨c, hc, hcd, hcm, hcb, hac, hcc, huc⟩ := exists_markedLongitude ha.1 hB.1 hB.2.1 hB.2.2.1
    (μ := μ) h1 (f := u') ⟨L.continuous, hL⟩ fun t => by
      rw [hlift μ L ⟨L.continuous, hL⟩, if_pos rfl]
  obtain ⟨F, ζ, hFa, hFμ, hcore, hζ, -⟩ := exists_windingFrame_of_curves hS ha hB hab' h1
    (by rwa [hself]) hc hcm hcb hcd hac hcc hua' hlift huc
  have hrange : ∀ j, range (F.core j) = range (b' j) := fun j => by
    rw [funext (hcore j)]
    exact (Homeomorph.mulLeft (ζ j)).surjective.range_comp (b' j)
  have hvel : velocity (F.core μ) (Circle.exp F.s₀) = -((ε : ℤ) : ℂ) * velocity (b μ) s := by
    have : velocity (F.core μ) (Circle.exp F.s₀) = velocity (b' μ) 1 := by
      simp only [velocity, hcore, ← mul_assoc, hζ]
    rw [this, hself, hγv]
    simp
  have hpt : F.core μ (Circle.exp F.s₀) = b μ s := by
    rw [hcore, hζ, hself, comp_apply, hρ1]
  have hbes : ∀ x : ℝ, FloerAnalysis.sidePoint (F.core μ) F.s₀ x =
      besideCurve (b μ) s (-((ε : ℤ) * x)) := fun x => by
    rw [FloerAnalysis.sidePoint, besideCurve, hvel, hpt]
    congr 2
    push_cast
    ring
  have hset : offTriple F.lower F.core F.zeroFamily ⊆ (circleSet a ∪ circleSet b)ᶜ := by
    have : circleSet F.core = circleSet b := iUnion_congr fun j => (hrange j).trans (hb'r j)
    rw [offTriple, hFa, this]
    exact compl_subset_compl.2 subset_union_left
  have hmem : ∀ {x y p : S}, x ∈ connectedComponentIn (offTriple F.lower F.core F.zeroFamily) p →
      p ∈ offTriple F.lower F.core F.zeroFamily →
      x ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ y →
      p ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ y := fun {x y p} hx hp hy => by
    rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq (connectedComponentIn_mono p hset hx)]
    exact mem_connectedComponentIn (hset hp)
  obtain ⟨x, ⟨hz, hw⟩, hw', hz'⟩ := ((hFμ ▸ F.eventually_sidePoint_core).and hside).exists
  rw [hbes] at hz hw
  refine ⟨F, hFa, fun j => (hrange j).trans (hb'r j), hmem hw ?_ ?_, hmem hz ?_ hz'⟩
  · exact F.notMem_zeroTriple (t := -(1 / 4)) (by norm_num [abs_of_pos]) (by norm_num)
  · simpa using hw'
  · exact F.notMem_zeroTriple (t := 1 / 4) (by norm_num [abs_of_pos]) (by norm_num)

end FurtherNotions.KnotFloer
