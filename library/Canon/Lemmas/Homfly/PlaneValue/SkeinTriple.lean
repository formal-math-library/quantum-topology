/-
The crossing relation for the value of links given by pictures in a coordinate cube.
-/
import Canon.Lemmas.Homfly.PlaneValue.Basic
import Canon.Lemmas.Homfly.Writhe.EquivalentLink
import Canon.Lemmas.Homfly.Writhe.Mirrored
import Canon.Lemmas.Homfly.Writhe.SpeedChange
import Canon.Lemmas.Homfly.SkeinModule
import Canon.Lemmas.Skein.OrientedBall

/-!
# The crossing relation for the value of links

Three framed links that show the two crossings and the smoothing in a coordinate cube and agree
outside give, up to equivalence, a skein triple of links, so their values satisfy the HOMFLY
relation.

## Main results

* `Homfly.linkValue_skein`: the relation.
-/

noncomputable section

namespace Homfly

open Set Function Skein Writhe
open Knot (mirrorMap)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The strands of the crossing, as a set. -/
theorem mem_crossingArcs_iff {p : R3} (hp : p ∈ standardBall) :
    p ∈ Knot.crossingArcs ↔ ∃ r, ∃ x ∈ Icc (-3 : ℝ) 3, p = crossArcs r x := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨0, p 0, abs_le.1 (hp 0), ?_⟩
      ext k
      fin_cases k <;> simp [crossArcs, Knot.overArc, h1, h2]
    · refine ⟨1, p 1, abs_le.1 (hp 1), ?_⟩
      ext k
      fin_cases k <;> simp [crossArcs, Knot.underArc, h1, h2]
  · rintro ⟨r, x, -, rfl⟩
    fin_cases r
    · exact Or.inl ⟨by simp [crossArcs, Knot.overArc], by simp [crossArcs, Knot.overArc]⟩
    · exact Or.inr ⟨by simp [crossArcs, Knot.underArc], by simp [crossArcs, Knot.underArc]⟩

/-- The strands of the smoothing, as a set. -/
theorem mem_smoothingArcs_iff {p : R3} (hp : p ∈ standardBall) :
    p ∈ Knot.smoothingArcs ↔ ∃ r, ∃ x ∈ Icc (-3 : ℝ) 3, p = smoothArcs r x := by
  constructor
  · rintro ⟨h1, h2⟩
    have key : ∀ r, p = smoothArcs r (p 0 + p 1) →
        ∃ r, ∃ x ∈ Icc (-3 : ℝ) 3, p = smoothArcs r x :=
      fun r e => ⟨r, _, (smoothArcs_mem_iff r _).1 (e ▸ hp), e⟩
    rcases le_or_gt 0 (p 1 - p 0) with h | h
    · rw [abs_of_nonneg h] at h2
      refine key 0 ?_
      ext k
      fin_cases k <;> simp [smoothArcs_apply, ← h2, h1] <;> ring
    · rw [abs_of_neg h] at h2
      refine key 1 ?_
      ext k
      fin_cases k <;> simp [smoothArcs_apply, ← h2, h1]
  · rintro ⟨r, x, -, rfl⟩
    fin_cases r <;> refine ⟨by simp [smoothArcs_apply], ?_⟩
    · simp [smoothArcs_apply]
      ring_nf
      rw [abs_of_pos (smoothAbs_pos x)]
    · simp [smoothArcs_apply]
      ring_nf
      rw [abs_neg, abs_of_pos (smoothAbs_pos x)]

variable {n n₁ n₀ : ℕ} {c N : Fin n → ℝ → R3}

/-- Curves showing the positive crossing can be reparametrised so that their parameter is affine
along both strands in the cube. -/
theorem exists_affine_reparam (h : IsFramed c N) (hs : Shows crossArcs crossNormal c N) :
    ∃ φ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (φ i)) ∧ (∀ i s, 0 < deriv (φ i) s) ∧
      (∀ i s, φ i (s + 1) = φ i s + 1) ∧ (∀ i, Surjective (φ i)) ∧
      ∀ r, ∃ (i : Fin n) (e k : ℝ), 0 < k ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, c i (φ i (e + k * t)) = crossArcs r t := by
  set g : Fin n → ℝ → ℝ := fun i u => deriv (c i) u 0 + deriv (c i) u 1 with hg
  have hgc : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    (contDiff_euclidean.1 ((h.contDiff i).deriv') 0).add
      (contDiff_euclidean.1 ((h.contDiff i).deriv') 1)
  have hgball : ∀ i u, c i u ∈ standardBall → 0 < g i u := by
    intro i u hu
    obtain ⟨r, x, hx, e⟩ := hs.mem i u hu
    obtain ⟨j, w, e', ⟨p, hp, hd⟩, -⟩ := hs.exists_eq r x hx
    simp only [hg, (h.eq_of_eq (e.trans e'.symm)).2.1, hd]
    fin_cases r <;>
      simp [crossArcs, (hasDerivAt_crossArcs x).1.deriv, (hasDerivAt_crossArcs x).2.deriv, hp]
  have hmin : ∀ i, ∃ m > 0, ∀ u ∈ Icc (0 : ℝ) 1, c i u ∈ standardBall → m ≤ g i u := by
    intro i
    have hK : IsCompact (Icc (0 : ℝ) 1 ∩ c i ⁻¹' standardBall) := by
      refine isCompact_Icc.inter_right (IsClosed.preimage (h.contDiff i).continuous ?_)
      simp only [standardBall, ofPred_forall]
      exact isClosed_iInter fun k =>
        isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).abs continuous_const
    rcases (Icc (0 : ℝ) 1 ∩ c i ⁻¹' standardBall).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun u hu hb => (eq_empty_iff_forall_notMem.1 he u ⟨hu, hb⟩).elim⟩
    · obtain ⟨u₀, hu₀, hu₀'⟩ := hK.exists_isMinOn hne (hgc i).continuous.continuousOn
      exact ⟨g i u₀, hgball i u₀ hu₀.2, fun u hu hb => hu₀' ⟨hu, hb⟩⟩
  choose m hm hmg using hmin
  set ρ : Fin n → ℝ → ℝ := fun i u =>
    Real.smoothTransition (g i u / m i) * g i u + (1 - Real.smoothTransition (g i u / m i)) with hρ
  have hgper : ∀ i, Periodic (g i) 1 := fun i u => by simp [hg, h.periodic_deriv i u]
  have hρper : ∀ i, Periodic (ρ i) 1 := fun i u => by simp [hρ, hgper i u]
  have hρball : ∀ i u, c i u ∈ standardBall → ρ i u = g i u := by
    intro i u hu
    have hle : m i ≤ g i u := by
      have e : ∀ f : ℝ → ℝ, Periodic f 1 → f (Int.fract u) = f u := fun f hf => by
        rw [Int.fract]; simpa using hf.sub_int_mul_eq (x := u) ⌊u⌋
      rw [← e _ (hgper i)]
      refine hmg i _ ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩ ?_
      rw [Int.fract, show c i (u - ⌊u⌋) = c i u by
        simpa using (h.periodic i).sub_int_mul_eq (x := u) ⌊u⌋]
      exact hu
    simp [hρ, Real.smoothTransition.one_of_one_le ((one_le_div (hm i)).2 hle)]
  have hρpos : ∀ i u, 0 < ρ i u := fun i u => by
    simp only [hρ]
    rcases le_or_gt (g i u) 0 with hle | hlt
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle (hm i).le)]
      norm_num
    · have h0 := Real.smoothTransition.nonneg (g i u / m i)
      have h1 := Real.smoothTransition.le_one (g i u / m i)
      rcases h1.lt_or_eq with h1 | h1
      · nlinarith [mul_nonneg h0 hlt.le]
      · rw [h1]; linarith
  choose φ Θ k hk hφc hφd hφ1 hinv hΘ using fun i =>
    exists_speedChange (ρ := ρ i)
      (((Real.smoothTransition.contDiff.comp ((hgc i).div_const _)).mul (hgc i)).add
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hgc i).div_const _))))
      (hρper i) (hρpos i)
  refine ⟨φ, hφc, hφd, hφ1, fun i u => ⟨Θ i u, hinv i u⟩, fun r => ?_⟩
  obtain ⟨idx, θ, hθ, hl, -, hlt, hmaps, hiff, -⟩ := hs.exists_passages h isPicture_crossArcs
  set i := idx r
  set X : ℝ → ℝ := fun u => c i u 0 + c i u 1 with hX
  have hball : ∀ u ∈ Icc (θ r 0) (θ r 1), c i u ∈ standardBall := fun u hu =>
    (hiff i u).2 ⟨r, rfl, 0, by simpa using hu⟩
  have hXd : ∀ u, HasDerivAt X (g i u) u := fun u => by
    have hd := ((h.contDiff i).differentiable (by simp) u).hasDerivAt
    exact ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd).add
      ((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd)
  have hconst : ∀ u ∈ Icc (θ r 0) (θ r 1),
      Θ i u - k i * X u = Θ i (θ r 0) - k i * X (θ r 0) :=
    constant_of_has_deriv_right_zero
      (fun u _ => ((hΘ i u).sub ((hXd u).const_mul _)).continuousAt.continuousWithinAt)
      fun u hu => by
        have := (hΘ i u).sub ((hXd u).const_mul (k i))
        rw [hρball i u (hball u ⟨hu.1, hu.2.le⟩), sub_self] at this
        exact this.hasDerivWithinAt
  refine ⟨i, Θ i (θ r 0) - k i * X (θ r 0), k i, hk i, fun t ht => ?_⟩
  obtain ⟨v, hv, hvt⟩ := exists_passageParam_eq ht
  have hXv : X (θ r v) = t := by
    simp only [hX, i, hl r v, hvt]
    fin_cases r <;> simp [crossArcs, Knot.overArc, Knot.underArc]
  have he := hconst (θ r v) (hmaps r hv)
  rw [hXv] at he
  rw [show Θ i (θ r 0) - k i * X (θ r 0) + k i * t = Θ i (θ r v) by linarith, hinv, hl r v, hvt]

/-- Reparametrising by maps of degree one keeps framed curves framed and their pictures. -/
theorem exists_isFramed_reparam (h : IsFramed c N) {φ : Fin n → ℝ → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (φ i)) (hd : ∀ i s, 0 < deriv (φ i) s)
    (h1 : ∀ i s, φ i (s + 1) = φ i s + 1) (hsurj : ∀ i, Surjective (φ i)) :
    IsFramed (fun i s => c i (φ i s)) (fun i s => N i (φ i s)) ∧
      ∀ {β M : Fin 2 → ℝ → R3}, Shows β M c N →
        Shows β M (fun i s => c i (φ i s)) (fun i s => N i (φ i s)) := by
  have hderiv : ∀ i s, deriv (fun s => c i (φ i s)) s =
      deriv (φ i) s • deriv (c i) (φ i s) := fun i s => h.deriv_lift (hc i) (fun _ => rfl) s
  refine ⟨⟨fun i => (h.contDiff i).comp (hc i), fun i => (h.contDiff_field i).comp (hc i),
    fun i s => by simp [h1, h.periodic i _], fun i s => by simp [h1, h.periodic_field i _],
    fun i j s t e => ?_, fun i s => ?_⟩, fun hs => ⟨fun j u => hs.mem j (φ j u), fun r x hx => ?_⟩⟩
  · obtain ⟨hij, k, hk⟩ := h.inj i j _ _ e
    subst hij
    refine ⟨rfl, k, ?_⟩
    have hp : Periodic (fun t => φ i t - t) 1 := fun t => by simp only [h1]; ring
    have := hp.int_mul k t
    simp only [mul_one] at this
    have h2 : φ i s = φ i (t + k) := by linarith
    linarith [(strictMono_of_deriv_pos (hd i)).injective h2]
  · rw [hderiv, LinearIndependent.pair_iff]
    intro a b hab
    rw [smul_smul] at hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (h.indep i (φ i s)) _ b hab
    exact ⟨(mul_eq_zero.1 ha).resolve_right (hd i s).ne', hb⟩
  · obtain ⟨j, u, e, ⟨p, hp, hd'⟩, hN⟩ := hs.exists_eq r x hx
    obtain ⟨s, rfl⟩ := hsurj j u
    exact ⟨j, s, e, ⟨deriv (φ j) s * p, mul_pos (hd j s) hp, by
      rw [hderiv, hd', smul_smul]⟩, hN⟩

variable {c₁ N₁ : Fin n₁ → ℝ → R3} {c₀ N₀ : Fin n₀ → ℝ → R3}

/-- Three systems of curves showing the two crossings and the smoothing in the standard cube give
links that satisfy the HOMFLY relation. -/
theorem linkValue_skein_standard {R : Type*} [CommRing R] (v : Rˣ) {z : R} (hz : IsUnit z)
    (h : IsFramed c N) (h₁ : IsFramed c₁ N₁) (h₀ : IsFramed c₀ N₀)
    (hs : Shows crossArcs crossNormal c N)
    (hs₁ : Shows (fun r t => mirrorMap (crossArcs r t)) crossNormal c₁ N₁)
    (hs₀ : Shows smoothArcs (normalField smoothArcs verticalField) c₀ N₀)
    (ha₁ : Agree c N c₁ N₁) (ha₁' : Agree c₁ N₁ c N) (ha₀ : Agree c N c₀ N₀)
    (ha₀' : Agree c₀ N₀ c N) :
    (↑v⁻¹ : R) * linkValue v hz h.link - (v : R) * linkValue v hz h₁.link =
      z * linkValue v hz h₀.link := by
  obtain ⟨φ, hφc, hφd, hφ1, hsurj, haff⟩ := exists_affine_reparam h hs
  obtain ⟨f, hshow⟩ := exists_isFramed_reparam h hφc hφd hφ1 hsurj
  set d := fun i s => c i (φ i s) with hdd
  set Nd := fun i s => N i (φ i s)
  have fs := hshow hs
  obtain ⟨g, gs, gag, gag'⟩ := fs.mirrorInside f
  set D := mirrorInside d
  have hdc : ∀ i s, deriv (d i) s = deriv (φ i) s • deriv (c i) (φ i s) :=
    fun i s => h.deriv_lift (hφc i) (fun _ => rfl) s
  -- the reparametrised curves against the given ones
  have hsame : ∃ hn : n = n, (hn ▸ f.link).Equivalent h.link :=
    f.exists_equivalent_link h (fun i s => ⟨i, φ i s, rfl, _, hφd i s, hdc i s⟩) fun j u => by
      obtain ⟨s, hs'⟩ := hsurj j u
      exact ⟨j, s, by simp [hdd, hs']⟩
  have hag1 : Agree D Nd c₁ N₁ := fun i s hb => by
    obtain ⟨i', s', e, ⟨p, hp, hd'⟩, hN⟩ := gag i s hb
    obtain ⟨j, u, e', ⟨q, hq, hd''⟩, hN'⟩ := ha₁ i' (φ i' s') (by
      change d i' s' ∉ standardBall; rw [← e]; exact hb)
    exact ⟨j, u, e.trans e', ⟨p * (deriv (φ i') s' * q), mul_pos hp (mul_pos (hφd i' s') hq), by
      rw [hd', hdc, hd'', smul_smul, smul_smul, mul_assoc]⟩, hN.trans hN'⟩
  have hminus : ∃ hn : n = n₁, (hn ▸ g.link).Equivalent h₁.link :=
    g.exists_equivalent_link h₁ (fun i s => gs.exists_dir hs₁ g hag1 i s) fun j u => by
      by_cases hb : c₁ j u ∈ standardBall
      · obtain ⟨r, x, hx, e⟩ := hs₁.mem j u hb
        obtain ⟨i, s, e', -⟩ := gs.exists_eq r x hx
        exact ⟨i, s, e.trans e'.symm⟩
      · obtain ⟨i, s, e, -⟩ := ha₁' j u hb
        obtain ⟨s', rfl⟩ := hsurj i s
        obtain ⟨i', s'', e', -⟩ := gag' i s' (by change c i (φ i s') ∉ standardBall; rwa [← e])
        exact ⟨i', s'', e.trans e'⟩
  -- the skein triple
  have hinv : ∀ s : ℝ, 2 * Real.pi * s / (2 * Real.pi) = s := fun s => by field_simp
  have hT : Knot.IsSkeinTriple (Manifold.Orientation.euclidean 3) f.link g.link h₀.link := by
    obtain ⟨i, a, k, hk, hi⟩ := haff 0
    obtain ⟨j, b, l, hl, hj⟩ := haff 1
    have hball : ∀ r, ∀ t ∈ Icc (-3 : ℝ) 3, crossArcs r t ∈ standardBall := fun r t ht =>
      (crossArcs_mem_iff r t).2 ht
    have hcar : ∀ {m : ℕ} {e M : Fin m → ℝ → R3} (he : IsFramed e M) (p : R3),
        p ∈ he.link.carrier ↔ ∃ q u, e q u = p := fun he p => by
      simp only [Knot.Link.carrier, mem_iUnion, mem_range]
      exact exists_congr fun q => ⟨fun ⟨s, hs'⟩ => ⟨_, hs'⟩, fun ⟨u, hu⟩ =>
        ⟨2 * Real.pi * u, by rw [he.link_apply, hinv]; exact hu⟩⟩
    refine ⟨id, isOrientedBall_id, ⟨i, j, 2 * Real.pi * a, 2 * Real.pi * b, 2 * Real.pi * k,
      2 * Real.pi * l, by positivity, by positivity, fun t ht => ?_, fun t ht => ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · have e : (2 * Real.pi * a + 2 * Real.pi * k * t) / (2 * Real.pi) = a + k * t := by
        field_simp
      refine ⟨?_, ?_⟩
      · rw [f.link_apply, e]; exact hi t ht
      · rw [g.link_apply, e]
        show mirrorInside d i _ = _
        have e' : d i (a + k * t) = crossArcs 0 t := hi t ht
        rw [Writhe.mirrorInside, e', if_pos (hball 0 t ht)]
        rfl
    · have e : (2 * Real.pi * b + 2 * Real.pi * l * t) / (2 * Real.pi) = b + l * t := by
        field_simp
      refine ⟨?_, ?_⟩
      · rw [f.link_apply, e]; exact hj t ht
      · rw [g.link_apply, e]
        show mirrorInside d j _ = _
        have e' : d j (b + l * t) = crossArcs 1 t := hj t ht
        rw [Writhe.mirrorInside, e', if_pos (hball 1 t ht)]
        rfl
    · rw [image_id, image_id]
      ext p
      simp only [mem_inter_iff, hcar]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨q, u, rfl⟩, hp⟩
        exact ⟨(mem_crossingArcs_iff hp).2 (fs.mem q u hp), hp⟩
      · rintro ⟨hp, hp'⟩
        obtain ⟨r, x, hx, rfl⟩ := (mem_crossingArcs_iff hp').1 hp
        obtain ⟨q, u, e, -⟩ := fs.exists_eq r x hx
        exact ⟨⟨q, u, e⟩, hp'⟩
    · intro q s hb
      rw [image_id, f.link_apply] at hb
      rw [g.link_apply, f.link_apply]
      show mirrorInside d q _ = _
      rw [Writhe.mirrorInside, if_neg hb]
    · rw [image_id, image_id]
      ext p
      simp only [mem_inter_iff, hcar]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨q, u, rfl⟩, hp⟩
        exact ⟨(mem_smoothingArcs_iff hp).2 (hs₀.mem q u hp), hp⟩
      · rintro ⟨hp, hp'⟩
        obtain ⟨r, x, hx, rfl⟩ := (mem_smoothingArcs_iff hp').1 hp
        obtain ⟨q, u, e, -⟩ := hs₀.exists_eq r x hx
        exact ⟨⟨q, u, e⟩, hp'⟩
    · rw [image_id]
      ext p
      simp only [mem_sdiff, hcar]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨q, u, rfl⟩, hp⟩
        obtain ⟨q', u', e, -⟩ := ha₀' q u hp
        obtain ⟨s, hs'⟩ := hsurj q' u'
        exact ⟨⟨q', s, by simp [hdd, hs', e]⟩, hp⟩
      · rintro ⟨⟨q, u, rfl⟩, hp⟩
        obtain ⟨q', u', e, -⟩ := ha₀ q (φ q u) hp
        exact ⟨⟨q', u', e.symm⟩, hp⟩
    · intro q u q' s e hb
      rw [image_id, f.link_apply] at hb
      obtain ⟨q₀, u₀, e₀, ⟨p, hp, hd₀⟩, -⟩ := ha₀ q' (φ q' (s / (2 * Real.pi))) hb
      rw [h₀.link_apply, f.link_apply] at e
      have h2 := (h₀.eq_of_eq (e.trans e₀)).2.1
      refine ⟨(deriv (φ q') (s / (2 * Real.pi)) * p)⁻¹,
        inv_pos.2 (mul_pos (hφd _ _) hp), ?_⟩
      simp only [mfderiv_eq_fderiv]
      show deriv (h₀.link q) u = _ • deriv (f.link q') s
      rw [h₀.deriv_link, f.deriv_link, hdc, hd₀, h2]
      have hne : deriv (φ q') (s / (2 * Real.pi)) * p ≠ 0 := (mul_pos (hφd _ _) hp).ne'
      have hX : ∀ X : R3, (2 * Real.pi)⁻¹ • X = (deriv (φ q') (s / (2 * Real.pi)) * p)⁻¹ •
          (2 * Real.pi)⁻¹ • deriv (φ q') (s / (2 * Real.pi)) • p • X := fun X => by
        simp only [smul_smul]
        congr 1
        field_simp [(hφd q' (s / (2 * Real.pi))).ne']
      exact hX _
  obtain ⟨φv, hφv⟩ : ∃ F : SkeinModule.Over (Manifold.Orientation.euclidean 3) R v z →ₗ[R] R,
      ∀ {m : ℕ} (K : Knot.Link (𝓡 3) R3 m),
        linkValue v hz K = F (SkeinModule.Over.mk _ R v z K) := ⟨_, fun _ => rfl⟩
  have key := congrArg φv (SkeinModule.Over.mk_skein _ R v z hT)
  simp only [map_sub, map_smul, smul_eq_mul, ← hφv] at key
  rw [linkValue_eq_of_equivalent v hz hsame.choose hsame.choose_spec,
    linkValue_eq_of_equivalent v hz hminus.choose hminus.choose_spec] at key
  exact key

variable {R : Type*} [CommRing R] (v : Rˣ) {z : R} (hz : IsUnit z) {F : Set ℂ} {φ : R3 → R3}

/-- **The crossing relation.** Framed links showing the two crossings and the smoothing in an
oriented coordinate cube, equal outside, have values satisfying `v⁻¹ L₊ - v L₋ = z L₀`. -/
theorem linkValue_skein (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    {Tp Tm T₀ : ClosedLink F} (hp : ShowsPicture φ positiveCrossing Tp)
    (hm : ShowsPicture φ negativeCrossing Tm) (h₀ : ShowsPicture φ orientedSmoothing T₀)
    (ham : AgreeOff φ Tp Tm) (ha₀ : AgreeOff φ Tp T₀) :
    (↑v⁻¹ : R) * linkValue v hz Tp.2.link - (v : R) * linkValue v hz Tm.2.link =
      z * linkValue v hz T₀.2.link := by
  obtain ⟨J, hJ, he, hd⟩ := exists_slide_chart hφ
  rw [linkValue_eq_of_equivalent v hz rfl (equivalent_link_mapCurves Tp.2 hJ),
    linkValue_eq_of_equivalent v hz rfl (equivalent_link_mapCurves Tm.2 hJ),
    linkValue_eq_of_equivalent v hz rfl (equivalent_link_mapCurves T₀.2 hJ)]
  have gp := isSurfaceTangle_mapCurves Tp.2 hJ
  have gm := isSurfaceTangle_mapCurves Tm.2 hJ
  have g₀ := isSurfaceTangle_mapCurves T₀.2 hJ
  have hm' := agreeOff_mapCurves hJ he Tp.2 Tm.2 ham
  have h₀' := agreeOff_mapCurves hJ he Tp.2 T₀.2 ha₀
  refine linkValue_skein_standard v hz gp.isFramed.sideNormal gm.isFramed.sideNormal
    g₀.isFramed.sideNormal ?_ ?_ ?_ (agree_of_agreeOff gp gm hm')
    (agree_of_agreeOff gm gp hm'.symm) (agree_of_agreeOff gp g₀ h₀')
    (agree_of_agreeOff g₀ gp h₀'.symm)
  · exact normalField_crossArcs ▸ shows_of_showsPicture gp (β := crossArcs) (f := verticalField)
      crossArcs_mem_iff (showsPicture_mapCurves hJ he Tp.2 hd hp)
  · exact normalField_mirror_crossArcs ▸ shows_of_showsPicture gm
      (β := fun r t => mirrorMap (crossArcs r t)) (f := verticalField)
      (fun r t => ⟨fun h => (crossArcs_mem_iff r t).1
          (by simpa [Knot.mirrorMap_mirrorMap] using Knot.mirrorMap_mem_standardBall h),
        fun h => Knot.mirrorMap_mem_standardBall ((crossArcs_mem_iff r t).2 h)⟩)
      (showsPicture_mapCurves hJ he Tm.2 hd hm)
  · exact shows_of_showsPicture g₀ (β := smoothArcs) (f := verticalField) smoothArcs_mem_iff
      (showsPicture_mapCurves hJ he T₀.2 hd h₀)

end Homfly
