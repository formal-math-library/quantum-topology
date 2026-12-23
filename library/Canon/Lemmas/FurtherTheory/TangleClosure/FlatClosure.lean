/-
Every oriented closure of a tangle is isotopic to its flattened closure.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.ClosureDirection
import Canon.Lemmas.FurtherTheory.TangleClosure.TubeConjugation
import Canon.Lemmas.FurtherTheory.TangleClosure.TubeFlattening

/-!
# The flattened closure

Seen through a flattening `θ` of the height, the points of a tangle with matched ends form a smooth
link of the solid torus, whatever the position of the arcs near their ends.  Every oriented closure
of the tangle is annularly isotopic to this link, for every flattening that changes the height only
close enough to the whole heights: the closure is flattened near the seam, and then the isotopy
that straightened the tangle is undone.

## Main definitions

* `FurtherTheory.TangleClosure.IsFlatLift`: lifts of the flattened closure.

## Main results

* `FurtherTheory.TangleClosure.exists_isFlatLift`: the isotopy.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi.Seam

variable {n c m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The curves `q` become, after the change `θ` of the height, the points of the tangle `T`, up to
whole heights, and run along it in its directions.  None of them stays at the whole heights. -/
structure IsFlatLift (T : BalancedTangle n c) (θ : ℝ → ℝ) (q : Fin m → ℝ → ℂ × ℝ) : Prop where
  mem : ∀ j t, ∃ p ∈ T.carrier, ∃ k : ℤ, ((q j t).1, θ (q j t).2) = (p.1, p.2 + k)
  exists_eq : ∀ p ∈ T.carrier, ∃ j t, ∃ k : ℤ, ((q j t).1, θ (q j t).2) = (p.1, p.2 + k)
  exists_ne_int : ∀ j, ∃ t, ∀ k : ℤ, (q j t).2 ≠ k
  arc : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ j t (k : ℤ),
    ((q j t).1, θ (q j t).2) = ((T.arc i r).1, (T.arc i r).2 + k) →
      SameRay ℝ (deriv (fun s => ((q j s).1, θ (q j s).2)) t) (deriv (T.arc i) r)
  circle : ∀ i r j t (k : ℤ),
    ((q j t).1, θ (q j t).2) = ((T.circle i r).1, (T.circle i r).2 + k) →
      SameRay ℝ (deriv (fun s => ((q j s).1, θ (q j s).2)) t) (deriv (T.circle i) r)

/-- **An isotopy of the cylinder run backwards**, after the inverse of its end. -/
theorem exists_reversed {H : (ℂ × ℝ) × ℝ → ℂ × ℝ} (hH : BalancedTangle.IsBoundaryFixingIsotopy H) :
    ∃ A, IsFixingFamily A ∧ (∀ x ∈ cylinder, A (x, 0) = x) ∧
      ∀ x ∈ cylinder, A (H (x, 1), 1) = x := by
  obtain ⟨hs, hdiff, h0, hfix⟩ := hH
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨hs1, hmaps1, g, hg, hgmaps, hinv⟩ := hdiff 1 h1
  refine ⟨fun q => H (g q.1, 1 - q.2), ⟨hs.comp ((hg.comp contDiff_fst.contDiffOn
    fun q hq => hq.1).prodMk (contDiff_const.sub contDiff_snd).contDiffOn)
      fun q hq => ⟨hgmaps hq.1, hr _ hq.2⟩, fun u hu => ?_, fun u hu x hx => ?_⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hs2, hmaps2, g', hg', hgmaps', hinv'⟩ := hdiff _ (hr u hu)
    exact ⟨hs2.comp hg hgmaps, fun x hx => hmaps2 (hgmaps hx), fun x => H (g' x, 1),
      hs1.comp hg' hgmaps', fun x hx => hmaps1 (hgmaps' hx),
      fun x hx => by
        show H (g' (H (g x, 1 - u)), 1) = x
        rw [show g' (H (g x, 1 - u)) = g x from hinv'.1 (hgmaps hx)]
        exact hinv.2 hx,
      fun x hx => by
        show H (g (H (g' x, 1)), 1 - u) = x
        rw [show g (H (g' x, 1)) = g' x from hinv.1 (hgmaps' hx)]
        exact hinv'.2 hx⟩
  · have hgx : g x = x := by
      have := hinv.1 hx.1
      simp only [hfix 1 h1 x hx] at this
      exact this
    simp only [hgx, hfix _ (hr u hu) x hx]
  · simp only [sub_zero]
    exact hinv.2 hx
  · simp only [sub_self]
    rw [show g (H (x, 1)) = x from hinv.1 hx, h0 x hx]

/-- A change of parameter of degree one is onto. -/
theorem surjective_of_add_period {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hper : ∀ t, κ (t + 2 * Real.pi) = κ t + 2 * Real.pi) : Function.Surjective κ := fun y => by
  obtain ⟨K, hK⟩ := exists_nat_ge (|y - κ 0| / (2 * Real.pi))
  rw [div_le_iff₀ Real.two_pi_pos] at hK
  obtain ⟨h1, h2⟩ := abs_le.1 hK
  have ha := Link.add_int_mul_two_pi_of_add_two_pi hper 0 (-K)
  have hb := Link.add_int_mul_two_pi_of_add_two_pi hper 0 K
  push_cast at ha hb
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := 0 + -(K : ℝ) * (2 * Real.pi))
    (b := 0 + (K : ℝ) * (2 * Real.pi)) (by nlinarith [Real.two_pi_pos, K.cast_nonneg (α := ℝ)])
    hκ.continuousOn (show y ∈ Icc _ _ from ⟨by rw [ha]; linarith, by rw [hb]; linarith⟩)
  exact ⟨t, ht⟩

/-- The extension to `D × ℝ` commutes with the whole translations of the height. -/
theorem wrap_add_int (C : ℂ × ℝ → ℂ × ℝ) (p : ℂ × ℝ) (k : ℤ) :
    wrap C (p.1, p.2 + k) = ((wrap C p).1, (wrap C p).2 + k) := by
  simp only [wrap, Int.fract_add_intCast, Int.floor_add_intCast, Int.cast_add, add_assoc]

/-- **The extended inverse of the end of an isotopy** undoes it, up to whole heights. -/
theorem wrap_end {H A : (ℂ × ℝ) × ℝ → ℂ × ℝ} (hH : BalancedTangle.IsBoundaryFixingIsotopy H)
    (hA : IsFixingFamily A) (hAH : ∀ x ∈ cylinder, A (H (x, 1), 1) = x) {p : ℂ × ℝ}
    (hp : p ∈ cylinder) (hlt : ‖p.1‖ < 1) (k : ℤ) : ‖(H (p, 1)).1‖ < 1 ∧
      wrap (fun x => A (x, 1)) ((H (p, 1)).1, (H (p, 1)).2 + k) = (p.1, p.2 + k) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  by_cases ho : p ∈ openCylinder
  · have hm := IsFixingFamily.mem_openCylinder ⟨hH.1, hH.2.1, hH.2.2.2⟩ h1 ho
    have hf : ⌊(H (p, 1)).2⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hm.2.1.le, hm.2.2⟩
    refine ⟨mem_ball_zero_iff.1 hm.1, ?_⟩
    rw [wrap_add_int]
    simp only [wrap, Int.fract, hf, Int.cast_zero, sub_zero, add_zero, hAH p hp]
  · have hy : Int.fract p.2 = 0 := by
      by_contra hne
      refine ho ⟨mem_ball_zero_iff.2 hlt, lt_of_le_of_ne hp.2.1 fun h0 => hne ?_,
        lt_of_le_of_ne hp.2.2 fun h0 => hne ?_⟩
      · rw [← h0, Int.fract_zero]
      · rw [h0, Int.fract_one]
    rw [hH.2.2.2 1 h1 p ⟨hp, ho⟩, wrap_add_int, (wrap_spec hA h1 hlt).2.2.2 hy]
    exact ⟨hlt, rfl⟩

/-- **Directions are carried along** by the extension. -/
theorem sameRay_wrap {A : (ℂ × ℝ) × ℝ → ℂ × ℝ} (hA : IsFixingFamily A) {γ γ₁ e : ℝ → ℂ × ℝ}
    {κ : ℝ → ℝ} {r t : ℝ} {k : ℤ} (hγ₁ : DifferentiableAt ℝ γ₁ r) (hmem : γ₁ r ∈ openCylinder)
    (hγ : ∀ᶠ s in 𝓝 r, γ s = A (γ₁ s, 1)) (he : DifferentiableAt ℝ e (κ t))
    (hκ : 0 < deriv κ t) (heq : e (κ t) = ((γ₁ r).1, (γ₁ r).2 + k))
    (hray : SameRay ℝ (deriv e (κ t)) (deriv γ₁ r)) :
    SameRay ℝ (deriv (fun s => wrap (fun x => A (x, 1)) (e (κ s))) t) (deriv γ r) := by
  have hopen : IsOpen openCylinder := isOpen_ball.prod isOpen_Ioo
  have hC : DifferentiableAt ℝ (fun x => A (x, 1)) (γ₁ r) := by
    have h := hA.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (s := cylinder) (f := fun x : ℂ × ℝ => (x, (1 : ℝ)))
      fun x hx => ⟨hx, right_mem_Icc.2 zero_le_one⟩
    exact (h.contDiffAt (mem_of_superset (hopen.mem_nhds hmem) fun x hx =>
      ⟨ball_subset_closedBall hx.1, Ioo_subset_Icc_self hx.2⟩)).differentiableAt (by simp)
  have hκd : DifferentiableAt ℝ κ t := differentiableAt_of_deriv_ne_zero hκ.ne'
  have h1 := ((hC.hasFDerivAt.comp_hasDerivAt r hγ₁.hasDerivAt).congr_of_eventuallyEq hγ).deriv
  set b : ℝ → ℂ × ℝ := fun s => e (κ s) - (0, (k : ℝ)) with hb
  have hbd : HasDerivAt b (deriv κ t • deriv e (κ t)) t :=
    (he.hasDerivAt.scomp t hκd.hasDerivAt).sub_const _
  have hbt : b t = γ₁ r := by simp [hb, heq]
  have hw : ∀ᶠ s in 𝓝 t, wrap (fun x => A (x, 1)) (e (κ s)) = A (b s, 1) + (0, (k : ℝ)) := by
    have := hbd.continuousAt.eventually (hopen.mem_nhds (hbt.symm ▸ hmem))
    filter_upwards [this] with s hs
    have hes : e (κ s) = ((b s).1, (b s).2 + k) := by simp [hb]
    have hf : ⌊(b s).2⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hs.2.1.le, hs.2.2⟩
    rw [hes, wrap_add_int]
    simp only [wrap, Int.fract, hf, Int.cast_zero, sub_zero, add_zero]
    exact Prod.ext (add_zero _).symm rfl
  have hCb : DifferentiableAt ℝ (fun x => A (x, 1)) (b t) := hbt ▸ hC
  have h2 := (((hCb.hasFDerivAt.comp_hasDerivAt t hbd).add_const
    (0, (k : ℝ))).congr_of_eventuallyEq hw).deriv
  rw [h1, h2, hbt]
  exact SameRay.map (fderiv ℝ (fun x => A (x, 1)) (γ₁ r) : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ)
    (hray.pos_smul_left hκ)

/-- A reparametrised link runs along the same curves. -/
theorem runsAlong_reparam {σ : Fin m → ℝ → ℝ} (hσ : ∀ j, ContDiff ℝ ∞ (σ j))
    (hpos : ∀ j t, 0 < deriv (σ j) t) (hper : ∀ j t, σ j (t + 2 * Real.pi) = σ j t + 2 * Real.pi)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set ℝ} (h : BalancedTangle.RunsAlong L γ S) :
    BalancedTangle.RunsAlong (L.reparam σ hσ hpos hper) γ S := fun t ht k s hks => by
  have hd : deriv (L.reparam σ hσ hpos hper k) s = deriv (σ k) s • deriv (L k) (σ k s) :=
    (((L.contDiff k).differentiable (by simp) _).hasDerivAt.scomp s
      ((hσ k).differentiable (by simp) s).hasDerivAt).deriv
  rw [hd]
  exact (h t ht k (σ k s) hks).pos_smul_left (hpos k s)

/-- A function that is transverse to the integers is not always an integer. -/
theorem exists_ne_int_of_transverse {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (htr : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0) : ∃ t, ∀ k : ℤ, h t ≠ k := by
  by_contra! hall
  obtain ⟨k, hk⟩ := hall 0
  have h1 := (hh 0).hasDerivAt.eventually_ne (c := (k : ℝ)) (htr 0 k hk)
  have h2 := (hh 0).continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨z, hz, hz'⟩ := (h1.and (h2.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨l, hl⟩ := hall z
  rw [hl, hk, Int.dist_cast_real, Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hz'
  have h3 : |l - k| < 1 := by exact_mod_cast hz'
  exact hz (by rw [hl, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h3)])

/-- The end of an isotopy that carries the curves of a tangle carries its points. -/
theorem image_carrier {T T' : BalancedTangle n c} {F : ℂ × ℝ → ℂ × ℝ}
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = F (T.arc i t))
    (hc : ∀ j t, T'.circle j t = F (T.circle j t)) : T'.carrier = F '' T.carrier := by
  simp only [BalancedTangle.carrier, image_union, image_iUnion, image_image, ← range_comp]
  congr 1
  · exact iUnion_congr fun i => image_congr fun t ht => ha i t ht
  · exact iUnion_congr fun j => congrArg range (funext fun t => hc j t)

/-- **The isotopy.**  An oriented closure of a tangle is annularly isotopic to its flattened
closure. -/
theorem exists_isFlatLift {T : BalancedTangle n c} (h : T.IsOrientedClosure L) :
    ∃ δ₁ > 0, ∀ δ θ, IsFlattening δ θ → δ < δ₁ →
      ∃ (N : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (q : Fin m → ℝ → ℂ × ℝ),
        IsTubeLift N q ∧ L.AnnularIsotopic N ∧ IsFlatLift T θ q := by
  obtain ⟨T₁, ⟨H, hH, harc, hcirc⟩, hcar, hrunA, hrunC⟩ := h
  have hTH : T₁.carrier = (fun x => H (x, 1)) '' T.carrier := image_carrier harc hcirc
  obtain ⟨e₀, he₀⟩ : ∃ e₀, IsTubeLift L e₀ := exists_isTubeLift fun j t => by
    obtain ⟨p, hp, hpe⟩ : L j t ∈ closureMap '' T₁.carrier := hcar ▸ L.apply_mem_carrier j t
    exact ⟨p, (carrier_spec T₁ hp).1, hpe.symm⟩
  have htube₀ := isTube_of_isTubeLift he₀
  choose K hK using htube₀.exists_period
  choose δ' hδ' a ha σ hσ hpos hper hσa using fun j => exists_seam_parameter
    (htube₀.contDiff_height j) (k₀ := K j) (fun t => by rw [hK])
    (deriv_height_ne_zero hcar hrunA he₀ j)
  obtain ⟨δ₁, hδ₁, hhalf, hδ₁'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (((gt_mem_nhds (one_half_pos (α := ℝ))).filter_mono nhdsWithin_le_nhds).and
    (eventually_all.2 fun j => (gt_mem_nhds (hδ' j)).filter_mono nhdsWithin_le_nhds))).exists
  set L' := L.reparam σ hσ hpos hper with hL'
  set e : Fin m → ℝ → ℂ × ℝ := fun j t => e₀ j (σ j t) with hedef
  have he : IsTubeLift L' e := ⟨fun j => (he₀.contDiff j).comp (hσ j), fun j t => he₀.norm_lt j _,
    fun j t => he₀.apply_eq j _⟩
  have hcar' : L'.carrier = closureMap '' T₁.carrier :=
    (L.carrier_reparam σ hσ hpos hper).trans hcar
  have hLL' : L.AnnularIsotopic L' := by
    refine annularIsotopic_of_carrier_eq he₀.isAnnular (L.carrier_reparam σ hσ hpos hper).symm
      fun i => ⟨i, 0, σ i 0, rfl, ?_⟩
    have hd : deriv (L' i) 0 = deriv (σ i) 0 • deriv (L i) (σ i 0) :=
      (((L.contDiff i).differentiable (by simp) _).hasDerivAt.scomp 0
        ((hσ i).differentiable (by simp) 0).hasDerivAt).deriv
    rw [hd]
    exact SameRay.sameRay_pos_smul_left _ (hpos i 0)
  refine ⟨δ₁, hδ₁, fun δ θ hθ hδ => ?_⟩
  obtain ⟨κ, hκ, hκper, hκh, hκpos, hM, hLM⟩ := (isTube_of_isTubeLift he).exists_flattened hhalf.le
    ha (fun j t k hk => hσa j t k (hk.trans (hδ₁' j))) hθ hδ
  obtain ⟨M, hMf⟩ := hM.exists_link
  obtain ⟨A, hA, hA0, hAH⟩ := exists_reversed hH
  obtain ⟨η, hη, hη', hηs⟩ := hθ.exists_inverse
  obtain ⟨hN, hMN⟩ := hM.exists_conjugated hA hA0 hθ hη hη' hηs
  obtain ⟨N, hNq⟩ := hN.exists_link
  refine ⟨N, _, hNq, (hLL'.trans (hLM L' M he hMf)).trans (hMN M N hMf hNq), ?_⟩
  have hw : ∀ j t, ((flatConj θ η (fun p => A (p, 1)) ((e j (κ j t)).1, (e j t).2)).1,
      θ (flatConj θ η (fun p => A (p, 1)) ((e j (κ j t)).1, (e j t).2)).2) =
      wrap (fun p => A (p, 1)) (e j (κ j t)) := fun j t => by
    simp only [flatConj, hη', ← hκh, Prod.mk.eta]
  have hsplit : ∀ j s, ∃ p ∈ T.carrier, ∃ k : ℤ, e j s = ((H (p, 1)).1, (H (p, 1)).2 + k) ∧
      wrap (fun p => A (p, 1)) (e j s) = (p.1, p.2 + k) := fun j s => by
    obtain ⟨x, hx, hxe⟩ : L' j s ∈ closureMap '' T₁.carrier := hcar' ▸ L'.apply_mem_carrier j s
    have hx1 := (carrier_spec T₁ hx).1
    obtain ⟨p, hp, rfl⟩ := hTH ▸ hx
    obtain ⟨h1, k, hk⟩ := (closureMap_eq_iff (he.norm_lt j s) hx1).1
      ((he.apply_eq j s).symm.trans hxe.symm)
    obtain ⟨hp1, hp2, -⟩ := carrier_spec T hp
    have h2 : e j s = ((H (p, 1)).1, (H (p, 1)).2 + k) := Prod.ext h1 hk
    exact ⟨p, hp, k, h2, h2 ▸ (wrap_end hH hA hAH (mk_mem_cylinder hp1 hp2) hp1 k).2⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hray : ∀ (γ γ₁ : ℝ → ℂ × ℝ) (r : ℝ), Differentiable ℝ γ₁ →
      (∀ᶠ s in 𝓝 r, γ s ∈ openCylinder ∧ γ₁ s = H (γ s, 1)) →
      (∀ j s, L' j s = closureMap (γ₁ r) →
        SameRay ℝ (deriv (L' j) s) (deriv (closureMap ∘ γ₁) r)) →
      ∀ j t (k : ℤ), wrap (fun p => A (p, 1)) (e j (κ j t)) = ((γ r).1, (γ r).2 + k) →
        SameRay ℝ (deriv (fun s => wrap (fun p => A (p, 1)) (e j (κ j s))) t) (deriv γ r) := by
    intro γ γ₁ r hγ₁ hγ hrun j t k hk
    obtain ⟨hr, hHr⟩ := hγ.self_of_nhds
    obtain ⟨p, hp, k', h1, h2⟩ := hsplit j (κ j t)
    have hpI := (carrier_spec T hp).2.1
    obtain ⟨hz, hy⟩ : p.1 = (γ r).1 ∧ p.2 + k' = (γ r).2 + k := Prod.ext_iff.1 (h2.symm.trans hk)
    obtain rfl : k' = k := by
      have a : (k' : ℝ) < k + 1 := by linarith [hr.2.2, hpI.1]
      have b : (k : ℝ) < k' + 1 := by linarith [hr.2.1, hpI.2]
      have a' : k' < k + 1 := by exact_mod_cast a
      have b' : k < k' + 1 := by exact_mod_cast b
      omega
    obtain rfl : p = γ r := Prod.ext hz (by linarith)
    rw [← hHr] at h1
    have hmem : γ₁ r ∈ openCylinder :=
      hHr ▸ IsFixingFamily.mem_openCylinder ⟨hH.1, hH.2.1, hH.2.2.2⟩ h01 hr
    have hed : DifferentiableAt ℝ (e j) (κ j t) := (he.contDiff j).differentiable (by simp) _
    refine sameRay_wrap hA (hγ₁ r) hmem (hγ.mono fun s hs => ?_) hed (hκpos j t fun l hl => ?_) h1
      (sameRay_lift hed (hγ₁ r) (mem_ball_zero_iff.1 hmem.1) h1 ?_)
    · rw [hs.2, hAH _ ⟨ball_subset_closedBall hs.1.1, Ioo_subset_Icc_self hs.1.2⟩]
    · have h3 := hκh j t
      rw [h1, hl, hθ.apply_int] at h3
      have a : (k' : ℝ) < l := by linarith [hmem.2.1]
      have b : (l : ℝ) < k' + 1 := by linarith [hmem.2.2]
      have a' : k' < l := by exact_mod_cast a
      have b' : l < k' + 1 := by exact_mod_cast b
      omega
    · rw [show (fun x => closureMap (e j x)) = L' j from funext fun x => (he.apply_eq j x).symm]
      exact hrun j _ (by rw [he.apply_eq, h1, closureMap_add_int])
  refine ⟨fun j t => ?_, fun p hp => ?_, fun j => ?_, fun i r hr j t k hk => ?_,
    fun i r j t k hk => ?_⟩
  · obtain ⟨p, hp, k, -, hk⟩ := hsplit j (κ j t)
    exact ⟨p, hp, k, (hw j t).trans hk⟩
  · have hx : H (p, 1) ∈ T₁.carrier := hTH ▸ mem_image_of_mem _ hp
    obtain ⟨j, s, hs⟩ := Link.mem_carrier.1 (hcar'.symm ▸ mem_image_of_mem closureMap hx)
    obtain ⟨h1, k, hk⟩ := (closureMap_eq_iff (he.norm_lt j s) (carrier_spec T₁ hx).1).1
      ((he.apply_eq j s).symm.trans hs)
    obtain ⟨t, rfl⟩ := surjective_of_add_period (hκ j).continuous (hκper j) s
    obtain ⟨hp1, hp2, -⟩ := carrier_spec T hp
    refine ⟨j, t, k, (hw j t).trans ?_⟩
    rw [show e j (κ j t) = ((H (p, 1)).1, (H (p, 1)).2 + k) from Prod.ext h1 hk]
    exact (wrap_end hH hA hAH (mk_mem_cylinder hp1 hp2) hp1 k).2
  · obtain ⟨t, ht⟩ := exists_ne_int_of_transverse ((he.contDiff j).snd.differentiable (by simp))
      fun t k hk h0 => (ha j).ne' <| by
        have h1 := hσa j t k
        rw [show (e₀ j (σ j t)).2 = k from hk, sub_self, abs_zero] at h1
        exact (h1 (hδ' j)).symm.trans (abs_eq_zero.2 h0)
    refine ⟨t, fun k hk => ?_⟩
    have h3 := congrArg Prod.snd (hw j t)
    have hlt := he.norm_lt j (κ j t)
    obtain ⟨-, -, h4, -⟩ := wrap_spec hA h01 hlt
    have h5 : 0 < Int.fract (e j (κ j t)).2 := by
      refine (Int.fract_nonneg _).lt_of_ne' fun h0 => ?_
      obtain ⟨l, hl⟩ := Int.fract_eq_zero_iff.1 h0
      refine ht l (hθ.strictMono.injective ?_)
      rw [← hκh, hθ.apply_int, hl]
    have h6 := hA.mem_openCylinder h01 (x := ((e j (κ j t)).1, Int.fract (e j (κ j t)).2))
      ⟨mem_ball_zero_iff.2 hlt, h5, Int.fract_lt_one _⟩
    simp only [hk, hθ.apply_int] at h3
    rw [← h3] at h4
    have a : ((⌊(e j (κ j t)).2⌋ : ℤ) : ℝ) < k := by linarith [h6.2.1]
    have b : (k : ℝ) < (⌊(e j (κ j t)).2⌋ : ℤ) + 1 := by linarith [h6.2.2]
    have a' : ⌊(e j (κ j t)).2⌋ < k := by exact_mod_cast a
    have b' : k < ⌊(e j (κ j t)).2⌋ + 1 := by exact_mod_cast b
    omega
  · simp only [hw] at hk ⊢
    exact hray (T.arc i) (T₁.arc i) r ((T₁.arc_contDiff i).differentiable (by simp))
      (mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun s hs =>
        ⟨T.arc_mem_openCylinder i s hs, harc i s (Ioo_subset_Icc_self hs)⟩)
      (runsAlong_reparam hσ hpos hper (hrunA i) r hr) j t k hk
  · simp only [hw] at hk ⊢
    exact hray (T.circle i) (T₁.circle i) r ((T₁.circle_contDiff i).differentiable (by simp))
      (Eventually.of_forall fun s => ⟨T.circle_mem_openCylinder i s, hcirc i s⟩)
      (runsAlong_reparam hσ hpos hper (hrunC i) r (mem_univ r)) j t k hk

end TangleClosure

end FurtherTheory

end
