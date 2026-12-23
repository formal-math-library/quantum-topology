/-
Straight plane pictures and the bidegree of the maps of pictures.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Relations.Layers
import Canon.Lemmas.FurtherNotions.Models.CableDots.Relations.Stack
import Canon.Models.StatementNotions.Shapes.AnnulusDots
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler

/-!
# Straight pictures

The straight picture of a cable keeps every parallel in its place.  Its diagram is radial, so its
map is the identity, and straight pictures stack to straight pictures.  The diagrams of all
pictures are swept by disjoint curves, so their surfaces have Euler characteristic `0` and their
maps keep the bidegree.

## Main definitions and results

* `FoamCat.KirbyColour.straightCurve d`, `FoamCat.KirbyColour.isPlanar_straight`: the picture.
* `FoamCat.KirbyColour.map_straight`: its map is the identity.
* `FoamCat.KirbyColour.IsPlanar.exists_map_of`: maps of pictures keep the bidegree.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m m' : Fin n → ℕ}
  {κ : Type} {comp : κ → Fin n} {d d₁ d₂ : ℝ} {c : κ → ℝ → ℝ × ℝ}

/-- The curve of a parallel that keeps its place, of depth `d`. -/
def straightCurve (d : ℝ) (a : Parallel m) (u : ℝ) : ℝ × ℝ := (d * orient a.2 u, copyRadius a.2)

theorem deriv_straightCurve (d : ℝ) (a : Parallel m) (u : ℝ) :
    deriv (straightCurve d a) u = (d * parallelSign a.2, 0) :=
  (((hasDerivAt_orient a.2 u).const_mul d).prodMk (hasDerivAt_const u (copyRadius a.2))).deriv

/-- **The straight picture.** -/
theorem isPlanar_straight (hd : 0 < d) :
    IsPlanar d m m (Sigma.fst (β := fun i => Fin (m i))) (straightCurve d) := by
  have hmem : ∀ (a : Parallel m), ∀ u ∈ Icc (0 : ℝ) 1, d * orient a.2 u ∈ Icc 0 d := fun a u hu =>
    ⟨mul_nonneg hd.le (orient_mem _ hu).1, mul_le_of_le_one_right hd.le (orient_mem _ hu).2⟩
  refine ⟨⟨fun a => (contDiff_const.mul (contDiff_orient a.2)).prodMk contDiff_const, hmem,
    fun a u hu => ⟨mul_pos hd (orient_mem_Ioo _ hu).1,
      mul_lt_of_lt_one_right hd (orient_mem_Ioo _ hu).2⟩, fun a u _ e => ?_, fun a u hu => ?_,
    fun a => ⟨a, orient a.2 0, orient_end _ (.inl rfl), rfl,
      by simp [straightCurve, orient_orient]⟩,
    fun a => ⟨a, orient a.2 1, orient_end _ (.inr rfl), rfl,
      by simp [straightCurve, orient_orient]⟩⟩, fun a b u hu v hv hc e => ?_⟩
  · rw [deriv_straightCurve, Prod.mk_eq_zero, mul_eq_zero] at e
    rcases parallelSign_eq_one_or a.2 with s | s <;> norm_num [s, hd.ne'] at e
  · have hs : 0 < parallelSign a.2 * (deriv (straightCurve d a) u).1 := by
      rw [deriv_straightCurve, mul_left_comm, parallelSign_mul_self, mul_one]
      exact hd
    rcases orient_end a.2 hu with e | e
    · exact .inl ⟨a, rfl, by simp [straightCurve, e], hs⟩
    · exact .inr ⟨a, rfl, by simp [straightCurve, e], hs⟩
  · simp only [straightCurve, Prod.mk.injEq, mul_eq_mul_left_iff, hd.ne', or_false] at e
    obtain rfl : a = b := parallel_ext hc (Lasagna.Strand.copyRadius_injective e.2)
    exact ⟨rfl, by rw [← orient_orient a.2 u, e.1, orient_orient]⟩

/-- A straight picture upside down is itself. -/
theorem flipCurve_straightCurve (d : ℝ) (a : Parallel m) :
    flipCurve d (straightCurve d a) = straightCurve d a := by
  funext u
  simp only [flipCurve, straightCurve, orient]
  exact Prod.ext (by ring) rfl

/-- Straight pictures stack to straight pictures. -/
theorem isStacked_straight (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    IsStacked d₁ d₂ (Sigma.fst (β := fun i => Fin (m i))) Sigma.fst Sigma.fst
      (straightCurve (d₁ + d₂)) (straightCurve d₁) (straightCurve d₂) id
      (fun a => orientMap a.2 a.2 0 (d₁ / (d₁ + d₂))) id
      (fun a => orientMap a.2 a.2 (d₁ / (d₁ + d₂)) (d₂ / (d₁ + d₂))) := by
  have hd : 0 < d₁ + d₂ := add_pos h₁ h₂
  have q₁ : d₁ / (d₁ + d₂) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos h₁ hd, (div_lt_one hd).2 (by linarith)⟩
  have q₂ : 0 < d₂ / (d₁ + d₂) := div_pos h₂ hd
  have qs : d₁ / (d₁ + d₂) + d₂ / (d₁ + d₂) = 1 := by rw [← add_div, div_self hd.ne']
  have hpos : ∀ (j : ℕ) (x : ℝ), 0 < x → 0 < parallelSign j * (x * parallelSign j) :=
      fun j x hx => by
    rw [mul_left_comm, parallelSign_mul_self, mul_one]; exact hx
  have hlev : ∀ (a : Parallel m) (p q v : ℝ), straightCurve (d₁ + d₂) a (orientMap a.2 a.2 p q v) =
      ((d₁ + d₂) * (p + q * orient a.2 v), copyRadius a.2) := fun a p q v => by
    simp [straightCurve, orientMap, orient_orient]
  refine ⟨fun a => ((isPlanar_straight hd).contDiff a), fun _ => rfl, fun _ => rfl,
    fun a v => (hasDerivAt_orientMap ..).differentiableAt,
    fun a v => (hasDerivAt_orientMap ..).differentiableAt,
    fun a => deriv_orientMap_pos (hpos _ _ q₁.1), fun a => deriv_orientMap_pos (hpos _ _ q₂),
    fun a v hv => orientMap_mem (by simp) (by rw [zero_add]; exact Ioo_subset_Icc_self q₁) hv,
    fun a v hv => orientMap_mem (Ioo_subset_Icc_self q₁) (by rw [qs]; simp) hv,
    fun a v _ => ?_, fun a v _ => ?_, fun a u hu => ?_, fun a v _ e => ?_, fun a v _ e => ?_,
    fun a v _ e => ?_, fun a v _ e => ?_, fun a b v w _ _ hc e e' e'' => ?_⟩
  · rw [id, hlev, straightCurve]
    exact Prod.ext (by simp only; field_simp; ring) rfl
  · rw [id, hlev, straightCurve]
    exact Prod.ext (by simp only; field_simp) rfl
  · obtain ⟨h0, h1⟩ := orient_mem a.2 hu
    rcases le_or_gt ((d₁ + d₂) * orient a.2 u) d₁ with h | h
    · refine .inl ⟨a, orient a.2 ((d₁ + d₂) * orient a.2 u / d₁),
        orient_mem _ ⟨by positivity, (div_le_one h₁).2 h⟩, rfl, ?_⟩
      simp only [orientMap, orient_orient]
      conv_rhs => rw [← orient_orient a.2 u]
      congr 1
      field_simp
      ring
    · refine .inr ⟨a, orient a.2 (((d₁ + d₂) * orient a.2 u - d₁) / d₂), orient_mem _
        ⟨div_nonneg (by linarith) h₂.le, (div_le_one h₂).2 (by nlinarith)⟩, rfl, ?_⟩
      simp only [orientMap, orient_orient]
      conv_rhs => rw [← orient_orient a.2 u]
      congr 1
      field_simp
      ring
  · have : orient a.2 v = 0 := by
      simpa [straightCurve, h₁.ne'] using e
    simp only [orientMap, this, mul_zero, add_zero]
    rw [← orient_orient a.2 v, this]
  · have : orient a.2 v = 1 := by
      simpa [straightCurve, h₂.ne'] using e
    simp only [orientMap, this, mul_one, qs]
    rw [← orient_orient a.2 v, this]
  · have : orient a.2 v = 1 := by simpa [straightCurve, h₁.ne'] using e
    exact orient_mem_Ioo _ (by simpa [this] using q₁)
  · have : orient a.2 v = 0 := by simpa [straightCurve, h₂.ne'] using e
    exact orient_mem_Ioo _ (by simpa [this] using q₁)
  · simp only [straightCurve] at e e' e''
    obtain rfl : a = b :=
      parallel_ext hc (Lasagna.Strand.copyRadius_injective e'')
    refine ⟨rfl, ?_⟩
    have a1 : orient a.2 v = 1 := by simpa [h₁.ne'] using e
    have a2 : orient a.2 w = 0 := by simpa [h₂.ne'] using e'
    simp [orientMap, a1, a2]

variable {R : Type} [CommRing R] {N : ℕ} (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L)

/-- **The map of a straight picture is the identity.** -/
theorem map_straight (hd : 0 < d) :
    (isPlanar_straight (m := m) hd).map A T hd = LinearMap.id := by
  obtain ⟨hb, hD⟩ := ((isPlanar_straight (m := m) hd).exists_diagram T hd).choose_spec
  have hcar : ∀ p, p ∈ (framedCable T m).carrier ↔
      ∃ (a : Parallel m) (t : ℝ), p = T.toSphere a.1 (t, (copyRadius a.2 : ℂ)) := by
    intro p
    constructor
    · rintro ⟨v, ⟨i, t, c', -, rfl⟩, rfl⟩
      exact ⟨_, _, rfl⟩
    · rintro ⟨a, t, rfl⟩
      refine ⟨_, ⟨Fintype.equivFin _ a, parallelSign a.2 * t, 1, one_pos, rfl⟩, ?_⟩
      change T.toSphere ((Fintype.equivFin _).symm (Fintype.equivFin _ a)).1 _ = _
      rw [Equiv.symm_apply_apply, ← mul_assoc, parallelSign_mul_self, one_mul]
  have hrad : ∀ ρ, ρ ∈ Icc (levelRadius d 0) 1 ↔
      ∃ x ∈ Icc (0 : ℝ) d, levelRadius d x = ρ := by
    intro ρ
    constructor
    · intro h
      exact intermediate_value_Icc hd.le (continuous_iff_continuousAt.2 fun x =>
        (hasDerivAt_levelRadius d x).continuousAt).continuousOn (by rwa [levelRadius_self])
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(levelRadius_strictMono d).monotone hx.1,
        levelRadius_self d ▸ (levelRadius_strictMono d).monotone hx.2⟩
  have hcurve : ∀ (a : Parallel m) u, stripCurve (radialCurve d (straightCurve d a)) 0 u =
      (levelRadius d (d * orient a.2 u), (copyRadius a.2 : ℂ)) := fun a u => by
    simp [stripCurve, radialCurve, straightCurve]
  have hback : ∀ (a : Parallel m), ∀ ρ ∈ Icc (levelRadius d 0) 1, ∃ u ∈ Icc (0 : ℝ) 1,
      stripCurve (radialCurve d (straightCurve d a)) 0 u = (ρ, (copyRadius a.2 : ℂ)) := by
    intro a ρ hρ
    obtain ⟨x, hx, rfl⟩ := (hrad ρ).1 hρ
    refine ⟨orient a.2 (x / d), orient_mem _ ⟨div_nonneg hx.1 hd.le, (div_le_one hd).2 hx.2⟩, ?_⟩
    rw [hcurve, orient_orient, mul_div_cancel₀ _ hd.ne']
  have hfwd : ∀ (a : Parallel m), ∀ u ∈ Icc (0 : ℝ) 1,
      levelRadius d (d * orient a.2 u) ∈ Icc (levelRadius d 0) 1 := fun a u hu =>
    (hrad _).2 ⟨_, ⟨mul_nonneg hd.le (orient_mem _ hu).1,
      mul_le_of_le_one_right hd.le (orient_mem _ hu).2⟩, rfl⟩
  refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun v => ?_
  simp only [IsPlanar.map, LinearMap.comp_apply, DirectSum.lof_eq_of, Lasagna.Theory.totalMap_of,
    LinearMap.id_apply]
  refine A.evaluate_radial' _ ⟨levelRadius d 0, (levelRadius_zero_mem hd).1,
    (levelRadius_zero_mem hd).2, fun p _ => hb p, ?_, ?_⟩ q v
  · rw [hD.carrier_eq]
    ext x
    constructor
    · rintro ⟨_, _, _, ⟨a, u, hu, c', -, e⟩, t, rfl⟩
      simp only [hcurve, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact ⟨_, (hcar _).2 ⟨a, t, rfl⟩, _, hfwd a u hu, rfl⟩
    · rintro ⟨p, hp, ρ, hρ, rfl⟩
      obtain ⟨a, t, rfl⟩ := (hcar p).1 hp
      obtain ⟨u, hu, e⟩ := hback a ρ hρ
      exact ⟨a.1, (ρ, (copyRadius a.2 : ℂ)), _, ⟨a, u, hu, 1, one_pos,
        congrArg (fun q => (a.1, q, (1 : ℝ) • deriv (stripCurve (radialCurve d (straightCurve d a))
          0) u)) e.symm⟩, t, rfl⟩
  · rw [hD.normal_eq]
    ext x
    constructor
    · rintro ⟨_, _, _, ⟨a, u, hu, c', -, e⟩, t, rfl⟩
      simp only [hcurve, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      refine ⟨_, ⟨Fintype.equivFin _ a, parallelSign a.2 * t, rfl⟩, _, hfwd a u hu, ?_⟩
      rw [Equiv.symm_apply_apply, ← mul_assoc, parallelSign_mul_self, one_mul]
      exact Lasagna.Shape.shellVector_normal _ _ _ _
    · rintro ⟨_, ⟨i, t, rfl⟩, ρ, hρ, rfl⟩
      obtain ⟨u, hu, e⟩ := hback ((Fintype.equivFin (Parallel m)).symm i) ρ hρ
      exact ⟨((Fintype.equivFin (Parallel m)).symm i).1,
        (ρ, (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2 : ℂ)), _,
        ⟨(Fintype.equivFin (Parallel m)).symm i, u, hu, 1, one_pos,
          congrArg (fun q => (((Fintype.equivFin (Parallel m)).symm i).1, q,
            (1 : ℝ) • deriv (stripCurve (radialCurve d (straightCurve d
              ((Fintype.equivFin (Parallel m)).symm i))) 0) u)) e.symm⟩,
        _, (Lasagna.Shape.shellVector_normal _ _ _ _).symm⟩

/-- The surface of a picture has Euler characteristic `0`. -/
theorem IsPlanar.eulerCharacteristic_eq [Finite κ] (h : IsPlanar d m m' comp c) (hd : 0 < d) :
    AlgebraicTopology.eulerCharacteristic (h.exists_diagram T hd).choose.surface.carrier = 0 := by
  have e : Lasagna.tubeSheets T.toSphere comp (fun α r => levelRadius d (c α r).1)
      (fun α r => ((c α r).2 : ℂ)) 0 1 = (h.exists_diagram T hd).choose.surface.carrier := by
    rw [(h.exists_diagram T hd).choose_spec.2.carrier_eq]
    ext x
    constructor
    · rintro ⟨α, t, u, hu, rfl⟩
      refine ⟨_, _, _, ⟨α, u, hu, 1, one_pos, rfl⟩, t, ?_⟩
      simp only [stripCurve, radialCurve, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
      rfl
    · rintro ⟨_, _, _, ⟨α, u, hu, c', -, e⟩, t, rfl⟩
      simp only [stripCurve, radialCurve, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero,
        Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact ⟨α, t, u, hu, rfl⟩
  rw [← e]
  exact (Lasagna.tubeSheets_euler T.toSphere comp _ _ zero_le_one
    (fun α => (continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_levelRadius d x).continuousAt).comp (h.contDiff α).continuous.fst)
    (fun α => Complex.continuous_ofReal.comp (h.contDiff α).continuous.snd)
    (fun α r _ => levelRadius_pos _ _) fun α β u hu v hv e hc e' => h.injective α β u hu v hv hc
      (Prod.ext ((levelRadius_strictMono d).injective e) (Complex.ofReal_injective e'))).2.2

/-- **The map of a picture keeps the bidegree.** -/
theorem IsPlanar.exists_map_of [Finite κ] (h : IsPlanar d m m' comp c) (hd : 0 < d) (p : ℤ × ℤ) :
    ∃ g : A.space (framedCable T m) p →ₗ[R] A.space (framedCable T m') p, ∀ x,
      h.map A T hd (DirectSum.of (fun q => A.space (framedCable T m) q) p x) =
        DirectSum.of (fun q => A.space (framedCable T m') q) p (g x) := by
  set E := (h.exists_diagram T hd).choose with hE
  have hdeg : E.surface.degree N (fun _ : Unit => p) = p := by
    rw [Lasagna.Surface.degree, hE, h.eulerCharacteristic_eq T hd]
    simp
  let g' : A.space (framedCable T m) p →ₗ[R]
      A.space (framedCable T m') (E.surface.degree N fun _ : Unit => p) :=
    (A.evaluate E fun _ => p).toLinearMap (fun _ => 0) ()
  have hg : ∀ x, h.map A T hd (DirectSum.of (fun q => A.space (framedCable T m) q) p x) =
      DirectSum.of (fun q => A.space (framedCable T m') q) _ (g' x) := fun x => by
    rw [IsPlanar.map, Lasagna.Theory.totalMap_of]
    exact congrArg _ (congrArg (A.evaluate E fun _ => p) (funext fun _ => by simp))
  suffices ∀ q, ∀ g'' : A.space (framedCable T m) p →ₗ[R] A.space (framedCable T m') q, q = p →
      ∃ g : A.space (framedCable T m) p →ₗ[R] A.space (framedCable T m') p, ∀ x,
        DirectSum.of (fun r => A.space (framedCable T m') r) q (g'' x) =
          DirectSum.of (fun r => A.space (framedCable T m') r) p (g x) by
    obtain ⟨g, hg'⟩ := this _ g' hdeg
    exact ⟨g, fun x => (hg x).trans (hg' x)⟩
  rintro q g'' rfl
  exact ⟨g'', fun x => rfl⟩

end FoamCat.KirbyColour

end
