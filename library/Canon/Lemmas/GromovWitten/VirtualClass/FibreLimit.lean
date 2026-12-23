/-
Limits of maps of stable curves with three marked fibres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Compact.PolarLimit
import Canon.Lemmas.GromovWitten.VirtualClass.FibreUnique
import Canon.Lemmas.GromovWitten.VirtualClass.FollowFibres
import Canon.Lemmas.GromovWitten.VirtualClass.SimplePoles

/-!
# Limits of maps with marked fibres

Stable curves that are marked by the fibres of maps over three points, one of them `∞`, tend to a
curve marked by the fibres of a map.  Then the maps converge: their coordinates have simple poles at
marked points, and the values at other marked points determine them.

## Main definitions

* `GromovWitten.FixedMaps.IsPolarCoordinate`: the coordinate of a map, with its residues.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreMap.exists_eq_mul`: uniqueness.
* `GromovWitten.FixedMaps.StableMap.IsFibreMap.exists_tendsto`: the coordinates and residues
  converge.
* `GromovWitten.FixedMaps.StableMap.IsFibreMap.tendstoUniformlyOn`: uniform convergence.
-/

open Function Set Filter Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- The order of a quotient is not negative at a zero or pole of the denominator, if the numerator
has at least the same order. -/
theorem order_div_nonneg {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {G f : X → ℂ} {x : X} {e : ℤ} (hf : RiemannSurface.order f x = e)
    (hfm : RiemannSurface.MeromorphicAt f x) (hG : RiemannSurface.MeromorphicAt G x)
    (h : (e : WithTop ℤ) ≤ RiemannSurface.order G x) :
    0 ≤ RiemannSurface.order (fun y => G y / f y) x := by
  have h1 : RiemannSurface.order (fun y => G y / f y) x =
      RiemannSurface.order G x - RiemannSurface.order f x := meromorphicOrderAt_div hG hfm
  rw [h1, hf]
  generalize RiemannSurface.order G x = k at h
  cases k with
  | top => exact le_top
  | coe k => exact_mod_cast sub_nonneg.2 (WithTop.coe_le_coe.1 h)

namespace StableMap.IsFibreMap

variable {g n d : ℕ} {C : StableNodalCurve g (n + 3 * d)} {q : Fin 3 → OnePoint ℂ}
  {φ : C.carrier → OnePoint ℂ}

/-- A function that has at most simple poles over `∞` and vanishes over another point is a multiple
of a difference of coordinates. -/
theorem exists_eq_mul (h : IsFibreMap C q φ) {i j : Fin 3} (hi : q i = ∞) (hj : q j ≠ ∞)
    {b : Fin (n + 3 * d) → ℂ} {G : C.carrier → ℂ} (hG : HasMarkPoles C (fun _ => 1) b G)
    (hb : ∀ k, b k ≠ 0 → φ (C.mark k) = ∞) (h0 : ∀ x, φ x = q j → G x = 0) :
    ∃ c, ∀ x, φ x ≠ ∞ → G x = c * (coordinate (φ x) - coordinate (q j)) := by
  set f : C.carrier → ℂ := fun x => coordinate (φ x) - coordinate (q j)
  have hpole (x) (hx : φ x ≠ ∞) : x ∉ HasMarkPoles.poles C b := fun hxb => by
    obtain ⟨k, hk, rfl⟩ := HasMarkPoles.mem_poles.1 hxb
    exact hx (hb k hk)
  have hGd (x) (hx : φ x ≠ ∞) := hG.mdifferentiableAt_of_notMem x (hpole x hx)
  have hfd (x) (hx : φ x ≠ ∞) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x :=
    (mdifferentiableAt_coordinate (h.mdifferentiable x) hx).sub mdifferentiableAt_const
  have hf0 (x) (hx : φ x ≠ ∞) : f x = 0 ↔ φ x = q j := by
    rw [sub_eq_zero, ← OnePoint.coe_eq_coe, coe_coordinate hx, coe_coordinate hj]
  have hGm := meromorphicOn_of_finset hG.mdifferentiableAt_of_notMem hG.order_neg
  have hfm (x) : RiemannSurface.MeromorphicAt f x :=
    (FixedMaps.order_coordinate h.mdifferentiable x).1.sub (MeromorphicAt.const _ _)
  have hGa (x) (hx : x ∉ HasMarkPoles.poles C b) : 0 ≤ RiemannSurface.order G x :=
    (analyticAt_chart (f := G) (mem_chart_source ℂ x) (eventually_of_mem
      ((Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds hx)
        hG.mdifferentiableAt_of_notMem)).meromorphicOrderAt_nonneg
  have hd (x) (hx : φ x ≠ ∞) (hx' : φ x ≠ q j) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => G y / f y) x :=
    (hGd x hx).div (hfd x hx) ((hf0 x hx).not.2 hx')
  have hr (x) : 0 ≤ RiemannSurface.order (fun y => G y / f y) x := by
    by_cases hx : φ x = ∞
    · have h1 := h.order_eq_neg_one hi hx
      refine order_div_nonneg (e := -1) ?_ (hfm x) (hGm x trivial) ?_
      · refine Eq.trans ?_ h1
        change meromorphicOrderAt ((fun y => coordinate (φ y)) ∘ (chartAt ℂ x).symm +
          fun _ => -coordinate (q j)) _ = _
        exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
          ((h1.trans_lt (by decide)).trans_le analyticAt_const.meromorphicOrderAt_nonneg)
      · by_cases hxb : x ∈ HasMarkPoles.poles C b
        · obtain ⟨k, hk, rfl⟩ := HasMarkPoles.mem_poles.1 hxb
          exact (hG.order_mark k hk).ge
        · exact le_trans (by decide) (hGa x hxb)
    · by_cases hx' : φ x = q j
      · refine order_div_nonneg (e := 1) ?_ (hfm x) (hGm x trivial) ?_
        · have h1 := h.order_sub_eq_one hx' hx
          rw [hx'] at h1
          exact h1
        · have h1 := one_le_order_sub hG.mdifferentiableAt_of_notMem (hpole x hx)
          simp only [h0 x hx', sub_zero] at h1
          exact h1
      · refine (analyticAt_chart (mem_chart_source ℂ x) ?_).meromorphicOrderAt_nonneg
        have hc := (h.mdifferentiable x).continuousAt
        filter_upwards [hc.eventually_ne hx, hc.eventually_ne hx'] with y hy hy' using hd y hy hy'
  obtain ⟨R, hR, hRr⟩ := exists_mdifferentiable_eq (f := fun y => G y / f y)
    (fun x _ => (hGm x trivial).div (hfm x)) hr
  have hmark (k : Fin C.nodes) (i) : φ (C.node k).1 ≠ q i := fun hk => by
    obtain ⟨j, hj⟩ := (h.preimage_eq i).le hk
    exact C.mark_ne_branch _ (k, false) hj
  have hRx (x) (hx : φ x ≠ ∞) (hx' : φ x ≠ q j) := hRr x (hd x hx hx').continuousAt
  have hc := eq_of_mdifferentiable C hR fun k => by
    rw [hRx _ (hi ▸ hmark k i) (hmark k j), hRx _ (h.node_eq k ▸ hi ▸ hmark k i)
      (h.node_eq k ▸ hmark k j), hG.node_eq, show f (C.node k).1 = f (C.node k).2 from
        congrArg (fun p => coordinate p - coordinate (q j)) (h.node_eq k)]
  have : Nonempty C.carrier := C.connected.toNonempty.elim fun z => ⟨z.out⟩
  refine ⟨R (Classical.arbitrary _), fun x hx => ?_⟩
  by_cases hx' : φ x = q j
  · rw [h0 x hx', hx', sub_self, mul_zero]
  · rw [hc _ x, hRx x hx hx', div_mul_cancel₀ _ ((hf0 x hx).not.2 hx')]

/-- A marked point lies over `q i` exactly if it is one of the points of this fibre. -/
theorem apply_mark_eq_iff (h : IsFibreMap C q φ) {i : Fin 3} {k : Fin (n + 3 * d)} :
    φ (C.mark k) = q i ↔ k ∈ range fun j => Fin.natAdd n (finProdFinEquiv (i, j)) := by
  rw [← mem_singleton_iff, ← mem_preimage, h.preimage_eq]
  exact exists_congr fun j => C.injective_mark.eq_iff

end StableMap.IsFibreMap

section Model

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r}

/-- The coefficients of the polar parts of a multiple. -/
theorem eq_mul_of_isPolarFunction {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8} {b s : Fin n → ℂ}
    {G f : F.Carrier w hw → ℂ} (hG : IsPolarFunction (F.curve w hN hw)
      (fun i P => b i / (markCoord F w hw i P - w.2.2 i)) G)
    (hf : IsPolarFunction (F.curve w hN hw)
      (fun i P => s i / (markCoord F w hw i P - w.2.2 i)) f) {c : ℂ}
    (h : ∀ P, (∀ i, F.markPoint w hw i ≠ P) → G P = c * f P) (i : Fin n) : b i = c * s i := by
  have hz := taylorCoord_markCoord (F := F) hw
  have h1 : IsPolarFunction (F.curve w hN hw) (principalParts (μ := fun _ => 1)
      (fun i _ => b i - c * s i) fun i P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P))
        fun P => G P + -c * f P := by
    refine (congrArg (IsPolarFunction _ · _) ?_).mp (hG.add (hf.const_mul (-c)))
    funext i P
    simp [principalParts, taylorCoord, div_eq_mul_inv]
    ring
  have h2 := h1.eq_zero_of_const (fun i => (hz i).1) (fun i => (hz i).2.1) (fun i => (hz i).2.2)
    (a := 0) fun P hP => by rw [h P hP]; ring
  exact sub_eq_zero.1 (congrFun (congrFun h2 i) 0)

variable {α : Type*} {l : Filter α} {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {w₀ : Param F.crit C.nodes n} {hw₀ : ‖w₀‖ < 1 / 8}

/-- The marked points converge. -/
theorem tendsto_markCore (hwl : Tendsto w l (𝓝 w₀)) (i : Fin n) :
    Tendsto (fun a => markCore F (w a) (hw a) i) l (𝓝 (markCore F w₀ hw₀ i)) := by
  rw [tendsto_subtype_rng]
  exact ((F.coord _).continuousAt_symm (F.closedBall_subset _ (mem_closedBall_zero_iff.2
    ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num))))).tendsto.comp
      ((((continuous_apply i).comp (continuous_snd.comp continuous_snd)).tendsto w₀).comp hwl)

/-- The marked points are no points next to the necks. -/
theorem markCore_ne_collarPoint {i : Fin n} {c : Cut F.crit C.nodes} :
    markCore F w₀ hw₀ i ≠ F.collarPoint c := fun h =>
  symm_notMem_cut ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num)) c
    ⟨3 / 2, by rw [mem_closedBall_zero_iff]; norm_num, (congrArg Subtype.val h).symm⟩

end Model

section Family

variable {g n d : ℕ} {C : StableNodalCurve g (n + 3 * d)} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {q : Fin 3 → OnePoint ℂ}

/-- A marked point of a model curve lies over `q i` exactly if it is one of the points of this
fibre. -/
theorem StableMap.IsFibreMap.apply_markPoint_eq_iff {w : Param F.crit C.nodes (n + 3 * d)}
    {hw : ‖w‖ < 1 / 8} {φ : F.Carrier w hw → OnePoint ℂ} (h : IsFibreMap (F.curve w hN hw) q φ)
    {i : Fin 3} {k : Fin (n + 3 * d)} : φ (F.markPoint w hw k) = q i ↔
      k ∈ range fun j => Fin.natAdd n (finProdFinEquiv (i, j)) :=
  h.apply_mark_eq_iff

/-- The function `f` on the model curve `D(w)` is the coordinate of the map `φ` off the points over
`∞`.  These are marked points and simple poles of `f` with the residues `s i`. -/
structure IsPolarCoordinate (hN : ∃ f P r, F.Normalises f P r)
    {w : Param F.crit C.nodes (n + 3 * d)} {hw : ‖w‖ < 1 / 8} (φ : F.Carrier w hw → OnePoint ℂ)
    (s : Fin (n + 3 * d) → ℂ) (f : F.Carrier w hw → ℂ) : Prop where
  eq_zero_iff : ∀ i, s i = 0 ↔ φ (F.markPoint w hw i) ≠ ∞
  apply_eq : ∀ P, φ P ≠ ∞ → f P = coordinate (φ P)
  isPolarFunction : IsPolarFunction (F.curve w hN hw)
    (fun i P => s i / (markCoord F w hw i P - w.2.2 i)) f

/-- The coordinate of a map with marked fibres has simple poles at the marked points over `∞`. -/
theorem StableMap.IsFibreMap.exists_isPolarCoordinate {w : Param F.crit C.nodes (n + 3 * d)}
    {hw : ‖w‖ < 1 / 8} {φ : F.Carrier w hw → OnePoint ℂ} (h : IsFibreMap (F.curve w hN hw) q φ)
    (hq : q 0 = ∞) : ∃ s f, IsPolarCoordinate hN φ s f := by
  classical
  have hu (k) : (if φ (F.markPoint w hw k) = ∞ then (1 : ℂ) else 0) = 0 ↔
      φ (F.markPoint w hw k) ≠ ∞ := by simp
  obtain ⟨s, f, h1, h2, h3⟩ := (h.hasMarkPoles hq hu).exists_simple_polarPart
  refine ⟨s, f, fun k => (h1 k).trans (hu k), fun P hP => h2 P fun k hk hkP =>
    hk ((hu k).2 (hkP ▸ hP)), ?_⟩
  simpa [polarPart, taylorCoord] using h3

variable {α : Type*} {l : Filter α} {w : α → Param F.crit C.nodes (n + 3 * d)}
  {hw : ∀ a, ‖w a‖ < 1 / 8} {w₀ : Param F.crit C.nodes (n + 3 * d)} {hw₀ : ‖w₀‖ < 1 / 8}

/-- **Maps with marked fibres converge** if their domains converge: the coordinates and their
residues converge. -/
theorem StableMap.IsFibreMap.exists_tendsto (hwl : Tendsto w l (𝓝 w₀)) (hd : 0 < d)
    (hq : Injective q) (hinf : q 0 = ∞) {φ : ∀ a, F.Carrier (w a) (hw a) → OnePoint ℂ}
    {φ₀ : F.Carrier w₀ hw₀ → OnePoint ℂ} (h₀ : IsFibreMap (F.curve w₀ hN hw₀) q φ₀)
    (hφ : ∀ᶠ a in l, IsFibreMap (F.curve (w a) hN (hw a)) q (φ a)) :
    ∃ (s : α → Fin (n + 3 * d) → ℂ) (s₀ : Fin (n + 3 * d) → ℂ)
      (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ) (Φ₀ : F.Carrier w₀ hw₀ → ℂ),
      (∀ᶠ a in l, IsPolarCoordinate hN (φ a) (s a) (Φ a)) ∧ IsPolarCoordinate hN φ₀ s₀ Φ₀ ∧
        (∀ i, Tendsto (fun a => s a i) l (𝓝 (s₀ i))) ∧
          ∀ x : F.core, (∀ i, markCore F w₀ hw₀ i ≠ x) →
            Tendsto (fun a => Φ a (F.ofCore (w a) (hw a) x)) l (𝓝 (Φ₀ (F.ofCore w₀ hw₀ x))) := by
  obtain ⟨s₀, Φ₀, hΦ₀⟩ := h₀.exists_isPolarCoordinate hinf
  choose! s Φ hΦ using fun a => StableMap.IsFibreMap.exists_isPolarCoordinate (hN := hN)
    (hw := hw a) (φ := φ a) (q := q)
  have hΦ := hφ.mono fun a ha => hΦ a ha hinf
  have h1 : q 1 ≠ ∞ := hinf ▸ hq.ne (by decide)
  have h2 : q 2 ≠ ∞ := hinf ▸ hq.ne (by decide)
  -- the multiples with the values `0` and `1` in the second and third fibre
  set z := coordinate (q 1)
  set κ := coordinate (q 2) - z
  have hκ : κ ≠ 0 := fun h => hq.ne (by decide : (2 : Fin 3) ≠ 1)
    (by rw [← coe_coordinate h1, ← coe_coordinate h2, sub_eq_zero.1 h])
  have hs : ∀ᶠ a in l, ∀ i, s₀ i = 0 → s a i = 0 := by
    filter_upwards [hφ, hΦ] with a ha ha' i hi
    rw [hΦ₀.eq_zero_iff, ← hinf, ne_eq, h₀.apply_markPoint_eq_iff] at hi
    rwa [ha'.eq_zero_iff, ← hinf, ne_eq, ha.apply_markPoint_eq_iff]
  have hval : ∀ᶠ a in l, ∀ i k, k ∈ (range fun j => Fin.natAdd n (finProdFinEquiv (i, j))) →
      q i ≠ ∞ → Φ a (F.markPoint (w a) (hw a) k) = coordinate (q i) := by
    filter_upwards [hφ, hΦ] with a ha ha' i k hk hi
    have h := ha.apply_markPoint_eq_iff.2 hk
    rw [ha'.apply_eq _ (h ▸ hi), h]
  have key (x : F.core) (hx : ∀ i, markCore F w₀ hw₀ i ≠ x) := tendsto_of_simple_poles hwl hw₀
    (hN := hN) (s := fun a i => κ⁻¹ * s a i) (s₀ := fun i => κ⁻¹ * s₀ i)
    (Φ := fun a P => κ⁻¹ * Φ a P + -(κ⁻¹ * z)) (Φ₀ := fun P => κ⁻¹ * Φ₀ P + -(κ⁻¹ * z))
    (Z := range fun j => Fin.natAdd n (finProdFinEquiv (1, j)))
    (i₀ := Fin.natAdd n (finProdFinEquiv (1, ⟨0, hd⟩)))
    (i₁ := Fin.natAdd n (finProdFinEquiv (2, ⟨0, hd⟩)))
    (hΦ.mono fun a ha => by
      simp only [mul_div_assoc]
      exact (ha.isPolarFunction.const_mul κ⁻¹).add_const _)
    (hs.mono fun a ha i hi => by simp_all) ⟨_, rfl⟩
    (hval.mono fun a ha => ⟨fun i hi => by rw [ha 1 i hi h1, add_neg_cancel],
      by rw [ha 2 _ ⟨_, rfl⟩ h2, ← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ hκ]⟩)
    (fun b G hb hG hGZ => by
      obtain ⟨c, hc⟩ := h₀.exists_eq_mul (b := b) (G := G) hinf h1
        (hasMarkPoles_of_simple_polarPart (by simpa [polarPart, taylorCoord] using hG))
        (fun k hk => not_not.1 fun h => hk (hb k (by rw [(hΦ₀.eq_zero_iff k).2 h, mul_zero])))
        fun x hx => by
          obtain ⟨j, rfl⟩ := (h₀.preimage_eq 1).le hx
          exact hGZ _ ⟨j, rfl⟩
      set i₂ : Fin (n + 3 * d) := Fin.natAdd n (finProdFinEquiv (2, ⟨0, hd⟩))
      have hi₂ : φ₀ (F.markPoint w₀ hw₀ i₂) = q 2 := h₀.apply_markPoint_eq_iff.2 ⟨_, rfl⟩
      have hG2 : G (F.markPoint w₀ hw₀ i₂) = c * κ := (hc _ (hi₂ ▸ h2)).trans (by rw [hi₂])
      have hP (P) (hP : ∀ i, F.markPoint w₀ hw₀ i ≠ P) :
          G P = G (F.markPoint w₀ hw₀ i₂) * (κ⁻¹ * Φ₀ P + -(κ⁻¹ * z)) := by
        have hP' : φ₀ P ≠ ∞ := fun h => by
          obtain ⟨j, rfl⟩ := (h₀.preimage_eq 0).le (h.trans hinf.symm)
          exact hP _ rfl
        refine (hc P hP').trans ?_
        rw [hG2, hΦ₀.apply_eq P hP']
        field_simp
        ring
      refine ⟨eq_mul_of_isPolarFunction hG ?_ hP, hP⟩
      simp only [mul_div_assoc]
      exact (hΦ₀.isPolarFunction.const_mul κ⁻¹).add_const _) hx
  refine ⟨s, s₀, Φ, Φ₀, hΦ, hΦ₀, fun i => ?_, fun x hx => ?_⟩
  · have h := ((key (F.collarPoint (.inl ⟨0, F.crit_pos⟩)) fun i => markCore_ne_collarPoint).1
      i).const_mul κ
    simpa only [mul_inv_cancel_left₀ hκ] using h
  · have h := ((key x hx).2.add_const (κ⁻¹ * z)).const_mul κ
    simpa only [neg_add_cancel_right, mul_inv_cancel_left₀ hκ] using h

/-- The points `∞`, `0` and `1` are different. -/
theorem StableMap.injective_standardTriple : Injective standardTriple := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [standardTriple]

/-- **Uniform convergence** on compact sets without marked points. -/
theorem StableMap.IsFibreMap.tendstoUniformlyOn (hwl : Tendsto w l (𝓝 w₀)) (hd : 0 < d)
    {φ : ∀ a, F.Carrier (w a) (hw a) → OnePoint ℂ} {φ₀ : F.Carrier w₀ hw₀ → OnePoint ℂ}
    (h₀ : IsFibreMap (F.curve w₀ hN hw₀) standardTriple φ₀)
    (hφ : ∀ᶠ a in l, IsFibreMap (F.curve (w a) hN (hw a)) standardTriple (φ a))
    {K : Set F.core} (hK : IsCompact K) (hK₀ : ∀ i, markCore F w₀ hw₀ i ∉ K) :
    TendstoUniformlyOn (fun a x => coordinate (φ a (F.ofCore (w a) (hw a) x)))
      (fun x => coordinate (φ₀ (F.ofCore w₀ hw₀ x))) l K := by
  have hne {w : Param F.crit C.nodes (n + 3 * d)} {hw : ‖w‖ < 1 / 8}
      {φ : F.Carrier w hw → OnePoint ℂ} (h : IsFibreMap (F.curve w hN hw) standardTriple φ)
      (hK : ∀ i, markCore F w hw i ∉ K) (x : F.core) (hx : x ∈ K) : φ (F.ofCore w hw x) ≠ ∞ :=
    fun h' => by
      obtain ⟨j, hj⟩ := (h.preimage_eq 0).le h'
      have hj' : markCore F w hw (Fin.natAdd n (finProdFinEquiv (0, j))) = x :=
        (F.model w hw).inl_injective hj
      exact hK _ (hj' ▸ hx)
  obtain ⟨s, s₀, Φ, Φ₀, hΦ, hΦ₀, hs, hlim⟩ :=
    h₀.exists_tendsto hwl hd StableMap.injective_standardTriple rfl hφ
  obtain ⟨ρ, hR⟩ := exists_polarPartsTendsto_simple hwl hs
  refine ((hR.tendstoUniformlyOn_core (hw₀ := hw₀) (hΦ.mono fun a ha => ha.isPolarFunction)
    hΦ₀.isPolarFunction (fun i => markCore_ne_collarPoint) (hlim (F.collarPoint
      (.inl ⟨0, F.crit_pos⟩)) fun i => markCore_ne_collarPoint) hK hK₀).congr ?_).congr_right
        fun x hx => hΦ₀.apply_eq _ (hne h₀ hK₀ x hx)
  filter_upwards [hφ, hΦ, eventually_all.2 fun i => (tendsto_markCore (hw := hw) hwl
    i).eventually_mem (hK.isClosed.isOpen_compl.mem_nhds (hK₀ i))] with a ha ha' hKa x hx
  exact ha'.apply_eq _ (hne ha hKa x hx)

end Family

end GromovWitten.FixedMaps
