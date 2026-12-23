/-
Lemmas only: a lattice curve that runs monotone in the windows of a link is in its class.
-/
import Canon.Lemmas.FloerLinks.Detection.LatticeLink.Drawing
import Canon.Lemmas.FloerLinks.Detection.NearClass.Lattice
import Canon.Lemmas.FloerLinks.Detection.NearClass.WindowParameters
import Canon.Lemmas.FloerLinks.Detection.NearClass.Windows
import Canon.Lemmas.FloerLinks.Detection.Tongue.CurveClass

/-!
# A lattice curve in the windows of a link

A lattice curve of a small mesh near a link that never goes backwards in the windows of the link,
does not stall in one, crosses each middle level at one vertex and comes near every component is in
the class of the link: each of its circles follows one component once.

## Main results

* `FloerLinks.Detection.hasCurveClass_of_windows`
-/

open scoped Manifold InnerProductSpace
open Set Grid Grid.Cubical

namespace FloerLinks.Detection

variable {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- An edge has length one. -/
theorem norm_latticePoint_sub_of_adjacent {u v : Vertex} (h : Adjacent u v) :
    ‖latticePoint v - latticePoint u‖ = 1 := by
  unfold Adjacent at h
  have e : ((v.x : ℝ) - u.x) ^ 2 + ((v.y : ℝ) - u.y) ^ 2 + ((v.z : ℝ) - u.z) ^ 2 = 1 := by
    have key : (v.x - u.x) ^ 2 + (v.y - u.y) ^ 2 + (v.z - u.z) ^ 2 = 1 := by
      rw [← Int.natAbs_sq (v.x - u.x), ← Int.natAbs_sq (v.y - u.y), ← Int.natAbs_sq (v.z - u.z)]
      norm_cast
      have e₁ : (v.x - u.x).natAbs = (u.x - v.x).natAbs := by omega
      have e₂ : (v.y - u.y).natAbs = (u.y - v.y).natAbs := by omega
      have e₃ : (v.z - u.z).natAbs = (u.z - v.z).natAbs := by omega
      rw [e₁, e₂, e₃]
      rcases (show ((u.x - v.x).natAbs = 1 ∧ (u.y - v.y).natAbs = 0 ∧ (u.z - v.z).natAbs = 0) ∨
        ((u.x - v.x).natAbs = 0 ∧ (u.y - v.y).natAbs = 1 ∧ (u.z - v.z).natAbs = 0) ∨
        ((u.x - v.x).natAbs = 0 ∧ (u.y - v.y).natAbs = 0 ∧ (u.z - v.z).natAbs = 1) by omega) with
        ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]
    exact_mod_cast key
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [latticePoint]
  linarith [e]

/-- A vertex of a curve comes back after at least three steps. -/
theorem three_le_minimalPeriod (hcv : IsCurve S next) {v : Vertex} (hv : v ∈ S) :
    3 ≤ Function.minimalPeriod next v := by
  have hmem : ∀ t : ℕ, next^[t] v ∈ S := fun t => (hcv.level_iterate hv t).1
  obtain ⟨x, -, y, -, hxy, hne⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (by simp) (f := fun t => next^[t] v)
    fun t _ => hmem t
  have hper : v ∈ Function.periodicPts next := by
    obtain ⟨a, b, hab, e⟩ : ∃ a b : ℕ, a < b ∧ next^[a] v = next^[b] v := by
      rcases lt_or_gt_of_ne hxy with h | h
      exacts [⟨x, y, h, hne⟩, ⟨y, x, h, hne.symm⟩]
    refine Function.mk_mem_periodicPts (n := b - a) (by omega) (next.injective.iterate a ?_)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le, e]
  have h0 := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hi := Function.iterate_minimalPeriod (f := next) (x := v)
  by_contra hlt
  rcases (show Function.minimalPeriod next v = 1 ∨ Function.minimalPeriod next v = 2 by omega) with
    e | e <;> rw [e] at hi
  · have hadj := hcv.adjacent v hv
    rw [show next v = v from hi] at hadj
    have := hadj.level_emod
    omega
  · exact hcv.not_back v hv hi

/-- Powers that agree at a vertex differ by whole periods. -/
theorem exists_eq_add_mul_of_zpow_eq (hcv : IsCurve S next) {v : Vertex} (hv : v ∈ S) {a b : ℤ}
    (h : (next ^ a) v = (next ^ b) v) :
    ∃ j : ℤ, b = a + j * (Function.minimalPeriod next v : ℕ) := by
  set N := Function.minimalPeriod next v
  have hN : 0 < N := by have := three_le_minimalPeriod hcv hv; omega
  have hfix : Function.IsFixedPt (⇑(next ^ (N : ℤ))) v := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have h0 : (next ^ (b - a)) v = v := by
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  have h1 : (next ^ ((b - a) % (N : ℤ))) v = v := by
    rw [← Int.emod_add_mul_ediv (b - a) N, zpow_add, zpow_mul, Equiv.Perm.mul_apply,
      (hfix.perm_zpow ((b - a) / (N : ℤ))).eq] at h0
    exact h0
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = (b - a) % N :=
    ⟨((b - a) % N).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
  rw [← hr, zpow_natCast, Equiv.Perm.coe_pow] at h1
  have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt
    (Function.IsPeriodicPt.minimalPeriod_dvd (show Function.IsPeriodicPt next r v from h1))
    (by have := Int.emod_lt_of_pos (b - a) (show (0 : ℤ) < N by omega); omega)
  refine ⟨(b - a) / N, ?_⟩
  have := Int.emod_add_mul_ediv (b - a) (N : ℤ)
  rw [← hr, hr0, Nat.cast_zero, zero_add, mul_comm] at this
  omega

/-- **A lattice curve in the windows of a link is in its class.**  The link has windows, the curve
of mesh `μ` lies within `ε` of it and comes as near to every component, and in each window it
never goes backwards, does not stall and crosses the middle level at one vertex. -/
theorem hasCurveClass_of_windows {l : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    {W : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)} {C R : ℝ} (h : L.HasWindows W C R) {ε μ : ℝ}
    (hε : 0 ≤ ε) (hμ : 0 < μ) (hsmall : 200 * C ^ 2 * (ε + μ) < R) (hcv : IsCurve S next)
    (hnear : ∀ v ∈ S, ∃ i τ, ‖μ • latticePoint v - L i τ‖ ≤ ε)
    (hfull : ∀ i, ∃ v ∈ S, ∃ τ, ‖μ • latticePoint v - L i τ‖ ≤ ε)
    (hmono : ∀ i s, ∀ v ∈ S, ‖μ • latticePoint v - L i s‖ ≤ R →
      0 ≤ ⟪latticePoint (next v) - latticePoint v, W i s⟫_ℝ)
    (hstall : ∀ i s, ∀ v ∈ S, ¬∀ t : ℤ, ‖μ • latticePoint ((next ^ t) v) - L i s‖ ≤ R ∧
      ⟪latticePoint (next ((next ^ t) v)) - latticePoint ((next ^ t) v), W i s⟫_ℝ = 0)
    (huniq : ∀ i s, ∀ u ∈ S, ∀ v ∈ S, ‖μ • latticePoint u - L i s‖ ≤ R →
      ‖μ • latticePoint v - L i s‖ ≤ R →
      ⟪μ • latticePoint u, W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ →
      ⟪L i s, W i s⟫_ℝ < ⟪μ • latticePoint (next u), W i s⟫_ℝ →
      ⟪μ • latticePoint v, W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ →
      ⟪L i s, W i s⟫_ℝ < ⟪μ • latticePoint (next v), W i s⟫_ℝ → u = v) :
    HasCurveClass S next L := by
  have hC := h.one_le
  have hR := h.pos
  have hmem : ∀ v ∈ S, ∀ t : ℤ, (next ^ t) v ∈ S := fun v hv t => by
    induction t using Int.induction_on with
    | zero => simpa using hv
    | succ t ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact (hcv.mem _).1 ih
    | pred t ih =>
      refine (hcv.mem _).2 ?_
      rwa [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
  have hshift : ∀ v (t : ℤ), (next ^ (t + 1)) v = next ((next ^ t) v) := fun v t => by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hmul : ∀ (x y w : EuclideanSpace ℝ (Fin 3)),
      ⟪μ • x - μ • y, w⟫_ℝ = μ * ⟪x - y, w⟫_ℝ := fun x y w => by
    rw [← smul_sub, real_inner_smul_left]
  -- parameters of every circle
  have hpar : ∀ v ∈ S, ∃ (i : Fin l) (θ : ℤ → ℝ),
      (∀ t, θ (t + Function.minimalPeriod next v) = θ t + 2 * Real.pi) ∧
      (∀ t, θ t ≤ θ (t + 1)) ∧
      (∀ t, ∀ τ ∈ Icc (θ t) (θ (t + 1)),
        ‖μ • latticePoint ((next ^ t) v) - L i τ‖ ≤ R / (16 * C) ∧
          ‖μ • latticePoint ((next ^ (t + 1)) v) - L i τ‖ ≤ R / (16 * C)) ∧
      ∀ s, ∃ t : ℤ, ‖μ • latticePoint ((next ^ t) v) - L i s‖ ≤ R ∧
        ⟪μ • latticePoint ((next ^ t) v), W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ ∧
        ⟪L i s, W i s⟫_ℝ < ⟪μ • latticePoint ((next ^ (t + 1)) v), W i s⟫_ℝ := by
    intro v hv
    refine h.exists_parameters (p := fun t => μ • latticePoint ((next ^ t) v)) hε hμ.le hsmall
      (by have := three_le_minimalPeriod hcv hv; omega) (fun t => ?_) (fun t => ?_)
      (fun t => hnear _ (hmem v hv t)) (fun i s t ht => ?_) (fun i s hst => ?_)
      (fun i s t t' h₁ h₂ h₃ h₄ h₅ h₆ => ?_) (fun t t' e => ?_)
    · beta_reduce
      rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow,
        Function.iterate_minimalPeriod]
    · beta_reduce
      rw [hshift, ← smul_sub, norm_smul, Real.norm_of_nonneg hμ.le,
        norm_latticePoint_sub_of_adjacent (hcv.adjacent _ (hmem v hv t)), mul_one]
    · beta_reduce
      rw [hshift, hmul]
      exact mul_nonneg hμ.le (hmono i s _ (hmem v hv t) ht)
    · refine hstall i s v hv fun t => ⟨(hst t).1, ?_⟩
      have := (hst t).2
      beta_reduce at this
      rw [hshift, hmul] at this
      exact (mul_eq_zero.1 this).resolve_left hμ.ne'
    · beta_reduce at h₄ h₆
      rw [hshift] at h₄ h₆
      exact congrArg (fun u => μ • latticePoint u)
        (huniq i s _ (hmem v hv t) _ (hmem v hv t') h₁ h₂ h₃ h₄ h₅ h₆)
    · exact exists_eq_add_mul_of_zpow_eq hcv hv
        (latticePoint_injective (smul_right_injective _ hμ.ne' e))
  choose I θ hθper hθle hθclose hθcross using hpar
  -- a circle for each component
  choose v₀ hv₀ τ₀ hτ₀ using hfull
  have hcomp : ∀ v (hv : v ∈ S) (t : ℤ) i τ,
      ‖μ • latticePoint ((next ^ t) v) - L i τ‖ ≤ ε → I v hv = i := fun v hv t i τ hi => by
    have h₁ := (hθclose v hv t (θ v hv t) ⟨le_rfl, hθle v hv t⟩).1
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (L (I v hv) (θ v hv t))
      (μ • latticePoint ((next ^ t) v)) (L i τ)
    rw [norm_sub_rev (L (I v hv) (θ v hv t)) (μ • _)] at h₂
    obtain ⟨hX2, -, hX⟩ := h.bounds hε hμ.le hsmall
    refine (h.linked (j := i) (t := τ) (lt_of_le_of_lt h₂ ?_)).1
    rw [show R / (2 * C) = R / C / 2 by ring]
    rw [show R / (16 * C) = R / C / 16 by ring] at h₁
    linarith
  have hI₀ : ∀ i, I (v₀ i) (hv₀ i) = i := fun i =>
    hcomp _ _ 0 i (τ₀ i) (by simpa using hτ₀ i)
  have hmeet : ∀ v (hv : v ∈ S) w (hw : w ∈ S), I v hv = I w hw → next.SameCycle v w := by
    intro v hv w hw e
    obtain ⟨t, h₁, h₂, h₃⟩ := hθcross v hv 0
    obtain ⟨t', h₁', h₂', h₃'⟩ := hθcross w hw 0
    rw [e] at h₁ h₂ h₃
    rw [hshift] at h₃ h₃'
    have := huniq _ 0 _ (hmem v hv t) _ (hmem w hw t') h₁ h₁' h₂ h₃ h₂' h₃'
    exact Equiv.Perm.SameCycle.trans (y := (next ^ t) v) ⟨t, rfl⟩
      (Equiv.Perm.SameCycle.symm ⟨t', this.symm⟩)
  obtain ⟨m, hm⟩ : ∃ m : Fin l → ℕ, ∀ i, m i + 1 = Function.minimalPeriod next (v₀ i) :=
    ⟨fun i => Function.minimalPeriod next (v₀ i) - 1, fun i => by
      have := three_le_minimalPeriod hcv (hv₀ i); simp only; omega⟩
  set u : (i : Fin l) → Fin (m i + 1) → Vertex := fun i r => next^[(r : ℕ)] (v₀ i) with hu
  have hS : ∀ i r, u i r ∈ S := fun i r => (hcv.level_iterate (hv₀ i) r).1
  have hinj : ∀ i, Function.Injective (u i) := fun i r r' e => Fin.ext
    (Function.iterate_injOn_Iio_minimalPeriod (by rw [mem_Iio, ← hm]; exact r.2)
      (by rw [mem_Iio, ← hm]; exact r'.2) e)
  have hsep : ∀ i j r r', u i r = u j r' → i = j := fun i j r r' e => by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (next ^ q) (v₀ i) = v₀ j := by
      refine ⟨(r : ℤ) - (r' : ℕ), ?_⟩
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow]
      simp only [hu] at e
      rw [e, ← Equiv.Perm.coe_pow, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    exact (hI₀ i).symm.trans (hcomp _ _ q j (τ₀ j) (by rw [hq]; exact hτ₀ j))
  have hnext : ∀ i r, next (u i r) = u i (r + 1) := fun i r => by
    simp only [hu]
    rw [← Function.iterate_succ_apply' next, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rcases (show (r : ℕ) + 1 < m i + 1 ∨ (r : ℕ) + 1 = m i + 1 by omega) with hr | hr
    · rw [Nat.mod_eq_of_lt hr]
    · rw [hr, Nat.mod_self, Nat.succ_eq_add_one, hr, hm, Function.iterate_minimalPeriod,
        Function.iterate_zero_apply]
  have hadj : ∀ i r, Adjacent (u i r) (u i (r + 1)) := fun i r =>
    hnext i r ▸ hcv.adjacent _ (hS i r)
  have hm2 : ∀ i, 2 ≤ m i := fun i => by
    have := three_le_minimalPeriod hcv (hv₀ i); have := hm i; omega
  refine hasCurveClass_of_nearIso hsep hinj hadj hm2 (fun v => ⟨fun hv => ?_, ?_⟩) hnext
    (Knot.NearIso.of_homothety hμ 0 ?_)
  · obtain ⟨z, hz⟩ := hmeet _ (hv₀ (I v hv)) v hv (hI₀ _)
    set i := I v hv
    have hfix : Function.IsFixedPt (⇑(next ^ ((m i + 1 : ℕ) : ℤ))) (v₀ i) := by
      rw [zpow_natCast, Equiv.Perm.coe_pow, hm]
      exact Function.iterate_minimalPeriod
    have h1 := Int.emod_nonneg z (show ((m i + 1 : ℕ) : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos z (show (0 : ℤ) < (m i + 1 : ℕ) by omega)
    refine ⟨i, ⟨(z % ((m i + 1 : ℕ) : ℤ)).toNat, by omega⟩, ?_⟩
    simp only [hu]
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg h1, ← hz]
    conv_rhs => rw [← Int.emod_add_mul_ediv z ((m i + 1 : ℕ) : ℤ), zpow_add, zpow_mul,
      Equiv.Perm.mul_apply, (hfix.perm_zpow _).eq]
  · rintro ⟨i, r, rfl⟩
    exact hS i r
  -- the polygons
  set p : Fin l → ℤ → EuclideanSpace ℝ (Fin 3) := fun i t => latticePoint ((next ^ t) (v₀ i))
  have hpper : ∀ i, Function.Periodic (p i) ((m i + 1 : ℕ) : ℤ) := fun i t => by
    simp only [p]
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow, hm,
      Function.iterate_minimalPeriod]
  have hloop : ∀ i, Diagram.polygonLoop (fun r => latticePoint (u i r)) =
      Knot.polyPath (m i + 1) (p i) := fun i => by
    rw [Knot.polygonLoop_eq_polyPath]
    congr 1
    funext t
    have e := Diagram.polygonEdgeAt_coe (m i) (t : ℝ)
    rw [Int.floor_intCast] at e
    have e' : p i ((Diagram.polygonEdgeAt (m i) (t : ℝ) : ℕ) : ℤ) =
        latticePoint (u i (Diagram.polygonEdgeAt (m i) (t : ℝ))) := by
      simp only [p, hu, zpow_natCast, Equiv.Perm.coe_pow]
    rw [← e', e, Int.emod_def, mul_comm, ← smul_eq_mul]
    convert (hpper i).sub_zsmul_eq (x := t) (t / ((m i : ℤ) + 1)) using 3
    push_cast
    rfl
  obtain ⟨ε', hε'⟩ := exists_isSmallFor S
  have hpinj := Diagram.polygonLoop_injective (LatticeLink.injOn_polygonPoint_of_isEdgeEmbedding
    (u := u) (isEdgeEmbedding_latticePoint hε') hsep hinj hS hadj hm2)
  have hnearIso := L.nearIso_of_windows (c := R / (2 * C)) (R := R / 2)
    (div_pos hR (by linarith)) (div_le_div_of_nonneg_left hR.le two_pos (by linarith))
    (fun i j s t hst => h.linked hst) (fun i => m i + 1) (fun i t => μ • p i t)
    (fun i => θ _ (hv₀ i)) (fun i => by have := hm2 i; omega)
    (fun i t => congrArg (μ • ·) (hpper i t))
    (fun i t => by rw [hm]; exact hθper _ (hv₀ i) t)
    (fun i => hθle _ (hv₀ i))
    (fun i t τ hτ => by
      have := hθclose _ (hv₀ i) t τ hτ
      rw [hI₀] at this
      rw [show R / (2 * C) / 8 = R / (16 * C) by ring]
      exact this)
    (fun i s => ⟨W i s, fun τ hτ => h.advance i s i τ (hτ.trans (by linarith)), fun t ht => by
      rw [hmul]
      simp only [p, hshift]
      exact mul_nonneg hμ.le (hmono i s _ (hmem _ (hv₀ i) t) (ht.trans (by linarith)))⟩)
    (fun i j s t e => ?_)
  · convert hnearIso using 3 with i t
    rw [hloop]
    simpa using (polyPath_homothety (m i + 1) μ 0 (p i) t).symm
  · have e₁ := fun k x => polyPath_homothety (m k + 1) μ 0 (p k) x
    simp only [zero_add] at e₁
    rw [e₁, e₁, ← hloop, ← hloop] at e
    exact hpinj i j s t (smul_right_injective _ hμ.ne' e)

end FloerLinks.Detection
