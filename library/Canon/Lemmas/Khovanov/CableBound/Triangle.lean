/-
A strand moved across a crossing, in cubes of circles given by permutations.
-/
import Canon.Lemmas.Khovanov.CableBound.Drawing

/-!
# Moving a strand across a crossing

Three crossings with the inner arcs `p`, `q`, `r` in the shape of a triangle are replaced by the
three crossings of the other side of the third Reidemeister move on the same arcs, and the rank
is kept.

## Main results

* `KhovanovB.PermCube.exists_flip`: the other side of a triangle.
-/

namespace KhovanovB

open Function Equiv PlatWord

namespace PermCube

variable {n : ℕ}

/-- The matching of two circle maps through a map that carries every point along its circle off
a set, when that map turns steps of each permutation into paths of the other. -/
theorem matches_of_retract {X : Type*} [Finite X] {A A' : Type*} {W : Set X} {σ σ' : Perm X}
    {f : X → A}
    {f' : X → A'} (hf : ∀ {x y}, f x = f y ↔ σ.SameCycle x y)
    (hf' : ∀ {x y}, f' x = f' y ↔ σ'.SameCycle x y) (ρ ρ' : X → X)
    (hρ : ∀ x, ρ x ∉ W) (hρ' : ∀ x, ρ' x ∉ W) (hid : ∀ x, x ∉ W → ρ x = x ∧ ρ' x = x)
    (hcyc : ∀ x, σ.SameCycle x (ρ x)) (hcyc' : ∀ x, σ'.SameCycle x (ρ' x))
    (hstep : ∀ x, σ'.SameCycle (ρ x) (ρ (σ x))) (hstep' : ∀ x, σ.SameCycle (ρ' x) (ρ' (σ' x))) :
    KhovanovR3.Matches (Subtype.val : {x // x ∉ W} → X) Subtype.val f f' := by
  have key : ∀ {τ τ' : Perm X} (g : X → X), (∀ x, τ'.SameCycle (g x) (g (τ x))) →
      ∀ (i : ℕ) (x : X), τ'.SameCycle (g x) (g ((τ ^ i) x)) := by
    intro τ τ' g hg i
    induction i with
    | zero => exact fun x => Perm.SameCycle.refl _ _
    | succ i ih =>
      intro x
      rw [pow_succ', Perm.mul_apply]
      exact (ih x).trans (hg _)
  refine ⟨fun x => ⟨⟨ρ x, hρ x⟩, hf.2 (hcyc x)⟩, fun x => ⟨⟨ρ' x, hρ' x⟩, hf'.2 (hcyc' x)⟩,
    fun y z => ⟨fun h => hf'.2 ?_, fun h => hf.2 ?_⟩⟩
  · have h0 : σ.SameCycle y.1 z.1 := hf.1 h
    obtain ⟨i, hi⟩ := h0.exists_nat_pow_eq
    have := key ρ hstep i y.1
    rwa [hi, (hid _ y.2).1, (hid _ z.2).1] at this
  · have h0 : σ'.SameCycle y.1 z.1 := hf'.1 h
    obtain ⟨i, hi⟩ := h0.exists_nat_pow_eq
    have := key ρ' hstep' i y.1
    rwa [hi, (hid _ y.2).2, (hid _ z.2).2] at this

variable (C : PermCube n)

/-- The cube with three crossings rewired, on the same arcs. -/
abbrev flip (a c e p q : C.Pt) : PermCube n where
  Pt := C.Pt
  decidableEqPt := C.decidableEqPt
  flow := C.flow * (swap a p * swap p c)
  mark := (swap a p * swap p c * swap q e) ∘ C.mark
  mark_injective := (Equiv.injective _).comp C.mark_injective

variable {C}

theorem quad_eq_of_pair {D : PermCube n} {κ : Fin n} {x y z w : D.Pt}
    (h : (D.fst κ = x ∧ D.snd κ = z) ∨ (D.snd κ = x ∧ D.fst κ = z)) (hy : D.flow x = y)
    (hw : D.flow z = w) : D.quad κ = s((x, y), (z, w)) := by
  subst hy hw
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

/-- **The other side of a triangle.**  The crossing `κA` has the inner arc `q` entering and `p`
leaving, `κB` has `r` and `q`, `κC` has `p` and `r`. -/
theorem exists_flip {κA κB κC : Fin n} {a b c d e f p q r : C.Pt}
    (hfix : ∀ x, (∀ d, C.mark d ≠ x) → C.flow x = x)
    (hAB : κA ≠ κB) (hAC : κA ≠ κC) (hBC : κB ≠ κC)
    (hA : C.quad κA = s((a, p), (q, b))) (hB : C.quad κB = s((c, f), (r, q)))
    (hC : C.quad κC = s((p, d), (e, r))) :
    ∃ (D : PermCube n) (g : C.Pt ≃ D.Pt) (_ : D.quad κA = Quad.map g s((p, f), (e, r)))
      (_ : D.quad κB = Quad.map g s((a, d), (r, q)))
      (_ : D.quad κC = Quad.map g s((c, p), (q, b))),
      (∀ κ, κ ≠ κA → κ ≠ κB → κ ≠ κC → D.quad κ = Quad.map g (C.quad κ)) ∧
      (∀ x, (∀ d, D.mark d ≠ x) → D.flow x = x) ∧ ∀ i k, C.rank i k = D.rank i k := by
  obtain ⟨ac, ar, qc, qr⟩ := ne_of_quad hAB hA hB
  obtain ⟨ap, ae, qp, qe⟩ := ne_of_quad hAC hA hC
  obtain ⟨cp, ce, rp, re⟩ := ne_of_quad hBC hB hC
  have aq := ne_of_quad_self hA
  have cr := ne_of_quad_self hB
  have pe := ne_of_quad_self hC
  have mA : (C.fst κA = a ∧ C.snd κA = q) ∨ (C.snd κA = a ∧ C.fst κA = q) := (quad_cases hA).imp
    (fun h => ⟨h.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.2.1⟩
  have mB : (C.fst κB = c ∧ C.snd κB = r) ∨ (C.snd κB = c ∧ C.fst κB = r) := (quad_cases hB).imp
    (fun h => ⟨h.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.2.1⟩
  have mC : (C.fst κC = p ∧ C.snd κC = e) ∨ (C.snd κC = p ∧ C.fst κC = e) := (quad_cases hC).imp
    (fun h => ⟨h.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.2.1⟩
  have fA : C.flow a = p ∧ C.flow q = b := by
    rcases quad_cases hA with h | h <;> exact ⟨h.2.1, h.2.2.2⟩
  have fB : C.flow c = f ∧ C.flow r = q := by
    rcases quad_cases hB with h | h <;> exact ⟨h.2.1, h.2.2.2⟩
  have fC : C.flow p = d ∧ C.flow e = r := by
    rcases quad_cases hC with h | h <;> exact ⟨h.2.1, h.2.2.2⟩
  set D := C.flip a c e p q with hDdef
  -- arcs off the six are as before
  have hoff : ∀ x, x ≠ a → x ≠ c → x ≠ e → x ≠ p → x ≠ q →
      (swap a p * swap p c * swap q e : Perm C.Pt) x = x ∧ D.flow x = C.flow x := by
    intro x h1 h2 h3 h4 h5
    constructor <;> simp [D, swap_apply_of_ne_of_ne, h1, h2, h3, h4, h5]
  have hmk : ∀ d, D.mark d = (swap a p * swap p c * swap q e : Perm C.Pt) (C.mark d) :=
    fun _ => rfl
  have hmkA : (D.fst κA = p ∧ D.snd κA = e) ∨ (D.snd κA = p ∧ D.fst κA = e) := by
    simp only [fst, snd] at mA ⊢
    rcases mA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;>
      constructor <;> rw [hmk] <;>
        simp [h1, h2, swap_apply_of_ne_of_ne, ac, ap, ae, aq,
          ae.symm, ce.symm, pe.symm]
  have hmkB : (D.fst κB = a ∧ D.snd κB = r) ∨ (D.snd κB = a ∧ D.fst κB = r) := by
    simp only [fst, snd] at mB ⊢
    rcases mB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;>
      constructor <;> rw [hmk] <;>
        simp [h1, h2, swap_apply_of_ne_of_ne, qc.symm, ce, qr.symm, re,
          ar.symm, rp, cr.symm]
  have hmkC : (D.fst κC = c ∧ D.snd κC = q) ∨ (D.snd κC = c ∧ D.fst κC = q) := by
    simp only [fst, snd] at mC ⊢
    rcases mC with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;>
      constructor <;> rw [hmk] <;>
        simp [h1, h2, swap_apply_of_ne_of_ne, ac.symm, cp, qp, qp.symm, aq.symm, pe, qc]
  have hD : D.flow c = p ∧ D.flow q = b ∧ D.flow a = d ∧ D.flow r = q ∧ D.flow p = f ∧
      D.flow e = r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [D, swap_apply_of_ne_of_ne, ac, ac.symm, ap, cp, aq.symm, qc, qp,
        ar.symm, cr.symm, rp, ae.symm, ce.symm, pe.symm, fA, fB, fC]
  obtain ⟨hc, hq, ha, hr, hp, he⟩ := hD
  have qA' : D.quad κA = s((p, f), (e, r)) := quad_eq_of_pair hmkA hp he
  have qB' : D.quad κB = s((a, d), (r, q)) := quad_eq_of_pair hmkB ha hr
  have qC' : D.quad κC = s((c, p), (q, b)) := quad_eq_of_pair hmkC hc hq
  -- the arcs at other crossings
  have hoth : ∀ κ, κ ≠ κA → κ ≠ κB → κ ≠ κC → ∀ w, C.mark (κ, w) ≠ a ∧ C.mark (κ, w) ≠ c ∧
      C.mark (κ, w) ≠ e ∧ C.mark (κ, w) ≠ p ∧ C.mark (κ, w) ≠ q ∧ C.mark (κ, w) ≠ r := by
    intro κ h1 h2 h3 w
    have key : ∀ {κ' : Fin n}, κ ≠ κ' → ∀ {x y : C.Pt}, (C.fst κ' = x ∧ C.snd κ' = y) ∨
        (C.snd κ' = x ∧ C.fst κ' = y) → C.mark (κ, w) ≠ x ∧ C.mark (κ, w) ≠ y := by
      intro κ' hne x y h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨fun he => hne (Prod.mk.inj (C.mark_injective he)).1,
          fun he => hne (Prod.mk.inj (C.mark_injective he)).1⟩
    exact ⟨(key h1 mA).1, (key h2 mB).1, (key h3 mC).2, (key h3 mC).1, (key h1 mA).2,
      (key h2 mB).2⟩
  have qoth : ∀ κ, κ ≠ κA → κ ≠ κB → κ ≠ κC → D.quad κ = C.quad κ := by
    intro κ h1 h2 h3
    have hm : ∀ w, D.mark (κ, w) = C.mark (κ, w) ∧ D.flow (C.mark (κ, w)) =
        C.flow (C.mark (κ, w)) := fun w => by
      obtain ⟨k1, k2, k3, k4, k5, -⟩ := hoth κ h1 h2 h3 w
      exact ⟨(hmk _).trans (hoff _ k1 k2 k3 k4 k5).1, (hoff _ k1 k2 k3 k4 k5).2⟩
    simp only [quad, fst, snd]
    rw [(hm false).1, (hm true).1, (hm false).2, (hm true).2]
  have hfixD : ∀ x, (∀ d, D.mark d ≠ x) → D.flow x = x := by
    intro x hx
    have xA : x ≠ p ∧ x ≠ e := by
      rcases hmkA with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> exact ⟨e1 ▸ (hx _).symm, e2 ▸ (hx _).symm⟩
    have xB : x ≠ a ∧ x ≠ r := by
      rcases hmkB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> exact ⟨e1 ▸ (hx _).symm, e2 ▸ (hx _).symm⟩
    have xC : x ≠ c ∧ x ≠ q := by
      rcases hmkC with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> exact ⟨e1 ▸ (hx _).symm, e2 ▸ (hx _).symm⟩
    refine (hoff x xB.1 xC.1 xA.2 xA.1 xC.2).2.trans (hfix x fun d hd => hx d ?_)
    rw [hmk, hd]
    exact (hoff x xB.1 xC.1 xA.2 xA.1 xC.2).1
  refine ⟨D, Equiv.refl _, by simpa using qA', by simpa using qB', by simpa using qC',
    fun κ h1 h2 h3 => by simpa [Quad.map, Sym2.map_id] using qoth κ h1 h2 h3, hfixD,
    fun i k => ?_⟩
  -- the steps in the two cubes
  have sC := fun s => And.intro (step_of_quad hA s) (And.intro (step_of_quad hB s)
    (step_of_quad hC s))
  have sD := fun s => And.intro (step_of_quad qA' s) (And.intro (step_of_quad qB' s)
    (step_of_quad qC' s))
  -- other arcs have the same successors, outside the triangle
  have soth : ∀ (s t : Fin n → Bool), (∀ κ, κ ≠ κA → κ ≠ κB → κ ≠ κC → t κ = s κ) →
      ∀ x, x ≠ a → x ≠ c → x ≠ e → x ≠ p → x ≠ q → x ≠ r →
        D.step t x = C.step s x ∧ C.step s x ≠ p ∧ C.step s x ≠ q ∧ C.step s x ≠ r := by
    intro s t hst x xa xc xe xp xq xr
    have hout : ∀ y, y ≠ a → y ≠ r → y ≠ e →
        C.flow y ≠ p ∧ C.flow y ≠ q ∧ C.flow y ≠ r := fun y h1 h2 h3 =>
      ⟨fun h => h1 (C.flow.injective (h.trans fA.1.symm)),
        fun h => h2 (C.flow.injective (h.trans fB.2.symm)),
        fun h => h3 (C.flow.injective (h.trans fC.2.symm))⟩
    by_cases hex : ∃ d, C.mark d = x
    · obtain ⟨⟨κ, w⟩, rfl⟩ := hex
      have h1 : κ ≠ κA := by
        rintro rfl
        rcases mA with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> cases w <;>
          first | exact xa e1 | exact xq e2
      have h2 : κ ≠ κB := by
        rintro rfl
        rcases mB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> cases w <;>
          first | exact xc e1 | exact xr e2
      have h3 : κ ≠ κC := by
        rintro rfl
        rcases mC with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> cases w <;>
          first | exact xp e1 | exact xe e2
      have hm : ∀ v, D.mark (κ, v) = C.mark (κ, v) ∧
          D.flow (C.mark (κ, v)) = C.flow (C.mark (κ, v)) := fun v => by
        obtain ⟨k1, k2, k3, k4, k5, -⟩ := hoth κ h1 h2 h3 v
        exact ⟨(hmk _).trans (hoff _ k1 k2 k3 k4 k5).1, (hoff _ k1 k2 k3 k4 k5).2⟩
      obtain ⟨k1, -, k3, -, -, k6⟩ := hoth κ h1 h2 h3 (w ^^ s κ)
      refine ⟨?_, C.step_mark s κ w ▸ hout _ k1 k6 k3⟩
      rw [C.step_mark, ← (hm w).1]
      exact (D.step_mark t κ w).trans (by rw [(hm _).1, hst κ h1 h2 h3, (hm _).2])
    · have hx' : ∀ d, C.mark d ≠ x := fun d hd => hex ⟨d, hd⟩
      have hxD : ∀ d, D.mark d ≠ x := fun d hd => by
        refine hx' d ((swap a p * swap p c * swap q e : Perm C.Pt).injective ?_)
        rw [(hoff x xa xc xe xp xq).1, ← hd]
        rfl
      refine ⟨?_, C.step_of_forall_ne s hx' ▸ hout x xa xr xe⟩
      exact (D.step_of_forall_ne t hxD).trans ((hoff x xa xc xe xp xq).2.trans
        (C.step_of_forall_ne s hx').symm)
  have hW : ∀ {x : C.Pt}, x ∈ ({p, q, r} : Set C.Pt) ↔ x = p ∨ x = q ∨ x = r := by
    intro x; simp
  -- membership of the marks in the small circle
  have hpq1 : (C.fst κA ∈ ({p, q, r} : Set C.Pt) ∧ C.snd κA ∉ ({p, q, r} : Set C.Pt)) ∨
      (C.snd κA ∈ ({p, q, r} : Set C.Pt) ∧ C.fst κA ∉ ({p, q, r} : Set C.Pt)) := by
    rcases mA with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, ap, aq, ar]
  have hpq2 : (C.fst κB ∈ ({p, q, r} : Set C.Pt) ∧ C.snd κB ∉ ({p, q, r} : Set C.Pt)) ∨
      (C.snd κB ∈ ({p, q, r} : Set C.Pt) ∧ C.fst κB ∉ ({p, q, r} : Set C.Pt)) := by
    rcases mB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, cp, cr, qc.symm]
  have hpq3 : (C.fst κC ∈ ({p, q, r} : Set C.Pt) ∧ C.snd κC ∉ ({p, q, r} : Set C.Pt)) ∨
      (C.snd κC ∈ ({p, q, r} : Set C.Pt) ∧ C.fst κC ∉ ({p, q, r} : Set C.Pt)) := by
    rcases mC with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, pe.symm, qe.symm, re.symm]
  have hpq1' : (D.fst κA ∈ ({p, q, r} : Set C.Pt) ∧ D.snd κA ∉ ({p, q, r} : Set C.Pt)) ∨
      (D.snd κA ∈ ({p, q, r} : Set C.Pt) ∧ D.fst κA ∉ ({p, q, r} : Set C.Pt)) := by
    rcases hmkA with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, pe.symm, qe.symm, re.symm]
  have hpq2' : (D.fst κB ∈ ({p, q, r} : Set C.Pt) ∧ D.snd κB ∉ ({p, q, r} : Set C.Pt)) ∨
      (D.snd κB ∈ ({p, q, r} : Set C.Pt) ∧ D.fst κB ∉ ({p, q, r} : Set C.Pt)) := by
    rcases hmkB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, ap, aq, ar]
  have hpq3' : (D.fst κC ∈ ({p, q, r} : Set C.Pt) ∧ D.snd κC ∉ ({p, q, r} : Set C.Pt)) ∨
      (D.snd κC ∈ ({p, q, r} : Set C.Pt) ∧ D.fst κC ∉ ({p, q, r} : Set C.Pt)) := by
    rcases hmkC with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, cp, cr, qc.symm]
  have small : ∀ (E : PermCube n) (s : Fin n → Bool) (x₁ x₂ x₃ : E.Pt), E.step s x₁ = x₂ →
      E.step s x₂ = x₃ → E.step s x₃ = x₁ → ∀ w ∈ ({x₁, x₂, x₃} : Set E.Pt), ∀ y,
        E.circ s w = E.circ s y ↔ y ∈ ({x₁, x₂, x₃} : Set E.Pt) := by
    intro E s x₁ x₂ x₃ h1 h2 h3
    have c12 : (E.step s).SameCycle x₁ x₂ := ⟨1, by simpa using h1⟩
    have c23 : (E.step s).SameCycle x₂ x₃ := ⟨1, by simpa using h2⟩
    have all : ∀ x ∈ ({x₁, x₂, x₃} : Set E.Pt), (E.step s).SameCycle x₁ x := by
      rintro x (rfl | rfl | rfl)
      exacts [Perm.SameCycle.refl _ _, c12, c12.trans c23]
    refine Erasing.small_of_cycle (fun x hx => ?_) fun x hx y hy =>
      (all x hx).symm.trans (all y hy)
    rcases hx with rfl | rfl | rfl <;> simp [h1, h2, h3]
  refine rank_eq_of_isTrianglePair (W := ({p, q, r} : Set C.Pt)) (W' := ({p, q, r} : Set D.Pt))
    (Y := {x : C.Pt // x ∉ ({p, q, r} : Set C.Pt)}) (φ := Subtype.val) (φ' := Subtype.val)
    (k₁ := κA) (k₂ := κB) (k₃ := κC) (b₃ := true)
    ⟨⟨C.circ_surjective, hAB, hAC, hBC, ⟨p, Or.inl rfl⟩, ?_, hpq1, hpq2, hpq3,
        fun κ h1 h2 h3 => ?_, fun _ _ h => C.mergeOrSplit h⟩,
      ⟨D.circ_surjective, hAB, hAC, hBC, ⟨p, Or.inl rfl⟩, ?_, hpq1', hpq2', hpq3',
        fun κ h1 h2 h3 => ?_, fun _ _ h => D.mergeOrSplit h⟩,
      fun y => y.2, fun y => y.2, fun x hx => ⟨⟨x, hx⟩, rfl⟩, fun x hx => ⟨⟨x, hx⟩, rfl⟩,
      fun s s1 s2 s3 => ?_, fun s s3 => ?_⟩ i k
  · intro s s1 s2 s3
    obtain ⟨⟨-, u2⟩, ⟨-, v2⟩, ⟨w1, -⟩⟩ := sC s
    rw [show ({p, q, r} : Set C.Pt) = {p, r, q} by rw [Set.pair_comm q r]]
    exact small C s p r q (by simp [w1, s3]) (by simp [v2, s2]) (by simp [u2, s1])
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hoth κ h1 h2 h3 false
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hoth κ h1 h2 h3 true
    simp [k4, k5, k6, l4, l5, l6]
  · intro s s1 s2 s3
    obtain ⟨⟨u1, -⟩, ⟨-, v2⟩, ⟨-, w2⟩⟩ := sD s
    rw [show ({p, q, r} : Set D.Pt) = {p, r, q} by rw [Set.pair_comm q r]]
    exact small D s p r q (by simp [u1, s1]) (by simp [v2, s2]) (by simp [w2, s3])
  · have e : ∀ w, D.mark (κ, w) = C.mark (κ, w) := fun w => by
      obtain ⟨k1, k2, k3, k4, k5, -⟩ := hoth κ h1 h2 h3 w
      exact (hmk _).trans (hoff _ k1 k2 k3 k4 k5).1
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hoth κ h1 h2 h3 false
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hoth κ h1 h2 h3 true
    simp [fst, snd, e, k4, k5, k6, l4, l5, l6]
  -- both remaining goals compare the two cubes state by state
  all_goals
    have inj : ∀ {x y u v : C.Pt}, C.flow x = u → C.flow y = v → x ≠ y → u ≠ v :=
      fun hx hy hne he => hne (C.flow.injective (hx.trans (he.trans hy.symm)))
    have hb : b ≠ p ∧ b ≠ q ∧ b ≠ r :=
      ⟨inj fA.2 fA.1 aq.symm, inj fA.2 fB.2 qr, inj fA.2 fC.2 qe⟩
    have hd : d ≠ p ∧ d ≠ q ∧ d ≠ r :=
      ⟨inj fC.1 fA.1 ap.symm, inj fC.1 fB.2 rp.symm, inj fC.1 fC.2 pe⟩
    have hf : f ≠ p ∧ f ≠ q ∧ f ≠ r :=
      ⟨inj fB.1 fA.1 ac.symm, inj fB.1 fB.2 cr, inj fB.1 fC.2 ce⟩
    -- the matching, given the exits from the small circle on both sides
    have build : ∀ (s t : Fin n → Bool) (P Q R P' Q' R' : C.Pt),
        (∀ κ, κ ≠ κA → κ ≠ κB → κ ≠ κC → t κ = s κ) →
        (∀ y ∈ [P, Q, R, P', Q', R'], y = b ∨ y = d ∨ y = f) →
        ((C.step s).SameCycle p P ∧ (C.step s).SameCycle q Q ∧ (C.step s).SameCycle r R) →
        ((D.step t).SameCycle p P' ∧ (D.step t).SameCycle q Q' ∧ (D.step t).SameCycle r R') →
        (∀ x ∈ [a, c, e, p, q, r],
          let ρ := fun x => if x = p then P else if x = q then Q else if x = r then R else x
          (D.step t).SameCycle (ρ x) (ρ (C.step s x))) →
        (∀ x ∈ [a, c, e, p, q, r],
          let ρ := fun x => if x = p then P' else if x = q then Q' else if x = r then R' else x
          (C.step s).SameCycle (ρ x) (ρ (D.step t x))) →
        KhovanovR3.Matches (Subtype.val : {x : C.Pt // x ∉ ({p, q, r} : Set C.Pt)} → C.Pt)
          Subtype.val (C.circ s) (D.circ t) := by
      intro s t P Q R P' Q' R' hst hout hC' hD' hs hs'
      have hnot : ∀ y ∈ [P, Q, R, P', Q', R'], y ∉ ({p, q, r} : Set C.Pt) := by
        intro y hy
        rcases hout y hy with rfl | rfl | rfl <;> simp [hb, hd, hf]
      refine matches_of_retract (C.circ_eq_iff) (D.circ_eq_iff)
        (fun x => if x = p then P else if x = q then Q else if x = r then R else x)
        (fun x => if x = p then P' else if x = q then Q' else if x = r then R' else x)
        (fun x => ?_) (fun x => ?_) (fun x hx => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
        (fun x => ?_)
      · split_ifs
        · exact hnot P (by simp)
        · exact hnot Q (by simp)
        · exact hnot R (by simp)
        · simp [*]
      · split_ifs
        · exact hnot P' (by simp)
        · exact hnot Q' (by simp)
        · exact hnot R' (by simp)
        · simp [*]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
        simp [hx.1, hx.2.1, hx.2.2]
      · split_ifs with h1 h2 h3
        · exact h1 ▸ hC'.1
        · exact h2 ▸ hC'.2.1
        · exact h3 ▸ hC'.2.2
        · exact Perm.SameCycle.refl _ _
      · split_ifs with h1 h2 h3
        · exact h1 ▸ hD'.1
        · exact h2 ▸ hD'.2.1
        · exact h3 ▸ hD'.2.2
        · exact Perm.SameCycle.refl _ _
      · by_cases hx : x ∈ [a, c, e, p, q, r]
        · exact hs x hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
          obtain ⟨xa, xc, xe, xp, xq, xr⟩ := hx
          obtain ⟨hstep, o1, o2, o3⟩ := soth s t hst x xa xc xe xp xq xr
          simp only [xp, xq, xr, o1, o2, o3, if_false]
          exact ⟨1, by rw [zpow_one]; exact hstep⟩
      · by_cases hx : x ∈ [a, c, e, p, q, r]
        · exact hs' x hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
          obtain ⟨xa, xc, xe, xp, xq, xr⟩ := hx
          obtain ⟨hstep, o1, o2, o3⟩ := soth s t hst x xa xc xe xp xq xr
          simp only [hstep, xp, xq, xr, o1, o2, o3, if_false]
          exact ⟨1, by rw [zpow_one]⟩
    have path : ∀ {E : Perm C.Pt} {x y : C.Pt} (i : ℕ), E^[i] x = y → E.SameCycle x y := by
      intro E x y i h
      exact ⟨i, by rw [zpow_natCast, Perm.coe_pow]; exact h⟩
  · obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨w1, w2⟩⟩ := sC s
    obtain ⟨⟨u1', u2'⟩, ⟨v1', v2'⟩, ⟨w1', w2'⟩⟩ := sD s
    simp only [s1, s2, s3, Bool.false_eq_true, if_true, if_false] at u1 u2 v1 v2 w1 w2
    simp only [s1, s2, s3, Bool.false_eq_true, if_true, if_false] at u1' u2' v1' v2' w1' w2'
    refine build s s f b f f f d (fun _ _ _ _ => rfl) (by simp) ?_ ?_ ?_ ?_
    all_goals
      try simp [u1, u2, v1, v2, w1, w2, u1', u2', v1', v2', w1', w2', hb, hd, hf, ap, aq, ar,
        qp, cp, cr, qc.symm, qe.symm, pe.symm, re.symm, rp, qr.symm]
      repeat' apply And.intro
    all_goals
      first
        | exact Perm.SameCycle.refl _ _
        | (refine path 1 ?_; simp only [iterate_succ_apply, iterate_zero_apply, u1, u2, v1,
            v2, w1, w2, u1', u2', v1', v2', w1', w2']; done)
        | (refine path 2 ?_; simp only [iterate_succ_apply, iterate_zero_apply, u1, u2, v1,
            v2, w1, u1', u2', v1', v2', w2']; done)
        | (refine path 3 ?_; simp only [iterate_succ_apply, iterate_zero_apply, u1,
            v2, w1, u1', v1', w2'])
  · obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨w1, w2⟩⟩ := sC s
    obtain ⟨⟨u1', u2'⟩, ⟨v1', v2'⟩, ⟨w1', w2'⟩⟩ := sD (s ∘ Equiv.swap κA κB)
    have t1 : (s ∘ Equiv.swap κA κB) κA = s κB := by simp
    have t2 : (s ∘ Equiv.swap κA κB) κB = s κA := by simp
    have t3 : (s ∘ Equiv.swap κA κB) κC = s κC := by
      simp [swap_apply_of_ne_of_ne hAC.symm hBC.symm]
    have s3' : s κC = false := by simpa using s3
    have ht : ∀ κ, κ ≠ κA → κ ≠ κB → κ ≠ κC → (s ∘ Equiv.swap κA κB) κ = s κ := by
      intro κ h1 h2 _
      simp [swap_apply_of_ne_of_ne h1 h2]
    refine build s _ d (if s κA then d else b) (if s κB then f else if s κA then d else b)
      (if s κB then if s κA then d else b else f) b (if s κA then d else b) ht ?_ ?_ ?_ ?_ ?_
    all_goals
      rw [t1] at u1' u2'
      rw [t2] at v1' v2'
      rw [t3] at w1' w2'
      cases hsA : s κA <;> cases hsB : s κB
    all_goals
      simp only [hsA, hsB, s3', Bool.false_eq_true, if_true, if_false] at u1 u2 v1 v2 w1 w2
      simp only [hsA, hsB, s3', Bool.false_eq_true, if_true, if_false] at u1' u2' v1' v2' w1' w2'
      try simp [u1, u2, v1, v2, w1, w2, u1', u2', v1', v2', w1', w2', hb, hd, hf, ap, aq, ar,
        qp, cp, cr, qc.symm, qe.symm, pe.symm, re.symm, rp, qr.symm]
      repeat' apply And.intro
    all_goals
      first
        | exact Perm.SameCycle.refl _ _
        | (refine path 1 ?_; simp only [iterate_succ_apply, iterate_zero_apply, u1, u2, v1,
            v2, w1, w2, u1', u2', v1', v2', w1', w2']; done)
        | (refine path 2 ?_; simp only [iterate_succ_apply, iterate_zero_apply, u1, u2, v1,
            v2, w1, w2, u1', u2', v1', v2', w1', w2']; done)
        | (refine path 3 ?_; simp only [iterate_succ_apply, iterate_zero_apply, u2, v1,
            v2, w1, w2, u1', u2', v2', w1', w2']; done)
        | (refine path 4 ?_; simp only [iterate_succ_apply, iterate_zero_apply, u2,
            v2, w1, w2, u1', v2', w1', w2'])

end PermCube

end KhovanovB
