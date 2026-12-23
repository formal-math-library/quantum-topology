/-
Relations between the Jones projections of a string algebra.
-/
import Canon.Lemmas.Links2.Paragroup.StringTrace
import Canon.Published2.TemperleyLieb.Relations

/-!
# Relations between the Jones projections of a string algebra

* `Published2.Paragroup.StringGraph.commute_jonesProj`: a Jones projection commutes with the strings
  that end before its two steps.
* `Published2.Paragroup.StringGraph.jonesProj_succ_mul_mul`,
  `Published2.Paragroup.StringGraph.jonesProj_mul_succ_mul`: the relations of neighbouring Jones
  projections.
-/

open Matrix

namespace Published2.Paragroup.StringGraph

variable {V : Type} (Γ : StringGraph V)

theorem cup_detour {n : ℕ} {v : V} (q p : Γ.Path n v) (e : EdgeTo Γ.graph v) :
    Γ.cup n v (q.detour e) p =
      if q = p then ((√(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) else 0 := by
  simp only [cup, of_apply, Path.detour_inj]
  split_ifs with h <;> simp [h]

theorem cup_of_ne {n : ℕ} {v : V} {e : EdgeTo Γ.graph v} {f : EdgeTo Γ.graph e.source}
    (h : f ≠ e.rev) (q : Γ.Path n f.source) (p : Γ.Path n v) :
    Γ.cup n v (.snoc e (.snoc f q)) p = 0 := by
  refine Finset.sum_eq_zero fun a _ => if_neg fun h1 => ?_
  obtain ⟨rfl, h2⟩ := Path.snoc.inj h1
  exact h (Path.snoc.inj (eq_of_heq h2)).1

/-- Detours at the end of a path do not change what happens before. -/
theorem incl_incl_mul_cup {n : ℕ} (x : Γ.Level n) (v : V) :
    Γ.incl (n + 1) (Γ.incl n x) v * Γ.cup n v = Γ.cup n v * x v := by
  ext y p
  rw [mul_apply, mul_apply, Finset.sum_congr rfl fun z _ => mul_comm (Γ.incl _ _ _ y z) _,
    Γ.sum_cup_mul p]
  cases y with | snoc a y =>
  cases y with | snoc b q =>
  rw [Finset.sum_eq_single a (fun e _ he => by
    rw [Path.detour, incl_apply_of_ne _ he.symm, mul_zero]) fun h => absurd (Finset.mem_univ _) h,
    Path.detour, incl_apply]
  by_cases hb : b = a.rev
  · subst hb
    rw [incl_apply]
    refine Eq.symm ((Finset.sum_congr rfl fun q' _ =>
      congrArg (· * x v q' p) (Γ.cup_detour q q' a)).trans ?_)
    simp
  · rw [incl_apply_of_ne _ hb, mul_zero]
    exact (Finset.sum_eq_zero fun q' _ => by rw [cup_of_ne _ hb, zero_mul]).symm

/-- A Jones projection commutes with the strings that end before its two steps. -/
theorem commute_jonesProj {n : ℕ} (x : Γ.Level n) :
    Commute (Γ.incl (n + 1) (Γ.incl n x)) (Γ.jonesProj n) := by
  have h (x : Γ.Level n) (v : V) : (Γ.cup n v)ᴴ * Γ.incl (n + 1) (Γ.incl n x) v =
      x v * (Γ.cup n v)ᴴ := by
    have h1 := congrArg conjTranspose (Γ.incl_incl_mul_cup (star x) v)
    rw [conjTranspose_mul, conjTranspose_mul, map_star, map_star, Pi.star_apply, Pi.star_apply,
      star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at h1
    exact h1
  ext v : 1
  rw [Pi.mul_apply, Pi.mul_apply, jonesProj_eq, ← Matrix.mul_assoc, incl_incl_mul_cup,
    Matrix.mul_assoc, Matrix.mul_assoc, h]

theorem cup_snoc_rev {n : ℕ} {v : V} (e a : EdgeTo Γ.graph v) (p : Γ.Path n a.source)
    (r : Γ.Path n e.source) : Γ.cup n e.source (.snoc e.rev (.snoc a p)) r =
      if (⟨a, p⟩ : Σ a : EdgeTo Γ.graph v, Γ.Path n a.source) = ⟨e, r⟩ then
        ((√(Γ.weight v) / √(Γ.eigenvalue * Γ.weight e.source) : ℝ) : ℂ) else 0 := by
  by_cases h : a = e
  · subst h
    refine (Γ.cup_detour p r a.rev).trans ?_
    simp
  · rw [if_neg fun h1 => h (congrArg Sigma.fst h1)]
    exact Γ.cup_of_ne (e := e.rev) (f := a) h p r

/-- The first relation of two neighbouring Jones projections. -/
theorem jonesProj_succ_mul_mul (n : ℕ) :
    Γ.jonesProj (n + 1) * Γ.incl (n + 2) (Γ.jonesProj n) * Γ.jonesProj (n + 1) =
      ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ • Γ.jonesProj (n + 1) := by
  have key (v : V) : (Γ.cup (n + 1) v)ᴴ * (Γ.incl (n + 2) (Γ.jonesProj n) v * Γ.cup (n + 1) v) =
      ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ • 1 := by
    ext p q
    rw [conjTranspose_cup_mul]
    cases p with | snoc a p =>
    cases q with | snoc b q =>
    have h1 (e : EdgeTo Γ.graph v) (r : Γ.Path n e.source) :
        ((√(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) *
          (((√(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) *
            (Γ.cup n e.source (.snoc e.rev (.snoc a p)) r *
              star (Γ.cup n e.source (.snoc e.rev (.snoc b q)) r))) =
          if (⟨a, p⟩ : Σ a : EdgeTo Γ.graph v, Γ.Path n a.source) = ⟨e, r⟩ then
            if (⟨b, q⟩ : Σ a : EdgeTo Γ.graph v, Γ.Path n a.source) = ⟨e, r⟩ then
              ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ else 0 else 0 := by
      rw [star_cup, cup_snoc_rev, cup_snoc_rev]
      split_ifs
      · have h2 := Γ.weight_div e.rev
        have hv := (Γ.weight_pos v).ne'
        have he := (Γ.weight_pos e.source).ne'
        have hb := Γ.eigenvalue_pos.ne'
        rw [← mul_assoc, Γ.weight_div e]
        refine (congrArg _ h2).trans ?_
        rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
        congr 1
        field_simp
      all_goals simp
    have h2 (e : EdgeTo Γ.graph v) : ∑ f : EdgeTo Γ.graph v,
        ((√(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) *
          (((√(Γ.weight f.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) *
            Γ.incl (n + 2) (Γ.jonesProj n) v (Path.detour (.snoc a p) e)
              (Path.detour (.snoc b q) f)) =
        ∑ r : Γ.Path n e.source,
          if (⟨a, p⟩ : Σ a : EdgeTo Γ.graph v, Γ.Path n a.source) = ⟨e, r⟩ then
            if (⟨b, q⟩ : Σ a : EdgeTo Γ.graph v, Γ.Path n a.source) = ⟨e, r⟩ then
              ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ else 0 else 0 := by
      rw [Finset.sum_eq_single e (fun f _ hf => by
        rw [Path.detour, Path.detour, incl_apply_of_ne _ hf.symm, mul_zero, mul_zero])
        fun h => absurd (Finset.mem_univ _) h, Path.detour, Path.detour, incl_apply, jonesProj_eq,
        mul_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => h1 e r
    rw [Finset.sum_congr rfl fun e _ => h2 e]
    refine (Fintype.sum_sigma fun s : Σ e : EdgeTo Γ.graph v, Γ.Path n e.source =>
      if (⟨a, p⟩ : Σ a : EdgeTo Γ.graph v, Γ.Path n a.source) = s then
        if (⟨b, q⟩ : Σ a : EdgeTo Γ.graph v, Γ.Path n a.source) = s then
          ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ else 0 else 0).symm.trans ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Matrix.smul_apply, one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    exact eq_comm.trans ((Γ.pathSuccEquiv n v).apply_eq_iff_eq
      (x := .snoc a p) (y := .snoc b q))
  ext v : 1
  rw [Pi.mul_apply, Pi.mul_apply, Pi.smul_apply, jonesProj_eq _ (n + 1)]
  calc _ = Γ.cup (n + 1) v * ((Γ.cup (n + 1) v)ᴴ * (Γ.incl (n + 2) (Γ.jonesProj n) v *
        Γ.cup (n + 1) v)) * (Γ.cup (n + 1) v)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [key, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The second relation of two neighbouring Jones projections. -/
theorem jonesProj_mul_succ_mul (n : ℕ) :
    Γ.incl (n + 2) (Γ.jonesProj n) * Γ.jonesProj (n + 1) * Γ.incl (n + 2) (Γ.jonesProj n) =
      ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ • Γ.incl (n + 2) (Γ.jonesProj n) := by
  let p := Γ.incl (n + 2) (Γ.jonesProj n)
  let q := Γ.jonesProj (n + 1)
  let t := ((Γ.eigenvalue : ℂ) ^ 2)⁻¹
  have hp : p * p = p := by rw [← map_mul, jonesProj_mul_self]
  have hq : q * p * q = t • q := Γ.jonesProj_succ_mul_mul n
  have ht : t ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 Γ.eigenvalue_pos.ne'))
  let x := p - t⁻¹ • (p * q * p)
  have hsp : star p = p := by rw [← map_star, star_jonesProj]
  have hsq : star q = q := Γ.star_jonesProj (n + 1)
  have hst : star t = t := by simp [t]
  have h1 : p * q * p * (p * q * p) = t • (p * q * p) := by
    calc _ = p * (q * (p * p) * q) * p := by simp only [mul_assoc]
      _ = _ := by rw [hp, hq, mul_smul_comm, smul_mul_assoc]
  have hx : star x * x = x := by
    have h2 : star x = x := by
      simp only [x, star_sub, star_smul, star_mul, hsp, hsq, star_inv₀, hst, mul_assoc]
    have h3 : p * (p * q * p) = p * q * p := by rw [← mul_assoc, ← mul_assoc, hp]
    have h4 : p * q * p * p = p * q * p := by rw [mul_assoc, hp]
    rw [h2]
    simp only [x, sub_mul, mul_sub, hp, mul_smul_comm, smul_mul_assoc, h3, h4, h1, smul_smul]
    rw [inv_mul_cancel₀ ht, one_smul, sub_self, smul_zero, sub_zero]
  have htr : Γ.levelTrace (n + 3) x = 0 := by
    have h2 : Γ.levelTrace (n + 3) (p * q * p) = t * Γ.levelTrace (n + 3) p := by
      rw [Γ.levelTrace_mul_comm, ← mul_assoc, hp, Γ.levelTrace_incl_mul_jonesProj,
        Γ.levelTrace_incl, div_eq_inv_mul]
    rw [map_sub, map_smul, h2, smul_eq_mul, inv_mul_cancel_left₀ ht, sub_self]
  have h0 : x = 0 := by
    obtain ⟨r, h1, -, h2⟩ := Γ.levelTrace_star_mul_self x
    rw [hx, htr] at h1
    exact h2 (Complex.ofReal_eq_zero.1 h1.symm)
  calc p * q * p = t • t⁻¹ • (p * q * p) := by rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    _ = t • p := congrArg (t • ·) (sub_eq_zero.1 h0).symm

theorem inclOfLE_inclOfLE {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (x : Γ.Level l) :
    Γ.inclOfLE hmn (Γ.inclOfLE hlm x) = Γ.inclOfLE (hlm.trans hmn) x :=
  DirectedSystem.map_map (f := fun _ _ h => Γ.inclOfLE h) hlm hmn x

/-- A Jones projection, as an element of a later level, commutes with the strings that end before
its two steps. -/
theorem commute_inclOfLE_jonesProj {m i n : ℕ} (hm : m ≤ i) (hi : i + 2 ≤ n) (hn : m ≤ n)
    (x : Γ.Level m) : Commute (Γ.inclOfLE hn x) (Γ.inclOfLE hi (Γ.jonesProj i)) := by
  have h := (Γ.commute_jonesProj (Γ.inclOfLE hm x)).map (Γ.inclOfLE hi)
  rwa [← StarAlgHom.comp_apply (Γ.incl i), ← inclOfLE_succ,
    ← StarAlgHom.comp_apply (Γ.incl (i + 1)), ← inclOfLE_succ, inclOfLE_inclOfLE] at h

theorem inclOfLE_jonesProj_mul_mul {i n : ℕ} (h : i + 3 ≤ n) (hi : i + 2 ≤ n) :
    Γ.inclOfLE hi (Γ.jonesProj i) * Γ.inclOfLE h (Γ.jonesProj (i + 1)) *
        Γ.inclOfLE hi (Γ.jonesProj i) =
      ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ • Γ.inclOfLE hi (Γ.jonesProj i) ∧
    Γ.inclOfLE h (Γ.jonesProj (i + 1)) * Γ.inclOfLE hi (Γ.jonesProj i) *
        Γ.inclOfLE h (Γ.jonesProj (i + 1)) =
      ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ • Γ.inclOfLE h (Γ.jonesProj (i + 1)) := by
  have h1 : Γ.inclOfLE hi (Γ.jonesProj i) = Γ.inclOfLE h (Γ.incl (i + 2) (Γ.jonesProj i)) := by
    have h2 := Γ.inclOfLE_succ (le_refl (i + 2))
    rw [inclOfLE_self] at h2
    exact (Γ.inclOfLE_inclOfLE (Nat.le_succ _) h _).symm.trans
      (congrArg _ (DFunLike.congr_fun h2 (Γ.jonesProj i)))
  rw [h1, ← map_mul, ← map_mul, ← map_mul, ← map_mul, jonesProj_mul_succ_mul,
    jonesProj_succ_mul_mul, map_smul, map_smul]
  exact ⟨rfl, rfl⟩

/-- The eigenvalue times the Jones projections satisfy the Temperley–Lieb relations with the
eigenvalue as loop value. -/
theorem relations_jonesProj (N : ℕ) :
    TemperleyLieb.Relations (Γ.eigenvalue : ℂ) fun i : Fin N =>
      (Γ.eigenvalue : ℂ) • Γ.inclOfLE (Nat.add_le_add_right i.2 1) (Γ.jonesProj i) := by
  have h0 : (Γ.eigenvalue : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Γ.eigenvalue_pos.ne'
  have h1 {x y : Γ.Level (N + 1)} (h : x * y * x = ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ • x) :
      (Γ.eigenvalue : ℂ) • x * (Γ.eigenvalue : ℂ) • y * (Γ.eigenvalue : ℂ) • x =
        (Γ.eigenvalue : ℂ) • x := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h, smul_smul]
    congr 1
    field_simp
  refine ⟨fun i => ?_, fun i j hij => h1 ?_, fun i j hij => ?_⟩
  · rw [smul_mul_smul_comm, ← map_mul, jonesProj_mul_self, smul_smul]
  · obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    obtain rfl | rfl := hij
    · exact (Γ.inclOfLE_jonesProj_mul_mul (Nat.add_le_add_right hj 1) _).1
    · exact (Γ.inclOfLE_jonesProj_mul_mul (Nat.add_le_add_right hi 1) _).2
  · have h2 := Γ.commute_inclOfLE_jonesProj (m := i + 2) hij (Nat.add_le_add_right j.2 1)
      (Nat.add_le_add_right i.2 1) (Γ.jonesProj i)
    exact (h2.smul_left _).smul_right _

end Published2.Paragroup.StringGraph
