/-
Cocycles of a space cut along a closed subset, read on loops by windings.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FundamentalGroup.TwicePuncturedCocycle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Cocycles of a cut space

A map to the circle on a space less a closed subset `D`, with a real lift on the two sides of `D`
in a neighbourhood, gives a cocycle with any values `g` on a turn of the map and `t` on a passage
through `D`. Two closed pieces with maps to the circle that are `1` on their intersection give a
cocycle with any values `g`, `g'` on the turns in the pieces. On a loop that is null-homotopic
the values of its segments multiply to `1`, so the product of the syllables is trivial in every
group.

## Main results

* `VanKampen.exists_isCocycleOn_cut`: cutting along a two-sided subset.
* `VanKampen.exists_isCocycleOn_pieces`, `VanKampen.exists_isCocycleOn_pieces_prod`: two pieces,
  with maps to the circle or to the torus.
* `VanKampen.IsCocycleOn.prod_segments`, `VanKampen.IsCocycleOn.segment_of_factor`: loops.
-/

open Set Function Topology unitInterval
open scoped Real

namespace VanKampen

variable {X H : Type*} [TopologicalSpace X] [Group H]

/-- The values on consecutive segments of a curve multiply to the value on the whole. -/
theorem IsCocycleOn.prod_segments {Φ : ∀ a b : X, Path a b → H} (hΦ : IsCocycleOn univ Φ)
    (e : C(ℝ, X)) (ν : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map fun i =>
        Φ _ _ ((Path.segment (ν i) (ν (i + 1))).map e.continuous)).prod =
      Φ _ _ ((Path.segment (ν 0) (ν n)).map e.continuous) := by
  induction n with
  | zero =>
    rw [List.range_zero, List.map_nil, List.prod_nil,
      hΦ.of_forall_eq_const (mem_univ (e (ν 0))) _ fun t => by simp]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, ← hΦ.map_trans e fun _ => mem_univ _]
    exact hΦ.map_eq e (fun _ => mem_univ _) _ _

/-- A loop through a simply connected space has the value `1`. -/
theorem IsCocycleOn.segment_of_factor {Φ : ∀ a b : X, Path a b → H} (hΦ : IsCocycleOn univ Φ)
    {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z] (g : C(ℝ, Z)) (k : C(Z, X))
    {u v : ℝ} (huv : g u = g v) :
    Φ _ _ ((Path.segment u v).map (k.comp g).continuous) = 1 := by
  let p : Path (g u) (g u) := ((Path.segment u v).map g.continuous).cast rfl huv
  have h := hΦ.map_eq k (fun _ => mem_univ _) p (Path.refl _)
  rw [show (Path.refl (g u)).map k.continuous = Path.refl (k (g u)) from Path.ext rfl,
    hΦ.refl (mem_univ _)] at h
  rw [← h]
  exact congr_of_forall_eq Φ _ _ fun t => rfl

/-- The turns of a real lift of a map to the circle. -/
private theorem exists_turns {s : Set X} {W : X → Circle} (hW : ContinuousOn W s) (g : H) :
    ∃ Φ : ∀ a b : X, Path a b → H, IsCocycleOn s Φ ∧
      ∀ {a b : X} (p : Path a b) (L : I → ℝ) (n : ℤ), (∀ t, p t ∈ s) → Continuous L →
        (∀ t, W (p t) = Circle.exp (2 * π * L t)) →
        2 * π * (L 1 - L 0) = Complex.arg (W b) - Complex.arg (W a) + n * (2 * π) →
        Φ _ _ p = g ^ n := by
  obtain ⟨Φ, hΦ, hv⟩ := exists_isCocycleOn_turns (f := fun x => (W x : ℂ))
    (continuous_subtype_val.comp_continuousOn hW) (fun x _ => Circle.coe_ne_zero _) g
  refine ⟨Φ, hΦ, fun p L n hp hL he hn => hv p (fun t => ((2 * π * L t : ℝ) : ℂ) * Complex.I) n hp
    (by fun_prop) (fun t => by rw [he, Circle.coe_exp]) ?_⟩
  simp only [Complex.log, Circle.norm_coe, Real.log_one, Complex.ofReal_zero, zero_add]
  rw [← sub_mul, ← sub_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    show 2 * π * L 1 - 2 * π * L 0 = 2 * π * (L 1 - L 0) by ring, hn]
  push_cast
  ring

/-- **The cocycle of a cut.** For `g`, `t` in a group there is a cocycle whose value on a path off
`D` between points of the neighbourhood is `g` to the winding, and which is `t` or `1` across. -/
theorem exists_isCocycleOn_cut {D N : Set X} (hD : IsClosed D) (hN : IsOpen N) (hDN : D ⊆ N)
    {W : X → Circle} (hW : ContinuousOn W Dᶜ) {s m : X → ℝ} (hs : ContinuousOn s N)
    (hs0 : ∀ x ∈ N, s x = 0 ↔ x ∈ D) (hm : ContinuousOn m (N \ D))
    (hWm : ∀ x ∈ N \ D, W x = Circle.exp (2 * π * m x)) (g t : H) :
    ∃ Φ : ∀ a b : X, Path a b → H, IsCocycleOn univ Φ ∧
      (∀ {a b : X} (p : Path a b) (L : I → ℝ) (n : ℤ), (∀ r, p r ∉ D) → Continuous L →
        (∀ r, W (p r) = Circle.exp (2 * π * L r)) → a ∈ N → b ∈ N →
        L 1 - m b - (L 0 - m a) = n → Φ _ _ p = g ^ n) ∧
      ∀ {a b : X} (p : Path a b), (∀ r, p r ∈ N) →
        Φ _ _ p = (if 0 < s a then t else 1)⁻¹ * if 0 < s b then t else 1 := by
  classical
  obtain ⟨Φ₀, hΦ₀, hv⟩ := exists_turns hW g
  set μ : X → ℤ := fun x => round (m x - Complex.arg (W x) / (2 * π))
  have hμ : ∀ x ∈ N \ D, (μ x : ℝ) = m x - Complex.arg (W x) / (2 * π) := by
    intro x hx
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hWm x hx).symm.trans (Circle.exp_arg (W x)).symm)
    have : m x - Complex.arg (W x) / (2 * π) = k := by
      field_simp
      linarith
    simp only [μ, this, round_intCast]
  set Φ₁ : ∀ a b : X, Path a b → H := fun a b p => (g ^ (-μ a))⁻¹ * Φ₀ a b p * g ^ (-μ b)
  have hΦ₁ : IsCocycleOn Dᶜ Φ₁ := hΦ₀.gauge fun x => g ^ (-μ x)
  have hoff : ∀ {a b : X} (p : Path a b) (L : I → ℝ) (n : ℤ), (∀ r, p r ∉ D) → Continuous L →
      (∀ r, W (p r) = Circle.exp (2 * π * L r)) → a ∈ N → b ∈ N →
      L 1 - m b - (L 0 - m a) = n → Φ₁ _ _ p = g ^ n := by
    intro a b p L n hp hL he ha hb hn
    have h1 := hμ a ⟨ha, by simpa using hp 0⟩
    have h2 := hμ b ⟨hb, by simpa using hp 1⟩
    simp only [Φ₁]
    rw [hv p L (n + μ b - μ a) hp hL he (by
      field_simp at h1 h2
      push_cast
      linear_combination (2 * π) * hn + h1 - h2), ← zpow_neg, ← zpow_add, ← zpow_add]
    congr 1
    ring
  -- a potential on the neighbourhood
  obtain ⟨Φ, hΦ, hΦD, hΦN⟩ := exists_isCocycleOn_union_of_eq hD.isOpen_compl hN hΦ₁
    (isCocycleOn_increment N fun x => if 0 < s x then t else 1)
    (fun {a b} p hpD hpN => by
      have hpm : ∀ r, p r ∈ N \ D := fun r => ⟨hpN r, hpD r⟩
      have hne : ∀ r, s (p r) ≠ 0 := fun r h => hpD r ((hs0 _ (hpN r)).1 h)
      have hsign : 0 < s a ↔ 0 < s b := by
        have hc : Continuous fun r => s (p r) := hs.comp_continuous p.continuous hpN
        have key : ∀ r r' : I, 0 < s (p r) → 0 < s (p r') := fun r r' hr => by
          by_contra hr'
          obtain ⟨r'', hr''⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨r', not_lt.1 hr'⟩ ⟨r, hr.le⟩
          exact hne r'' hr''
        exact ⟨fun h => by simpa using key 0 1 (by simpa using h),
          fun h => by simpa using key 1 0 (by simpa using h)⟩
      rw [hoff p (fun r => m (p r)) 0 hpD (hm.comp_continuous p.continuous hpm)
        (fun r => hWm _ (hpm r)) (by simpa using hpN 0) (by simpa using hpN 1) (by simp)]
      by_cases h : 0 < s b <;> simp [hsign, h])
  have huniv : Dᶜ ∪ N = univ := eq_univ_of_forall fun x =>
    (em (x ∈ D)).elim (fun h => Or.inr (hDN h)) Or.inl
  refine ⟨Φ, huniv ▸ hΦ, fun p L n hp hL he ha hb hn =>
    (hΦD p hp).trans (hoff p L n hp hL he ha hb hn), fun p hp => ?_⟩
  rw [hΦN p hp]

/-- The turns of two real lifts of a map to the torus, for two commuting values. -/
private theorem exists_turns_prod {s : Set X} {W : X → Circle × Circle} (hW : ContinuousOn W s)
    {g h : H} (hgh : Commute g h) :
    ∃ Φ : ∀ a b : X, Path a b → H, IsCocycleOn s Φ ∧
      ∀ {a b : X} (p : Path a b) (L L' : I → ℝ) (n n' : ℤ), (∀ t, p t ∈ s) → Continuous L →
        Continuous L' → (∀ t, W (p t) = (Circle.exp (2 * π * L t), Circle.exp (2 * π * L' t))) →
        2 * π * (L 1 - L 0) = Complex.arg (W b).1 - Complex.arg (W a).1 + n * (2 * π) →
        2 * π * (L' 1 - L' 0) = Complex.arg (W b).2 - Complex.arg (W a).2 + n' * (2 * π) →
        Φ _ _ p = g ^ n * h ^ n' := by
  obtain ⟨Φ, hΦ, hv⟩ := exists_turns (continuous_fst.comp_continuousOn hW)
    (Multiplicative.ofAdd (1 : ℤ))
  obtain ⟨Ψ, hΨ, hv'⟩ := exists_turns (continuous_snd.comp_continuousOn hW)
    (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨fun a b p => zpowersHom H g (Φ a b p) * zpowersHom H h (Ψ a b p),
    ⟨fun p q hp hq => ?_, fun p q hp hq hpq => by simp only; rw [hΦ.2 p q hp hq hpq, hΨ.2 p q hp hq hpq]⟩,
    fun p L L' n n' hp hL hL' he hn hn' => ?_⟩
  · simp only [hΦ.1 p q hp hq, hΨ.1 p q hp hq, map_mul, zpowersHom_apply]
    exact Commute.mul_mul_mul_comm ((hgh.zpow_left _).zpow_right _) _ _
  · simp only
    rw [hv p L n hp hL (fun t => congrArg Prod.fst (he t)) hn,
      hv' p L' n' hp hL' (fun t => congrArg Prod.snd (he t)) hn']
    simp [zpowersHom_apply, ← ofAdd_zsmul]

/-- **The cocycle of two pieces with maps to the torus.** For commuting `g`, `h` and commuting
`g'`, `h'` there is a cocycle whose value on a path in a piece between points of the intersection
is the product of their powers to the two windings. -/
theorem exists_isCocycleOn_pieces_prod {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : P ∪ Q = univ) {W W' : X → Circle × Circle} (hW : ContinuousOn W P)
    (hW' : ContinuousOn W' Q) (h1 : ∀ x ∈ P ∩ Q, W x = 1) (h1' : ∀ x ∈ P ∩ Q, W' x = 1)
    {g h g' h' : H} (hgh : Commute g h) (hgh' : Commute g' h') :
    ∃ Φ : ∀ a b : X, Path a b → H, IsCocycleOn univ Φ ∧
      ∀ {a b : X} (p : Path a b) (L L' : I → ℝ) (n n' : ℤ), Continuous L → Continuous L' →
        a ∈ P ∩ Q → b ∈ P ∩ Q → L 1 - L 0 = n → L' 1 - L' 0 = n' →
        (((∀ r, p r ∈ P) →
            (∀ r, W (p r) = (Circle.exp (2 * π * L r), Circle.exp (2 * π * L' r))) →
            Φ _ _ p = g ^ n * h ^ n') ∧
          ((∀ r, p r ∈ Q) →
            (∀ r, W' (p r) = (Circle.exp (2 * π * L r), Circle.exp (2 * π * L' r))) →
            Φ _ _ p = g' ^ n * h' ^ n')) := by
  classical
  -- each map extended by `1` to the other piece
  have hext : ∀ {P Q : Set X} {W : X → Circle × Circle}, IsClosed P → IsClosed Q →
      P ∪ Q = univ → ContinuousOn W P → (∀ x ∈ P ∩ Q, W x = 1) →
      ∃ f : X → Circle × Circle, Continuous f ∧ EqOn f W P ∧ ∀ x ∈ Q, f x = 1 := by
    intro P Q W hP hQ hPQ hW h1
    refine ⟨fun x => if x ∈ P then W x else 1, ?_, fun x hx => if_pos hx, fun x hx => ?_⟩
    · rw [← continuousOn_univ, ← hPQ]
      refine (hW.congr fun x hx => if_pos hx).union_of_isClosed
        ((continuousOn_const (c := (1 : Circle × Circle))).congr fun x hx => ?_) hP hQ
      by_cases h : x ∈ P
      · rw [if_pos h, h1 x ⟨h, hx⟩]
      · exact if_neg h
    · by_cases h : x ∈ P
      · show (if x ∈ P then W x else 1) = 1
        rw [if_pos h, h1 x ⟨h, hx⟩]
      · exact if_neg h
  obtain ⟨f, hf, hfP, hfQ⟩ := hext hP hQ hPQ hW h1
  obtain ⟨f', hf', hfQ', hfP'⟩ := hext hQ hP (union_comm P Q ▸ hPQ) hW'
    fun x hx => h1' x hx.symm
  set U : Set X := {x | ((f' x).1 : ℂ) ∈ Complex.slitPlane ∧ ((f' x).2 : ℂ) ∈ Complex.slitPlane}
  set V : Set X := {x | ((f x).1 : ℂ) ∈ Complex.slitPlane ∧ ((f x).2 : ℂ) ∈ Complex.slitPlane}
  obtain ⟨Φ₀, hΦ₀, hv⟩ := exists_turns_prod (s := U) hf.continuousOn hgh
  obtain ⟨Φ₁, hΦ₁, hv'⟩ := exists_turns_prod (s := V) hf'.continuousOn hgh'
  have hflat : ∀ {a b : X} (f : X → Circle), Continuous f → ∀ p : Path a b,
      (∀ r, (f (p r) : ℂ) ∈ Complex.slitPlane) → ∃ L : I → ℝ, Continuous L ∧
        (∀ r, f (p r) = Circle.exp (2 * π * L r)) ∧
        2 * π * (L 1 - L 0) = Complex.arg (f b) - Complex.arg (f a) + (0 : ℤ) * (2 * π) := by
    intro a b f hf p hp
    refine ⟨fun r => Complex.arg (f (p r)) / (2 * π), Continuous.div_const ?_ _, fun r => ?_, ?_⟩
    · exact continuous_iff_continuousAt.2 fun r => (Complex.continuousAt_arg (hp r)).comp
        (f := fun r : I => (f (p r) : ℂ))
        (continuous_subtype_val.comp (hf.comp p.continuous)).continuousAt
    · rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    · simp only [p.source, p.target]
      field_simp
      ring
  have hslit : ∀ f : X → Circle, Continuous f →
      IsOpen {x | (f x : ℂ) ∈ Complex.slitPlane} := fun f hf =>
    Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp hf)
  obtain ⟨Φ, hΦ, hΦU, hΦV⟩ := exists_isCocycleOn_union_of_eq
    ((hslit _ hf'.fst).inter (hslit _ hf'.snd)) ((hslit _ hf.fst).inter (hslit _ hf.snd)) hΦ₀ hΦ₁
    (fun {a b} p hpU hpV => by
      obtain ⟨L, hL, he, hn⟩ := hflat _ hf.fst p fun r => (hpV r).1
      obtain ⟨M, hM, heM, hnM⟩ := hflat _ hf.snd p fun r => (hpV r).2
      obtain ⟨L', hL', he', hn'⟩ := hflat _ hf'.fst p fun r => (hpU r).1
      obtain ⟨M', hM', heM', hnM'⟩ := hflat _ hf'.snd p fun r => (hpU r).2
      rw [hv p L M 0 0 hpU hL hM (fun r => Prod.ext (he r) (heM r)) hn hnM,
        hv' p L' M' 0 0 hpV hL' hM' (fun r => Prod.ext (he' r) (heM' r)) hn' hnM']
      simp only [zpow_zero])
  have hU : ∀ {x}, x ∈ P → x ∈ U := fun {x} hx => by simp [U, hfP' x hx]
  have hV : ∀ {x}, x ∈ Q → x ∈ V := fun {x} hx => by simp [V, hfQ x hx]
  have huniv : U ∪ V = univ := eq_univ_of_forall fun x =>
    (hPQ.ge (mem_univ x) : x ∈ P ∪ Q).imp hU hV
  refine ⟨Φ, huniv ▸ hΦ, fun {a b} p L M n m hL hM ha hb hn hm =>
    ⟨fun hp he => ?_, fun hp he => ?_⟩⟩
  · rw [hΦU p fun r => hU (hp r), hv p L M n m (fun r => hU (hp r)) hL hM
      (fun r => (hfP (hp r)).trans (he r)) ?_ ?_] <;> simp only [hfQ a ha.2, hfQ b hb.2, hn, hm,
        Prod.fst_one, Prod.snd_one] <;> ring
  · rw [hΦV p fun r => hV (hp r), hv' p L M n m (fun r => hV (hp r)) hL hM
      (fun r => (hfQ' (hp r)).trans (he r)) ?_ ?_] <;> simp only [hfP' a ha.1, hfP' b hb.1, hn, hm,
        Prod.fst_one, Prod.snd_one] <;> ring

/-- **The cocycle of two pieces.** For `g`, `g'` there is a cocycle whose value on a path in a
piece between points of the intersection is `g` or `g'` to the winding. -/
theorem exists_isCocycleOn_pieces {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : P ∪ Q = univ) {W W' : X → Circle} (hW : ContinuousOn W P) (hW' : ContinuousOn W' Q)
    (h1 : ∀ x ∈ P ∩ Q, W x = 1) (h1' : ∀ x ∈ P ∩ Q, W' x = 1) (g g' : H) :
    ∃ Φ : ∀ a b : X, Path a b → H, IsCocycleOn univ Φ ∧
      ∀ {a b : X} (p : Path a b) (L : I → ℝ) (n : ℤ), Continuous L → a ∈ P ∩ Q → b ∈ P ∩ Q →
        L 1 - L 0 = n →
        (((∀ r, p r ∈ P) → (∀ r, W (p r) = Circle.exp (2 * π * L r)) → Φ _ _ p = g ^ n) ∧
          ((∀ r, p r ∈ Q) → (∀ r, W' (p r) = Circle.exp (2 * π * L r)) → Φ _ _ p = g' ^ n)) := by
  have hpair : ∀ {P : Set X} {W : X → Circle}, ContinuousOn W P →
      ContinuousOn (fun x => (W x, (1 : Circle))) P := fun hW => hW.prodMk continuousOn_const
  obtain ⟨Φ, hΦ, hv⟩ := exists_isCocycleOn_pieces_prod hP hQ hPQ (hpair hW) (hpair hW')
    (fun x hx => Prod.ext (h1 x hx) rfl) (fun x hx => Prod.ext (h1' x hx) rfl)
    (Commute.one_right g) (Commute.one_right g')
  refine ⟨Φ, hΦ, fun p L n hL ha hb hn => ?_⟩
  obtain ⟨hp, hq⟩ := hv p L (fun _ => 0) n 0 hL continuous_const ha hb hn (by simp)
  exact ⟨fun hpP he => (hp hpP fun r => Prod.ext (he r) (by simp)).trans (by simp),
    fun hpQ he => (hq hpQ fun r => Prod.ext (he r) (by simp)).trans (by simp)⟩

end VanKampen
