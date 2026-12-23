import Canon.Lemmas.FareySet.Modular
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Recognition

/-!
# Elements of finite order that keep a triangulation of the Farey model

A triangulation of the Farey model is kept by a group of words. An element of finite order of this
group, other than the identity, turns a chord of the triangulation round: no triangle is rotated,
and the chords that separate the points of a finite orbit single out a chord or a triangle in the
middle.

## Main results

* `Published2.Links.Farey.sbtw_iff_lt`: the cyclic order of the cusps read on a line.
* `Published2.Links.Farey.exists_reversed`: elements of finite order turn a chord round.
-/

namespace Published2.Links.Farey

open Canon Canon.Farey Canon.Farey.Triangulation

/-- The official cusp of a cusp of the Farey tessellation. -/
def toCusp (a : FareyCusp) : FareySet.Modular.Cusp := FareySet.Modular.ofVec (a.num, a.den)

private theorem vec_ne (a : FareyCusp) : ((a.num, a.den) : ℤ × ℤ) ≠ 0 := by
  intro h
  rw [Prod.mk_eq_zero] at h
  rcases a.normal with h' | ⟨-, h'⟩ <;> omega

/-- Different cusps of the Farey tessellation are different official cusps. -/
theorem toCusp_injective : Function.Injective toCusp := fun a b h =>
  FareyCusp.eq_of_det_eq_zero ((FareySet.Modular.ofVec_eq_ofVec_iff (vec_ne a) (vec_ne b)).1 h)

/-- Official cusps have the same cyclic order. -/
theorem sbtw_toCusp {a b c : FareyCusp} : sbtw (toCusp a) (toCusp b) (toCusp c) ↔ sbtw a b c :=
  FareySet.Modular.sbtw_ofVec_iff (vec_ne a) (vec_ne b) (vec_ne c)

/-- The cyclic order of the cusps is obtained by closing up a line. -/
theorem sbtw_iff_lt {a b c : FareyCusp} : sbtw a b c ↔
    toCusp a < toCusp b ∧ toCusp b < toCusp c ∨ toCusp b < toCusp c ∧ toCusp c < toCusp a ∨
      toCusp c < toCusp a ∧ toCusp a < toCusp b :=
  sbtw_toCusp.symm

/-- Every official cusp is the cusp of one of the Farey tessellation. -/
theorem toCusp_surjective : Function.Surjective toCusp := fun x => by
  refine ⟨⟨(FareySet.Modular.vec x).1, (FareySet.Modular.vec x).2, FareySet.Modular.isCoprime_vec x,
    ?_⟩, FareySet.Modular.ofVec_vec x⟩
  induction x using FareySet.Modular.cusp_cases with
  | hp => exact Or.inr ⟨rfl, rfl⟩
  | hv r => exact Or.inl (Int.natCast_pos.2 r.den_pos)

variable {a b c d u v p q : FareyCusp}

/-- There is a cusp between two different ones. -/
theorem exists_sbtw (h : a ≠ b) : ∃ c, sbtw a c b := by
  have hlt : ∀ x y : FareySet.Modular.Cusp, x < y → ∃ z, x < z ∧ z < y := fun x y hxy =>
    (inferInstance : DenselyOrdered (WithTop ℚ)).dense x y hxy
  have hmin : ∀ x : FareySet.Modular.Cusp, ∃ z, z < x := fun x => by
    induction x using FareySet.Modular.cusp_cases with
    | hp => exact ⟨_, FareySet.Modular.ofRat_lt_infty 0⟩
    | hv r => exact ⟨_, FareySet.Modular.ofRat_lt_ofRat.2 (sub_one_lt r)⟩
  simp only [sbtw_iff_lt]
  rcases lt_or_gt_of_ne (toCusp_injective.ne h) with h | h
  · obtain ⟨z, h₁, h₂⟩ := hlt _ _ h
    obtain ⟨c, rfl⟩ := toCusp_surjective z
    exact ⟨c, Or.inl ⟨h₁, h₂⟩⟩
  · obtain ⟨z, h₁⟩ := hmin (toCusp b)
    obtain ⟨c, rfl⟩ := toCusp_surjective z
    exact ⟨c, Or.inr (Or.inl ⟨h₁, h⟩)⟩

/-- For two chords that do not cross, one of the arcs of the first is contained in, contains or
misses the arc of the second on the same side, or the arcs on the other side miss each other. -/
theorem arcs_of_not_crosses (h : ¬FareyCusp.Crosses u v p q) :
    (∀ z, sbtw q z p → sbtw v z u) ∨ (∀ z, sbtw v z u → sbtw q z p) ∨
      (∀ z, sbtw v z u → ¬sbtw q z p) ∨ ∀ z, sbtw u z v → ¬sbtw p z q := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨z, h₁, h₁'⟩, ⟨w, h₂, h₂'⟩, ⟨x, h₃, h₃'⟩, ⟨y, h₄, h₄'⟩⟩ := hn
  rw [FareyCusp.crosses_iff_sbtw] at h
  simp only [sbtw_iff_lt] at *
  grind

/-- An arc that is not empty determines its ends. -/
theorem eq_of_forall_sbtw (hz : sbtw v a u) (h : ∀ z, sbtw v z u ↔ sbtw q z p) : u = p ∧ v = q := by
  have ha := h a
  have hu := h u
  have hv := h v
  have hp := h p
  have hq := h q
  rw [← toCusp_injective.eq_iff, ← toCusp_injective.eq_iff]
  simp only [sbtw_iff_lt] at *
  grind

/-- A chord whose arc misses the arc beyond a side of a triangle, and that crosses no side, lies
with its arc beyond one of the two other sides, unless it is the first side. -/
theorem arc_of_not_crosses {z t : FareyCusp} (h : sbtw v u z) (h₁ : ¬FareyCusp.Crosses u z p q)
    (h₂ : ¬FareyCusp.Crosses z v p q) (h₃ : ¬FareyCusp.Crosses u v p q) (hpq : ¬(p = v ∧ q = u))
    (ht : sbtw v t u) (ho : ∀ x, sbtw v x u → ¬sbtw q x p) :
    (∀ x, sbtw q x p → sbtw u x z) ∨ ∀ x, sbtw q x p → sbtw z x v := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨x₁, hx₁, hx₁'⟩, x₂, hx₂, hx₂'⟩ := hn
  have o₁ := ho x₁
  have o₂ := ho x₂
  have o₃ := ho t ht
  by_cases hu : q = u
  · subst hu
    have hv : p ≠ v := fun e => hpq ⟨e, rfl⟩
    obtain ⟨y, hy⟩ := exists_sbtw hv.symm
    have o₄ := ho y
    clear ho
    rw [FareyCusp.crosses_iff_sbtw] at h₁ h₂ h₃
    rw [← toCusp_injective.ne_iff] at hv
    simp only [sbtw_iff_lt] at *
    grind
  · obtain ⟨y, hy⟩ := exists_sbtw hu
    have o₄ := ho y
    clear ho
    rw [FareyCusp.crosses_iff_sbtw] at h₁ h₂ h₃
    rw [← toCusp_injective.eq_iff] at hu
    simp only [sbtw_iff_lt] at *
    grind

/-- A word that fixes two cusps is the identity. -/
theorem eq_one_of_smul_eq {g : ModularWord} (huv : u ≠ v) (hu : g • u = u) (hv : g • v = v) :
    g = 1 := by
  obtain ⟨t, ht⟩ := FareyCusp.exists_turn_eq_of_smul_eq hu
  have h₀ := ht v
  rw [hv, FareyCusp.turn, FareyCusp.det_self, mul_zero, zero_mul, eq_comm, mul_eq_zero] at h₀
  have ht₀ : t = 0 := h₀.resolve_right (pow_ne_zero _ (FareyCusp.det_ne_zero_iff.2 huv))
  have key : ∀ x, g • x = x := fun x => by
    have hx := ht x
    rw [ht₀, zero_mul, FareyCusp.turn, mul_eq_zero, mul_eq_zero] at hx
    simp only [FareyCusp.det_eq_zero_iff] at hx
    rcases hx with (hx | hx) | hx
    · have := (MulAction.injective g (hu.trans hx)).symm
      rw [this, hu]
    · exact hx
    · rw [hx, hu]
  exact ModularWord.eq_of_smul_eq (by rw [key, one_smul]) (by rw [key, one_smul])

/-- A word of finite order that carries an arc into itself is the identity. -/
theorem eq_one_of_forall_sbtw {g : ModularWord} (hg : IsOfFinOrder g) (hz : sbtw v a u)
    (h : ∀ z, sbtw (g • v) z (g • u) → sbtw v z u) : g = 1 := by
  have key : ∀ (k : ℕ) (z : FareyCusp), sbtw (g ^ k • v) z (g ^ k • u) → sbtw v z u := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      refine ih z ?_
      have h₁ : sbtw (g • v) ((g ^ k)⁻¹ • z) (g • u) := by
        rw [← ModularWord.sbtw_smul (g ^ k), smul_inv_smul, ← mul_smul, ← mul_smul, ← pow_succ]
        exact hz
      have h₂ := (ModularWord.sbtw_smul (g ^ k)).2 (h _ h₁)
      rwa [smul_inv_smul] at h₂
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hinv : g * g ^ m = 1 := by rw [← pow_succ']; exact hgn
  have h' : ∀ z, sbtw v z u → sbtw (g • v) z (g • u) := by
    intro z hz
    have h₁ : sbtw (g ^ m • v) (g ^ m • z) (g ^ m • u) := (ModularWord.sbtw_smul _).2 hz
    have h₂ := (ModularWord.sbtw_smul g).2 (key m _ h₁)
    rwa [← mul_smul, hinv, one_smul] at h₂
  obtain ⟨hu, hv⟩ := eq_of_forall_sbtw hz fun z => ⟨h' z, h z⟩
  refine eq_one_of_smul_eq ?_ hu.symm hv.symm
  exact (FareyCusp.ne_of_sbtw hz).2.2

variable {I : Type*} {G : I → Subgroup ModularWord} {P : Triangulation G} {i : I}

/-- A word of the group of a component that has finite order and is not the identity turns a chord
of the component round. -/
theorem exists_reversed {g : ModularWord} (hg : g ∈ G i) (hfin : IsOfFinOrder g) (h1 : g ≠ 1) :
    ∃ u v, P.chord i u v ∧ g • u = v ∧ g • v = u := by
  by_contra hno
  push Not at hno
  obtain ⟨a, b, hab⟩ := P.nonempty i
  let w : P.Dart := ⟨i, a, b, hab⟩
  have ht₁ : sbtw b w.apex a := sbtw_cyclic_left w.isTriangle.1
  have ht₂ : sbtw a w.rev.apex b := sbtw_cyclic_left w.rev.isTriangle.1
  have hle : Subgroup.zpowers g ≤ G i := (Subgroup.zpowers_le).2 hg
  -- a finite orbit with points on both sides of a chord
  let O : Set FareyCusp := {z | ∃ k ∈ Subgroup.zpowers g, k • w.apex = z ∨ k • w.rev.apex = z}
  have hO : O.Finite := by
    have hz : (Subgroup.zpowers g : Set ModularWord).Finite := hfin.finite_zpowers
    refine ((hz.image fun k => k • w.apex).union (hz.image fun k => k • w.rev.apex)).subset ?_
    rintro z ⟨k, hk, h | h⟩
    exacts [Or.inl ⟨k, hk, h⟩, Or.inr ⟨k, hk, h⟩]
  have hkO : ∀ k ∈ Subgroup.zpowers g, ∀ z ∈ O, k • z ∈ O := by
    rintro k hk z ⟨l, hl, h⟩
    refine ⟨k * l, mul_mem hk hl, ?_⟩
    rw [mul_smul, mul_smul]
    exact h.imp (congrArg (k • ·)) (congrArg (k • ·))
  -- the chords that separate points of the orbit
  let S : Set (FareyCusp × FareyCusp) :=
    {c | P.chord i c.1 c.2 ∧ (∃ z ∈ O, sbtw c.2 z c.1) ∧ ∃ z ∈ O, sbtw c.1 z c.2}
  have hS : S.Finite := by
    refine (Set.Finite.biUnion (hO.prod hO) fun r _ => P.finite_crossing i r.1 r.2).subset ?_
    rintro ⟨u, v⟩ ⟨h, ⟨z, hz, hz'⟩, x, hx, hx'⟩
    exact Set.mem_biUnion (x := (x, z)) ⟨hx, hz⟩
      ⟨h, FareyCusp.crosses_comm.1 (FareyCusp.crosses_of_sbtw hx' hz')⟩
  -- the arcs that miss their image
  let out : FareyCusp → FareyCusp → Prop := fun u v => ∀ z, sbtw v z u → ¬sbtw (g • v) z (g • u)
  have hout : ∀ u v, P.chord i u v → out u v ∨ out v u := by
    intro u v h
    let y : P.Dart := ⟨i, u, v, h⟩
    rcases arcs_of_not_crosses (P.noncrossing i u v _ _ h (P.invariant i g hg _ _ h)) with
      h' | h' | h' | h'
    · exact absurd (eq_one_of_forall_sbtw hfin (sbtw_cyclic_left y.isTriangle.1) h') h1
    · refine absurd (eq_one_of_forall_sbtw hfin.inv (sbtw_cyclic_left y.isTriangle.1)
        fun z hz => ?_) (inv_ne_one.2 h1)
      have h₁ := (ModularWord.sbtw_smul g).2 hz
      rw [smul_inv_smul, smul_inv_smul] at h₁
      exact (ModularWord.sbtw_smul g).1 (h' _ h₁)
    · exact Or.inl h'
    · exact Or.inr h'
  have hkS : ∀ k ∈ Subgroup.zpowers g, ∀ u v, (u, v) ∈ S ∧ out u v →
      (k • u, k • v) ∈ S ∧ out (k • u) (k • v) := by
    rintro k hk u v ⟨⟨h, ⟨z, hz, hz'⟩, x, hx, hx'⟩, ho⟩
    refine ⟨⟨P.invariant i k (hle hk) _ _ h, ⟨_, hkO k hk z hz, (ModularWord.sbtw_smul k).2 hz'⟩,
      ⟨_, hkO k hk x hx, (ModularWord.sbtw_smul k).2 hx'⟩⟩, fun t ht ht' => ?_⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
    refine ho ((g ^ n)⁻¹ • t) ?_ ?_
    · rwa [← ModularWord.sbtw_smul (g ^ n), smul_inv_smul]
    · rwa [← ModularWord.sbtw_smul (g ^ n), smul_inv_smul, ← mul_smul, ← mul_smul,
        ((Commute.refl g).zpow_left n).eq, mul_smul, mul_smul]
  -- the largest of these arcs for the separating chords
  let arc : FareyCusp × FareyCusp → Set FareyCusp := fun c => {z | sbtw c.2 z c.1}
  obtain ⟨⟨u, v⟩, hc⟩ : ∃ c, MaximalFor (· ∈ {c ∈ S | out c.1 c.2}) arc c := by
    refine (hS.subset (Set.sep_subset _ _)).exists_maximalFor arc _ ?_
    have hab' : (a, b) ∈ S := ⟨hab, ⟨_, ⟨1, one_mem _, Or.inl (one_smul _ _)⟩, ht₁⟩,
      ⟨_, ⟨1, one_mem _, Or.inr (one_smul _ _)⟩, ht₂⟩⟩
    rcases hout a b hab with h | h
    · exact ⟨(a, b), hab', h⟩
    · exact ⟨(b, a), ⟨P.symm _ _ _ hab, hab'.2.2, hab'.2.1⟩, h⟩
  obtain ⟨⟨huv, ⟨t, ht, ht'⟩, -⟩, ho⟩ := hc.1
  change P.chord i u v at huv
  change sbtw v t u at ht'
  have hgc := (hkS g (Subgroup.mem_zpowers g) u v hc.1).1
  obtain ⟨hguv, ⟨s, hs, hs'⟩, -⟩ := hgc
  change P.chord i (g • u) (g • v) at hguv
  change sbtw (g • v) s (g • u) at hs'
  -- a side of the next triangle with the image of the arc beyond it is the image of the chord
  have key : ∀ p q, P.chord i p q → (∀ z, sbtw (g • v) z (g • u) → sbtw q z p) →
      (∀ z, sbtw v z u → sbtw p z q) → (∃ z, sbtw p z q ∧ ¬sbtw v z u) → g • u = p ∧ g • v = q := by
    rintro p q hpq h₁ h₂ ⟨x, hx, hx'⟩
    have hpS : (p, q) ∈ S := ⟨hpq, ⟨s, hs, h₁ s hs'⟩, t, ht, h₂ t ht'⟩
    have hopq : out p q := (hout p q hpq).resolve_right fun h =>
      hx' (hc.2 (j := (q, p)) ⟨⟨P.symm _ _ _ hpq, hpS.2.2, hpS.2.1⟩, h⟩ h₂ hx)
    have h₃ := hkS g⁻¹ (inv_mem (Subgroup.mem_zpowers g)) p q ⟨hpS, hopq⟩
    refine eq_of_forall_sbtw hs' fun z => ⟨h₁ z, fun hz => ?_⟩
    have h₄ := hc.2 (j := (g⁻¹ • p, g⁻¹ • q)) h₃ (fun y hy => ?_)
      (show sbtw (g⁻¹ • q) (g⁻¹ • z) (g⁻¹ • p) from (ModularWord.sbtw_smul _).2 hz)
    · have h₅ := (ModularWord.sbtw_smul g).2 h₄
      rwa [smul_inv_smul] at h₅
    · have h₅ := (ModularWord.sbtw_smul g⁻¹).2 (h₁ _ ((ModularWord.sbtw_smul g).2 hy))
      rwa [inv_smul_smul] at h₅
  let y : P.Dart := ⟨i, v, u, P.symm _ _ _ huv⟩
  obtain ⟨htri, -, h₁, h₂⟩ : P.IsTriangle i v u y.apex := y.isTriangle
  have n₁ := P.noncrossing i _ _ _ _ h₁ hguv
  have n₂ := P.noncrossing i _ _ _ _ h₂ hguv
  have n₃ := P.noncrossing i _ _ _ _ huv hguv
  have hrev : ¬(g • u = v ∧ g • v = u) := fun h => hno u v huv h.1 h.2
  rcases arc_of_not_crosses htri n₁ n₂ n₃ hrev ht' ho with h | h
  · obtain ⟨e₁, e₂⟩ := key y.apex u (P.symm _ _ _ h₁) h
      (fun x hx => sbtw_trans_left (sbtw_cyclic_right htri) hx)
      ⟨v, sbtw_cyclic_right htri, sbtw_irrefl_left⟩
    exact P.free i g hg v u y.apex htri (P.symm _ _ _ huv) h₁ h₂ e₂ e₁
  · obtain ⟨e₁, e₂⟩ := key v y.apex (P.symm _ _ _ h₂) h
      (fun x hx => sbtw_trans_right hx htri) ⟨u, htri, sbtw_irrefl_right⟩
    refine P.free i g⁻¹ (inv_mem hg) y.apex v u (sbtw_cyclic_right htri) h₂ (P.symm _ _ _ huv) h₁
      ?_ ?_
    · rw [← e₂, inv_smul_smul]
    · exact inv_smul_eq_iff.2 e₁.symm

end Published2.Links.Farey
