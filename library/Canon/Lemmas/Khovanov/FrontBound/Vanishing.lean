/-
Front data on a code: the Khovanov bracket vanishes below minus half the number of cusps.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Khovanov.FrontBound.Chains
import Canon.Lemmas.Khovanov.FrontBound.Data
import Canon.Lemmas.Khovanov.FrontBound.SmallCircle
import Canon.Lemmas.Khovanov.Incidence

/-!
# The bracket of a front vanishes below minus half the cusps

For front data on a code, the homology of the Khovanov bracket in height `i` and degree `j`
vanishes when `j - i` is less than minus half the number of cusps: Ng's vanishing, for the
grading `j - i` of the shifted complex.

The crossings are resolved from the last one down.  At the crossing `p` that is resolved next both
chains leaving to the right have a cusp.  The `0`-smoothing joins them to the chains on the left
and keeps the budget; the `1`-smoothing puts in two cusps and, unless the two right ends are on
one chain, two cusps of the chain through the right cap can be dropped.  When they are on one
chain, the `1`-smoothing splits off a small circle, which cancels.

## Main result

* `Diagram.PD.FrontData.subsingleton_bracketHomology`.
-/

namespace KhovanovB

namespace FrontBound

open Diagram Function Relation ReidemeisterII CubeCommutes

variable {D : PD}

/-- Two darts are joined by an arc or by a smoothing arc of `s` at one of the crossings from `k`
on. -/
def PartRel (D : PD) (s : D.State) (k : ℕ) (x y : D.Dart) : Prop :=
  y = D.edge x ∨ (k ≤ x.1.val ∧ y = D.smooth s x)

/-- The darts at the crossings before `k`. -/
def freeDarts (D : PD) (k : ℕ) : Finset D.Dart :=
  Finset.univ.filter fun d => d.1.val < k

/-- A dart is free exactly when its crossing comes before `k`. -/
theorem mem_freeDarts {k : ℕ} {d : D.Dart} : d ∈ freeDarts D k ↔ d.1.val < k := by
  simp [freeDarts]

/-- The chains of the code with the crossings from `k` on resolved by `s`. -/
abbrev FrontChains (F : D.FrontData) (s : D.State) (k : ℕ) :=
  Chains (PartRel D s k) (freeDarts D k) F.IsRight fun d => d.1.val

/-- The smoothing arcs at a crossing, told from a dart `r` on the overcrossing. -/
theorem smooth_offsets (s : D.State) {c : D.Crossing} {r : ZMod 4}
    (hr : D.isOver (c, r) = true) :
    (s c = false → D.smooth s (c, r) = (c, r + 3) ∧ D.smooth s (c, r + 1) = (c, r + 2) ∧
      D.smooth s (c, r + 2) = (c, r + 1) ∧ D.smooth s (c, r + 3) = (c, r)) ∧
    (s c = true → D.smooth s (c, r) = (c, r + 1) ∧ D.smooth s (c, r + 1) = (c, r) ∧
      D.smooth s (c, r + 2) = (c, r + 3) ∧ D.smooth s (c, r + 3) = (c, r + 2)) := by
  have o₁ : D.isOver (c, r + 1) = false := by rw [D.isOver_rot, hr]; rfl
  have o₂ : D.isOver (c, r + 2) = true := by
    rw [show r + 2 = r + 1 + 1 by ring, D.isOver_rot, o₁]; rfl
  have o₃ : D.isOver (c, r + 3) = false := by
    rw [show r + 3 = r + 2 + 1 by ring, D.isOver_rot, o₂]; rfl
  have e : ∀ r : ZMod 4, r + 1 + 1 = r + 2 ∧ r + 2 + 1 = r + 3 ∧ r + 1 - 1 = r ∧
      r + 2 - 1 = r + 1 ∧ r + 3 - 1 = r + 2 ∧ r - 1 = r + 3 ∧ r + 3 + 1 = r := by decide
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆⟩ := e r
  constructor <;> intro hs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [PD.smooth, hs, hr, o₁, o₂, o₃, a₀, a₁, a₂, a₃, a₄, a₅, a₆]

/-- Every dart at a crossing is one of the four counted from a given one. -/
theorem offset_cases : ∀ r t : ZMod 4, t = r ∨ t = r + 1 ∨ t = r + 2 ∨ t = r + 3 := by
  decide

/-- Which of the four darts counted from a given one are the darts `0` and `2`. -/
theorem offset_zero_two : ∀ r : ZMod 4, (r = 0 ∧ r + 2 = 2) ∨ (r + 1 = 0 ∧ r + 3 = 2) ∨
    (r + 2 = 0 ∧ r = 2) ∨ (r + 3 = 0 ∧ r + 1 = 2) := by
  decide

/-- The two darts on the left are not on the right. -/
theorem offset_left : ∀ r : ZMod 4, ¬ (r + 2 = r ∨ r + 2 = r + 1) ∧
    ¬ (r + 3 = r ∨ r + 3 = r + 1) := by
  decide

/-- A set of four different darts at one crossing, removed from the free darts. -/
theorem erase_four_eq {p : D.Crossing} {a b a' b' : ZMod 4}
    (hcov : ∀ t, t = a ∨ t = b ∨ t = a' ∨ t = b') :
    ((((freeDarts D (p.val + 1)).erase (p, a)).erase (p, b)).erase (p, a')).erase (p, b') =
      freeDarts D p.val := by
  ext ⟨c, t⟩
  simp only [Finset.mem_erase, mem_freeDarts, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h5 with h | h
    · exact h
    · have hc : c = p := Fin.ext h
      rcases hcov t with e | e | e | e
      exacts [absurd ⟨hc, e⟩ h4, absurd ⟨hc, e⟩ h3, absurd ⟨hc, e⟩ h2, absurd ⟨hc, e⟩ h1]
  · intro h
    have hc : c ≠ p := fun e => by rw [e] at h; omega
    exact ⟨fun h' => hc h'.1, fun h' => hc h'.1, fun h' => hc h'.1, fun h' => hc h'.1, by omega⟩

/-- Joining, at the crossing `p`, the darts `a`, `b` and then `a'`, `b'` gives the chains of the
state that resolves `p` with these two smoothing arcs. -/
theorem exists_frontChains_of_joined {F : D.FrontData} {s : D.State} {p : D.Crossing}
    {v : Bool} {a b a' b' : ZMod 4} (hcov : ∀ t, t = a ∨ t = b ∨ t = a' ∨ t = b')
    (hab : D.smooth (update s p v) (p, a) = (p, b))
    (hab' : D.smooth (update s p v) (p, a') = (p, b'))
    (C : Chains (Chains.Joined (Chains.Joined (PartRel D s (p.val + 1)) (p, a) (p, b))
        (p, a') (p, b'))
      (((((freeDarts D (p.val + 1)).erase (p, a)).erase (p, b)).erase (p, a')).erase (p, b'))
      F.IsRight fun d => d.1.val) :
    ∃ C' : FrontChains F (update s p v) p.val, C'.budget = C.budget := by
  set s' := update s p v with hs'
  have hsame : ∀ x : D.Dart, x.1 ≠ p → D.smooth s x = D.smooth s' x := fun x hx => by
    simp only [PD.smooth, hs', update_of_ne hx]
  have hinv := D.smooth_involutive s'
  refine ⟨C.congr (fun x y h => ?_) (fun x y h => ?_) (erase_four_eq hcov),
    C.budget_congr _ _ _⟩
  · rcases h with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · rcases h with h | ⟨hx, h⟩
      · exact EqvGen.rel _ _ (Or.inl h)
      · have hne : x.1 ≠ p := fun e => by rw [e] at hx; omega
        exact EqvGen.rel _ _ (Or.inr ⟨by omega, (hsame x hne) ▸ h⟩)
    · exact EqvGen.rel _ _ (Or.inr ⟨le_rfl, hab.symm⟩)
    · exact EqvGen.rel _ _ (Or.inr ⟨le_rfl, hab'.symm⟩)
  · rcases h with h | ⟨hx, h⟩
    · exact EqvGen.rel _ _ (Or.inl (Or.inl (Or.inl h)))
    · by_cases hne : x.1 = p
      · obtain ⟨c, t⟩ := x
        dsimp only at hne
        subst hne
        have hb : D.smooth s' (c, b) = (c, a) := by rw [← hab, hinv]
        have hb' : D.smooth s' (c, b') = (c, a') := by rw [← hab', hinv]
        have j₀ : EqvGen (Chains.Joined (Chains.Joined (PartRel D s (c.val + 1)) (c, a) (c, b))
            (c, a') (c, b')) (c, a) (c, b) := EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩))
        have j₁ : EqvGen (Chains.Joined (Chains.Joined (PartRel D s (c.val + 1)) (c, a) (c, b))
            (c, a') (c, b')) (c, a') (c, b') := EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
        rcases hcov t with e | e | e | e <;> rw [h, e]
        · rw [hab]; exact j₀
        · rw [hb]; exact j₀.symm _ _
        · rw [hab']; exact j₁
        · rw [hb']; exact j₁.symm _ _
      · have hlt : p.val < x.1.val := lt_of_le_of_ne hx fun e => hne (Fin.ext e.symm)
        exact EqvGen.rel _ _ (Or.inl (Or.inl (Or.inr ⟨hlt, (hsame x hne).symm ▸ h⟩)))

variable {F : D.FrontData} {s : D.State} {p : D.Crossing}

/-- Both chains that leave the next crossing to the right have a cusp. -/
theorem one_le_cusps_right (C : FrontChains F s (p.val + 1)) {t : ZMod 4}
    (ht : t = F.lowerRight p ∨ t = F.lowerRight p + 1) : 1 ≤ C.cusps (p, t) := by
  by_contra h
  have hd : ((p, t) : D.Dart) ∈ freeDarts D (p.val + 1) := mem_freeDarts.2 (Nat.lt_succ_self _)
  have h1 := C.idx_lt _ hd (by omega) ht
  have h2 := mem_freeDarts.1 (C.partner_mem _ hd)
  dsimp only at h1
  omega

/-- The `0`-smoothing keeps the budget. -/
theorem exists_frontChains_false (C : FrontChains F s (p.val + 1)) :
    ∃ C' : FrontChains F (update s p false) p.val, C'.budget ≤ C.budget := by
  set r := F.lowerRight p with hr
  obtain ⟨s₀, s₁, -, -⟩ := (smooth_offsets (update s p false) (F.isOver_lowerRight p)).1
    (update_self p false s)
  have hfree : ∀ t, ((p, t) : D.Dart) ∈ freeDarts D (p.val + 1) :=
    fun t => mem_freeDarts.2 (Nat.lt_succ_self _)
  have hne : ∀ r : ZMod 4, r ≠ r + 3 ∧ r + 1 ≠ r + 2 ∧ r + 1 ≠ r ∧ r + 1 ≠ r + 3 ∧ r + 2 ≠ r ∧
      r + 2 ≠ r + 3 := by decide
  obtain ⟨n₀, n₁, n₂, n₃, n₄, n₅⟩ := hne r
  obtain ⟨l₂, l₃⟩ := offset_left r
  have hR : F.IsRight (p, r) := Or.inl rfl
  have hR' : F.IsRight (p, r + 1) := Or.inr rfl
  have h0 := one_le_cusps_right C (t := r) (Or.inl rfl)
  have h0' := one_le_cusps_right C (t := r + 1) (Or.inr rfl)
  obtain ⟨C₁, hb₁, hc₁⟩ := C.glue (hfree r) (hfree (r + 3))
    (fun e => n₀ (Prod.mk.inj e).2) 0
    (iff_of_false (by decide) fun h => l₃ (h.1 hR))
    (fun h => by
      have ho := C.odd_cusps _ (hfree r)
      rw [h] at ho
      have : ¬ Odd (C.cusps (p, r)) := fun hh => l₃ ((ho.1 hh).1 hR)
      rw [Nat.not_odd_iff_even, Nat.even_iff] at this
      omega)
    (fun _ => by omega)
  have hm1 : ((p, r + 1) : D.Dart) ∈
      ((freeDarts D (p.val + 1)).erase (p, r)).erase (p, r + 3) := by
    simp [hfree, n₂, n₃]
  have hm2 : ((p, r + 2) : D.Dart) ∈
      ((freeDarts D (p.val + 1)).erase (p, r)).erase (p, r + 3) := by
    simp [hfree, n₄, n₅]
  have h1 : 1 ≤ C₁.cusps (p, r + 1) := (hc₁ _ hm1).elim (h0'.trans) id
  obtain ⟨C₂, hb₂, -⟩ := C₁.glue hm1 hm2 (fun e => n₁ (Prod.mk.inj e).2) 0
    (iff_of_false (by decide) fun h => l₂ (h.1 hR'))
    (fun h => by
      have ho := C₁.odd_cusps _ hm1
      rw [h] at ho
      have : ¬ Odd (C₁.cusps (p, r + 1)) := fun hh => l₂ ((ho.1 hh).1 hR')
      rw [Nat.not_odd_iff_even, Nat.even_iff] at this
      omega)
    (fun _ => by omega)
  obtain ⟨C', hC'⟩ := exists_frontChains_of_joined (fun t => by
    rcases offset_cases (F.lowerRight p) t with h | h | h | h <;> simp [h]) s₀ s₁ C₂
  exact ⟨C', by omega⟩

/-- The `1`-smoothing keeps the budget when the two right ends are on different chains. -/
theorem exists_frontChains_true (C : FrontChains F s (p.val + 1))
    (hcurl : C.partner (p, F.lowerRight p) ≠ (p, F.lowerRight p + 1)) :
    ∃ C' : FrontChains F (update s p true) p.val, C'.budget ≤ C.budget := by
  set r := F.lowerRight p with hr
  obtain ⟨s₀, -, s₁, -⟩ := (smooth_offsets (update s p true) (F.isOver_lowerRight p)).2
    (update_self p true s)
  have hfree : ∀ t, ((p, t) : D.Dart) ∈ freeDarts D (p.val + 1) :=
    fun t => mem_freeDarts.2 (Nat.lt_succ_self _)
  have hne : ∀ r : ZMod 4, r ≠ r + 1 ∧ r + 2 ≠ r + 3 ∧ r + 2 ≠ r ∧ r + 2 ≠ r + 1 ∧ r + 3 ≠ r ∧
      r + 3 ≠ r + 1 := by decide
  obtain ⟨n₀, n₁, n₂, n₃, n₄, n₅⟩ := hne r
  obtain ⟨l₂, l₃⟩ := offset_left r
  have h0 := one_le_cusps_right C (t := r) (Or.inl rfl)
  have h0' := one_le_cusps_right C (t := r + 1) (Or.inr rfl)
  obtain ⟨C₁, hb₁, -⟩ := C.glue (hfree r) (hfree (r + 1))
    (fun e => n₀ (Prod.mk.inj e).2) (-1)
    (iff_of_true (by decide) (iff_of_true (Or.inl rfl) (Or.inr rfl)))
    (fun h => absurd h hcurl)
    (fun _ => by omega)
  have hm1 : ((p, r + 2) : D.Dart) ∈
      ((freeDarts D (p.val + 1)).erase (p, r)).erase (p, r + 1) := by
    simp [hfree, n₂, n₃]
  have hm2 : ((p, r + 3) : D.Dart) ∈
      ((freeDarts D (p.val + 1)).erase (p, r)).erase (p, r + 1) := by
    simp [hfree, n₄, n₅]
  obtain ⟨C₂, hb₂, -⟩ := C₁.glue hm1 hm2 (fun e => n₁ (Prod.mk.inj e).2) 1
    (iff_of_true (by decide) (iff_of_false l₂ l₃))
    (fun h => by
      have ho := C₁.odd_cusps _ hm1
      rw [h] at ho
      have : Odd (C₁.cusps (p, r + 2)) := ho.2 (iff_of_false l₂ l₃)
      rw [Nat.odd_iff] at this
      omega)
    (fun _ => by omega)
  obtain ⟨C', hC'⟩ := exists_frontChains_of_joined (fun t => by
    rcases offset_cases (F.lowerRight p) t with h | h | h | h <;> simp [h]) s₀ s₁ C₂
  exact ⟨C', by omega⟩

/-- A state whose resolved part has no free end has at most as many circles as closed curves and
components without crossings. -/
theorem card_circle_le (C : FrontChains F s 0) :
    Fintype.card (D.Circle s) ≤ C.closed.card + D.loops := by
  classical
  have hcl : ∀ d, C.name d ∈ C.closed := fun d =>
    (C.cover d).resolve_left fun ⟨d', hd', _⟩ => Nat.not_lt_zero _ (mem_freeDarts.1 hd')
  let f : D.Circle s → ↥C.closed ⊕ Fin D.loops :=
    Sum.elim (fun d => Sum.inl ⟨C.name d.1, hcl _⟩) Sum.inr
  have hf : Injective f := by
    rintro (⟨d, hd⟩ | l) (⟨d', hd'⟩ | l') h
    · simp only [f, Sum.elim_inl, Sum.inl.injEq, Subtype.mk.injEq] at h
      have hm : ∀ x y, PartRel D s 0 x y → y = D.edge x ∨ y = D.smooth s x :=
        fun x y hxy => hxy.imp id And.right
      have h1 := ((C.eqvGen_name d).trans _ _ _ (h ▸ (C.eqvGen_name d').symm _ _)).mono hm
      have h2 := (D.circleRoot_eq_iff s d d').2 h1
      rw [(D.circleRoot_eq_self_iff s d).2 hd, (D.circleRoot_eq_self_iff s d').2 hd'] at h2
      exact congrArg Sum.inl (Subtype.ext h2)
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Sum.elim_inr, Sum.inr.injEq] at h
      rw [h]
  have := Fintype.card_le_of_injective f hf
  rwa [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at this

/-- The states that agree with `s` from the crossing `k` on. -/
def FixedFrom (D : PD) (s : D.State) (k : ℕ) (t : D.State) : Prop :=
  ∀ c : D.Crossing, k ≤ c.val → t c = s c

/-- The incidence numbers of a code over the coefficient ring. -/
abbrev codeInc (R : Type*) [CommRing R] (D : PD) (x y : Σ t : D.State, D.Circle t → Bool) : R :=
  ((PlanarCube.incidence D x y : ℤ) : R)

/-- The circles of a code form a cube of merges and splits. -/
theorem mergeOrSplit_circleOf (D : PD) (t t' : D.State) (c : D.Crossing) (hc : t c = false)
    (ht' : t' = update t c true) :
    MergeOrSplit (D.circleOf t) (D.circleOf t') (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) := by
  subst ht'
  rcases D.isPlanar.circleOf_merge_or_split t c hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h2, h1, h3⟩

variable (R : Type*) [CommRing R]

/-- The generators of a face, split by the smoothing of the crossing resolved next, form a
cone. -/
theorem cone_fixedFrom (s : D.State) (p : D.Crossing) :
    Cone (codeInc R D) (fun x => CubeDegree.labelSum labelWeight x)
      (fun g => FixedFrom D s (p.val + 1) g.1)
      (fun g => FixedFrom D s (p.val + 1) g.1 ∧ g.1 p = false)
      (fun g => FixedFrom D s (p.val + 1) g.1 ∧ g.1 p = true) := by
  have hI := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hsup : ∀ {x y}, codeInc R D x y ≠ 0 → ∃ c, x.1 c = false ∧ y.1 = update x.1 c true :=
    fun {x y} h => hI.support x y fun h0 => h (by
      have h1 : PlanarCube.incidence D x y = 0 := by
        rw [← h0]
        rfl
      rw [codeInc, h1, Int.cast_zero])
  constructor
  · intro x
    cases x.1 p <;> simp
  · exact fun x hx hx' => Bool.false_ne_true (hx.2.symm.trans hx'.2)
  · intro x y hx hy
    by_contra h0
    obtain ⟨c, hc, hy'⟩ := hsup h0
    have hcp : c ≠ p := fun e => by rw [e, hx.2] at hc; exact Bool.noConfusion hc
    have := hy.2
    rw [hy', update_of_ne hcp.symm, hx.2] at this
    exact Bool.noConfusion this
  · intro x y hne
    obtain ⟨h1, h2⟩ := CubeDegree.qDegree_of_cubeIncidence_mulCoeff_ne_zero D.circleOf
      (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
      (mergeOrSplit_circleOf D) (x := x) (y := y) fun h0 => hne (by
        rw [codeInc, show PlanarCube.incidence D x y = 0 from h0, Int.cast_zero])
    unfold CubeDegree.qDegree at h2
    show CubeDegree.labelSum (fun b => if b then -1 else 1) y =
      CubeDegree.labelSum (fun b => if b then -1 else 1) x - 1
    omega
  · intro x y z hx hz hxy hyz c hc
    obtain ⟨c₁, hc₁, hy⟩ := hsup hxy
    obtain ⟨c₂, hc₂, hz'⟩ := hsup hyz
    by_cases hcc : c = c₁
    · subst hcc
      have hy1 : y.1 c = true := by rw [hy, update_self]
      have hz1 : z.1 c = true := by
        rw [hz', update_of_ne, hy1]
        intro e
        rw [← e, hy1] at hc₂
        exact Bool.noConfusion hc₂
      rw [hy1, ← hz1]
      exact hz c hc
    · rw [hy, update_of_ne hcc]
      exact hx c hc
  · intro x z
    simp only [codeInc, ← Int.cast_mul, ← Int.cast_sum]
    rw [PlanarCube.incidence_comp_self D.isPlanar, Int.cast_zero]

/-- When the two right ends at the next crossing are on one chain, the `1`-smoothing splits off a
small circle. -/
theorem exists_isSplitOff_of_partner (C : FrontChains F s (p.val + 1))
    (hcurl : C.partner (p, F.lowerRight p) = (p, F.lowerRight p + 1)) :
    ∃ lift : Bool → (Σ t : D.State, D.Circle t → Bool) → Σ t : D.State, D.Circle t → Bool,
      IsSplitOff (codeInc R D) (fun x => CubeDegree.labelSum labelWeight x)
        (fun g => FixedFrom D s (p.val + 1) g.1 ∧ g.1 p = false)
        (fun g => FixedFrom D s (p.val + 1) g.1 ∧ g.1 p = true) lift
        (fun g => ((CubeCommutes.edgeSign g.1 p : ℤ) : R)) := by
  classical
  set r := F.lowerRight p with hr
  have hfree : ∀ {x : D.Dart}, x.1.val ≤ p.val → x ∈ freeDarts D (p.val + 1) :=
    fun h => mem_freeDarts.2 (Nat.lt_succ_of_le h)
  have hedge : ∀ {x y}, D.edgeOf x = D.edgeOf y → C.name x = C.name y := by
    intro x y h
    rcases (D.edgeSetoid_iff _ _).1 (Quotient.exact (Sum.inl_injective h)) with e | e
    · rw [e]
    · exact C.name_eq x y (Or.inl e)
  let W : Set D.Edge := {z | ∃ x, z = D.edgeOf x ∧ C.name x = C.name (p, r)}
  have hW : ∀ x, D.edgeOf x ∈ W ↔ C.name x = C.name (p, r) := fun x =>
    ⟨fun ⟨y, h, hy⟩ => (hedge h).trans hy, fun h => ⟨x, rfl, h⟩⟩
  -- of the free ends only the two right ones at `p` lie on the small circle
  have hends : ∀ x : D.Dart, x.1.val ≤ p.val → C.name x = C.name (p, r) →
      x = (p, r) ∨ x = (p, r + 1) := fun x hx h => by
    rcases (C.name_eq_iff _ (hfree le_rfl) x (hfree hx)).1 h.symm with e | e
    · exact Or.inl e
    · exact Or.inr (e.trans hcurl)
  obtain ⟨hl₂, hl₃⟩ := offset_left r
  have hout : ∀ t, ¬ (t = r ∨ t = r + 1) → D.edgeOf (p, t) ∉ W := fun t ht h =>
    ht ((hends (p, t) le_rfl ((hW _).1 h)).imp (fun e => (Prod.mk.inj e).2)
      fun e => (Prod.mk.inj e).2)
  have hin₀ : D.edgeOf (p, r) ∈ W := (hW _).2 rfl
  have hin₁ : D.edgeOf (p, r + 1) ∈ W := (hW _).2 (by
    rw [← hcurl]
    exact C.name_partner (hfree le_rfl))
  obtain ⟨Z, hZ, hpq⟩ : ∃ Z, Z ∉ W ∧
      ((D.edgeOf (p, 0) ∈ W ∧ D.edgeOf (p, 2) = Z) ∨
        (D.edgeOf (p, 2) ∈ W ∧ D.edgeOf (p, 0) = Z)) := by
    rcases offset_zero_two r with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact ⟨_, hout _ hl₂, Or.inl ⟨e ▸ hin₀, congrArg (fun t => D.edgeOf (p, t)) e'.symm⟩⟩
    · exact ⟨_, hout _ hl₃, Or.inl ⟨e ▸ hin₁, congrArg (fun t => D.edgeOf (p, t)) e'.symm⟩⟩
    · exact ⟨_, hout _ hl₂, Or.inr ⟨e' ▸ hin₀, congrArg (fun t => D.edgeOf (p, t)) e.symm⟩⟩
    · exact ⟨_, hout _ hl₃, Or.inr ⟨e' ▸ hin₁, congrArg (fun t => D.edgeOf (p, t)) e.symm⟩⟩
  refine exists_isSplitOff (Λ := R) (κ := p) (W := W) (Z := Z)
    (F := FixedFrom D s (p.val + 1)) D.circleOf_surjective (mergeOrSplit_circleOf D)
    (fun t b => forall_congr' fun c => imp_congr_right fun hc => by
      rw [update_of_ne fun (e : c = p) => by rw [e] at hc; omega])
    ?_ hZ hpq ?_
  · intro t ht htp w hw y
    obtain ⟨x, rfl, hx⟩ := hw
    have hsm : ∀ z : D.Dart, p.val + 1 ≤ z.1.val → D.smooth s z = D.smooth t z := fun z hz => by
      simp only [PD.smooth, ht _ hz]
    have hclosed : ∀ a b : D.Dart, EqvGen (fun a b => b = D.edge a ∨ b = D.smooth t a) a b →
        (C.name a = C.name (p, r) ↔ C.name b = C.name (p, r)) := by
      intro a b hab
      induction hab with
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
      | rel a b hst =>
        rcases hst with e | e
        · rw [C.name_eq a b (Or.inl e)]
        · rcases Nat.lt_trichotomy a.1.val p.val with hlt | heq | hgt
          · have hb : b.1 = a.1 := by rw [e]; exact D.smooth_fst t a
            refine iff_of_false (fun h => ?_) fun h => ?_
            · rcases hends a (Nat.le_of_lt hlt) h with h' | h' <;>
                exact absurd (congrArg (fun d : D.Dart => d.1.val) h') (Nat.ne_of_lt hlt)
            · rcases hends b (by rw [hb]; exact Nat.le_of_lt hlt) h with h' | h' <;>
                exact absurd (congrArg (fun d : D.Dart => d.1.val) h')
                  (by rw [hb]; exact Nat.ne_of_lt hlt)
          · obtain ⟨c, u⟩ := a
            have hc : c = p := Fin.ext heq
            subst hc
            obtain ⟨s₀, s₁, s₂, s₃⟩ := (smooth_offsets t (F.isOver_lowerRight c)).2 htp
            have i₀ := (hW _).1 hin₀
            have i₁ := (hW _).1 hin₁
            have o₂ : C.name (c, r + 2) ≠ C.name (c, r) := fun h => hout _ hl₂ ((hW _).2 h)
            have o₃ : C.name (c, r + 3) ≠ C.name (c, r) := fun h => hout _ hl₃ ((hW _).2 h)
            rw [e]
            rcases offset_cases r u with rfl | rfl | rfl | rfl
            · rw [s₀]; exact iff_of_true i₀ i₁
            · rw [s₁]; exact iff_of_true i₁ i₀
            · rw [s₂]; exact iff_of_false o₂ o₃
            · rw [s₃]; exact iff_of_false o₃ o₂
          · rw [C.name_eq a b (Or.inr ⟨hgt, e.trans (hsm a hgt).symm⟩)]
    induction y using D.edge_cases with
    | loop l =>
      refine iff_of_false ?_ fun ⟨z, hz, _⟩ => Sum.inr_ne_inl hz
      rw [PD.circleOf_edgeOf]
      exact D.dartCircle_ne_loopCircle t x l
    | dart z =>
      rw [PD.circleOf_edgeOf, PD.circleOf_edgeOf, D.dartCircle_eq_iff_circleSetoid, hW]
      constructor
      · exact fun h => (hclosed x z h).1 hx
      · intro hz
        have h1 : EqvGen (PartRel D s (p.val + 1)) x z :=
          (C.eqvGen_name x).trans _ _ _
            ((hx.trans hz.symm) ▸ (C.eqvGen_name z).symm _ _)
        exact h1.mono fun a b hab => hab.imp id fun h => h.2.trans (hsm a h.1)
  · intro t c hcp ht hc ht'
    have hlt : c.val < p.val := by
      rcases Nat.lt_or_ge c.val (p.val + 1) with h | h
      · exact lt_of_le_of_ne (Nat.le_of_lt_succ h) fun e => hcp (Fin.ext e)
      · have e1 := ht c h
        have e2 := ht' c h
        rw [update_self, ← e1, hc] at e2
        exact Bool.noConfusion e2
    have : ∀ u, D.edgeOf (c, u) ∉ W := fun u h => by
      rcases hends (c, u) (Nat.le_of_lt hlt) ((hW _).1 h) with e | e <;>
        exact hcp (Prod.mk.inj e).1
    exact ⟨this 0, this 2⟩

/-- **The induction.**  In a face whose resolved part has a budget within four times the bound,
every cycle of degree below the bound is a boundary. -/
theorem acyclicAt_fixedFrom : ∀ (k : ℕ) (_ : k ≤ D.numCrossings) (s : D.State)
    (C : FrontChains F s k), C.budget + 4 * D.loops ≤ F.totalWeight →
    ∀ {d : ℤ}, 4 * d < -(F.totalWeight : ℤ) →
    AcyclicAt (codeInc R D) (fun x => CubeDegree.labelSum labelWeight x)
      (fun g => FixedFrom D s k g.1) d := by
  intro k
  induction k with
  | zero =>
    intro _ s C hC d hd z hz _
    refine ⟨fun _ => 0, fun x hx => absurd rfl hx, fun y _ => ?_⟩
    rw [matMap_eq_zero fun x hx => absurd rfl hx]
    by_contra hy
    obtain ⟨hface, hdeg⟩ := hz y (Ne.symm hy)
    obtain rfl : y.1 = s := funext fun c => hface c (Nat.zero_le _)
    have h1 := card_circle_le C
    have h2 : -(Fintype.card (D.Circle y.1) : ℤ) ≤ CubeDegree.labelSum labelWeight y := by
      have : ∑ _C : D.Circle y.1, (-1 : ℤ) ≤ CubeDegree.labelSum labelWeight y :=
        Finset.sum_le_sum fun C _ => by
          unfold labelWeight
          split <;> omega
      simpa using this
    change CubeDegree.labelSum labelWeight y = d at hdeg
    have hb : 4 * C.closed.card ≤ C.budget := Nat.le_add_left _ _
    omega
  | succ k ih =>
    intro hk s C hC d hd
    obtain ⟨p, hp⟩ : ∃ p : D.Crossing, p.val = k := ⟨⟨k, hk⟩, rfl⟩
    subst hp
    have hhalf : ∀ v t, FixedFrom D (update s p v) p.val t ↔
        FixedFrom D s (p.val + 1) t ∧ t p = v := by
      intro v t
      constructor
      · intro h
        refine ⟨fun c hc => ?_, by rw [h p le_rfl, update_self]⟩
        rw [h c (Nat.le_of_succ_le hc), update_of_ne fun e => by rw [e] at hc; omega]
      · rintro ⟨h, hp⟩ c hc
        by_cases e : c = p
        · rw [e, hp, update_self]
        · rw [update_of_ne e, h c (lt_of_le_of_ne hc fun e' => e (Fin.ext e'.symm))]
    have ih' : ∀ v, (∃ C' : FrontChains F (update s p v) p.val, C'.budget ≤ C.budget) →
        ∀ {d : ℤ}, 4 * d < -(F.totalWeight : ℤ) →
        AcyclicAt (codeInc R D) (fun x => CubeDegree.labelSum labelWeight x)
          (fun g => FixedFrom D s (p.val + 1) g.1 ∧ g.1 p = v) d := by
      rintro v ⟨C', hC'⟩ d hd
      have := ih (Nat.le_of_succ_le hk) (update s p v) C' (by omega) hd
      simp only [hhalf] at this
      exact this
    by_cases hcurl : C.partner (p, F.lowerRight p) = (p, F.lowerRight p + 1)
    · obtain ⟨lift, hL⟩ := exists_isSplitOff_of_partner R C hcurl
      exact (cone_fixedFrom R s p).acyclicAt_of_split hL
        (ih' false (exists_frontChains_false C) hd)
        (ih' false (exists_frontChains_false C) (by omega))
    · exact (cone_fixedFrom R s p).acyclicAt (ih' false (exists_frontChains_false C) hd)
        (ih' true (exists_frontChains_true C hcurl) hd)

/-- The arcs of a code as chains with no crossing resolved. -/
theorem exists_frontChains_start (F : D.FrontData) (s : D.State) :
    ∃ C : FrontChains F s D.numCrossings, C.budget + 4 * D.loops ≤ F.totalWeight := by
  classical
  let name : D.Dart → D.Dart := fun x => if D.dartRank x ≤ D.dartRank (D.edge x) then x else D.edge x
  have hedge : ∀ x, name (D.edge x) = name x := fun x => by
    simp only [name, D.edge_edge]
    split_ifs with h1 h2
    · exact D.dartRank_injective (le_antisymm h1 h2)
    · rfl
    · rfl
    · omega
  have hall : ∀ x, x ∈ freeDarts D D.numCrossings := fun x => mem_freeDarts.2 x.1.isLt
  refine ⟨{
    partner := D.edge
    name := name
    cusps := F.weight
    closed := ∅
    partner_mem := fun d _ => hall _
    partner_partner := fun d _ => D.edge_edge d
    partner_ne := fun d _ => D.edge_ne d
    eqvGen_name := fun x => ?_
    name_eq := fun x y h => ?_
    name_eq_iff := fun d _ d' _ => ?_
    cover := fun x => Or.inl ⟨x, hall x, rfl⟩
    cusps_partner := fun d _ => F.weight_edge d
    odd_cusps := fun d _ => F.odd_weight_iff d
    idx_lt := fun d _ h0 hr => F.lt_of_weight_eq_zero d hr h0 }, ?_⟩
  · simp only [name]
    split_ifs
    · exact EqvGen.refl _
    · exact EqvGen.rel _ _ (Or.inl rfl)
  · rcases h with h | ⟨h, -⟩
    · rw [h, hedge]
    · exact absurd h (Nat.not_le.2 x.1.isLt)
  · constructor
    · intro h
      simp only [name] at h
      split_ifs at h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, D.edge_edge])
      · exact Or.inr h.symm
      · exact Or.inl (D.edgePerm.injective h).symm
    · rintro (rfl | rfl)
      · rfl
      · exact (hedge d).symm
  · have h1 : freeDarts D D.numCrossings = Finset.univ :=
      Finset.eq_univ_iff_forall.2 hall
    have := F.two_mul_loops_le
    simp only [Chains.budget, h1, Finset.card_empty, PD.FrontData.totalWeight]
    omega

end FrontBound

end KhovanovB

namespace Diagram.PD.FrontData

open KhovanovB KhovanovB.FrontBound Function ReidemeisterII

/-- **The Khovanov bracket of a front vanishes below minus half the number of cusps**: for front
data on a code, the homology in height `i` and degree `j` is trivial as soon as four times
`j - i` is less than minus twice the number of cusps. -/
theorem subsingleton_bracketHomology {D : PD} (F : D.FrontData) (R : Type*) [CommRing R]
    (i j : ℤ) (hij : 4 * (j - i) < -(F.totalWeight : ℤ)) :
    Subsingleton (bracketHomology R D i j) := by
  classical
  obtain ⟨C, hC⟩ := exists_frontChains_start F fun _ => false
  have hF : ∀ t : D.State, FixedFrom D (fun _ => false) D.numCrossings t :=
    fun t c hc => absurd hc (Nat.not_le.2 c.isLt)
  let E := EnhancedState.equivSigma D
  have hd : ∀ (f : EnhancedState D → R) y, differential R D f y =
      matMap (codeInc R D) (fun g => f (E.symm g)) (E y) := fun f y => by
    rw [differential_apply, matMap, ← E.sum_comp]
    exact Finset.sum_congr rfl fun x _ => by
      rw [E.symm_apply_apply, codeInc, incidence_eq_planarCube D.isPlanar]
  have hdeg : ∀ x : EnhancedState D,
      CubeDegree.labelSum labelWeight (E x) = x.qDegree - x.height := fun x => by
    rw [qDegree_eq_cube, height_eq_cube]
    unfold CubeDegree.qDegree
    exact (add_sub_cancel_right _ _).symm
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun z _ => ?_)
  obtain ⟨hz1, hz2⟩ := z.2
  obtain ⟨b, hb, hb'⟩ := acyclicAt_fixedFrom R D.numCrossings le_rfl (fun _ => false) C hC hij
    (fun g => z.1 (E.symm g))
    (fun g hg => by
      obtain ⟨h1, h2⟩ := hz2 _ hg
      refine ⟨hF g.1, ?_⟩
      show CubeDegree.labelSum labelWeight g = j - i
      rw [← E.apply_symm_apply g, hdeg, h1, h2])
    (fun g _ => by
      rw [← E.apply_symm_apply g, ← hd, LinearMap.mem_ker.1 hz1]
      rfl)
  let b' : EnhancedState D → R := fun x => if x.height = i - 1 then b (E x) else 0
  refine ⟨b', fun x hx => ?_, funext fun y => ?_⟩
  · by_cases hx1 : x.height = i - 1
    · simp only [b', if_pos hx1] at hx
      have : CubeDegree.labelSum labelWeight (E x) = j - i + 1 := (hb _ hx).2
      rw [hdeg] at this
      exact ⟨hx1, by omega⟩
    · exact absurd (if_neg hx1) hx
  · show differential R D b' y = z.1 y
    by_cases hy : y.height = i
    · have e := hb' (E y) (hF _)
      rw [E.symm_apply_apply] at e
      rw [← e, hd]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [b', E.apply_symm_apply]
      split_ifs with hg
      · rfl
      · by_cases hi : codeInc R D g (E y) = 0
        · rw [hi, mul_zero, mul_zero]
        · rw [← E.apply_symm_apply g, codeInc, ← incidence_eq_planarCube D.isPlanar] at hi
          have := (incidence_ne_zero D.isPlanar (x := E.symm g) (y := y)
            fun h0 => hi (by rw [h0, Int.cast_zero])).1
          exact absurd (by omega) hg
    · have hzy : z.1 y = 0 := by
        by_contra h0
        exact hy (hz2 y h0).1
      rw [hzy, differential_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [b']
      split_ifs with hx
      · by_cases hi : incidence D x y = 0
        · rw [hi, Int.cast_zero, mul_zero]
        · have := (incidence_ne_zero D.isPlanar hi).1
          exact absurd (by omega) hy
      · rw [zero_mul]

end Diagram.PD.FrontData
