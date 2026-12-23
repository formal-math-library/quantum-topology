/-
The discs of a branch as a chain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ChainConvergence
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearBranch

/-!
# Branches as chains

The discs of a branch, in their order, are a chain of two or three discs.  Discs that converge to
them on compact sets after symmetries converge to this chain at all points.

## Main definitions

* `KnotContact.Gluing.branchRow`, `KnotContact.Gluing.branchJoint`: the discs in a row, and the
  punctures where they hang.
* `KnotContact.Gluing.branchDisc`: the disc to which a puncture belongs.

## Main results

* `KnotContact.Gluing.exists_ends_first`, `KnotContact.Gluing.exists_ends_middle`,
  `KnotContact.Gluing.exists_ends_last`: the ends of the discs.
* `KnotContact.Gluing.IsBranch.isEndDisc_row`: the discs are those of a chain.
* `KnotContact.Gluing.IsBranch.isDiscChain`, `KnotContact.Gluing.IsBranch.exists_tendstoChain`:
  convergence to this chain.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsDiscChain IsSetting IsEndDisc TendstoTarget TendstoChain
  punctured)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} {V : Cylinders ν}
  {N : Phase → Phase} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀}
  {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν}
  {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}

/-- At most one disc hangs at the middle disc. -/
theorem IsBranch.exists_equiv (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) :
    ∃ n ≤ 1, Nonempty (Fin n ≃ ι) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact ⟨0, zero_le_one, ⟨Equiv.equivOfIsEmpty _ _⟩⟩
  · have : Unique ι := ⟨⟨i⟩, fun j => h.injective ((h.last.2 i _).antisymm (h.last.2 j _))⟩
    exact ⟨1, le_rfl, ⟨Equiv.ofUnique _ _⟩⟩

/-- The disc to which a puncture belongs, when the last one has a number. -/
def branchDisc {n : ℕ} (τ : Fin n ≃ ι) (p₀ : Fin k₀) (p : ι → Fin k₁) (k' : ι → ℕ) :
    BranchIndex p₀ p k' → Fin (n + 1 + 1) :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun x => (τ.symm x.1).succ.succ)

/-- This is its number. -/
theorem val_branchDisc {n : ℕ} (hn : n ≤ 1) (τ : Fin n ≃ ι) (z : BranchIndex p₀ p k') :
    (branchDisc τ p₀ p k' z : ℕ) = branchLevel p₀ p k' z := by
  rcases z with z | z | z
  · rfl
  · rfl
  · simp [branchDisc, branchLevel]
    lia

section

variable {κ : Type*} {n : ℕ} {τ : Fin n ≃ ι} (J : κ ≃ BranchIndex p₀ p k')

/-- The ends of the first disc. -/
theorem exists_ends_first : ∃ ψ : Fin k₀ ≃
    {x // branchDisc τ p₀ p k' (J x) = 0} ⊕ {i : Fin (n + 1) // i.castSucc = 0},
    ∀ {α : Type} (f : κ → α) (g : Fin (n + 1) → α) (u : Fin k₀ → α), u p₀ = g 0 →
      (∀ i : {j // j ≠ p₀}, u i = f (J.symm (.inl i))) → ∀ i,
        Sum.elim (fun x : {x // branchDisc τ p₀ p k' (J x) = 0} => f x)
          (fun i : {i : Fin (n + 1) // i.castSucc = 0} => g i) (ψ i) = u i := by
  let φ (i : Fin k₀) :
      {x // branchDisc τ p₀ p k' (J x) = 0} ⊕ {i : Fin (n + 1) // i.castSucc = 0} :=
    if h : i = p₀ then .inr ⟨0, rfl⟩ else .inl ⟨J.symm (.inl ⟨i, h⟩), by simp [branchDisc]⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun i i' h => ?_, ?_⟩
    · by_cases h1 : i = p₀ <;> by_cases h2 : i' = p₀
      · exact h1.trans h2.symm
      · simp [φ, h1, h2] at h
      · simp [φ, h1, h2] at h
      · simpa [φ, h1, h2] using h
    · rintro (⟨x, hx⟩ | ⟨i, hi⟩)
      · rcases hJ : J x with i | i | i
        · exact ⟨i, by simp [φ, i.2, ← hJ]⟩
        · simp [hJ, branchDisc] at hx
        · simp [hJ, branchDisc] at hx
      · obtain rfl : i = 0 := Fin.castSucc_injective _ hi
        exact ⟨p₀, by simp [φ]⟩
  refine ⟨.ofBijective φ hφ, fun f g u h1 h2 i => ?_⟩
  by_cases h : i = p₀
  · simp [φ, h, h1]
  · simp [φ, h, h2 ⟨i, h⟩]

/-- The ends of the middle disc. -/
theorem exists_ends_middle (hp : p.Injective) (hn : n ≤ 1) : ∃ ψ : Fin k₁ ≃
    {x // branchDisc τ p₀ p k' (J x) = 1} ⊕ {i : Fin (n + 1) // i.castSucc = 1},
    ∀ {α : Type} (f : κ → α) (g : Fin (n + 1) → α) (u : Fin k₁ → α),
      (∀ i, u (p (τ i)) = g i.succ) → (∀ i : {j // j ∉ range p}, u i = f (J.symm (.inr (.inl i)))) →
        ∀ i, Sum.elim (fun x : {x // branchDisc τ p₀ p k' (J x) = 1} => f x)
          (fun i : {i : Fin (n + 1) // i.castSucc = 1} => g i) (ψ i) = u i := by
  classical
  have h0 (i : Fin n) : i.succ.castSucc = 1 := by
    ext
    simp
    lia
  let φ (i : Fin k₁) :
      {x // branchDisc τ p₀ p k' (J x) = 1} ⊕ {i : Fin (n + 1) // i.castSucc = 1} :=
    if h : i ∈ range p then .inr ⟨(τ.symm h.choose).succ, h0 _⟩ else
      .inl ⟨J.symm (.inr (.inl ⟨i, h⟩)), by simp [branchDisc]⟩
  have h1 (i : Fin n) : φ (p (τ i)) = .inr ⟨i.succ, h0 i⟩ := by
    have h2 : p (τ i) ∈ range p := ⟨_, rfl⟩
    have h3 : h2.choose = τ i := hp h2.choose_spec
    simp only [φ, dif_pos h2, h3, Equiv.symm_apply_apply]
  have h2 (i : {j // j ∉ range p}) :
      φ i = .inl ⟨J.symm (.inr (.inl i)), by simp [branchDisc]⟩ := dif_neg i.2
  have h3 (i : Fin k₁) : (∃ l, i = p (τ l)) ∨ ∃ j : {j // j ∉ range p}, i = j := by
    by_cases h : i ∈ range p
    · obtain ⟨l, rfl⟩ := h
      exact .inl ⟨τ.symm l, by simp⟩
    · exact .inr ⟨⟨i, h⟩, rfl⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun i i' h => ?_, ?_⟩
    · obtain ⟨l, rfl⟩ | ⟨j, rfl⟩ := h3 i <;> obtain ⟨l', rfl⟩ | ⟨j', rfl⟩ := h3 i'
      · rw [h1, h1] at h
        exact congrArg (fun l => p (τ l)) (by simpa using h)
      · simp [h1, h2] at h
      · simp [h1, h2] at h
      · rw [h2, h2] at h
        exact congrArg Subtype.val (by simpa using h)
    · rintro (⟨x, hx⟩ | ⟨i, hi⟩)
      · rcases hJ : J x with i | i | i
        · simp [hJ, branchDisc] at hx
        · refine ⟨i, ?_⟩
          rw [h2]
          simp [← hJ]
        · simp [hJ, branchDisc, Fin.ext_iff] at hx
      · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (fun h : i = 0 => by simp [h] at hi)
        exact ⟨_, h1 l⟩
  refine ⟨.ofBijective φ hφ, fun f g u h4 h5 i => ?_⟩
  obtain ⟨l, rfl⟩ | ⟨j, rfl⟩ := h3 i
  · simp [h1, h4]
  · simp [h2, h5]

/-- The ends of a disc that hangs at the middle disc. -/
theorem exists_ends_last (hn : n ≤ 1) (l : Fin n) : ∃ ψ : Fin (k' (τ l)) ≃
    {x // branchDisc τ p₀ p k' (J x) = l.succ.succ} ⊕
      {i : Fin (n + 1) // i.castSucc = l.succ.succ},
    ∀ {α : Type} (f : κ → α) (g : Fin (n + 1) → α) (u : Fin (k' (τ l)) → α),
      (∀ i, u i = f (J.symm (.inr (.inr ⟨τ l, i⟩)))) →
        ∀ i, Sum.elim (fun x : {x // branchDisc τ p₀ p k' (J x) = l.succ.succ} => f x)
          (fun i : {i : Fin (n + 1) // i.castSucc = l.succ.succ} => g i) (ψ i) = u i := by
  let φ (i : Fin (k' (τ l))) : {x // branchDisc τ p₀ p k' (J x) = l.succ.succ} ⊕
      {i : Fin (n + 1) // i.castSucc = l.succ.succ} :=
    .inl ⟨J.symm (.inr (.inr ⟨τ l, i⟩)), by simp [branchDisc]⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun i i' h => by simpa [φ] using h, ?_⟩
    rintro (⟨x, hx⟩ | ⟨i, hi⟩)
    · rcases hJ : J x with i | i | ⟨i, j⟩
      · simp [hJ, branchDisc, Fin.ext_iff] at hx
      · simp [hJ, branchDisc, Fin.ext_iff] at hx
      · obtain rfl : i = τ l := by simpa [hJ, branchDisc, Equiv.symm_apply_eq] using hx
        exact ⟨j, by simp [φ, ← hJ]⟩
    · simp [Fin.ext_iff] at hi
      lia
  refine ⟨.ofBijective φ hφ, fun f g u h1 i => ?_⟩
  simp [φ, h1]

end

/-- The ends of a disc, listed in another way. -/
theorem isEndDisc_of_equiv {κ κ' : Type*} {a : κ → ℝ} {e : κ → ν} {w : ℂ → Phase}
    (h : IsEndDisc T L R V a c e w) (ψ : κ ≃ κ') {a' : κ' → ℝ} {e' : κ' → ν}
    (ha : ∀ i, a' (ψ i) = a i) (he : ∀ i, e' (ψ i) = e i) : IsEndDisc T L R V a' c e' w := by
  have h1 := h.comp_equiv ψ.symm
  simp only [← ha, ← he, ψ.apply_symm_apply] at h1
  exact h1

/-- The discs of a branch in a row. -/
def branchRow {α : Type*} {n : ℕ} (τ : Fin n ≃ ι) (x₀ x₁ : α) (x : ι → α) : Fin (n + 1 + 1) → α :=
  Fin.cons x₀ (Fin.cons x₁ fun l => x (τ l))

/-- What the discs of a branch have at the punctures where other discs hang. -/
def branchJoint {α : Type*} {n : ℕ} (τ : Fin n ≃ ι) (p₀ : Fin k₀) (p : ι → Fin k₁) (x₀ : Fin k₀ → α)
    (x₁ : Fin k₁ → α) : Fin (n + 1) → α :=
  Fin.cons (x₀ p₀) fun l => x₁ (p (τ l))

/-- Other discs hang at the last punctures. -/
theorem IsBranch.branchPoint_lt (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) {n : ℕ}
    (hn : n ≤ 1) {τ : Fin n ≃ ι} {z : BranchIndex p₀ p k'} {i : Fin (n + 1)}
    (hz : branchDisc τ p₀ p k' z = i.castSucc) :
    branchPoint D₀ D₁ E p₀ p z < branchJoint τ p₀ p D₀.point D₁.point i := by
  rcases z with l | l | l
  · obtain rfl : i = 0 := Fin.castSucc_injective _ (by simpa [branchDisc] using hz.symm)
    exact h.strictMono.1 ((h.last.1 l).lt_of_ne l.2)
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h1 : i = 0 => by simp [branchDisc, h1] at hz
    exact h.strictMono.2.1 ((h.last.2 _ _).lt_of_ne fun h1 => l.2 ⟨_, h1.symm⟩)
  · simp [branchDisc, Fin.ext_iff] at hz
    lia

/-- **The discs of a branch are those of a chain.** -/
theorem IsBranch.isEndDisc_row (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) {κ : Type*}
    {n : ℕ} (hn : n ≤ 1) (τ : Fin n ≃ ι) (J : κ ≃ BranchIndex p₀ p k') (l : Fin (n + 1 + 1)) :
    branchRow τ D₀.target D₁.target (fun i => (E i).target) l ∈ 𝒯 ∧
      IsEndDisc (branchRow τ D₀.target D₁.target (fun i => (E i).target) l) L R V
        (Sum.elim (fun x : {x // branchDisc τ p₀ p k' (J x) = l} => branchPoint D₀ D₁ E p₀ p (J x))
          fun i : {i : Fin (n + 1) // i.castSucc = l} =>
            branchJoint τ p₀ p D₀.point D₁.point i)
        ((Fin.cons c (branchJoint τ p₀ p e₀ e₁) : Fin (n + 1 + 1) → ν) l)
        (Sum.elim (fun x : {x // branchDisc τ p₀ p k' (J x) = l} => branchEnds p₀ p e₀ e₁ e' (J x))
          fun i : {i : Fin (n + 1) // i.castSucc = l} => branchJoint τ p₀ p e₀ e₁ i)
        (branchRow τ D₀.map D₁.map (fun i => (E i).map) l) := by
  refine Fin.cases ?_ (Fin.cases ?_ fun l => ?_) l
  · obtain ⟨ψ, hψ⟩ := exists_ends_first (τ := τ) J
    exact ⟨h.mem.2.1, isEndDisc_of_equiv h.isEndDisc ψ
      (hψ (fun x => branchPoint D₀ D₁ E p₀ p (J x)) _ _ rfl fun i => by simp [branchPoint])
      (hψ (fun x => branchEnds p₀ p e₀ e₁ e' (J x)) _ _ rfl fun i => by simp [branchEnds])⟩
  · obtain ⟨ψ, hψ⟩ := exists_ends_middle (τ := τ) J h.injective hn
    exact ⟨h.mem.2.2.1, isEndDisc_of_equiv h.isEndDisc_middle ψ
      (hψ (fun x => branchPoint D₀ D₁ E p₀ p (J x)) _ _ (fun _ => rfl) fun _ => by
        simp [branchPoint])
      (hψ (fun x => branchEnds p₀ p e₀ e₁ e' (J x)) _ _ (fun _ => rfl) fun _ => by
        simp [branchEnds])⟩
  · obtain ⟨ψ, hψ⟩ := exists_ends_last (τ := τ) J hn l
    exact ⟨h.mem.2.2.2 _, isEndDisc_of_equiv (h.isEndDisc_last _) ψ
      (hψ (fun x => branchPoint D₀ D₁ E p₀ p (J x)) _ _ fun i => by simp [branchPoint])
      (hψ (fun x => branchEnds p₀ p e₀ e₁ e' (J x)) _ _ fun i => by simp [branchEnds])⟩

/-- The targets of the discs are limits, as the necks get longer. -/
theorem IsBranch.tendstoTarget_row (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) {n : ℕ}
    (τ : Fin n ≃ ι) {r c' : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hc : (∀ m, c' m = 0) ∨ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T) (l : Fin (n + 1 + 1)) :
    TendstoTarget (fun m => T.scale (branchRow τ (Real.exp (c' m)) (Real.exp (c' m + σ * r m))
      (fun _ => Real.exp (c' m)) l)⁻¹)
      (branchRow τ D₀.target D₁.target (fun i => (E i).target) l) := by
  have h1 {T' : Target} (hT : T.IsSame T') :
      TendstoTarget (fun m => T.scale (Real.exp (c' m))⁻¹) T' :=
    Target.tendstoTarget_of_isSame fun m => hc.elim
      (fun hc => by simpa [hc, Target.scale_one] using hT)
      fun hc => (hc _ (inv_pos.2 (Real.exp_pos _))).trans hT
  refine Fin.cases (h1 h.isSame.1) (Fin.cases ?_ fun l => h1 (h.isSame.2 _)) l
  change TendstoTarget (fun m => T.scale (Real.exp (c' m + σ * r m))⁻¹) D₁.target
  rcases hc with hc | hc
  · simp only [hc, zero_add, ← Real.exp_neg]
    obtain ⟨b, -, rfl | ⟨rfl, -⟩, hb⟩ := h.isBelow
    · have h2 (t : ℝ) (x) (hx : x ∈ punctured) := hb t x hx (by simpa using (Real.exp_pos t).le)
      exact Target.tendstoTarget_of_isSame fun m =>
        ⟨fun x hx => (h2 _ x hx).1, fun x hx => (h2 _ x hx).2⟩
    · simpa using hb.tendstoTarget hr
  · exact Target.tendstoTarget_of_isSame fun m =>
      (hc _ (inv_pos.2 (Real.exp_pos _))).trans (h.isSame_middle hc)

section

variable (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
  (hV : IsSetting 𝒯 L R V) {κ : Type*} [Finite κ] {n : ℕ} (hn : n ≤ 1) (τ : Fin n ≃ ι)
  (J : κ ≃ BranchIndex p₀ p k') {e : κ → ν} (he : ∀ x, e x = branchEnds p₀ p e₀ e₁ e' (J x))
  {y : ℕ → κ → ℝ} {w : ℕ → ℂ → Phase} (hw : ∀ m, IsEndDisc T L R V (y m) c e (w m))
  (hy : ∀ m x x', (branchLevel p₀ p k' (J x) < branchLevel p₀ p k' (J x') ∨
    branchLevel p₀ p k' (J x) = branchLevel p₀ p k' (J x') ∧
      branchPoint D₀ D₁ E p₀ p (J x) < branchPoint D₀ D₁ E p₀ p (J x')) → y m x < y m x')
  {r c' a₀ b₀ a₁ b₁ : ℕ → ℝ} {a' b' : ℕ → ι → ℝ} (hr : Tendsto r atTop atTop)
  (hc : (∀ m, c' m = 0) ∨ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T)
  (hD₀ : TendstoLocallyUniformlyOn (fun m z => scaleFibre (Real.exp (c' m))
    (w m (b₀ m + Real.exp (a₀ m) * z))) D₀.map atTop {z | 0 < z.im})
  (hD₁ : TendstoLocallyUniformlyOn (fun m z => scaleFibre (Real.exp (c' m + σ * r m))
    (w m (b₁ m + Real.exp (a₁ m) * z))) D₁.map atTop {z | 0 < z.im})
  (hE : ∀ i, TendstoLocallyUniformlyOn (fun m z => scaleFibre (Real.exp (c' m))
    (w m (b' m i + Real.exp (a' m i) * z))) (E i).map atTop {z | 0 < z.im})
  (ha : Tendsto (fun m => a₁ m - a₀ m) atTop atBot)
  (hb : Tendsto (fun m => Real.exp (-a₀ m) * (b₁ m - b₀ m)) atTop (𝓝 (D₀.point p₀)))
  (hab : ∀ i, Tendsto (fun m => a' m i - a₁ m) atTop atBot ∧
    Tendsto (fun m => Real.exp (-a₁ m) * (b' m i - b₁ m)) atTop (𝓝 (D₁.point (p i))))

include h hn he hw hy hr hc hD₀ hD₁ hE ha hb hab

omit [Finite κ] in
/-- **Discs that converge to a branch** converge to its chain of discs on compact sets.  The discs
`w m` are seen in the coordinates `b₀ m + exp (a₀ m) * z` of `D₀`, and so on. -/
theorem IsBranch.isDiscChain : IsDiscChain 𝒯 L R V (fun x => branchDisc τ p₀ p k' (J x))
    (fun _ => T) y w c e (branchRow τ D₀.target D₁.target fun i => (E i).target)
    (fun x => branchPoint D₀ D₁ E p₀ p (J x)) (branchJoint τ p₀ p D₀.point D₁.point)
    (branchJoint τ p₀ p e₀ e₁) (branchRow τ D₀.map D₁.map fun i => (E i).map)
    (fun m => branchRow τ (b₀ m) (b₁ m) (b' m))
    (fun m => branchRow τ (Real.exp (a₀ m)) (Real.exp (a₁ m)) fun i => Real.exp (a' m i))
    fun m => branchRow τ (Real.exp (c' m)) (Real.exp (c' m + σ * r m)) fun _ =>
      Real.exp (c' m) := by
  obtain rfl := funext he
  have h0 {α : Type} (x₀ x₁ : α) (x : ι → α) (l : Fin n) :
      branchRow τ x₀ x₁ x l.succ.castSucc = x₁ := by
    have h1 : l.succ.castSucc = 1 := by
      ext
      simp
      lia
    rw [h1]
    rfl
  exact {
    mem _ := h.mem.1
    isEndDisc := hw
    mem_part l := (h.isEndDisc_row hn τ J l).1
    isEndDisc_part l := (h.isEndDisc_row hn τ J l).2
    tendsto_part := h.tendstoTarget_row τ hr hc
    lt_joint i x := h.branchPoint_lt hn
    lt m x x' hx := hy m x x' <| by
      simpa only [← val_branchDisc hn τ, Fin.val_fin_lt, Fin.val_inj] using hx
    unit_pos m := Fin.cases (Real.exp_pos _) (Fin.cases (Real.exp_pos _) fun _ => Real.exp_pos _)
    factor_pos m := Fin.cases (Real.exp_pos _) (Fin.cases (Real.exp_pos _) fun _ => Real.exp_pos _)
    tendsto_centre := by
      refine Fin.cases (hb.congr fun m => ?_) fun l => ?_
      · rw [Real.exp_neg, inv_mul_eq_div]
        rfl
      · simp only [h0]
        refine (hab (τ l)).2.congr fun m => ?_
        rw [Real.exp_neg, inv_mul_eq_div]
        rfl
    tendsto_unit := by
      refine Fin.cases ((Real.tendsto_exp_atBot.comp ha).congr fun m => Real.exp_sub _ _)
        fun l => ?_
      simp only [h0]
      exact (Real.tendsto_exp_atBot.comp (hab (τ l)).1).congr fun m => Real.exp_sub _ _
    conv := Fin.cases hD₀ (Fin.cases hD₁ fun l => hE _) }

include hV in
/-- Discs that converge to a branch converge to its chain of discs at all points. -/
theorem IsBranch.exists_tendstoChain :
    ∃ ρ, TendstoChain (fun x => branchDisc τ p₀ p k' (J x)) y w
      (fun x => branchPoint D₀ D₁ E p₀ p (J x)) (branchJoint τ p₀ p D₀.point D₁.point)
      (branchRow τ D₀.map D₁.map fun i => (E i).map) (fun m => branchRow τ (b₀ m) (b₁ m) (b' m))
      (fun m => branchRow τ (Real.exp (a₀ m)) (Real.exp (a₁ m)) fun i => Real.exp (a' m i))
      (fun m => branchRow τ (Real.exp (c' m)) (Real.exp (c' m + σ * r m)) fun _ => Real.exp (c' m))
      ρ :=
  ⟨_, (h.isDiscChain hn τ J he hw hy hr hc hD₀ hD₁ hE ha hb hab).tendstoChain hV⟩

end

end KnotContact.Gluing
