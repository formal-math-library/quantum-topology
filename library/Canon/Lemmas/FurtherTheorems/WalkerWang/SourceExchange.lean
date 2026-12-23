/-
Exchange of two strings that start side by side.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathPlaquettes

/-!
# Strings that start side by side

Two strings leave an edge side by side and end apart. Behind this edge neither of them passes, so
their tensors there are those of the ends of strings. The products of the strings in the two orders
differ by the exchange of their junctions on this edge.

## Main definitions

* `FurtherTheorems.WalkerWang.endConfig`: the labels at a vertex at which strings end.
* `FurtherNotions.BoundaryStrings.StringPath.endBond`: the junctions in which a string ends.

## Main results

* `FurtherTheorems.WalkerWang.sum_mulTensor_of_ends`: the exchange at a vertex at which both end.
* `FurtherNotions.BoundaryStrings.SurfacePath.layOp_mul_layOp`: the exchange of the strings.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherNotions.WalkerWang

namespace FurtherTheorems.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] {Γ : CombinatorialMapB D V E F}

section Ends

variable {v : V}

/-- The local configuration after strings end on legs of a vertex in the junctions `m`: such a leg
takes the new label that the junction shows, where `a` tells the sense of the string. -/
def endConfig (a : {d // Γ.vert d = v} → Bool)
    (m : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) (ℓ : T.LocalConfig Γ v) :
    T.LocalConfig Γ v :=
  (fun d => (m d).elim (ℓ.1 d) (junctionNew (a d)), ℓ.2)

/-- The product of two strings at a vertex that none of them passes. -/
theorem mulTensor_of_ends {τ σ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ}
    {a a' : {d // Γ.vert d = v} → Bool}
    {m m' : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (hτ : ∀ ℓ' ℓ g, τ v ℓ' ℓ g = if g = m ∧ ℓ' = endConfig a m ℓ then 1 else 0)
    (hσ : ∀ ℓ' ℓ g, σ v ℓ' ℓ g = if g = m' ∧ ℓ' = endConfig a' m' ℓ then 1 else 0)
    (ℓ'' ℓ : T.LocalConfig Γ v)
    (Y : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ σ τ v ℓ'' ℓ Y =
      if Y = (fun d => (m' d, m d)) ∧ ℓ'' = endConfig a' m' (endConfig a m ℓ) then 1 else 0 := by
  rw [mulTensor, Finset.sum_eq_single (endConfig a m ℓ)]
  · simp only [hτ, hσ, mul_ite, mul_one, mul_zero, ← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [funext_iff, Prod.ext_iff, forall_and]
    tauto
  · exact fun ℓ' _ h => mul_eq_zero_of_right _ ((hτ _ _ _).trans (if_neg fun h' => h h'.2))
  · simp

variable [DecidableEq E] {S : Finset E} {X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
  (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}

omit [DecidableEq D] [DecidableEq V] in
/-- At the end of an edge with one string at most there is nothing to exchange. -/
theorem exchangeSlot_of_none {k j : Option (Σ a b c, T.V a b c)} (h : j = none ∨ k = none) (d : D)
    (z : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    exchangeSlot Γ S X d (k, j) z = if z = (j, k) then 1 else 0 := by
  rcases h with rfl | rfl
  · cases k <;> rfl
  · cases j <;> rfl

/-- Two strings that end at different darts of a vertex that none of them passes. -/
theorem mulTensor_of_disjoint_ends {τ σ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ}
    {a a' : {d // Γ.vert d = v} → Bool}
    {m m' : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (hτ : ∀ ℓ' ℓ g, τ v ℓ' ℓ g = if g = m ∧ ℓ' = endConfig a m ℓ then 1 else 0)
    (hσ : ∀ ℓ' ℓ g, σ v ℓ' ℓ g = if g = m' ∧ ℓ' = endConfig a' m' ℓ then 1 else 0)
    (hd : ∀ d, m d = none ∨ m' d = none) (ℓ'' ℓ : T.LocalConfig Γ v)
    (Z : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ τ σ v ℓ'' ℓ Z =
      ∑ Y, mulTensor Γ σ τ v ℓ'' ℓ Y * ∏ d, exchangeSlot Γ S X d.1 (Y d) (Z d) := by
  have hE : endConfig a m (endConfig a' m' ℓ) = endConfig a' m' (endConfig a m ℓ) := by
    refine Prod.ext (funext fun d => ?_) rfl
    rcases hd d with h | h <;> simp [endConfig, h]
  rw [Finset.sum_eq_single fun d => (m' d, m d)]
  · rw [mulTensor_of_ends hσ hτ, mulTensor_of_ends hτ hσ, hE, Finset.prod_congr rfl fun d _ =>
      exchangeSlot_of_none (hd d) d.1 (Z d), Finset.prod_boole]
    simp [funext_iff, ite_and]
  · exact fun Y _ hY => mul_eq_zero_of_left
      ((mulTensor_of_ends hτ hσ _ _ _).trans (if_neg fun h => hY h.1)) _
  · simp

/-- **Two strings that start side by side** are exchanged at their source. They end at the dart `f`
of a vertex that none of them passes, with the junctions `φ` and `ψ`, and at other darts of it at
most one of them ends. -/
theorem sum_mulTensor_of_ends {τ σ : (Σ a b c, T.V a b c) → ∀ v, T.LocalConfig Γ v →
      T.LocalConfig Γ v → ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ}
    {a a' : {d // Γ.vert d = v} → Bool}
    {m m' : (Σ a b c, T.V a b c) → {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (hτ : ∀ ψ ℓ' ℓ g, τ ψ v ℓ' ℓ g = if g = m ψ ∧ ℓ' = endConfig a (m ψ) ℓ then 1 else 0)
    (hσ : ∀ φ ℓ' ℓ g, σ φ v ℓ' ℓ g = if g = m' φ ∧ ℓ' = endConfig a' (m' φ) ℓ then 1 else 0)
    {f : {d // Γ.vert d = v}} (hf : Γ.edge f.1 ∈ S) (hm : ∀ ψ, m ψ f = some ψ)
    (hm' : ∀ φ, m' φ f = some φ) (hmf : ∀ ψ ψ' d, d ≠ f → m ψ d = m ψ' d)
    (hmf' : ∀ φ φ' d, d ≠ f → m' φ d = m' φ' d)
    (hd : ∀ ψ φ d, d ≠ f → m ψ d = none ∨ m' φ d = none)
    (hX : ∀ φ ψ z, X f.1 (φ, ψ) z ≠ 0 → junctionNew (a' f) φ = junctionNew (a f) z.1)
    (φ ψ : Σ a b c, T.V a b c) (ℓ'' ℓ : T.LocalConfig Γ v)
    (Z : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    ∑ z, X f.1 (φ, ψ) z * mulTensor Γ (τ z.1) (σ z.2) v ℓ'' ℓ Z =
      ∑ Y, mulTensor Γ (σ φ) (τ ψ) v ℓ'' ℓ Y * ∏ d, exchangeSlot Γ S X d.1 (Y d) (Z d) := by
  have hR : ∑ Y, mulTensor Γ (σ φ) (τ ψ) v ℓ'' ℓ Y * ∏ d, exchangeSlot Γ S X d.1 (Y d) (Z d) =
      if ℓ'' = endConfig a' (m' φ) (endConfig a (m ψ) ℓ) then
        ∏ d, exchangeSlot Γ S X d.1 (m' φ d, m ψ d) (Z d) else 0 := by
    rw [Finset.sum_eq_single fun d => (m' φ d, m ψ d)]
    · rw [mulTensor_of_ends (hτ ψ) (hσ φ)]
      simp
    · exact fun Y _ hY => mul_eq_zero_of_left
        ((mulTensor_of_ends (hτ ψ) (hσ φ) _ _ _).trans (if_neg fun h => hY h.1)) _
    · simp
  have hP : ∏ d, exchangeSlot Γ S X d.1 (m' φ d, m ψ d) (Z d) =
      exchangeSlot Γ S X f.1 (some φ, some ψ) (Z f) *
        if ∀ d ≠ f, Z d = (m ψ d, m' φ d) then 1 else 0 := by
    rw [Fintype.prod_eq_mul_prod_compl f, hm, hm', Finset.prod_congr rfl fun d hdf =>
      exchangeSlot_of_none (hd ψ φ d (by simpa using hdf)) d.1 (Z d), Finset.prod_boole]
    simp
  have hE : ∀ z, X f.1 (φ, ψ) z ≠ 0 → endConfig a (m z.1) (endConfig a' (m' z.2) ℓ) =
      endConfig a' (m' φ) (endConfig a (m ψ) ℓ) := by
    intro z hz
    refine Prod.ext (funext fun d => ?_) rfl
    by_cases hdf : d = f
    · subst hdf
      simp only [endConfig, hm, hm', Option.elim_some]
      exact (hX φ ψ z hz).symm
    · simp only [endConfig, hmf _ ψ d hdf, hmf' _ φ d hdf]
      rcases hd ψ φ d hdf with h | h <;> simp [h]
  have hL : ∀ z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c),
      mulTensor Γ (τ z.1) (σ z.2) v ℓ'' ℓ Z ≠ 0 → Z f = (some z.1, some z.2) := by
    intro z hz
    rw [mulTensor_of_ends (hσ z.2) (hτ z.1)] at hz
    rw [(ite_ne_right_iff.1 hz).1.1]
    exact Prod.ext (hm _) (hm' _)
  rw [hR, hP]
  by_cases hZ : ∃ z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c), Z f = (some z.1, some z.2)
  · obtain ⟨z, hZ⟩ := hZ
    rw [Finset.sum_eq_single z, mulTensor_of_ends (hσ z.2) (hτ z.1), hZ, exchangeSlot, if_pos hf]
    · by_cases hz : X f.1 (φ, ψ) z = 0
      · simp [hz]
      · have hi : Z = (fun d => (m z.1 d, m' z.2 d)) ↔ ∀ d ≠ f, Z d = (m ψ d, m' φ d) := by
          refine ⟨fun h d hdf => ?_, fun h => funext fun d => ?_⟩
          · rw [h]
            exact Prod.ext (hmf _ ψ d hdf) (hmf' _ φ d hdf)
          · by_cases hdf : d = f
            · rw [hdf, hZ, hm, hm']
            · rw [h d hdf]
              exact Prod.ext (hmf ψ _ d hdf) (hmf' φ _ d hdf)
        rw [hE _ hz, ← mul_ite_zero, ← ite_and, if_congr (and_congr_left' hi) rfl rfl]
        exact congrArg _ (if_congr and_comm rfl rfl)
    · exact fun z' _ hz' => mul_eq_zero_of_right _ (by_contra fun h => hz' (by
        simpa [Prod.ext_iff, eq_comm] using (hL z' h).symm.trans hZ))
    · simp
  · rw [Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ (by_contra fun h => hZ ⟨z, hL z h⟩)]
    have : exchangeSlot Γ S X f.1 (some φ, some ψ) (Z f) = 0 := by
      by_contra h
      have h1 := isSome_of_exchangeSlot_ne_zero h
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h1.1
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h1.2
      exact hZ ⟨(j, k), Prod.ext hj hk⟩
    simp [this]

end Ends

/-- A network whose tensor at one vertex is a linear combination. -/
theorem tensorNetwork_eq_sum [Fintype V] [Fintype E] [DecidableEq E]
    {b : {dir : E → D // Γ.IsBranching dir}} {β ι : Type*} [Fintype β] [Fintype ι]
    {τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ}
    {σ : ι → ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ} {v₀ : V}
    (h : ∀ i v, v ≠ v₀ → σ i v = τ v) {c : ι → ℂ}
    (h₀ : ∀ ℓ' ℓ g, τ v₀ ℓ' ℓ g = ∑ i, c i * σ i v₀ ℓ' ℓ g) :
    tensorNetwork Γ b τ = ∑ i, c i • tensorNetwork Γ b (σ i) := by
  simp only [tensorNetwork, ← map_smul, ← map_sum]
  congr 1
  ext c' c''
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Fintype.prod_eq_mul_prod_compl v₀, h₀, Finset.sum_mul, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg _ (Finset.prod_congr rfl fun v hv =>
    ?_))
  rw [h i v (by simpa using hv)]

omit [DecidableEq V] in
/-- Behind an edge that is directed along a string the string runs along the branching. -/
theorem runsAlong_false_flip {b : {dir : E → D // Γ.IsBranching dir}} {d : D}
    (hb : b.1 (Γ.edge d) ≠ d) : runsAlong Γ b false (Γ.flip d) = true := by
  rw [← Bool.not_true, runsAlong_flip, runsAlong, decide_eq_false hb]
  rfl

/-- **The exchange of two strings that start side by side** behind the vertex `v₀`. -/
theorem tensorNetwork_mulTensor_eq_sum [Fintype V] [Fintype E] [DecidableEq E]
    {b : {dir : E → D // Γ.IsBranching dir}} {mid : E → Bool → ℕ} {corner : D → ℕ} (B : T.Braiding)
    {s t : M} {P P' : Set (Bool × Γ.SidePoint mid corner)} (hP : IsTrack P) (hP' : IsTrack P')
    (hne : ∀ p ∈ P, ∀ p' ∈ P', p.2 ≠ p'.2)
    {τ σ : (Σ a b c, T.V a b c) → ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ} {v₀ : V} {φ ψ : Σ a b c, T.V a b c}
    (hτ : ∀ ψ', ∀ v ≠ v₀, τ ψ' v = τ ψ v) (hσ : ∀ φ', ∀ v ≠ v₀, σ φ' v = σ φ v)
    (hg : ∀ e, ∃ d, Γ.edge d = e ∧ ∀ ℓ' ℓ g, mulTensor Γ (σ φ) (τ ψ) (Γ.vert d) ℓ' ℓ g ≠ 0 →
      ∀ k j, g ⟨d, rfl⟩ = (some k, some j) → ∃ p ∈ P, ∃ p' ∈ P', p.2.1 = d ∧ p'.2.1 = d ∧
        k.1 = t ∧ j.1 = s ∧
          junctionOld (runsAlong Γ b p'.1 d) k = junctionNew (runsAlong Γ b p.1 d) j)
    {c : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    (h₀ : ∀ ℓ' ℓ Z, ∑ z, c z * mulTensor Γ (τ z.1) (σ z.2) v₀ ℓ' ℓ Z =
      ∑ Y, mulTensor Γ (σ φ) (τ ψ) v₀ ℓ' ℓ Y *
        ∏ d, exchangeSlot Γ Finset.univ (trackExchange B b s t P P') d.1 (Y d) (Z d))
    (h : ∀ v ≠ v₀, ∀ ℓ' ℓ Z, mulTensor Γ (τ ψ) (σ φ) v ℓ' ℓ Z =
      ∑ Y, mulTensor Γ (σ φ) (τ ψ) v ℓ' ℓ Y *
        ∏ d, exchangeSlot Γ Finset.univ (trackExchange B b s t P P') d.1 (Y d) (Z d)) :
    tensorNetwork Γ b (mulTensor Γ (σ φ) (τ ψ)) =
      ∑ z, c z • tensorNetwork Γ b (mulTensor Γ (τ z.1) (σ z.2)) := by
  let Θ (v : V) (ℓ' ℓ : T.LocalConfig Γ v) (Z : {d // Γ.vert d = v} →
      Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) : ℂ :=
    if v = v₀ then ∑ z, c z * mulTensor Γ (τ z.1) (σ z.2) v ℓ' ℓ Z
    else mulTensor Γ (τ ψ) (σ φ) v ℓ' ℓ Z
  rw [← tensorNetwork_eq_sum (v₀ := v₀) (τ := Θ) (σ := fun z => mulTensor Γ (τ z.1) (σ z.2))
    (c := c)]
  · refine (tensorNetwork_eq_of_trackExchange B hP hP' hne hg fun v ℓ' ℓ Z => ?_).symm
    by_cases hv : v = v₀
    · subst hv
      exact (if_pos rfl).trans (h₀ ℓ' ℓ Z)
    · exact (if_neg hv).trans (h v hv ℓ' ℓ Z)
  · intro z v hv
    funext ℓ' ℓ Z
    simp only [Θ, if_neg hv, mulTensor, hτ _ v hv, hσ _ v hv]
  · exact fun ℓ' ℓ Z => if_pos rfl

end FurtherTheorems.WalkerWang

open FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] {Γ : CombinatorialMapB D V E F} {Q : Type*}
  {K : PlaquetteCurves Γ Q} {C : StringPath K}

/-- The junction in which a string ends at a dart: `ψ'` at its target and `ψ` at its source. -/
def endBond (C : StringPath K) (ψ' ψ : Σ a b c, T.V a b c) (d : D) : Option (Σ a b c, T.V a b c) :=
  if d = C.stop.1 then some ψ' else if d = Γ.flip C.start.1 then some ψ else none

/-- The tensor of a string at a vertex that it does not pass. -/
theorem tensor_of_notMem (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) (s : M)
    (ψ' ψ : Σ a b c, T.V a b c) {v : V} (hv : v ∉ C.vertices) (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) :
    C.tensor T B b s (fun d j => j = if d = C.stop.1 then ψ' else ψ) v ℓ' ℓ g =
      if g = (fun d => C.endBond ψ' ψ d.1) ∧
        ℓ' = endConfig (fun d => runsAlong Γ b (decide (d.1 = C.stop.1)) d.1)
          (fun d => C.endBond ψ' ψ d.1) ℓ then 1 else 0 := by
  classical
  have h : (g = (fun d => C.endBond ψ' ψ d.1) ∧
      ℓ' = endConfig (fun d => runsAlong Γ b (decide (d.1 = C.stop.1)) d.1)
        (fun d => C.endBond ψ' ψ d.1) ℓ) ↔ ℓ'.2 = ℓ.2 ∧ ∀ d : {d // Γ.vert d = v},
      if d.1 = C.stop.1 ∨ d.1 = Γ.flip C.start.1 then
        ∃ j, g d = some j ∧ (j = if d.1 = C.stop.1 then ψ' else ψ) ∧
          ℓ'.1 d = junctionNew (runsAlong Γ b (decide (d.1 = C.stop.1)) d.1) j
      else g d = none ∧ ℓ'.1 d = ℓ.1 d := by
    rw [Prod.ext_iff, funext_iff, funext_iff, and_comm (b := ℓ'.2 = _), and_left_comm, ← forall_and]
    refine and_congr_right' (forall_congr' fun d => ?_)
    unfold endBond endConfig
    by_cases h₁ : d.1 = C.stop.1
    · simp [h₁]
    · by_cases h₂ : d.1 = Γ.flip C.start.1
      · simp [h₂, (h₂ ▸ h₁ : Γ.flip C.start.1 ≠ C.stop.1)]
      · simp [h₁, h₂]
  rw [tensor, if_neg hv]
  split_ifs with h₁ h₂ h₂
  exacts [rfl, absurd (h.2 h₁) h₂, absurd (h.1 h₂) h₁, rfl]

omit [DecidableEq V] in
/-- The two ends of an open path are at different darts. -/
theorem flip_start_ne (hC : C.stop ≠ C.start) : Γ.flip C.start.1 ≠ C.stop.1 := fun h =>
  ((C.closed_or_open.resolve_left hC) _ List.mem_cons_self).1 C.ends_mid.1
    (by rw [← h, Γ.edge_flip_apply])

omit [DecidableEq V] in
/-- The junction at the source of an open string. -/
theorem endBond_flip_start (hC : C.stop ≠ C.start) (ψ' ψ : Σ a b c, T.V a b c) :
    C.endBond ψ' ψ (Γ.flip C.start.1) = some ψ := by
  rw [endBond, if_neg (flip_start_ne hC), if_pos rfl]

/-- The tensors away from the source do not depend on the junction there. -/
theorem tensor_eq_of_ne_source (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) (s : M)
    (ψ' ψ φ : Σ a b c, T.V a b c) {v : V} (hv : v ≠ C.source) :
    C.tensor T B b s (fun d j => j = if d = C.stop.1 then ψ' else φ) v =
      C.tensor T B b s (fun d j => j = if d = C.stop.1 then ψ' else ψ) v := by
  funext ℓ' ℓ g
  by_cases h : v ∈ C.vertices
  · rw [tensor, tensor, if_pos h, if_pos h]
  · have hd : (fun d : {d // Γ.vert d = v} => C.endBond ψ' φ d.1) = fun d => C.endBond ψ' ψ d.1 :=
      funext fun d => by
        have : d.1 ≠ Γ.flip C.start.1 := fun hd => hv (by rw [C.source_eq, ← hd, d.2])
        simp only [endBond, if_neg this]
    rw [tensor_of_notMem B b s ψ' φ h, tensor_of_notMem B b s ψ' ψ h, hd]

end FurtherNotions.BoundaryStrings.StringPath

namespace FurtherNotions.BoundaryStrings.SurfacePath

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] {Γ : CombinatorialMapB D V E F} {P Q : Type*}
  {L : PlaquetteCurves Γ P} {Y : Type*} [TopologicalSpace Y] {S : LatticeIn L Y}
  {K : PlaquetteCurves Γ Q} {i : P → Q} {q q' : Q} {C : SurfacePath S K i q}
  {C' : SurfacePath S K i q'}
  (B : T.Braiding) {b : {dir : E → D // Γ.IsBranching dir}} {d : D} {top : Bool}
  {k k' : Fin (Γ.sidePoints K.mid K.corner d false top)} (h : C.start = ⟨d, false, top, k⟩)
  (h' : C'.start = ⟨d, false, top, k'⟩) (hk : if top then k < k' else k' < k)
include h h' hk

/-- The exchange of two strings behind the edge from which they start side by side. -/
theorem trackExchange_flip_start (hb : b.1 (Γ.edge d) ≠ d) (s t : M)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    trackExchange B b s t (track {x | x ∈ C.stop :: C.start :: C.inner})
      (track {x | x ∈ C'.stop :: C'.start :: C'.inner}) (Γ.flip d) y z =
        edgeExchange B true true s t y z := by
  have hp : ∀ {q : Q} (C : SurfacePath S K i q), (false, joinPoint C.start) ∈
      track {x | x ∈ C.stop :: C.start :: C.inner} := fun C =>
    ⟨(joinPoint_side _).trans C.ends_mid.1, by simp [joinPoint_joinPoint]⟩
  have hd : ∀ {q : Q} (C : SurfacePath S K i q), (joinPoint C.start).1 = Γ.flip C.start.1 :=
    fun C => joinPoint_dart_of_mid C.ends_mid.1
  have key := trackExchange_eq B (b := b) (s := s) (t := t) C.isTrack.1 C'.isTrack.1 (hp C) (hp C')
    (by rw [hd, hd, h, h']) y z
  dsimp only at key
  rw [hd, show C.start.1 = d from congrArg Sigma.fst h] at key
  refine key.trans ?_
  have hlt : (false == decide ((k.rev : ℕ) < k'.rev)) = decide (k < k') := by
    have hne : k ≠ k' := by
      rintro rfl
      simp at hk
    rw [Bool.false_beq, ← decide_not, decide_eq_decide, ← Fin.lt_def, Fin.rev_lt_rev, not_lt]
    exact hne.le_iff_lt
  have hσ : exchangeSense (decide (k < k')) true top top = true := by
    cases top
    · rw [decide_eq_false hk.not_gt]
      rfl
    · rw [decide_eq_true (by simpa using hk : k < k')]
      rfl
  rw [h, h', pointExchange, endExchange, if_pos rfl, endPass, cond_false]
  change edgeExchange B (exchangeSense (false == decide ((k.rev : ℕ) < k'.rev))
    (runsAlong Γ b false (Γ.flip d)) top top) (runsAlong Γ b false (Γ.flip d)) s t y z = _
  rw [runsAlong_false_flip hb, hlt, hσ]

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- **The exchange of two strings that start side by side** and end apart. -/
theorem layOp_mul_layOp (he : Γ.edge C.stop.1 ≠ Γ.edge C'.stop.1) (ht : C.target ∉ C'.vertices)
    (ht' : C'.target ∉ C.vertices) (hb : b.1 (Γ.edge d) ≠ d) (s t : M)
    (κ ι φ ψ : Σ a b c, T.V a b c) :
    C'.layOp T B b t κ φ * C.layOp T B b s ι ψ =
      ∑ z, edgeExchange B true true s t (φ, ψ) z •
        (C.layOp T B b s ι z.1 * C'.layOp T B b t κ z.2) := by
  have hq : q ≠ q' := by
    rintro rfl
    have hkk := h.symm.trans (C.start_eq.trans (C'.start_eq.symm.trans h'))
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hkk
    simp [hkk] at hk
  have hC : C.stop ≠ C.start := fun hC => ht (by
    rw [C.target_eq, hC, h, ← congrArg Sigma.fst h']
    exact StringPath.vert_mem_vertices List.mem_cons_self)
  have hC' : C'.stop ≠ C'.start := fun hC => ht' (by
    rw [C'.target_eq, hC, h', ← congrArg Sigma.fst h]
    exact StringPath.vert_mem_vertices List.mem_cons_self)
  have hne := ne_of_mem_track hq (fun x hx => C.mem_loop hx) fun x hx => C'.mem_loop hx
  simp only [StringPath.layOp_eq_tensorNetwork hC, StringPath.layOp_eq_tensorNetwork hC',
    tensorNetwork_mul T.dual_dual (StringPath.determinesLabels_tensor _ _)]
  have hs : C'.source = C.source := by rw [C.source_eq, C'.source_eq, h, h']
  have hcd : C.start.1 = d := congrArg Sigma.fst h
  have hcd' : C'.start.1 = d := congrArg Sigma.fst h'
  have hd : Γ.vert d ∈ C.vertices := hcd ▸ StringPath.vert_mem_vertices List.mem_cons_self
  have hd' : Γ.vert d ∈ C'.vertices := hcd' ▸ StringPath.vert_mem_vertices List.mem_cons_self
  have hCs : C.source ∉ C.vertices := C.source_eq ▸ (StringPath.ends_notMem_vertices hC).1
  have hCs' : C.source ∉ C'.vertices := by
    rw [← hs, C'.source_eq]
    exact (StringPath.ends_notMem_vertices hC').1
  have hoff := fun A (v : V) (hv : v ∉ C.vertices) (hv' : v ∈ C'.vertices) =>
    C.tensor_eq_ite T B b s A hv (fun h => hCs' (h ▸ hv')) fun h => ht (h ▸ hv')
  have hoff' := fun A (v : V) (hv : v ∈ C.vertices) (hv' : v ∉ C'.vertices) =>
    C'.tensor_eq_ite T B b t A hv' (fun h => hCs (hs ▸ h ▸ hv)) fun h => ht' (h ▸ hv)
  have hbond : ∀ (ψ φ : Σ a b c, T.V a b c) e, Γ.edge e ≠ Γ.edge d →
      C.endBond ι ψ e = none ∨ C'.endBond κ φ e = none := by
    intro ψ φ e hed
    have h₁ : e ≠ Γ.flip C.start.1 := fun h₁ => hed (by rw [h₁, Γ.edge_flip_apply, h])
    have h₁' : e ≠ Γ.flip C'.start.1 := fun h₁ => hed (by rw [h₁, Γ.edge_flip_apply, h'])
    by_cases h₂ : e = C.stop.1
    · have h₂' : e ≠ C'.stop.1 := fun h₃ => he (by rw [← h₂, ← h₃])
      exact Or.inr (by rw [StringPath.endBond, if_neg h₂', if_neg h₁'])
    · exact Or.inl (by rw [StringPath.endBond, if_neg h₂, if_neg h₁])
  refine tensorNetwork_mulTensor_eq_sum (s := s) (t := t) B C.isTrack C'.isTrack hne
    (v₀ := C.source) (τ := fun ψ => C.tensor T B b s fun d j => j = if d = C.stop.1 then ι else ψ)
    (σ := fun φ => C'.tensor T B b t fun d j => j = if d = C'.stop.1 then κ else φ)
    (fun ψ' v hv => StringPath.tensor_eq_of_ne_source B b s ι ψ ψ' hv)
    (fun φ' v hv => StringPath.tensor_eq_of_ne_source B b t κ φ φ' (hs ▸ hv)) ?_ ?_ ?_
  · have hpass : ∀ e : D, Γ.vert e ∈ C.vertices → Γ.vert e ∈ C'.vertices →
        ∀ ℓ' ℓ g, mulTensor Γ (C'.tensor T B b t fun d j => j = if d = C'.stop.1 then κ else φ)
          (C.tensor T B b s fun d j => j = if d = C.stop.1 then ι else ψ) (Γ.vert e) ℓ' ℓ g ≠ 0 →
        ∀ k j, g ⟨e, rfl⟩ = (some k, some j) →
          ∃ p ∈ track {x | x ∈ C.stop :: C.start :: C.inner},
            ∃ p' ∈ track {x | x ∈ C'.stop :: C'.start :: C'.inner}, p.2.1 = e ∧ p'.2.1 = e ∧
              k.1 = t ∧ j.1 = s ∧
                junctionOld (runsAlong Γ b p'.1 e) k = junctionNew (runsAlong Γ b p.1 e) j := by
      intro e hv hv' ℓ' ℓ g hg k j hgk
      obtain ⟨x, hx⟩ := C.exists_isPass T B b s _ hv
      obtain ⟨x', hx'⟩ := C'.exists_isPass T B b t _ hv'
      exact hx.labels_mulTensor C.isTrack.1 C'.isTrack.1 hx' hg hgk
    intro e
    by_cases hed : e = Γ.edge d
    · exact ⟨d, hed.symm, hpass d hd hd'⟩
    · refine ⟨b.1 e, b.2.1 e, fun ℓ' ℓ g hg k j hgk => ?_⟩
      by_cases hv : Γ.vert (b.1 e) ∈ C.vertices <;> by_cases hv' : Γ.vert (b.1 e) ∈ C'.vertices
      · exact hpass _ hv hv' ℓ' ℓ g hg k j hgk
      · rw [mulTensor_of_left (hoff' _ _ hv hv')] at hg
        have := (ite_ne_right_iff.1 hg).1 ⟨b.1 e, rfl⟩
        simp [hgk] at this
      · rw [mulTensor_of_right (hoff _ _ hv hv')] at hg
        have := (ite_ne_right_iff.1 hg).1 ⟨b.1 e, rfl⟩
        simp [hgk] at this
      · rw [mulTensor_of_ends (StringPath.tensor_of_notMem B b s ι ψ hv)
          (StringPath.tensor_of_notMem B b t κ φ hv')] at hg
        have := (congrFun (ite_ne_right_iff.1 hg).1.1 ⟨b.1 e, rfl⟩).symm.trans hgk
        rcases hbond ψ φ (b.1 e) (by rwa [b.2.1]) with h₁ | h₁ <;> simp [h₁] at this
  · intro ℓ' ℓ Z
    have hf : Γ.vert (Γ.flip d) = C.source := by rw [C.source_eq, h]
    simp only [← trackExchange_flip_start B h h' hk hb]
    refine sum_mulTensor_of_ends (f := ⟨Γ.flip d, hf⟩)
      (fun ψ => StringPath.tensor_of_notMem B b s ι ψ hCs)
      (fun φ => StringPath.tensor_of_notMem B b t κ φ hCs') (Finset.mem_univ _) ?_ ?_ ?_ ?_ ?_ ?_
      φ ψ ℓ' ℓ Z
    · exact fun ψ => hcd ▸ StringPath.endBond_flip_start hC ι ψ
    · exact fun φ => hcd' ▸ StringPath.endBond_flip_start hC' κ φ
    · intro ψ ψ' e hef
      have : e.1 ≠ Γ.flip C.start.1 := fun h₁ => hef (Subtype.ext (h₁.trans (by rw [hcd])))
      simp only [StringPath.endBond, if_neg this]
    · intro ψ ψ' e hef
      have : e.1 ≠ Γ.flip C'.start.1 := fun h₁ => hef (Subtype.ext (h₁.trans (by rw [hcd'])))
      simp only [StringPath.endBond, if_neg this]
    · refine fun ψ φ e hef => hbond ψ φ e.1 fun hed => ?_
      rcases (Γ.edge_eq_iff _ _).1 hed with h₁ | h₁
      · exact hCs (by rwa [← e.2, ← h₁])
      · exact hef (Subtype.ext (show e.1 = Γ.flip d by rw [h₁, Γ.flip_flip]))
    · intro φ ψ z hz
      dsimp only at hz ⊢
      rw [trackExchange_flip_start B h h' hk hb] at hz
      obtain ⟨⟨D, U⟩, ⟨X, a, a'⟩, ⟨X', e, e'⟩, h₁, h₂⟩ := exists_of_liftBlocks_ne_zero hz
      rw [decide_eq_false (hcd' ▸ StringPath.flip_start_ne hC'),
        decide_eq_false (hcd ▸ StringPath.flip_start_ne hC), runsAlong_false_flip hb]
      cases h₁
      cases h₂
      rfl
  · intro v hvs ℓ' ℓ Z
    by_cases hv : v ∈ C.vertices <;> by_cases hv' : v ∈ C'.vertices
    · obtain ⟨x, hx⟩ := C.exists_isPass T B b s _ hv
      obtain ⟨x', hx'⟩ := C'.exists_isPass T B b t _ hv'
      exact hx.mulTensor_eq C.isTrack.1 C'.isTrack.1 hne hx' ℓ' ℓ Z
    · simp only [mulTensor_of_left (hoff' _ v hv hv'), mulTensor_of_right (hoff' _ v hv hv')]
      exact (sum_mul_prod_exchangeSlot_right _ _ _ Z).symm
    · simp only [mulTensor_of_left (hoff _ v hv hv'), mulTensor_of_right (hoff _ v hv hv')]
      exact (sum_mul_prod_exchangeSlot_left _ _ _ Z).symm
    · refine mulTensor_of_disjoint_ends (StringPath.tensor_of_notMem B b s ι ψ hv)
        (StringPath.tensor_of_notMem B b t κ φ hv') (fun e => hbond ψ φ e.1 fun hed => ?_) ℓ' ℓ Z
      rcases (Γ.edge_eq_iff _ _).1 hed with h₁ | h₁
      · exact hv (by rwa [← e.2, ← h₁])
      · exact hvs (by rw [C.source_eq, hcd, h₁, Γ.flip_flip, e.2])

end FurtherNotions.BoundaryStrings.SurfacePath
