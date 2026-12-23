/-
A string that passes once through a loop.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.CrossedJunctions
import Canon.Lemmas.FurtherTheorems.WalkerWang.OpenLoop
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringTensor

/-!
# A string that passes once through a loop

If a string crosses a loop on one edge only, the operator of the string between two operators of
the loop, one of them summed over all labels with their dimensions, is a multiple of the same
without the other: the two layers of the loop are fused, and a small loop round the string is left.

## Main definitions

* `FurtherTheorems.WalkerWang.IsCrossing`: the contraction of the exchanges on the crossed edge.

## Main results

* `FurtherTheorems.WalkerWang.sum_qdim_loop_mul_string_mul_loop`
-/

-- the sums over configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory FurtherNotions.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}

/-- The contraction `K` of the exchanges of a loop `t`, which runs along an edge if `o` is true, and
a string `s`, which does if `o'` is, leaves the scalar `c` when a second loop on the edge is summed
over with its dimensions. -/
def IsCrossing (A : T.BondGauge) (o h o' : Bool) (s t : M) (c : ℂ)
    (K : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) : Prop :=
  ∀ {w : M} {a a' l l' : Σ a b c, T.V a b c}, a.1 = s → a'.1 = s → l.1 = w → l'.1 = w →
    junctionOld o' a = junctionNew o l → junctionOld o' a' = junctionNew o l' →
    junctionNew o' a = junctionNew o' a' → junctionOld o l = junctionOld o l' →
    ∑ u, (T.qdim u : ℂ) * ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m, K (a, k) (a', k') *
      (A t u o h (k, m) (⟨w, i⟩, l) * star (A t u o h (k', m) (⟨w, i⟩, l'))) =
      if a = a' ∧ l = l' then T.qdim w * c else 0

section OpenMatrix

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [DecidableEq V] in
/-- A non-zero entry of the matrix of an open network has non-zero tensors at all vertices. -/
theorem exists_of_openMatrix_ne_zero {dir : E → D} {e₀ : E}
    {τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ} {y y' : β}
    {ℓ' ℓ : ∀ v, T.LocalConfig Γ v} (h : openMatrix dir e₀ τ y y' ℓ' ℓ ≠ 0) :
    ∃ Y : D → β, Y (dir e₀) = y ∧ Y (Γ.flip (dir e₀)) = y' ∧
      ∀ v, τ v (ℓ' v) (ℓ v) (fun d => Y d.1) ≠ 0 := by
  obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hY with hc
  · exact ⟨Y, hc.2.1, hc.2.2, fun v => Finset.prod_ne_zero_iff.1 hY v (Finset.mem_univ v)⟩
  · exact absurd rfl hY

end OpenMatrix

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The tensor of a loop has a junction at an entry. -/
theorem exists_eq_some_of_loopTensor_ne_zero (hΓ : Γ.IsTrivalent) {p : P} {s : M}
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
    {ℓ' ℓ : T.LocalConfig Γ (Γ.vert x.1)}
    {g : {d // Γ.vert d = Γ.vert x.1} → Option (Σ a b c, T.V a b c)}
    (h : T.loopTensor B Γ b L p s _ ℓ' ℓ g ≠ 0) : ∃ j, g ⟨x.1, rfl⟩ = some j := by
  obtain ⟨k, hk, rfl⟩ := L.exists_entryPoint_eq hx hx0
  rcases loopTensor_ne_zero h with ⟨hv, -⟩ | ⟨i, hi, hiv, y', y, j', j, -, -, hb, -⟩
  · exact absurd (vert_entryPoint_mem p k) hv
  · obtain rfl : i = k := (existsUnique_visit hΓ (vert_entryPoint_mem p k)).unique ⟨hi, hiv⟩
      ⟨hk, rfl⟩
    exact ⟨j, by rw [hb]; simp [visitBond]⟩

variable {p : P} {s t : M} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
  (hx0 : x.2.1 = false) {o' : Bool}
  {σ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
    ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ}
  (hσ : ∀ v ℓ' ℓ g, σ v ℓ' ℓ g ≠ 0 → ∀ d : {d // Γ.vert d = v}, Γ.edge d.1 = Γ.edge x.1 →
    ∃ a, g d = some a ∧ a.1 = s ∧ ℓ.1 d = junctionOld o' a ∧ ℓ'.1 d = junctionNew o' a)
  {S : Finset E} (hS : Γ.edge x.1 ∈ S)
  {X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
    (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
  (hex : ∀ v ℓ'' ℓ Z, mulTensor Γ (T.loopTensor B Γ b L p t) σ v ℓ'' ℓ Z =
    ∑ Y, mulTensor Γ σ (T.loopTensor B Γ b L p t) v ℓ'' ℓ Y *
      ∏ d, exchangeSlot Γ S X d.1 (Y d) (Z d))
  {ω : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
  (hX : ∀ d, Γ.edge d ∈ S → Γ.edge d ≠ Γ.edge x.1 → ∀ y y',
    ∑ z, X d y z * X (Γ.flip d) y' z = if y = y' then ω (Γ.edge d) y else 0)
  (hω : ∀ v ℓ'' ℓ Y, mulTensor Γ σ (T.loopTensor B Γ b L p t) v ℓ'' ℓ Y ≠ 0 →
    ∀ (d : {d // Γ.vert d = v}) a k, Y d = (some a, some k) →
      Γ.edge d.1 ∈ S ∧ ω (Γ.edge d.1) (a, k) = 1)
include hx hx0 hσ hS hex hX hω

omit hS hex hX hω in
/-- The labels at the crossed edge in a product of the string and a loop with that edge open. -/
theorem labels_of_openMatrix_mul_ne_zero {dir : E → D} (hdir : ∀ e, Γ.edge (dir e) = e)
    {a a' l l' : Σ a b c, T.V a b c} {w : M} {c'' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {ℓ : ∀ v, T.LocalConfig Γ v}
    (h₁ : openMatrix dir (Γ.edge x.1) σ (some a) (some a') (localConfig Γ b.1 c'') ℓ ≠ 0)
    (h₂ : openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p w) (some l) (some l') ℓ
      (localConfig Γ b.1 c) ≠ 0) :
    (a.1 = s ∧ a'.1 = s ∧ l.1 = w ∧ l'.1 = w) ∧
      junctionOld o' a = junctionNew (entryAlong Γ b L x) l ∧
      junctionOld o' a' = junctionNew (entryAlong Γ b L x) l' ∧
      junctionNew o' a = junctionNew o' a' ∧
      junctionOld (entryAlong Γ b L x) l = junctionOld (entryAlong Γ b L x) l' := by
  obtain ⟨Y, h1, h2, h3⟩ := exists_of_openMatrix_ne_zero h₁
  obtain ⟨Z, g1, g2, g3⟩ := exists_of_openMatrix_ne_zero h₂
  have hflip : Γ.edge (Γ.flip (dir (Γ.edge x.1))) = Γ.edge x.1 :=
    (Γ.edge_flip_apply _).trans (hdir _)
  obtain ⟨a₁, e1, e2, e3, e4⟩ := hσ _ _ _ _ (h3 _) ⟨dir (Γ.edge x.1), rfl⟩ (hdir _)
  obtain ⟨a₂, f1, f2, f3, f4⟩ := hσ _ _ _ _ (h3 _) ⟨Γ.flip (dir (Γ.edge x.1)), rfl⟩ hflip
  have k1 := (labels_of_loopTensor_ne_zero (g3 _) ⟨dir (Γ.edge x.1), rfl⟩).2 l g1
  have k2 := (labels_of_loopTensor_ne_zero (g3 _) ⟨Γ.flip (dir (Γ.edge x.1)), rfl⟩).2 l' g2
  obtain rfl := Option.some.inj (h1.symm.trans e1)
  obtain rfl := Option.some.inj (h2.symm.trans f1)
  simp only [hdir, hflip, loopAlong_entry hx hx0, localConfig] at e3 e4 f3 f4 k1 k2
  exact ⟨⟨e2, f2, k1.1, k2.1⟩, e3.symm.trans k1.2.2, f3.symm.trans k2.2.2, e4.symm.trans f4,
    k1.2.1.symm.trans k2.2.1⟩

/-- The string taken through the outer layer of the loop, with the crossed edge open. -/
theorem sum_openMatrix_mulTensor {dir : E → D} (hdir : ∀ e, Γ.edge (dir e) = e)
    (hdx : dir (Γ.edge x.1) = x.1) :
    ∑ z, openMatrix dir (Γ.edge x.1) (mulTensor Γ (T.loopTensor B Γ b L p t) σ) z z =
      ∑ a, ∑ k, ∑ a', ∑ k', (∑ z, X x.1 (a, k) z * X (Γ.flip x.1) (a', k') z) •
        (openMatrix dir (Γ.edge x.1) σ (some a) (some a') *
          openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p t) (some k) (some k')) := by
  classical
  have hflip : ∀ e, Γ.edge (Γ.flip (dir e)) = e := fun e => (Γ.edge_flip_apply _).trans (hdir e)
  let w (e : E) (y : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) : ℂ :=
    match y with
    | (some a, some k) => if e ∈ S then if e = Γ.edge x.1 then 1 else ω e (a, k) else 0
    | _ => 1
  have h : ∀ z, _ := fun z => openMatrix_eq_sum hdir (Γ.edge x.1)
    (τ := mulTensor Γ (T.loopTensor B Γ b L p t) σ) (τ' := mulTensor Γ σ (T.loopTensor B Γ b L p t))
    (fun d => exchangeSlot Γ S X d) w hex ?_ ?_ z z
  · have hσ0 : ∀ y', openMatrix dir (Γ.edge x.1) σ none y' = 0 := by
      intro y'
      ext ℓ' ℓ
      by_contra hne
      obtain ⟨Y, h1, -, h3⟩ := exists_of_openMatrix_ne_zero hne
      obtain ⟨a, ha, -⟩ := hσ _ _ _ _ (h3 (Γ.vert (dir (Γ.edge x.1)))) ⟨_, rfl⟩ (hdir _)
      exact Option.some_ne_none a (ha.symm.trans h1)
    have ht0 : ∀ y', openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p t) none y' = 0 := by
      intro y'
      ext ℓ' ℓ
      by_contra hne
      obtain ⟨Y, h1, -, h3⟩ := exists_of_openMatrix_ne_zero hne
      obtain ⟨k, hk⟩ := exists_eq_some_of_loopTensor_ne_zero L.trivalent hx hx0
        (h3 (Γ.vert x.1))
      rw [hdx] at h1
      exact Option.some_ne_none k (hk.symm.trans h1)
    have hN : ∀ (a k : Σ a b c, T.V a b c) y', ∑ z, exchangeSlot Γ S X x.1 (some a, some k) z *
        exchangeSlot Γ S X (Γ.flip x.1) y' z =
          match y' with
          | (some a', some k') => ∑ z, X x.1 (a, k) z * X (Γ.flip x.1) (a', k') z
          | _ => 0 := by
      intro a k y'
      rcases y' with ⟨_ | a', _ | k'⟩
      case some.some =>
        simp [Fintype.sum_prod_type, Fintype.sum_option, exchangeSlot, hS, Γ.edge_flip_apply]
      all_goals
        refine Finset.sum_eq_zero fun z _ => by_contra fun hne => ?_
        have h1 := isSome_of_exchangeSlot_ne_zero (left_ne_zero_of_mul hne)
        have h2 := isSome_of_exchangeSlot_ne_zero (right_ne_zero_of_mul hne)
        simp [h1.1, h1.2] at h2
    have hcomm : ∀ (F : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) →
          Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) → ℂ)
        (F' : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) →
          Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) → ℂ)
        (G : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) →
          Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) →
            Matrix (∀ v, T.LocalConfig Γ v) (∀ v, T.LocalConfig Γ v) ℂ),
        ∑ z, ∑ y, ∑ y', (F y z * F' y' z) • G y y' =
          ∑ y, ∑ y', (∑ z, F y z * F' y' z) • G y y' := by
      intro F F' G
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y' _ => Finset.sum_smul.symm
    simp only [h, openMatrix_mulTensor, hdx]
    rw [hcomm]
    obtain ⟨C, hC⟩ : ∃ C : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) →
        Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) → ℂ, ∀ y y', ∑ z,
          exchangeSlot Γ S X x.1 y z * exchangeSlot Γ S X (Γ.flip x.1) y' z = C y y' :=
      ⟨_, fun _ _ => rfl⟩
    simp only [hC] at hN ⊢
    simp only [Fintype.sum_prod_type (f := fun y : Option (Σ a b c, T.V a b c) ×
      Option (Σ a b c, T.V a b c) => _), Fintype.sum_option, hσ0, ht0, zero_mul, mul_zero,
      smul_zero, Finset.sum_const_zero, zero_add, hN, zero_smul]
  · intro e he y y'
    rw [sum_exchangeSlot_mul (w := ω e) (hdir e) (hflip e) fun hS' y y' =>
      (hX (dir e) ((hdir e).symm ▸ hS') (by rwa [hdir e]) y y').trans (by rw [hdir e])]
    refine if_congr Iff.rfl ?_ rfl
    rcases y with ⟨_ | a, _ | k⟩ <;> simp [w, he]
  · intro v ℓ' ℓ Y hY d
    rcases hd : Y d with ⟨_ | a, _ | k⟩
    case some.some =>
      have h := hω v ℓ' ℓ Y hY d a k hd
      simp only [w, if_pos h.1]
      split_ifs
      · rfl
      · exact h.2
    all_goals rfl

variable {A : T.BondGauge} {w : M → Bool → Bool → (Σ a b c, T.V a b c) → ℝ}

omit hx hx0 hσ hS hex hX hω in
/-- The order of the sums over the junctions on the crossed edge. -/
theorem sum_junctions_comm {J N : Type*} [Fintype J] [AddCommMonoid N] (t : M)
    (G : ∀ u : M, J → J → J → J → J → ∀ w, T.V u t w → J → J → N) :
    ∑ u, ∑ m, ∑ a, ∑ k, ∑ a', ∑ k', ∑ i : Σ w, T.V u t w, ∑ l, ∑ l', G u m a k a' k' i.1 i.2 l l' =
      ∑ a, ∑ a', ∑ w, ∑ l, ∑ l', ∑ u, ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m,
        G u m a k a' k' w i l l' := by
  have h1 : ∀ u m a k a' k' w, ∑ i : T.V u t w, ∑ l, ∑ l', G u m a k a' k' w i l l' =
      ∑ l, ∑ l', ∑ i : T.V u t w, G u m a k a' k' w i l l' := fun u m a k a' k' w =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have h2 : ∀ a a' w l l' u, ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m, G u m a k a' k' w i l l' =
      ∑ k, ∑ k', ∑ m, ∑ i : T.V u t w, G u m a k a' k' w i l l' := fun a a' w l l' u =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))
  have h3 : ∀ H : M → J → J → J → J → J → M → J → J → N,
      ∑ u, ∑ m, ∑ a, ∑ k, ∑ a', ∑ k', ∑ w, ∑ l, ∑ l', H u m a k a' k' w l l' =
        ∑ a, ∑ a', ∑ w, ∑ l, ∑ l', ∑ u, ∑ k, ∑ k', ∑ m, H u m a k a' k' w l l' := by
    intro H
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      ⟨fun x => (x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2, x.1,
          x.2.2.2.1, x.2.2.2.2.2.1, x.2.1),
        fun x => (x.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2, x.1, x.2.2.2.2.2.2.1, x.2.1, x.2.2.2.2.2.2.2.1,
          x.2.2.1, x.2.2.2.1, x.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  simp only [Fintype.sum_sigma, h1, h2]
  exact h3 fun u m a k a' k' w l l' => ∑ i : T.V u t w, G u m a k a' k' w i l l'

/-- **A string that passes once through a loop.** -/
theorem sum_qdim_loop_mul_string_mul_loop (hA : IsBondGauge A w) (hf : FusesAtVisits B Γ b L A)
    (hσD : DeterminesLabels Γ b σ) {c : ℂ}
    (hK : IsCrossing A (entryAlong Γ b L x) x.2.2.1 o' s t c fun y y' =>
      ∑ z, X x.1 y z * X (Γ.flip x.1) y' z) :
    ∑ u, (T.qdim u : ℂ) • (T.walkerWangLoopOp B Γ b L p t * tensorNetwork Γ b σ *
        T.walkerWangLoopOp B Γ b L p u) =
      c • ∑ u, (T.qdim u : ℂ) • (tensorNetwork Γ b σ * T.walkerWangLoopOp B Γ b L p u) := by
  classical
  have hΓ := L.trivalent
  let dir (e : E) : D := if e = Γ.edge x.1 then x.1 else b.1 e
  have hdir : ∀ e, Γ.edge (dir e) = e := by
    intro e
    by_cases he : e = Γ.edge x.1
    · exact (congrArg Γ.edge (if_pos he)).trans he.symm
    · exact (congrArg Γ.edge (if_neg he)).trans (b.2.1 e)
  have hdx : dir (Γ.edge x.1) = x.1 := if_pos rfl
  have h1 : ∀ u, T.walkerWangLoopOp B Γ b L p t * tensorNetwork Γ b σ *
      T.walkerWangLoopOp B Γ b L p u = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c'' c =>
        (∑ y, openMatrix dir (Γ.edge x.1) (mulTensor Γ (mulTensor Γ (T.loopTensor B Γ b L p t) σ)
          (T.loopTensor B Γ b L p u)) y y) (localConfig Γ b.1 c'') (localConfig Γ b.1 c)) := by
    intro u
    rw [walkerWangLoopOp_eq_tensorNetwork hΓ, walkerWangLoopOp_eq_tensorNetwork hΓ,
      tensorNetwork_mul T.dual_dual hσD,
      tensorNetwork_mul T.dual_dual (determinesLabels_loopTensor hΓ p u),
      tensorNetwork_eq_sum_openMatrix b hdir (Γ.edge x.1)]
  have h2 : ∀ u, tensorNetwork Γ b σ * T.walkerWangLoopOp B Γ b L p u =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c'' c =>
        (∑ y, openMatrix dir (Γ.edge x.1) (mulTensor Γ σ (T.loopTensor B Γ b L p u)) y y)
          (localConfig Γ b.1 c'') (localConfig Γ b.1 c)) := by
    intro u
    rw [walkerWangLoopOp_eq_tensorNetwork hΓ,
      tensorNetwork_mul T.dual_dual (determinesLabels_loopTensor hΓ p u),
      tensorNetwork_eq_sum_openMatrix b hdir (Γ.edge x.1)]
  have ht0 : ∀ u y', openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p u) none y' = 0 := by
    intro u y'
    ext ℓ' ℓ
    by_contra hne
    obtain ⟨Y, g1, -, g3⟩ := exists_of_openMatrix_ne_zero hne
    obtain ⟨k, hk⟩ := exists_eq_some_of_loopTensor_ne_zero hΓ hx hx0 (g3 (Γ.vert x.1))
    rw [hdx] at g1
    exact Option.some_ne_none k (hk.symm.trans g1)
  have h3 : ∀ u, ∑ y, openMatrix dir (Γ.edge x.1)
      (mulTensor Γ (mulTensor Γ (T.loopTensor B Γ b L p t) σ) (T.loopTensor B Γ b L p u)) y y =
      ∑ m, ∑ a, ∑ k, ∑ a', ∑ k', (∑ z, X x.1 (a, k) z * X (Γ.flip x.1) (a', k') z) •
        (openMatrix dir (Γ.edge x.1) σ (some a) (some a') *
          (openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p t) (some k) (some k') *
            openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p u) (some m) (some m))) := by
    intro u
    rw [Fintype.sum_prod_type]
    simp only [openMatrix_mulTensor dir (Γ.edge x.1) (mulTensor Γ (T.loopTensor B Γ b L p t) σ)]
    rw [← Finset.sum_mul_sum, sum_openMatrix_mulTensor hx hx0 hσ hS hex hX hω hdir hdx,
      Fintype.sum_option, ht0, zero_add]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, Matrix.mul_assoc]
  have h4 : ∑ u, (T.qdim u : ℂ) • ∑ y, openMatrix dir (Γ.edge x.1)
      (mulTensor Γ (mulTensor Γ (T.loopTensor B Γ b L p t) σ) (T.loopTensor B Γ b L p u)) y y =
      ∑ a, ∑ a', ∑ w, ∑ l, ∑ l', (∑ u, (T.qdim u : ℂ) * ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m,
        (∑ z, X x.1 (a, k) z * X (Γ.flip x.1) (a', k') z) *
          (A t u (entryAlong Γ b L x) x.2.2.1 (k, m) (⟨w, i⟩, l) *
            star (A t u (entryAlong Γ b L x) x.2.2.1 (k', m) (⟨w, i⟩, l')))) •
        (openMatrix dir (Γ.edge x.1) σ (some a) (some a') *
          openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p w) (some l) (some l')) := by
    simp only [h3, openMatrix_loopTensor_mul hΓ hA hf hx hx0 hdir hdx, Finset.smul_sum,
      Finset.mul_sum, Finset.sum_smul, Matrix.mul_smul, smul_smul]
    exact sum_junctions_comm t fun u m a k a' k' w i l l' => ((T.qdim u : ℂ) *
      ((∑ z, X x.1 (a, k) z * X (Γ.flip x.1) (a', k') z) *
        (A t u (entryAlong Γ b L x) x.2.2.1 (k, m) (⟨w, i⟩, l) *
          star (A t u (entryAlong Γ b L x) x.2.2.1 (k', m) (⟨w, i⟩, l'))))) •
      (openMatrix dir (Γ.edge x.1) σ (some a) (some a') *
        openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p w) (some l) (some l'))
  simp only [h1, h2, ← map_smul, ← map_sum]
  congr 1
  ext c'' c₀
  have hσ0 : ∀ y', openMatrix dir (Γ.edge x.1) σ none y' = 0 := by
    intro y'
    ext ℓ' ℓ
    by_contra hne
    obtain ⟨Y, g1, -, g3⟩ := exists_of_openMatrix_ne_zero hne
    obtain ⟨a, ha, -⟩ := hσ _ _ _ _ (g3 (Γ.vert (dir (Γ.edge x.1)))) ⟨_, rfl⟩ (hdir _)
    exact Option.some_ne_none a (ha.symm.trans g1)
  have h5 : ∀ w, ∑ y, openMatrix dir (Γ.edge x.1) (mulTensor Γ σ (T.loopTensor B Γ b L p w)) y y =
      ∑ a, ∑ l, openMatrix dir (Γ.edge x.1) σ (some a) (some a) *
        openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p w) (some l) (some l) := by
    intro w
    simp only [openMatrix_mulTensor, Fintype.sum_prod_type, Fintype.sum_option, hσ0, ht0, zero_mul,
      mul_zero, Finset.sum_const_zero, zero_add]
  have h6 := congrFun (congrFun h4 (localConfig Γ b.1 c'')) (localConfig Γ b.1 c₀)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply] at h6 ⊢
  refine h6.trans ?_
  have h7 : ∀ a a' w l l', (∑ u, (T.qdim u : ℂ) * ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m,
        (∑ z, X x.1 (a, k) z * X (Γ.flip x.1) (a', k') z) *
          (A t u (entryAlong Γ b L x) x.2.2.1 (k, m) (⟨w, i⟩, l) *
            star (A t u (entryAlong Γ b L x) x.2.2.1 (k', m) (⟨w, i⟩, l')))) •
        (openMatrix dir (Γ.edge x.1) σ (some a) (some a') *
          openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p w) (some l) (some l'))
            (localConfig Γ b.1 c'') (localConfig Γ b.1 c₀) =
      (if a = a' ∧ l = l' then T.qdim w * c else 0) •
        (openMatrix dir (Γ.edge x.1) σ (some a) (some a') *
          openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p w) (some l) (some l'))
            (localConfig Γ b.1 c'') (localConfig Γ b.1 c₀) := by
    intro a a' w l l'
    by_cases hne : (openMatrix dir (Γ.edge x.1) σ (some a) (some a') *
        openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p w) (some l) (some l'))
          (localConfig Γ b.1 c'') (localConfig Γ b.1 c₀) = 0
    · rw [hne, smul_zero, smul_zero]
    · obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨⟨e1, e2, e3, e4⟩, e5, e6, e7, e8⟩ := labels_of_openMatrix_mul_ne_zero hx hx0 hσ hdir
        (left_ne_zero_of_mul hℓ) (right_ne_zero_of_mul hℓ)
      rw [hK e1 e2 e3 e4 e5 e6 e7 e8]
  have h8 : ∀ w, ∑ y, openMatrix dir (Γ.edge x.1) (mulTensor Γ σ (T.loopTensor B Γ b L p w)) y y
      (localConfig Γ b.1 c'') (localConfig Γ b.1 c₀) =
        ∑ a, ∑ l, (openMatrix dir (Γ.edge x.1) σ (some a) (some a) *
          openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p w) (some l) (some l))
            (localConfig Γ b.1 c'') (localConfig Γ b.1 c₀) := by
    intro w
    have h := congrFun (congrFun (h5 w) (localConfig Γ b.1 c'')) (localConfig Γ b.1 c₀)
    simpa only [Matrix.sum_apply] using h
  simp only [h7, h8, Finset.smul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset M))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single l]
    · rw [if_pos ⟨rfl, rfl⟩, smul_smul, mul_comm]
    · intro l' _ hl
      rw [if_neg fun h => hl h.2.symm, zero_smul]
    · simp
  · intro a' _ ha
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero
      fun l' _ => ?_
    rw [if_neg fun h => ha h.1.symm, zero_smul]
  · simp

end FurtherTheorems.WalkerWang
