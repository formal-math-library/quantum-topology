/-
Strings with two ends of the Walker–Wang model as tensor networks.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringExchange

/-!
# A string with two ends as a network of local tensors

A string laid along the first visits of a curve of a plaquette system is the contraction of the
tensors of these visits, closed at the two vertices behind its ends by tensors that only let the
label of the first and of the last edge change. It commutes with the vertex projections and with
the strings on the other curves away from these two vertices.

## Main definitions

* `FurtherNotions.WalkerWang.stringVertices`, `FurtherNotions.WalkerWang.endEdges`
* `FurtherNotions.WalkerWang.stringTensor`: the local tensors of the string.

## Main results

* `FurtherNotions.WalkerWang.commute_vertexProj_stringTensor`
* `FurtherNotions.WalkerWang.commute_stringTensor_walkerWangLoopOp`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} (B : T.Braiding) {Γ : CombinatorialMapB D V E F}
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} (L : Γ.PlaquetteSystem P)

/-- The vertices of the first `m` visits of the curve `p`. -/
noncomputable def stringVertices (p : P) (m : ℕ) : Finset V :=
  (Finset.range m).image fun i => Γ.vert (L.entryPoint p i).1

/-- The edges on which a string along the first `m` visits of the curve `p` begins and ends. -/
noncomputable def endEdges (p : P) (m : ℕ) : Finset E :=
  {Γ.edge (L.start p).1, Γ.edge (L.entryPoint p m).1}

/-- The local tensors of a string with label `s` along the first `m` visits of the curve `p`:
those of the closed string at the vertices of the visits; elsewhere nothing changes but the
labels of the first and the last edge, as their junctions show. -/
noncomputable def stringTensor (p : P) (m : ℕ) (s : M) (v : V) (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) : ℂ :=
  open scoped Classical in
  if v ∈ stringVertices L p m then T.loopTensor B Γ b L p s v ℓ' ℓ g
  else if ℓ'.2 = ℓ.2 ∧ ∀ d, if Γ.edge d.1 ∈ endEdges L p m then
      ∃ j, g d = some j ∧ ℓ'.1 d = junctionNew (loopAlong Γ b L p (Γ.edge d.1)) j
    else g d = none ∧ ℓ'.1 d = ℓ.1 d then 1 else 0

variable {B b L}

omit [Fintype V] [Fintype E] in
/-- The labels at the darts of a vertex in a non-zero tensor of a closed string. -/
theorem labels_of_loopTensor_ne_zero {p : P} {s : M} {v : V} {ℓ' ℓ : T.LocalConfig Γ v}
    {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (h : T.loopTensor B Γ b L p s v ℓ' ℓ g ≠ 0) (d : {d // Γ.vert d = v}) :
    (g d = none → ℓ'.1 d = ℓ.1 d) ∧ ∀ j, g d = some j → j.1 = s ∧
      ℓ.1 d = junctionOld (loopAlong Γ b L p (Γ.edge d.1)) j ∧
        ℓ'.1 d = junctionNew (loopAlong Γ b L p (Γ.edge d.1)) j := by
  rcases loopTensor_ne_zero h with ⟨-, rfl, hn⟩ | ⟨i, hi, hiv, y', y, j', j, rfl, rfl, hb, hK⟩
  · exact ⟨fun _ => rfl, fun j hj => by simp [hn d] at hj⟩
  · refine ⟨fun hd => ?_, fun k hk => ?_⟩
    · rw [hb, visitBond] at hd
      split_ifs at hd with ha hz
      exact (stateLabel_of_visitMatrix_ne_zero L L.trivalent (L.entryPoint_mem_loop p i)
        (L.entryPoint_side p i) hK).2.2 d.1 (d.2.trans hiv.symm) ha hz
    · rw [hb] at hk
      exact labels_of_visitBond_eq_some L.trivalent (L.entryPoint_mem_loop p i)
        (L.entryPoint_side p i) hK hk

omit [Fintype V] [Fintype E] in
/-- The new label at a dart in a non-zero tensor of a string with ends. -/
theorem label_of_stringTensor_ne_zero {p : P} {m : ℕ} {s : M} {v : V} {ℓ' ℓ : T.LocalConfig Γ v}
    {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (h : stringTensor B b L p m s v ℓ' ℓ g ≠ 0) (d : {d // Γ.vert d = v}) :
    ℓ'.1 d = (g d).elim (ℓ.1 d) (junctionNew (loopAlong Γ b L p (Γ.edge d.1))) := by
  classical
  rw [stringTensor] at h
  split_ifs at h with hv hc
  · rcases hd : g d with _ | j
    · exact (labels_of_loopTensor_ne_zero h d).1 hd
    · exact ((labels_of_loopTensor_ne_zero h d).2 j hd).2.2
  · have hd := hc.2 d
    split_ifs at hd with he
    · obtain ⟨j, hj, hl⟩ := hd
      rw [hj, hl]
      rfl
    · rw [hd.1, hd.2]
      rfl
  · exact absurd rfl h

omit [Fintype E] in
/-- The tensors of a string with ends determine the new labels. -/
theorem determinesLabels_stringTensor (p : P) (m : ℕ) (s : M) :
    DeterminesLabels Γ b (stringTensor B b L p m s) := by
  intro c ℓ g hg d
  have key := fun d : D => label_of_stringTensor_ne_zero
    (Finset.prod_ne_zero_iff.1 hg (Γ.vert d) (Finset.mem_univ _)) ⟨d, rfl⟩
  rw [key, key]
  simp only [localConfig, b.2.1]

omit [Fintype V] [Fintype E] in
/-- A vertex that the string does not pass and at which it has no end is left alone. -/
theorem stringTensor_of_notMem {p : P} {m : ℕ} {s : M} {v : V} (hv : v ∉ stringVertices L p m)
    (he : ∀ d, Γ.vert d = v → Γ.edge d ∉ endEdges L p m) (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) :
    stringTensor B b L p m s v ℓ' ℓ g = if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0 := by
  classical
  rw [stringTensor, if_neg hv]
  refine if_congr ?_ rfl rfl
  have h : ∀ d : {d // Γ.vert d = v}, Γ.edge d.1 ∉ endEdges L p m := fun d => he d.1 d.2
  simp only [h, if_false]
  exact ⟨fun hh => ⟨Prod.ext (funext fun d => (hh.2 d).2) hh.1, fun d => (hh.2 d).1⟩,
    fun hh => ⟨congrArg Prod.snd hh.1, fun d => ⟨hh.2 d, by rw [hh.1]⟩⟩⟩

/-- A string with ends commutes with the vertex projections away from its ends. -/
theorem commute_vertexProj_stringTensor {p : P} {m : ℕ} {s : M} {v : V}
    (hv : v ∈ stringVertices L p m ∨ ∀ d, Γ.vert d = v → Γ.edge d ∉ endEdges L p m) :
    Commute (T.vertexProj Γ b v) (tensorNetwork Γ b (stringTensor B b L p m s)) := by
  classical
  rw [tensorNetwork, vertexProj, Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  ext c' c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  rcases eq_or_ne (∑ g : E → Option (Σ a b c, T.V a b c), ∏ v,
      stringTensor B b L p m s v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)
        fun d => g (Γ.edge d.1)) 0 with h | h
  · rw [h, mul_zero, zero_mul]
  · obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hg := Finset.prod_ne_zero_iff.1 hg v (Finset.mem_univ v)
    have hiff : T.IsAdmissibleAt Γ b.1 c' v ↔ T.IsAdmissibleAt Γ b.1 c v := by
      rw [isAdmissibleAt_iff_exists_stateConfig b.2 L.trivalent,
        isAdmissibleAt_iff_exists_stateConfig b.2 L.trivalent]
      by_cases hm : v ∈ stringVertices L p m
      · rw [stringTensor, if_pos hm] at hg
        rcases loopTensor_ne_zero hg with ⟨-, he, -⟩ | ⟨i, -, -, y', y, -, -, h1, h2, -, -⟩
        · rw [he]
        · exact iff_of_true ⟨y', h1.symm⟩ ⟨y, h2.symm⟩
      · rw [stringTensor_of_notMem hm (hv.resolve_left hm)] at hg
        split_ifs at hg with he
        · rw [he.1]
        · exact absurd rfl hg
    rw [if_congr hiff rfl rfl, mul_comm]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A product with a string on the right that is not at the vertex. -/
theorem mulTensor_of_right {τ σ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ} {v : V}
    (hσ : ∀ ℓ' ℓ g, σ v ℓ' ℓ g = if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0)
    (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ τ σ v ℓ' ℓ g =
      if ∀ d, (g d).2 = none then τ v ℓ' ℓ fun d => (g d).1 else 0 := by
  simp only [mulTensor, hσ, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A product with a string on the left that is not at the vertex. -/
theorem mulTensor_of_left {τ σ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
      ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ} {v : V}
    (hσ : ∀ ℓ' ℓ g, σ v ℓ' ℓ g = if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0)
    (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ σ τ v ℓ' ℓ g =
      if ∀ d, (g d).1 = none then τ v ℓ' ℓ fun d => (g d).2 else 0 := by
  simp only [mulTensor, hσ, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- A string with ends commutes with the closed strings on the other curves that pass neither of
the two vertices behind its ends. -/
theorem commute_stringTensor_walkerWangLoopOp {p q : P} (hpq : p ≠ q) {m : ℕ} (s t : M)
    (hq : ∀ v ∈ plaquetteVertices Γ L q, v ∈ stringVertices L p m ∨
      ∀ d, Γ.vert d = v → Γ.edge d ∉ endEdges L p m) :
    Commute (tensorNetwork Γ b (stringTensor B b L p m s)) (T.walkerWangLoopOp B Γ b L q t) := by
  classical
  obtain ⟨X, hX, hex⟩ := exists_exchange B b L hpq s t
  have hΓ := L.trivalent
  rw [Commute, SemiconjBy, walkerWangLoopOp_eq_tensorNetwork hΓ,
    tensorNetwork_mul T.dual_dual (determinesLabels_loopTensor hΓ q t),
    tensorNetwork_mul T.dual_dual (determinesLabels_stringTensor p m s)]
  refine tensorNetwork_eq_of_gauge
    (fun d => exchangeSlot Γ (loopEdges Γ L p ∩ loopEdges Γ L q) X d)
    (fun e y => match y with
      | (some k, some j) => if e ∈ loopEdges Γ L p ∩ loopEdges Γ L q then
          exchangeWeight T Γ b L p q s t e (k, j) else 0
      | _ => 1) ?_ ?_ ?_
  · intro e y y'
    refine sum_exchangeSlot_mul (b.2.1 e) ((Γ.edge_flip_apply _).trans (b.2.1 e))
      (fun he y y' => ?_) y y'
    rw [Finset.mem_inter] at he
    obtain ⟨x, hx, hx0, hxe⟩ := exists_of_mem_loopEdges he.1
    have h0 := hX x hx hx0 (hxe ▸ he.2)
    rw [hxe] at h0
    rcases (Γ.edge_eq_iff x.1 (b.1 e)).1 (hxe.trans (b.2.1 e).symm) with h | h
    · rw [h]
      exact h0 y y'
    · rw [h, Γ.flip_flip]
      rw [Finset.sum_congr rfl fun z _ => mul_comm _ _, h0 y' y]
      rcases eq_or_ne y y' with rfl | hne
      · rfl
      · rw [if_neg hne, if_neg hne.symm]
  · intro c' c g hg e
    rcases hge : g e with ⟨_ | k, _ | j⟩
    case some.some =>
      have hd : g (Γ.edge (b.1 e)) = (some k, some j) := by rw [b.2.1 e]; exact hge
      have h := Finset.prod_ne_zero_iff.1 hg (Γ.vert (b.1 e)) (Finset.mem_univ _)
      rw [mulTensor] at h
      obtain ⟨ℓ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hk := (labels_of_loopTensor_ne_zero (left_ne_zero_of_mul h) ⟨b.1 e, rfl⟩).2 k
        (by rw [hd])
      have hkq := edge_mem_of_loopTensor_ne_zero hΓ (left_ne_zero_of_mul h)
        (d := ⟨b.1 e, rfl⟩) (j := k) (by rw [hd])
      have hvq : Γ.vert (b.1 e) ∈ plaquetteVertices Γ L q := by
        by_contra hv
        have h2 := left_ne_zero_of_mul h
        rw [loopTensor, if_neg hv] at h2
        split_ifs at h2 with hc
        · have := hc.2 ⟨b.1 e, rfl⟩
          simp [hd] at this
        · exact h2 rfl
      have h2 := right_ne_zero_of_mul h
      have hvp : Γ.vert (b.1 e) ∈ stringVertices L p m := by
        by_contra hv
        rw [stringTensor_of_notMem hv ((hq _ hvq).resolve_left hv)] at h2
        split_ifs at h2 with hc
        · have := hc.2 ⟨b.1 e, rfl⟩
          simp [hd] at this
        · exact h2 rfl
      rw [stringTensor, if_pos hvp] at h2
      have hj := (labels_of_loopTensor_ne_zero h2 ⟨b.1 e, rfl⟩).2 j (by rw [hd])
      have hjp := edge_mem_of_loopTensor_ne_zero hΓ h2 (d := ⟨b.1 e, rfl⟩) (j := j) (by rw [hd])
      simp only [b.2.1 e] at hk hkq hj hjp
      dsimp only
      rw [if_pos (Finset.mem_inter.2 ⟨hjp.1, hkq.1⟩), exchangeWeight,
        if_pos ⟨hk.1, hj.1, hk.2.1.symm.trans hj.2.2⟩]
    all_goals rfl
  · intro v ℓ'' ℓ Z
    by_cases hvq : v ∈ plaquetteVertices Γ L q
    · by_cases hvp : v ∈ stringVertices L p m
      · have hp : stringTensor B b L p m s v = T.loopTensor B Γ b L p s v := by
          funext ℓ' ℓ g
          rw [stringTensor, if_pos hvp]
        have hm : ∀ ℓ'' ℓ Y, mulTensor Γ (stringTensor B b L p m s) (T.loopTensor B Γ b L q t) v
            ℓ'' ℓ Y = mulTensor Γ (T.loopTensor B Γ b L p s) (T.loopTensor B Γ b L q t) v ℓ'' ℓ Y :=
          fun ℓ'' ℓ Y => by simp only [mulTensor, hp]
        have hm' : ∀ ℓ'' ℓ Y, mulTensor Γ (T.loopTensor B Γ b L q t) (stringTensor B b L p m s) v
            ℓ'' ℓ Y = mulTensor Γ (T.loopTensor B Γ b L q t) (T.loopTensor B Γ b L p s) v ℓ'' ℓ Y :=
          fun ℓ'' ℓ Y => by simp only [mulTensor, hp]
        simp only [hm, hm']
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvp
        obtain ⟨i', ⟨hi', hv'⟩, -⟩ := existsUnique_visit hΓ hvq
        exact mulTensor_loopTensor_eq_exchange hΓ (L.entryPoint_mem_loop p i)
          (L.entryPoint_side p i) (L.entryPoint_mem_loop q i') (L.entryPoint_side q i') hv'
          (hex _ (L.entryPoint_mem_loop p i) (L.entryPoint_side p i) _
            (L.entryPoint_mem_loop q i') (L.entryPoint_side q i') hv') ℓ'' ℓ Z
      · have hσ := stringTensor_of_notMem (B := B) (b := b) (s := s) hvp
          ((hq v hvq).resolve_left hvp)
        simp only [mulTensor_of_left hσ, mulTensor_of_right hσ]
        exact (sum_mul_prod_exchangeSlot_left _ X _ Z).symm
    · have hβ : ∀ ℓ' ℓ g, T.loopTensor B Γ b L q t v ℓ' ℓ g =
          if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0 := fun ℓ' ℓ g => by rw [loopTensor, if_neg hvq]
      simp only [mulTensor_of_left hβ, mulTensor_of_right hβ]
      exact (sum_mul_prod_exchangeSlot_right _ X _ Z).symm

end FurtherNotions.WalkerWang
