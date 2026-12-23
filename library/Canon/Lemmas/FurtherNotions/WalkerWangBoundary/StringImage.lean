/-
The configurations that a string reaches.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringColumns

/-!
# The configurations that a string reaches

## Main results

* `FurtherNotions.WalkerWang.labels_of_stringTransfer_ne_zero`: the junctions at the two ends of a
  string carry its label and the old labels of the first and the last edge.
* `FurtherNotions.WalkerWang.exists_agreeOff_of_stringTransfer_ne_zero`: a non-zero entry of the
  transfer matrix between two families of states is one between two configurations.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory Matrix

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P} {p : P} {m : ℕ}
  {s : M}

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A non-zero entry of the transfer matrix has junctions between the visits. -/
theorem exists_of_stringTransfer_ne_zero (hm : m < L.visitCount p)
    {X' X : stringVertices L p m → Σ a b c, T.V a b c} {ψ' ψ : Σ a b c, T.V a b c}
    (h : stringTransfer B b L p m s (X', ψ') (X, ψ) ≠ 0) :
    ∃ g : Fin (m + 1) → Σ a b c, T.V a b c, g 0 = ψ ∧ g (Fin.last m) = ψ' ∧ ∀ i : Fin m,
      T.visitMatrix B Γ b L s (L.entryPoint p i)
        (X' ⟨_, vert_mem_stringVertices i.isLt⟩, g i.succ)
        (X ⟨_, vert_mem_stringVertices i.isLt⟩, g i.castSucc) ≠ 0 := by
  rw [stringTransfer, prod_liftAt_apply _ (bijective_stringVertices hm).1] at h
  split_ifs at h
  · obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hg with hg0
    · exact ⟨g, hg0.1, hg0.2, fun i => Finset.prod_ne_zero_iff.1 hg i (Finset.mem_univ _)⟩
    · exact absurd rfl hg
  · exact absurd rfl h

omit [Fintype V] [Fintype E] in
/-- The junctions at the ends of a non-zero entry show the string and the old labels. -/
theorem labels_of_stringTransfer_ne_zero (hm0 : 0 < m) (hm : m < L.visitCount p)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {X' X : stringVertices L p m → Σ a b c, T.V a b c}
    (hX : AreStates b L p m c X) {ψ' ψ : Σ a b c, T.V a b c}
    (h : stringTransfer B b L p m s (X', ψ') (X, ψ) ≠ 0) :
    (ψ.1 = s ∧ T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) =
      junctionOld (loopAlong Γ b L p (Γ.edge (L.start p).1)) ψ) ∧
    ψ'.1 = s ∧ T.dartLabel Γ c (b.1 (Γ.edge (L.entryPoint p m).1)) =
      junctionOld (loopAlong Γ b L p (Γ.edge (L.entryPoint p m).1)) ψ' := by
  obtain ⟨g, rfl, rfl, hg⟩ := exists_of_stringTransfer_ne_zero hm h
  have hlab : ∀ (i : Fin m) d, Γ.vert d = Γ.vert (L.entryPoint p i).1 →
      stateLabel Γ b.1 (X ⟨_, vert_mem_stringVertices i.isLt⟩) d =
        T.dartLabel Γ c (b.1 (Γ.edge d)) :=
    fun i d hd => congrFun (congrArg Prod.fst (hX ⟨_, vert_mem_stringVertices i.isLt⟩)) ⟨d, hd⟩
  constructor
  · obtain ⟨⟨h1, h2, -⟩, -⟩ := labels_of_visitMatrix_ne_zero L.trivalent
      (L.entryPoint_mem_loop p 0) (L.entryPoint_side p 0) (hg ⟨0, hm0⟩)
    refine ⟨h1, ?_⟩
    rw [loopAlong_entry (L.start_mem_loop p) (L.start_mid p)]
    exact (hlab ⟨0, hm0⟩ _ rfl).symm.trans h2
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨-, h1, -, h2⟩ := labels_of_visitMatrix_ne_zero L.trivalent
      (L.entryPoint_mem_loop p k) (L.entryPoint_side p k) (hg (Fin.last k))
    refine ⟨h1, ?_⟩
    rw [← edge_exitPoint_eq, loopAlong_exit (L.entryPoint_mem_loop p k) (L.entryPoint_side p k)]
    exact (hlab (Fin.last k) _ (L.vert_exitPoint (L.entryPoint_side p k))).symm.trans h2

omit [Fintype V] [Fintype E] in
/-- The new states of a non-zero entry are those of a configuration that agrees with the old one
away from the string; its first and last edge have the new labels of the junctions. -/
theorem exists_agreeOff_of_stringTransfer_ne_zero (hm : m < L.visitCount p)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {X' X : stringVertices L p m → Σ a b c, T.V a b c}
    (hX : AreStates b L p m c X) {ψ' ψ : Σ a b c, T.V a b c}
    (h : stringTransfer B b L p m s (X', ψ') (X, ψ) ≠ 0) :
    ∃ c', AgreeOff b L p m c' c ∧ AreStates b L p m c' X' ∧
      T.dartLabel Γ c' (b.1 (Γ.edge (L.start p).1)) =
        junctionNew (loopAlong Γ b L p (Γ.edge (L.start p).1)) ψ ∧
      T.dartLabel Γ c' (b.1 (Γ.edge (L.entryPoint p m).1)) =
        junctionNew (loopAlong Γ b L p (Γ.edge (L.entryPoint p m).1)) ψ' := by
  obtain ⟨g, rfl, rfl, hg⟩ := exists_of_stringTransfer_ne_zero hm h
  have hinj := edge_entryPoint_injective hm
  -- the new labels of the edges
  let Λ : E → M := fun e => (Function.extend (fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1)
    (fun i => some (g i)) (fun _ => none) e).elim (T.dartLabel Γ c (b.1 e))
      (junctionNew (loopAlong Γ b L p e))
  let ℓ : ∀ v, T.LocalConfig Γ v := fun v =>
    if hv : v ∈ stringVertices L p m then stateConfig Γ b.1 v (X' ⟨v, hv⟩)
    else (fun d => Λ (Γ.edge d.1), c (Sum.inr v))
  have hℓ : ∀ d, (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ = Λ (Γ.edge d) := by
    intro d
    by_cases hv : Γ.vert d ∈ stringVertices L p m
    · obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_range] at hi
      have hw : (⟨Γ.vert d, hv⟩ : stringVertices L p m) = ⟨_, vert_mem_stringVertices hi⟩ :=
        Subtype.ext hiv.symm
      have h1 := stateLabel_eq_elim (L.entryPoint_mem_loop p i) (L.entryPoint_side p i)
        (hg ⟨i, hi⟩) hiv.symm
      have h2 : stateLabel Γ b.1 (X ⟨_, vert_mem_stringVertices hi⟩) d =
          T.dartLabel Γ c (b.1 (Γ.edge d)) :=
        congrFun (congrArg Prod.fst (hX ⟨_, vert_mem_stringVertices hi⟩)) ⟨d, hiv.symm⟩
      simp only [ℓ, dif_pos hv, stateConfig, hw, Λ]
      rw [extend_eq_visitBond_of_lt hm g ⟨i, hi⟩ d hiv.symm, ← h2]
      exact h1
    · simp only [ℓ, dif_neg hv]
  obtain ⟨c', hc'⟩ := exists_localConfig_eq b.2 T.dual_dual ℓ fun d => by rw [hℓ, hℓ, b.2.1]
  have hlab : ∀ e, T.dartLabel Γ c' (b.1 e) = Λ e := by
    intro e
    have h := congrFun (congrArg Prod.fst (hc' (Γ.vert (b.1 e)))) ⟨b.1 e, rfl⟩
    rw [hℓ] at h
    simpa only [localConfig, b.2.1] using h
  refine ⟨c', ⟨fun e he => ?_, fun v hv => ?_⟩, fun v => ?_, ?_, ?_⟩
  · rw [hlab]
    have hn := Function.extend_apply' (f := fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1)
      (fun i => some (g i)) (fun _ => none) e fun ⟨k, hk⟩ => he k (by omega) hk
    simp only [Λ, hn, Option.elim_none]
  · have h := congrArg Prod.snd (hc' v)
    simp only [localConfig, ℓ, dif_neg hv] at h
    exact h
  · rw [hc']
    simp only [ℓ, dif_pos v.2]
  · rw [hlab]
    simp only [Λ]
    rw [show Γ.edge (L.start p).1 = (fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1) 0 from rfl,
      hinj.extend_apply]
    rfl
  · rw [hlab]
    simp only [Λ]
    rw [show Γ.edge (L.entryPoint p m).1 =
      (fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1) (Fin.last m) from rfl,
      hinj.extend_apply]
    rfl

end FurtherNotions.WalkerWang
