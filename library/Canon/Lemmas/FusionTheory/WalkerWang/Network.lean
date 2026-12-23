import Canon.Lemmas.CombinatorialMap.Contraction
import Canon.Lemmas.FusionTheory.WalkerWang.LoopTensor

/-!
# Operators given by networks of local tensors

An operator of the string-net space may be the contraction of tensors, one at each vertex, which
depend on the two local configurations there and on indices on the edges at the vertex. Products,
adjoints and changes of variables of such operators are computed vertex by vertex.

## Main definitions

* `FusionTheory.tensorNetwork`: the contraction of local tensors.
* `FusionTheory.mulTensor`: the local tensors of a product.
* `FusionTheory.DeterminesLabels`: local tensors whose non-zero terms keep the labels of an edge
  consistent at its two ends.

## Main results

* `FusionTheory.tensorNetwork_mul`, `FusionTheory.star_tensorNetwork`,
  `FusionTheory.tensorNetwork_eq_of_gauge`.
* `FusionTheory.walkerWangLoopOp_eq_tensorNetwork`.
* `FusionTheory.commute_vertexProj_walkerWangLoopOp`.
-/

-- the sums over configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir}) {β β' : Type*} [Fintype β] [Fintype β']

/-- The contraction of local tensors. -/
noncomputable def tensorNetwork
    (τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
    ∑ g : E → β, ∏ v, τ v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) fun d => g (Γ.edge d.1))

/-- The local tensors of a product: the local configuration between the factors is summed over,
and each edge carries the indices of both factors. -/
noncomputable def mulTensor
    (τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ)
    (τ' : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β') → ℂ) (v : V)
    (ℓ'' ℓ : T.LocalConfig Γ v) (g : {d // Γ.vert d = v} → β × β') : ℂ :=
  ∑ ℓ' : T.LocalConfig Γ v, τ v ℓ'' ℓ' (fun d => (g d).1) * τ' v ℓ' ℓ (fun d => (g d).2)

/-- A non-zero term of the contraction gives both ends of every edge the same new label, when it
starts from a configuration. -/
def DeterminesLabels
    (τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ) : Prop :=
  ∀ (c : (x : E ⊕ V) → T.SiteBasis Γ x) (ℓ : ∀ v, T.LocalConfig Γ v) (g : E → β),
    (∏ v, τ v (ℓ v) (localConfig Γ b.1 c v) fun d => g (Γ.edge d.1)) ≠ 0 →
      ∀ d, (ℓ (Γ.vert (b.1 (Γ.edge d)))).1 ⟨b.1 (Γ.edge d), rfl⟩ = (ℓ (Γ.vert d)).1 ⟨d, rfl⟩

variable {Γ b}

/-- The product of two networks is the network of the products of their tensors. -/
theorem tensorNetwork_mul (hdual : ∀ a, T.dual (T.dual a) = a)
    {τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ}
    {τ' : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β') → ℂ}
    (h : DeterminesLabels Γ b τ') :
    tensorNetwork Γ b τ * tensorNetwork Γ b τ' = tensorNetwork Γ b (mulTensor Γ τ τ') := by
  rw [tensorNetwork, tensorNetwork, tensorNetwork, ← map_mul]
  congr 1
  ext c'' c
  simp only [Matrix.mul_apply, Matrix.of_apply, mulTensor, Finset.sum_mul, Finset.mul_sum]
  have hsplit : ∀ Φ : (E → β × β') → ℂ,
      ∑ G, Φ G = ∑ g : E → β, ∑ g' : E → β', Φ fun e => (g e, g' e) := by
    intro Φ
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow E (fun _ => β) fun _ => β').symm Φ).symm
  rw [hsplit]
  refine Eq.trans ((Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm)
    (Finset.sum_congr rfl fun g _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => ?_
  simp only [← Finset.prod_mul_distrib, Fintype.prod_sum]
  refine sum_config_eq_sum_localConfig b.2 hdual (fun ℓ => ∏ v,
    τ v (localConfig Γ b.1 c'' v) (ℓ v) (fun d => g (Γ.edge d.1)) *
      τ' v (ℓ v) (localConfig Γ b.1 c v) fun d => g' (Γ.edge d.1)) fun ℓ hℓ => ?_
  rw [Finset.prod_mul_distrib]
  obtain ⟨d, hd⟩ := hℓ
  by_contra hne
  exact hd (h c ℓ g' (right_ne_zero_of_mul hne) d)

/-- The adjoint of a network. -/
theorem star_tensorNetwork
    (τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ) :
    star (tensorNetwork Γ b τ) = tensorNetwork Γ b fun v ℓ' ℓ g => star (τ v ℓ ℓ' g) := by
  rw [tensorNetwork, tensorNetwork, ← map_star]
  congr 1
  ext c' c
  simp [Matrix.star_apply]

/-- Two networks agree when the tensors of one arise from those of the other by a change of
variables at each edge that is diagonal with entry one on the terms that are not zero. -/
theorem tensorNetwork_eq_of_gauge [DecidableEq β']
    {τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ}
    {τ' : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β') → ℂ}
    (N : D → β' → β → ℂ) (w : E → β' → ℂ)
    (hN : ∀ e y y', ∑ x, N (b.1 e) y x * N (Γ.flip (b.1 e)) y' x = if y = y' then w e y else 0)
    (hw : ∀ c' c (g : E → β'),
      (∏ v, τ' v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) fun d => g (Γ.edge d.1)) ≠ 0 →
        ∀ e, w e (g e) = 1)
    (hτ : ∀ v ℓ' ℓ x, τ v ℓ' ℓ x = ∑ y, τ' v ℓ' ℓ y * ∏ d, N d.1 (y d) (x d)) :
    tensorNetwork Γ b τ = tensorNetwork Γ b τ' := by
  rw [tensorNetwork, tensorNetwork]
  congr 1
  ext c' c
  simp only [Matrix.of_apply, hτ]
  rw [Γ.sum_prod_gauge b.2.1
    (fun v y => τ' v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) y) N w hN]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : (∏ v, τ' v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) fun d =>
      g (Γ.edge d.1)) = 0
  · rw [hg, mul_zero]
  · rw [Finset.prod_eq_one fun e _ => hw c' c g hg e, one_mul]

variable (hΓ : Γ.IsTrivalent) {B : T.Braiding} {P : Type*} {L : Γ.PlaquetteSystem P}
include hΓ

/-- `B_p^s` is the network of its local tensors. -/
theorem walkerWangLoopOp_eq_tensorNetwork (p : P) (s : M) :
    T.walkerWangLoopOp B Γ b L p s = tensorNetwork Γ b (T.loopTensor B Γ b L p s) :=
  toMatrix_walkerWangLoopOp hΓ p s

omit hΓ [Fintype V] [Fintype E] [DecidableEq E] in
/-- The forms of a non-zero tensor of `B_p^s` at a vertex: away from the loop the local
configurations agree and there is no junction; on it there are states and the junctions of the
visit, with the labels that the states force. -/
theorem loopTensor_ne_zero {p : P} {s : M} {v : V} {ℓ' ℓ : T.LocalConfig Γ v}
    {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (h : T.loopTensor B Γ b L p s v ℓ' ℓ g ≠ 0) :
    (v ∉ plaquetteVertices Γ L p ∧ ℓ' = ℓ ∧ ∀ d, g d = none) ∨
      ∃ i, i < L.visitCount p ∧ Γ.vert (L.entryPoint p i).1 = v ∧ ∃ y' y j' j,
        stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ ∧
          (∀ d, g d = T.visitBond Γ L (L.entryPoint p i) j' j d.1) ∧
            T.visitMatrix B Γ b L s (L.entryPoint p i) (y', j') (y, j) ≠ 0 := by
  rw [loopTensor] at h
  split_ifs at h with hW hc
  · obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    rw [visitTensor] at h
    obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨j', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at h with hc
    · exact Or.inr ⟨i, Finset.mem_range.1 hi1, hi2, y', y, j', j, hc.1, hc.2.1, hc.2.2, h⟩
    · exact absurd rfl h
  · exact Or.inl ⟨hW, hc⟩
  · exact absurd rfl h

omit [Fintype E] [DecidableEq E] in
/-- The tensors of `B_p^s` determine the new labels. -/
theorem determinesLabels_loopTensor (p : P) (s : M) :
    DeterminesLabels Γ b (T.loopTensor B Γ b L p s) := by
  intro c ℓ g hg
  obtain ⟨n, hn⟩ : ∃ n, L.visitCount p = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (L.visitCount_pos p)).symm⟩
  have hloc : ∀ v, _ := fun v => loopTensor_ne_zero
    (Finset.prod_ne_zero_iff.1 hg v (Finset.mem_univ v))
  -- the junctions of one visit
  have hvisit : ∀ i, i < L.visitCount p → ∃ y' y j' j,
      stateConfig Γ b.1 _ y' = ℓ (Γ.vert (L.entryPoint p i).1) ∧
        stateConfig Γ b.1 _ y = localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) ∧
          g (Γ.edge (L.entryPoint p i).1) = some j ∧
          g (Γ.edge (L.exitPoint (L.entryPoint p i)).1) = some j' ∧
            T.visitMatrix B Γ b L s (L.entryPoint p i) (y', j') (y, j) ≠ 0 := by
    intro i hi
    rcases hloc (Γ.vert (L.entryPoint p i).1) with ⟨hW, -⟩ | ⟨k, hk, hkv, y', y, j', j, h1, h2, h3, h4⟩
    · exact absurd (vert_entryPoint_mem p i) hW
    · obtain rfl : k = i :=
        (existsUnique_visit hΓ (vert_entryPoint_mem p i)).unique ⟨hk, hkv⟩ ⟨hi, rfl⟩
      have hne := L.dart_ne_exitPoint_dart (L.entryPoint_mem_loop p k) (L.entryPoint_mem_loop p k)
        (L.entryPoint_side p k) (L.entryPoint_side p k)
      refine ⟨y', y, j', j, h1, h2, ?_, ?_, h4⟩
      · simpa [visitBond] using h3 ⟨(L.entryPoint p k).1, rfl⟩
      · simpa [visitBond, hne.symm] using
          h3 ⟨(L.exitPoint (L.entryPoint p k)).1, L.vert_exitPoint (L.entryPoint_side p k)⟩
  -- the two ends of an edge of the loop
  have hloop : ∀ i : Fin (n + 1),
      (ℓ (Γ.vert (L.exitPoint (L.entryPoint p i)).1)).1 ⟨_, rfl⟩ =
        (ℓ (Γ.vert (Γ.flip (L.exitPoint (L.entryPoint p i)).1))).1 ⟨_, rfl⟩ := by
    intro i
    have hflip : Γ.flip (L.exitPoint (L.entryPoint p i)).1 =
        (L.entryPoint p (i + 1 : Fin (n + 1))).1 := by
      have h := edge_exitPoint_entryPoint (L := L) hn i
      rcases (Γ.edge_eq_iff _ _).1 h with e | e
      · exact absurd e (L.dart_ne_exitPoint_dart (L.entryPoint_mem_loop p _)
          (L.entryPoint_mem_loop p _) (L.entryPoint_side p _) (L.entryPoint_side p _))
      · exact e.symm
    obtain ⟨y', y, j', j, h1, -, -, hz, hK⟩ := hvisit i (hn.symm ▸ i.isLt)
    obtain ⟨x', x, k', k, g1, -, ga, -, hK'⟩ :=
      hvisit (i + 1 : Fin (n + 1)) (hn.symm ▸ (i + 1).isLt)
    rw [edge_exitPoint_entryPoint hn i, ga] at hz
    obtain rfl := Option.some.inj hz
    obtain ⟨-, ⟨-, e2, -⟩, -⟩ := stateLabel_of_visitMatrix_ne_zero L hΓ (L.entryPoint_mem_loop p _)
      (L.entryPoint_side p _) hK
    obtain ⟨⟨-, -, f3⟩, -, -⟩ := stateLabel_of_visitMatrix_ne_zero L hΓ (L.entryPoint_mem_loop p _)
      (L.entryPoint_side p _) hK'
    have hz' : (ℓ (Γ.vert (L.exitPoint (L.entryPoint p i)).1)).1 ⟨_, rfl⟩ =
        stateLabel Γ b.1 y' (L.exitPoint (L.entryPoint p i)).1 := by
      have key : ∀ v (hv : Γ.vert (L.exitPoint (L.entryPoint p i)).1 = v),
          stateConfig Γ b.1 v y' = ℓ v →
          (ℓ (Γ.vert (L.exitPoint (L.entryPoint p i)).1)).1 ⟨_, rfl⟩ =
            stateLabel Γ b.1 y' (L.exitPoint (L.entryPoint p i)).1 := by
        rintro v rfl hh
        exact (congrFun (congrArg Prod.fst hh) ⟨_, rfl⟩).symm
      exact key _ (L.vert_exitPoint (L.entryPoint_side p _)) h1
    have hf' : (ℓ (Γ.vert (L.entryPoint p (i + 1 : Fin (n + 1))).1)).1 ⟨_, rfl⟩ =
        stateLabel Γ b.1 x' (L.entryPoint p (i + 1 : Fin (n + 1))).1 :=
      (congrFun (congrArg Prod.fst g1) ⟨_, rfl⟩).symm
    have hswap : ∀ d d' (hd : d = d'), (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ = (ℓ (Γ.vert d')).1 ⟨d', rfl⟩ := by
      rintro d _ rfl
      rfl
    rw [hz', hswap _ _ hflip, hf', e2, f3, ← hflip, Γ.edge_flip_apply]
    by_cases ho : b.1 (Γ.edge (L.exitPoint (L.entryPoint p i)).1) =
        (L.exitPoint (L.entryPoint p i)).1
    · have hno : b.1 (Γ.edge (L.exitPoint (L.entryPoint p i)).1) ≠
          Γ.flip (L.exitPoint (L.entryPoint p i)).1 := by
        rw [ho]
        exact (Γ.flip_ne _).symm
      rw [if_pos ho, if_neg hno]
    · rw [if_neg ho, if_pos (b.2.dir_edge_eq_flip ho)]
  -- a dart off the loop keeps its label
  have hrest : ∀ d, (∀ i : Fin (n + 1), d ≠ (L.exitPoint (L.entryPoint p i)).1 ∧
      Γ.flip d ≠ (L.exitPoint (L.entryPoint p i)).1) →
      (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ = T.dartLabel Γ c (b.1 (Γ.edge d)) := by
    intro d hd
    rcases hloc (Γ.vert d) with ⟨-, he, -⟩ | ⟨i, hi, hiv, y', y, j', j, h1, h2, h3, h4⟩
    · exact congrFun (congrArg Prod.fst he) ⟨d, rfl⟩
    · obtain ⟨-, -, e5⟩ := stateLabel_of_visitMatrix_ne_zero L hΓ (L.entryPoint_mem_loop p i)
        (L.entryPoint_side p i) h4
      have ha : d ≠ (L.entryPoint p i).1 := by
        intro e
        obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k + 1 = ⟨i, hn ▸ hi⟩ := ⟨_, sub_add_cancel _ 1⟩
        have h := edge_exitPoint_entryPoint (L := L) hn k
        rw [hk] at h
        rcases (Γ.edge_eq_iff _ _).1 h with e' | e'
        · exact L.dart_ne_exitPoint_dart (L.entryPoint_mem_loop p _) (L.entryPoint_mem_loop p _)
            (L.entryPoint_side p _) (L.entryPoint_side p _) e'
        · exact (hd k).2 (by rw [e, e', Γ.flip_flip])
      have hz : d ≠ (L.exitPoint (L.entryPoint p i)).1 := (hd ⟨i, hn ▸ hi⟩).1
      have hl : (stateConfig Γ b.1 (Γ.vert d) y').1 ⟨d, rfl⟩ =
          (stateConfig Γ b.1 (Γ.vert d) y).1 ⟨d, rfl⟩ := e5 d hiv.symm ha hz
      rw [h1, h2] at hl
      exact hl
  intro d
  by_cases hd : b.1 (Γ.edge d) = d
  · have hswap : ∀ d' (h : d' = d), (ℓ (Γ.vert d')).1 ⟨d', rfl⟩ = (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ := by
      rintro d' rfl
      rfl
    exact hswap _ hd
  · have hflip := b.2.dir_edge_eq_flip hd
    have hswap : ∀ d' (h : d' = Γ.flip d),
        (ℓ (Γ.vert d')).1 ⟨d', rfl⟩ = (ℓ (Γ.vert (Γ.flip d))).1 ⟨Γ.flip d, rfl⟩ := by
      rintro d' rfl
      rfl
    rw [hswap _ hflip]
    by_cases hex : ∀ i : Fin (n + 1), d ≠ (L.exitPoint (L.entryPoint p i)).1 ∧
        Γ.flip d ≠ (L.exitPoint (L.entryPoint p i)).1
    · rw [hrest d hex, hrest (Γ.flip d) fun i => ⟨(hex i).2, by rw [Γ.flip_flip]; exact (hex i).1⟩,
        Γ.edge_flip_apply]
    · push Not at hex
      obtain ⟨i, hi⟩ := hex
      have hswap' : ∀ d₁ d₂ (h : d₁ = d₂),
          (ℓ (Γ.vert d₁)).1 ⟨d₁, rfl⟩ = (ℓ (Γ.vert d₂)).1 ⟨d₂, rfl⟩ := by
        rintro d₁ _ rfl
        rfl
      by_cases hdz : d = (L.exitPoint (L.entryPoint p i)).1
      · rw [hswap' d _ hdz, hswap' (Γ.flip d) _ (congrArg Γ.flip hdz)]
        exact (hloop i).symm
      · have hfz := hi hdz
        rw [hswap' (Γ.flip d) _ hfz, hswap' d (Γ.flip (L.exitPoint (L.entryPoint p i)).1)
          (by rw [← hfz, Γ.flip_flip])]
        exact hloop i

/-- A network of loop tensors keeps admissibility, so it commutes with the vertex projections. -/
theorem commute_vertexProj_walkerWangLoopOp (v : V) (p : P) (s : M) :
    Commute (T.vertexProj Γ b v) (T.walkerWangLoopOp B Γ b L p s) := by
  rw [walkerWangLoopOp_eq_tensorNetwork hΓ, tensorNetwork, vertexProj, Commute, SemiconjBy,
    ← map_mul, ← map_mul]
  congr 1
  ext c' c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  rcases eq_or_ne (∑ g : E → Option (Σ a b c, T.V a b c), ∏ v,
      T.loopTensor B Γ b L p s v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)
        fun d => g (Γ.edge d.1)) 0 with h | h
  · rw [h, mul_zero, zero_mul]
  · obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hiff : T.IsAdmissibleAt Γ b.1 c' v ↔ T.IsAdmissibleAt Γ b.1 c v := by
      rw [isAdmissibleAt_iff_exists_stateConfig b.2 hΓ, isAdmissibleAt_iff_exists_stateConfig b.2 hΓ]
      rcases loopTensor_ne_zero (Finset.prod_ne_zero_iff.1 hg v (Finset.mem_univ v)) with
        ⟨-, he, -⟩ | ⟨i, -, -, y', y, -, -, h1, h2, -, -⟩
      · rw [he]
      · exact iff_of_true ⟨y', h1.symm⟩ ⟨y, h2.symm⟩
    rw [if_congr hiff rfl rfl, mul_comm]

end FusionTheory
