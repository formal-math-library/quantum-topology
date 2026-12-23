/-
One layer of a foam on the coefficients of combinations of coloured paths.
-/
import Canon.Lemmas.FoamCategories.SymModel.VertexShift
import Canon.Lemmas.FoamCategories.SymModel.WebLattice

/-!
# One layer of a foam on coefficients

* `FoamCat.SymModel.stateOp_layer_apply`: the coefficient at a path above the layer is the
  weighted sum of those at the paths below it with the same surroundings.
* `FoamCat.SymModel.exists_window`: the colourings around a piece, cut into the piece's window
  and its two sides.
* `FoamCat.SymModel.isPath_pair`, `FoamCat.SymModel.mem_webSucc_split_zero`,
  `FoamCat.SymModel.mem_webSucc_merge_zero`: the paths of the small webs of the pieces.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ}

/-- The paths of two vertices. -/
theorem isPath_pair {l₁ l₂ : WebStep} {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} :
    IsPath (succStep webSucc) [l₁, l₂] c c' s ↔
      ∃ d ∈ webSucc l₂ c, c' ∈ webSucc l₁ d ∧ s = [c', d, c] := by
  simp only [IsPath, succStep]
  constructor
  · rintro ⟨d, s', ⟨e, s'', ⟨rfl, rfl⟩, hd, rfl⟩, hc, rfl⟩
    exact ⟨d, hd, hc, rfl⟩
  · rintro ⟨d, hd, hc, rfl⟩
    exact ⟨d, _, ⟨c, _, ⟨rfl, rfl⟩, hd, rfl⟩, hc, rfl⟩

/-- The colourings beyond a split of the first facet. -/
theorem mem_webSucc_split_zero {a : ℕ} {S : Finset (Fin n)} {l d : List (Finset (Fin n))} :
    d ∈ webSucc (.split 0 a) (S :: l) ↔
      (0 < a ∧ a < S.card) ∧ ∃ A ∈ S.powersetCard a, d = A :: (S \ A) :: l := by
  simp only [webSucc, splitSucc]
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

/-- The colourings beyond a merge of the first two facets. -/
theorem mem_webSucc_merge_zero {A B : Finset (Fin n)} {l d : List (Finset (Fin n))} :
    d ∈ webSucc (.merge 0) (A :: B :: l) ↔
      (Disjoint A B ∧ 0 < A.card ∧ 0 < B.card) ∧ d = (A ∪ B) :: l := by
  simp only [webSucc, mergeSucc]
  split_ifs with h
  · simp [h]
  · simp only [Finset.notMem_empty, false_iff]
    exact fun hd => h hd.1

/-- The colourings beyond a vertex one place to the right. -/
theorem mem_webSucc_split_one {a : ℕ} {A : Finset (Fin n)} {l d : List (Finset (Fin n))} :
    d ∈ webSucc (.split 1 a) (A :: l) ↔ ∃ d' ∈ webSucc (.split 0 a) l, d = A :: d' := by
  simp [webSucc, splitSucc, eq_comm]

/-- **The window of a piece.** The colourings on the two sides of a web above a piece are cut
into the window of the piece and the facets around it, and so are the paths below the piece. -/
theorem exists_window {g : FoamGen} {c c' : List (Finset (Fin n))}
    {t : List (List (Finset (Fin n)))} (hc : disjointOk g.reg c)
    (ht : IsPath (succStep webSucc) g.cod c c' t) :
    ∃ CL t₀ t₀' CR s₀, CL.length = g.left.length ∧ c = CL ++ t₀ ++ CR ∧ c' = CL ++ t₀' ++ CR ∧
      t₀.map Finset.card = g.piece.source ∧ t₀.Pairwise Disjoint ∧
      IsPath (succStep webSucc) g.piece.top t₀ t₀' s₀ ∧
      pathsBetween webSucc g.dom c c' = (pathsBetween webSucc g.piece.bottom t₀ t₀').image
        (List.map fun d => CL ++ d ++ CR) := by
  obtain ⟨⟨l, hl, hcl⟩, hdisj⟩ := hc
  cases hl
  obtain ⟨c₁, CR, rfl, h₁, -⟩ := List.map_eq_append_iff.1 hcl
  obtain ⟨CL, t₀, rfl, h₂, h₃⟩ := List.map_eq_append_iff.1 h₁
  have hlen : CL.length = g.left.length := by rw [← h₂, List.length_map]
  have hlt : t₀.length = g.piece.source.length := by rw [← h₃, List.length_map]
  obtain ⟨m, hm⟩ := wordLength_top g.piece
  obtain ⟨m', hm'⟩ := wordLength_bottom g.piece
  rw [FoamGen.cod, ← hlen, isPath_shift (hlt.symm ▸ hm)] at ht
  obtain ⟨t₀', s₀, hs₀, rfl, rfl⟩ := ht
  refine ⟨CL, t₀, t₀', CR, s₀, hlen, rfl, rfl, h₃,
    ((List.pairwise_append.1 ((List.pairwise_append.1 hdisj).1)).2.1), hs₀, ?_⟩
  rw [FoamGen.dom, ← hlen, pathsBetween_shift (hlt.symm ▸ hm')]

variable {K : Type*} [Field K] (x : Fin n → K)

/-- **The coefficients after one layer.** -/
theorem stateOp_layer_apply {o : Option (List ℕ)} {u v : List WebStep} {g : FoamGen}
    {w : List (List (Finset (Fin n))) →₀ K}
    (hw : w ∈ Finsupp.supported K K (disjointStates o (u ++ g.dom ++ v)))
    {pre t' post : List (List (Finset (Fin n)))} {c c' : List (Finset (Fin n))}
    (hpre : pre.length = u.length) (hpost : post.length = v.length)
    (ht' : IsPath (succStep webSucc) g.cod c c' t') :
    stateOp (foamLoc x) (FreeAlgebra.ι K (u, g, v)) w (pre ++ t' ++ post) =
      ∑ t ∈ pathsBetween webSucc g.dom c c', foamWeight x g t t' * w (pre ++ t ++ post) := by
  classical
  have key : ∀ s ∈ disjointStates o (u ++ g.dom ++ v),
      ((Finsupp.lapply (M := K) (R := K) (pre ++ t' ++ post)).comp
        (stateOp (foamLoc x) (FreeAlgebra.ι K (u, g, v)))) (single s 1) =
      (∑ t ∈ pathsBetween webSucc g.dom c c', foamWeight x g t t' •
        Finsupp.lapply (M := K) (R := K) (pre ++ t ++ post)) (single s 1) := by
    intro s hs
    obtain ⟨d, d₁, d₂, d₃, pre₀, t₀, post₀, rfl, hpre₀, hpost₀, -, -, -, ht₀, -⟩ :=
      IsPathState.exists_context stepsAllowed_disjointOk hs
    rw [LinearMap.comp_apply, foamLoc,
      stateOp_layer_weightLoc webSucc FoamGen.cod _ (u, g, v) hpre₀ hpost₀ ht₀,
      LinearMap.sum_apply, map_sum]
    simp only [LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases h : pre₀ = pre ∧ post₀ = post ∧ d₁ = c ∧ d₂ = c'
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rw [Finset.sum_eq_single t', if_pos rfl, Finset.sum_eq_single t₀, if_pos rfl]
      · intro t _ ht
        rw [if_neg]
        simpa [eq_comm] using ht
      · exact fun h => absurd ((mem_pathsBetween webSucc).2 ht₀) h
      · intro t _ ht
        rw [if_neg]
        simpa using ht
      · exact fun h => absurd ((mem_pathsBetween webSucc).2 ht') h
    · have hne : ∀ {w : List WebStep} {T T' : List (List (Finset (Fin n)))},
          IsPath (succStep webSucc) w d₁ d₂ T → IsPath (succStep webSucc) w c c' T' →
            pre₀ ++ T ++ post₀ ≠ pre ++ T' ++ post := by
        intro w T T' hT hT' e
        obtain ⟨e₁, rfl⟩ := List.append_inj' e (hpost₀.trans hpost.symm)
        obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (hpre₀.trans hpre.symm)
        obtain ⟨r, rfl⟩ := hT.exists_cons
        obtain ⟨r', hr'⟩ := hT'.exists_cons
        obtain ⟨q, hq⟩ := hT.exists_concat
        obtain ⟨q', hq'⟩ := hT'.exists_concat
        rw [hq] at hq'
        exact h ⟨rfl, rfl, (List.append_inj' hq' rfl).2 |> List.singleton_inj.1,
          (List.cons.inj hr').1⟩
      rw [Finset.sum_eq_zero fun T hT => if_neg
          (hne ((mem_pathsBetween webSucc).1 hT) ht'),
        Finset.sum_eq_zero fun T hT => if_neg
          (hne ht₀ ((mem_pathsBetween webSucc).1 hT))]
  rw [Finsupp.supported_eq_span_single] at hw
  have h := LinearMap.eqOn_span (Set.forall_mem_image.2 key) hw
  simpa [LinearMap.sum_apply] using h

end FoamCat.SymModel
