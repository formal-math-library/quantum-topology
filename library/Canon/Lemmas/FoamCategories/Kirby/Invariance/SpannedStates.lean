/-
The windows of states of annuli at the region of a move.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionStates

/-!
# Spanned windows of states

Where the pairs inside a region go on outside it the multiplicities just outside are at least
those inside.  So the maps between the windows of such states, equal outside, are spanned by one:
of a state after an outside segment to itself, and between the whole cable and the state before a
last pass.

## Main results

* `FoamCat.TangleMarking.exists_spanned_states`: two such states.
* `FoamCat.TangleMarking.exists_spanned_prefix`, `FoamCat.TangleMarking.exists_spanned_birth`,
  `FoamCat.TangleMarking.exists_spanned_death`: **spanned windows of states**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r r' : ℕ} {u v : List Bool} {m : Fin r → ℕ} {a : ℕ}
  {T T' : FramedTangle r u v} {B R R' C : List (TangleLayer r)}

section Windows

variable {k : Type} [Field k] (M : TangleMarking T) {P₁ Q₁ : List (TangleStrand r')}
  {L₁ L₁' L : List (TangleLayer r')} {ρ : Option (Fin r') → Option (Fin r)}
  {g g₂ : Option (Fin r') → Prop} [DecidablePred g] [DecidablePred g₂]

/-- The pairs inside the layers from `b` to `b + d` go on outside. -/
abbrev IsClosedPairs (ls : List (TangleLayer r)) (b d : ℕ) (J : List (ℕ × ℕ)) : Prop :=
  ∀ s t : ℕ × ℕ, (b ≤ s.1 ∧ s.1 < b + d) → (t.1 < b ∨ b + d ≤ t.1) →
    (Follows ls s t ∨ Follows ls t s) → s ∈ J → t ∈ J

/-- **Spanned windows of two states**: the pairs inside go on outside, the same outside, and the
degree at most one less. -/
theorem exists_spanned_states (hR : IsMoveRegion P₁ L₁ L₁' Q₁) (hS : L = L₁ ∨ L = L₁')
    (hne : R ≠ []) (eL : L.map (renameLayer ρ) = R) (eT : T.layers = B ++ R ++ C)
    (hpt : ∀ c, (M.point c).1 ≤ B.length ∨ B.length + R.length ≤ (M.point c).1)
    (t : Fin r → ℤ) (i : Fin r) (ha : a ≤ m i) {δ δ₂ : ℤ} (hδ : -1 ≤ δ - δ₂)
    {J J₂ : List (ℕ × ℕ)}
    (hJ : ∀ s ∈ J, ∀ σ, segmentAt T.layers s = some σ → σ.strand.1 = some i)
    (hJ₂ : ∀ s ∈ J₂, ∀ σ, segmentAt T.layers s = some σ → σ.strand.1 = some i)
    (hin : ∀ s σ, segmentAt L s = some σ → (g σ.strand.1 ↔ (B.length + s.1, s.2) ∈ J))
    (hin₂ : ∀ s σ, segmentAt L s = some σ → (g₂ σ.strand.1 ↔ (B.length + s.1, s.2) ∈ J₂))
    (hcl : IsClosedPairs T.layers B.length R.length J)
    (hcl₂ : IsClosedPairs T.layers B.length R.length J₂)
    (hsame : ∀ s : ℕ × ℕ, (s.1 < B.length ∨ B.length + R.length ≤ s.1) → (s ∈ J ↔ s ∈ J₂))
    (S₁ W W₂ S₂ : List TowerStage) (l e : ℕ) (hl : towerAfter u.length S₁ = l)
    (hW : towerAfter l W = e) (hW₂ : towerAfter l W₂ = e)
    (e₁ : M.turnbackTower t m i J a δ = S₁ ++ (W ++ S₂))
    (e₂ : M.turnbackTower t m i J₂ a δ₂ = S₁ ++ (W₂ ++ S₂))
    (hl₁ : S₁.length = 2 * B.length) (hl₂ : W.length = 2 * R.length + 1)
    (hl₃ : W₂.length = 2 * R.length + 1) :
    ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ f, ∃ x : k, f = x • D := by
  have hpath := T.isPath
  subst eL
  simp only [List.length_map] at hpt hcl hcl₂ hsame hl₂ hl₃
  have hd := List.length_pos_iff.2 (fun e : L = [] => hne (by simp [e]))
  rw [eT] at hpath hJ hJ₂ hcl hcl₂
  simp only [turnbackTower_eq, eT] at e₁ e₂
  change levelTower u _ (cableBase m) (grownMultiplicity _ m J) a _ = _ at e₁
  change levelTower u _ (cableBase m) (grownMultiplicity _ m J₂) a _ = _ at e₂
  set ls := B ++ L.map (renameLayer ρ) ++ C with els
  have hlen : ls.length = B.length + L.length + C.length := by simp [els, Nat.add_assoc]
  -- the parts of the tower
  have cut : ∀ {μ : ℕ × ℕ → ℕ} {q : ℕ → ℤ} {A U : List TowerStage},
      (∀ s σ, segmentAt ls s = some σ → IsGrown (cableBase m) i σ.strand.1 (μ s)) →
      levelTower u ls (cableBase m) μ a q = A ++ (U ++ S₂) → A.length = 2 * B.length →
      U.length = 2 * L.length + 1 →
      U = junctionStage u ls (cableBase m) μ a q B.length ::
          stagePairs u ls (cableBase m) μ a q B.length L.length ∧
        towerAfter u.length A = (belowMultiplicities u ls (cableBase m) μ B.length).sum := by
    intro μ q A U hμ e hA hU
    have hroll : ∀ j ≤ ls.length, junctionStage u ls (cableBase m) μ a q 0 ::
        stagePairs u ls (cableBase m) μ a q 0 j =
          (List.range j).flatMap (levelStages u ls (cableBase m) μ a q) ++
            [junctionStage u ls (cableBase m) μ a q j] := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [stagePairs_add, ← List.cons_append, ih (by omega), List.range_succ,
          List.flatMap_append, List.flatMap_singleton, levelStages, stagePairs]
        simp [List.getElem?_eq_getElem (show j < ls.length by omega)]
    rw [levelTower_eq_stagePairs, hlen, stagePairs_add, stagePairs_add, Nat.zero_add,
      List.append_assoc, ← List.cons_append, hroll _ (by omega), List.append_assoc] at e
    obtain ⟨eA, eU⟩ := List.append_inj e
      ((length_flatMap_levelStages _ _ _ _ (by omega)).trans hA.symm)
    rw [List.singleton_append, ← List.cons_append] at eU
    obtain ⟨rfl, -⟩ := List.append_inj eU (by
      simp [length_stagePairs u ls (cableBase m) μ a q (show B.length + L.length ≤ ls.length by
        omega), hU])
    subst eA
    exact ⟨rfl, towerAfter_levels hpath hμ ha rfl (by omega)⟩
  have grown : ∀ {J : List (ℕ × ℕ)},
      (∀ s ∈ J, ∀ σ, segmentAt ls s = some σ → σ.strand.1 = some i) →
      ∀ s σ, segmentAt ls s = some σ →
        IsGrown (cableBase m) i σ.strand.1 (grownMultiplicity ls m J s) := by
    intro J hJ s σ hσ
    rw [grownMultiplicity_eq hσ]
    by_cases h : s ∈ J
    · exact Or.inr ⟨hJ s h σ hσ, by simp [h]⟩
    · exact Or.inl (by simp [h])
  obtain ⟨rfl, hm⟩ := cut (grown hJ) e₁ hl₁ hl₂
  obtain ⟨rfl, hm₂⟩ := cut (grown hJ₂) e₂ hl₁ hl₃
  -- the two ends
  obtain ⟨E, F, M₀, M₀', p₀, q₀, -, -, -, hP₁, hP₁', -⟩ := id hR
  have hP : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P₁ L Q₁ := by
    rcases hS with rfl | rfl <;> assumption
  have hls : ∀ j < L.length, ls[B.length + j]? = (L[j]?).map (renameLayer ρ) :=
    fun j hj => getElem?_regionLayer B C _ hj
  have inner : ∀ (δ : ℤ) j, 0 < j → j < L.length →
      M.levelShift (fun c => -t c + if c = i then δ else 0) (B.length + j) = 0 :=
    fun δ j _ _ => M.levelShift_eq_zero _ fun c => by have := hpt c; omega
  have ends : ∀ {J : List (ℕ × ℕ)} {g : Option (Fin r') → Prop} [DecidablePred g] (δ : ℤ),
      (∀ s ∈ J, ∀ σ, segmentAt ls s = some σ → σ.strand.1 = some i) →
      (∀ s σ, segmentAt L s = some σ → (g σ.strand.1 ↔ (B.length + s.1, s.2) ∈ J)) →
      IsClosedPairs ls B.length L.length J →
      IsWidened a (fun c => cableBase m (ρ c) + if g c then 2 else 0) P₁
          (belowMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) B.length) ∧
        IsWidened a (fun c => cableBase m (ρ c) + if g c then 2 else 0) Q₁
          (aboveMultiplicities u ls (cableBase m) (grownMultiplicity ls m J)
            (B.length + L.length)) := by
    intro J g _ δ hJ hin hcl
    obtain ⟨-, ea, eb⟩ := stagePairs_region (u := u) (a := a) (base := cableBase m)
      (μ := grownMultiplicity ls m J) (List.ne_nil_of_length_pos hd) hP hls
      (w := fun c => cableBase m (ρ c) + if g c then 2 else 0)
      (fun j s σ hσ => grownMultiplicity_region hin j s σ hσ) (inner δ)
    constructor
    · have h := (forall₂_widened hpath (carriesPairs_of_name ha hJ)
        (show B.length ≤ ls.length by omega)).1 fun s s' hs' hs hf hm =>
          hcl s' s ⟨by omega, by omega⟩ (Or.inl (by omega)) hf.symm hm
      rw [ea, List.forall₂_map_left_iff] at h
      exact h
    · have h := (forall₂_widened hpath (carriesPairs_of_name ha hJ)
        (show B.length + L.length ≤ ls.length by omega)).2 fun s s' hs' hs hf hm =>
          hcl s s' ⟨by omega, by omega⟩ (Or.inr (by omega)) hf hm
      rw [eb, List.forall₂_map_left_iff] at h
      exact h
  obtain ⟨wA, wD⟩ := ends δ hJ hin hcl
  obtain ⟨wA₂, wD₂⟩ := ends δ₂ hJ₂ hin₂ hcl₂
  have same : ∀ s : ℕ × ℕ, (s.1 < B.length ∨ B.length + L.length ≤ s.1) →
      grownMultiplicity ls m J s = grownMultiplicity ls m J₂ s := fun s hs => by
    simp only [grownMultiplicity, hsame s hs]
  have hA : belowMultiplicities u ls (cableBase m) (grownMultiplicity ls m J₂) B.length =
      belowMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) B.length := by
    rcases h : B.length with _ | j
    · rfl
    · simp only [belowMultiplicities, fun s => same (j, s) (Or.inl (show j < B.length by omega))]
  have hD : aboveMultiplicities u ls (cableBase m) (grownMultiplicity ls m J₂)
        (B.length + L.length) =
      aboveMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) (B.length + L.length) :=
    aboveMultiplicities_congr rfl (fun _ => rfl) fun s => (same _ (Or.inr le_rfl)).symm
  obtain rfl := hl.symm.trans hm
  refine exists_spanned_regionWindow (k := k)
    (w := fun c => cableBase m (ρ c) + if g c then 2 else 0)
    (w₂ := fun c => cableBase m (ρ c) + if g₂ c then 2 else 0) hR hS
    (List.ne_nil_of_length_pos hd) hpath (fun c => odd_add_ite _ _) (fun c => odd_add_ite _ _)
    (fun j s σ hσ => grownMultiplicity_region hin j s σ hσ)
    (fun j s σ hσ => grownMultiplicity_region hin₂ j s σ hσ) (inner δ) (inner δ₂) rfl hA rfl hD
    wA (hA ▸ wA₂) wD (hD ▸ wD₂) rfl ?_ hW hW₂
  have hsub : ∀ j, M.levelShift (fun c => -t c + if c = i then δ else 0) j -
      M.levelShift (fun c => -t c + if c = i then δ₂ else 0) j =
        if (M.point i).1 = j then δ - δ₂ else 0 := fun j => by
    simp only [levelShift, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i (fun c _ hc => by simp [hc]) (by simp)]
    split <;> simp
  have h₀ := hsub B.length
  have h₁ := hsub (B.length + L.length)
  split_ifs at h₀ h₁ <;> omega

/-- The pairs of a first piece of the way go on outside, if its two ends are outside. -/
theorem isClosedPairs_take (M : TangleMarking T) (i : Fin r) {b d p : ℕ}
    (h0 : ∀ s ∈ (M.path i).head?, s.1 < b ∨ b + d ≤ s.1)
    (hp : ∀ s ∈ ((M.path i).take p).getLast?, s.1 < b ∨ b + d ≤ s.1) :
    IsClosedPairs T.layers b d ((M.path i).take p) := by
  intro s t hs ht hf hm
  obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hm
  rw [List.length_take] at he
  rw [List.getElem_take] at hs hf
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by
    subst h
    have := h0 (M.path i)[0] (by simp [List.head?_eq_getElem?])
    omega
  have he1 : e + 1 < min p (M.path i).length := by
    by_contra h
    have := hp (M.path i)[e] (by
      rw [Option.mem_def, List.getLast?_eq_getElem?, List.length_take, List.getElem?_take,
        if_pos (by omega), show min p (M.path i).length - 1 = e by omega,
        List.getElem?_eq_getElem])
    omega
  rw [List.mem_take_iff_getElem]
  rcases hf with hf | hf
  · exact ⟨e + 1, he1,
      follows_right_unique T.isPath (M.follows_path i (by omega) (by omega) (Or.inl rfl)) hf⟩
  · exact ⟨e - 1, by omega,
      follows_left_unique T.isPath (M.follows_path i (by omega) (by omega) (Or.inl (by omega))) hf⟩

/-- The pairs of a whole component go on outside. -/
theorem isClosedPairs_path (M : TangleMarking T) (i : Fin r) {b d : ℕ} :
    IsClosedPairs T.layers b d (M.path i) := by
  intro s t _ _ hf hm
  obtain ⟨σ, hσ, hi⟩ := (M.isCircuit i).1.2.2.1 s hm
  rcases hf with hf | hf <;> obtain ⟨_, τ, h₁, h₂, -⟩ := id hf
  · exact (M.isCircuit i).2 t τ h₂ ((follows_name T.isPath hf hσ h₂).symm.trans hi)
  · exact (M.isCircuit i).2 t _ h₁ ((follows_name T.isPath hf h₁ hσ).trans hi)

/-- A piece outside is one segment on the second side too. -/
theorem getLast?_take_outside {b d d' : ℕ} {ps : List (List (ℕ × ℕ) × List (ℕ × ℕ))}
    (hcorr : ∀ z ∈ ps, Corresponds b d d' z.1 z.2) {n : ℕ}
    (hlast : ∀ z ∈ (ps.take n).getLast?, ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ z.1 = [s]) :
    ∀ s ∈ ((ps.take n).map Prod.snd).flatten.getLast?, s.1 < b ∨ b + d' ≤ s.1 := by
  intro s hs
  rcases List.eq_nil_or_concat' (ps.take n) with e | ⟨qs, z, e⟩
  · simp [e] at hs
  obtain ⟨s₀, hs₀, hz⟩ := hlast z (by simp [e])
  rcases hcorr z (List.mem_of_mem_take (i := n) (by simp [e])) with ⟨t', ht', -, ey⟩ | ⟨-, -, hx, -⟩
  · simp only [e, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, ey, List.append_nil, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq] at hs
    subst hs
    exact moveLevel_outside ht'
  · have := hx s₀ (by rw [hz]; exact List.mem_singleton_self _)
    omega

variable {M' : TangleMarking T'} {i : Fin r} {ps : List (List (ℕ × ℕ) × List (ℕ × ℕ))}
  {P₂ Q₂ : List (TangleStrand (r + 1))} {L₂ L₂' : List (TangleLayer (r + 1))}

/-- The first parts of corresponding ways go on outside on the second side. -/
theorem isClosedPairs_prefix (hps' : M'.path i = (ps.map Prod.snd).flatten)
    (hcorr : ∀ z ∈ ps, Corresponds B.length R.length R'.length z.1 z.2)
    (hhead : ∀ z ∈ ps.head?,
      ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ z.1 = [s]) {n : ℕ}
    (hlast : ∀ z ∈ (ps.take n).getLast?,
      ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ z.1 = [s]) :
    IsClosedPairs T'.layers B.length R'.length ((ps.take n).map Prod.snd).flatten := by
  have e := flatten_map_take Prod.snd ps n
  rw [← hps'] at e
  have hl := getLast?_take_outside hcorr hlast
  rw [e] at hl ⊢
  refine M'.isClosedPairs_take i (fun s hs => ?_) hl
  rw [hps'] at hs
  cases ps with
  | nil => simp at hs
  | cons z ps =>
    obtain ⟨s₀, hs₀, hz⟩ := hhead z rfl
    rcases hcorr z List.mem_cons_self with ⟨t', ht', -, ey⟩ | ⟨-, -, hx, -⟩
    · simp [ey] at hs
      subst hs
      exact moveLevel_outside ht'
    · have := hx s₀ (by rw [hz]; exact List.mem_singleton_self _)
      omega

/-- The whole way as the last state, and what it agrees with outside. -/
theorem turnbackTower_path_spec (eT' : T'.layers = B ++ R' ++ C)
    (hps' : M'.path i = (ps.map Prod.snd).flatten)
    (eL' : L₂'.map (renameLayer (mergeName i)) = R') {t t' : Fin r → ℤ} {m' : Fin r → ℕ}
    (hm : m' i = m i + 2) (hoth : ∀ c, c ≠ i → t' c = t c ∧ m' c = m c) (hti : t' i = t i) {n : ℕ}
    (hrun : ∀ z ∈ ps.drop n, ∀ s ∈ z.2, B.length ≤ s.1 ∧ s.1 < B.length + R'.length) :
    M'.colourTower t' m' = M'.turnbackTower t m i (M'.path i) a 0 ∧
      (∀ s σ, segmentAt L₂' s = some σ → (mergeName i σ.strand.1 = some i ↔
        (B.length + s.1, s.2) ∈ M'.path i)) ∧
      (∀ s : ℕ × ℕ, (s.1 < B.length ∨ B.length + R'.length ≤ s.1) →
        (s ∈ ((ps.take n).map Prod.snd).flatten ↔ s ∈ M'.path i)) ∧
      ∀ s ∈ M'.path i, ∀ σ, segmentAt T'.layers s = some σ → σ.strand.1 = some i := by
  refine ⟨?_, fun s σ hσ => ?_, fun s hs => ?_, fun s hs σ hσ => ?_⟩
  · rw [M'.turnbackTower_path t m i (tY := t') (mY := m') a hm hoth (δ := 0) (by omega),
      turnbackTower_nil]
  · have hlt : s.1 < R'.length := by
      have := (segmentAt_ends hσ).2.2.2
      rw [← eL', List.length_map]
      exact this
    have e : segmentAt T'.layers (B.length + s.1, s.2) =
        some ((σ.rename (mergeName i)).up B.length) := by
      rw [eT', segmentAt_shift B R' C hlt, ← eL', segmentAt_rename, hσ]
      rfl
    refine ⟨fun h => (M'.isCircuit i).2 _ _ e h, fun h => ?_⟩
    obtain ⟨σ', hσ', hi⟩ := (M'.isCircuit i).1.2.2.1 _ h
    rw [e, Option.some.injEq] at hσ'
    rw [← hi, ← hσ']
    rfl
  · refine ⟨fun h => hps' ▸ mem_flatten_of_mem_take h, fun h => ?_⟩
    rw [hps'] at h
    simp only [List.mem_flatten, List.mem_map] at h ⊢
    obtain ⟨_, ⟨z, hz, rfl⟩, hm'⟩ := h
    rw [← List.take_append_drop n ps, List.mem_append] at hz
    rcases hz with hz | hz
    · exact ⟨_, ⟨z, hz, rfl⟩, hm'⟩
    · have := hrun z hz s hm'
      omega
  · obtain ⟨σ', hσ', hi⟩ := (M'.isCircuit i).1.2.2.1 s hs
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    exact hi

variable (hne' : R' ≠ []) (eT' : T'.layers = B ++ R' ++ C)
  (hpt' : ∀ c, (M'.point c).1 ≤ B.length ∨ B.length + R'.length ≤ (M'.point c).1)
  (ha : a ≤ m i) (hps' : M'.path i = (ps.map Prod.snd).flatten)
  (hcorr : ∀ z ∈ ps, Corresponds B.length R.length R'.length z.1 z.2)
  (hhead : ∀ z ∈ ps.head?, ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ z.1 = [s])
  {n : ℕ} (hlast : ∀ z ∈ (ps.take n).getLast?,
    ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ z.1 = [s])
  (hR : IsMoveRegion P₂ L₂ L₂' Q₂) (eL' : L₂'.map (renameLayer (mergeName i)) = R')
  (hin' : ∀ s σ, segmentAt L₂' s = some σ → (σ.strand.1 = some (Fin.last r) ↔
    (B.length + s.1, s.2) ∈ ((ps.take n).map Prod.snd).flatten))

include hne' eT' hpt' ha hps' hcorr hhead hlast hR eL' hin'

/-- **The windows of a state after an outside segment** have spanned endomorphisms. -/
theorem exists_spanned_prefix (t : Fin r → ℤ) (δ : ℤ) (S₁ W W₂ S₂ : List TowerStage) (l e : ℕ)
    (hl : towerAfter u.length S₁ = l) (hW : towerAfter l W = e) (hW₂ : towerAfter l W₂ = e)
    (e₁ : M'.turnbackTower t m i ((ps.take n).map Prod.snd).flatten a δ = S₁ ++ (W ++ S₂))
    (e₂ : M'.turnbackTower t m i ((ps.take n).map Prod.snd).flatten a δ = S₁ ++ (W₂ ++ S₂))
    (hl₁ : S₁.length = 2 * B.length) (hl₂ : W.length = 2 * R'.length + 1)
    (hl₃ : W₂.length = 2 * R'.length + 1) :
    ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ f, ∃ x : k, f = x • D := by
  have hname : ∀ s ∈ ((ps.take n).map Prod.snd).flatten, ∀ σ,
      segmentAt T'.layers s = some σ → σ.strand.1 = some i := fun s hs σ hσ => by
    obtain ⟨σ', hσ', hi⟩ := (M'.isCircuit i).1.2.2.1 s (hps' ▸ mem_flatten_of_mem_take hs)
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    exact hi
  have hcl := isClosedPairs_prefix hps' hcorr hhead hlast
  exact M'.exists_spanned_states (g := (· = some (Fin.last r))) (g₂ := (· = some (Fin.last r)))
    hR (Or.inr rfl) hne' eL' eT' hpt' t i ha (by simp) hname hname hin' hin' hcl hcl
    (fun _ _ => Iff.rfl) S₁ W W₂ S₂ l e hl hW hW₂ e₁ e₂ hl₁ hl₂ hl₃

variable {t t' : Fin r → ℤ} {m' : Fin r → ℕ} (hm : m' i = m i + 2)
  (hoth : ∀ c, c ≠ i → t' c = t c ∧ m' c = m c) (hti : t' i = t i)
  (hrun : ∀ z ∈ ps.drop n, ∀ s ∈ z.2, B.length ≤ s.1 ∧ s.1 < B.length + R'.length)
  (S₁ W W₂ S₂ : List TowerStage) (l e : ℕ) (hl : towerAfter u.length S₁ = l)
  (hW : towerAfter l W = e) (hW₂ : towerAfter l W₂ = e)
  (hl₁ : S₁.length = 2 * B.length) (hl₂ : W.length = 2 * R'.length + 1)
  (hl₃ : W₂.length = 2 * R'.length + 1)

include hm hoth hti hrun hl₁ hl₂ hl₃ hl

/-- **A birth that ends with a pass** has spanned windows. -/
theorem exists_spanned_birth
    (e₁ : M'.turnbackTower t m i ((ps.take n).map Prod.snd).flatten a (-1) = S₁ ++ (W ++ S₂))
    (e₂ : M'.colourTower t' m' = S₁ ++ (W₂ ++ S₂)) :
    ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ f, ∃ x : k, f = x • D := by
  obtain ⟨hfull, hin₂, hsame, hname⟩ := turnbackTower_path_spec (a := a)
    eT' hps' eL' hm hoth hti hrun
  rw [hfull] at e₂
  exact M'.exists_spanned_states (g := (· = some (Fin.last r)))
    (g₂ := fun c => mergeName i c = some i) hR (Or.inr rfl) hne' eL' eT' hpt' t i ha (by simp)
    (fun s hs => hname s (hps' ▸ mem_flatten_of_mem_take hs)) hname hin' hin₂
    (isClosedPairs_prefix hps' hcorr hhead hlast) (M'.isClosedPairs_path i) hsame
    S₁ W W₂ S₂ l e hl hW hW₂ e₁ e₂ hl₁ hl₂ hl₃

/-- **A death that begins with a pass** has spanned windows. -/
theorem exists_spanned_death
    (e₁ : M'.colourTower t' m' = S₁ ++ (W ++ S₂))
    (e₂ : M'.turnbackTower t m i ((ps.take n).map Prod.snd).flatten a 1 = S₁ ++ (W₂ ++ S₂)) :
    ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ f, ∃ x : k, f = x • D := by
  obtain ⟨hfull, hin₂, hsame, hname⟩ := turnbackTower_path_spec (a := a)
    eT' hps' eL' hm hoth hti hrun
  rw [hfull] at e₁
  exact M'.exists_spanned_states (g := fun c => mergeName i c = some i)
    (g₂ := (· = some (Fin.last r))) hR (Or.inr rfl) hne' eL' eT' hpt' t i ha (by simp)
    hname (fun s hs => hname s (hps' ▸ mem_flatten_of_mem_take hs)) hin₂ hin'
    (M'.isClosedPairs_path i) (isClosedPairs_prefix hps' hcorr hhead hlast)
    (fun s hs => (hsame s hs).symm) S₁ W W₂ S₂ l e hl hW hW₂ e₁ e₂ hl₁ hl₂ hl₃

end Windows

end TangleMarking

end FoamCat

end
