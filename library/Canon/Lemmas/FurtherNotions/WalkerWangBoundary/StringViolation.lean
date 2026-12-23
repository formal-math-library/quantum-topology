/-
The ends of a string violate the vertex terms.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.EmptyEnds
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringImage

/-!
# A string with two ends violates the vertex terms behind its ends

On the part of a state in which the edges at the two vertices behind the ends are empty, a string
is isometric, and it puts its label on one edge at each of these vertices, whose other edges stay
empty.

## Main results

* `FurtherNotions.WalkerWang.exists_stringTensor_apply_ne_zero`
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

omit [Fintype D] [DecidableEq D] in
/-- There is one junction of the string `s` on an empty edge, and for a string other than the
vacuum the edge is not empty behind it. -/
theorem exists_junction (T : FusionTheory M) (o : Bool) (s : M) :
    ∃ ψ : Σ a b c, T.V a b c, ψ.1 = s ∧ junctionOld o ψ = T.one ∧
      (∀ ψ' : Σ a b c, T.V a b c, ψ'.1 = s → junctionOld o ψ' = T.one → ψ' = ψ) ∧
        (s ≠ T.one → junctionNew o ψ ≠ T.one) := by
  cases o
  · refine ⟨⟨s, T.dual s, T.one, T.cup s⟩, rfl, rfl, ?_, fun hs h => hs ?_⟩
    · rintro ⟨a, c, u, ψ⟩ ha hu
      obtain rfl : a = s := ha
      obtain rfl : u = T.one := hu
      obtain rfl := T.eq_dual_of_V_one ψ
      have := T.subsingleton_V_one a (T.dual a)
      rw [Subsingleton.elim ψ]
    · rw [← T.dual_dual s, show T.dual s = T.one from h]
      exact (T.eq_dual_of_V_one (T.unitL T.one)).symm
  · refine ⟨⟨s, T.one, s, T.unitL s⟩, rfl, rfl, ?_, fun hs h => hs h⟩
    rintro ⟨a, c, u, ψ⟩ ha hc
    obtain rfl : a = s := ha
    obtain rfl : c = T.one := hc
    obtain rfl := T.vacuum_right _ _ ψ
    rw [T.unitL_unique _ ψ]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Agreement away from a string is symmetric and transitive. -/
theorem AgreeOff.trans_symm {c₁ c₂ c₃ : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : AgreeOff b L p m c₁ c₂) : AgreeOff b L p m c₁ c₃ ↔ AgreeOff b L p m c₃ c₂ :=
  ⟨fun h' => ⟨fun e he => (h'.1 e he).symm.trans (h.1 e he),
      fun v hv => (h'.2 v hv).symm.trans (h.2 v hv)⟩,
    fun h' => ⟨fun e he => (h.1 e he).trans (h'.1 e he).symm,
      fun v hv => (h.2 v hv).trans (h'.2 v hv).symm⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A configuration has at most one family of states. -/
theorem AreStates.unique {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {X X' : stringVertices L p m → Σ a b c, T.V a b c} (h : AreStates b L p m c X)
    (h' : AreStates b L p m c X') : X = X' :=
  funext fun v => stateConfig_injective b.2 L.trivalent v.1 ((h v).trans (h' v).symm)

omit [Fintype V] [Fintype E] in
/-- The sum over the junctions of the entries of a string between two configurations with given
states. -/
theorem sum_visitProduct (hm : m < L.visitCount p) {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {X' X : stringVertices L p m → Σ a b c, T.V a b c} (h' : AreStates b L p m c' X')
    (h : AreStates b L p m c X) :
    ∑ g : Fin (m + 1) → Σ a b c, T.V a b c, visitProduct B b L p s c' c g =
      ∑ ψ', ∑ ψ, stringTransfer B b L p m s (X', ψ') (X, ψ) := by
  classical
  refine (sum_stringTransfer hm s c' c).symm.trans ((Finset.sum_congr rfl fun Y' _ =>
    Finset.sum_congr rfl fun Y _ => if_congr forall_isStateAt_iff_areStates rfl rfl).trans ?_)
  rw [Fintype.sum_eq_single X', Fintype.sum_eq_single X, if_pos ⟨h', h⟩]
  · exact fun Y hY => if_neg fun hh => hY (hh.2.unique h)
  · exact fun Y' hY' => Finset.sum_eq_zero fun Y _ => if_neg fun hh => hY' (hh.1.unique h')

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The vertex from which a string comes is none of those that it passes. -/
theorem vert_flip_start_notMem (hm : m < L.visitCount p) :
    Γ.vert (Γ.flip (L.start p).1) ∉ stringVertices L p m := by
  intro h
  obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hi
  obtain ⟨k, hk⟩ : ∃ k, L.visitCount p = k + 1 := ⟨L.visitCount p - 1, by omega⟩
  have hlast : L.nextEntry (L.entryPoint p k) = L.start p := by
    rw [← L.entryPoint_succ, ← hk, L.entryPoint_visitCount]
  rw [← hlast, L.nextEntry_dart (L.entryPoint_side p k), Γ.flip_flip,
    L.vert_exitPoint (L.entryPoint_side p k)] at hiv
  have h := (existsUnique_visit L.trivalent (vert_entryPoint_mem (L := L) p i)).unique
    ⟨by omega, rfl⟩ ⟨by omega, hiv.symm⟩ (y₂ := k)
  omega

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The vertex to which a string goes is none of those that it passes. -/
theorem vert_entryPoint_notMem (hm : m < L.visitCount p) :
    Γ.vert (L.entryPoint p m).1 ∉ stringVertices L p m := by
  intro h
  obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hi
  have h := (existsUnique_visit L.trivalent (vert_entryPoint_mem (L := L) p i)).unique
    ⟨by omega, rfl⟩ ⟨hm, hiv.symm⟩
  omega

omit [Fintype V] [Fintype E] in
/-- A configuration is determined by its states along a string and by what it shows elsewhere. -/
theorem eq_of_agreeOff (hm0 : 0 < m) {c c₀ : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : AgreeOff b L p m c c₀) {X : stringVertices L p m → Σ a b c, T.V a b c}
    (hX : AreStates b L p m c X) (hX₀ : AreStates b L p m c₀ X) : c = c₀ := by
  have hv : ∀ v ∈ stringVertices L p m, localConfig Γ b.1 c v = localConfig Γ b.1 c₀ v :=
    fun v hv => (hX ⟨v, hv⟩).symm.trans (hX₀ ⟨v, hv⟩)
  have he : ∀ e, T.dartLabel Γ c (b.1 e) = T.dartLabel Γ c₀ (b.1 e) := by
    intro e
    by_cases hk : ∃ k ≤ m, Γ.edge (L.entryPoint p k).1 = e
    · obtain ⟨d, hd, rfl⟩ : ∃ d, Γ.vert d ∈ stringVertices L p m ∧ Γ.edge d = e := by
        obtain ⟨k, hkm, rfl⟩ := hk
        rcases Nat.lt_or_ge k m with h' | h'
        · exact ⟨_, vert_mem_stringVertices h', rfl⟩
        · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
          refine ⟨(L.exitPoint (L.entryPoint p i)).1, ?_, edge_exitPoint_eq i⟩
          rw [L.vert_exitPoint (L.entryPoint_side p i)]
          exact vert_mem_stringVertices (by omega)
      exact congrFun (congrArg Prod.fst (hv _ hd)) ⟨d, rfl⟩
    · exact h.1 e fun k hkm hke => hk ⟨k, hkm, hke⟩
  refine localConfig_injective b.2 (funext fun v => ?_)
  by_cases hvm : v ∈ stringVertices L p m
  · exact hv v hvm
  · exact Prod.ext (funext fun d => he _) (h.2 v hvm)

/-- **The ends of a string.** Let a state be admissible at every vertex, and let the edges at the
two vertices behind the ends of the string be empty in one of its configurations. Then a string
other than the vacuum takes the state to one with a configuration that is admissible at neither of
these two vertices. -/
theorem exists_stringTensor_apply_ne_zero (hm0 : 0 < m) (hm : m < L.visitCount p)
    (hs : s ≠ T.one)
    (huw : Γ.vert (Γ.flip (L.start p).1) ≠ Γ.vert (L.entryPoint p m).1)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hΩ : ∀ c, Ω c ≠ 0 → ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    {c₀ : (x : E ⊕ V) → T.SiteBasis Γ x} (hc₀ : Ω c₀ ≠ 0)
    (hempty : ∀ d, Γ.vert d = Γ.vert (Γ.flip (L.start p).1) ∨
      Γ.vert d = Γ.vert (L.entryPoint p m).1 → T.dartLabel Γ c₀ (b.1 (Γ.edge d)) = T.one) :
    ∃ c', tensorNetwork Γ b (stringTensor B b L p m s) Ω c' ≠ 0 ∧
      ¬ T.IsAdmissibleAt Γ b.1 c' (Γ.vert (Γ.flip (L.start p).1)) ∧
      ¬ T.IsAdmissibleAt Γ b.1 c' (Γ.vert (L.entryPoint p m).1) := by
  classical
  have hΓ := L.trivalent
  have hu := vert_flip_start_notMem hm
  have hw := vert_entryPoint_notMem hm
  -- the edges behind the ends of the string
  have hoff : ∀ d, Γ.vert d ∉ stringVertices L p m → d ≠ Γ.flip (L.start p).1 →
      d ≠ (L.entryPoint p m).1 → ∀ k ≤ m, Γ.edge (L.entryPoint p k).1 ≠ Γ.edge d := by
    intro d hd h1 h2 k hk
    refine edge_entryPoint_ne hd (fun he => ?_) hk
    simp only [endEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he
    · rcases (Γ.edge_eq_iff _ _).1 he.symm with e | e
      · exact hd (e ▸ vert_mem_stringVertices hm0)
      · exact h1 e
    · rcases (Γ.edge_eq_iff _ _).1 he.symm with e | e
      · exact h2 e
      · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
        rw [L.entryPoint_succ, L.nextEntry_dart (L.entryPoint_side p i), Γ.flip_flip] at e
        refine hd (e ▸ ?_)
        rw [L.vert_exitPoint (L.entryPoint_side p i)]
        exact vert_mem_stringVertices (by omega)
  -- away from the string the edges at the two vertices are empty
  have hrest : ∀ c, AgreeOff b L p m c c₀ → ∀ d, (Γ.vert d = Γ.vert (Γ.flip (L.start p).1) →
      d ≠ Γ.flip (L.start p).1 → T.dartLabel Γ c (b.1 (Γ.edge d)) = T.one) ∧
      (Γ.vert d = Γ.vert (L.entryPoint p m).1 →
        d ≠ (L.entryPoint p m).1 → T.dartLabel Γ c (b.1 (Γ.edge d)) = T.one) := by
    intro c hc d
    refine ⟨fun hd hne => ?_, fun hd hne => ?_⟩
    · rw [hc.1 _ (hoff d (by rwa [hd]) hne fun e => huw (by rw [← hd, e]))]
      exact hempty d (Or.inl hd)
    · rw [hc.1 _ (hoff d (by rwa [hd]) (fun e => huw (by rw [← hd, e])) hne)]
      exact hempty d (Or.inr hd)
  have hgood : ∀ c, AgreeOff b L p m c c₀ →
      (T.IsAdmissibleAt Γ b.1 c (Γ.vert (Γ.flip (L.start p).1)) →
        T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one) ∧
      (T.IsAdmissibleAt Γ b.1 c (Γ.vert (L.entryPoint p m).1) →
        T.dartLabel Γ c (b.1 (Γ.edge (L.entryPoint p m).1)) = T.one) := by
    intro c hc
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := dartLabel_eq_one_of_forall hΓ h fun d => (hrest c hc d).1
      rwa [Γ.edge_flip_apply] at h'
    · exact dartLabel_eq_one_of_forall hΓ h fun d => (hrest c hc d).2
  obtain ⟨ψA, hA1, hA2, hA3, hA4⟩ := exists_junction T (loopAlong Γ b L p (Γ.edge (L.start p).1)) s
  obtain ⟨ψB, hB1, hB2, hB3, hB4⟩ :=
    exists_junction T (loopAlong Γ b L p (Γ.edge (L.entryPoint p m).1)) s
  -- a configuration with amplitude has states
  have hstates : ∀ c, Ω c ≠ 0 → ∃ X, AreStates b L p m c X := by
    intro c hc
    choose X hX using fun v : stringVertices L p m =>
      (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c v.1).1 (hΩ c hc v.1)
    exact ⟨X, fun v => (hX v).symm⟩
  obtain ⟨X₀, hX₀⟩ := hstates c₀ hc₀
  by_contra! H
  let Tr := stringTransfer B b L p m s
  -- the image of the part of the state that agrees with `c₀` away from the string
  let A : (stringVertices L p m → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ := fun Y =>
    ∑ c, if AgreeOff b L p m c c₀ then
      Ω c * ∑ X, if AreStates b L p m c X then Tr Y (X, ψA) else 0 else 0
  have hsum : ∀ c X Y, AreStates b L p m c X →
      (∑ X, if AreStates b L p m c X then Tr Y (X, ψA) else 0) = Tr Y (X, ψA) := fun c X Y hX =>
    (Fintype.sum_eq_single X fun X' hX' => if_neg fun h => hX' (h.unique hX)).trans (if_pos hX)
  have hzero : ∀ Y, star (Tr Y (X₀, ψA)) * A Y = 0 := by
    rintro ⟨X', ψ'⟩
    by_cases hY : Tr (X', ψ') (X₀, ψA) = 0
    · rw [hY, star_zero, zero_mul]
    obtain ⟨c', hc', hX', hn1, hn2⟩ := exists_agreeOff_of_stringTransfer_ne_zero hm hX₀ hY
    obtain ⟨-, hψ1, hψ2⟩ := labels_of_stringTransfer_ne_zero hm0 hm hX₀ hY
    obtain rfl : ψ' = ψB := hB3 _ hψ1 (hψ2.symm.trans (hempty _ (Or.inr rfl)))
    have hW : tensorNetwork Γ b (stringTensor B b L p m s) Ω c' = 0 := by
      by_contra hne
      have h1 : ¬ T.IsAdmissibleAt Γ b.1 c' (Γ.vert (Γ.flip (L.start p).1)) := fun h =>
        hA4 hs (hn1.symm.trans ((hgood c' hc').1 h))
      exact hB4 hs (hn2.symm.trans ((hgood c' hc').2 (H c' hne h1)))
    suffices h : A (X', ψ') = tensorNetwork Γ b (stringTensor B b L p m s) Ω c' by
      rw [h, hW, mul_zero]
    rw [tensorNetwork_stringTensor hm0 hm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.of_apply]
    by_cases hc : AgreeOff b L p m c c₀
    · rw [if_pos hc, if_pos (hc'.trans_symm.2 hc), mul_comm]
      by_cases h0 : Ω c = 0
      · rw [h0, mul_zero, mul_zero]
      obtain ⟨X, hX⟩ := hstates c h0
      have hl1 := (hgood c hc).1 (hΩ c h0 _)
      have hl2 := (hgood c hc).2 (hΩ c h0 _)
      rw [hsum c X _ hX, sum_visitProduct hm hX' hX, Fintype.sum_eq_single ψ',
        Fintype.sum_eq_single ψA]
      · intro ψ hψ
        by_contra hne
        obtain ⟨⟨h1, h2⟩, -⟩ := labels_of_stringTransfer_ne_zero hm0 hm hX hne
        exact hψ (hA3 ψ h1 (h2.symm.trans hl1))
      · intro ψ'' hψ
        refine Finset.sum_eq_zero fun ψ _ => ?_
        by_contra hne
        obtain ⟨-, h1, h2⟩ := labels_of_stringTransfer_ne_zero hm0 hm hX hne
        exact hψ (hB3 ψ'' h1 (h2.symm.trans hl2))
    · rw [if_neg hc, if_neg fun h => hc (hc'.trans_symm.1 h), zero_mul]
  have htotal : ∑ Y, star (Tr Y (X₀, ψA)) * A Y = Ω c₀ := by
    have hl0 := hempty (Γ.flip (L.start p).1) (Or.inl rfl)
    rw [Γ.edge_flip_apply, ← hA2, loopAlong_entry (L.start_mem_loop p) (L.start_mid p)] at hl0
    have hcol : ∀ X, ∑ Y, star (Tr Y (X₀, ψA)) * Tr Y (X, ψA) = if X₀ = X then 1 else 0 := by
      intro X
      have h := conjTranspose_mul_stringTransfer (B := B) hm hX₀ hA1 hl0 (X, ψA)
      simpa [Matrix.mul_apply, conjTranspose_apply, Prod.ext_iff] using h
    have hterm : ∀ c, ∑ Y, star (Tr Y (X₀, ψA)) * (if AgreeOff b L p m c c₀ then
        Ω c * ∑ X, if AreStates b L p m c X then Tr Y (X, ψA) else 0 else 0) =
        if c = c₀ then Ω c₀ else 0 := by
      intro c
      by_cases hc : AgreeOff b L p m c c₀
      · by_cases h0 : Ω c = 0
        · have hne : c ≠ c₀ := fun h => hc₀ (h ▸ h0)
          simp [h0, hne]
        obtain ⟨X, hX⟩ := hstates c h0
        simp only [if_pos hc, hsum c X _ hX, mul_left_comm _ (Ω c), ← Finset.mul_sum, hcol]
        by_cases hXX : X₀ = X
        · subst hXX
          obtain rfl := eq_of_agreeOff hm0 hc hX hX₀
          simp
        · rw [if_neg hXX, mul_zero, if_neg]
          rintro rfl
          exact hXX (hX₀.unique hX)
      · have hne : c ≠ c₀ := fun h => hc (h ▸ ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        simp [hc, hne]
    simp only [A, Finset.mul_sum (s := (Finset.univ : Finset ((x : E ⊕ V) → T.SiteBasis Γ x)))]
    rw [Finset.sum_comm]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hc₀ (htotal.symm.trans (Finset.sum_eq_zero fun Y _ => hzero Y))

end FurtherNotions.WalkerWang
