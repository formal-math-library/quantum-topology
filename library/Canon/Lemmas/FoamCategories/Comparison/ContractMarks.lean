/-
Exclusion of several marks.
-/
import Canon.Lemmas.FoamCategories.Comparison.FactorLists
import Canon.Lemmas.FoamCategories.Comparison.MarkExclusion

/-!
# Exclusion of several marks

A list of arcs, each with one of its two marks chosen to go, can be left out one by one if every
other mark of an arc outlives it.

* `FoamCat.ColouredKR.Contracts`: the condition on the arcs and on the map of marks.
* `FoamCat.ColouredKR.sameTotal_contract`: the exclusion.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k : Type} [CommRing k] {P Q R : Type} {colP : P → ℕ} {colQ : Q → ℕ} {colR : R → ℕ}

/-- The mark of an arc chosen to go: its start if the flag is true, its end otherwise. -/
def goneMark (A : Bool × Arc colP) : P :=
  if A.1 then A.2.1.2 else A.2.1.1

/-- The other mark of the arc. -/
def keptMark (A : Bool × Arc colP) : P :=
  if A.1 then A.2.1.1 else A.2.1.2

/-- The map `π` with section `s` identifies the marks along the arcs, and every other mark of an
arc goes later or not at all. -/
structure Contracts (L : List (Bool × Arc colP)) (π : P → Q) (s : Q → P) : Prop where
  /-- The section. -/
  sec : ∀ y, π (s y) = y
  /-- The arcs join marks with one image. -/
  merged : ∀ A ∈ L, π A.2.1.1 = π A.2.1.2
  /-- No arc is a loop. -/
  loop : ∀ A ∈ L, goneMark A ≠ keptMark A
  /-- A mark that has gone is not met again. -/
  order : L.Pairwise fun A B => goneMark B ≠ goneMark A ∧ keptMark B ≠ goneMark A
  /-- Every mark is kept or goes. -/
  complete : ∀ x, x ∈ L.map goneMark ∨ s (π x) = x
  /-- Kept marks do not go. -/
  disjoint : ∀ y, s y ∉ L.map goneMark

/-- Renamings compose. -/
theorem pushHom_comp {π : P → Q} {ρ : Q → R} {σ : P → R} (hπ : ∀ p, colQ (π p) = colP p)
    (hρ : ∀ p, colR (ρ p) = colQ p) (hσ : ∀ p, colR (σ p) = colP p) (h : ∀ p, ρ (π p) = σ p) :
    (pushHom k ρ hρ).toRingHom.comp (pushHom k π hπ).toRingHom =
      (pushHom k σ hσ).toRingHom := by
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pushHom,
    rename_rename]
  exact congrArg (fun f => rename f p) (funext fun v => sigma_fin_ext (h v.1) rfl)

/-- **The arcs can be left out**, the marks being identified along them. -/
theorem sameTotal_contract {γ : ℤ} {N : ℕ} (L : List (Bool × Arc colP)) (π : P → Q) (s : Q → P)
    (h : Contracts L π s) (hπ : ∀ p, colQ (π p) = colP p)
    (F : List (Factor k (Σ p, Fin (colP p)))) :
    SameTotal MarkedWeb.varDegree MarkedWeb.varDegree γ
      (listFamily (L.map (fun A => A.2.factor k N) ++ F))
      (listFamily (F.map (Factor.map · (pushHom k π hπ).toRingHom))) := by
  classical
  induction hn : L.length generalizing P with
  | zero =>
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero hn
    have hl : ∀ x, s (π x) = x := fun x => (h.complete x).resolve_left (by simp)
    refine sameTotal_map F (pushHom k π hπ) ⟨rename_injective _ ?_, rename_surjective _ ?_⟩
      fun p j hp => isWeightedHomogeneous_pushHom π hπ hp
    · intro v w hvw
      exact sigma_fin_ext (by
        rw [← hl v.1, ← hl w.1]
        exact congrArg (fun u => s u.1) hvw) (congrArg (fun u => (u.2 : ℕ)) hvw :)
    · intro v
      exact ⟨⟨s v.1, Fin.cast (by rw [← hπ, h.sec]) v.2⟩, sigma_fin_ext (h.sec v.1) rfl⟩
  | succ n ih =>
    obtain ⟨A, L', rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    set g := goneMark A with hgdef
    set o := keptMark A with hodef
    have hgo : g ≠ o := h.loop A List.mem_cons_self
    have hπgo : π g = π o := by
      have hm := h.merged A List.mem_cons_self
      simp only [hgdef, hodef, goneMark, keptMark]
      split_ifs
      · exact hm.symm
      · exact hm
    have hcgo : colP g = colP o := by rw [← hπ g, hπgo, hπ o]
    let ρ : P → {x // x ≠ g} := fun x => if hx : x = g then ⟨o, hgo.symm⟩ else ⟨x, hx⟩
    have hρg : ∀ x, x ≠ g → (ρ x : P) = x := fun x hx => by simp [ρ, hx]
    have hρval : ∀ x, π (ρ x).1 = π x := fun x => by
      by_cases hx : x = g
      · subst hx
        simp [ρ, hπgo]
      · rw [hρg x hx]
    let colP₁ : {x // x ≠ g} → ℕ := fun y => colP y.1
    have hρ : ∀ x, colP₁ (ρ x) = colP x := fun x => by
      change colP (ρ x).1 = colP x
      rw [← hπ (ρ x).1, hρval, hπ]
    have hA : ρ A.2.1.1 = ρ A.2.1.2 := by
      have key : ρ g = ρ o := Subtype.ext (by rw [hρg o hgo.symm]; simp [ρ])
      simp only [hgdef, hodef, goneMark, keptMark] at key
      split_ifs at key
      · exact key.symm
      · exact key
    obtain ⟨hfst, hpair⟩ := List.pairwise_cons.1 h.order
    let push₁ : Bool × Arc colP → Bool × Arc colP₁ :=
      fun B => (B.1, B.2.push ρ hρ)
    have hgone : ∀ B ∈ L', (goneMark (push₁ B)).1 = goneMark B ∧
        (keptMark (push₁ B)).1 = keptMark B := by
      intro B hB
      obtain ⟨h₁, h₂⟩ := hfst B hB
      have e : goneMark (push₁ B) = ρ (goneMark B) ∧ keptMark (push₁ B) = ρ (keptMark B) := by
        constructor <;> simp only [push₁, goneMark, keptMark, Arc.push] <;> split_ifs <;> rfl
      rw [e.1, e.2]
      exact ⟨hρg _ h₁, hρg _ h₂⟩
    have hs : ∀ y, s y ≠ g := fun y e => h.disjoint y (by simp [e, hgdef])
    have hmem : ∀ x : {x // x ≠ g}, x ∈ (L'.map push₁).map goneMark ↔
        x.1 ∈ (A :: L').map goneMark := by
      intro x
      simp only [List.map_map, List.mem_map, Function.comp_apply, List.mem_cons]
      refine ⟨fun ⟨B, hB, e⟩ => ⟨B, Or.inr hB, ?_⟩, fun ⟨B, hB, e⟩ => ?_⟩
      · rw [← e, (hgone B hB).1]
      · rcases hB with rfl | hB
        · exact absurd e.symm x.2
        · exact ⟨B, hB, Subtype.ext ((hgone B hB).1.trans e)⟩
    have h' : Contracts (L'.map push₁) (fun y => π y.1) fun y => ⟨s y, hs y⟩ := by
      refine ⟨h.sec, ?_, ?_, ?_, fun x => ?_, fun y hy => h.disjoint y ((hmem _).1 hy)⟩
      · simp only [List.mem_map, forall_exists_index, and_imp]
        rintro _ B hB rfl
        simpa [push₁, Arc.push, hρval] using h.merged B (List.mem_cons_of_mem _ hB)
      · simp only [List.mem_map, forall_exists_index, and_imp]
        rintro _ B hB rfl e
        exact h.loop B (List.mem_cons_of_mem _ hB) (by
          rw [← (hgone B hB).1, ← (hgone B hB).2, e])
      · rw [List.pairwise_map]
        refine hpair.imp_of_mem fun {B C} hB hC hBC => ⟨fun e => hBC.1 ?_, fun e => hBC.2 ?_⟩
        · rw [← (hgone B hB).1, ← (hgone C hC).1, e]
        · rw [← (hgone B hB).1, ← (hgone C hC).2, e]
      · rcases h.complete x.1 with hx | hx
        · exact Or.inl ((hmem x).2 hx)
        · exact Or.inr (Subtype.ext hx)
    intro hT
    let G : List (Factor k (Σ p, Fin (colP p))) := L'.map (fun B => B.2.factor k N) ++ F
    have step : SameTotal MarkedWeb.varDegree MarkedWeb.varDegree γ
        (listFamily ((A :: L').map (fun B => B.2.factor k N) ++ F))
        (fun i : Fin G.length => (G[(i : ℕ)]).map (pushHom k ρ hρ).toRingHom) := fun hT' => by
      refine transfer_arc (m := G.length) hT' A.2 rfl ?_ ρ hρ (fun y => ⟨y.1, Subtype.ext
        (hρg y.1 y.2)⟩) hA fun x y hxy hx hy => ?_
      · have := h.loop A List.mem_cons_self
        simp only [goneMark, keptMark] at this
        split_ifs at this
        · exact this.symm
        · exact this
      · by_cases hxg : x = g <;> by_cases hyg : y = g
        · rw [hxg, hyg]
        · have hyo : y = o := by
            rw [← hρg y hyg, ← hxy, hxg]
            simp [ρ]
          exfalso
          simp only [hgdef, hodef, goneMark, keptMark] at hxg hyo
          split_ifs at hxg hyo
          · exact hy hyo
          · exact hx hxg
        · have hxo : x = o := by
            rw [← hρg x hxg, hxy, hyg]
            simp [ρ]
          exfalso
          simp only [hgdef, hodef, goneMark, keptMark] at hyg hxo
          split_ifs at hyg hxo
          · exact hx hxo
          · exact hy hyg
        · rw [← hρg x hxg, hxy, hρg y hyg]
    have hlist : (L'.map push₁).map (fun B => B.2.factor k N) ++
        F.map (Factor.map · (pushHom k ρ hρ).toRingHom) =
          G.map (Factor.map · (pushHom k ρ hρ).toRingHom) := by
      simp only [G, List.map_append, List.map_map]
      congr 1
      exact List.map_congr_left fun B _ => (Arc.factor_map ρ hρ N B.2).symm
    have rest := ih (colP := colP₁) (L'.map push₁) (fun y => π y.1)
      (fun y => ⟨s y, hs y⟩) h' (fun y => hπ y.1) (F.map (Factor.map · (pushHom k ρ hρ).toRingHom))
      (by simpa using hn)
    refine ((step.trans ((sameTotal_congr (by simp) fun i => List.getElem_map _).trans
      (sameTotal_of_eq hlist.symm))).trans (rest.trans (sameTotal_of_eq ?_))) hT
    rw [List.map_map]
    exact List.map_congr_left fun G _ => (Factor.map_map G _ _).trans
      (congrArg (Factor.map G) (pushHom_comp hρ _ hπ hρval))

end FoamCat.ColouredKR
