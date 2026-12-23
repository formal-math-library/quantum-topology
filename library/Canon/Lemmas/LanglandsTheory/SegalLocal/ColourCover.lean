import Canon.Lemmas.LanglandsTheory.SegalLocal.GlueMorphisms

/-!
# The cover of an operation by the parts at a colour

An operation with a colour `d` between its inputs and its output, every other colour over the
output having one Hecke input, is covered by the part after the inputs and the part over `d`.
Near a cluster of the output a cut is one of the part after unless the inputs over `d` there are
partly made; then it is one of that part off the labels of `d` and one of the part over `d` on the
disc around them, and the two meet in the node of `d` alone with all its labels punctured.

## Main results

* `LanglandsTheory.isCoveredByParts_colour`
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation

noncomputable section

namespace LanglandsTheory

section Closure

variable {ρ : FactorisationOperation.{w}}

/-- The node around all labels with given punctures whose inputs are some inputs and all those
before them. -/
@[reducible] def closureNode (hk : (colour ρ).isHecke = true) (J : Set (Label ρ))
    (W : Set (Fin ρ.src.index.card)) (hW : W ⊆ heckeInputs ρ) : ChainNode ρ where
  support := Set.univ
  punctured := J
  inputs := {x | ∃ b ∈ W, Relation.ReflTransGen (Precedes ρ) x b}
  isHecke := hk
  punctured_subset := Set.subset_univ J
  inputs_subset := by
    rintro x ⟨b, hb, h⟩
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨y, hy, -⟩
    · exact hW hb
    · exact (mem_heckeInputs_of_precedes hy).1
  mem_of_precedes _ _ h := fun ⟨b, hb, hab⟩ => ⟨b, hb, Relation.ReflTransGen.head h hab⟩

/-- An input with a label in a cluster meets it. -/
theorem meets_of_reaches {a : Fin ρ.src.index.card} {j i : Label ρ}
    (hk : (ρ.src.colour a).isHecke = true) (h : Reaches ρ a j)
    (hj : (colour ρ).cluster j i) :
    FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i a :=
  ⟨hk, h.1, h.2.choose, by rw [h.2.choose_spec]; exact hj⟩

/-- An input before one of a set of inputs that all meet a cluster which it meets itself is
before it at that cluster. -/
theorem before_of_reflTransGen {a b : Fin ρ.src.index.card} {i : Label ρ}
    (ha : FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i a)
    (hb : FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i b)
    (h : Relation.ReflTransGen (Precedes ρ) a b) : a = b ∨ ρ.hom.before ρ.root i a b := by
  by_cases hne : a = b
  · exact Or.inl hne
  refine (ρ.hom.before_total _ i a b ha hb hne).elim Or.inr fun hba => ?_
  have up : Relation.ReflTransGen ρ.hom.Precedes a b :=
    Relation.ReflTransGen.mono (fun _ _ ⟨j, hj⟩ => ⟨ρ.root, j, hj⟩) _ _ h
  exact absurd (Relation.TransGen.head' ⟨ρ.root, i, hba⟩ up) (ρ.hom.acyclic b)

end Closure

variable {S T Z : FactorisationOperad.{w}} {φ : S ⟶ T} {γ : T ⟶ Z} {d : Fin T.index.card}
  {c : Fin Z.index.card}

/-- An input lies over a colour that meets a cluster, and has there the labels of that colour. -/
theorem exists_meets_over {b : Fin T.index.card} {i : (Z.colour c).Label}
    (hb : FactorisationOperad.Meets γ.index γ.label c i b) :
    ∃ a, φ.index a = some b ∧
      FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a := by
  obtain ⟨hk, hc, l, hl⟩ := hb
  obtain ⟨a, ha, k, hak, rfl⟩ := φ.exists_eq_label b hk l
  exact ⟨a, ha, (FactorisationOperad.meets_comp_iff φ γ).2 ⟨hak, b, ha, hc, k, hl⟩⟩

/-- The image of an input that meets a cluster of the output meets it. -/
theorem meets_image {a : Fin S.index.card} {b : Fin T.index.card} {i : (Z.colour c).Label}
    (hab : φ.index a = some b)
    (ha : FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a) :
    FactorisationOperad.Meets γ.index γ.label c i b := by
  obtain ⟨hk, b', hb', hc, l, hl⟩ := (FactorisationOperad.meets_comp_iff φ γ).1 ha
  obtain rfl : b = b' := Option.some_injective _ (hab.symm.trans hb')
  exact ⟨φ.hecke_of_meets hab hk, hc, _, hl⟩

/-- Inputs over two colours compare at a cluster of the output as these. -/
theorem precedes_of_image {a a' : Fin S.index.card} {b b' : Fin T.index.card}
    {i : (Z.colour c).Label} (hab : φ.index a = some b) (hab' : φ.index a' = some b')
    (ha : FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a)
    (ha' : FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a')
    (h : γ.before c i b b') : Precedes (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) a a' :=
  ⟨i, ha, ha', Or.inr ⟨b, b', hab, hab', h⟩⟩

variable (hdc : γ.index d = some c)
  (hkept : ∀ b, γ.index b = some c → b ≠ d → ∀ a a', φ.index a = some b → φ.index a' = some b →
    (S.colour a).isHecke = true → (S.colour a').isHecke = true → a = a')
  {ov : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, Z, γ, c⟩}
  {ou : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨S, T, φ, d⟩}
  {opu : (⟨S, T, φ, d⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩}
  {opy : (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩}

include hdc hkept in
/-- **The parts at a colour cover**: the part after the inputs and the part over the colour, which
meet in the part at the colour alone. -/
theorem isCoveredByParts_colour (hov : ov.pre = φ ∧ ov.post = 𝟙 Z)
    (hou : ou.pre = 𝟙 S ∧ ou.post = γ) (hopu : opu.pre = φ ∧ opu.post = 𝟙 T)
    (hopy : opy.pre = 𝟙 T ∧ opy.post = γ) : IsCoveredByParts ou ov opu opy := by
  obtain ⟨pv, qv, hv₁, hv₂⟩ := ov
  obtain ⟨pu, qu, hu₁, hu₂⟩ := ou
  obtain ⟨pu', qu', hu₁', hu₂'⟩ := opu
  obtain ⟨pv', qv', hv₁', hv₂'⟩ := opy
  dsimp only at hov hou hopu hopy
  obtain ⟨rv₁, rv₂⟩ := hov
  obtain ⟨ru₁, ru₂⟩ := hou
  obtain ⟨ru₁', ru₂'⟩ := hopu
  obtain ⟨rv₁', rv₂'⟩ := hopy
  subst pv qv pu qu pu' qu' pv' qv'
  intro n i J
  let C : Set (Z.colour c).Label := {j | (Z.colour c).cluster i j}
  -- an input meets the cluster when it reaches one of its labels
  have hmeet : ∀ {a : Fin S.index.card} {j}, (S.colour a).isHecke = true →
      Reaches (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) a j → j ∈ C →
      FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a := fun hk h hj =>
    meets_of_reaches hk h ((Z.colour c).cluster.symm hj)
  -- the inputs of the part after the inputs: those with an input made near the cluster
  let W : Set (Fin T.index.card) := {b | ∃ a ∈ n.inputs, φ.index a = some b ∧
    FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a}
  have hW : W ⊆ heckeInputs (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) := by
    rintro b ⟨a, -, hab, ha⟩
    exact ⟨(meets_image hab ha).1, (meets_image hab ha).2.1⟩
  let y := closureNode (ρ := (⟨T, Z, γ, c⟩ : FactorisationOperation.{w})) n.isHecke
  have hy : ∀ K {b}, FactorisationOperad.Meets γ.index γ.label c i b →
      (b ∈ (y K W hW).inputs ↔ b ∈ W) := by
    intro K b hb
    refine ⟨?_, fun h => ⟨b, h, .refl⟩⟩
    rintro ⟨b', ⟨a', ha'n, ha'b, ha'⟩, h⟩
    rcases before_of_reflTransGen (ρ := (⟨T, Z, γ, c⟩ : FactorisationOperation.{w})) hb
      (meets_image ha'b ha') h with rfl | h'
    · exact ⟨a', ha'n, ha'b, ha'⟩
    · obtain ⟨a, hab, ha⟩ := exists_meets_over (φ := φ) hb
      exact ⟨a, n.mem_of_precedes a a' (precedes_of_image hab ha'b ha ha' h') ha'n, hab, ha⟩
  -- off `d` an input is made when its colour is
  have hoff : ∀ K {a b}, FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a →
      φ.index a = some b → b ≠ d → (a ∈ n.inputs ↔ b ∈ (y K W hW).inputs) := by
    intro K a b ha hab hbd
    rw [hy K (meets_image hab ha)]
    refine ⟨fun h => ⟨a, h, hab, ha⟩, ?_⟩
    rintro ⟨a', ha'n, ha'b, ha'⟩
    rwa [hkept b (meets_image hab ha).2.1 hbd a a' hab ha'b ha.1 ha'.1]
  -- the lift of a node of the part after the inputs
  have hlift : ∀ (e : ChainNode (⟨T, Z, γ, c⟩ : FactorisationOperation.{w})) {a b}
      (hk : (S.colour a).isHecke = true), φ.index a = some b → γ.index b = some c →
      ∀ h₁ h₂, (a ∈ (e.lift (ρ := (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}))
        ⟨φ, 𝟙 Z, h₁, h₂⟩).inputs ↔ b ∈ e.inputs) := by
    intro e a b hk hab hbc h₁ h₂
    refine ⟨?_, fun h => Or.inl ⟨hk, b, h, hab, hbc⟩⟩
    rintro (⟨-, b', hb', hab', -⟩ | ⟨h, -⟩)
    · rwa [Option.some_injective _ (hab.symm.trans hab')]
    · exact absurd ⟨hk, b, trivial, hab, hbc⟩ h
  -- near the cluster the two nodes around all labels differ only where the agreement fails
  have hequiv : ∀ (K : Set (Z.colour c).Label) h₁ h₂, J ⊆ K →
      (∀ {a j}, j ∈ C → φ.index a = some d → Reaches
        (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) a j →
        FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a →
        j ∈ K ∨ (a ∈ n.inputs ↔ d ∈ (y K W hW).inputs)) →
      aroundAll n K ≤ (y K W hW).lift (ρ := (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}))
          ⟨φ, 𝟙 Z, h₁, h₂⟩ ∧
        (y K W hW).lift (ρ := (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}))
          ⟨φ, 𝟙 Z, h₁, h₂⟩ ≤ aroundAll n K := by
    intro K h₁ h₂ hJK hd
    have key : ∀ a j, Reaches (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) a j → j ∉ K →
        (a ∈ n.inputs ↔ a ∈ ((y K W hW).lift
          (ρ := (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w})) ⟨φ, 𝟙 Z, h₁, h₂⟩).inputs) := by
      intro a j hj hjK
      by_cases hk : (S.colour a).isHecke = true
      swap
      · exact iff_of_false (fun h => hk (n.inputs_subset h).1)
          fun h => hk (ChainNode.inputs_subset _ h).1
      have hjC : j ∈ C := Classical.byContradiction fun h => hjK (hJK h)
      obtain ⟨b, hab, hbc⟩ := FactorisationOperad.exists_of_comp_eq_some hj.1
      rw [hlift _ hk hab hbc]
      by_cases hbd : b = d
      · exact hbd ▸ (hd hjC (hbd ▸ hab) hj (hmeet hk hj hjC)).resolve_left hjK
      · exact hoff K (hmeet hk hj hjC) hab hbd
    refine ⟨⟨fun _ _ => trivial, fun j hj _ => ⟨j, hj, Fin.ext rfl⟩, fun a ha j hj _ => ?_⟩,
      ⟨fun j _ => ⟨j, trivial, Fin.ext rfl⟩, ?_, fun a ha j hj _ => ?_⟩⟩
    · by_cases hjK : j ∈ K
      · exact ⟨j, hjK, Fin.ext rfl⟩
      · exact absurd (key a j hj hjK) ha
    · rintro _ ⟨j, hj, rfl⟩ -
      exact hj
    · exact Classical.byContradiction fun hjK => ha (key a j hj hjK).symm
  by_cases hunif : ∀ a a', φ.index a = some d → φ.index a' = some d →
      FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a →
      FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a' →
      a ∈ n.inputs → a' ∈ n.inputs
  · refine Or.inl ⟨y J W hW, rfl, hequiv J hv₁ hv₂ subset_rfl fun {a j} _ had _ ha => Or.inr ?_⟩
    rw [hy J (meets_image had ha)]
    refine ⟨fun h => ⟨a, h, had, ha⟩, ?_⟩
    rintro ⟨a', ha'n, ha'd, ha'⟩
    exact hunif a' a ha'd had ha' ha ha'n
  push Not at hunif
  obtain ⟨a₁, a₀, ha₁d, ha₀d, ha₁, ha₀, ha₁n, ha₀n⟩ := hunif
  have hdm := meets_image ha₁d ha₁
  have hdk : (T.colour d).isHecke = true := hdm.1
  -- the cluster of `d` over the cluster
  let S' : Set (T.colour d).Label :=
    {l | ∃ l', (T.colour d).cluster l l' ∧ γ.label d c hdc l' ∈ C}
  let Q : Set (Z.colour c).Label := γ.label d c hdc '' S' ∩ C
  let E : ChainNode (⟨T, T, 𝟙 T, d⟩ : FactorisationOperation.{w}) :=
    { support := S', punctured := S', inputs := ∅, isHecke := hdk, punctured_subset := subset_rfl
      inputs_subset := Set.empty_subset _, mem_of_precedes := fun _ _ _ h => h.elim }
  let Wu : Set (Fin S.index.card) := {a | a ∈ n.inputs ∧ φ.index a = some d ∧
    FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a}
  have hWu : Wu ⊆ heckeInputs (⟨S, T, φ, d⟩ : FactorisationOperation.{w}) :=
    fun a ha => ⟨(n.inputs_subset ha.1).1, ha.2.1⟩
  let z : ChainNode (⟨S, T, φ, d⟩ : FactorisationOperation.{w}) :=
    { closureNode (ρ := (⟨S, T, φ, d⟩ : FactorisationOperation.{w})) hdk ∅ Wu hWu with
      support := S', punctured := ∅, punctured_subset := Set.empty_subset _ }
  have hz : ∀ {a}, φ.index a = some d →
      FactorisationOperad.Meets (φ ≫ γ).index (φ ≫ γ).label c i a →
      (a ∈ z.inputs ↔ a ∈ n.inputs) := by
    intro a had ha
    refine ⟨?_, fun h => ⟨a, ⟨h, had, ha⟩, .refl⟩⟩
    rintro ⟨a', ⟨ha'n, ha'd, ha'⟩, h⟩
    obtain ⟨hk, b, hb, hc, l, hl⟩ := (FactorisationOperad.meets_comp_iff φ γ).1 ha
    obtain ⟨hk', b', hb', hc', l', hl'⟩ := (FactorisationOperad.meets_comp_iff φ γ).1 ha'
    obtain rfl : d = b := Option.some_injective _ (had.symm.trans hb)
    obtain rfl : d = b' := Option.some_injective _ (ha'd.symm.trans hb')
    have hll : (T.colour d).cluster (φ.label a' d hb' l') (φ.label a d hb l) :=
      γ.reflects d c hdc _ _ ((Z.colour c).cluster.trans hl' ((Z.colour c).cluster.symm hl))
    rcases before_of_reflTransGen (ρ := (⟨S, T, φ, d⟩ : FactorisationOperation.{w}))
        (a := a) (b := a') (i := φ.label a d hb l)
        ⟨hk, hb, l, (T.colour d).cluster.refl _⟩ ⟨hk', hb', l', hll⟩ h with rfl | h'
    · exact ha'n
    · exact n.mem_of_precedes a a'
        ⟨i, ha, ha', Or.inl ⟨d, hdc, φ.label a d hb l, hb, hb', hl, h'⟩⟩ ha'n
  let P := (E.lift (ρ := (⟨T, Z, γ, c⟩ : FactorisationOperation.{w})) ⟨𝟙 T, γ, hv₁', hv₂'⟩)
  let e : ChainNode (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) :=
    { P with support := Q, punctured := Q, punctured_subset := subset_rfl }
  let m : ChainNode (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) :=
    { n with support := Q, punctured := ∅, punctured_subset := Set.empty_subset _ }
  let mp : ChainNode (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) :=
    { n with support := Q, punctured := Q, punctured_subset := subset_rfl }
  have hQC : ∀ {j}, Near (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) Q j → j ∈ C :=
    fun ⟨q, hq, hj⟩ => (Z.colour c).cluster.trans hq.2 ((Z.colour c).cluster.symm hj)
  -- the labels of `d` near the cluster
  have hdQ : ∀ {j}, j ∈ C → Reaches (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) d j → j ∈ Q := by
    rintro j hj ⟨_, l, rfl⟩
    exact ⟨⟨l, ⟨l, (T.colour d).cluster.refl l, hj⟩, rfl⟩, hj⟩
  have haQ : ∀ {a j}, j ∈ C → φ.index a = some d →
      Reaches (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) a j → j ∈ Q := by
    rintro a j hj had ⟨hr, l, rfl⟩
    exact hdQ hj ⟨hdc, φ.label a d had l,
      (FactorisationOperad.Hom.comp_label φ γ had hdc l).symm⟩
  -- near the cluster the colours before `d` are those with an input made
  have hP : ∀ K {b}, b ≠ d → FactorisationOperad.Meets γ.index γ.label c i b →
      (b ∈ P.inputs ↔ b ∈ (y K W hW).inputs) := by
    intro K b hbd hb
    rw [hy K hb]
    have hbnot : b ∉ inputsBelow (ρ := (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}))
        (ρ' := ⟨T, T, 𝟙 T, d⟩) ⟨𝟙 T, γ, hv₁', hv₂'⟩ := by
      rintro ⟨-, b', -, he, he'⟩
      exact hbd ((Option.some_injective _ he).trans (Option.some_injective _ he'))
    have hdb : d ∈ inputsBelow (ρ := (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}))
        (ρ' := ⟨T, T, 𝟙 T, d⟩) ⟨𝟙 T, γ, hv₁', hv₂'⟩ :=
      ⟨hdk, d, trivial, rfl, rfl⟩
    rcases γ.before_total c i b d hb hdm hbd with h | h
    · obtain ⟨a, hab, ha⟩ := exists_meets_over (φ := φ) hb
      exact iff_of_true (Or.inr ⟨hbnot, d, hdb, .single ⟨i, h⟩⟩)
        ⟨a, n.mem_of_precedes a a₁ (precedes_of_image hab ha₁d ha ha₁ h) ha₁n, hab, ha⟩
    · refine iff_of_false ?_ ?_
      · rintro (⟨-, b', hb', -⟩ | ⟨-, b', ⟨-, b'', -, he, he'⟩, hbb⟩)
        · exact hb'
        · obtain rfl : b' = d :=
            (Option.some_injective _ he).trans (Option.some_injective _ he')
          exact γ.acyclic b' (Relation.TransGen.head ⟨c, i, h⟩
            (Relation.TransGen.mono (fun _ _ ⟨j, hj⟩ => ⟨c, j, hj⟩) _ _ hbb))
      · rintro ⟨a, han, hab, ha⟩
        exact ha₀n (n.mem_of_precedes a₀ a (precedes_of_image ha₀d hab ha₀ ha h) han)
  let ov' : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, Z, γ, c⟩ := ⟨φ, 𝟙 Z, hv₁, hv₂⟩
  let ou' : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨S, T, φ, d⟩ := ⟨𝟙 S, γ, hu₁, hu₂⟩
  -- the nodes on the disc around the labels of `d` agree away from them
  have hagree : ∀ {a j}, Reaches (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) a j → j ∈ C →
      j ∉ Q → (a ∈ n.inputs ↔ a ∈ (e.lift ov').inputs) := by
    intro a j hj hjC hjQ
    by_cases hk : (S.colour a).isHecke = true
    swap
    · exact iff_of_false (fun h => hk (n.inputs_subset h).1)
        fun h => hk (ChainNode.inputs_subset _ h).1
    obtain ⟨b, hab, hbc⟩ := FactorisationOperad.exists_of_comp_eq_some hj.1
    have hbd : b ≠ d := fun h => hjQ (haQ hjC (h ▸ hab) hj)
    have ha := hmeet hk hj hjC
    refine Iff.trans ?_ (hlift e hk hab hbc hv₁ hv₂).symm
    exact (hoff J ha hab hbd).trans (hP J hbd (meets_image hab ha)).symm
  -- the part over `d` has the inputs of the cut near the cluster
  have hover : ∀ {a j}, Reaches (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) a j → j ∈ C →
      (a ∈ n.inputs ↔ a ∈ (z.lift ou').inputs) := by
    intro a j hj hjC
    by_cases hk : (S.colour a).isHecke = true
    swap
    · exact iff_of_false (fun h => hk (n.inputs_subset h).1)
        fun h => hk (ChainNode.inputs_subset _ h).1
    have ha := hmeet hk hj hjC
    have hbelow : ∀ {x}, (S.colour x).isHecke = true → φ.index x = some d →
        x ∈ inputsBelow ou' := fun {x} hx hxd => ⟨hx, x, trivial, rfl, hxd⟩
    have habove : ∀ {x}, x ∈ inputsBelow ou' → φ.index x = some d := by
      rintro x ⟨-, x', -, hxx, hxd⟩
      rwa [Option.some_injective _ hxx]
    by_cases had : φ.index a = some d
    · refine ⟨fun h => Or.inl ⟨hk, a, (hz had ha).2 h, rfl, had⟩, ?_⟩
      rintro (⟨-, x, hx, hax, -⟩ | ⟨h, -⟩)
      · exact (hz had ha).1 (by rwa [Option.some_injective _ hax])
      · exact absurd (hbelow hk had) h
    refine ⟨fun h => Or.inr ⟨fun h' => had (habove h'), a₀, hbelow ha₀.1 ha₀d, .single ⟨i, ?_⟩⟩,
      ?_⟩
    · exact ((φ ≫ γ).before_total c i a a₀ ha ha₀ fun h' => had (h' ▸ ha₀d)).resolve_right
        fun h' => ha₀n (n.mem_of_precedes a₀ a ⟨i, h'⟩ h)
    · rintro (⟨-, x, -, hax, hxd⟩ | ⟨-, x, hx, hax⟩)
      · exact absurd (by rwa [Option.some_injective _ hax]) had
      · rcases (φ ≫ γ).before_total c i a a₁ ha ha₁ (fun h' => had (h' ▸ ha₁d)) with h | h
        · exact n.mem_of_precedes a a₁ ⟨i, h⟩ ha₁n
        · exact absurd (habove (mem_inputsBelow_of_between (hbelow ha₁.1 ha₁d) hx
            (.single ⟨i, h⟩) hax)) had
  refine Or.inr ⟨Q, m, mp, y (J ∪ Q) W hW, e, z, E, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨aroundAll_le fun j hj hn => absurd (hQC hn) hj,
      ⟨subset_rfl, fun j hj => hj.elim, fun a ha => absurd Iff.rfl ha⟩,
      aroundAll_le fun j hj hn => hj.resolve_left fun h => h (hQC hn)⟩,
    ⟨rfl, hequiv (J ∪ Q) hv₁ hv₂ Set.subset_union_left
      fun hj had hr _ => Or.inl (Or.inr (haQ hj had hr))⟩,
    ⟨⟨Set.subset_univ _, fun j hj hn => hj.resolve_left fun h => h (hQC hn), ?_⟩,
      ⟨?_, ?_, fun b hb => absurd Iff.rfl hb⟩, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b hb j hj hn
    have hjC := hQC hn
    by_cases hbd : b = d
    · exact hdQ hjC (hbd ▸ hj)
    by_cases hk : (T.colour b).isHecke = true
    · exact absurd (hP (J ∪ Q) hbd (meets_of_reaches hk hj
        ((Z.colour c).cluster.symm hjC))).symm hb
    · exact absurd (iff_of_false (fun h => hk (ChainNode.inputs_subset _ h).1)
        fun h => hk (ChainNode.inputs_subset _ h).1) hb
  · rintro _ ⟨hj, -⟩
    exact hj
  · intro j hj hn
    exact ⟨hj, hQC hn⟩
  · refine ⟨fun j hj => ?_, fun j hj _ => ⟨j, hj, Fin.ext rfl⟩, fun a ha j hj hn => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hj
      exact hq
    · obtain ⟨_, ⟨q, hq, rfl⟩, hjq⟩ := hn
      exact ⟨j, by_contra fun hjQ => ha (hagree hj (hQC ⟨q, hq, hjq⟩) hjQ), Fin.ext rfl⟩
  · refine ⟨fun q hq => ⟨q, hq, Fin.ext rfl⟩, ?_, fun a ha j hj hn => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩ -
      exact hq
    · exact by_contra fun hjQ => ha (hagree hj (hQC hn) hjQ).symm
  · rintro _ ⟨j, hj, rfl⟩
    exact hj
  · exact fun j hj _ => absurd hj (Set.notMem_empty _)
  · rintro a - j - ⟨l, ⟨l₀, ⟨l', hl', hC⟩, rfl⟩, hjl⟩
    exact ⟨j, ⟨l', (T.colour d).cluster.trans hjl hl', hC⟩, Fin.ext rfl⟩
  · rintro _ ⟨⟨l, hl, rfl⟩, -⟩
    exact ⟨l, hl, rfl⟩
  · rintro _ ⟨_, ⟨⟩, -⟩
  · exact fun a ha j hj hn => absurd (hover hj (hQC hn)).symm ha

end LanglandsTheory

end
