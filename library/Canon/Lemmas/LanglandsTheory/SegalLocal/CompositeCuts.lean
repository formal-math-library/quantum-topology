import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourCover
import Canon.Lemmas.LanglandsTheory.SegalLocal.LocalCuts
import Canon.Lemmas.LanglandsTheory.SegalLocal.PartFrames

/-!
# The cuts of the parts at a colour

Off the labels of a colour the cuts of the part over it are those of the part after the inputs at
a node of the colour alone; so a cut of either part differs from a lift of such a node only where
the two cuts differ.  Near each cluster every cut is one of either part.

## Main results

* `LanglandsTheory.exists_node_between`: the node of the colour alone between cuts of the two parts.
* `LanglandsTheory.changedLabels_lift_colour`, `LanglandsTheory.changedLabels_lift_lift_colour`
* `LanglandsTheory.exists_cut_of_isCoveredByParts`: every cut is near a cluster one of either part.
-/

noncomputable section

universe u w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation

namespace LanglandsTheory

section Nodes

variable {ρ ρ' ρ'' : FactorisationOperation.{w}} {f : ρ ⟶ ρ'}

/-- The lifts of two nodes of a part differ only at images of its labels. -/
theorem changedLabels_lift_subset (m m' : ChainNode ρ') :
    changedLabels (m.lift f) (m'.lift f) ⊆ Set.range (labelMap f) := by
  rintro j ⟨a, ha, hj⟩
  have hb : a ∈ inputsBelow f := Classical.byContradiction fun hb =>
    ha ⟨fun h => h.elim (fun h => absurd (mem_inputsBelow h) hb) Or.inr,
      fun h => h.elim (fun h => absurd (mem_inputsBelow h) hb) Or.inr⟩
  obtain ⟨-, a', -, hf, hr⟩ := hb
  obtain ⟨i, -, rfl⟩ := exists_reaches hf hr hj
  exact Set.mem_range_self i

/-- At an image of a label of the part the lifts differ only if the nodes do. -/
theorem changedLabels_lift_mono {m m' : ChainNode ρ'} {J : Set (Label ρ)}
    (h : changedLabels m m' ⊆ labelMap f ⁻¹' J) : changedLabels (m.lift f) (m'.lift f) ⊆ J := by
  rintro j ⟨a, ha, hj⟩
  have hb : a ∈ inputsBelow f := Classical.byContradiction fun hb =>
    ha ⟨fun h => h.elim (fun h => absurd (mem_inputsBelow h) hb) Or.inr,
      fun h => h.elim (fun h => absurd (mem_inputsBelow h) hb) Or.inr⟩
  obtain ⟨hk, a', -, hf, hr⟩ := hb
  obtain ⟨i, hi, rfl⟩ := exists_reaches hf hr hj
  have hiff : ∀ n : ChainNode ρ', a ∈ (n.lift f).inputs ↔ a' ∈ n.inputs := fun n =>
    ⟨fun h => h.elim (fun ⟨_, _, hx, hxf, _⟩ => Option.some_injective _ (hf.symm.trans hxf) ▸ hx)
      fun h => absurd ⟨hk, a', trivial, hf, hr⟩ h.1, fun h => Or.inl ⟨hk, a', h, hf, hr⟩⟩
  exact h ⟨a', fun e => ha ((hiff m).trans (e.trans (hiff m').symm)), hi⟩

/-- Along a composite the two lifts differ only where no label of the last part is near. -/
theorem notMem_changedLabels_lift (g : ρ' ⟶ ρ'') {g' : ρ ⟶ ρ''} (e : f ≫ g = g')
    (n : ChainNode ρ'') {j : Label ρ} (hj : j ∈ Set.range (labelMap g')) :
    j ∉ changedLabels ((n.lift g).lift f) (n.lift g') := by
  subst e
  obtain ⟨l, rfl⟩ := hj
  rintro ⟨a, ha, hr⟩
  exact ha (ChainNode.mem_lift_comp_iff f g n hr ((colour ρ).cluster.refl _)).symm

end Nodes

/-- In a cover by parts every cut is near each cluster one of either part. -/
theorem exists_cut_of_isCoveredByParts {ρ ρU ρY ρV : FactorisationOperation.{w}} {ou : ρ ⟶ ρU}
    {ov : ρ ⟶ ρY} {opu : ρU ⟶ ρV} {opy : ρY ⟶ ρV} (h : IsCoveredByParts ou ov opu opy)
    (n : ChainNode ρ) (i : Label ρ) :
    (∃ y : ChainNode ρY, changedLabels n (y.lift ov) ⊆ {j | ¬ (colour ρ).cluster i j}) ∨
      ∃ z : ChainNode ρU, changedLabels n (z.lift ou) ⊆ {j | ¬ (colour ρ).cluster i j} := by
  have near : ∀ {s : Set (Label ρ)} j, s = Set.univ → Near ρ s j := fun j e =>
    ⟨j, e ▸ Set.mem_univ j, (colour ρ).cluster.refl j⟩
  rcases h n i with ⟨y, -, -, hy⟩ |
    ⟨Q, m, mp, y, e, z, E, ⟨hm, hmp, -, -⟩, ⟨hnm, -, -⟩, ⟨-, -, hy⟩, -, -, hz⟩
  · exact Or.inl ⟨y, fun j ⟨a, ha, hj⟩ => hy.2.2 a (fun e => ha e.symm) j hj (near j rfl)⟩
  by_cases hq : ∃ q ∈ Q, (colour ρ).cluster i q
  · obtain ⟨q, hq, hiq⟩ := hq
    refine Or.inr ⟨z, fun j ⟨a, ha, hj⟩ hc => ?_⟩
    have hn : Near ρ m.support j :=
      ⟨q, hm ▸ hq, (colour ρ).cluster.trans ((colour ρ).cluster.symm hc) hiq⟩
    have h₁ : j ∈ m.punctured := by
      by_cases e : a ∈ n.inputs ↔ a ∈ m.inputs
      · exact hz.2.2 a (fun e' => ha (e.trans e'.symm)) j hj hn
      · exact hnm.2.2 a e j hj hn
    exact (hmp ▸ h₁ : j ∈ (∅ : Set (Label ρ)))
  · refine Or.inl ⟨y, fun j ⟨a, ha, hj⟩ hc => ?_⟩
    exact (hy.2.2 a (fun e => ha e.symm) j hj (near j rfl)).elim (fun h => h hc)
      fun h => hq ⟨j, h, hc⟩

variable {S T Z : FactorisationOperad.{w}} {φ : S ⟶ T} {γ : T ⟶ Z} {d : Fin T.index.card}
  {c : Fin Z.index.card} (hdc : γ.index d = some c)
  (hkept : ∀ b, γ.index b = some c → b ≠ d → ∀ a a', φ.index a = some b → φ.index a' = some b →
    (S.colour a).isHecke = true → (S.colour a').isHecke = true → a = a')
  {ov : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, Z, γ, c⟩}
  {ou : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨S, T, φ, d⟩}
  {opu : (⟨S, T, φ, d⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩}
  {opy : (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩}

include hdc hkept in
/-- An input over another colour than `d` comes before one over `d` as the colours do. -/
theorem precedes_over_iff {a : Fin S.index.card} {b : Fin T.index.card}
    (hk : (S.colour a).isHecke = true) (hab : φ.index a = some b) (hbc : γ.index b = some c)
    (hbd : b ≠ d) :
    (∃ x, φ.index x = some d ∧
        Relation.TransGen (Precedes (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w})) a x) ↔
      Relation.TransGen (Precedes (⟨T, Z, γ, c⟩ : FactorisationOperation.{w})) b d := by
  constructor
  · rintro ⟨x, hxd, h⟩
    obtain ⟨x₁, x₂, hx₁, hx₂, h'⟩ := FactorisationOperad.transGen_compBefore φ γ
      (Relation.TransGen.mono (fun _ _ ⟨j, hj⟩ => ⟨c, j, hj⟩) _ _ h)
    obtain rfl := Option.some_injective _ (hab.symm.trans hx₁)
    obtain rfl := Option.some_injective _ (hxd.symm.trans hx₂)
    rcases h' with h' | ⟨h', -⟩
    · clear h hx₁ hx₂ hab hbd hbc
      induction h' using Relation.TransGen.head_induction_on with
      | single h =>
        obtain ⟨r, j, hj⟩ := h
        obtain rfl : c = r := Option.some_injective _
          (hdc.symm.trans (γ.meets_of_before r j _ _ hj).2.2.1)
        exact .single ⟨j, hj⟩
      | @head p q h _ ih =>
        obtain ⟨r, j, hj⟩ := h
        have hq : γ.index q = some r := (γ.meets_of_before r j _ _ hj).2.2.1
        obtain rfl : c = r := by
          obtain ⟨e, ⟨j', he⟩, -⟩ := Relation.TransGen.head'_iff.1 ih
          exact Option.some_injective _ ((γ.meets_of_before c j' _ _ he).1.2.1.symm.trans hq)
        exact .head ⟨j, hj⟩ ih
    · exact absurd h' hbd
  · intro h
    have step : ∀ {p q}, Precedes (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) p q →
        ∃ a a', φ.index a = some p ∧ φ.index a' = some q ∧ (S.colour a).isHecke = true ∧
          Precedes (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) a a' := by
      rintro p q ⟨i, hi⟩
      obtain ⟨hp, hq⟩ := γ.meets_of_before c i p q hi
      obtain ⟨a, ha, hai⟩ := exists_meets_over (φ := φ) hp
      obtain ⟨a', ha', hai'⟩ := exists_meets_over (φ := φ) hq
      exact ⟨a, a', ha, ha', hai.1, precedes_of_image ha ha' hai hai' hi⟩
    induction h using Relation.TransGen.head_induction_on generalizing a with
    | single h =>
      obtain ⟨a₁, x, h₁, hx, hk₁, hp⟩ := step h
      obtain rfl := hkept _ hbc hbd a a₁ hab h₁ hk hk₁
      exact ⟨x, hx, .single hp⟩
    | @head p q h h' ih =>
      obtain ⟨a₁, a₂, h₁, h₂, hk₁, hp⟩ := step h
      obtain rfl := hkept _ hbc hbd a a₁ hab h₁ hk hk₁
      by_cases hqd : q = d
      · exact ⟨a₂, hqd ▸ h₂, .single hp⟩
      · obtain ⟨hk₂, hc₂⟩ := (mem_heckeInputs_of_precedes hp).2
        obtain ⟨x, hx, hxt⟩ := ih hk₂ h₂ (mem_heckeInputs_of_precedes h).2.2 hqd
        exact ⟨x, hx, hxt.head hp⟩

variable (hov : ov.pre = φ ∧ ov.post = 𝟙 Z) (hou : ou.pre = 𝟙 S ∧ ou.post = γ)
  (hopu : opu.pre = φ ∧ opu.post = 𝟙 T) (hopy : opy.pre = 𝟙 T ∧ opy.post = γ)

include hdc hkept hov hou hopy in
/-- **Off the labels of `d` the cuts of the part over it are those of the part after the inputs at
a node of `d` alone.** -/
theorem changedLabels_lift_colour (z : ChainNode (⟨S, T, φ, d⟩ : FactorisationOperation.{w}))
    (E : ChainNode (⟨T, T, 𝟙 T, d⟩ : FactorisationOperation.{w})) :
    changedLabels (z.lift ou) ((E.lift opy).lift ov) ⊆ Set.range (labelMap ou) := by
  obtain ⟨pv, qv, hv₁, hv₂⟩ := ov
  obtain ⟨pu, qu, hu₁, hu₂⟩ := ou
  obtain ⟨py', qy', hy₁, hy₂⟩ := opy
  dsimp only at hov hou hopy
  obtain ⟨rv₁, rv₂⟩ := hov
  obtain ⟨ru₁, ru₂⟩ := hou
  obtain ⟨ry₁, ry₂⟩ := hopy
  subst pv qv pu qu py' qy'
  let ou' : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨S, T, φ, d⟩ := ⟨𝟙 S, γ, hu₁, hu₂⟩
  let opy' : (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩ := ⟨𝟙 T, γ, hy₁, hy₂⟩
  rintro j ⟨a, ha, hj⟩
  by_contra hjr
  apply ha
  by_cases hk : (S.colour a).isHecke = true
  swap
  · exact iff_of_false (fun h => hk (ChainNode.inputs_subset _ h).1)
      fun h => hk (ChainNode.inputs_subset _ h).1
  obtain ⟨b, hab, hbc⟩ := FactorisationOperad.exists_of_comp_eq_some hj.1
  have hbd : b ≠ d := by
    rintro rfl
    obtain ⟨l, -, e⟩ := exists_reaches (f := ou') (a := a) (a' := a) rfl hab hj
    exact hjr ⟨l, e⟩
  have hna : a ∉ inputsBelow ou' := by
    rintro ⟨-, a', -, he, hd'⟩
    obtain rfl : a = a' := Option.some_injective _ he
    exact hbd (Option.some_injective _ (hab.symm.trans hd'))
  have hnb : b ∉ inputsBelow opy' := by
    rintro ⟨-, b', -, he, hd'⟩
    exact hbd ((Option.some_injective _ he).trans (Option.some_injective _ hd'))
  have hbk : (T.colour b).isHecke = true := φ.hecke_of_meets hab hk
  constructor
  · rintro (h | ⟨-, x, ⟨-, x', -, hxx, hxd⟩, hax⟩)
    · exact absurd (mem_inputsBelow h) hna
    · obtain rfl : x = x' := Option.some_injective _ hxx
      have h := (precedes_over_iff hdc hkept hk hab hbc hbd).1 ⟨x, hxd, hax⟩
      exact Or.inl ⟨hk, b, Or.inr ⟨hnb, d,
        ⟨z.isHecke, d, trivial, rfl, rfl⟩, h⟩, hab, hbc⟩
  · rintro (⟨-, b', hb', hab', -⟩ | ⟨hn, -⟩)
    · obtain rfl : b = b' := Option.some_injective _ (hab.symm.trans hab')
      rcases hb' with h | ⟨-, d', ⟨-, d'', -, hdd, hd''⟩, hbd'⟩
      · exact absurd (mem_inputsBelow h) hnb
      · obtain rfl : d' = d'' := Option.some_injective _ hdd
        obtain rfl : d' = d := Option.some_injective _ hd''
        obtain ⟨x, hx, hax⟩ := (precedes_over_iff hdc hkept hk hab hbc hbd).2 hbd'
        refine Or.inr ⟨hna, x, ⟨?_, x, trivial, rfl, hx⟩, hax⟩
        obtain ⟨e, -, he⟩ := Relation.TransGen.tail'_iff.1 hax
        exact (mem_heckeInputs_of_precedes he).2.1
    · exact absurd ⟨hk, b, trivial, hab, hbc⟩ hn

include hdc hov hou hopu in
/-- Where a cut of the part over `d` differs from one of the part after the inputs at labels of
`d`, it differs from the node of `d` alone with `d` made when it is made in the latter. -/
theorem exists_node_colour (z : ChainNode (⟨S, T, φ, d⟩ : FactorisationOperation.{w}))
    (y : ChainNode (⟨T, Z, γ, c⟩ : FactorisationOperation.{w})) :
    ∃ E : ChainNode (⟨T, T, 𝟙 T, d⟩ : FactorisationOperation.{w}),
      changedLabels z (E.lift opu) ⊆
        labelMap ou ⁻¹' changedLabels (z.lift ou) (y.lift ov) := by
  obtain ⟨pv, qv, hv₁, hv₂⟩ := ov
  obtain ⟨pu, qu, hu₁, hu₂⟩ := ou
  obtain ⟨pu', qu', hu₁', hu₂'⟩ := opu
  dsimp only at hov hou hopu
  obtain ⟨rv₁, rv₂⟩ := hov
  obtain ⟨ru₁, ru₂⟩ := hou
  obtain ⟨rw₁, rw₂⟩ := hopu
  subst pv qv pu qu pu' qu'
  let ou' : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨S, T, φ, d⟩ := ⟨𝟙 S, γ, hu₁, hu₂⟩
  let ov' : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, Z, γ, c⟩ := ⟨φ, 𝟙 Z, hv₁, hv₂⟩
  let E : ChainNode (⟨T, T, 𝟙 T, d⟩ : FactorisationOperation.{w}) :=
    { support := Set.univ, punctured := ∅, inputs := {b | b = d ∧ d ∈ y.inputs}
      isHecke := z.isHecke, punctured_subset := Set.empty_subset _
      inputs_subset := fun b hb => ⟨hb.1 ▸ z.isHecke, congrArg some hb.1⟩
      mem_of_precedes := fun p q h hq =>
        ⟨Option.some_injective _ (mem_heckeInputs_of_precedes h).1.2, hq.2⟩ }
  refine ⟨E, ?_⟩
  rintro l ⟨a, ha, hl⟩
  have hk : (S.colour a).isHecke = true := by
    by_contra hk
    exact ha (iff_of_false (fun h => hk (z.inputs_subset h).1)
      fun h => hk (ChainNode.inputs_subset _ h).1)
  have had : φ.index a = some d := hl.1
  have hz : a ∈ (z.lift ou').inputs ↔ a ∈ z.inputs :=
    ⟨fun h => h.elim (fun ⟨_, x, hx, he, _⟩ => by rwa [Option.some_injective _ he])
      (fun h => absurd ⟨hk, a, trivial, rfl, had⟩ h.1), fun h => Or.inl ⟨hk, a, h, rfl, had⟩⟩
  have hy : a ∈ (y.lift ov').inputs ↔ d ∈ y.inputs :=
    ⟨fun h => h.elim (fun ⟨_, x, hx, he, _⟩ => by
        rwa [Option.some_injective _ (had.symm.trans he)])
      (fun h => absurd ⟨hk, d, trivial, had, hdc⟩ h.1), fun h => Or.inl ⟨hk, d, h, had, hdc⟩⟩
  obtain ⟨-, l', rfl⟩ := hl
  refine ⟨a, fun e => ha ?_, FactorisationOperad.comp_eq_some had hdc, l',
    FactorisationOperad.Hom.comp_label φ γ had hdc l'⟩
  refine ((hz.symm.trans e).trans hy).trans ⟨fun h => Or.inl ⟨hk, d, ⟨rfl, h⟩, had, rfl⟩, ?_⟩
  rintro (⟨-, x, hx, -, -⟩ | ⟨hn, -⟩)
  · exact hx.2
  · exact absurd ⟨hk, d, trivial, had, rfl⟩ hn

include hov in
/-- The part after the inputs has all the labels. -/
theorem labelMap_after (j : Label (⟨T, Z, γ, c⟩ : FactorisationOperation.{w})) :
    labelMap ov j = j := by
  obtain ⟨pv, qv, hv₁, hv₂⟩ := ov
  dsimp only at hov
  obtain ⟨r₁, r₂⟩ := hov
  subst pv qv
  rfl

include hopu in
/-- The colour alone has all the labels of the part over it. -/
theorem labelMap_over (l : Label (⟨T, T, 𝟙 T, d⟩ : FactorisationOperation.{w})) :
    labelMap opu l = l := by
  obtain ⟨pv, qv, hv₁, hv₂⟩ := opu
  dsimp only at hopu
  obtain ⟨r₁, r₂⟩ := hopu
  subst pv qv
  rfl

include hdc hou hopy in
/-- The labels of `d` in the part over it and in the colour alone go to the same. -/
theorem labelMap_at (l : (T.colour d).Label) :
    labelMap ou l = γ.label d c hdc l ∧ labelMap opy l = γ.label d c hdc l := by
  obtain ⟨pu, qu, hu₁, hu₂⟩ := ou
  obtain ⟨py', qy', hy₁, hy₂⟩ := opy
  dsimp only at hou hopy
  obtain ⟨r₁, r₂⟩ := hou
  obtain ⟨r₃, r₄⟩ := hopy
  subst pu qu py' qy'
  exact ⟨rfl, rfl⟩

include hdc hkept hov hou hopu hopy in
/-- **The lifts of a node of `d` alone through the two parts are one cut.** -/
theorem changedLabels_lift_lift_colour
    (E : ChainNode (⟨T, T, 𝟙 T, d⟩ : FactorisationOperation.{w})) :
    changedLabels ((E.lift opu).lift ou) ((E.lift opy).lift ov) ⊆ ∅ := by
  have e : ∀ l, labelMap (ou ≫ opu) l = labelMap ou l := fun l => by
    rw [labelMap_comp, labelMap_over hopu]
  have e' : ∀ l, labelMap (ov ≫ opy) l = labelMap ou l := fun l => by
    rw [labelMap_comp, labelMap_after hov, (labelMap_at hdc hou hopy l).2,
      (labelMap_at hdc hou hopy l).1]
  have hc : ou ≫ opu = ov ≫ opy := by
    refine InfinityCat.Operation.Hom.ext ?_ ?_
    · show ou.pre ≫ opu.pre = ov.pre ≫ opy.pre
      rw [hou.1, hopu.1, hov.1, hopy.1, Category.id_comp, Category.comp_id]
    · show opu.post ≫ ou.post = opy.post ≫ ov.post
      rw [hou.2, hopu.2, hov.2, hopy.2, Category.id_comp, Category.comp_id]
  intro j hj
  obtain ⟨l, rfl⟩ := changedLabels_lift_colour hdc hkept hov hou hopy (E.lift opu) E hj
  rcases LocalCuts.changedLabels_subset _ (E.lift (ou ≫ opu)) _ hj with h | h
  · exact absurd h (notMem_changedLabels_lift opu rfl E ⟨l, e l⟩)
  · rw [hc] at h
    exact absurd (LocalCuts.changedLabels_symm _ _ h)
      (notMem_changedLabels_lift opy rfl E ⟨l, e' l⟩)

include hdc hkept hov hou hopu hopy in
/-- **Between cuts of the two parts lies a node of `d` alone**: its lifts differ from either only
where the cuts differ. -/
theorem exists_node_between (y : ChainNode (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}))
    (z : ChainNode (⟨S, T, φ, d⟩ : FactorisationOperation.{w})) :
    ∃ E : ChainNode (⟨T, T, 𝟙 T, d⟩ : FactorisationOperation.{w}),
      changedLabels y (E.lift opy) ⊆ labelMap ov ⁻¹' changedLabels (y.lift ov) (z.lift ou) ∧
        changedLabels (E.lift opu) z ⊆ labelMap ou ⁻¹' changedLabels (y.lift ov) (z.lift ou) := by
  obtain ⟨E, hE⟩ := exists_node_colour hdc hov hou hopu z y
  have hz : changedLabels (z.lift ou) ((E.lift opu).lift ou) ⊆
      changedLabels (y.lift ov) (z.lift ou) :=
    changedLabels_lift_mono (hE.trans
      (Set.preimage_mono (LocalCuts.changedLabels_symm _ _)))
  refine ⟨E, fun j hj => ?_, (LocalCuts.changedLabels_symm _ _).trans
    (hE.trans (Set.preimage_mono (LocalCuts.changedLabels_symm _ _)))⟩
  rcases LocalCuts.changedLabels_subset _ (z.lift ou) _
    (changedLabels_subset_lift ov y (E.lift opy) hj) with h | h
  · exact h
  rcases LocalCuts.changedLabels_subset _ ((E.lift opu).lift ou) _ h with h | h
  · exact hz h
  · exact (changedLabels_lift_lift_colour hdc hkept hov hou hopu hopy E h).elim

end LanglandsTheory

end
