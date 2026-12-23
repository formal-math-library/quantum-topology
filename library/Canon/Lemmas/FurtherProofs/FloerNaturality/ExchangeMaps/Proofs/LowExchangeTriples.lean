/-
The classes of the triangle maps of exchanges of lower circles, for three families.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowExchangeClasses

/-!
# The classes of the maps of exchanges of lower circles, for three families

An upper family of circles and lower ones of two handlebodies have a class of triangle maps, from
the first lower family to the second one.  It is also the class of the triangle maps of any larger
number of families, and it commutes with changes of circles and of the complex structure.

## Main definitions

* `FurtherProofs.FloerNaturality.IsLowExchanged`: families of circles with exchanges.
* `FurtherProofs.FloerNaturality.lowTurnHom`: the classes of the maps of exchanges.

## Main results

* `FurtherProofs.FloerNaturality.lowTurnHom_eq_homMk`: the maps.
* `FurtherProofs.FloerNaturality.lowerHom_comp_lowTurnHom`,
  `FurtherProofs.FloerNaturality.lowTurnHom_comp_lowerHom`,
  `FurtherProofs.FloerNaturality.lowTurnHom_comp_upperHom`: changes of circles.
* `FurtherProofs.FloerNaturality.transport_comp_lowTurnHom`: other complex structures.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N n : ℕ}

/-- The maps with a top generator at the first vertex are such maps for some of the families. -/
theorem IsRuleHom.of_face_lowTurn {M : MultiDiagram N} {e : Fin n → Fin N}
    (he : Function.Injective e) (hn : 2 ≤ n) {m : Fin M.k} {f : Flavour} {a b c : Fin n}
    {hab : a ≠ b} {hbc : b ≠ c} {hac : a ≠ c} {hk : M.k = 1} {S₂ : Set (M.Generator (e b) (e c))}
    {S₃ : Set (M.Generator (e a) (e c))}
    {hS : IsDiscSetting (M.pair (e b) (e c) (he.ne hbc)) f S₂}
    {hS' : IsDiscSetting (M.pair (e a) (e c) (he.ne hac)) f S₃}
    {g : PathMaps (M := M) (he.ne hbc) (he.ne hac) m f S₂ S₃}
    (hg : IsRuleHom (M := M.face e he hn) (hab := hbc) (hab' := hac) m
      (IsLowTurnRule (M := M.face e he hn) (l := c) hab m f S₂ S₃) hk hS hS' g) :
    IsRuleHom (M := M) m (IsLowTurnRule (M := M) (he.ne hab) m f S₂ S₃) hk hS hS' g where
  pathIso_comp := hg.pathIso_comp
  comp_pathIso := hg.comp_pathIso
  eq_homMk {Z Δ r q φ} hr hq := fun ⟨ψ, hψ, h⟩ => hg.eq_homMk (Δ := Δ.face e he hn) hr hq ⟨ψ, by
    rw [markedMultiData_face]
    exact IsLowerMap.face he hn (hbc := hbc) hψ, h⟩

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} {S S' : TupleSystem E}

variable (m f S S') in
/-- The families `c` with `σ a = 0` are upper circles, those with `σ a = 1` and with `σ a = 2` are
lower circles of two handlebodies, with the generators in `S` and in `S'`, and the exchanges of
lower circles have maps. -/
def IsLowExchanged (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop :=
  ∃ (h : AreFamilies E c) (G : ∀ a b : Fin N, Set (h.multi.Generator a b)),
    (∀ a b, σ a = 1 → σ b = 0 → h.gens S a b = G a b) ∧
    (∀ a b, σ a = 2 → σ b = 0 → h.gens S' a b = G a b) ∧
      IsLowExchangeRule h.multi m f (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) G

section Pairs

variable {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} (h : IsLowExchanged m f S S' c σ)
  {i j : Fin N} {hc : AreFamilies E c} {hij : i ≠ j}
include h

/-- The pairs of a first lower and an upper family. -/
theorem IsLowExchanged.isDiscSetting_fst (hi : σ i = 1) (hj : σ j = 0) :
    IsDiscSetting (hc.multi.pair i j hij) f (hc.gens S i j) := by
  obtain ⟨_, G, h₁, -, H⟩ := h
  exact h₁ i j hi hj ▸ H.fst.isDiscSetting hi hj hij

/-- The pairs of a second lower and an upper family. -/
theorem IsLowExchanged.isDiscSetting_snd (hi : σ i = 2) (hj : σ j = 0) :
    IsDiscSetting (hc.multi.pair i j hij) f (hc.gens S' i j) := by
  obtain ⟨_, G, -, h₁, H⟩ := h
  exact h₁ i j hi hj ▸ H.snd.isDiscSetting hi hj hij

end Pairs

section Maps

variable {c : Fin 3 → CircleFamily E}

/-- There are classes of the triangle maps of exchanges. -/
theorem IsLowExchanged.exists_isRuleHom (h : IsLowExchanged m f S S' c ![0, 1, 2])
    (hc : AreFamilies E c) {hk : E.k = 1}
    {hS : IsDiscSetting (hc.multi.pair 1 0 (by decide)) f (hc.gens S 1 0)}
    {hS' : IsDiscSetting (hc.multi.pair 2 0 (by decide)) f (hc.gens S' 2 0)} :
    ∃ g, IsRuleHom (M := hc.multi) m (IsLowTurnRule (M := hc.multi) (l := 0)
      (show (2 : Fin 3) ≠ 1 by decide) m f (hc.gens S 1 0) (hc.gens S' 2 0)) hk hS hS' g := by
  obtain ⟨_, G, h₁, h₂, H⟩ := h
  have H' := H.corner 2 rfl 1 rfl 0 rfl (by decide)
  rw [← h₁ 1 0 rfl rfl, ← h₂ 2 0 rfl rfl] at H'
  exact H'.exists_isRuleHom

/-- The classes of the triangle maps of exchanges, from the second to the third of three
families. -/
def lowTurnMaps (h : IsLowExchanged m f S S' c ![0, 1, 2]) :
    PathMaps (M := h.choose.multi) (a := 1) (b := 0) (a' := 2) (b' := 0) (by decide) (by decide) m f
      (h.choose.gens S 1 0) (h.choose.gens S' 2 0) :=
  (h.exists_isRuleHom h.choose (hk := h.choose_spec.choose_spec.2.2.fst.one)
    (hS := h.isDiscSetting_fst (i := 1) (j := 0) rfl rfl)
    (hS' := h.isDiscSetting_snd (i := 2) (j := 0) rfl rfl)).choose

end Maps

section Some

variable {c : Fin N → CircleFamily E} (hc : AreFamilies E c) {i j l : Fin N} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {hk : E.k = 1}
  {hS : IsDiscSetting (hc.multi.pair j l hjl) f (hc.gens S j l)}
  {hS' : IsDiscSetting (hc.multi.pair i l hil) f (hc.gens S' i l)}

/-- **The classes of the triangle maps** of exchanges, for three of some families. -/
theorem isRuleHom_lowTurnMaps (h : IsLowExchanged m f S S' ![c l, c j, c i] ![0, 1, 2]) :
    IsRuleHom (M := hc.multi) m (IsLowTurnRule (M := hc.multi) hij m f (hc.gens S j l)
      (hc.gens S' i l)) hk hS hS' (lowTurnMaps h) := by
  have he := injective_vec₃ hjl.symm hij.symm hil.symm
  have hce : c ∘ ![l, j, i] = ![c l, c j, c i] := funext fun x => by fin_cases x <;> rfl
  have h' : IsLowExchanged m f S S' (c ∘ ![l, j, i]) ![0, 1, 2] := hce ▸ h
  have key : ∀ {c₁ : Fin 3 → CircleFamily E} (e₁ : c ∘ ![l, j, i] = c₁)
      (h₁ : IsLowExchanged m f S S' c₁ ![0, 1, 2]), HEq (lowTurnMaps h') (lowTurnMaps h₁) := by
    rintro _ rfl _
    rfl
  have e : (lowTurnMaps h' : PathMaps (M := hc.multi) hjl hil m f (hc.gens S j l)
    (hc.gens S' i l)) = lowTurnMaps h := eq_of_heq (key hce h)
  rw [← e]
  exact IsRuleHom.of_face_lowTurn he (by norm_num) (M := hc.multi) (a := 2) (b := 1) (c := 0)
    (h'.exists_isRuleHom h'.choose (hk := h'.choose_spec.choose_spec.2.2.fst.one)
      (hS := h'.isDiscSetting_fst (i := 1) (j := 0) rfl rfl)
      (hS' := h'.isDiscSetting_snd (i := 2) (j := 0) rfl rfl)).choose_spec

/-- The classes of the triangle maps of exchanges. -/
def lowTurnHom {a a' b : CircleFamily E} {ha : IsDiagramFamily E a} {ha' : IsDiagramFamily E a'}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a' b}
    {Z : MarkedSurface E.Surface} (h : IsLowExchanged m f S S' ![b, a, a'] ![0, 1, 2])
    (r : CirclePath S ha hb hx Z) (q : CirclePath S' ha' hb hx' Z) :
    circleComplex m f r ⟶ circleComplex m f q :=
  lowTurnMaps h Z r q

/-- **The class of each triangle map** of an exchange. -/
theorem lowTurnHom_eq_homMk (h : IsLowExchanged m f S S' ![c l, c j, c i] ![0, 1, 2]) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {hi : IsDiagramFamily E (c i)} {hj : IsDiagramFamily E (c j)}
    {hl : IsDiagramFamily E (c l)} {hx : CurveFamily.Crosses (c j) (c l)}
    {hx' : CurveFamily.Crosses (c i) (c l)} {Z : MarkedSurface E.Surface}
    {Δ : MultiAnalyticData hc.multi} {r : CirclePath S hj hl hx Z} {q : CirclePath S' hi hl hx' Z}
    {φ : _} (hr : (markedData (D := hc.multi.pair j l hjl) Z (Δ.pairData j l hjl)).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair i l hil) Z (Δ.pairData i l hil)).IsPath q.2.1)
    (hφ : IsLowTurnRule (M := hc.multi) hij m f (hc.gens S j l) (hc.gens S' i l) Z Δ r.2.1 q.2.1
      φ) : ∃ hφ, lowTurnHom h r q = VariableComplex.homMk (C := circleComplex m f r)
        (C' := circleComplex m f q) φ hφ :=
  (isRuleHom_lowTurnMaps hc (hk := h.choose_spec.choose_spec.2.2.fst.one) (hjl := hjl) (hil := hil)
    (hS := h.isDiscSetting_fst (i := 1) (j := 0) (hc := h.choose) (hij := by decide) rfl rfl)
    (hS' := h.isDiscSetting_snd (i := 2) (j := 0) (hc := h.choose) (hij := by decide) rfl rfl)
    h).eq_homMk hr hq hφ

end Some

section Laws

variable {a b c d : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d} {hab : CurveFamily.Crosses a b}
  {hcb : CurveFamily.Crosses c b} {hdb : CurveFamily.Crosses d b} {had : CurveFamily.Crosses a d}
  {hcd : CurveFamily.Crosses c d} {Y Z : MarkedSurface E.Surface}

/-- **Exchanges do not depend on the complex structure** of the surface. -/
theorem transport_comp_lowTurnHom (h : IsLowExchanged m f S S' ![b, a, c] ![0, 1, 2])
    (h' : IsLowExchanged m .minus S S' ![b, a, c] ![0, 1, 2]) {hk hS hord hS' hord'}
    (r : CirclePath S ha hb hab Y) (r' : CirclePath S ha hb hab Z) (q : CirclePath S' hc hb hcb Y)
    (q' : CirclePath S' hc hb hcb Z) :
    (transport (D := withCircles ha hb hab) m f hk hS hord r r').hom ≫ lowTurnHom h r' q' =
      lowTurnHom h r q ≫ (transport (D := withCircles hc hb hcb) m f hk hS' hord' q q').hom := by
  obtain ⟨hm, G, h₁, h₂, H⟩ := h'
  have hc₀ := H.corner 2 rfl 1 rfl 0 rfl (by decide)
  rw [← h₁ 1 0 rfl rfl, ← h₂ 2 0 rfl rfl] at hc₀
  exact (isRuleHom_lowTurnMaps hm (i := 2) (j := 1) (l := 0) (hij := by decide) h).transport_comp
    (hc₀.isCornerRule (by decide) (by decide) f) (hc₀.of_minus f).hasMaps r r' q q'

/-- **Exchanges after changes of the first lower circles.** -/
theorem lowerHom_comp_lowTurnHom (h : IsLowExchanged m f S S' ![b, a, d, c] ![0, 1, 2, 1])
    (h₁ : IsSided m f S ![c, a, b] {0, 1} {2}) (h₂ : IsLowExchanged m f S S' ![b, c, d] ![0, 1, 2])
    (h₃ : IsLowExchanged m f S S' ![b, a, d] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S hc hb hcb Z) (t : CirclePath S' hd hb hdb Z) :
    lowerHom h₁ r q ≫ lowTurnHom h₂ q t = lowTurnHom h₃ r t := by
  obtain ⟨hm, G, e, e', H⟩ := id h
  exact H.first_comp (i := 2) (j := 3) (j' := 1) (l := 0) (hjl := by decide) (hj'l := by decide)
    (hil := by decide) (hk := H.fst.one) (hS := h.isDiscSetting_fst rfl rfl)
    (hS' := h.isDiscSetting_fst rfl rfl) (hS'' := h.isDiscSetting_snd rfl rfl)
    (isRuleHom_lowerMaps hm (i := 3) (j := 1) (l := 0) (hij := by decide) h₁)
    (isRuleHom_lowTurnMaps hm (i := 2) (j := 3) (l := 0) (hij := by decide) h₂)
    (isRuleHom_lowTurnMaps hm (i := 2) (j := 1) (l := 0) (hij := by decide) h₃) rfl rfl rfl rfl
    (e 1 0 rfl rfl) (e 3 0 rfl rfl) (e' 2 0 rfl rfl) r q t

/-- **Exchanges before changes of the second lower circles.** -/
theorem lowTurnHom_comp_lowerHom (h : IsLowExchanged m f S S' ![b, a, c, d] ![0, 1, 2, 2])
    (h₁ : IsLowExchanged m f S S' ![b, a, c] ![0, 1, 2]) (h₂ : IsSided m f S' ![d, c, b] {0, 1} {2})
    (h₃ : IsLowExchanged m f S S' ![b, a, d] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S' hc hb hcb Z) (t : CirclePath S' hd hb hdb Z) :
    lowTurnHom h₁ r q ≫ lowerHom h₂ q t = lowTurnHom h₃ r t := by
  obtain ⟨hm, G, e, e', H⟩ := id h
  exact H.comp_second (i := 2) (i' := 3) (j := 1) (l := 0) (hjl := by decide) (hil := by decide)
    (hi'l := by decide) (hk := H.fst.one) (hS := h.isDiscSetting_fst rfl rfl)
    (hS' := h.isDiscSetting_snd rfl rfl) (hS'' := h.isDiscSetting_snd rfl rfl)
    (isRuleHom_lowTurnMaps hm (i := 2) (j := 1) (l := 0) (hij := by decide) h₁)
    (isRuleHom_lowerMaps hm (i := 3) (j := 2) (l := 0) (hij := by decide) h₂)
    (isRuleHom_lowTurnMaps hm (i := 3) (j := 1) (l := 0) (hij := by decide) h₃) rfl rfl rfl rfl
    (e 1 0 rfl rfl) (e' 2 0 rfl rfl) (e' 3 0 rfl rfl) r q t

/-- **Exchanges commute with changes of the upper circles.** -/
theorem lowTurnHom_comp_upperHom (h : IsLowExchanged m f S S' ![b, a, c, d] ![0, 1, 2, 0])
    (h₁ : IsLowExchanged m f S S' ![b, a, c] ![0, 1, 2]) (h₂ : IsSided m f S' ![c, b, d] {0} {1, 2})
    (h₃ : IsSided m f S ![a, b, d] {0} {1, 2}) (h₄ : IsLowExchanged m f S S' ![d, a, c] ![0, 1, 2])
    (r : CirclePath S ha hb hab Z) (q : CirclePath S' hc hb hcb Z) (q' : CirclePath S ha hd had Z)
    (t : CirclePath S' hc hd hcd Z) :
    lowTurnHom h₁ r q ≫ upperHom h₂ q t = upperHom h₃ r q' ≫ lowTurnHom h₄ q' t := by
  obtain ⟨hm, G, e, e', H⟩ := id h
  exact H.upper_comm (i := 2) (j := 1) (l := 0) (l' := 3) (hjl := by decide) (hil := by decide)
    (hjl' := by decide) (hil' := by decide) (hk := H.fst.one) (hT := h.isDiscSetting_fst rfl rfl)
    (hS := h.isDiscSetting_snd rfl rfl) (hT' := h.isDiscSetting_fst rfl rfl)
    (hS' := h.isDiscSetting_snd rfl rfl)
    (isRuleHom_lowTurnMaps hm (i := 2) (j := 1) (l := 0) (hij := by decide) h₁)
    (isRuleHom_upperMaps hm (i := 2) (j := 0) (l := 3) (hjl := by decide) h₂)
    (isRuleHom_upperMaps hm (i := 1) (j := 0) (l := 3) (hjl := by decide) h₃)
    (isRuleHom_lowTurnMaps hm (i := 2) (j := 1) (l := 3) (hij := by decide) h₄) rfl rfl rfl rfl
    (e 1 0 rfl rfl) (e' 2 0 rfl rfl) (e 1 3 rfl rfl) (e' 2 3 rfl rfl) r q q' t

end Laws

end FurtherProofs.FloerNaturality
