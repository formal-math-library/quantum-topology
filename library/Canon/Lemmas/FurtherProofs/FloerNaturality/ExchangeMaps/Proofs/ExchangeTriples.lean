/-
The classes of the triangle maps of exchanges, for three families.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CircleHoms

/-!
# The classes of the maps of exchanges, for three families

A lower family of circles and upper ones of two handlebodies have a class of triangle maps, from the
first upper family to the second one.  It is also the class of the triangle maps of any larger
number of families, and it commutes with changes of circles and of the complex structure.

## Main definitions

* `FurtherProofs.FloerNaturality.IsExchanged`: families of circles with exchanges.
* `FurtherProofs.FloerNaturality.turnHom`: the classes of the maps of exchanges.

## Main results

* `FurtherProofs.FloerNaturality.turnHom_eq_homMk`: the maps.
* `FurtherProofs.FloerNaturality.upperHom_comp_turnHom`,
  `FurtherProofs.FloerNaturality.turnHom_comp_upperHom`,
  `FurtherProofs.FloerNaturality.lowerHom_comp_turnHom`: changes of circles.
* `FurtherProofs.FloerNaturality.transport_comp_turnHom`: other complex structures.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N n : ℕ}

/-- The maps with a top generator at the second vertex are such maps for some of the families. -/
theorem IsRuleHom.of_face_turn {M : MultiDiagram N} {e : Fin n → Fin N} (he : Function.Injective e)
    (hn : 2 ≤ n) {m : Fin M.k} {f : Flavour} {a b c : Fin n} {hab : a ≠ b} {hbc : b ≠ c}
    {hac : a ≠ c} {hk : M.k = 1} {S₁ : Set (M.Generator (e a) (e b))}
    {S₃ : Set (M.Generator (e a) (e c))}
    {hS : IsDiscSetting (M.pair (e a) (e b) (he.ne hab)) f S₁}
    {hS' : IsDiscSetting (M.pair (e a) (e c) (he.ne hac)) f S₃}
    {g : PathMaps (M := M) (he.ne hab) (he.ne hac) m f S₁ S₃}
    (hg : IsRuleHom (M := M.face e he hn) (hab := hab) (hab' := hac) m
      (IsTurnRule (M := M.face e he hn) (i := a) hbc m f S₁ S₃) hk hS hS' g) :
    IsRuleHom (M := M) m (IsTurnRule (M := M) (he.ne hbc) m f S₁ S₃) hk hS hS' g where
  pathIso_comp := hg.pathIso_comp
  comp_pathIso := hg.comp_pathIso
  eq_homMk {Z Δ r q φ} hr hq := fun ⟨ψ, hψ, h⟩ => hg.eq_homMk (Δ := Δ.face e he hn) hr hq ⟨ψ, by
    rw [markedMultiData_face]
    exact IsUpperMap.face he hn (hab := hab) hψ, h⟩

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} {S S' : TupleSystem E}

variable (m f S S') in
/-- The families `c` with `σ a = 0` are lower circles, those with `σ a = 1` and with `σ a = 2` are
upper circles of two handlebodies, with the generators in `S` and in `S'`, and the exchanges of
upper circles have maps. -/
def IsExchanged (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop :=
  ∃ (h : AreFamilies E c) (G : ∀ a b : Fin N, Set (h.multi.Generator a b)),
    (∀ a b, σ a = 0 → σ b = 1 → h.gens S a b = G a b) ∧
    (∀ a b, σ a = 0 → σ b = 2 → h.gens S' a b = G a b) ∧
      IsExchangeRule h.multi m f (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) G

section Pairs

variable {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} (h : IsExchanged m f S S' c σ)
  {i j : Fin N} {hc : AreFamilies E c} {hij : i ≠ j}
include h

/-- The pairs of a lower and a first upper family. -/
theorem IsExchanged.isDiscSetting_fst (hi : σ i = 0) (hj : σ j = 1) :
    IsDiscSetting (hc.multi.pair i j hij) f (hc.gens S i j) := by
  obtain ⟨_, G, h₁, -, H⟩ := h
  exact h₁ i j hi hj ▸ H.fst.isDiscSetting hi hj hij

/-- The pairs of a lower and a second upper family. -/
theorem IsExchanged.isDiscSetting_snd (hi : σ i = 0) (hj : σ j = 2) :
    IsDiscSetting (hc.multi.pair i j hij) f (hc.gens S' i j) := by
  obtain ⟨_, G, -, h₁, H⟩ := h
  exact h₁ i j hi hj ▸ H.snd.isDiscSetting hi hj hij

end Pairs

section Maps

variable {c : Fin 3 → CircleFamily E}

/-- There are classes of the triangle maps of exchanges. -/
theorem IsExchanged.exists_isRuleHom (h : IsExchanged m f S S' c ![0, 1, 2]) (hc : AreFamilies E c)
    {hk : E.k = 1} {hS : IsDiscSetting (hc.multi.pair 0 1 (by decide)) f (hc.gens S 0 1)}
    {hS' : IsDiscSetting (hc.multi.pair 0 2 (by decide)) f (hc.gens S' 0 2)} :
    ∃ g, IsRuleHom (M := hc.multi) m (IsTurnRule (M := hc.multi) (i := 0)
      (show (1 : Fin 3) ≠ 2 by decide) m f (hc.gens S 0 1) (hc.gens S' 0 2)) hk hS hS' g := by
  obtain ⟨_, G, h₁, h₂, H⟩ := h
  exact (H.corner 0 rfl 1 rfl 2 rfl (by decide)).exists_isRuleHom (h₁ 0 1 rfl rfl) (h₂ 0 2 rfl rfl)

/-- The classes of the triangle maps of exchanges, from the second to the third of three
families. -/
def turnMaps (h : IsExchanged m f S S' c ![0, 1, 2]) :
    PathMaps (M := h.choose.multi) (a := 0) (b := 1) (a' := 0) (b' := 2) (by decide) (by decide) m f
      (h.choose.gens S 0 1) (h.choose.gens S' 0 2) :=
  (h.exists_isRuleHom h.choose (hk := h.choose_spec.choose_spec.2.2.fst.one)
    (hS := h.isDiscSetting_fst (i := 0) (j := 1) rfl rfl)
    (hS' := h.isDiscSetting_snd (i := 0) (j := 2) rfl rfl)).choose

end Maps

section Some

variable {c : Fin N → CircleFamily E} (hc : AreFamilies E c) {i j l : Fin N} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {hk : E.k = 1}
  {hS : IsDiscSetting (hc.multi.pair i j hij) f (hc.gens S i j)}
  {hS' : IsDiscSetting (hc.multi.pair i l hil) f (hc.gens S' i l)}

/-- **The classes of the triangle maps** of exchanges, for three of some families. -/
theorem isRuleHom_turnMaps (h : IsExchanged m f S S' ![c i, c j, c l] ![0, 1, 2]) :
    IsRuleHom (M := hc.multi) m (IsTurnRule (M := hc.multi) hjl m f (hc.gens S i j)
      (hc.gens S' i l)) hk hS hS' (turnMaps h) := by
  have he := injective_vec₃ hij hjl hil
  have hce : c ∘ ![i, j, l] = ![c i, c j, c l] := funext fun x => by fin_cases x <;> rfl
  have h' : IsExchanged m f S S' (c ∘ ![i, j, l]) ![0, 1, 2] := hce ▸ h
  have key : ∀ {c₁ : Fin 3 → CircleFamily E} (e₁ : c ∘ ![i, j, l] = c₁)
      (h₁ : IsExchanged m f S S' c₁ ![0, 1, 2]), HEq (turnMaps h') (turnMaps h₁) := by
    rintro _ rfl _
    rfl
  have e : (turnMaps h' : PathMaps (M := hc.multi) hij hil m f (hc.gens S i j) (hc.gens S' i l)) =
    turnMaps h := eq_of_heq (key hce h)
  rw [← e]
  exact IsRuleHom.of_face_turn he (by norm_num) (M := hc.multi) (a := 0) (b := 1) (c := 2)
    (h'.exists_isRuleHom h'.choose (hk := h'.choose_spec.choose_spec.2.2.fst.one)
      (hS := h'.isDiscSetting_fst (i := 0) (j := 1) rfl rfl)
      (hS' := h'.isDiscSetting_snd (i := 0) (j := 2) rfl rfl)).choose_spec

/-- The classes of the triangle maps of exchanges. -/
def turnHom {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
    {Z : MarkedSurface E.Surface} (h : IsExchanged m f S S' ![a, b, b'] ![0, 1, 2])
    (r : CirclePath S ha hb hx Z) (q : CirclePath S' ha hb' hx' Z) :
    circleComplex m f r ⟶ circleComplex m f q :=
  turnMaps h Z r q

/-- **The class of each triangle map** of an exchange. -/
theorem turnHom_eq_homMk (h : IsExchanged m f S S' ![c i, c j, c l] ![0, 1, 2]) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {hi : IsDiagramFamily E (c i)} {hj : IsDiagramFamily E (c j)}
    {hl : IsDiagramFamily E (c l)} {hx : CurveFamily.Crosses (c i) (c j)}
    {hx' : CurveFamily.Crosses (c i) (c l)} {Z : MarkedSurface E.Surface}
    {Δ : MultiAnalyticData hc.multi} {r : CirclePath S hi hj hx Z} {q : CirclePath S' hi hl hx' Z}
    {φ : _} (hr : (markedData (D := hc.multi.pair i j hij) Z (Δ.pairData i j hij)).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair i l hil) Z (Δ.pairData i l hil)).IsPath q.2.1)
    (hφ : IsTurnRule (M := hc.multi) hjl m f (hc.gens S i j) (hc.gens S' i l) Z Δ r.2.1 q.2.1 φ) :
    ∃ hφ, turnHom h r q = VariableComplex.homMk (C := circleComplex m f r)
      (C' := circleComplex m f q) φ hφ :=
  (isRuleHom_turnMaps hc (hk := h.choose_spec.choose_spec.2.2.fst.one) (hij := hij) (hil := hil)
    (hS := h.isDiscSetting_fst (i := 0) (j := 1) (hc := h.choose) (hij := by decide) rfl rfl)
    (hS' := h.isDiscSetting_snd (i := 0) (j := 2) (hc := h.choose) (hij := by decide) rfl rfl)
    h).eq_homMk hr hq hφ

end Some

section Laws

variable {a b c d : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d} {hab : CurveFamily.Crosses a b}
  {hac : CurveFamily.Crosses a c} {had : CurveFamily.Crosses a d} {hbc : CurveFamily.Crosses b c}
  {hbd : CurveFamily.Crosses b d} {Y Z : MarkedSurface E.Surface}

/-- **Exchanges do not depend on the complex structure** of the surface. -/
theorem transport_comp_turnHom (h : IsExchanged m f S S' ![a, b, c] ![0, 1, 2])
    (h' : IsExchanged m .minus S S' ![a, b, c] ![0, 1, 2]) {hk hS hord hS' hord'}
    (r : CirclePath S ha hb hab Y) (r' : CirclePath S ha hb hab Z) (q : CirclePath S' ha hc hac Y)
    (q' : CirclePath S' ha hc hac Z) :
    (transport (D := withCircles ha hb hab) m f hk hS hord r r').hom ≫ turnHom h r' q' =
      turnHom h r q ≫ (transport (D := withCircles ha hc hac) m f hk hS' hord' q q').hom := by
  obtain ⟨hm, G, h₁, h₂, H⟩ := h'
  have hc₀ := H.corner 0 rfl 1 rfl 2 rfl (by decide)
  exact (isRuleHom_turnMaps hm (i := 0) (j := 1) (l := 2) (hjl := by decide) h).transport_comp
    (hc₀.isCornerRule_turn (h₁ 0 1 rfl rfl) (h₂ 0 2 rfl rfl)) (hc₀.of_minus f).hasMaps r r' q q'

/-- **Exchanges after changes of the first upper circles.** -/
theorem upperHom_comp_turnHom (h : IsExchanged m f S S' ![a, b, d, c] ![0, 1, 2, 1])
    (h₁ : IsSided m f S ![a, b, c] {0} {1, 2}) (h₂ : IsExchanged m f S S' ![a, c, d] ![0, 1, 2])
    (h₃ : IsExchanged m f S S' ![a, b, d] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S ha hc hac Z) (t : CirclePath S' ha hd had Z) :
    upperHom h₁ r q ≫ turnHom h₂ q t = turnHom h₃ r t := by
  obtain ⟨hm, G, e, e', H⟩ := id h
  exact H.first_comp (i := 0) (j := 1) (j' := 3) (l := 2) (hij := by decide) (hij' := by decide)
    (hil := by decide) (hk := H.fst.one) (hS := h.isDiscSetting_fst rfl rfl)
    (hS' := h.isDiscSetting_fst rfl rfl) (hS'' := h.isDiscSetting_snd rfl rfl)
    (isRuleHom_upperMaps hm (i := 0) (j := 1) (l := 3) (hjl := by decide) h₁)
    (isRuleHom_turnMaps hm (i := 0) (j := 3) (l := 2) (hjl := by decide) h₂)
    (isRuleHom_turnMaps hm (i := 0) (j := 1) (l := 2) (hjl := by decide) h₃) rfl rfl rfl rfl
    (e 0 1 rfl rfl) (e 0 3 rfl rfl) (e' 0 2 rfl rfl) r q t

/-- **Exchanges before changes of the second upper circles.** -/
theorem turnHom_comp_upperHom (h : IsExchanged m f S S' ![a, b, c, d] ![0, 1, 2, 2])
    (h₁ : IsExchanged m f S S' ![a, b, c] ![0, 1, 2]) (h₂ : IsSided m f S' ![a, c, d] {0} {1, 2})
    (h₃ : IsExchanged m f S S' ![a, b, d] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S' ha hc hac Z) (t : CirclePath S' ha hd had Z) :
    turnHom h₁ r q ≫ upperHom h₂ q t = turnHom h₃ r t := by
  obtain ⟨hm, G, e, e', H⟩ := id h
  exact H.comp_second (i := 0) (j := 1) (l := 2) (l' := 3) (hij := by decide) (hil := by decide)
    (hil' := by decide) (hk := H.fst.one) (hS := h.isDiscSetting_fst rfl rfl)
    (hS' := h.isDiscSetting_snd rfl rfl) (hS'' := h.isDiscSetting_snd rfl rfl)
    (isRuleHom_turnMaps hm (i := 0) (j := 1) (l := 2) (hjl := by decide) h₁)
    (isRuleHom_upperMaps hm (i := 0) (j := 2) (l := 3) (hjl := by decide) h₂)
    (isRuleHom_turnMaps hm (i := 0) (j := 1) (l := 3) (hjl := by decide) h₃) rfl rfl rfl rfl
    (e 0 1 rfl rfl) (e' 0 2 rfl rfl) (e' 0 3 rfl rfl) r q t

/-- **Exchanges commute with changes of the lower circles.** -/
theorem lowerHom_comp_turnHom (h : IsExchanged m f S S' ![b, c, d, a] ![0, 1, 2, 0])
    (h₁ : IsSided m f S ![a, b, c] {0, 1} {2}) (h₂ : IsExchanged m f S S' ![a, c, d] ![0, 1, 2])
    (h₃ : IsExchanged m f S S' ![b, c, d] ![0, 1, 2]) (h₄ : IsSided m f S' ![a, b, d] {0, 1} {2})
    (r : CirclePath S hb hc hbc Z) (q : CirclePath S ha hc hac Z) (q' : CirclePath S' hb hd hbd Z)
    (t : CirclePath S' ha hd had Z) :
    lowerHom h₁ r q ≫ turnHom h₂ q t = turnHom h₃ r q' ≫ lowerHom h₄ q' t := by
  obtain ⟨hm, G, e, e', H⟩ := id h
  exact H.lower_comm (i := 3) (i' := 0) (j := 1) (l := 2) (hij := by decide) (hil := by decide)
    (hi'j := by decide) (hi'l := by decide) (hk := H.fst.one) (hT := h.isDiscSetting_fst rfl rfl)
    (hS := h.isDiscSetting_fst rfl rfl) (hT' := h.isDiscSetting_snd rfl rfl)
    (hS' := h.isDiscSetting_snd rfl rfl)
    (isRuleHom_lowerMaps hm (i := 3) (j := 0) (l := 1) (hij := by decide) h₁)
    (isRuleHom_turnMaps hm (i := 3) (j := 1) (l := 2) (hjl := by decide) h₂)
    (isRuleHom_turnMaps hm (i := 0) (j := 1) (l := 2) (hjl := by decide) h₃)
    (isRuleHom_lowerMaps hm (i := 3) (j := 0) (l := 2) (hij := by decide) h₄) rfl rfl rfl rfl
    (e 0 1 rfl rfl) (e 3 1 rfl rfl) (e' 0 2 rfl rfl) (e' 3 2 rfl rfl) r q q' t

end Laws

end FurtherProofs.FloerNaturality
