/-
The classes of the maps of changes of circles, for three families.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SideHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SidedFamilies

/-!
# The classes of the maps of changes of circles, for three families

Three families of circles that are sided have classes of triangle maps for the change of the upper
or of the lower circles.  They are also the classes of the triangle maps of any larger number of
families.

## Main definitions

* `FurtherProofs.FloerNaturality.CirclePath`: the paths for two families of circles.
* `FurtherProofs.FloerNaturality.upperHom`, `FurtherProofs.FloerNaturality.lowerHom`: the
  classes of the maps of changes of circles.

## Main results

* `FurtherProofs.FloerNaturality.isRuleHom_upperMaps`,
  `FurtherProofs.FloerNaturality.isRuleHom_lowerMaps`: the classes for three of some families.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Strong settings are settings for every flavour. -/
theorem IsSided.of_minus {E : PointedDiagram} {N : ℕ} {c : Fin N → CircleFamily E} {m : Fin E.k}
    {S : TupleSystem E} {T T' : Set (Fin N)} (h : IsSided m .minus S c T T') (f : Flavour) :
    IsSided m f S c T T' :=
  h.imp fun _ H => H.of_minus f

variable {N n : ℕ}

section Face

variable {M : MultiDiagram N} {e : Fin n → Fin N} (he : Function.Injective e) (hn : 2 ≤ n)

/-- The data of some of the families on a marked surface. -/
theorem markedMultiData_face (Z : MarkedSurface M.Surface) (Δ : MultiAnalyticData M) :
    markedMultiData (M := M.face e he hn) Z (Δ.face e he hn) =
      (markedMultiData Z Δ).face e he hn := by
  have key : ∀ {D : MultiDiagram n} {A B : MultiAnalyticData D}, A.marked = B.marked →
      A.nearDiagonal = B.nearDiagonal → A.metric = B.metric → A = B := by
    rintro D ⟨⟩ ⟨⟩ rfl rfl rfl
    rfl
  exact key rfl rfl (markedMetric_eq Z Δ (he.ne (zero_ne_one_index (M.face e he hn)))).symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin M.k} {f : Flavour}
  {S : ∀ a b : Fin N, Set (M.Generator a b)} {a b c : Fin n} {hab : a ≠ b} {hbc : b ≠ c}
  {hac : a ≠ c} {hk : M.k = 1}
  {hS : IsDiscSetting (M.pair (e a) (e b) (he.ne hab)) f (S (e a) (e b))}
  {hS' : IsDiscSetting (M.pair (e a) (e c) (he.ne hac)) f (S (e a) (e c))}
  {hS'' : IsDiscSetting (M.pair (e b) (e c) (he.ne hbc)) f (S (e b) (e c))}

/-- The maps of a change of the upper circles are such maps for some of the families. -/
theorem IsRuleHom.of_face_upper
    {g : PathMaps (M := M) (he.ne hab) (he.ne hac) m f (S (e a) (e b)) (S (e a) (e c))}
    (hg : IsRuleHom (M := M.face e he hn) (hab := hab) (hab' := hac) m
      (IsUpperRule (M := M.face e he hn) hbc m f fun x y => S (e x) (e y)) hk hS hS' g) :
    IsRuleHom (M := M) m (IsUpperRule (M := M) (he.ne hbc) m f S) hk hS hS' g where
  pathIso_comp := hg.pathIso_comp
  comp_pathIso := hg.comp_pathIso
  eq_homMk {Z Δ r q φ} hr hq := fun ⟨ψ, hψ, h⟩ => hg.eq_homMk (Δ := Δ.face e he hn) hr hq ⟨ψ, by
    rw [markedMultiData_face]
    exact IsUpperMap.face he hn (hab := hab) hψ, h⟩

/-- The maps of a change of the lower circles are such maps for some of the families. -/
theorem IsRuleHom.of_face_lower
    {g : PathMaps (M := M) (he.ne hbc) (he.ne hac) m f (S (e b) (e c)) (S (e a) (e c))}
    (hg : IsRuleHom (M := M.face e he hn) (hab := hbc) (hab' := hac) m
      (IsLowerRule (M := M.face e he hn) hab m f fun x y => S (e x) (e y)) hk hS'' hS' g) :
    IsRuleHom (M := M) m (IsLowerRule (M := M) (he.ne hab) m f S) hk hS'' hS' g where
  pathIso_comp := hg.pathIso_comp
  comp_pathIso := hg.comp_pathIso
  eq_homMk {Z Δ r q φ} hr hq := fun ⟨ψ, hψ, h⟩ => hg.eq_homMk (Δ := Δ.face e he hn) hr hq ⟨ψ, by
    rw [markedMultiData_face]
    exact IsLowerMap.face he hn (hbc := hbc) hψ, h⟩

end Face

section Triples

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour}
  {S : TupleSystem E}

section Three

variable {c : Fin 3 → CircleFamily E}

/-- The classes of the triangle maps of a change of the upper circles, from the second to the third
of three families. -/
def upperMaps (h : IsSided m f S c {0} {1, 2}) :
    PathMaps (M := h.choose.multi) (a := 0) (b := 1) (a' := 0) (b' := 2) (by decide) (by decide) m f
      (h.choose.gens S 0 1) (h.choose.gens S 0 2) :=
  (h.choose_spec.exists_isRuleHom_upper (hjl := show (1 : Fin 3) ≠ 2 by decide) (by simp) (by simp)
    (by simp)).choose

/-- The classes of the triangle maps of a change of the lower circles, from the second to the first
of three families. -/
def lowerMaps (h : IsSided m f S c {0, 1} {2}) :
    PathMaps (M := h.choose.multi) (a := 1) (b := 2) (a' := 0) (b' := 2) (by decide) (by decide) m f
      (h.choose.gens S 1 2) (h.choose.gens S 0 2) :=
  (h.choose_spec.exists_isRuleHom_lower (hij := show (0 : Fin 3) ≠ 1 by decide) (by simp) (by simp)
    (by simp)).choose

end Three

variable {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c) {i j l : Fin N} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {hk : E.k = 1}
  {hS : IsDiscSetting (hc.multi.pair i j hij) f (hc.gens S i j)}
  {hS' : IsDiscSetting (hc.multi.pair i l hil) f (hc.gens S i l)}
  {hS'' : IsDiscSetting (hc.multi.pair j l hjl) f (hc.gens S j l)}

/-- **The classes of the triangle maps** of a change of the upper circles, for three of some
families. -/
theorem isRuleHom_upperMaps (h : IsSided m f S ![c i, c j, c l] {0} {1, 2}) :
    IsRuleHom (M := hc.multi) m (IsUpperRule (M := hc.multi) hjl m f (hc.gens S)) hk hS hS'
      (upperMaps h) := by
  have he := injective_vec₃ hij hjl hil
  have hce : c ∘ ![i, j, l] = ![c i, c j, c l] := funext fun x => by fin_cases x <;> rfl
  have h' : IsSided m f S (c ∘ ![i, j, l]) {0} {1, 2} := hce ▸ h
  have key : ∀ {c₁ : Fin 3 → CircleFamily E} (e₁ : c ∘ ![i, j, l] = c₁)
      (h₁ : IsSided m f S c₁ {0} {1, 2}), HEq (upperMaps h') (upperMaps h₁) := by
    rintro _ rfl _
    rfl
  have e : (upperMaps h' : PathMaps (M := hc.multi) hij hil m f (hc.gens S i j) (hc.gens S i l)) =
    upperMaps h := eq_of_heq (key hce h)
  rw [← e]
  exact IsRuleHom.of_face_upper he (by norm_num) (M := hc.multi) (S := hc.gens S) (a := 0) (b := 1)
    (c := 2) (h'.choose_spec.exists_isRuleHom_upper (by simp) (by simp) (by simp)).choose_spec

/-- **The classes of the triangle maps** of a change of the lower circles, for three of some
families. -/
theorem isRuleHom_lowerMaps (h : IsSided m f S ![c i, c j, c l] {0, 1} {2}) :
    IsRuleHom (M := hc.multi) m (IsLowerRule (M := hc.multi) hij m f (hc.gens S)) hk hS'' hS'
      (lowerMaps h) := by
  have he := injective_vec₃ hij hjl hil
  have hce : c ∘ ![i, j, l] = ![c i, c j, c l] := funext fun x => by fin_cases x <;> rfl
  have h' : IsSided m f S (c ∘ ![i, j, l]) {0, 1} {2} := hce ▸ h
  have key : ∀ {c₁ : Fin 3 → CircleFamily E} (e₁ : c ∘ ![i, j, l] = c₁)
      (h₁ : IsSided m f S c₁ {0, 1} {2}), HEq (lowerMaps h') (lowerMaps h₁) := by
    rintro _ rfl _
    rfl
  have e : (lowerMaps h' : PathMaps (M := hc.multi) hjl hil m f (hc.gens S j l) (hc.gens S i l)) =
    lowerMaps h := eq_of_heq (key hce h)
  rw [← e]
  exact IsRuleHom.of_face_lower he (by norm_num) (M := hc.multi) (S := hc.gens S) (a := 0) (b := 1)
    (c := 2) (h'.choose_spec.exists_isRuleHom_lower (by simp) (by simp) (by simp)).choose_spec

end Triples

section Paths

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S : TupleSystem E} {a b : CircleFamily E}
  {Z : MarkedSurface E.Surface}

variable (S) in
/-- The paths over the marked surface `Z` for two families of circles, with their data. -/
abbrev CirclePath (ha : IsDiagramFamily E a) (hb : IsDiagramFamily E b)
    (hx : CurveFamily.Crosses a b) (Z : MarkedSurface E.Surface) : Type :=
  PathDatum (D := withCircles ha hb hx) {x | x.1 ∈ S a b} Z

variable {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b}
  (m : Fin E.k) (f : Flavour)

/-- The complex of such a path. -/
abbrev circleComplex (r : CirclePath S ha hb hx Z) : VariableComplex.{0, 0} (ZMod 2) :=
  lowComplex (D := withCircles ha hb hx) m f {x | x.1 ∈ S a b} Z r.2.1

variable {m f} {a' b' : CircleFamily E} {ha' : IsDiagramFamily E a'} {hb' : IsDiagramFamily E b'}

section Upper

variable {hx' : CurveFamily.Crosses a b'} (h : IsSided m f S ![a, b, b'] {0} {1, 2})

/-- The classes of the triangle maps of a change of the upper circles. -/
def upperHom (r : CirclePath S ha hb hx Z) (q : CirclePath S ha hb' hx' Z) :
    circleComplex m f r ⟶ circleComplex m f q :=
  upperMaps h Z r q

end Upper

section Lower

variable {hx' : CurveFamily.Crosses a' b} (h : IsSided m f S ![a', a, b] {0, 1} {2})

/-- The classes of the triangle maps of a change of the lower circles. -/
def lowerHom (r : CirclePath S ha hb hx Z) (q : CirclePath S ha' hb hx' Z) :
    circleComplex m f r ⟶ circleComplex m f q :=
  lowerMaps h Z r q

end Lower

end Paths

end FurtherProofs.FloerNaturality
