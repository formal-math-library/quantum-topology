/-
The morphisms of exchanges of lower circles between transitive systems of complexes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowExchangeTriples

/-!
# The morphisms of exchanges of lower circles

Upper circles and lower circles of two handlebodies give two transitive systems of complexes.  When
there are enough families with exchanges from the first lower circles to the second ones, the
classes of the maps of all exchanges are one morphism between the two systems.

## Main definitions

* `FurtherProofs.FloerNaturality.IsLowExchangeClass`: classes of families with exchanges.
* `FurtherProofs.FloerNaturality.lowExchangeHom`: the morphism.

## Main results

* `FurtherProofs.FloerNaturality.vertexIso_comp_lowExchangeHom`: it is a map of transitive
  systems.
* `FurtherProofs.FloerNaturality.lowExchangeHom_eq_lowTurnHom`,
  `FurtherProofs.FloerNaturality.lowExchangeHom_eq_homMk`: its values.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin E.k) (S S' : TupleSystem E)
  (Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop)
  (a₀ a₀' b₀ : CircleFamily E) (R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop)

/-- A *class of exchanges* between the transitive system of `a₀` and `b₀` and that of `a₀'` and
`b₀`: the families `c` with `σ a = 0`, `σ a = 1` and `σ a = 2` are related to `b₀`, `a₀` and `a₀'`,
and they have exchanges.  Some of the families are again in the class, and one more family of each
kind joins two given sets of families. -/
structure IsLowExchangeClass : Prop where
  /-- There are families of all kinds. -/
  nonempty : ∃ c : Fin 3 → CircleFamily E, R c ![0, 1, 2]
  /-- The settings of the first pair. -/
  isSided_fst : IsSidedClass m S Q
  /-- The settings of the second pair. -/
  isSided_snd : IsSidedClass m S' Q'
  /-- The references of the first pair. -/
  references_fst : HasReferences m Q a₀ b₀
  /-- The references of the second pair. -/
  references_snd : HasReferences m Q' a₀' b₀
  /-- The families have exchanges. -/
  isExchanged : ∀ {N} {c : Fin N → CircleFamily E} {σ} (f : Flavour), R c σ →
    IsLowExchanged m f S S' c σ
  /-- The first lower circles and the upper ones are a setting. -/
  fst : ∀ {N} {c : Fin N → CircleFamily E} {σ}, R c σ → Q .minus c (σ ⁻¹' {1}) (σ ⁻¹' {0})
  /-- The second lower circles and the upper ones are a setting. -/
  snd : ∀ {N} {c : Fin N → CircleFamily E} {σ}, R c σ → Q' .minus c (σ ⁻¹' {2}) (σ ⁻¹' {0})
  /-- The families are related to the given ones. -/
  related : ∀ {N} {c : Fin N → CircleFamily E} {σ}, R c σ → ∀ a,
    AreEquivalentFamilies (E.w m) ((![b₀, a₀, a₀'] : Fin 3 → CircleFamily E) (σ a)) (c a)
  /-- Some of the families. -/
  comp : ∀ {N n} {c : Fin N → CircleFamily E} {σ} {e : Fin n → Fin N}, R c σ → e.Injective →
    2 ≤ n → R (c ∘ e) (σ ∘ e)
  /-- One more family. -/
  exists_common : ∀ {N n} {c : Fin N → CircleFamily E} {σ} {c' : Fin n → CircleFamily E} {σ'},
    R c σ → R c' σ' → ∀ i, ∃ b, R (Fin.snoc c b : Fin (N + 1) → CircleFamily E)
      (Fin.snoc σ i : Fin (N + 1) → Fin 3) ∧ R (Fin.snoc c' b : Fin (n + 1) → CircleFamily E)
        (Fin.snoc σ' i : Fin (n + 1) → Fin 3)

variable {m S S' Q Q' a₀ a₀' b₀ R} in
/-- Three of the families of a class of exchanges. -/
theorem IsLowExchangeClass.triple (hX : IsLowExchangeClass m S S' Q Q' a₀ a₀' b₀ R) {N : ℕ}
    {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} (h : R c σ) {i j l : Fin N} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) : R ![c i, c j, c l] ![σ i, σ j, σ l] := by
  have := hX.comp h (injective_vec₃ hij hjl hil) (by norm_num)
  convert this using 1 <;> funext x <;> fin_cases x <;> rfl

variable {m S S' Q Q' a₀ a₀' b₀ R} in
/-- One more family for two triples. -/
theorem IsLowExchangeClass.exists_common_triple
    (hX : IsLowExchangeClass m S S' Q Q' a₀ a₀' b₀ R) {a b c a' b' c' : CircleFamily E}
    (h : R ![a, b, c] ![0, 1, 2]) (h' : R ![a', b', c'] ![0, 1, 2]) (i : Fin 3) :
    ∃ x, R ![a, b, c, x] ![0, 1, 2, i] ∧ R ![a', b', c', x] ![0, 1, 2, i] := by
  obtain ⟨x, hx, hx'⟩ := hX.exists_common h h' i
  refine ⟨x, ?_, ?_⟩
  · convert hx using 1 <;> funext j <;> fin_cases j <;> rfl
  · convert hx' using 1 <;> funext j <;> fin_cases j <;> rfl

variable {m S S' Q Q' a₀ a₀' b₀ R} in
/-- Three of the families of a class of exchanges as a setting of the first pair. -/
theorem IsLowExchangeClass.triple_fst (hX : IsLowExchangeClass m S S' Q Q' a₀ a₀' b₀ R)
    {c : Fin 3 → CircleFamily E} {σ : Fin 3 → Fin 3} (h : R c σ) {T T' : Set (Fin 3)}
    (hT : ∀ a ∈ T, σ a = 1) (hT' : ∀ a ∈ T', σ a = 0) (f : Flavour) : Q f c T T' :=
  hX.isSided_fst.of_minus
    (hX.isSided_fst.comp (hX.fst h) Function.injective_id (by norm_num) hT hT')

variable {m S S' Q Q' a₀ a₀' b₀ R} in
/-- Three of the families of a class of exchanges as a setting of the second pair. -/
theorem IsLowExchangeClass.triple_snd (hX : IsLowExchangeClass m S S' Q Q' a₀ a₀' b₀ R)
    {c : Fin 3 → CircleFamily E} {σ : Fin 3 → Fin 3} (h : R c σ) {T T' : Set (Fin 3)}
    (hT : ∀ a ∈ T, σ a = 2) (hT' : ∀ a ∈ T', σ a = 0) (f : Flavour) : Q' f c T T' :=
  hX.isSided_snd.of_minus
    (hX.isSided_snd.comp (hX.snd h) Function.injective_id (by norm_num) hT hT')

/-- An upper family with lower ones of two handlebodies, with paths over one marked surface. -/
structure LowTurnVertex where
  /-- The upper circles. -/
  upper : CircleFamily E
  /-- The first lower circles. -/
  fst : CircleFamily E
  /-- The second lower circles. -/
  snd : CircleFamily E
  /-- The upper circles can serve in a diagram. -/
  isUpper : IsDiagramFamily E upper
  /-- The first lower circles can serve in a diagram. -/
  isFst : IsDiagramFamily E fst
  /-- The second lower circles can serve in a diagram. -/
  isSnd : IsDiagramFamily E snd
  /-- The first lower circles cross the upper ones. -/
  crosses_fst : CurveFamily.Crosses fst upper
  /-- The second lower circles cross the upper ones. -/
  crosses_snd : CurveFamily.Crosses snd upper
  /-- The families are in the class. -/
  mem : R ![upper, fst, snd] ![0, 1, 2]
  /-- The marked surface. -/
  surface : MarkedSurface E.Surface
  /-- The path of the first pair. -/
  fstPath : CirclePath S isFst isUpper crosses_fst surface
  /-- The path of the second pair. -/
  sndPath : CirclePath S' isSnd isUpper crosses_snd surface

variable {m S S' Q Q' a₀ a₀' b₀ R} (hX : IsLowExchangeClass m S S' Q Q' a₀ a₀' b₀ R) {f : Flavour}

namespace LowTurnVertex

variable (t t' t'' : LowTurnVertex S S' R)

/-- The first pair. -/
def source : CircleVertex m f S Q a₀ b₀ where
  lower := t.fst
  upper := t.upper
  isLower := t.isFst
  isUpper := t.isUpper
  crosses := t.crosses_fst
  related_lower := hX.related t.mem 1
  related_upper := hX.related t.mem 0
  isSetting := hX.isSided_fst.pair (hX.isSided_fst.of_minus (hX.fst t.mem)) (i := 1) (j := 0)
    (by decide) rfl rfl
  surface := t.surface
  path := t.fstPath

/-- The second pair. -/
def target : CircleVertex m f S' Q' a₀' b₀ where
  lower := t.snd
  upper := t.upper
  isLower := t.isSnd
  isUpper := t.isUpper
  crosses := t.crosses_snd
  related_lower := hX.related t.mem 2
  related_upper := hX.related t.mem 0
  isSetting := hX.isSided_snd.pair (hX.isSided_snd.of_minus (hX.snd t.mem)) (i := 2) (j := 0)
    (by decide) rfl rfl
  surface := t.surface
  path := t.sndPath

variable (f) in
/-- The class of the maps of the exchange. -/
def hom : (t.source (f := f) hX).complex ⟶ (t.target (f := f) hX).complex :=
  lowTurnHom (hX.isExchanged f t.mem) t.fstPath t.sndPath

variable (f) in
/-- The maps of two exchanges correspond to each other. -/
def Corresponds : Prop :=
  (vertexIso hX.isSided_fst hX.references_fst (t.source hX) (t'.source hX)).hom ≫ t'.hom hX f =
    t.hom hX f ≫ (vertexIso hX.isSided_snd hX.references_snd (t.target hX) (t'.target hX)).hom

variable {hX t t' t''}

/-- Exchanges that correspond to a third one. -/
theorem Corresponds.trans (h : t.Corresponds hX f t') (h' : t'.Corresponds hX f t'') :
    t.Corresponds hX f t'' := by
  have e := congrArg Iso.hom (vertexIso_trans hX.isSided_fst hX.references_fst
    (t.source (f := f) hX) (t'.source hX) (t''.source hX))
  have e' := congrArg Iso.hom (vertexIso_trans hX.isSided_snd hX.references_snd
    (t.target (f := f) hX) (t'.target hX) (t''.target hX))
  rw [Corresponds, ← e, ← e', Iso.trans_hom, Iso.trans_hom, Category.assoc, h', ← Category.assoc, h,
    Category.assoc]

/-- Exchanges correspond to each other in both orders. -/
theorem Corresponds.symm (h : t.Corresponds hX f t') : t'.Corresponds hX f t := by
  have e := vertexIso_comp_vertexIso hX.isSided_fst hX.references_fst (t'.source (f := f) hX)
    (t.source hX)
  have e' := vertexIso_comp_vertexIso hX.isSided_snd hX.references_snd (t.target (f := f) hX)
    (t'.target hX)
  rw [Corresponds, ← Category.comp_id (t.hom hX f), ← e', ← Category.assoc (t.hom hX f), ← h,
    Category.assoc, ← Category.assoc, e, Category.id_comp]

/-- Another first lower family. -/
theorem exists_corresponds_fst {x : CircleFamily E}
    (h : R ![t.upper, t.fst, t.snd, x] ![0, 1, 2, 1]) : ∃ t₁ : LowTurnVertex S S' R,
      t.Corresponds hX f t₁ ∧ t₁.upper = t.upper ∧ t₁.fst = x ∧ t₁.snd = t.snd := by
  have hc := (hX.isExchanged .minus h).choose
  have hx : IsDiagramFamily E x := hc.isDiagramFamily 3
  have hcr : CurveFamily.Crosses x t.upper := hc.crosses 3 0 (by decide)
  obtain ⟨q⟩ : Nonempty (CirclePath S hx t.isUpper hcr t.surface) := nonempty_pathDatum _ _
  have h₁ : R ![t.upper, x, t.snd] ![0, 1, 2] :=
    hX.triple h (i := 0) (j := 3) (l := 2) (by decide) (by decide) (by decide)
  have h₂ : Q f ![x, t.fst, t.upper] {0, 1} {2} := hX.triple_fst (hX.triple h (i := 3) (j := 1)
    (l := 0) (by decide) (by decide) (by decide)) (by simp) (by simp) f
  refine ⟨⟨t.upper, x, t.snd, t.isUpper, hx, t.isSnd, hcr, t.crosses_snd, h₁, t.surface, q,
    t.sndPath⟩, ?_, rfl, rfl, rfl⟩
  have e := (isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).lower (t.source hX)
    (hc₀ := hX.related h₁ 1) (hs := hX.isSided_fst.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) q (hX.isSided_fst.isSided h₂) h₂
  exact (congrArg (· ≫ _) e).trans ((lowerHom_comp_lowTurnHom (hX.isExchanged f h) _ _ _ _ _
    _).trans ((Category.comp_id _).symm.trans (congrArg (fun i : _ ≅ _ => t.hom hX f ≫ i.hom)
      (vertexIso_self hX.isSided_snd hX.references_snd (t.target hX)).symm)))

/-- Another second lower family. -/
theorem exists_corresponds_snd {x : CircleFamily E}
    (h : R ![t.upper, t.fst, t.snd, x] ![0, 1, 2, 2]) : ∃ t₁ : LowTurnVertex S S' R,
      t.Corresponds hX f t₁ ∧ t₁.upper = t.upper ∧ t₁.fst = t.fst ∧ t₁.snd = x := by
  have hc := (hX.isExchanged .minus h).choose
  have hx : IsDiagramFamily E x := hc.isDiagramFamily 3
  have hcr : CurveFamily.Crosses x t.upper := hc.crosses 3 0 (by decide)
  obtain ⟨q⟩ : Nonempty (CirclePath S' hx t.isUpper hcr t.surface) := nonempty_pathDatum _ _
  have h₁ : R ![t.upper, t.fst, x] ![0, 1, 2] :=
    hX.triple h (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide)
  have h₂ : Q' f ![x, t.snd, t.upper] {0, 1} {2} := hX.triple_snd (hX.triple h (i := 3) (j := 2)
    (l := 0) (by decide) (by decide) (by decide)) (by simp) (by simp) f
  refine ⟨⟨t.upper, t.fst, x, t.isUpper, t.isFst, hx, t.crosses_fst, hcr, h₁, t.surface, t.fstPath,
    q⟩, ?_, rfl, rfl, rfl⟩
  have e := (isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).lower (t.target hX)
    (hc₀ := hX.related h₁ 2) (hs := hX.isSided_snd.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) q (hX.isSided_snd.isSided h₂) h₂
  exact (congrArg (fun i : _ ≅ _ => i.hom ≫ _)
    (vertexIso_self hX.isSided_fst hX.references_fst (t.source hX))).trans
    ((Category.id_comp _).trans ((lowTurnHom_comp_lowerHom (hX.isExchanged f h) _ _ _ _ _
      _).symm.trans (congrArg (t.hom hX f ≫ ·) e.symm)))

/-- Another upper family. -/
theorem exists_corresponds_upper {x : CircleFamily E}
    (h : R ![t.upper, t.fst, t.snd, x] ![0, 1, 2, 0]) : ∃ t₁ : LowTurnVertex S S' R,
      t.Corresponds hX f t₁ ∧ t₁.upper = x ∧ t₁.fst = t.fst ∧ t₁.snd = t.snd := by
  have hc := (hX.isExchanged .minus h).choose
  have hx : IsDiagramFamily E x := hc.isDiagramFamily 3
  have hcr : CurveFamily.Crosses t.fst x := hc.crosses 1 3 (by decide)
  have hcr' : CurveFamily.Crosses t.snd x := hc.crosses 2 3 (by decide)
  obtain ⟨r⟩ : Nonempty (CirclePath S t.isFst hx hcr t.surface) := nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S' t.isSnd hx hcr' t.surface) := nonempty_pathDatum _ _
  have h₁ : R ![x, t.fst, t.snd] ![0, 1, 2] :=
    hX.triple h (i := 3) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  have h₂ : Q f ![t.fst, t.upper, x] {0} {1, 2} := hX.triple_fst (hX.triple h (i := 1) (j := 0)
    (l := 3) (by decide) (by decide) (by decide)) (by simp) (by simp) f
  have h₃ : Q' f ![t.snd, t.upper, x] {0} {1, 2} := hX.triple_snd (hX.triple h (i := 2) (j := 0)
    (l := 3) (by decide) (by decide) (by decide)) (by simp) (by simp) f
  refine ⟨⟨x, t.fst, t.snd, hx, t.isFst, t.isSnd, hcr, hcr', h₁, t.surface, r, q⟩, ?_, rfl, rfl,
    rfl⟩
  have e := (isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).upper (t.source hX)
    (hc₀ := hX.related h₁ 0) (hs := hX.isSided_fst.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) r (hX.isSided_fst.isSided h₂) h₂
  have e' := (isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).upper (t.target hX)
    (hc₀ := hX.related h₁ 0) (hs := hX.isSided_snd.pair h₃ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) q (hX.isSided_snd.isSided h₃) h₃
  exact (congrArg (· ≫ _) e).trans ((lowTurnHom_comp_upperHom (hX.isExchanged f h) _ _ _ _ _ _ _
    _).symm.trans (congrArg (t.hom hX f ≫ ·) e'.symm))

/-- The same families over any two marked surfaces. -/
theorem corresponds_of_eq (h₁ : t'.upper = t.upper) (h₂ : t'.fst = t.fst) (h₃ : t'.snd = t.snd) :
    t.Corresponds hX f t' := by
  obtain ⟨b, a, a', hb, ha, ha', hx, hx', h, Z, r, q⟩ := t
  obtain ⟨_, _, _, _, _, _, _, _, _, Y, r', q'⟩ := t'
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  have hs := hX.isSided_fst.pair (hX.fst h) (i := 1) (j := 0) (by decide) rfl rfl
  have hs' := hX.isSided_snd.pair (hX.snd h) (i := 2) (j := 0) (by decide) rfl rfl
  have H := (hX.isSided_fst.isSided hs).isStrong (i := 0) (j := 1) (ha := ha) (hb := hb) (hx := hx)
    (by simp) (by simp)
  have H' := (hX.isSided_snd.isSided hs').isStrong (i := 0) (j := 1) (ha := ha') (hb := hb)
    (hx := hx') (by simp) (by simp)
  have hk := (hX.isSided_fst.isSided hs).choose_spec.one
  have e := (isEdgeRelation_vertexIso (f := f) hX.isSided_fst hX.references_fst).transport
    (source hX ⟨_, _, _, hb, ha, ha', hx, hx', h, Z, r, q⟩) r' (hk := hk) (hS := H.1)
    (hord := H.2) hs
  have e' := (isEdgeRelation_vertexIso (f := f) hX.isSided_snd hX.references_snd).transport
    (target hX ⟨_, _, _, hb, ha, ha', hx, hx', h, Z, r, q⟩) q' (hk := hk) (hS := H'.1)
    (hord := H'.2) hs'
  exact (congrArg (· ≫ _) e).trans ((transport_comp_lowTurnHom (hX.isExchanged f h)
    (hX.isExchanged .minus h) r r' q q').trans (congrArg (_ ≫ ·) e'.symm))

variable (hX f t t') in
/-- **The maps of any two exchanges correspond to each other.** -/
theorem corresponds : t.Corresponds hX f t' := by
  -- common first lower circles
  obtain ⟨x, h, h'⟩ := hX.exists_common_triple t.mem t'.mem 1
  obtain ⟨s, e, -, hx, -⟩ := t.exists_corresponds_fst (hX := hX) (f := f) h
  obtain ⟨s', e', -, hx', -⟩ := t'.exists_corresponds_fst (hX := hX) (f := f) h'
  -- common second lower circles
  obtain ⟨y, h, h'⟩ := hX.exists_common_triple s.mem s'.mem 2
  obtain ⟨s₁, e₁, -, hx₁, hy⟩ := s.exists_corresponds_snd (hX := hX) (f := f) h
  obtain ⟨s₁', e₁', -, hx₁', hy'⟩ := s'.exists_corresponds_snd (hX := hX) (f := f) h'
  -- common upper circles
  obtain ⟨z, h, h'⟩ := hX.exists_common_triple s₁.mem s₁'.mem 0
  obtain ⟨s₂, e₂, hz, hx₂, hy₂⟩ := s₁.exists_corresponds_upper (hX := hX) (f := f) h
  obtain ⟨s₂', e₂', hz', hx₂', hy₂'⟩ := s₁'.exists_corresponds_upper (hX := hX) (f := f) h'
  exact (e.trans (e₁.trans e₂)).trans ((corresponds_of_eq (hz'.trans hz.symm) (by
    rw [hx₂', hx₁', hx', hx₂, hx₁, hx]) (by rw [hy₂', hy', hy₂, hy])).trans
      (e'.trans (e₁'.trans e₂')).symm)

/-- There are exchanges. -/
theorem nonempty (hX : IsLowExchangeClass m S S' Q Q' a₀ a₀' b₀ R) :
    Nonempty (LowTurnVertex S S' R) := by
  obtain ⟨c, h⟩ := hX.nonempty
  have hc := (hX.isExchanged .minus h).choose
  have Z : MarkedSurface E.Surface := MarkedSurface.refl E.Surface
  obtain ⟨r⟩ : Nonempty (CirclePath S (hc.isDiagramFamily 1) (hc.isDiagramFamily 0)
    (hc.crosses 1 0 (by decide)) Z) := nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S' (hc.isDiagramFamily 2) (hc.isDiagramFamily 0)
    (hc.crosses 2 0 (by decide)) Z) := nonempty_pathDatum _ _
  exact ⟨⟨_, _, _, hc.isDiagramFamily 0, hc.isDiagramFamily 1, hc.isDiagramFamily 2,
    hc.crosses 1 0 (by decide), hc.crosses 2 0 (by decide),
    hX.triple h (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide), Z, r, q⟩⟩

end LowTurnVertex

/-- **The morphism of exchanges** between the complexes of the two transitive systems. -/
def lowExchangeHom (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f S' Q' a₀' b₀) :
    v.complex ⟶ w.complex :=
  have t : LowTurnVertex S S' R := (LowTurnVertex.nonempty hX).some
  (vertexIso hX.isSided_fst hX.references_fst v (t.source hX)).hom ≫ t.hom hX f ≫
    (vertexIso hX.isSided_snd hX.references_snd (t.target hX) w).hom

/-- **The morphism of exchanges** commutes with the identifications of the first complexes. -/
theorem vertexIso_comp_lowExchangeHom (v v' : CircleVertex m f S Q a₀ b₀)
    (w : CircleVertex m f S' Q' a₀' b₀) :
    (vertexIso hX.isSided_fst hX.references_fst v v').hom ≫ lowExchangeHom hX v' w =
      lowExchangeHom hX v w := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact congrArg Iso.hom (vertexIso_trans hX.isSided_fst hX.references_fst v v' _)

/-- **The morphism of exchanges** commutes with the identifications of the second complexes. -/
theorem lowExchangeHom_comp_vertexIso (v : CircleVertex m f S Q a₀ b₀)
    (w w' : CircleVertex m f S' Q' a₀' b₀) :
    lowExchangeHom hX v w ≫ (vertexIso hX.isSided_snd hX.references_snd w w').hom =
      lowExchangeHom hX v w' := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_)))
  exact congrArg Iso.hom (vertexIso_trans hX.isSided_snd hX.references_snd _ w w')

/-- The morphism of exchanges for the pairs of an exchange. -/
theorem lowExchangeHom_eq_hom (t : LowTurnVertex S S' R) :
    lowExchangeHom hX (t.source hX) (t.target hX) = t.hom hX f := by
  let s : LowTurnVertex S S' R := (LowTurnVertex.nonempty hX).some
  have e := LowTurnVertex.corresponds (f := f) hX t s
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (t.hom hX f ≫ ·) ?_).trans (Category.comp_id _))))
  exact vertexIso_comp_vertexIso hX.isSided_snd hX.references_snd (t.target hX) (s.target hX)

variable {a a' b : CircleFamily E} {ha : IsDiagramFamily E a} {ha' : IsDiagramFamily E a'}
  {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a' b}
  {Z : MarkedSurface E.Surface}

/-- **The morphism of exchanges** is the class of the triangle maps of each exchange. -/
theorem lowExchangeHom_eq_lowTurnHom (h : R ![b, a, a'] ![0, 1, 2]) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha' hb hx' Z) {h₁ h₂ h₃ h₁' h₂' h₃'} :
    lowExchangeHom hX ⟨a, b, ha, hb, hx, h₁, h₂, h₃, Z, r⟩
      ⟨a', b, ha', hb, hx', h₁', h₂', h₃', Z, q⟩ = lowTurnHom (hX.isExchanged f h) r q :=
  lowExchangeHom_eq_hom hX ⟨b, a, a', hb, ha, ha', hx, hx', h, Z, r, q⟩

/-- **The morphism of exchanges** is the class of each triangle map of three of some families. -/
theorem lowExchangeHom_eq_homMk {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c)
    {i j l : Fin N} (h : R ![c l, c j, c i] ![0, 1, 2]) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {hi : IsDiagramFamily E (c i)} {hj : IsDiagramFamily E (c j)} {hl : IsDiagramFamily E (c l)}
    {hx : CurveFamily.Crosses (c j) (c l)} {hx' : CurveFamily.Crosses (c i) (c l)}
    {Δ : MultiAnalyticData hc.multi} {r : CirclePath S hj hl hx Z} {q : CirclePath S' hi hl hx' Z}
    {φ : _} (hr : (markedData (D := hc.multi.pair j l hjl) Z (Δ.pairData j l hjl)).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair i l hil) Z (Δ.pairData i l hil)).IsPath q.2.1)
    (hφ : IsLowTurnRule (M := hc.multi) hij m f (hc.gens S j l) (hc.gens S' i l) Z Δ r.2.1 q.2.1 φ)
    {h₁ h₂ h₃ h₁' h₂' h₃'} : ∃ hφ, lowExchangeHom hX ⟨c j, c l, hj, hl, hx, h₁, h₂, h₃, Z, r⟩
      ⟨c i, c l, hi, hl, hx', h₁', h₂', h₃', Z, q⟩ = VariableComplex.homMk
        (C := circleComplex m f r) (C' := circleComplex m f q) φ hφ := by
  obtain ⟨hφ, e⟩ := lowTurnHom_eq_homMk hc (hX.isExchanged f h) hij hjl hil hr hq hφ
  exact ⟨hφ, (lowExchangeHom_eq_lowTurnHom hX h r q).trans e⟩

end FurtherProofs.FloerNaturality
