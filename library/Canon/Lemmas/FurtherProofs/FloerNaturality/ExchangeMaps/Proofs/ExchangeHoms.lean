/-
The morphisms of exchanges between transitive systems of complexes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedSystem

/-!
# The morphisms of exchanges

Lower circles and upper circles of two handlebodies give two transitive systems of complexes.  When
there are enough families with exchanges from the first upper circles to the second ones, the
classes of the maps of all exchanges are one morphism between the two systems.

## Main definitions

* `FurtherProofs.FloerNaturality.IsExchangeClass`: classes of families with exchanges.
* `FurtherProofs.FloerNaturality.exchangeHom`: the morphism.

## Main results

* `FurtherProofs.FloerNaturality.vertexIso_comp_exchangeHom`: it is a map of transitive systems.
* `FurtherProofs.FloerNaturality.exchangeHom_eq_turnHom`,
  `FurtherProofs.FloerNaturality.exchangeHom_eq_homMk`: its values.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The identifications of two vertices in both orders. -/
theorem vertexIso_comp_vertexIso {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k}
    {f : Flavour} {S : TupleSystem E} {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) →
      Set (Fin N) → Set (Fin N) → Prop} {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q)
    (hR : HasReferences m Q a₀ b₀) (v v' : CircleVertex m f S Q a₀ b₀) :
    (vertexIso hQ hR v v').hom ≫ (vertexIso hQ hR v' v).hom = 𝟙 v.complex :=
  (vertexIso_comp hQ hR v v' v).trans (congrArg Iso.hom (vertexIso_self hQ hR v))

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin E.k) (f : Flavour)
  (S S' : TupleSystem E)
  (Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop)
  (a₀ b₀ b₀' : CircleFamily E) (R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop)

/-- A *class of exchanges* between the transitive system of `a₀` and `b₀` and that of `a₀` and
`b₀'`: the families `c` with `σ a = 0`, `σ a = 1` and `σ a = 2` are related to `a₀`, `b₀` and `b₀'`,
and they have exchanges.  Some of the families are again in the class, and one more family of each
kind joins two given sets of families. -/
structure IsExchangeClass : Prop where
  /-- There are families of all kinds. -/
  nonempty : ∃ c : Fin 3 → CircleFamily E, R c ![0, 1, 2]
  /-- The settings of the first pair. -/
  isSided_fst : IsSidedClass m S Q
  /-- The settings of the second pair. -/
  isSided_snd : IsSidedClass m S' Q'
  /-- The references of the first pair. -/
  references_fst : HasReferences m Q a₀ b₀
  /-- The references of the second pair. -/
  references_snd : HasReferences m Q' a₀ b₀'
  /-- The families have exchanges. -/
  isExchanged : ∀ {N} {c : Fin N → CircleFamily E} {σ}, R c σ → IsExchanged m f S S' c σ
  /-- The exchanges do not depend on the complex structure of the surface. -/
  transport_comp : ∀ {a b b' : CircleFamily E} (h : R ![a, b, b'] ![0, 1, 2])
    {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'}
    {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'} {Y Z : MarkedSurface E.Surface}
    {hk hS hord hS' hord'} (r : CirclePath S ha hb hx Y) (r' : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Y) (q' : CirclePath S' ha hb' hx' Z),
    (transport (D := withCircles ha hb hx) m f hk hS hord r r').hom ≫
      turnHom (isExchanged h) r' q' = turnHom (isExchanged h) r q ≫
        (transport (D := withCircles ha hb' hx') m f hk hS' hord' q q').hom
  /-- The lower circles and the first upper ones are a setting. -/
  fst : ∀ {N} {c : Fin N → CircleFamily E} {σ}, R c σ → Q .minus c (σ ⁻¹' {0}) (σ ⁻¹' {1})
  /-- The lower circles and the second upper ones are a setting. -/
  snd : ∀ {N} {c : Fin N → CircleFamily E} {σ}, R c σ → Q' .minus c (σ ⁻¹' {0}) (σ ⁻¹' {2})
  /-- The families are related to the given ones. -/
  related : ∀ {N} {c : Fin N → CircleFamily E} {σ}, R c σ → ∀ a,
    AreEquivalentFamilies (E.w m) ((![a₀, b₀, b₀'] : Fin 3 → CircleFamily E) (σ a)) (c a)
  /-- Some of the families. -/
  comp : ∀ {N n} {c : Fin N → CircleFamily E} {σ} {e : Fin n → Fin N}, R c σ → e.Injective →
    2 ≤ n → R (c ∘ e) (σ ∘ e)
  /-- One more family. -/
  exists_common : ∀ {N n} {c : Fin N → CircleFamily E} {σ} {c' : Fin n → CircleFamily E} {σ'},
    R c σ → R c' σ' → ∀ i, ∃ b, R (Fin.snoc c b : Fin (N + 1) → CircleFamily E)
      (Fin.snoc σ i : Fin (N + 1) → Fin 3) ∧ R (Fin.snoc c' b : Fin (n + 1) → CircleFamily E)
        (Fin.snoc σ' i : Fin (n + 1) → Fin 3)

variable {m f S S' Q Q' a₀ b₀ b₀' R} in
/-- Three of the families of a class of exchanges. -/
theorem IsExchangeClass.triple (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R) {N : ℕ}
    {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} (h : R c σ) {i j l : Fin N} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) : R ![c i, c j, c l] ![σ i, σ j, σ l] := by
  have := hX.comp h (injective_vec₃ hij hjl hil) (by norm_num)
  convert this using 1 <;> funext x <;> fin_cases x <;> rfl

variable {m f S S' Q Q' a₀ b₀ b₀' R} in
/-- One more family for two triples. -/
theorem IsExchangeClass.exists_common_triple (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R)
    {a b c a' b' c' : CircleFamily E} (h : R ![a, b, c] ![0, 1, 2])
    (h' : R ![a', b', c'] ![0, 1, 2]) (i : Fin 3) :
    ∃ x, R ![a, b, c, x] ![0, 1, 2, i] ∧ R ![a', b', c', x] ![0, 1, 2, i] := by
  obtain ⟨x, hx, hx'⟩ := hX.exists_common h h' i
  refine ⟨x, ?_, ?_⟩
  · convert hx using 1 <;> funext j <;> fin_cases j <;> rfl
  · convert hx' using 1 <;> funext j <;> fin_cases j <;> rfl

variable {m f S S' Q Q' a₀ b₀ b₀' R} in
/-- Three of the families of a class of exchanges as a setting of the first pair. -/
theorem IsExchangeClass.triple_fst (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R)
    {c : Fin 3 → CircleFamily E} {σ : Fin 3 → Fin 3} (h : R c σ) {T T' : Set (Fin 3)}
    (hT : ∀ a ∈ T, σ a = 0) (hT' : ∀ a ∈ T', σ a = 1) : Q f c T T' :=
  hX.isSided_fst.of_minus
    (hX.isSided_fst.comp (hX.fst h) Function.injective_id (by norm_num) hT hT')

variable {m f S S' Q Q' a₀ b₀ b₀' R} in
/-- Three of the families of a class of exchanges as a setting of the second pair. -/
theorem IsExchangeClass.triple_snd (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R)
    {c : Fin 3 → CircleFamily E} {σ : Fin 3 → Fin 3} (h : R c σ) {T T' : Set (Fin 3)}
    (hT : ∀ a ∈ T, σ a = 0) (hT' : ∀ a ∈ T', σ a = 2) : Q' f c T T' :=
  hX.isSided_snd.of_minus
    (hX.isSided_snd.comp (hX.snd h) Function.injective_id (by norm_num) hT hT')

/-- A lower family with upper ones of two handlebodies, with paths over one marked surface. -/
structure TurnVertex where
  /-- The lower circles. -/
  lower : CircleFamily E
  /-- The first upper circles. -/
  fst : CircleFamily E
  /-- The second upper circles. -/
  snd : CircleFamily E
  /-- The lower circles can serve in a diagram. -/
  isLower : IsDiagramFamily E lower
  /-- The first upper circles can serve in a diagram. -/
  isFst : IsDiagramFamily E fst
  /-- The second upper circles can serve in a diagram. -/
  isSnd : IsDiagramFamily E snd
  /-- The lower circles cross the first upper ones. -/
  crosses_fst : CurveFamily.Crosses lower fst
  /-- The lower circles cross the second upper ones. -/
  crosses_snd : CurveFamily.Crosses lower snd
  /-- The families are in the class. -/
  mem : R ![lower, fst, snd] ![0, 1, 2]
  /-- The marked surface. -/
  surface : MarkedSurface E.Surface
  /-- The path of the first pair. -/
  fstPath : CirclePath S isLower isFst crosses_fst surface
  /-- The path of the second pair. -/
  sndPath : CirclePath S' isLower isSnd crosses_snd surface

variable {m f S S' Q Q' a₀ b₀ b₀' R} (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R)

namespace TurnVertex

variable (t t' t'' : TurnVertex S S' R)

/-- The first pair. -/
def source : CircleVertex m f S Q a₀ b₀ where
  lower := t.lower
  upper := t.fst
  isLower := t.isLower
  isUpper := t.isFst
  crosses := t.crosses_fst
  related_lower := hX.related t.mem 0
  related_upper := hX.related t.mem 1
  isSetting := hX.isSided_fst.pair (hX.isSided_fst.of_minus (hX.fst t.mem)) (i := 0) (j := 1)
    (by decide) rfl rfl
  surface := t.surface
  path := t.fstPath

/-- The second pair. -/
def target : CircleVertex m f S' Q' a₀ b₀' where
  lower := t.lower
  upper := t.snd
  isLower := t.isLower
  isUpper := t.isSnd
  crosses := t.crosses_snd
  related_lower := hX.related t.mem 0
  related_upper := hX.related t.mem 2
  isSetting := hX.isSided_snd.pair (hX.isSided_snd.of_minus (hX.snd t.mem)) (i := 0) (j := 2)
    (by decide) rfl rfl
  surface := t.surface
  path := t.sndPath

/-- The class of the maps of the exchange. -/
def hom : (t.source hX).complex ⟶ (t.target hX).complex :=
  turnHom (hX.isExchanged t.mem) t.fstPath t.sndPath

/-- The maps of two exchanges correspond to each other. -/
def Corresponds : Prop :=
  (vertexIso hX.isSided_fst hX.references_fst (t.source hX) (t'.source hX)).hom ≫ t'.hom hX =
    t.hom hX ≫ (vertexIso hX.isSided_snd hX.references_snd (t.target hX) (t'.target hX)).hom

variable {hX t t' t''}

/-- Exchanges that correspond to a third one. -/
theorem Corresponds.trans (h : t.Corresponds hX t') (h' : t'.Corresponds hX t'') :
    t.Corresponds hX t'' := by
  have e := congrArg Iso.hom (vertexIso_trans hX.isSided_fst hX.references_fst
    (t.source hX) (t'.source hX) (t''.source hX))
  have e' := congrArg Iso.hom (vertexIso_trans hX.isSided_snd hX.references_snd
    (t.target hX) (t'.target hX) (t''.target hX))
  rw [Corresponds, ← e, ← e', Iso.trans_hom, Iso.trans_hom, Category.assoc, h', ← Category.assoc, h,
    Category.assoc]

/-- Exchanges correspond to each other in both orders. -/
theorem Corresponds.symm (h : t.Corresponds hX t') : t'.Corresponds hX t := by
  have e := vertexIso_comp_vertexIso hX.isSided_fst hX.references_fst (t'.source hX)
    (t.source hX)
  have e' := vertexIso_comp_vertexIso hX.isSided_snd hX.references_snd (t.target hX)
    (t'.target hX)
  rw [Corresponds, ← Category.comp_id (t.hom hX), ← e', ← Category.assoc (t.hom hX), ← h,
    Category.assoc, ← Category.assoc, e, Category.id_comp]

/-- Another first upper family. -/
theorem exists_corresponds_fst {x : CircleFamily E}
    (h : R ![t.lower, t.fst, t.snd, x] ![0, 1, 2, 1]) : ∃ t₁ : TurnVertex S S' R,
      t.Corresponds hX t₁ ∧ t₁.lower = t.lower ∧ t₁.fst = x ∧ t₁.snd = t.snd := by
  have hc := (hX.isExchanged h).choose
  have hx : IsDiagramFamily E x := hc.isDiagramFamily 3
  have hcr : CurveFamily.Crosses t.lower x := hc.crosses 0 3 (by decide)
  obtain ⟨q⟩ : Nonempty (CirclePath S t.isLower hx hcr t.surface) := nonempty_pathDatum _ _
  have h₁ : R ![t.lower, x, t.snd] ![0, 1, 2] :=
    hX.triple h (i := 0) (j := 3) (l := 2) (by decide) (by decide) (by decide)
  have h₂ : Q f ![t.lower, t.fst, x] {0} {1, 2} := hX.triple_fst (hX.triple h (i := 0) (j := 1)
    (l := 3) (by decide) (by decide) (by decide)) (by simp) (by simp)
  refine ⟨⟨t.lower, x, t.snd, t.isLower, hx, t.isSnd, hcr, t.crosses_snd, h₁, t.surface, q,
    t.sndPath⟩, ?_, rfl, rfl, rfl⟩
  have e := (isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).upper (t.source hX)
    (hc₀ := hX.related h₁ 1) (hs := hX.isSided_fst.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) q (hX.isSided_fst.isSided h₂) h₂
  exact (congrArg (· ≫ _) e).trans ((upperHom_comp_turnHom (hX.isExchanged h) _ _ _ _ _ _).trans
    ((Category.comp_id _).symm.trans (congrArg (fun i : _ ≅ _ => t.hom hX ≫ i.hom)
      (vertexIso_self hX.isSided_snd hX.references_snd (t.target hX)).symm)))

/-- Another second upper family. -/
theorem exists_corresponds_snd {x : CircleFamily E}
    (h : R ![t.lower, t.fst, t.snd, x] ![0, 1, 2, 2]) : ∃ t₁ : TurnVertex S S' R,
      t.Corresponds hX t₁ ∧ t₁.lower = t.lower ∧ t₁.fst = t.fst ∧ t₁.snd = x := by
  have hc := (hX.isExchanged h).choose
  have hx : IsDiagramFamily E x := hc.isDiagramFamily 3
  have hcr : CurveFamily.Crosses t.lower x := hc.crosses 0 3 (by decide)
  obtain ⟨q⟩ : Nonempty (CirclePath S' t.isLower hx hcr t.surface) := nonempty_pathDatum _ _
  have h₁ : R ![t.lower, t.fst, x] ![0, 1, 2] :=
    hX.triple h (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide)
  have h₂ : Q' f ![t.lower, t.snd, x] {0} {1, 2} := hX.triple_snd (hX.triple h (i := 0) (j := 2)
    (l := 3) (by decide) (by decide) (by decide)) (by simp) (by simp)
  refine ⟨⟨t.lower, t.fst, x, t.isLower, t.isFst, hx, t.crosses_fst, hcr, h₁, t.surface, t.fstPath,
    q⟩, ?_, rfl, rfl, rfl⟩
  have e := (isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).upper (t.target hX)
    (hc₀ := hX.related h₁ 2) (hs := hX.isSided_snd.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) q (hX.isSided_snd.isSided h₂) h₂
  exact (congrArg (fun i : _ ≅ _ => i.hom ≫ _)
    (vertexIso_self hX.isSided_fst hX.references_fst (t.source hX))).trans
    ((Category.id_comp _).trans ((turnHom_comp_upperHom (hX.isExchanged h) _ _ _ _ _ _).symm.trans
      (congrArg (t.hom hX ≫ ·) e.symm)))

/-- Another lower family. -/
theorem exists_corresponds_lower {x : CircleFamily E}
    (h : R ![t.lower, t.fst, t.snd, x] ![0, 1, 2, 0]) : ∃ t₁ : TurnVertex S S' R,
      t.Corresponds hX t₁ ∧ t₁.lower = x ∧ t₁.fst = t.fst ∧ t₁.snd = t.snd := by
  have hc := (hX.isExchanged h).choose
  have hx : IsDiagramFamily E x := hc.isDiagramFamily 3
  have hcr : CurveFamily.Crosses x t.fst := hc.crosses 3 1 (by decide)
  have hcr' : CurveFamily.Crosses x t.snd := hc.crosses 3 2 (by decide)
  obtain ⟨r⟩ : Nonempty (CirclePath S hx t.isFst hcr t.surface) := nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S' hx t.isSnd hcr' t.surface) := nonempty_pathDatum _ _
  have h₁ : R ![x, t.fst, t.snd] ![0, 1, 2] :=
    hX.triple h (i := 3) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  have h₂ : Q f ![x, t.lower, t.fst] {0, 1} {2} := hX.triple_fst (hX.triple h (i := 3) (j := 0)
    (l := 1) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h₃ : Q' f ![x, t.lower, t.snd] {0, 1} {2} := hX.triple_snd (hX.triple h (i := 3) (j := 0)
    (l := 2) (by decide) (by decide) (by decide)) (by simp) (by simp)
  refine ⟨⟨x, t.fst, t.snd, hx, t.isFst, t.isSnd, hcr, hcr', h₁, t.surface, r, q⟩, ?_, rfl, rfl,
    rfl⟩
  have e := (isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).lower (t.source hX)
    (hc₀ := hX.related h₁ 0) (hs := hX.isSided_fst.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) r (hX.isSided_fst.isSided h₂) h₂
  have e' := (isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).lower (t.target hX)
    (hc₀ := hX.related h₁ 0) (hs := hX.isSided_snd.pair h₃ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) q (hX.isSided_snd.isSided h₃) h₃
  exact (congrArg (· ≫ _) e).trans ((lowerHom_comp_turnHom (hX.isExchanged h) _ _ _ _ _ _ _
    _).trans (congrArg (t.hom hX ≫ ·) e'.symm))

/-- The same families over any two marked surfaces. -/
theorem corresponds_of_eq (h₁ : t'.lower = t.lower) (h₂ : t'.fst = t.fst) (h₃ : t'.snd = t.snd) :
    t.Corresponds hX t' := by
  obtain ⟨a, b, b', ha, hb, hb', hx, hx', h, Z, r, q⟩ := t
  obtain ⟨_, _, _, _, _, _, _, _, _, Y, r', q'⟩ := t'
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  have hs := hX.isSided_fst.pair (hX.fst h) (i := 0) (j := 1) (by decide) rfl rfl
  have hs' := hX.isSided_snd.pair (hX.snd h) (i := 0) (j := 2) (by decide) rfl rfl
  have H := (hX.isSided_fst.isSided hs).isStrong (i := 0) (j := 1) (ha := ha) (hb := hb) (hx := hx)
    (by simp) (by simp)
  have H' := (hX.isSided_snd.isSided hs').isStrong (i := 0) (j := 1) (ha := ha) (hb := hb')
    (hx := hx') (by simp) (by simp)
  have hk := (hX.isSided_fst.isSided hs).choose_spec.one
  have e := (isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).transport
    (source hX ⟨_, _, _, ha, hb, hb', hx, hx', h, Z, r, q⟩) r' (hk := hk) (hS := H.1)
    (hord := H.2) hs
  have e' := (isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).transport
    (target hX ⟨_, _, _, ha, hb, hb', hx, hx', h, Z, r, q⟩) q' (hk := hk) (hS := H'.1)
    (hord := H'.2) hs'
  exact (congrArg (· ≫ _) e).trans ((hX.transport_comp h r r' q q').trans
    (congrArg (_ ≫ ·) e'.symm))

variable (hX t t') in
/-- **The maps of any two exchanges correspond to each other.** -/
theorem corresponds : t.Corresponds hX t' := by
  -- common first upper circles
  obtain ⟨x, h, h'⟩ := hX.exists_common_triple t.mem t'.mem 1
  obtain ⟨s, e, -, hx, -⟩ := t.exists_corresponds_fst (hX := hX) h
  obtain ⟨s', e', -, hx', -⟩ := t'.exists_corresponds_fst (hX := hX) h'
  -- common second upper circles
  obtain ⟨y, h, h'⟩ := hX.exists_common_triple s.mem s'.mem 2
  obtain ⟨s₁, e₁, -, hx₁, hy⟩ := s.exists_corresponds_snd (hX := hX) h
  obtain ⟨s₁', e₁', -, hx₁', hy'⟩ := s'.exists_corresponds_snd (hX := hX) h'
  -- common lower circles
  obtain ⟨z, h, h'⟩ := hX.exists_common_triple s₁.mem s₁'.mem 0
  obtain ⟨s₂, e₂, hz, hx₂, hy₂⟩ := s₁.exists_corresponds_lower (hX := hX) h
  obtain ⟨s₂', e₂', hz', hx₂', hy₂'⟩ := s₁'.exists_corresponds_lower (hX := hX) h'
  exact (e.trans (e₁.trans e₂)).trans ((corresponds_of_eq (hz'.trans hz.symm) (by
    rw [hx₂', hx₁', hx', hx₂, hx₁, hx]) (by rw [hy₂', hy', hy₂, hy])).trans
      (e'.trans (e₁'.trans e₂')).symm)

/-- There are exchanges. -/
theorem nonempty (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R) :
    Nonempty (TurnVertex S S' R) := by
  obtain ⟨c, h⟩ := hX.nonempty
  have hc := (hX.isExchanged h).choose
  have Z : MarkedSurface E.Surface := MarkedSurface.refl E.Surface
  obtain ⟨r⟩ : Nonempty (CirclePath S (hc.isDiagramFamily 0) (hc.isDiagramFamily 1)
    (hc.crosses 0 1 (by decide)) Z) := nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S' (hc.isDiagramFamily 0) (hc.isDiagramFamily 2)
    (hc.crosses 0 2 (by decide)) Z) := nonempty_pathDatum _ _
  exact ⟨⟨_, _, _, hc.isDiagramFamily 0, hc.isDiagramFamily 1, hc.isDiagramFamily 2,
    hc.crosses 0 1 (by decide), hc.crosses 0 2 (by decide),
    hX.triple h (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide), Z, r, q⟩⟩

end TurnVertex

/-- **The morphism of exchanges** between the complexes of the two transitive systems. -/
def exchangeHom (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f S' Q' a₀ b₀') :
    v.complex ⟶ w.complex :=
  have t : TurnVertex S S' R := (TurnVertex.nonempty hX).some
  (vertexIso hX.isSided_fst hX.references_fst v (t.source hX)).hom ≫ t.hom hX ≫
    (vertexIso hX.isSided_snd hX.references_snd (t.target hX) w).hom

/-- **The morphism of exchanges** commutes with the identifications of the first complexes. -/
theorem vertexIso_comp_exchangeHom (v v' : CircleVertex m f S Q a₀ b₀)
    (w : CircleVertex m f S' Q' a₀ b₀') :
    (vertexIso hX.isSided_fst hX.references_fst v v').hom ≫ exchangeHom hX v' w =
      exchangeHom hX v w := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact congrArg Iso.hom (vertexIso_trans hX.isSided_fst hX.references_fst v v' _)

/-- **The morphism of exchanges** commutes with the identifications of the second complexes. -/
theorem exchangeHom_comp_vertexIso (v : CircleVertex m f S Q a₀ b₀)
    (w w' : CircleVertex m f S' Q' a₀ b₀') :
    exchangeHom hX v w ≫ (vertexIso hX.isSided_snd hX.references_snd w w').hom =
      exchangeHom hX v w' := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_)))
  exact congrArg Iso.hom (vertexIso_trans hX.isSided_snd hX.references_snd _ w w')

/-- The morphism of exchanges for the pairs of an exchange. -/
theorem exchangeHom_eq_hom (t : TurnVertex S S' R) :
    exchangeHom hX (t.source hX) (t.target hX) = t.hom hX := by
  let s : TurnVertex S S' R := (TurnVertex.nonempty hX).some
  have e := TurnVertex.corresponds hX t s
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (t.hom hX ≫ ·) ?_).trans (Category.comp_id _))))
  exact vertexIso_comp_vertexIso hX.isSided_snd hX.references_snd (t.target hX) (s.target hX)

variable {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
  {Z : MarkedSurface E.Surface}

/-- **The morphism of exchanges** is the class of the triangle maps of each exchange. -/
theorem exchangeHom_eq_turnHom (h : R ![a, b, b'] ![0, 1, 2]) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Z) {h₁ h₂ h₃ h₁' h₂' h₃'} :
    exchangeHom hX ⟨a, b, ha, hb, hx, h₁, h₂, h₃, Z, r⟩ ⟨a, b', ha, hb', hx', h₁', h₂', h₃', Z, q⟩ =
      turnHom (hX.isExchanged h) r q :=
  exchangeHom_eq_hom hX ⟨a, b, b', ha, hb, hb', hx, hx', h, Z, r, q⟩

/-- **The morphism of exchanges** is the class of each triangle map of three of some families. -/
theorem exchangeHom_eq_homMk {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c)
    {i j l : Fin N} (h : R ![c i, c j, c l] ![0, 1, 2]) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {hi : IsDiagramFamily E (c i)} {hj : IsDiagramFamily E (c j)} {hl : IsDiagramFamily E (c l)}
    {hx : CurveFamily.Crosses (c i) (c j)} {hx' : CurveFamily.Crosses (c i) (c l)}
    {Δ : MultiAnalyticData hc.multi} {r : CirclePath S hi hj hx Z} {q : CirclePath S' hi hl hx' Z}
    {φ : _} (hr : (markedData (D := hc.multi.pair i j hij) Z (Δ.pairData i j hij)).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair i l hil) Z (Δ.pairData i l hil)).IsPath q.2.1)
    (hφ : IsTurnRule (M := hc.multi) hjl m f (hc.gens S i j) (hc.gens S' i l) Z Δ r.2.1 q.2.1 φ)
    {h₁ h₂ h₃ h₁' h₂' h₃'} : ∃ hφ, exchangeHom hX ⟨c i, c j, hi, hj, hx, h₁, h₂, h₃, Z, r⟩
      ⟨c i, c l, hi, hl, hx', h₁', h₂', h₃', Z, q⟩ = VariableComplex.homMk
        (C := circleComplex m f r) (C' := circleComplex m f q) φ hφ := by
  obtain ⟨hφ, e⟩ := turnHom_eq_homMk hc (hX.isExchanged h) hij hjl hil hr hq hφ
  exact ⟨hφ, (exchangeHom_eq_turnHom hX h r q).trans e⟩

end FurtherProofs.FloerNaturality
