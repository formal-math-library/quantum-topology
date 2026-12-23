/-
A ribbon diagram is completed by ribbons of trivial colour.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.Recoloured
import Canon.Lemmas.FurtherNotions.KirbyValue.ErasedRibbons
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# Adding ribbons of trivial colour

If some ribbons of a ribbon diagram are left out, and the rest is a ribbon diagram with any colours
of the coupons, then these are also colours for the whole diagram, in which the other ribbons have
the trivial colour.

## Main results

* `FurtherNotions.KirbyRoute.exists_recoloured_of_part`: the ribbons that are left out get the trivial
  colour.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyValue (HasPrimeUnit tensorList_cons_eq erasedFigure)

universe v u

noncomputable section

namespace FurtherNotions.KirbyRoute

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

open Classical in
/-- A row in which all objects are `X` or the unit. -/
theorem tensorList_map_eq_replicate [IsStrict V] {ι : Type*} {f : ι → V} {X : V} {P : ι → Prop}
    (h : ∀ b, f b = if P b then 𝟙_ V else X) (l : List ι) :
    tensorList (l.map f) = tensorList (List.replicate (l.countP (¬P ·)) X) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, tensorList_cons_eq, ih, h]
    by_cases hb : P b
    · rw [if_pos hb, List.countP_cons_of_neg (by simpa using hb)]
      exact (IsStrict.exists_leftUnitor_eq _).1
    · rw [if_neg hb, List.countP_cons_of_pos (by simpa using hb), List.replicate_succ,
        tensorList_cons_eq]

variable [RightRigidCategory V] {A B : Boundary V} {D E : Diagram A B} {X : V}
  {Z : Set (ℝ × ℝ × ℝ)}

/-- The points of the set `S` on a base of the square `κ`. -/
def basePoints (S : Set (ℝ × ℝ × ℝ)) (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (top : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p ∈ S | ∃ x ∈ Ioo (0 : ℝ) 1, p = κ (x, level top)}

open Classical in
/-- The object at a base of a coupon when all ribbons have the colour `X`, apart from those at the
points in `Z`, which have the trivial colour. -/
theorem baseColour_eq_replicate [IsStrict V] {x : Fin D.graph.ribbons → V}
    {d : Fin D.graph.coupons} {top : Bool} (h : ∀ b, D.graph.legColour x (!top) b =
      if D.strand b.1 (level b.2) ∈ Z then 𝟙_ V else X) : D.graph.baseColour x d top =
        tensorList (List.replicate
          (basePoints (Prod.fst '' D.figure.1 \ Z) (D.plaque d) top).ncard X) := by
  have h1 : basePoints (Prod.fst '' D.figure.1 \ Z) (D.plaque d) top =
      (fun b => D.strand b.1 (level b.2)) ''
        {b | b ∈ D.graph.legs d top ∧ D.strand b.1 (level b.2) ∉ Z} := by
    ext p
    constructor
    · rintro ⟨⟨⟨_, ⟨r, σ, hσ, a, -, b, -, c, rfl⟩, rfl⟩, hp⟩, x, hx, h⟩
      obtain ⟨e, top', h1, rfl, h2⟩ := D.strand_plaque r d σ _ hσ
        (Diagram.mem_unitSquare_level hx top) h
      obtain rfl := Diagram.level_inj h2
      exact ⟨(r, e), ⟨h1, hp⟩, rfl⟩
    · rintro ⟨⟨r, e⟩, ⟨h1, h2⟩, rfl⟩
      obtain ⟨x, hx, h, -⟩ := D.exists_isLegAt h1
      exact ⟨⟨⟨_, ⟨r, level e, Diagram.level_mem e, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, h2⟩,
        x, hx, h⟩
  rw [baseColour, tensorList_map_eq_replicate h, h1, InjOn.ncard_image,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      ((D.graph.legs_nodup d top).filter _), ← ncard_coe_finset]
  · congr 3
    ext b
    simp
  · rintro ⟨r, e⟩ ⟨hb, -⟩ ⟨r', e'⟩ - h
    obtain ⟨rfl, h1 | ⟨h1, -⟩⟩ := D.strand_injective r r' _ _ (Diagram.level_mem e)
      (Diagram.level_mem e') h
    · exact Prod.ext rfl (Diagram.level_inj h1)
    · exact absurd hb (D.graph.annular_not_leg r e d top h1)

open Classical in
/-- **Ribbons of trivial colour are added.**  The diagram `E` consists of the coupons of `D` and of
its ribbons that do not lie in `Z`.  The diagram `D` gets the colours of `E`, and its other ribbons
the trivial colour. -/
theorem exists_recoloured_of_part [IsStrict V] [HasPrimeUnit V] (hX : Xᘁ = X)
    (hZ : ∀ r, D.strand r '' Icc 0 1 ⊆ Z ∨ Disjoint (D.strand r '' Icc 0 1) Z)
    (hD : ∀ r, D.colouring.ribbon r = X) (h₁ : E.figure.1 = {z ∈ D.figure.1 | z.1 ∉ Z})
    (h₂ : Prod.fst '' E.figure.2 = Prod.fst '' D.figure.2) :
    ∃ (κ : D.graph.Colouring V) (h : ∀ b, D.graph.IsFree b →
      κ.ribbon b.1 = D.colouring.ribbon b.1),
      (∀ r, κ.ribbon r = if D.strand r '' Icc 0 1 ⊆ Z then 𝟙_ V else X) ∧
      (recoloured D κ h).figure.2 = E.figure.2 ∧
      erasedFigure (recoloured D κ h).figure = erasedFigure E.figure := by
  have hZ' : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, D.strand r '' Icc 0 1 ⊆ Z ↔ D.strand r σ ∈ Z :=
    fun r σ hσ => ⟨fun h => h ⟨σ, hσ, rfl⟩, fun h => (hZ r).resolve_right fun h' =>
      disjoint_left.1 h' ⟨σ, hσ, rfl⟩ h⟩
  have hE : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, E.strand r σ ∉ Z ∧ E.colouring.ribbon r = X := by
    intro r σ hσ
    obtain ⟨⟨r', σ', -, a, -, b, -, c, h⟩, h'⟩ :=
      h₁.le ⟨r, σ, hσ, 1, one_pos, 1, one_pos, 0, rfl⟩
    exact ⟨h', (congrArg (fun z => z.2.2.2) h).trans (hD r')⟩
  have hpl : ∀ d, ∃ d', ∀ q ∈ unitSquare, E.plaque d' q = D.plaque d q := by
    intro d
    obtain ⟨_, ⟨d', rfl⟩, h⟩ := h₂.ge ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨d', fun q hq => congrFun h ⟨q, hq⟩⟩
  choose m hm using hpl
  let col : Fin D.graph.ribbons → V := fun r => if D.strand r '' Icc 0 1 ⊆ Z then 𝟙_ V else X
  have hfig : Prod.fst '' D.figure.1 \ Z = Prod.fst '' E.figure.1 \ Z := by
    rw [h₁]
    ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hp⟩
      exact ⟨⟨z, ⟨hz, hp⟩, rfl⟩, hp⟩
    · rintro ⟨⟨z, hz, rfl⟩, hp⟩
      exact ⟨⟨z, hz.1, rfl⟩, hp⟩
  have hbase : ∀ d top, D.graph.baseColour col d top =
      E.graph.baseColour E.colouring.ribbon (m d) top := by
    intro d top
    rw [baseColour_eq_replicate (X := X) (Z := Z), baseColour_eq_replicate (X := X) (Z := Z), hfig]
    · refine congrArg (fun S : Set (ℝ × ℝ × ℝ) => tensorList (List.replicate S.ncard X))
        (sep_ext_iff.2 fun p _ => exists_congr fun x => and_congr_right fun hx => ?_)
      rw [hm d _ (Diagram.mem_unitSquare_level hx top)]
    · intro b
      have h := hE b.1 _ (Diagram.level_mem b.2)
      rw [if_neg h.1, legColour, h.2, hX, ite_self]
    · intro b
      have h : col b.1 = if D.strand b.1 (level b.2) ∈ Z then 𝟙_ V else X :=
        if_congr (hZ' b.1 _ (Diagram.level_mem b.2)) rfl rfl
      have h' : (col b.1)ᘁ = col b.1 := by
        by_cases hb : D.strand b.1 (level b.2) ∈ Z
        · rw [if_pos hb] at h
          rw [HasPrimeUnit.dual_eq_unit_iff.2 h, h]
        · rw [h.trans (if_neg hb), hX]
      rw [legColour, h', ite_self, h]
  have hfree : ∀ b, D.graph.IsFree b → col b.1 = D.colouring.ribbon b.1 := by
    intro b hb
    obtain ⟨top, a, ha, -, -, h, -⟩ := D.free_end b hb
    obtain ⟨b', -, h'⟩ := E.boundary_covered top a ha
    rw [hD]
    refine if_neg fun h3 => (hE b'.1 _ (Diagram.level_mem b'.2)).1 ?_
    rw [h', ← h]
    exact (hZ' b.1 _ (Diagram.level_mem b.2)).1 h3
  let κ : D.graph.Colouring V := ⟨col, fun d => eqToHom (hbase d false) ≫
    E.colouring.coupon (m d) ≫ eqToHom (hbase d true).symm⟩
  have hκ : (recoloured D κ hfree).figure.2 = E.figure.2 := by
    have h : ∀ d, (unitSquare.domRestrict (D.plaque d), Arrow.mk (κ.coupon d)) =
        (unitSquare.domRestrict (E.plaque (m d)), Arrow.mk (E.colouring.coupon (m d))) :=
      fun d => Prod.ext (funext fun q => (hm d q q.2).symm) (arrow_mk_eqToHom_comp _ _ _)
    ext w
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨m d, (h d).symm⟩
    · rintro ⟨d', rfl⟩
      obtain ⟨_, ⟨d, rfl⟩, h'⟩ := h₂.le ⟨_, ⟨d', rfl⟩, rfl⟩
      have hq : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
      obtain rfl : m d = d' :=
        (E.plaque_injective _ _ _ _ hq hq ((hm d _ hq).trans (congrFun h' ⟨_, hq⟩))).1
      exact ⟨d, h d⟩
  refine ⟨κ, hfree, fun r => rfl, hκ, Prod.ext ?_ ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨r, σ, hσ, a, ha, b, hb, c, rfl⟩, h⟩
      have hr : ¬ D.strand r '' Icc 0 1 ⊆ Z := fun h' => h (if_pos h')
      exact ⟨h₁.ge ⟨⟨r, σ, hσ, a, ha, b, hb, c, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        ((if_neg hr).trans (hD r).symm)))⟩, mt (hZ' r σ hσ).2 hr⟩, h⟩
    · rintro ⟨hz, h⟩
      obtain ⟨⟨r, σ, hσ, a, ha, b, hb, c, rfl⟩, hr⟩ := h₁.le hz
      exact ⟨⟨r, σ, hσ, a, ha, b, hb, c, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        ((hD r).trans (if_neg (mt (hZ' r σ hσ).1 hr)).symm)))⟩, h⟩
  · exact congrArg (fun S : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V) =>
      {w ∈ S | w.2 ≠ Arrow.mk (𝟙 (𝟙_ V))}) hκ

end FurtherNotions.KirbyRoute

end
