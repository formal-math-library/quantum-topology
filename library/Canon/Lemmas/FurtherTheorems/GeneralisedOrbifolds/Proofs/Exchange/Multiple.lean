/-
Coloured systems whose maps are proportional, and copies of a dissected ball in given systems.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Dissection
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Value

/-!
# Coloured systems with proportional maps

One coloured system can have the maps of another times a scalar.  Such relations compose.  They come
from dissected balls: if a system contains a copy of the first side of a ball, there is one with a
copy of the second side in its place, and the maps are in the ratio of the drawings.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsMultiple`: the maps of one system are multiples of those of
  another.
* `FurtherTheorems.GeneralisedOrbifolds.Dissection.comap`: a ball with other systems.
* `FurtherTheorems.GeneralisedOrbifolds.Dissection.IsCopy`: a copy of one side of a ball in a system.
* `FurtherTheorems.GeneralisedOrbifolds.Dissection.Copies.pair`: the copies in two given systems.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsMultiple.trans`: the relations compose.
* `FurtherTheorems.GeneralisedOrbifolds.Dissection.IsCopy.exists_isCopy`: the second side in the place
  of the first.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT FieldTheoryResults.Orbifold
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-! ### Multiples -/

section Multiple

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T T' T'' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- The maps of the coloured system `d'` are `r` times those of `d`, and the two have smooth ends
together. -/
def IsMultiple (Z : RTTheory k θ D₀) (r : k) (d : T.DualData C) (d' : T'.DualData C) : Prop :=
  (HasSmoothEnds d' ↔ HasSmoothEnds d) ∧ (HasSmoothEnds d → ∀ n, ∃ a : Z.obj S ⟶ Z.obj S',
    d.IsGraphMap Z.map n a ∧ d'.IsGraphMap Z.map n (r • a))

variable {Z : RTTheory k θ D₀} {r r' : k} {d : T.DualData C} {d' : T'.DualData C}
  {d'' : T''.DualData C}

/-- Multiples of multiples. -/
theorem IsMultiple.trans (h : IsMultiple Z r d d') (h' : IsMultiple Z r' d' d'') :
    IsMultiple Z (r' * r) d d'' := by
  refine ⟨h'.1.trans h.1, fun hd n => ?_⟩
  obtain ⟨a, ha, ha'⟩ := h.2 hd n
  obtain ⟨b, hb, hb'⟩ := h'.2 (h.1.2 hd) n
  rw [hb.eq Z.isGraphTQFT.1 ha', smul_smul] at hb'
  exact ⟨a, ha, hb'⟩

/-- Equal maps, read backwards. -/
theorem IsMultiple.symm (h : IsMultiple Z 1 d d') : IsMultiple Z 1 d' d := by
  refine ⟨h.1.symm, fun hd n => ?_⟩
  obtain ⟨a, ha, ha'⟩ := h.2 (h.1.1 hd) n
  rw [one_smul] at ha'
  exact ⟨a, ha', by rwa [one_smul]⟩

end Multiple

/-! ### Balls with other systems -/

namespace Dissection

variable {ι ι' : Type} {n m : ℕ} {W : Type} [TopologicalSpace W] {R : Set W}

/-- **A dissected ball with the systems numbered by `f`**, which may repeat them. -/
def comap (B : Dissection ι n) (f : ι' → ι) : Dissection ι' n where
  space := B.space
  isCompact_space := B.isCompact_space
  system i := B.system (f i)
  outer i := B.outer (f i)
  outer_injective i := B.outer_injective (f i)
  mate_eq_none_iff i := B.mate_eq_none_iff (f i)
  cell_outer i i' := B.cell_outer (f i) (f i')
  germ_outer i i' := B.germ_outer (f i) (f i')
  outgoing_outer i i' := B.outgoing_outer (f i) (f i')
  isInnerRegular i := B.isInnerRegular (f i)

/-- The copies of such a ball. -/
def Copies.comap {B : Dissection ι n} (P : B.Copies W R m) (f : ι' → ι) :
    (B.comap f).Copies W R m where
  system i := P.system (f i)
  embed := P.embed
  embed_injective := P.embed_injective
  embed_notMem := P.embed_notMem
  inner i := P.inner (f i)
  outside i := P.outside (f i)
  range_outside i := P.range_outside (f i)
  cell_inner i := P.cell_inner (f i)
  cell_outside i i' := P.cell_outside (f i) (f i')
  cell_ne x hx i := P.cell_ne x hx (f i)
  positive_inner i := P.positive_inner (f i)
  positive_outside i i' := P.positive_outside (f i) (f i')

/-! ### Copies in given systems -/

/-- **A copy of the side `i` of a dissected ball** in the system `T`. -/
structure IsCopy (B : Dissection ι n) (i : ι) (T : TetraSystem W R) (embed : C(B.space, W))
    (inner : Fin (B.system i).card ↪ Fin T.card) (outside : Fin m ↪ Fin T.card) : Prop where
  embed_injective : ∀ x y : B.space, (x : ℝ × ℝ × ℝ) ∈ interior B.space → embed x = embed y → x = y
  embed_notMem : ∀ x : B.space, (x : ℝ × ℝ × ℝ) ∈ interior B.space → embed x ∉ R
  range_outside : range outside = (range inner)ᶜ
  cell_inner : ∀ t y, T.cell (inner t) y = embed ((B.system i).cell t y)
  cell_ne : ∀ x : B.space, (x : ℝ × ℝ × ℝ) ∈ interior B.space →
    ∀ o y, T.cell (outside o) y ≠ embed x
  positive_inner : ∀ t, T.positive (inner t) = (B.system i).positive t

/-- **Copies of the two sides of a dissected ball in two given systems.** -/
abbrev Copies.pair {B : Dissection Bool n} {T T' : TetraSystem W R} {embed : C(B.space, W)}
    {inner : Fin (B.system false).card ↪ Fin T.card} {outside : Fin m ↪ Fin T.card}
    {inner' : Fin (B.system true).card ↪ Fin T'.card} {outside' : Fin m ↪ Fin T'.card}
    (h : B.IsCopy false T embed inner outside) (h' : B.IsCopy true T' embed inner' outside')
    (hcell : ∀ o, T'.cell (outside' o) = T.cell (outside o))
    (hpos : ∀ o, T'.positive (outside' o) = T.positive (outside o)) : B.Copies W R m where
  system := fun | false => T | true => T'
  embed := embed
  embed_injective := h.embed_injective
  embed_notMem := h.embed_notMem
  inner := fun | false => inner | true => inner'
  outside := fun | false => outside | true => outside'
  range_outside := fun | false => h.range_outside | true => h'.range_outside
  cell_inner := fun | false => h.cell_inner | true => h'.cell_inner
  cell_outside := by
    rintro (_ | _) (_ | _) x <;> first | rfl | exact (hcell x).symm | exact hcell x
  cell_ne x hx := fun | false => h.cell_ne x hx | true => h'.cell_ne x hx
  positive_inner := fun | false => h.positive_inner | true => h'.positive_inner
  positive_outside := by
    rintro (_ | _) (_ | _) x <;> first | rfl | exact (hpos x).symm | exact hpos x

/-- **The second side of a ball in the place of the first.** -/
theorem IsCopy.exists_isCopy [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 3) W} {B : Dissection Bool n} [ContractibleSpace B.space]
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (D : B.Picture C)
    {T : TetraSystem W R} {embed : C(B.space, W)} {inner : Fin (B.system false).card ↪ Fin T.card}
    {outside : Fin m ↪ Fin T.card} (h : B.IsCopy false T embed inner outside)
    (hT : T.IsOriented o) :
    ∃ (T' : TetraSystem W R) (inner' : Fin (B.system true).card ↪ Fin T'.card)
      (outside' : Fin m ↪ Fin T'.card), B.IsCopy true T' embed inner' outside' ∧
      (∀ o, T'.cell (outside' o) = T.cell (outside o)) ∧
      (∀ o, T'.positive (outside' o) = T.positive (outside o)) ∧ T'.IsOriented o := by
  obtain ⟨T', inner', outside', hr, hci, hpi, hco, hpo⟩ := D.ball.exists_replace T embed false true
    inner outside h.range_outside h.cell_inner h.positive_inner h.embed_injective h.cell_ne
    h.embed_notMem
  exact ⟨T', inner', outside', ⟨h.embed_injective, h.embed_notMem, hr, hci,
    fun x hx o y => hco o ▸ h.cell_ne x hx o y, hpi⟩, hco, hpo,
    D.ball.isOriented_of_replace hT embed h.range_outside hr h.cell_inner hci h.positive_inner hpi
      hco hpo⟩

/-- **The maps of two systems with the two sides of a ball**, for a ratio to one. -/
theorem Copies.IsColoured.isMultiple {k : Type v} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
    {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface} (Z : RTTheory k θ D₀)
    (hθ : TensorCat.IsModular k θ) (hD : D₀ ^ 2 = TensorCat.premodularDim k θ)
    {B : Dissection Bool n} {P : B.Copies V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m}
    {D : B.Picture C} {d : ∀ i, (P.system i).DualData C} (h : P.IsColoured D d)
    (hor : ∀ i, (P.system i).IsOriented V.orientation) {r : k} (hrel : D.HasRatio hθ.1.2 r 1) :
    IsMultiple Z r (d false) (d true) := by
  obtain ⟨hends, hmaps⟩ := h.exists_isGraphMap Z hθ hD hor hrel
  refine ⟨hends, fun hd n => ?_⟩
  obtain ⟨a, a', ha, ha', e⟩ := hmaps hd n
  rw [one_smul] at e
  exact ⟨a, ha, e ▸ ha'⟩

end Dissection

end FurtherTheorems.GeneralisedOrbifolds

end
