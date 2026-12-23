/-
The weight of a coloured open foam with data at its two levels, and the transfer weight.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMatrix

/-!
# Signed weights of open foams

With references for the positive arcs at both levels, and integers of the parity of the circles
of the surfaces, a coloured slab foam has a weight of the shape of the weight of a
closed foam, multiplicative under stacking.  The transfer weight is this weight up to a factor
of the coloured bottom web and one of the coloured top web.

* `GlFoam.LevelData`: the data at one level.
* `GlFoam.Colouring.openWeight`: the weight.
* `GlFoam.SlabFoam.openWeight_stack`: it is multiplicative.
* `GlFoam.SlabFoam.transferWeight_mul_levelGauge`: the transfer weight.
-/

namespace GlFoam

open Triangulation

/-- For each two pigments references between the points where their arcs cross a level, and
integers for the surfaces of one and of two pigments. -/
structure LevelData (N : ℕ) where
  /-- The references of a pair of pigments. -/
  refs : Fin N → Fin N → Finset ((ℝ × ℝ) × (ℝ × ℝ))
  /-- The integer of a monochrome surface. -/
  mono : Fin N → ℤ
  /-- The integer of a bichrome surface. -/
  bi : Fin N → Fin N → ℤ

namespace LevelData

variable {N : ℕ}

/-- The data at an empty level. -/
def empty (N : ℕ) : LevelData N :=
  ⟨fun _ _ => ∅, 0, 0⟩

/-- The integers have the parity of the numbers of circles in a coloured web. -/
structure HasParity (L : LevelData N) {Γ : PlaneWeb} (γ : Fin Γ.numEdges → Finset (Fin N)) :
    Prop where
  mono : ∀ i, Even (L.mono i + Γ.circlesOf (Finset.univ.filter fun e => i ∈ γ e))
  bi : ∀ i j, i < j →
    Even (L.bi i j + Γ.circlesOf (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)))

/-- The data at an empty level have the parity of its circles. -/
theorem hasParity_empty (γ : Fin PlaneWeb.empty.numEdges → Finset (Fin N)) :
    (empty N).HasParity γ := by
  have h : ∀ S : Finset (Fin PlaneWeb.empty.numEdges), PlaneWeb.empty.circlesOf S = 0 := by
    intro S
    have : IsEmpty ↥S := ⟨fun e => (e.1 : Fin 0).elim0⟩
    have : IsEmpty (Quot fun e e' : ↥S => ∃ p,
        (PlaneWeb.empty.tail e.1 = p ∨ PlaneWeb.empty.head e.1 = p) ∧
          (PlaneWeb.empty.tail e'.1 = p ∨ PlaneWeb.empty.head e'.1 = p)) :=
      ⟨fun q => Quot.inductionOn q fun e => IsEmpty.false e⟩
    exact Nat.card_of_isEmpty
  exact ⟨fun i => by simp [h, empty], fun i j _ => by simp [h, empty]⟩

end LevelData

namespace Colouring

variable {N : ℕ} {F : Foam ((ℝ × ℝ) × ℝ)} (c : Colouring N F) (L₀ L₁ : LevelData N)

/-- The data refer to the arcs at the two levels, those below going into the foam. -/
structure FitsReferences : Prop where
  lower : ∀ i j, i < j →
    IsLevelReference (L₀.refs i j) (c.startsAt i j 0) (c.endsAt i j 0)
  upper : ∀ i j, i < j →
    IsLevelReference (L₁.refs i j) (c.endsAt i j 1) (c.startsAt i j 1)

/-- The surfaces have the parity of the change of the data. -/
structure HasEvenSurfaces : Prop where
  mono : ∀ i, Even (eulerChar F.vertex (c.monochrome i) + L₁.mono i - L₀.mono i)
  bi : ∀ i j, i < j → Even (eulerChar F.vertex (c.bichrome i j) + L₁.bi i j - L₀.bi i j)

/-- The exponent of the sign of an open foam. -/
noncomputable def openSign : ℤ :=
  ∑ i : Fin N, ((i : ℕ) + 1 : ℤ) *
      ((eulerChar F.vertex (c.monochrome i) + L₁.mono i - L₀.mono i) / 2) +
    ∑ p ∈ pigmentPairs N,
      ((c.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) +
        (L₀.refs p.1 p.2).card : ℕ) : ℤ)

/-- The product of the differences of the variables below the weight of an open foam. -/
noncomputable def openDenominator : FractionRing (MvPolynomial (Fin N) ℤ) :=
  ∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ) _
    (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^
      ((eulerChar F.vertex (c.bichrome p.1 p.2) + L₁.bi p.1 p.2 - L₀.bi p.1 p.2) / 2)

/-- The signed weight of an open foam. -/
noncomputable def openWeight : FractionRing (MvPolynomial (Fin N) ℤ) :=
  (-1) ^ c.openSign L₀ L₁ / c.openDenominator L₀ L₁

/-- The weight of an open foam does not vanish. -/
theorem openWeight_ne_zero : c.openWeight L₀ L₁ ≠ 0 :=
  div_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (Finset.prod_ne_zero_iff.2 fun _ hp =>
    zpow_ne_zero _ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne))

/-- In a closed foam the weight with empty data is that of the foam. -/
theorem openWeight_empty (hF : F.IsClosed) :
    c.openWeight (LevelData.empty N) (LevelData.empty N) = c.colourWeight := by
  simp only [openWeight, openSign, openDenominator, colourWeight, sign, denominator, pigmentPairs,
    LevelData.empty, Pi.zero_apply, add_zero, sub_zero, Finset.card_empty,
    c.openCircleCount_of_isClosed _ _ hF]

end Colouring

namespace SlabFoam

variable {Γ Γ' : PlaneWeb} {N : ℕ}

/-- No arc touches an empty web from above. -/
theorem startsAt_endsAt_of_empty_bottom (F : SlabFoam PlaneWeb.empty Γ)
    (x : Colouring N F.toFoam) (i j : Fin N) :
    x.startsAt i j 0 = ∅ ∧ x.endsAt i j 0 = ∅ := by
  obtain ⟨ε, -, fan, -, hcover⟩ := F.lower_collar
  constructor <;> refine Set.eq_empty_iff_forall_notMem.2 fun p ⟨s, hs⟩ => ?_
  · obtain ⟨⟨e, -⟩, -⟩ := hcover s.1.1 (s.1.2 + 1) (congrArg Prod.snd hs)
    exact (e : Fin 0).elim0
  · obtain ⟨⟨e, -⟩, -⟩ := hcover s.1.1 s.1.2 (congrArg Prod.snd hs)
    exact (e : Fin 0).elim0

/-- No arc touches an empty web from below. -/
theorem startsAt_endsAt_of_empty_top (G : SlabFoam Γ PlaneWeb.empty)
    (z : Colouring N G.toFoam) (i j : Fin N) :
    z.startsAt i j 1 = ∅ ∧ z.endsAt i j 1 = ∅ := by
  obtain ⟨ε, -, fan, -, hcover⟩ := G.upper_collar
  constructor <;> refine Set.eq_empty_iff_forall_notMem.2 fun p ⟨s, hs⟩ => ?_
  · obtain ⟨⟨e, -⟩, -⟩ := hcover s.1.1 (s.1.2 + 1) (congrArg Prod.snd hs)
    exact (e : Fin 0).elim0
  · obtain ⟨⟨e, -⟩, -⟩ := hcover s.1.1 s.1.2 (congrArg Prod.snd hs)
    exact (e : Fin 0).elim0

/-- Empty references fit an empty level. -/
theorem isLevelReference_empty :
    IsLevelReference (∅ : Finset ((ℝ × ℝ) × (ℝ × ℝ))) ∅ ∅ :=
  ⟨by simp, by simp, fun p => by simp, fun p => by simp⟩

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {F : SlabFoam Γ₀ Γ₁} {G : SlabFoam Γ₁ Γ₂}
  {c : Colouring N (F.stack G).toFoam} {L₀ L₁ L₂ : LevelData N}

/-- **Multiplicativity.**  The weight of a stack is the product of those of its parts. -/
theorem openWeight_stack (hc : ∀ i j, i < j → c.IsOpenArcs i j)
    (ha : (F.lowerColouring G c).FitsReferences L₀ L₁)
    (hb : ∀ i j, i < j → IsLevelReference (L₂.refs i j)
      ((F.upperColouring G c).endsAt i j 1) ((F.upperColouring G c).startsAt i j 1))
    (he : (F.lowerColouring G c).HasEvenSurfaces L₀ L₁) :
    c.openWeight L₀ L₂ = (F.lowerColouring G c).openWeight L₀ L₁ *
      (F.upperColouring G c).openWeight L₁ L₂ := by
  have hγ := F.isColouring_topPigments (F.lowerColouring G c)
  set a := F.lowerColouring G c
  set b := F.upperColouring G c
  have hm : ∀ i, eulerChar (F.stack G).vertex (c.monochrome i) =
      eulerChar F.vertex (a.monochrome i) + eulerChar G.vertex (b.monochrome i) := by
    intro i
    rw [F.eulerChar_monochrome_stack G c i, PlaneWeb.IsColouring.eulerOf_monochrome hγ, sub_zero]
  have hbi : ∀ i j, eulerChar (F.stack G).vertex (c.bichrome i j) =
      eulerChar F.vertex (a.bichrome i j) + eulerChar G.vertex (b.bichrome i j) := by
    intro i j
    rw [F.eulerChar_bichrome_stack G c i j]
    convert sub_zero _ using 2
    exact PlaneWeb.eulerOf_bichrome hγ i j
  have hs : Even (c.openSign L₀ L₂ - (a.openSign L₀ L₁ + b.openSign L₁ L₂)) := by
    have e₁ : ∀ i, (eulerChar (F.stack G).vertex (c.monochrome i) + L₂.mono i - L₀.mono i) / 2 =
        (eulerChar F.vertex (a.monochrome i) + L₁.mono i - L₀.mono i) / 2 +
          (eulerChar G.vertex (b.monochrome i) + L₂.mono i - L₁.mono i) / 2 := by
      intro i
      rw [← Int.add_ediv_of_dvd_left (even_iff_two_dvd.1 (he.mono i)), hm]
      congr 1
      ring
    have e₂ : ∀ p ∈ pigmentPairs N, Even
        (((c.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₂.refs p.1 p.2) +
          (L₀.refs p.1 p.2).card : ℕ) : ℤ) -
        (((a.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) +
          (L₀.refs p.1 p.2).card : ℕ) : ℤ) +
        ((b.openCircleCount p.1 p.2 (L₁.refs p.1 p.2) (L₂.refs p.1 p.2) +
          (L₁.refs p.1 p.2).card : ℕ) : ℤ))) := by
      intro p hp
      have hp' := (Finset.mem_filter.1 hp).2
      obtain ⟨k, hk⟩ : Even (a.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) +
          b.openCircleCount p.1 p.2 (L₁.refs p.1 p.2) (L₂.refs p.1 p.2) +
          c.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₂.refs p.1 p.2) +
          (L₁.refs p.1 p.2).card) :=
        even_openCircleCount_stack (hc _ _ hp') (ha.lower _ _ hp') (ha.upper _ _ hp') (hb _ _ hp')
      refine ⟨(c.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₂.refs p.1 p.2) : ℤ) - k, ?_⟩
      push_cast
      omega
    have key := Finset.even_sum _ e₂
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
    refine (congrArg Even ?_).mpr key
    unfold Colouring.openSign
    rw [Finset.sum_congr rfl fun (i : Fin N) _ => congrArg (((i : ℕ) + 1 : ℤ) * ·) (e₁ i)]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hd : c.openDenominator L₀ L₂ =
      a.openDenominator L₀ L₁ * b.openDenominator L₁ L₂ := by
    simp only [Colouring.openDenominator, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← zpow_add₀ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne),
      ← Int.add_ediv_of_dvd_left
        (even_iff_two_dvd.1 (he.bi _ _ (Finset.mem_filter.1 hp).2)), hbi]
    congr 2
    ring
  obtain ⟨k, hk⟩ := hs
  unfold Colouring.openWeight
  rw [hd, div_mul_div_comm, ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
  congr 1
  rw [show c.openSign L₀ L₂ = (a.openSign L₀ L₁ + b.openSign L₁ L₂) + (k + k) by omega,
    zpow_add₀ (neg_ne_zero.2 one_ne_zero), Even.neg_one_zpow ⟨k, rfl⟩, mul_one]

section Gauge

variable (L : LevelData N)

open Classical in
/-- The factor of a coloured web between lower factors and open weights, read with a fixed
filling above the web, and `0` where there is none. -/
noncomputable def levelGauge (γ : Fin Γ.numEdges → Finset (Fin N)) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  if hγ : FoamBetween.IsFillable γ then
    ((FoamBetween.filling _ hγ).1.upperColouring _
        (FoamBetween.filling _ hγ).2.2.1).openWeight L (LevelData.empty N) /
      FoamBetween.upperWeight (FoamBetween.filling _ hγ).2.1
        ((FoamBetween.filling _ hγ).1.upperColouring _ (FoamBetween.filling _ hγ).2.2.1)
  else 0

variable {L}

/-- The factor of a fillable colouring does not vanish. -/
theorem levelGauge_ne_zero {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : FoamBetween.IsFillable γ) : levelGauge L γ ≠ 0 := by
  rw [levelGauge, dif_pos hγ]
  refine div_ne_zero (Colouring.openWeight_ne_zero _ _ _)
    ((FoamBetween.upperWeight_ne_zero_iff _ _).2 ?_)
  rw [← FoamBetween.topPigments_lowerColouring, (FoamBetween.filling _ hγ).2.2.2]
  exact hγ

/-- The surfaces below a web change by the parity of the data. -/
theorem hasEvenSurfaces_lower (F : FoamBetween PlaneWeb.empty Γ) (x : Colouring N F.toFoam)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hx : F.topPigments x = γ)
    (hγ : FoamBetween.IsFillable γ) (hL : L.HasParity γ) :
    x.HasEvenSurfaces (LevelData.empty N) L := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨a, ha⟩ := F.even_eulerChar_monochrome_add_circlesOf x hx hγ i
    obtain ⟨b, hb⟩ := hL.mono i
    refine ⟨a + b - Γ.circlesOf (Finset.univ.filter fun e => i ∈ γ e), ?_⟩
    simp only [LevelData.empty, Pi.zero_apply]
    omega
  · obtain ⟨a, ha⟩ := F.even_eulerChar_bichrome_add_circlesOf x hx hγ i j
    obtain ⟨b, hb⟩ := hL.bi i j hij
    refine ⟨a + b - Γ.circlesOf (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)), ?_⟩
    simp only [LevelData.empty, Pi.zero_apply]
    omega

/-- A lower factor is the factor of its web times the open weight. -/
theorem lowerWeight_eq_levelGauge_mul (F : FoamBetween PlaneWeb.empty Γ)
    (x : Colouring N F.toFoam) {γ : Fin Γ.numEdges → Finset (Fin N)} (hxγ : F.topPigments x = γ)
    (hγ : FoamBetween.IsFillable γ) (hL : L.HasParity γ)
    (hx : ∀ i j, i < j →
      IsLevelReference (L.refs i j) (x.endsAt i j 1) (x.startsAt i j 1)) :
    FoamBetween.lowerWeight F x =
      levelGauge L γ * x.openWeight (LevelData.empty N) L := by
  obtain ⟨G, z, hz, hg⟩ : ∃ (G : FoamBetween Γ PlaneWeb.empty) (z : Colouring N G.toFoam),
      F.topPigments x = G.bottomPigments z ∧ levelGauge L γ =
        z.openWeight L (LevelData.empty N) / FoamBetween.upperWeight G z :=
    ⟨_, _, hxγ.trans ((FoamBetween.filling _ hγ).2.2.2.symm.trans
        (FoamBetween.topPigments_lowerColouring _ _ _)),
      by rw [levelGauge, dif_pos hγ]⟩
  obtain ⟨hxl, hzu⟩ := FoamBetween.restrict_glueColouring F G x z hz
  have hF := FoamBetween.isClosed_stack F G
  have key := FoamBetween.colourWeight_stack F G (F.glueColouring G x z hz)
  rw [hxl, hzu] at key
  set c := F.glueColouring G x z hz
  have hxl' : F.toSlab.lowerColouring G.toSlab c = x := hxl
  have hzu' : F.toSlab.upperColouring G.toSlab c = z := hzu
  have hA : Colouring.openWeight (F := (F.toSlab.stack G.toSlab).toFoam) c (LevelData.empty N)
      (LevelData.empty N) = x.openWeight (LevelData.empty N) L *
        z.openWeight L (LevelData.empty N) := by
    rw [openWeight_stack (F := F.toSlab) (G := G.toSlab) (L₁ := L) (c := c)
      (fun i j _ => Colouring.isOpenArcs_of_isClosed _ i j hF)
      (by
        rw [hxl']
        refine ⟨fun i j _ => ?_, hx⟩
        obtain ⟨e₀, e₁⟩ := startsAt_endsAt_of_empty_bottom F.toSlab x i j
        erw [e₀, e₁]
        exact isLevelReference_empty)
      (fun i j _ => by
        obtain ⟨e₀, e₁⟩ := startsAt_endsAt_of_empty_top G.toSlab z i j
        rw [hzu']
        erw [e₀, e₁]
        exact isLevelReference_empty)
      (by rw [hxl']; exact hasEvenSurfaces_lower F x hxγ hγ hL), hxl', hzu']
  rw [← Colouring.openWeight_empty _ hF] at key
  erw [hA] at key
  have hne : FoamBetween.upperWeight G z ≠ 0 :=
    (FoamBetween.upperWeight_ne_zero_iff G z).2 (hz ▸ hxγ.symm ▸ hγ)
  rw [hg, div_mul_eq_mul_div, eq_div_iff hne, ← key]
  exact mul_comm _ _

/-- **Transfer weights.**  Up to a factor of each coloured web the transfer weight of a coloured
slab foam is its open weight. -/
theorem transferWeight_mul_levelGauge (W : SlabFoam Γ Γ') (y : Colouring N W.toFoam)
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y))
    {L₀ L₁ : LevelData N} (hy : y.FitsReferences L₀ L₁)
    (h₀ : L₀.HasParity (W.bottomPigments y)) (h₁ : L₁.HasParity (W.topPigments y)) :
    transferWeight W y * levelGauge L₀ (W.bottomPigments y) =
      levelGauge L₁ (W.topPigments y) * y.openWeight L₀ L₁ := by
  obtain ⟨F, G₀, c₀, e₀⟩ := id hb
  obtain ⟨F₁, G, z, x₁, hx₁, hz, hg⟩ : ∃ (F₁ : FoamBetween PlaneWeb.empty Γ')
      (G : FoamBetween Γ' PlaneWeb.empty) (z : Colouring N G.toFoam) (x₁ : Colouring N F₁.toFoam),
      F₁.topPigments x₁ = W.topPigments y ∧ F₁.topPigments x₁ = G.bottomPigments z ∧
        levelGauge L₁ (W.topPigments y) =
          z.openWeight L₁ (LevelData.empty N) / FoamBetween.upperWeight G z :=
    ⟨_, _, _, _, (FoamBetween.filling _ ht).2.2.2, FoamBetween.topPigments_lowerColouring _ _ _,
      by rw [levelGauge, dif_pos ht]⟩
  set x := F.lowerColouring G₀ c₀
  obtain ⟨hxl, hyu⟩ := restrict_glueColouring F.toSlab W x y e₀
  set p := F.toSlab.glueColouring W x y e₀
  have htop : (F.toSlab.stack W).topPigments p = G.toSlab.bottomPigments z := by
    rw [topPigments_stack, hyu]
    exact hx₁.symm.trans hz
  obtain ⟨hpl, hzu⟩ := restrict_glueColouring (F.toSlab.stack W) G.toSlab p z htop
  set c := (F.toSlab.stack W).glueColouring G.toSlab p z htop
  have hclosed : ((F.toSlab.stack W).stack G.toSlab).toFoam.IsClosed := isClosed_of_empty _
  have hp : ∀ i j, p.IsOpenArcs i j := fun i j => by
    have := isOpenArcs_lower (F := F.toSlab.stack W) (G := G.toSlab) (c := c)
      (c.isOpenArcs_of_isClosed i j hclosed)
    rwa [hpl] at this
  have hxref : ∀ i j, i < j →
      IsLevelReference (L₀.refs i j) (x.endsAt i j 1) (x.startsAt i j 1) := by
    intro i j hij
    obtain ⟨hup, hdown⟩ := endsAt_lower_eq (hp i j)
    rw [hxl, hyu] at hup hdown
    erw [hup, hdown]
    exact hy.lower i j hij
  have hpref : ∀ i j, i < j →
      IsLevelReference (L₁.refs i j) (p.endsAt i j 1) (p.startsAt i j 1) := by
    intro i j hij
    obtain ⟨-, -, s₁, t₁⟩ := startsAt_endsAt_stack (F := F.toSlab) (G := W) (c := p) 
      (i := i) (j := j)
    rw [s₁, t₁, hyu]
    exact hy.upper i j hij
  have hx := hasEvenSurfaces_lower F x e₀ hb h₀
  have hz' : z.HasEvenSurfaces L₁ (LevelData.empty N) := by
    have hx' := hasEvenSurfaces_lower F₁ x₁ hx₁ ht h₁
    obtain ⟨hl, hu⟩ := FoamBetween.restrict_glueColouring F₁ G x₁ z hz
    have hF := FoamBetween.isClosed_stack F₁ G
    have hcol := F₁.isColouring_topPigments x₁
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · obtain ⟨a, ha⟩ := (F₁.glueColouring G x₁ z hz).even_eulerChar_monochrome hF i
      obtain ⟨b, hb⟩ := hx'.mono i
      rw [F₁.eulerChar_monochrome_stack G, hl, hu, hcol.eulerOf_monochrome] at ha
      refine ⟨a - b, ?_⟩
      simp only [LevelData.empty, Pi.zero_apply] at ha hb ⊢
      omega
    · obtain ⟨a, ha⟩ := (F₁.glueColouring G x₁ z hz).even_eulerChar_bichrome hF i j
      obtain ⟨b, hb⟩ := hx'.bi i j hij
      rw [F₁.eulerChar_bichrome_stack G, hl, hu] at ha
      have h0 := PlaneWeb.eulerOf_bichrome hcol i j
      refine ⟨a - b, ?_⟩
      simp only [LevelData.empty, Pi.zero_apply] at ha hb ⊢
      omega
  have hp' : p.HasEvenSurfaces (LevelData.empty N) L₁ := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · obtain ⟨a, ha⟩ := c.even_eulerChar_monochrome hclosed i
      obtain ⟨b, hb⟩ := hz'.mono i
      rw [eulerChar_monochrome_stack, hpl, hzu,
        PlaneWeb.IsColouring.eulerOf_monochrome (isColouring_topPigments _ _)] at ha
      refine ⟨a - b, ?_⟩
      simp only [LevelData.empty, Pi.zero_apply] at ha hb ⊢
      omega
    · obtain ⟨a, ha⟩ := c.even_eulerChar_bichrome hclosed i j
      obtain ⟨b, hb⟩ := hz'.bi i j hij
      rw [eulerChar_bichrome_stack, hpl, hzu] at ha
      have h0 := PlaneWeb.eulerOf_bichrome ((F.toSlab.stack W).isColouring_topPigments p) i j
      refine ⟨a - b, ?_⟩
      simp only [LevelData.empty, Pi.zero_apply] at ha hb ⊢
      omega
  have hA : c.openWeight (LevelData.empty N) (LevelData.empty N) =
      x.openWeight (LevelData.empty N) L₀ * y.openWeight L₀ L₁ *
        z.openWeight L₁ (LevelData.empty N) := by
    rw [openWeight_stack (L₁ := L₁) (c := c)
      (fun i j _ => Colouring.isOpenArcs_of_isClosed _ i j hclosed)
      (by
        rw [hpl]
        refine ⟨fun i j _ => ?_, hpref⟩
        obtain ⟨e₀, e₁⟩ := startsAt_endsAt_of_empty_bottom (F.toSlab.stack W) p i j
        rw [e₀, e₁]
        exact isLevelReference_empty)
      (fun i j _ => by
        obtain ⟨e₀, e₁⟩ := startsAt_endsAt_of_empty_top G.toSlab z i j
        rw [hzu, e₀, e₁]
        exact isLevelReference_empty)
      (by rw [hpl]; exact hp'), hpl, hzu,
      openWeight_stack (L₁ := L₀) (c := p) (fun i j _ => hp i j)
      (by
        rw [hxl]
        refine ⟨fun i j _ => ?_, hxref⟩
        obtain ⟨e₀, e₁⟩ := startsAt_endsAt_of_empty_bottom F.toSlab x i j
        erw [e₀, e₁]
        exact isLevelReference_empty)
      (by rw [hyu]; exact hy.upper) (by rw [hxl]; exact hx), hxl, hyu]
  have key := colourWeight_stack_stack F W G c (by rw [hpl, hyu]; exact hb)
    (by rw [hpl, hyu]; exact ht)
  rw [hpl, hxl, hyu, hzu, ← Colouring.openWeight_empty _ hclosed, hA,
    lowerWeight_eq_levelGauge_mul (L := L₀) F x e₀ hb h₀ hxref] at key
  have hne : FoamBetween.upperWeight G z ≠ 0 :=
    (FoamBetween.upperWeight_ne_zero_iff G z).2 (hz ▸ hx₁.symm ▸ ht)
  rw [hg, div_mul_eq_mul_div, eq_div_iff hne]
  refine mul_right_cancel₀ (Colouring.openWeight_ne_zero x (LevelData.empty N) L₀) ?_
  linear_combination -key

end Gauge

end SlabFoam

end GlFoam
