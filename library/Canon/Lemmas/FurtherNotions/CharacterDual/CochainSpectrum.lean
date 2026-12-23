import Canon.Lemmas.CobordismProgram.SpectrumMaps.OmegaTarget
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.ZModTwo
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.FurtherNotions.CharacterDual.Coproduct

/-!
# Maps of spectra to the spectrum of cocycles

The spaces of cocycles of the degrees `m + 2, m + 3, …` form an Eilenberg–MacLane spectrum. It
receives a map from the spectrum of cochains of one degree less, which is contractible: the
coboundary. So a map from a spectrum `E` to the spectrum of cocycles is zero when its cocycles are
coboundaries in a coherent way, and this is so when the cohomology of the levels of `E` vanishes in
the degrees of the cocycles and one degree below.

## Main definitions

* `FurtherNotions.CharacterDual.cocyclesFrom A m`: the spectrum of cocycles from the degree `m + 2` on.
* `FurtherNotions.CharacterDual.cochainsToCocycles A m`: the coboundary, as a map of spectra.

## Main results

* `FurtherNotions.CharacterDual.exists_postcomp_cochainsToCocycles`: lifts of coherent maps.
* `FurtherNotions.CharacterDual.eq_zero_of_exists_coboundary`: maps to the spectrum of cocycles vanish.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram CobordismProgram.coherentMapsSpace SSet
open SequentialSpectrum (toHomotopyCategory weakEquivalences)

namespace FurtherNotions.CharacterDual

variable {A : Type} [AddCommGroup A]

section Cochains

variable {X Y : SSet.{0}} {n : ℕ}

/-- The suspension of a cochain: a cochain of the cylinder that vanishes on both ends and has the
coboundary of the cone of the coboundary. -/
def suspendCochain (b : X _⦋n⦌ → A) : (X ⊗ Δ[1] : SSet.{0}) _⦋n + 1⦌ → A :=
  coneCochain (coboundary b) - coboundary (coneCochain b)

/-- The coboundary of a difference. -/
theorem coboundary_sub (b c : X _⦋n⦌ → A) :
    coboundary (b - c) = coboundary b - coboundary c :=
  map_sub (coboundaryHom X n) b c

/-- The coboundary of a sum. -/
theorem coboundary_add (b c : X _⦋n⦌ → A) :
    coboundary (b + c) = coboundary b + coboundary c :=
  map_add (coboundaryHom X n) b c

/-- The coboundary of the suspension of a cochain is that of the cone of its coboundary. -/
theorem coboundary_suspendCochain (b : X _⦋n⦌ → A) :
    coboundary (suspendCochain b) = coboundary (coneCochain (coboundary b)) := by
  rw [suspendCochain, coboundary_sub, coboundary_coboundary, sub_zero]

/-- The suspension of a cochain vanishes at the beginning of the cylinder. -/
theorem pullCochain_ι₀_suspendCochain (b : X _⦋n⦌ → A) :
    pullCochain ι₀ (suspendCochain b) = 0 := by
  change pullCochain ι₀ (coneCochain (coboundary b)) -
    pullCochain ι₀ (coboundary (coneCochain b)) = 0
  rw [← coboundary_pullCochain, pullCochain_ι₀_coneCochain, pullCochain_ι₀_coneCochain,
    coboundary_zero, sub_zero]

/-- The suspension of a cochain vanishes at the end of the cylinder. -/
theorem pullCochain_ι₁_suspendCochain (b : X _⦋n⦌ → A) :
    pullCochain ι₁ (suspendCochain b) = 0 := by
  change pullCochain ι₁ (coneCochain (coboundary b)) -
    pullCochain ι₁ (coboundary (coneCochain b)) = 0
  rw [← coboundary_pullCochain, pullCochain_ι₁_coneCochain, pullCochain_ι₁_coneCochain, sub_self]

/-- Suspension is natural. -/
theorem pullCochain_whiskerRight_suspendCochain (g : Y ⟶ X) (b : X _⦋n⦌ → A) :
    pullCochain (g ▷ Δ[1]) (suspendCochain b) = suspendCochain (pullCochain g b) := by
  change pullCochain (g ▷ Δ[1]) (coneCochain (coboundary b)) -
    pullCochain (g ▷ Δ[1]) (coboundary (coneCochain b)) = _
  rw [← coboundary_pullCochain, pullCochain_whiskerRight_coneCochain,
    pullCochain_whiskerRight_coneCochain, ← coboundary_pullCochain]
  rfl

/-- The suspension of zero. -/
theorem suspendCochain_zero : suspendCochain (0 : X _⦋n⦌ → A) = 0 := by
  rw [suspendCochain, coboundary_zero, coneCochain_zero, coneCochain_zero, coboundary_zero,
    sub_zero]

/-- A primitive of a cocycle `r` of a cylinder that vanishes on the ends, from a primitive `c` of
its integral along the cylinder. -/
def fillCylinder (r : (X ⊗ Δ[1] : SSet.{0}) _⦋n + 2⦌ → A) (c : X _⦋n⦌ → A) :
    (X ⊗ Δ[1] : SSet.{0}) _⦋n + 1⦌ → A :=
  prismCochain (pullCochain (cylMin X) r) - coboundary (coneCochain c)

/-- The primitive of zero. -/
theorem fillCylinder_zero :
    fillCylinder (0 : (X ⊗ Δ[1] : SSet.{0}) _⦋n + 2⦌ → A) (0 : X _⦋n⦌ → A) = 0 := by
  rw [fillCylinder, pullCochain_zero, prismCochain_zero, coneCochain_zero, coboundary_zero,
    sub_zero]

/-- The primitive is natural. -/
theorem pullCochain_fillCylinder (g : Y ⟶ X) (r : (X ⊗ Δ[1] : SSet.{0}) _⦋n + 2⦌ → A)
    (c : X _⦋n⦌ → A) :
    pullCochain (g ▷ Δ[1]) (fillCylinder r c) =
      fillCylinder (pullCochain (g ▷ Δ[1]) r) (pullCochain g c) := by
  change pullCochain (g ▷ Δ[1]) (prismCochain (pullCochain (cylMin X) r)) -
    pullCochain (g ▷ Δ[1]) (coboundary (coneCochain c)) = _
  rw [← coboundary_pullCochain, pullCochain_whiskerRight_coneCochain, ← prismCochain_pullCochain]
  rfl

/-- The coboundary of the primitive is the cocycle. -/
theorem coboundary_fillCylinder {r : (X ⊗ Δ[1] : SSet.{0}) _⦋n + 2⦌ → A} (c : X _⦋n⦌ → A)
    (hr : coboundary r = 0) (h₀ : pullCochain ι₀ r = 0) : coboundary (fillCylinder r c) = r := by
  rw [fillCylinder, coboundary_sub, coboundary_coboundary, coboundary_prismCochain,
    ← pullCochain_comp ι₁ (cylMin _), ← pullCochain_comp ι₀ (cylMin _), ι₁_cylMin, ι₀_cylMin,
    pullCochain_comp (fst _ _) ι₀, h₀, pullCochain_zero, coboundary_pullCochain, hr,
    pullCochain_zero, prismCochain_zero, pullCochain_id, sub_zero, sub_zero, sub_zero]

/-- The primitive vanishes at the beginning of the cylinder. -/
theorem pullCochain_ι₀_fillCylinder {r : (X ⊗ Δ[1] : SSet.{0}) _⦋n + 2⦌ → A} (c : X _⦋n⦌ → A)
    (h₀ : pullCochain ι₀ r = 0) : pullCochain ι₀ (fillCylinder r c) = 0 := by
  change pullCochain ι₀ (prismCochain (pullCochain (cylMin X) r)) -
    pullCochain ι₀ (coboundary (coneCochain c)) = 0
  rw [← coboundary_pullCochain, pullCochain_ι₀_coneCochain, coboundary_zero, sub_zero,
    ← prismCochain_pullCochain, ← pullCochain_comp, ι₀_whiskerRight_cylMin, pullCochain_comp, h₀,
    pullCochain_zero, prismCochain_zero]

/-- The primitive vanishes at the end of the cylinder. -/
theorem pullCochain_ι₁_fillCylinder {r : (X ⊗ Δ[1] : SSet.{0}) _⦋n + 2⦌ → A} {c : X _⦋n⦌ → A}
    (hc : coboundary c = prismCochain r) : pullCochain ι₁ (fillCylinder r c) = 0 := by
  change pullCochain ι₁ (prismCochain (pullCochain (cylMin X) r)) -
    pullCochain ι₁ (coboundary (coneCochain c)) = 0
  rw [← coboundary_pullCochain, pullCochain_ι₁_coneCochain, hc, ← prismCochain_pullCochain,
    ← pullCochain_comp, ι₁_whiskerRight_cylMin, pullCochain_id, sub_self]

/-- A cocycle that vanishes on a retract is the coboundary of a cochain that vanishes there, when it
is a coboundary. -/
theorem exists_primitive_of_retract {b : Y ⟶ X} {ρ : X ⟶ Y} (hb : b ≫ ρ = 𝟙 Y)
    {c : X _⦋n + 1⦌ → A} (hc : ∃ a, coboundary a = c) (h : pullCochain b c = 0) :
    ∃ a, coboundary a = c ∧ pullCochain b a = 0 := by
  obtain ⟨a, rfl⟩ := hc
  refine ⟨a - pullCochain ρ (pullCochain b a), ?_, ?_⟩
  · rw [coboundary_sub, coboundary_pullCochain, coboundary_pullCochain, h, pullCochain_zero,
      sub_zero]
  · change pullCochain b a - pullCochain b (pullCochain ρ (pullCochain b a)) = 0
    rw [← pullCochain_comp b ρ, hb, pullCochain_id, sub_self]

/-- A cocycle of the square of cylinders on `X` that vanishes over the boundary of the square and
over a retract of `X` is the coboundary of such a cochain, when the cocycles of `X` two degrees
lower are coboundaries. -/
theorem exists_primitive_square {b : Y ⟶ X} {ρ : X ⟶ Y} (hb : b ≫ ρ = 𝟙 Y)
    (hX : ∀ c : X _⦋n + 1⦌ → A, coboundary c = 0 → ∃ a, coboundary a = c)
    (r : ((X ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}) _⦋n + 3⦌ → A) (hr : coboundary r = 0)
    (h₀ : pullCochain ι₀ r = 0) (h₁ : pullCochain ι₁ r = 0)
    (k₀ : pullCochain (ι₀ ▷ Δ[1]) r = 0) (k₁ : pullCochain (ι₁ ▷ Δ[1]) r = 0)
    (hY : pullCochain (b ▷ Δ[1] ▷ Δ[1]) r = 0) :
    ∃ e, coboundary e = r ∧ pullCochain ι₀ e = 0 ∧ pullCochain ι₁ e = 0 ∧
      pullCochain (ι₀ ▷ Δ[1]) e = 0 ∧ pullCochain (ι₁ ▷ Δ[1]) e = 0 ∧
        pullCochain (b ▷ Δ[1] ▷ Δ[1]) e = 0 := by
  let p := prismCochain r
  have hp : coboundary p = 0 := by
    rw [coboundary_prismCochain, h₀, h₁, hr, prismCochain_zero, sub_zero, sub_zero]
  have hp₀ : pullCochain ι₀ p = 0 := by rw [← prismCochain_pullCochain, k₀, prismCochain_zero]
  have hp₁ : pullCochain ι₁ p = 0 := by rw [← prismCochain_pullCochain, k₁, prismCochain_zero]
  have hpY : pullCochain (b ▷ Δ[1]) p = 0 := by
    rw [← prismCochain_pullCochain, hY, prismCochain_zero]
  have hp' : coboundary (prismCochain p) = 0 := by
    rw [coboundary_prismCochain, hp₀, hp₁, hp, prismCochain_zero, sub_zero, sub_zero]
  obtain ⟨a, ha, haY⟩ := exists_primitive_of_retract hb (hX _ hp') (by
    rw [← prismCochain_pullCochain, hpY, prismCochain_zero])
  let q := fillCylinder p a
  have hq : coboundary q = p := coboundary_fillCylinder a hp hp₀
  refine ⟨fillCylinder r q, coboundary_fillCylinder q hr h₀, pullCochain_ι₀_fillCylinder q h₀,
    pullCochain_ι₁_fillCylinder hq, ?_, ?_, ?_⟩
  · rw [pullCochain_fillCylinder, k₀, pullCochain_ι₀_fillCylinder a hp₀, fillCylinder_zero]
  · rw [pullCochain_fillCylinder, k₁, pullCochain_ι₁_fillCylinder ha, fillCylinder_zero]
  · rw [pullCochain_fillCylinder, hY, pullCochain_fillCylinder, hpY, haY, fillCylinder_zero,
      fillCylinder_zero]

omit [AddCommGroup A] in
/-- A cochain with a further parameter vanishes over the boundary of the interval exactly when it
vanishes over both ends. -/
theorem pullCochain_boundary_whiskerRight_eq_zero_iff [Zero A]
    (c : ((X ⊗ Δ[1]) ⊗ Y : SSet.{0}) _⦋n⦌ → A) :
    pullCochain ((X ◁ (∂Δ[1]).ι) ▷ Y) c = 0 ↔
      pullCochain (ι₀ ▷ Y) c = 0 ∧ pullCochain (ι₁ ▷ Y) c = 0 := by
  have h := pullCochain_whiskerLeft_boundary_eq_zero_iff (Y := X ⊗ Y)
    (fun p => c ((p.1.1, p.2), p.1.2))
  exact ⟨fun hc => ⟨funext fun p => congrFun (h.1 (funext fun q =>
      congrFun hc ((q.1.1, q.2), q.1.2))).1 p, funext fun p => congrFun (h.1 (funext fun q =>
      congrFun hc ((q.1.1, q.2), q.1.2))).2 p⟩,
    fun hc => funext fun p => congrFun (h.2 ⟨funext fun q => congrFun hc.1 q,
      funext fun q => congrFun hc.2 q⟩) ((p.1.1, p.2), p.1.2)⟩

/-- A cocycle of the square of cylinders whose restrictions to the ends of the outer one have the
primitives `u₀` and `u₁` has a primitive with these restrictions, vanishing where they vanish, when
the cocycles of `X` two degrees lower are coboundaries. -/
theorem exists_primitive_homotopy {b : Y ⟶ X} {ρ : X ⟶ Y} (hb : b ≫ ρ = 𝟙 Y)
    (hX : ∀ c : X _⦋n + 1⦌ → A, coboundary c = 0 → ∃ a, coboundary a = c)
    {u₀ u₁ : (X ⊗ Δ[1] : SSet.{0}) _⦋n + 2⦌ → A} (v₀ : pullCochain (X ◁ (∂Δ[1]).ι) u₀ = 0)
    (v₁ : pullCochain (X ◁ (∂Δ[1]).ι) u₁ = 0) (w₀ : pullCochain (b ▷ Δ[1]) u₀ = 0)
    (w₁ : pullCochain (b ▷ Δ[1]) u₁ = 0) (h : ((X ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}) _⦋n + 3⦌ → A)
    (hh : coboundary h = 0) (h₀ : pullCochain ι₀ h = coboundary u₀)
    (h₁ : pullCochain ι₁ h = coboundary u₁)
    (hX' : pullCochain ((X ◁ (∂Δ[1]).ι) ▷ Δ[1]) h = 0)
    (hY : pullCochain (b ▷ Δ[1] ▷ Δ[1]) h = 0) :
    ∃ c, coboundary c = h ∧ pullCochain ι₀ c = u₀ ∧ pullCochain ι₁ c = u₁ ∧
      pullCochain ((X ◁ (∂Δ[1]).ι) ▷ Δ[1]) c = 0 ∧ pullCochain (b ▷ Δ[1] ▷ Δ[1]) c = 0 := by
  let c₀ : ((X ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}) _⦋n + 2⦌ → A :=
    pullCochain (fst _ _) u₀ + coneCochain (u₁ - u₀)
  have pull : ∀ {Z W : SSet.{0}} (g : Z ⟶ W) {k : ℕ} (a a' : W _⦋k⦌ → A),
      pullCochain g (a + a') = pullCochain g a + pullCochain g a' := fun _ _ _ _ => rfl
  have pull' : ∀ {Z W : SSet.{0}} (g : Z ⟶ W) {k : ℕ} (a a' : W _⦋k⦌ → A),
      pullCochain g (a - a') = pullCochain g a - pullCochain g a' := fun _ _ _ _ => rfl
  have c₀0 : pullCochain ι₀ c₀ = u₀ := by
    rw [pull, ← pullCochain_comp, ι₀_fst, pullCochain_id, pullCochain_ι₀_coneCochain, add_zero]
  have c₀1 : pullCochain ι₁ c₀ = u₁ := by
    rw [pull, ← pullCochain_comp, ι₁_fst, pullCochain_id, pullCochain_ι₁_coneCochain,
      add_sub_cancel]
  have key : ∀ {Z : SSet.{0}} (g : Z ⟶ X ⊗ Δ[1]), pullCochain g u₀ = 0 → pullCochain g u₁ = 0 →
      pullCochain (g ▷ Δ[1]) c₀ = 0 := fun g e₀ e₁ => by
    rw [pull, ← pullCochain_comp, whiskerRight_fst, pullCochain_comp, e₀, pullCochain_zero,
      pullCochain_whiskerRight_coneCochain, pull', e₀, e₁, sub_zero, coneCochain_zero, add_zero]
  have c₀X := key _ v₀ v₁
  have c₀Y := key _ w₀ w₁
  obtain ⟨v₀0, v₀1⟩ := (pullCochain_whiskerLeft_boundary_eq_zero_iff _).1 v₀
  obtain ⟨v₁0, v₁1⟩ := (pullCochain_whiskerLeft_boundary_eq_zero_iff _).1 v₁
  obtain ⟨k₀, k₁⟩ := (pullCochain_boundary_whiskerRight_eq_zero_iff _).1 hX'
  obtain ⟨e, he, e₀, e₁, eX₀, eX₁, eY⟩ := exists_primitive_square hb hX (h - coboundary c₀)
    (by rw [coboundary_sub, hh, coboundary_coboundary, sub_zero])
    (by rw [pull', h₀, ← coboundary_pullCochain, c₀0, sub_self])
    (by rw [pull', h₁, ← coboundary_pullCochain, c₀1, sub_self])
    (by rw [pull', k₀, ← coboundary_pullCochain, key _ v₀0 v₁0, coboundary_zero, sub_zero])
    (by rw [pull', k₁, ← coboundary_pullCochain, key _ v₀1 v₁1, coboundary_zero, sub_zero])
    (by rw [pull', hY, ← coboundary_pullCochain, c₀Y, coboundary_zero, sub_zero])
  refine ⟨c₀ + e, by rw [coboundary_add, he, add_sub_cancel], by rw [pull, c₀0, e₀, add_zero],
    by rw [pull, c₀1, e₁, add_zero], ?_, by rw [pull, c₀Y, eY, add_zero]⟩
  rw [pull, c₀X, (pullCochain_boundary_whiskerRight_eq_zero_iff _).2 ⟨eX₀, eX₁⟩, add_zero]

end Cochains

section Levels

variable (A) (d : ℕ)

/-- The simplicial set of the cochains of degree `d` of the standard simplices. -/
abbrev cochainSpace : SSet.{0} := cofreeCochains A fun _ : Unit => d

variable {A d}

/-- The map of a cochain. -/
def cochainMap {X : SSet.{0}} (c : X _⦋d⦌ → A) : X ⟶ cochainSpace A d :=
  cofreeCochains.lift fun _ => c

/-- The tautological cochain. -/
def cochainGen : (cochainSpace A d) _⦋d⦌ → A := cofreeCochains.gen (deg := fun _ : Unit => d) ()

omit [AddCommGroup A] in
/-- The map of a cochain pulls the tautological cochain back to it. -/
theorem pullCochain_cochainMap {X : SSet.{0}} (c : X _⦋d⦌ → A) :
    pullCochain (cochainMap c) cochainGen = c :=
  cofreeCochains.pullCochain_lift (deg := fun _ : Unit => d) (fun _ => c) ()

omit [AddCommGroup A] in
/-- A map to the cochains is determined by its cochain. -/
theorem cochainMap_ext {X : SSet.{0}} {f g : X ⟶ cochainSpace A d}
    (h : pullCochain f cochainGen = pullCochain g cochainGen) : f = g :=
  cofreeCochains.hom_ext fun _ => h

omit [AddCommGroup A] in
/-- The map of a pulled back cochain. -/
theorem comp_cochainMap {X Y : SSet.{0}} (g : Y ⟶ X) (c : X _⦋d⦌ → A) :
    g ≫ cochainMap c = cochainMap (pullCochain g c) :=
  cochainMap_ext (by rw [pullCochain_comp, pullCochain_cochainMap, pullCochain_cochainMap])

variable (A d) in
/-- The coboundary of cochains. -/
def coboundaryMap : cochainSpace A d ⟶ cocycleSpace A (d + 1) :=
  cocycleSpace.lift (coboundary cochainGen) (coboundary_coboundary _)

/-- The map of a cochain, followed by the coboundary, is the map of its coboundary. -/
theorem cochainMap_coboundaryMap {X : SSet.{0}} (c : X _⦋d⦌ → A) :
    cochainMap c ≫ coboundaryMap A d = cocycleSpace.lift (coboundary c) (coboundary_coboundary _) :=
  cocycleSpace.hom_ext (by
    rw [pullCochain_comp, coboundaryMap, cocycleSpace.pullCochain_lift,
      cocycleSpace.pullCochain_lift, ← coboundary_pullCochain, pullCochain_cochainMap])

variable (A d) in
/-- The structure map of the spectrum of cochains. -/
def cochainσ : cochainSpace A d ⊗ Δ[1] ⟶ cochainSpace A (d + 1) :=
  cochainMap (suspendCochain cochainGen)

/-- The coboundary commutes with the structure maps. -/
theorem cochainσ_coboundaryMap :
    cochainσ A d ≫ coboundaryMap A (d + 1) =
      (coboundaryMap A d ▷ Δ[1]) ≫ cocycleSpace.σ A (d + 1) := by
  refine (cochainMap_coboundaryMap _).trans (cocycleSpace.hom_ext ?_)
  rw [cocycleSpace.pullCochain_lift, coboundary_suspendCochain, pullCochain_comp,
    cocycleSpace.pullCochain_σ, ← coboundary_pullCochain, pullCochain_whiskerRight_coneCochain,
    coboundaryMap, cocycleSpace.pullCochain_lift]

/-- The structure map sends the cylinder of a cochain to its suspension. -/
theorem whiskerRight_cochainσ {X : SSet.{0}} (c : X _⦋d⦌ → A) :
    (cochainMap c ▷ Δ[1]) ≫ cochainσ A d = cochainMap (suspendCochain c) := by
  rw [cochainσ, comp_cochainMap, pullCochain_whiskerRight_suspendCochain, pullCochain_cochainMap]

/-- The structure map is zero on the ends of the cylinder. -/
theorem boundary_cochainσ : (cochainSpace A d ◁ (∂Δ[1]).ι) ≫ cochainσ A d = cochainMap 0 := by
  rw [cochainσ, comp_cochainMap]
  exact congrArg cochainMap ((pullCochain_whiskerLeft_boundary_eq_zero_iff _).2
    ⟨pullCochain_ι₀_suspendCochain _, pullCochain_ι₁_suspendCochain _⟩)

end Levels

section Spectra

variable (A) (m : ℕ)

/-- The levels of the cocycle spectrum from the degree `m + 2` on. -/
def cocyclesFrom : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk (fun n => cocycleSpace A (m + n + 2)) (fun n => cocycleSpace.base A (m + n + 2))
    (fun n => cocycleSpace.σ A (m + n + 2)) (fun _ => cocycleSpace.base_whiskerRight_σ)
    (fun _ => cocycleSpace.whiskerLeft_boundary_σ)

/-- The levels are Kan complexes, and each is the loop space of the next. -/
theorem isOmegaSpectrum_cocyclesFrom : SSet.Spectrum.IsOmegaSpectrum (cocyclesFrom A m) :=
  fun n => ⟨cocycleSpace.kanComplex A _, cocycleSpace.isWeakEquivalence_adjoint A (m + n + 2)⟩

/-- The spectrum of the cochains of one degree less, whose coboundaries are the cocycles. -/
def cochainsFrom : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk (fun n => cochainSpace A (m + n + 1)) (fun _ => cochainMap 0)
    (fun n => cochainσ A (m + n + 1))
    (fun _ => by rw [whiskerRight_cochainσ, suspendCochain_zero, comp_cochainMap]; rfl)
    (fun _ => by rw [boundary_cochainσ, comp_cochainMap]; rfl)

/-- The zero cochain goes to the zero cocycle. -/
theorem cochainMap_zero_coboundaryMap {X : SSet.{0}} (d : ℕ) :
    cochainMap (0 : X _⦋d⦌ → A) ≫ coboundaryMap A d = toUnit _ ≫ cocycleSpace.base A (d + 1) := by
  rw [cochainMap_coboundaryMap, cocycleSpace.toUnit_base]
  exact cocycleSpace.hom_ext (by
    rw [cocycleSpace.pullCochain_lift, cocycleSpace.pullCochain_lift, coboundary_zero])

/-- The coboundary of cochains as a map of spectra. -/
def cochainsToCocycles : cochainsFrom A m ⟶ cocyclesFrom A m :=
  SSet.Spectrum.Hom.mk (fun n => coboundaryMap A (m + n + 1))
    (fun _ => (cochainMap_zero_coboundaryMap A _).trans
      ((congrArg (· ≫ _) (toUnit_unique _ (𝟙 _))).trans (Category.id_comp _)))
    (fun _ => cochainσ_coboundaryMap)

end Spectra

section Lifts

variable {m : ℕ} {E : SSet.Spectrum.{0}} {K : SSet.{0}}

/-- The cocycle of the suspension of a map. -/
theorem pullCochain_whiskerRight_σ {X : SSet.{0}} {d : ℕ} (g : X ⟶ cocycleSpace A d) :
    pullCochain ((g ▷ Δ[1]) ≫ cocycleSpace.σ A d) cocycleSpace.gen =
      coboundary (coneCochain (pullCochain g cocycleSpace.gen)) := by
  rw [pullCochain_comp, cocycleSpace.pullCochain_σ, ← coboundary_pullCochain,
    pullCochain_whiskerRight_coneCochain]

/-- A coherent map to the spectrum of cocycles comes from the spectrum of cochains when the
cohomology of the levels of the source vanishes in the degree of the cocycles and one degree
below. -/
theorem exists_postcomp_cochainsToCocycles (f : CoherentSpectrumMap E (cocyclesFrom A m) K)
    (h₁ : ∀ n (c : (E.X n ⊗ K : SSet.{0}) _⦋m + n + 1⦌ → A), coboundary c = 0 →
      ∃ a, coboundary a = c)
    (h₂ : ∀ n (c : (E.X n ⊗ K : SSet.{0}) _⦋m + n + 2⦌ → A), coboundary c = 0 →
      ∃ a, coboundary a = c) :
    ∃ g : CoherentSpectrumMap E (cochainsFrom A m) K, g.postcomp (cochainsToCocycles A m) = f := by
  have hρ : ∀ n, (E.base n ▷ K) ≫ (toUnit _ ▷ K) = 𝟙 _ := fun n => by
    rw [← comp_whiskerRight, toUnit_unique (E.base n ≫ toUnit _) (𝟙 _), id_whiskerRight]
  have base : ∀ {X : SSet.{0}} {d : ℕ} (g : X ⟶ cocycleSpace A d),
      g = toUnit _ ≫ cocycleSpace.base A d → pullCochain g cocycleSpace.gen = 0 := fun g h => by
    rw [h, cocycleSpace.toUnit_base, cocycleSpace.pullCochain_lift]
  have hb : ∀ n, ∃ b, coboundary b = pullCochain (f.app n) cocycleSpace.gen ∧
      pullCochain (E.base n ▷ K) b = 0 := fun n =>
    exists_primitive_of_retract (hρ n)
      (h₂ n _ (cocycleSpace.coboundary_pullCochain_gen (f.app n)))
      ((pullCochain_comp _ _ _).symm.trans (base _ (f.app_base n)))
  choose b hb hb₀ using hb
  have hh : ∀ n, ∃ c, coboundary c = pullCochain (f.homotopy n) cocycleSpace.gen ∧
      pullCochain ι₀ c = pullCochain
        (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n) (fst _ _ ≫ snd _ _)) (b (n + 1)) ∧
      pullCochain ι₁ c = suspendCochain (b n) ∧
      pullCochain (((E.X n ⊗ K) ◁ (∂Δ[1]).ι) ▷ Δ[1]) c = 0 ∧
      pullCochain (E.base n ▷ K ▷ Δ[1] ▷ Δ[1]) c = 0 := fun n => by
    refine exists_primitive_homotopy (hρ n) (h₁ n) (funext fun p => ?_)
      ((pullCochain_whiskerLeft_boundary_eq_zero_iff _).2
        ⟨pullCochain_ι₀_suspendCochain _, pullCochain_ι₁_suspendCochain _⟩) (funext fun p => ?_)
      (by rw [pullCochain_whiskerRight_suspendCochain, hb₀ n, suspendCochain_zero]) _
      (cocycleSpace.coboundary_pullCochain_gen (f.homotopy n)) ?_ ?_
      ((pullCochain_comp _ _ _).symm.trans (base _ (f.homotopy_boundary n)))
      ((pullCochain_comp _ _ _).symm.trans (base _ (f.homotopy_base n)))
    · have h := congrArg (fun φ : E.X n ⊗ (∂Δ[1] : SSet.{0}) ⟶ E.X (n + 1) =>
        φ.app _ (p.1.1, p.2)) (E.σ_boundary n)
      exact (congrArg (fun x => b (n + 1) (x, p.1.2)) h).trans (congrFun (hb₀ (n + 1)) (_, p.1.2))
    · have h := congrArg (fun φ : 𝟙_ SSet.{0} ⊗ Δ[1] ⟶ E.X (n + 1) =>
        φ.app _ (p.1.1, p.2)) (E.σ_base n)
      exact (congrArg (fun x => b (n + 1) (x, p.1.2)) h).trans (congrFun (hb₀ (n + 1)) (_, p.1.2))
    · rw [coboundary_pullCochain, hb]
      exact congrArg (fun g : _ ⟶ cocycleSpace A (m + (n + 1) + 2) =>
        pullCochain g cocycleSpace.gen) (f.homotopy_zero n)
    · rw [coboundary_suspendCochain, hb]
      exact (congrArg (fun g : _ ⟶ cocycleSpace A (m + (n + 1) + 2) =>
        pullCochain g cocycleSpace.gen) (f.homotopy_one n)).trans
          (pullCochain_whiskerRight_σ (f.app n))
  choose c hc hc₀ hc₁ hcX hcY using hh
  refine ⟨{
    app := fun n => cochainMap (b n)
    app_base := fun n => ?_
    homotopy := fun n => cochainMap (c n)
    homotopy_zero := fun n => ?_
    homotopy_one := fun n => ?_
    homotopy_base := fun n => ?_
    homotopy_boundary := fun n => ?_ }, CoherentSpectrumMap.ext (funext fun n => ?_)
      (funext fun n => ?_)⟩
  · exact (comp_cochainMap _ _).trans ((congrArg cochainMap (hb₀ n)).trans
      (comp_cochainMap (toUnit _) 0).symm)
  · exact (comp_cochainMap _ _).trans ((congrArg cochainMap (hc₀ n)).trans
      (comp_cochainMap _ _).symm)
  · exact (comp_cochainMap _ _).trans ((congrArg cochainMap (hc₁ n)).trans
      (whiskerRight_cochainσ _).symm)
  · exact (comp_cochainMap _ _).trans ((congrArg cochainMap (hcY n)).trans
      (comp_cochainMap (toUnit _) 0).symm)
  · exact (comp_cochainMap _ _).trans ((congrArg cochainMap (hcX n)).trans
      (comp_cochainMap (toUnit _) 0).symm)
  · exact (cochainMap_coboundaryMap _).trans (cocycleSpace.hom_ext
      ((cocycleSpace.pullCochain_lift _ _).trans (hb n)))
  · exact (cochainMap_coboundaryMap _).trans (cocycleSpace.hom_ext
      ((cocycleSpace.pullCochain_lift _ _).trans (hc n)))

end Lifts

section Vanishing

variable (A) (m : ℕ)

/-- The spectrum of cochains is zero in the homotopy category. -/
theorem isZero_cochainsFrom : Limits.IsZero (realisationHo.obj (cochainsFrom A m)) := by
  have h : IsIso (realisationHo.map (wedge.zero (cochainsFrom A m) (cochainsFrom A m))) :=
    Localization.inverts toHomotopyCategory weakEquivalences _
      (weakEquivalences_spectrumRealisation_map_of_le _ 0 fun n _ => by
        obtain ⟨H, h₀, h₁⟩ := cofreeCochains.exists_homotopy_toUnit (A := A)
          (deg := fun _ : Unit => m + n + 1)
        exact (HigherCat.isWeakEquivalence_id _).of_homotopyClass_eq
          (HigherCat.HomotopyClass.mk_eq_of_homotopy {
            h := H
            h₀ := h₀
            h₁ := h₁
            rel := by ext _ ⟨⟨_, hy⟩, _⟩; exact hy.elim }).symm)
  rw [realisationHo_map_zero] at h
  exact (Limits.IsZero.iff_id_eq_zero _).2 (Limits.isIsoZeroSelfEquiv _ h)

variable {A m} {E : SSet.Spectrum.{0}}

/-- **Maps to the spectrum of cocycles vanish** when the cohomology of the levels of the source does,
in the degree of the cocycles and one degree below. -/
theorem eq_zero_of_exists_coboundary
    (h₁ : ∀ n (c : (E.X n) _⦋m + n + 1⦌ → A), coboundary c = 0 → ∃ a, coboundary a = c)
    (h₂ : ∀ n (c : (E.X n) _⦋m + n + 2⦌ → A), coboundary c = 0 → ∃ a, coboundary a = c)
    (u : realisationHo.obj E ⟶ realisationHo.obj (cocyclesFrom A m)) : u = 0 := by
  have key : ∀ {X : SSet.{0}} {d : ℕ},
      (∀ c : X _⦋d + 1⦌ → A, coboundary c = 0 → ∃ a, coboundary a = c) →
      ∀ c : (X ⊗ Δ[0] : SSet.{0}) _⦋d + 1⦌ → A, coboundary c = 0 → ∃ a, coboundary a = c := by
    intro X d h c hc
    let j : X ⟶ X ⊗ Δ[0] := lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    have hj : fst X Δ[0] ≫ j = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
      (by simp [j]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    obtain ⟨a, ha⟩ := h (pullCochain j c) (by rw [coboundary_pullCochain, hc, pullCochain_zero])
    exact ⟨pullCochain (fst _ _) a, by
      rw [coboundary_pullCochain, ha, ← pullCochain_comp, hj, pullCochain_id]⟩
  obtain ⟨c, rfl⟩ := (bijective_omegaHomotopyMap (isOmegaSpectrum_cocyclesFrom A m)).2 u
  induction c with | mk f =>
  obtain ⟨g, rfl⟩ :=
    exists_postcomp_cochainsToCocycles f (fun n => key (h₁ n)) (fun n => key (h₂ n))
  exact (omegaHomotopyMap_map (cochainsToCocycles A m) (SSet.π₀.mk g)).trans
    (by rw [(isZero_cochainsFrom A m).eq_of_tgt (omegaHomotopyMap (SSet.π₀.mk g)) 0,
      Limits.zero_comp])

end Vanishing

end FurtherNotions.CharacterDual
