/-
Maps between switched cubes of placed diagrams with terms and fixed degrees.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedSplit

/-!
# Maps between switched cubes

A map between the corner spaces of two cubes, given in all placed diagrams, is placed if each
component is one list of pieces in the disc, moves the degree as the two switchings ask, commutes
with the steps at the outer crossings and joins only corners whose heights differ by the degree of
the map.  Such maps compose and add, so all that is built from the steps, sections, retractions
and matchings is placed, and natural between the switched families.

* `KhovanovStudies.LasagnaBraid.IsPlacedPart`: a component, with its operations.
* `KhovanovStudies.LasagnaBraid.IsPlacedMap`: placed maps, with `comp`, `add`, `sub` and
  `isPlacedMap_crossMap`.
* `KhovanovStudies.LasagnaBraid.isPlacedMap_edge`: the parts of the differential are placed.
* `KhovanovStudies.LasagnaBraid.IsPlacedMap.isNaturalMap`: placed maps are natural.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the corner spaces are state spaces, whose instances are slow to unify

/-- The corner spaces as a module: instances for the search to find at once. -/
local instance (priority := 1100) pieceSpaceModule (P : Placed) (N : ℕ) (l : Bool)
    (o : Fin P.m → Fin 2) (x : BraidCorner) : Module (SymPoly N ℤ) (PlacedSpace P N l o x) :=
  inferInstance

/-- All corners together as a module. -/
local instance (priority := 1100) cornersModule (P : Placed) (N : ℕ) (l : Bool)
    (o : Fin P.m → Fin 2) : Module (SymPoly N ℤ) (∀ x, PlacedSpace P N l o x) :=
  inferInstance

/-- The scalars commute on all corners together. -/
local instance (priority := 1100) cornersSMulComm (P : Placed) (N : ℕ) (l : Bool)
    (o : Fin P.m → Fin 2) :
    SMulCommClass (SymPoly N ℤ) (SymPoly N ℤ) (∀ x, PlacedSpace P N l o x) :=
  inferInstance

variable {N : ℕ} {l l' l'' : Bool} {n n' : ℤ} {x y z : BraidCorner}

/-- A component in all placed diagrams with terms and a fixed degree. -/
def IsPlacedPart (l l' : Bool) (n : ℤ)
    (φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y) : Prop :=
  HasTerms (fun P o => φ P o) ∧ ∀ P, IsShiftedPart (P := P) l l' n (φ P)

namespace IsPlacedPart

variable {φ φ' : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
  {ψ : ∀ (P : Placed) o, PlacedSpace P N l' o y →ₗ[SymPoly N ℤ] PlacedSpace P N l'' o z}

/-- The zero component. -/
theorem zero : IsPlacedPart (N := N) (x := x) (y := y) l l' n fun _ _ => 0 :=
  ⟨hasTerms_zero (isPlacedWeb_corner l x) (isPlacedWeb_corner l' y), fun P =>
    ⟨fun o j v _ => Submodule.zero_mem _, fun o o' v => by
      simp only [LinearMap.zero_apply, map_zero]⟩⟩

/-- Composites. -/
theorem comp (hψ : IsPlacedPart l' l'' n' ψ) (hφ : IsPlacedPart l l' n φ) :
    IsPlacedPart l l'' (n + n') fun P o => ψ P o ∘ₗ φ P o :=
  ⟨hψ.1.comp hφ.1, fun P => (hψ.2 P).comp l (hφ.2 P)⟩

/-- Sums. -/
theorem add (hφ : IsPlacedPart l l' n φ) (hφ' : IsPlacedPart l l' n φ') :
    IsPlacedPart l l' n fun P o => φ P o + φ' P o :=
  ⟨hφ.1.add hφ'.1, fun P => ⟨fun o j v hv =>
    Submodule.add_mem _ ((hφ.2 P).1 o j v hv) ((hφ'.2 P).1 o j v hv),
    fun o o' v => by simp only [LinearMap.add_apply, map_add, (hφ.2 P).2, (hφ'.2 P).2]⟩⟩

/-- Negatives. -/
theorem neg (hφ : IsPlacedPart l l' n φ) : IsPlacedPart l l' n fun P o => -φ P o :=
  ⟨hφ.1.neg, fun P => ⟨fun o j v hv => Submodule.neg_mem _ ((hφ.2 P).1 o j v hv),
    fun o o' v => by simp only [LinearMap.neg_apply, map_neg, (hφ.2 P).2]⟩⟩

/-- Equal components. -/
theorem congr (hφ : IsPlacedPart l l' n φ) (h : ∀ P o, φ' P o = φ P o) :
    IsPlacedPart l l' n φ' := by
  rwa [show φ' = φ from funext fun P => funext (h P)]

/-- Sums over finite sets. -/
theorem sum {ι : Type*} (t : Finset ι)
    {χ : ι → ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    (h : ∀ i ∈ t, IsPlacedPart l l' n (χ i)) :
    IsPlacedPart l l' n fun P o => ∑ i ∈ t, χ i P o := by
  classical
  induction t using Finset.induction_on with
  | empty => exact zero.congr fun P o => Finset.sum_empty
  | @insert a t ha ih =>
    exact ((h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr fun P o => Finset.sum_insert ha

end IsPlacedPart

/-- A component of a map between the spaces of all corners. -/
def cornerComponent {R : Type} [CommRing R] {S S' : BraidCorner → Type}
    [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)]
    [∀ x, Module R (S' x)] (f : (∀ x, S x) →ₗ[R] ∀ y, S' y) (x y : BraidCorner) :
    S x →ₗ[R] S' y :=
  LinearMap.proj y ∘ₗ f ∘ₗ LinearMap.single R S x

/-- The component at a vector. -/
theorem cornerComponent_apply {R : Type} [CommRing R] {S S' : BraidCorner → Type}
    [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)]
    [∀ x, Module R (S' x)] (f : (∀ x, S x) →ₗ[R] ∀ y, S' y) (x y : BraidCorner) (v : S x) :
    cornerComponent f x y v = f (Pi.single x v) y :=
  rfl

/-- **Placed maps** of a degree between cubes switched by `w` and `w'`. -/
def IsPlacedMap (l l' : Bool) (w w' : Fin 3 → Bool) (d : ℤ)
    (Φ : ∀ (P : Placed) o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
      ∀ y, PlacedSpace P N l' o y) : Prop :=
  ∀ x y, (switchedHeight w' y ≠ switchedHeight w x + d →
      ∀ P o, cornerComponent (Φ P o) x y = 0) ∧
    IsPlacedPart l l' (switchedShift N w' y - switchedShift N w x)
      fun P o => cornerComponent (Φ P o) x y

variable {w w' w'' : Fin 3 → Bool} {d d' : ℤ}
  {Φ Φ' : ∀ (P : Placed) o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
    ∀ y, PlacedSpace P N l' o y}
  {Ψ : ∀ (P : Placed) o, (∀ x, PlacedSpace P N l' o x) →ₗ[SymPoly N ℤ]
    ∀ y, PlacedSpace P N l'' o y}

namespace IsPlacedMap

/-- Composites of placed maps. -/
theorem comp (hΨ : IsPlacedMap l' l'' w' w'' d' Ψ) (hΦ : IsPlacedMap l l' w w' d Φ) :
    IsPlacedMap l l'' w w'' (d + d') fun P o => Ψ P o ∘ₗ Φ P o := fun x z => by
  have e : ∀ P o, cornerComponent (Ψ P o ∘ₗ Φ P o) x z =
      ∑ y, cornerComponent (Ψ P o) y z ∘ₗ cornerComponent (Φ P o) x y := fun P o => by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply, cornerComponent_apply, LinearMap.comp_apply]
    conv_lhs => rw [← Finset.univ_sum_single (Φ P o (Pi.single x v)), map_sum, Finset.sum_apply]
    rfl
  refine ⟨fun hne P o => ?_, ?_⟩
  · rw [e]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : switchedHeight w' y = switchedHeight w x + d
    · rw [(hΨ y z).1 (by omega) P o, LinearMap.zero_comp]
    · rw [(hΦ x y).1 hy P o, LinearMap.comp_zero]
  · refine (IsPlacedPart.sum Finset.univ fun y _ => ?_).congr e
    have h := (hΨ y z).2.comp (hΦ x y).2
    rwa [sub_add_sub_comm, add_comm (switchedShift N w' y), add_sub_add_right_eq_sub] at h

/-- Sums of placed maps. -/
theorem add (hΦ : IsPlacedMap l l' w w' d Φ) (hΦ' : IsPlacedMap l l' w w' d Φ') :
    IsPlacedMap l l' w w' d fun P o => Φ P o + Φ' P o := fun x y => by
  have e : ∀ P o, cornerComponent (Φ P o + Φ' P o) x y =
      cornerComponent (Φ P o) x y + cornerComponent (Φ' P o) x y := fun _ _ => rfl
  exact ⟨fun h P o => by rw [e, (hΦ x y).1 h, (hΦ' x y).1 h, add_zero],
    ((hΦ x y).2.add (hΦ' x y).2).congr e⟩

/-- Differences of placed maps. -/
theorem sub (hΦ : IsPlacedMap l l' w w' d Φ) (hΦ' : IsPlacedMap l l' w w' d Φ') :
    IsPlacedMap l l' w w' d fun P o => Φ P o - Φ' P o := fun x y => by
  have e : ∀ P o, cornerComponent (Φ P o - Φ' P o) x y =
      cornerComponent (Φ P o) x y + -cornerComponent (Φ' P o) x y := fun P o =>
    LinearMap.ext fun v => by
      simp [cornerComponent_apply, sub_eq_add_neg]
  exact ⟨fun h P o => by rw [e, (hΦ x y).1 h, (hΦ' x y).1 h, neg_zero, add_zero],
    ((hΦ x y).2.add (hΦ' x y).2.neg).congr e⟩

/-- **Placed maps are natural** between the switched families. -/
theorem isNaturalMap (P : Placed) (hΦ : IsPlacedMap l l' w w' d Φ)
    (K : ∀ o, TwoWayCube (SymPoly N ℤ) (PlacedSpace P N l o))
    (K' : ∀ o, TwoWayCube (SymPoly N ℤ) (PlacedSpace P N l' o)) :
    StateFamily.IsNaturalMap (switchedFamily P N l K w) (switchedFamily P N l' K' w') d
      (Φ P) := by
  refine ⟨fun o x y a => ⟨fun h => LinearMap.congr_fun ((hΦ x y).1 h P o) a, fun j hj => ?_⟩,
    fun o o' a => funext fun y => ?_⟩
  · have h := ((hΦ x y).2.2 P).1 o _ a hj
    rw [show j + switchedShift N w x + (switchedShift N w' y - switchedShift N w x) =
      j + switchedShift N w' y by ring] at h
    exact h
  · have e : ∀ q (b : ∀ x, PlacedSpace P N l q x), Φ P q b y =
        ∑ x, cornerComponent (Φ P q) x y (b x) := fun q b => by
      conv_lhs => rw [← Finset.univ_sum_single b, map_sum, Finset.sum_apply]
      rfl
    have es : ∀ {l : Bool} (b : ∀ x, PlacedSpace P N l o x) x,
        (cubeFamily P.uncoloured P.split (braidThree l) N ℤ).step o o' b x =
          cubeStep P.uncoloured P.split (braidThree l) N ℤ o o' x (b x) := fun b x => by
      rfl
    show Φ P o' ((cubeFamily P.uncoloured P.split (braidThree l) N ℤ).step o o' a) y =
      (cubeFamily P.uncoloured P.split (braidThree l') N ℤ).step o o' (Φ P o a) y
    rw [e, es, e, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [es, ((hΦ x y).2.2 P).2]

end IsPlacedMap

/-- **Maps given by placed components are placed.** -/
theorem isPlacedMap_crossMap
    {e : ∀ (P : Placed) o x y, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    (h : ∀ x y, (∀ P o, e P o x y = 0) ∨ (switchedHeight w' y = switchedHeight w x + d ∧
      IsPlacedPart l l' (switchedShift N w' y - switchedShift N w x) fun P o => e P o x y)) :
    IsPlacedMap l l' w w' d fun P o => crossMap (e P o) := fun x y => by
  have he : ∀ P o, cornerComponent (crossMap (e P o)) x y = e P o x y := fun P o =>
    LinearMap.ext fun v => crossMap_single (e P o) x v y
  refine ⟨fun hne P o => ?_, ?_⟩
  · rcases h x y with h0 | ⟨hd, -⟩
    · rw [he, h0]
    · exact absurd hd hne
  · rcases h x y with h0 | ⟨-, hp⟩
    · exact IsPlacedPart.zero.congr fun P o => (he P o).trans (h0 P o)
    · exact hp.congr he

/-- The degrees and shifts at the ends of an edge. -/
theorem switched_drop {i : Fin 3} (h : IsDrop i x y) :
    switchedHeight w x = switchedHeight w y + (if w i then 1 else -1) ∧
      switchedShift N w x = switchedShift N w y + (if w i then 2 else 0) := by
  obtain ⟨hx, hy, he⟩ := h
  have key : ∀ j, ((x.mask j : Fin 2) : ℤ) =
      ((y.mask j : Fin 2) : ℤ) + if j = i then 1 else 0 := fun j => by
    by_cases hj : j = i
    · subst hj
      simp [hx, hy]
    · simp [hj, he j hj]
  simp only [switchedHeight, switchedShift, key]
  constructor
  · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> ring
  · have e : ∀ j, (if w j then (N : ℤ) - 1 + (((y.mask j : Fin 2) : ℤ) + if j = i then 1 else 0)
        else 0) = (if w j then (N : ℤ) - 1 + ((y.mask j : Fin 2) : ℤ) else 0) +
          if j = i then (if w j then 1 else 0) else 0 := fun j => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i), mul_add]
    split_ifs <;> ring

/-- **The part of the differential at a crossing is placed.** -/
theorem isPlacedMap_edge (l : Bool) (i : Fin 3) (s : Bool) (hs : w i = s) :
    IsPlacedMap (N := N) l l w w 1 fun P o => (placedCube P N l o).edge i s := by
  refine isPlacedMap_crossMap fun x y => ?_
  subst hs
  have sign : ∀ {n : ℤ} {φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ]
      PlacedSpace P N l o y}, IsPlacedPart l l n φ →
      IsPlacedPart l l n fun P o => cornerSign i x • φ P o := fun hφ => by
    rcases (show ∀ i x, cornerSign i x = 1 ∨ cornerSign i x = -1 by decide) i x with e | e
    · exact hφ.congr fun P o => by rw [e, one_smul]
    · exact hφ.neg.congr fun P o => by rw [e, neg_smul, one_smul]
  cases hw : w i
  · by_cases h : IsDrop i x y
    · obtain ⟨hh, hq⟩ := switched_drop (N := N) (w := w) h
      simp only [hw, Bool.false_eq_true, if_false] at hh hq
      refine .inr ⟨by omega, ?_⟩
      rw [show switchedShift N w y - switchedShift N w x = 0 by omega]
      refine (sign ⟨hasTerms_down l h, fun P =>
        isShiftedPart_of_isNaturalPart l (isNaturalPart_cubeMap N ℤ (P.isPositive_three l) h)⟩).congr
          fun P o => ?_
      rw [TwoWayCube.edgeEntry, if_neg Bool.false_ne_true, dif_pos h]
    · exact .inl fun P o => by rw [TwoWayCube.edgeEntry, if_neg Bool.false_ne_true, dif_neg h]
  · by_cases h : IsDrop i y x
    · obtain ⟨hh, hq⟩ := switched_drop (N := N) (w := w) h
      simp only [hw, if_true] at hh hq
      refine .inr ⟨by omega, ?_⟩
      rw [show switchedShift N w y - switchedShift N w x = 2 by omega]
      refine (sign ⟨hasTerms_up l h, fun P => isShiftedPart_up l h⟩).congr fun P o => ?_
      rw [TwoWayCube.edgeEntry, if_pos rfl, dif_pos h]
    · exact .inl fun P o => by rw [TwoWayCube.edgeEntry, if_pos rfl, dif_neg h]

end KhovanovStudies.LasagnaBraid

end
