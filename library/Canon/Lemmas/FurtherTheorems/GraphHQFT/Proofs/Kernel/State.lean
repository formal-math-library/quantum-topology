/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Union

/-!
# What a state of a frame tells

A state of a frame tells the labels and the states of the triangles of the frame and the slits at
the marked points.  The names of the triangles and of the summands do not matter.

## Main definitions

* `FurtherTheorems.GraphHQFT.Frame.graph`: the triangles with their labels and states and the marked
  points with their slits.

## Main results

* `FurtherTheorems.GraphHQFT.Frame.isCopy`, `isUnion`: states that tell the same as another state, or
  as two states of frames of two parts of the surface.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

/-- Slits with the same colour. -/
theorem SlitMap.eq_ofIso {A A' : γ.GCentre} {m : SlitMap R A} {m' : SlitMap R A'}
    (h : (⟨A, m⟩ : Σ A : γ.GCentre, SlitMap R A) = ⟨A', m'⟩) (e : A' = A) :
    m' = m.ofIso (eqToIso e) := by
  subst e
  obtain rfl := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg₂ (SlitMap.mk m.hi m.lo) (Category.id_comp _).symm (Category.comp_id _).symm

theorem SlitMap.mk_ofIso {A A' : γ.GCentre} (m : SlitMap R A') (e : A = A') :
    (⟨A, m.ofIso (eqToIso e)⟩ : Σ A : γ.GCentre, SlitMap R A) = ⟨A', m⟩ := by
  subst e
  exact congrArg _ (m.eq_ofIso rfl rfl).symm

variable {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N L : LabelledSurface S φ}

namespace Frame

section

variable (F : Frame L R) (r : F.State) {Y : Type} (i : L.M → Y)

/-- A triangle with its labels and its state, carried along by a map. -/
def cell (t : F.Tri) : (stdSimplex ℝ (Fin 3) → Y) × (Fin 3 → R.Label) × ℕ :=
  (fun q => i (F.tri t q), r.1.label t, r.1.state t)

/-- A marked point with the slit of the chosen summand, carried along by a map. -/
def slit (b : Fin L.marks) : Y × Σ A : γ.GCentre, SlitMap R A :=
  (i (L.tile b (1 / 2, 0)), ⟨L.colour b, splitMap (F.split b) (r.2 b)⟩)

/-- **What a state tells**: the triangles with their labels and states, and the marked points with
their slits. -/
def graph : Set ((stdSimplex ℝ (Fin 3) → Y) × (Fin 3 → R.Label) × ℕ) ×
    Set (Y × Σ A : γ.GCentre, SlitMap R A) :=
  (range (F.cell r i), range (F.slit r i))

end

variable {f : Frame M R} {g : Frame N R} {F : Frame L R} {s : f.State} {t : g.State} {r : F.State}
  {i : M.M → L.M} {j : N.M → L.M}

theorem match_of_eq {a : f.Tri} {b : F.Tri} (h : F.cell r id b = f.cell s i a) :
    Colouring.Match i s.1 r.1 a b :=
  ⟨congrFun (congrArg Prod.fst h), congrArg (fun c => c.2.1) h, congrArg (fun c => c.2.2) h⟩

theorem exists_match (h : f.graph s i ≤ F.graph r id) (a : f.Tri) :
    ∃ b, Colouring.Match i s.1 r.1 a b :=
  (show range (f.cell s i) ⊆ range (F.cell r id) from h.1) (mem_range_self a) |>.imp
    fun _ => match_of_eq

/-- The slits at a marked point. -/
theorem slit_eq (h : f.graph s i ≤ F.graph r id) {a : Fin M.marks} {b : Fin L.marks}
    (hb : L.tile b (1 / 2, 0) = i (M.tile a (1 / 2, 0))) :
    (F.slit r id b).2 = (f.slit s i a).2 := by
  obtain ⟨b', e⟩ := (show range (f.slit s i) ⊆ range (F.slit r id) from h.2) (mem_range_self a)
  obtain rfl : b' = b := L.injective_mark ((congrArg Prod.fst e).trans hb.symm)
  exact congrArg Prod.snd e

/-- A state that tells the same as two states of frames of parts of the surface. -/
theorem isUnion (h : F.graph r id = f.graph s i ⊔ g.graph t j) :
    Colouring.IsUnion i j s.1 t.1 r.1 where
  exists_left := exists_match (le_sup_left.trans h.ge)
  exists_right := exists_match (le_sup_right.trans h.ge)
  match_or b := ((congrArg Prod.fst h).subset (mem_range_self b)).imp
    (fun ⟨a, e⟩ => ⟨a, match_of_eq e.symm⟩) fun ⟨a, e⟩ => ⟨a, match_of_eq e.symm⟩

/-- A state that tells the same as another one. -/
theorem isCopy (h : F.graph r id = f.graph s i) : Colouring.IsCopy i s.1 r.1 :=
  ⟨exists_match h.ge, fun b => ((congrArg Prod.fst h).subset (mem_range_self b)).imp
    fun _ e => match_of_eq e.symm⟩

end Frame

end FurtherTheorems.GraphHQFT

end
