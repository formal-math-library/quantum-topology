/-
The maps of monopole Floer homology which belong to four-manifolds with spin-c structures, with
their laws.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures

/-!
# Maps of bordisms

A spin-c structure on a bordism belongs to a map between the chains of monopole Floer theory of its
ends.  The structure `Values` lists what the theorems on closed three-manifolds need of these maps.

The sign of the map depends on an orientation which belongs to the bordism and not to its spin-c
structure.  So each law holds up to one sign for all spin-c structures.  Two structures on the parts
of a composite may be those of infinitely many structures on the whole, which differ by line bundles
that are trivial on the parts.  All but finitely many of these belong to maps which are zero on
homology.

## Main definitions

* `FurtherProofs.MonopoleKnot.AgreeOnHomology`: maps of chains with the same effect on homology.
* `FurtherProofs.MonopoleKnot.restrictFirst`: maps of chains of one more datum with one generator.
* `FurtherProofs.MonopoleKnot.Values`: the maps and their laws.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The maps `f` and `g` of chains have the same effect on homology. -/
def AgreeOnHomology {A B : Type*} [AddCommGroup A] [AddCommGroup B] (d : Module.End ℤ A)
    (d' : Module.End ℤ B) (f g : A →ₗ[ℤ] B) : Prop :=
  ∀ a, d a = 0 → f a - g a ∈ LinearMap.range d'

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {K : FramedSlice}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {D : K.FloerData}

/-- The data of one more slice, which comes first. -/
abbrev consData (D : K.FloerData) (N : ∀ i, (Y i).FloerData) :
    ∀ i, (Fin.cons (α := fun _ => FramedSlice) K Y i).FloerData :=
  Fin.cons (α := fun i => (Fin.cons (α := fun _ => FramedSlice) K Y i).FloerData) D N

/-- The part of a map of chains where the first generator is `s` before and after. -/
def restrictFirst (s : D.CriticalClass) (f : Chains (consData D N) →ₗ[ℤ] Chains (consData D N')) :
    Chains N →ₗ[ℤ] Chains N' :=
  Finsupp.lcomapDomain (Fin.cons (α := fun i => (consData D N' i).CriticalClass) s)
      (Fin.cons_right_injective _) ∘ₗ f ∘ₗ
    Finsupp.lmapDomain ℤ ℤ (Fin.cons (α := fun i => (consData D N i).CriticalClass) s)

/-- The maps of bordisms with spin-c structures, and their laws. -/
structure Values where
  /-- The map of chains. -/
  value : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X : Bordism Y Y'}
    {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}, X.Structure N N' →
    Chains N →ₗ[ℤ] Chains N'
  /-- The square of the differential is zero. -/
  boundary_comp_boundary : ∀ {m : ℕ} {Y : Fin m → FramedSlice} (N : ∀ i, (Y i).FloerData),
    boundary N ∘ₗ boundary N = 0
  /-- The maps commute with the differentials, up to the sign. -/
  boundary_comp_value : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    (X : Bordism Y Y'), ∃ ε : ℤˣ, ∀ {N N'} (S : X.Structure N N'),
      boundary N' ∘ₗ value S = ε • value S ∘ₗ boundary N
  /-- The map of a cylinder is the identity. -/
  value_isCylinder : ∀ {m : ℕ} {Y : Fin m → FramedSlice} {X : Bordism Y Y} {c}, X.IsCylinder c →
    ∃ ε : ℤˣ, ∀ {N} (S : X.Structure N N),
      AgreeOnHomology (boundary N) (boundary N) (value S) (ε • LinearMap.id)
  /-- The map does not depend on the metric between the ends. -/
  value_isDiffeomorphism : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {X X' : Bordism Y Y'} {j}, X.IsDiffeomorphism X' j → ∃ ε : ℤˣ, ∀ {N N'}
      (S : X.Structure N N') (S' : X'.Structure N N'), S.bundle.AgreesAlong S'.bundle j →
        AgreeOnHomology (boundary N) (boundary N') (value S) (ε • value S')
  /-- The product of the maps of two parts is the sum over the structures which restrict to those of
  the parts. -/
  value_isComposite : ∀ {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
    {Y'' : Fin n → FramedSlice} {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''} {j j'},
    X.IsComposite L R j j' → ∃ ε : ℤˣ, ∀ {N N' N''} (S₁ : L.Structure N N')
      (S₂ : R.Structure N' N''), ∃ (k : ℕ) (S : Fin k → X.Structure N N''),
        (∀ a, (S a).IsComposedOf S₁ S₂ j j') ∧ (Pairwise fun a b => ¬(S a).IsEquiv (S b)) ∧
        AgreeOnHomology (boundary N) (boundary N'') (∑ a, value (S a))
          (ε • value S₂ ∘ₗ value S₁) ∧
        ∀ S' : X.Structure N N'', S'.IsComposedOf S₁ S₂ j j' → (∀ a, ¬S'.IsEquiv (S a)) →
          AgreeOnHomology (boundary N) (boundary N'') (value S') 0
  /-- The same if two ends of one bordism are joined, and there is one critical class `s`.  Here the
  sign may depend on the structures of the parts. -/
  value_isClosure : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {K : FramedSlice} {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
    {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {j j'}, X.IsClosure L R j j' →
    ∀ {D : K.FloerData} {N N'} (s : D.CriticalClass), (∀ a, a = s) →
      ∀ (S₁ : L.Structure (consData D N) (consData D N'))
        (S₂ : R.Structure (fun _ => D) fun _ => D),
        ∃ (ε : ℤˣ) (k : ℕ) (S : Fin k → X.Structure N N'),
          (∀ a, (S a).IsComposedOf S₁ S₂ j j') ∧ (Pairwise fun a b => ¬(S a).IsEquiv (S b)) ∧
          AgreeOnHomology (boundary N) (boundary N') (∑ a, value (S a))
            ((ε * value S₂ (Finsupp.single (fun _ => s) 1) fun _ => s) •
              restrictFirst s (value S₁)) ∧
          ∀ S' : X.Structure N N', S'.IsComposedOf S₁ S₂ j j' → (∀ a, ¬S'.IsEquiv (S a)) →
            AgreeOnHomology (boundary N) (boundary N') (value S') 0
  /-- The map is zero if there are no critical points on one of the necks. -/
  value_eq_zero : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {K : FramedSlice} {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
    {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {j j'}, X.IsClosure L R j j' →
    ∀ {D D' : K.FloerData}, IsEmpty D.CriticalClass ∨ IsEmpty D'.CriticalClass →
      ∀ {N N'} {S : X.Structure N N'} {S₁ : L.Structure (consData D N) (consData D' N')}
        {S₂ : R.Structure (fun _ => D') fun _ => D}, S.IsComposedOf S₁ S₂ j j' →
          AgreeOnHomology (boundary N) (boundary N') (value S) 0

end FurtherProofs.MonopoleKnot
