import Canon.DefectTQFT.RelativeStateSum
import Canon.Lemmas.DefectTQFT.StateSum.VecGEnds
import Canon.Lemmas.StateSum.ModelBasis
import Canon.Lemmas.FurtherTheory.DefectTQFT.FreeLegs

/-!
# The relative state sum in other bases

The state sum of a triangulated cobordism is a matrix in bases of the state spaces of the triangles.
In other bases it is multiplied, at each of the two ends, by the change of bases of the colourings
of that end, an invertible matrix that does not depend on the cobordism.

## Main definitions

* `FurtherTheory.StateSumBases.stateSumIn`: the state sum in given bases.
* `FurtherTheory.StateSumBases.baseChange`: the change of bases of the colourings of an end.
* `FurtherTheory.StateSumBases.IsOrientedWithEnds`: the condition on the triangles of the complex.

## Main statements

* `FurtherTheory.StateSumBases.stateSumIn_eq_mul`: the change of the state sum.
* `FurtherTheory.StateSumBases.baseChange_mul_baseChange`: changes of bases are invertible.
-/

open CategoryTheory PreAbstractSimplicialComplex TensorNetwork DefectTQFT
open scoped Matrix TensorProduct

universe u v u₁ v' w'

noncomputable section

namespace FurtherTheory

namespace StateSumBases

section Network

variable {k : Type u} [Field k] {I : Type v} (M : StateSum.Model.{u, v, w'} k I)

/-- A basis of every state space, indexed by the numbers below its dimension. -/
abbrev Bases : Type (max u v w') :=
  ∀ x y z : I, Module.Basis (Fin (Module.finrank k (M.H x y z))) k (M.H x y z)

variable {M}

/-- The coordinates in the bases `b` of the vectors of the bases `b'`. -/
def coefficient (b b' : Bases M) (x y z : I) (i j : ℕ) : k :=
  if h : i < Module.finrank k (M.H x y z) ∧ j < Module.finrank k (M.H x y z) then
    (b x y z).repr (b' x y z ⟨i, h.1⟩) ⟨j, h.2⟩
  else 0

/-- The coordinates of the vectors of a basis in another basis. -/
theorem coefficient_fin (b b' : Bases M) (x y z : I) (i j : Fin (Module.finrank k (M.H x y z))) :
    coefficient b b' x y z i j = (b x y z).repr (b' x y z i) j :=
  dif_pos ⟨i.2, j.2⟩

/-- The matrices of the two changes between two bases are inverse. -/
theorem sum_coefficient (b b' : Bases M) (x y z : I)
    (i j : Fin (Module.finrank k (M.H x y z))) :
    ∑ l : Fin (Module.finrank k (M.H x y z)),
      coefficient b b' x y z i l * coefficient b' b x y z l j = if i = j then 1 else 0 := by
  simp only [coefficient_fin]
  have h := congrArg (fun v => (b' x y z).repr v j) ((b x y z).sum_repr (b' x y z i))
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self] at h
  rw [h, Finsupp.single_apply]

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

open Classical in
/-- The partition function of the tetrahedron `σ` takes a vector from its face `t`. -/
def IsInput (P : Set (Fin 4 → V)) (σ : K.OrdTetrahedron) (t : K.OrdTriangle) : Prop :=
  IsVectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P) OrdTetrahedron.face0 OrdTetrahedron.face1
    OrdTetrahedron.face2 OrdTetrahedron.face3 σ t

open Classical in
/-- The partition function of the tetrahedron `σ` has a value at its face `t`. -/
def IsOutput (P : Set (Fin 4 → V)) (σ : K.OrdTetrahedron) (t : K.OrdTriangle) : Prop :=
  IsCovectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P) OrdTetrahedron.face0
    OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t

open Classical in
/-- The sum over the states with given indices at the free triangles, in the bases `b'`, is a sum
over all states in the bases `b`, with the coordinates of the vectors and covectors given there. -/
theorem sum_prod_tetrahedronWeight {E : Type*} [Fintype E] [Fintype K.OrdTetrahedron]
    [Fintype K.OrdTriangle] {P : Set (Fin 4 → V)} (f : E ↪ K.OrdTriangle) (Q : E → Prop)
    (hv : ∀ t, (∃! σ : K.OrdTetrahedron, IsInput P σ t) ∧ (∀ e, f e = t → Q e) ∨
      (∀ σ : K.OrdTetrahedron, ¬ IsInput P σ t) ∧ ∃ e, f e = t ∧ ¬ Q e)
    (hc : ∀ t, (∃! σ : K.OrdTetrahedron, IsOutput P σ t) ∧ (∀ e, f e = t → ¬ Q e) ∨
      (∀ σ : K.OrdTetrahedron, ¬ IsOutput P σ t) ∧ ∃ e, f e = t ∧ Q e)
    (ℓ : K.OrdEdge → I) (b b' : Bases M)
    (s' : ∀ e, Fin (Module.finrank k
      (M.H (ℓ (f e).edge0) (ℓ (f e).edge1) (ℓ (f e).edge2)))) :
    ∑ s : ∀ t : K.OrdTriangle, Fin (Module.finrank k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))),
        (∏ σ : K.OrdTetrahedron, M.tetrahedronWeight b' P ℓ s σ) *
          ∏ e, (if s (f e) = s' e then 1 else 0) =
      ∑ s : ∀ t : K.OrdTriangle, Fin (Module.finrank k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))),
        (∏ σ : K.OrdTetrahedron, M.tetrahedronWeight b P ℓ s σ) *
          ∏ e, if Q e then (b _ _ _).repr (b' _ _ _ (s' e)) (s (f e)) else
              (b' _ _ _).repr (b _ _ _ (s (f e))) (s' e) := by
  have key := sum_prod_weight_mul_legWeight_eq (k := k)
    (X := fun t : K.OrdTriangle => M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (Y := fun t : K.OrdTriangle => Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))
    (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
    OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
    (fun σ => coeffForm (M.pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
      (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
    (fun σ => coeffForm (M.neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
      (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
    f Q (fun t => Module.Dual.eval k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))
    (fun e => b' _ _ _ (s' e)) (fun e => (b' _ _ _).coord (s' e))
    (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩) hv hc
    (fun t => b' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (fun t => (b' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)).coord)
    (fun t => b (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (fun t => (b (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)).coord)
    (fun t => isDualPair_coord _) (fun t => isDualPair_coord _)
  refine Eq.trans (Finset.sum_congr rfl fun s _ => congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun σ _ => ?_) (Finset.prod_congr rfl fun e _ => ?_))
    (key.trans (Finset.sum_congr rfl fun s _ => congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun σ _ => ?_) (Finset.prod_congr rfl fun e _ => ?_)))
  · unfold weight StateSum.Model.tetrahedronWeight
    by_cases h : σ.toFun ∈ P
    · rw [if_pos h, if_pos h]
      exact (coeffForm_coord _ _ _ _ _ _ _).symm
    · rw [if_neg h, if_neg h]
      exact (coeffForm_coord _ _ _ _ _ _ _).symm
  · simp only [legWeight, Module.Dual.eval_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp_all
  · unfold weight StateSum.Model.tetrahedronWeight
    by_cases h : σ.toFun ∈ P
    · rw [if_pos h, if_pos h]
      exact coeffForm_coord _ _ _ _ _ _ _
    · rw [if_neg h, if_neg h]
      exact coeffForm_coord _ _ _ _ _ _ _
  · simp only [legWeight, Module.Dual.eval_apply, Module.Basis.coord_apply]

end Network

section Ends

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w'} (S : J → {X : C // IsSimpleObject k X})

/-- A family of bases of the state spaces of the triangles with simple objects on their edges. -/
abbrev TriangleBases (k : Type u) [Field k] (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] :=
  Bases (StateSum.categoryModel k C)

variable {S}

section End

variable {V U : Type} [LinearOrder V] [Fintype V] [LinearOrder U] [Fintype U]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex U}
  {A : K.OrdEdge → Finset J} {B : L.OrdEdge → Finset J} {ι : U → V}

/-- The edge of the complex at an edge of an end. -/
def endEdge (h : Lines.IsEnd ι K L) (e : L.OrdEdge) : K.OrdEdge :=
  ⟨(ι e.1.1, ι e.1.2), h.2.1 _ _ e.2.1 e.2.2,
    by simpa [Finset.image_insert, Finset.image_singleton] using h.2.2 _ e.2.2⟩

open Classical in
/-- The change from the bases `b` to the bases `b'` for the colourings of an end, whose triangles
with `Q` carry vectors and the others covectors. -/
def baseChange (b b' : TriangleBases k C) (Q : L.OrdTriangle → Prop) :
    Matrix (Colouring k S L B) (Colouring k S L B) k := fun c d =>
  if c.1 = d.1 then ∏ᶠ t : L.OrdTriangle,
    if Q t then
      coefficient b b' (S (d.1 t.edge0).1) (S (d.1 t.edge1).1) (S (d.1 t.edge2).1) (c.2 t) (d.2 t)
    else
      coefficient b' b (S (d.1 t.edge0).1) (S (d.1 t.edge1).1) (S (d.1 t.edge2).1) (d.2 t) (c.2 t)
  else 0

/-- The restriction of a colouring whose objects on an end are given. -/
def restriction (h : Lines.IsEnd ι K L) (c : Colouring k S K A) (ℓ : ∀ e, {j // j ∈ B e})
    (hc : ∀ e, (c.1 (endEdge h e)).1 = (ℓ e).1) : Colouring k S L B :=
  ⟨ℓ, fun t => Fin.cast (by
    rw [← hc t.edge0, ← hc t.edge1, ← hc t.edge2]
    rfl) (c.2 (h.triangle t))⟩

omit [Fintype V] [Fintype U] in
/-- A colouring restricts to one of an end if this is its restriction. -/
theorem restricts_iff (h : Lines.IsEnd ι K L) (c : Colouring k S K A) (d : Colouring k S L B) :
    Restricts ι c d ↔ ∃ hc : ∀ e, (c.1 (endEdge h e)).1 = (d.1 e).1, restriction h c d.1 hc = d := by
  constructor
  · intro hr
    refine ⟨fun e => hr.1 e _ rfl, Sigma.ext rfl (heq_of_eq (funext fun t => Fin.ext ?_))⟩
    exact hr.2 t (h.triangle t) rfl
  · rintro ⟨hc, hd⟩
    refine ⟨fun e e' he => ?_, fun t t' ht => ?_⟩
    · rw [show e' = endEdge h e from Subtype.ext he]
      exact hc e
    · rw [show t' = h.triangle t from Subtype.ext ht]
      exact congrArg Fin.val (congrFun (eq_of_heq (Sigma.ext_iff.1 hd).2) t)

omit [Fintype V] in
open Classical in
/-- The sum over the colourings of an end to which a colouring restricts has one term, if any. -/
theorem sum_baseChange (h : Lines.IsEnd ι K L) (b b' : TriangleBases k C) (Q : L.OrdTriangle → Prop)
    (c : Colouring k S K A) (c' : Colouring k S L B) :
    ∑ d : Colouring k S L B, (if Restricts ι c d then baseChange b b' Q c' d else 0) =
      if ∀ e, (c.1 (endEdge h e)).1 = (c'.1 e).1 then ∏ᶠ t : L.OrdTriangle,
        if Q t then
          coefficient b b' (S (c.1 (h.triangle t).edge0).1) (S (c.1 (h.triangle t).edge1).1)
            (S (c.1 (h.triangle t).edge2).1) (c'.2 t) (c.2 (h.triangle t))
        else
          coefficient b' b (S (c.1 (h.triangle t).edge0).1) (S (c.1 (h.triangle t).edge1).1)
            (S (c.1 (h.triangle t).edge2).1) (c.2 (h.triangle t)) (c'.2 t)
      else 0 := by
  split_ifs with hc
  · rw [Finset.sum_eq_single (restriction h c c'.1 hc)]
    · refine (if_pos ((restricts_iff h c (restriction h c c'.1 hc)).2 ⟨hc, rfl⟩)).trans
        ((if_pos rfl).trans (finprod_congr fun t => ?_))
      have key (i j : ℕ) (b b' : TriangleBases k C) :
          coefficient b b' (S (c'.1 t.edge0).1) (S (c'.1 t.edge1).1) (S (c'.1 t.edge2).1) i j =
            coefficient b b' (S (c.1 (h.triangle t).edge0).1) (S (c.1 (h.triangle t).edge1).1)
              (S (c.1 (h.triangle t).edge2).1) i j := by
        rw [← hc t.edge0, ← hc t.edge1, ← hc t.edge2]
        rfl
      exact if_congr Iff.rfl (key _ _ _ _) (key _ _ _ _)
    · intro d _ hd
      refine ite_eq_right_iff.2 fun hr => if_neg fun he => hd ?_
      obtain ⟨hc', hd'⟩ := (restricts_iff h c d).1 hr
      rw [← hd']
      obtain ⟨ℓ, s⟩ := c'
      obtain ⟨ℓ', s'⟩ := d
      dsimp only at he
      subst he
      rfl
    · exact fun hn => absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun d _ => ite_eq_right_iff.2 fun hr => if_neg fun he => hc ?_
    rw [he]
    exact ((restricts_iff h c d).1 hr).1

end End

section Main

variable {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [Fintype U₀] [LinearOrder U₁]
  [Fintype U₁] {K : PreAbstractSimplicialComplex V} {A : K.OrdEdge → Finset J}
  {K₀ : PreAbstractSimplicialComplex U₀} {A₀ : K₀.OrdEdge → Finset J} {ι₀ : U₀ → V}
  {K₁ : PreAbstractSimplicialComplex U₁} {A₁ : K₁.OrdEdge → Finset J} {ι₁ : U₁ → V}

variable (S) in
open Classical in
/-- The state sum relative to the ends in the bases `b` of the state spaces. -/
def stateSumIn (b : TriangleBases k C) (J₁ : Finset J) (K : PreAbstractSimplicialComplex V)
    (A : K.OrdEdge → Finset J) (P : Set (Fin 4 → V)) (K₀ : PreAbstractSimplicialComplex U₀)
    (A₀ : K₀.OrdEdge → Finset J) (ι₀ : U₀ → V) (K₁ : PreAbstractSimplicialComplex U₁)
    (A₁ : K₁.OrdEdge → Finset J) (ι₁ : U₁ → V) :
    Matrix (Colouring k S K₁ A₁) (Colouring k S K₀ A₀) k :=
  fun c₁ c₀ => (colourDim k S J₁)⁻¹ ^ (Fintype.card V - Fintype.card U₁) *
    ∑ c : Colouring k S K A,
      if Restricts ι₀ c c₀ ∧ Restricts ι₁ c c₁ then
        (∏ᶠ σ : K.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight b P
          (fun e => S (c.1 e).1) c.2 σ) *
          ∏ᶠ e : K.OrdEdge, if ∃ e₁ : K₁.OrdEdge, e.1 = (ι₁ e₁.1.1, ι₁ e₁.1.2) then 1
            else StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)
      else 0

omit [Fintype U₀] in
/-- In Mathlib's bases this is the state sum. -/
theorem relativeStateSum_eq_stateSumIn (J₁ : Finset J) (P : Set (Fin 4 → V)) :
    relativeStateSum k S J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ =
      stateSumIn S (fun _ _ _ => Module.finBasis k _) J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ :=
  rfl

omit [Fintype U₀] [LinearOrder U₀] [LinearOrder U₁] [Fintype U₁] in
/-- A sum over the colourings is a sum over the objects of the edges and the states. -/
theorem sum_colouring (F : Colouring k S K A → k) [Fintype (∀ e, {j // j ∈ A e})]
    [∀ ℓ : ∀ e, {j // j ∈ A e}, Fintype (∀ t : K.OrdTriangle,
      Fin (Module.finrank k ((StateSum.categoryModel k C).H
        (S (ℓ t.edge0).1) (S (ℓ t.edge1).1) (S (ℓ t.edge2).1))))] :
    ∑ c, F c = ∑ ℓ : ∀ e, {j // j ∈ A e}, ∑ s, F ⟨ℓ, s⟩ := by
  have h := Fintype.sum_sigma' fun (ℓ : ∀ e, {j // j ∈ A e}) s => F ⟨ℓ, s⟩
  exact (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans h

/-- A double sum whose terms are sums of products splits. -/
theorem sum_mul_sum_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (D : k)
    (W : γ → k) (r₁ : γ → α → k) (r₀ : γ → β → k) (B₁ : α → k) (B₀ : β → k) :
    ∑ d₀, (∑ d₁, B₁ d₁ * (D * ∑ c, W c * (r₁ c d₁ * r₀ c d₀))) * B₀ d₀ =
      D * ∑ c, W c * ((∑ d₁, r₁ c d₁ * B₁ d₁) * ∑ d₀, r₀ c d₀ * B₀ d₀) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset β))]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d₁ _ =>
    Finset.sum_congr rfl fun d₀ _ => by ring

/-- The triangles of an oriented complex with two ends: each is at most once an input and at most
once an output of a tetrahedron, the inner ones are both and those of the ends one of the two. -/
structure IsOrientedWithEnds (P : Set (Fin 4 → V)) (h₀ : Lines.IsEnd ι₀ K K₀)
    (h₁ : Lines.IsEnd ι₁ K K₁) : Prop where
  disjoint : ∀ a b, ι₀ a ≠ ι₁ b
  input_unique : ∀ (t : K.OrdTriangle) (σ σ' : K.OrdTetrahedron),
    IsInput P σ t → IsInput P σ' t → σ = σ'
  output_unique : ∀ (t : K.OrdTriangle) (σ σ' : K.OrdTetrahedron),
    IsOutput P σ t → IsOutput P σ' t → σ = σ'
  inner : ∀ t : K.OrdTriangle, (∀ t₀, h₀.triangle t₀ ≠ t) → (∀ t₁, h₁.triangle t₁ ≠ t) →
    (∃ σ : K.OrdTetrahedron, IsInput P σ t) ∧ ∃ σ : K.OrdTetrahedron, IsOutput P σ t
  incoming : ∀ t, (∃ σ : K.OrdTetrahedron, IsInput P σ (h₀.triangle t)) ↔
    ¬ ∃ σ : K.OrdTetrahedron, IsOutput P σ (h₀.triangle t)
  outgoing : ∀ t, (∃ σ : K.OrdTetrahedron, IsInput P σ (h₁.triangle t)) ↔
    ¬ ∃ σ : K.OrdTetrahedron, IsOutput P σ (h₁.triangle t)

open Classical in
/-- **Change of bases.**  The state sum in the bases `b'` is the one in the bases `b` times the
changes of bases of the two ends. -/
theorem stateSumIn_eq_mul (b b' : TriangleBases k C) (J₁ : Finset J) {P : Set (Fin 4 → V)}
    {h₀ : Lines.IsEnd ι₀ K K₀} {h₁ : Lines.IsEnd ι₁ K K₁} (hP : IsOrientedWithEnds P h₀ h₁) :
    stateSumIn S b' J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ =
      baseChange b b' (fun t => ∃ σ : K.OrdTetrahedron, IsInput P σ (h₁.triangle t)) *
        stateSumIn S b J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ *
        (baseChange b b' fun t => ∃ σ : K.OrdTetrahedron, IsInput P σ (h₀.triangle t))ᵀ := by
  obtain ⟨hι, hv, hc, hin, hend₀, hend₁⟩ := hP
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  have : Finite K.OrdTetrahedron := Subtype.finite
  have : Finite K₀.OrdTriangle := Subtype.finite
  have : Finite K₁.OrdTriangle := Subtype.finite
  let _ : Fintype K.OrdEdge := Fintype.ofFinite _
  let _ : Fintype K.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype K.OrdTetrahedron := Fintype.ofFinite _
  let _ : Fintype K₀.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype K₁.OrdTriangle := Fintype.ofFinite _
  let f : K₀.OrdTriangle ⊕ K₁.OrdTriangle ↪ K.OrdTriangle :=
    ⟨Sum.elim h₀.triangle h₁.triangle, h₀.triangle_injective.sumElim h₁.triangle_injective
      fun t₀ t₁ h => hι _ _ (congrArg (fun t : K.OrdTriangle => t.1.1) h)⟩
  let Q (e : K₀.OrdTriangle ⊕ K₁.OrdTriangle) : Prop := ∃ σ : K.OrdTetrahedron, IsInput P σ (f e)
  have hend (e) : Q e ↔ ¬ ∃ σ : K.OrdTetrahedron, IsOutput P σ (f e) := by
    rcases e with t | t
    exacts [hend₀ t, hend₁ t]
  have hout (t : K.OrdTriangle) (ht : ¬ ((∃ σ : K.OrdTetrahedron, IsInput P σ t) ∧
      ∃ σ : K.OrdTetrahedron, IsOutput P σ t)) : ∃ e, f e = t := by
    by_contra hn
    push Not at hn
    exact ht (hin t (fun t₀ => hn (Sum.inl t₀)) fun t₁ => hn (Sum.inr t₁))
  have hv' (t) : (∃! σ : K.OrdTetrahedron, IsInput P σ t) ∧ (∀ e, f e = t → Q e) ∨
      (∀ σ : K.OrdTetrahedron, ¬ IsInput P σ t) ∧ ∃ e, f e = t ∧ ¬ Q e := by
    by_cases h : ∃ σ : K.OrdTetrahedron, IsInput P σ t
    · obtain ⟨σ, hσ⟩ := h
      exact Or.inl ⟨⟨σ, hσ, fun σ' h' => hv t _ _ h' hσ⟩, fun e he => ⟨σ, he ▸ hσ⟩⟩
    · obtain ⟨e, rfl⟩ := hout t fun h' => h h'.1
      exact Or.inr ⟨not_exists.1 h, e, rfl, h⟩
  have hc' (t) : (∃! σ : K.OrdTetrahedron, IsOutput P σ t) ∧ (∀ e, f e = t → ¬ Q e) ∨
      (∀ σ : K.OrdTetrahedron, ¬ IsOutput P σ t) ∧ ∃ e, f e = t ∧ Q e := by
    by_cases h : ∃ σ : K.OrdTetrahedron, IsOutput P σ t
    · obtain ⟨σ, hσ⟩ := h
      exact Or.inl ⟨⟨σ, hσ, fun σ' h' => hc t _ _ h' hσ⟩, fun e he hQ =>
        (hend e).1 hQ ⟨σ, he ▸ hσ⟩⟩
    · obtain ⟨e, rfl⟩ := hout t fun h' => h h'.2
      exact Or.inr ⟨not_exists.1 h, e, rfl, (hend e).2 h⟩
  funext c₁ c₀
  let w (b : TriangleBases k C) (c : Colouring k S K A) : k :=
    ∏ σ : K.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight b P
      (fun e => S (c.1 e).1) c.2 σ
  let E (ℓ : ∀ e, {j // j ∈ A e}) : k :=
    ∏ᶠ e : K.OrdEdge, if ∃ e₁ : K₁.OrdEdge, e.1 = (ι₁ e₁.1.1, ι₁ e₁.1.2) then 1
      else StateSum.sphericalTrace k (S (ℓ e).1 : C) (𝟙 _)
  have hL (b : TriangleBases k C) (c₁ : Colouring k S K₁ A₁) (c₀ : Colouring k S K₀ A₀) :
      stateSumIn S b J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
        (colourDim k S J₁)⁻¹ ^ (Fintype.card V - Fintype.card U₁) * ∑ c : Colouring k S K A,
          w b c * E c.1 * ((if Restricts ι₁ c c₁ then 1 else 0) *
            if Restricts ι₀ c c₀ then 1 else 0) := by
    refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
    rw [finprod_eq_prod_of_fintype]
    by_cases h : Restricts ι₀ c c₀ <;> by_cases h' : Restricts ι₁ c c₁ <;> simp [h, h', w, E]
  let B₁ (c₁ : Colouring k S K₁ A₁) := baseChange b b' (fun t => Q (Sum.inr t)) c₁
  let B₀ (c₀ : Colouring k S K₀ A₀) := baseChange b b' (fun t => Q (Sum.inl t)) c₀
  refine (hL b' c₁ c₀).trans (Eq.trans ?_ (show ∑ d₀, (∑ d₁, B₁ c₁ d₁ *
    stateSumIn S b J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ d₁ d₀) * B₀ c₀ d₀ = _ from rfl))
  simp only [hL]
  rw [sum_mul_sum_mul]
  conv_rhs => simp only [ite_mul, one_mul, zero_mul]
  simp only [B₁, B₀, sum_baseChange h₀, sum_baseChange h₁]
  refine congrArg _ ?_
  rw [sum_colouring, sum_colouring]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  by_cases hobj : (∀ e, (ℓ (endEdge h₀ e)).1 = (c₀.1 e).1) ∧ ∀ e, (ℓ (endEdge h₁ e)).1 = (c₁.1 e).1
  · obtain ⟨ho₀, ho₁⟩ := hobj
    let s' : ∀ e, Fin (Module.finrank k ((StateSum.categoryModel k C).H (S (ℓ (f e).edge0).1)
        (S (ℓ (f e).edge1).1) (S (ℓ (f e).edge2).1))) :=
      fun e => Sum.rec (fun t => Fin.cast (by
        rw [← ho₀ t.edge0, ← ho₀ t.edge1, ← ho₀ t.edge2]
        rfl) (c₀.2 t)) (fun t => Fin.cast (by
        rw [← ho₁ t.edge0, ← ho₁ t.edge1, ← ho₁ t.edge2]
        rfl) (c₁.2 t)) e
    have key := sum_prod_tetrahedronWeight f Q hv' hc' (fun e => S (ℓ e).1) b b' s'
    have hr₀ (s) : Restricts ι₀ (⟨ℓ, s⟩ : Colouring k S K A) c₀ ↔
        ∀ t, s (f (Sum.inl t)) = s' (Sum.inl t) := by
      refine ⟨fun h t => Fin.ext (h.2 t _ rfl), fun h => ⟨fun e e' he => ?_, fun t t' ht => ?_⟩⟩
      · rw [show e' = endEdge h₀ e from Subtype.ext he]
        exact ho₀ e
      · rw [show t' = h₀.triangle t from Subtype.ext ht]
        exact congrArg Fin.val (h t)
    have hr₁ (s) : Restricts ι₁ (⟨ℓ, s⟩ : Colouring k S K A) c₁ ↔
        ∀ t, s (f (Sum.inr t)) = s' (Sum.inr t) := by
      refine ⟨fun h t => Fin.ext (h.2 t _ rfl), fun h => ⟨fun e e' he => ?_, fun t t' ht => ?_⟩⟩
      · rw [show e' = endEdge h₁ e from Subtype.ext he]
        exact ho₁ e
      · rw [show t' = h₁.triangle t from Subtype.ext ht]
        exact congrArg Fin.val (h t)
    refine Eq.trans ?_ ((congrArg (· * E ℓ) key).trans ?_)
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.prod_sum_type, Finset.prod_boole, Finset.prod_boole]
      simp only [hr₀, hr₁, Finset.mem_univ, true_implies, w]
      ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [if_pos (c := ∀ e, (ℓ (endEdge h₀ e)).1 = (c₀.1 e).1) ho₀,
        if_pos (c := ∀ e, (ℓ (endEdge h₁ e)).1 = (c₁.1 e).1) ho₁, Fintype.prod_sum_type,
        finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
      rw [mul_right_comm, mul_comm (∏ t : K₀.OrdTriangle, _)]
      refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ => ?_)
        (Finset.prod_congr rfl fun t _ => ?_))
      · by_cases hq : Q (Sum.inr t)
        · exact (if_pos hq).trans
            ((coefficient_fin b b' _ _ _ (s' (Sum.inr t)) _).symm.trans (if_pos hq).symm)
        · exact (if_neg hq).trans
            ((coefficient_fin b' b _ _ _ _ (s' (Sum.inr t))).symm.trans (if_neg hq).symm)
      · by_cases hq : Q (Sum.inl t)
        · exact (if_pos hq).trans
            ((coefficient_fin b b' _ _ _ (s' (Sum.inl t)) _).symm.trans (if_pos hq).symm)
        · exact (if_neg hq).trans
            ((coefficient_fin b' b _ _ _ _ (s' (Sum.inl t))).symm.trans (if_neg hq).symm)
  · rw [not_and_or] at hobj
    refine (Finset.sum_eq_zero fun s _ => ?_).trans (Finset.sum_eq_zero fun s _ => ?_).symm
    · rcases hobj with h | h
      · rw [if_neg (c := Restricts ι₀ (⟨ℓ, s⟩ : Colouring k S K A) c₀) fun hr => h ((restricts_iff h₀ _ _).1 hr).1, mul_zero,
          mul_zero]
      · rw [if_neg (c := Restricts ι₁ (⟨ℓ, s⟩ : Colouring k S K A) c₁) fun hr => h ((restricts_iff h₁ _ _).1 hr).1, zero_mul,
          mul_zero]
    · rcases hobj with h | h
      · rw [if_neg (c := ∀ e, (ℓ (endEdge h₀ e)).1 = (c₀.1 e).1) h, mul_zero, mul_zero]
      · rw [if_neg (c := ∀ e, (ℓ (endEdge h₁ e)).1 = (c₁.1 e).1) h, zero_mul, mul_zero]

omit [Fintype V] [LinearOrder V] [Fintype U₁] [LinearOrder U₁] in
open Classical in
/-- The entries of the product of the changes of bases in the two directions. -/
theorem sum_baseChange_mul_baseChange {L : PreAbstractSimplicialComplex U₀}
    {B : L.OrdEdge → Finset J} (b b' : TriangleBases k C) (Q : L.OrdTriangle → Prop)
    (c c' : Colouring k S L B) :
    ∑ d, baseChange b b' Q c d * baseChange b' b Q d c' = if c = c' then 1 else 0 := by
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  let _ : Fintype L.OrdEdge := Fintype.ofFinite _
  let _ : Fintype L.OrdTriangle := Fintype.ofFinite _
  obtain ⟨ℓ, s⟩ := c
  obtain ⟨ℓ', s'⟩ := c'
  rw [sum_colouring]
  by_cases h : ℓ = ℓ'
  swap
  · rw [if_neg fun e => h (congrArg Sigma.fst e)]
    refine Finset.sum_eq_zero fun ℓ'' _ => Finset.sum_eq_zero fun s'' _ => ?_
    by_cases h' : ℓ = ℓ''
    · exact mul_eq_zero_of_right _ (if_neg fun h'' => h (h'.trans h''))
    · exact mul_eq_zero_of_left (if_neg h') _
  subst h
  rw [Finset.sum_eq_single ℓ (fun ℓ'' _ h => Finset.sum_eq_zero fun s'' _ =>
    mul_eq_zero_of_left (if_neg (Ne.symm h)) _) fun h => absurd (Finset.mem_univ _) h]
  let F (t : L.OrdTriangle) (i : Fin (Module.finrank k ((StateSum.categoryModel k C).H
      (S (ℓ t.edge0).1) (S (ℓ t.edge1).1) (S (ℓ t.edge2).1)))) : k :=
    (if Q t then coefficient b b' (S (ℓ t.edge0).1) (S (ℓ t.edge1).1) (S (ℓ t.edge2).1) (s t) i
      else coefficient b' b (S (ℓ t.edge0).1) (S (ℓ t.edge1).1) (S (ℓ t.edge2).1) i (s t)) *
    (if Q t then coefficient b' b (S (ℓ t.edge0).1) (S (ℓ t.edge1).1) (S (ℓ t.edge2).1) i (s' t)
      else coefficient b b' (S (ℓ t.edge0).1) (S (ℓ t.edge1).1) (S (ℓ t.edge2).1) (s' t) i)
  have key (t) : ∑ i, F t i = if s t = s' t then 1 else 0 := by
    by_cases hq : Q t
    · simp only [F, if_pos hq]
      exact sum_coefficient b b' _ _ _ _ _
    · simp only [F, if_neg hq]
      simp only [mul_comm (coefficient b' b _ _ _ _ _)]
      exact (sum_coefficient b b' _ _ _ _ _).trans (if_congr eq_comm rfl rfl)
  have hF := Finset.prod_univ_sum (fun t : L.OrdTriangle => (Finset.univ : Finset (Fin (Module.finrank k
    ((StateSum.categoryModel k C).H (S (ℓ t.edge0).1) (S (ℓ t.edge1).1) (S (ℓ t.edge2).1)))))) F
  simp only [key, Fintype.piFinset_univ, Finset.prod_boole, Finset.mem_univ, true_implies] at hF
  refine Eq.trans (Finset.sum_congr rfl fun s'' _ => ?_) (hF.symm.trans ?_)
  · refine (congrArg₂ (· * ·) (if_pos rfl) (if_pos rfl)).trans ?_
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
  · by_cases hs : s = s'
    · rw [if_pos (congrFun hs), if_pos (by rw [hs])]
    · rw [if_neg fun h => hs (funext h),
        if_neg fun h => hs (eq_of_heq (Sigma.mk.inj_iff.1 h).2)]

omit [Fintype V] [LinearOrder V] [Fintype U₁] [LinearOrder U₁] in
open Classical in
/-- The changes of bases in the two directions are inverse. -/
theorem baseChange_mul_baseChange {L : PreAbstractSimplicialComplex U₀} {B : L.OrdEdge → Finset J}
    (b b' : TriangleBases k C) (Q : L.OrdTriangle → Prop) :
    (baseChange b b' Q * baseChange b' b Q : Matrix (Colouring k S L B) (Colouring k S L B) k) =
      1 := by
  ext c c'
  rw [Matrix.mul_apply, sum_baseChange_mul_baseChange, Matrix.one_apply]

end Main

end Ends

end StateSumBases

end FurtherTheory

end
