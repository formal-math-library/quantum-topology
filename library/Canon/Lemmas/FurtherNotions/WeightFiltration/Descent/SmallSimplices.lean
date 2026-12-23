/-
Families of small singular simplices of the levels of a semi-simplicial space, with their cones.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Diagonal
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Exactness
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.FilteredType
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.SmallCones

/-!
# Small simplices

The singular simplices of a space have a filter, that of the small ones, whose points are near.
So the singular simplices of the levels of an augmented semi-simplicial space are semi-simplicial in
two directions in the category of filtered types.  A map from a filtered type is a family of
simplices that get small; if the levels have small cones, such families have cones, with a family of
vertices that only depends on the family up to families of points that get near.

## Main definitions

* `FurtherNotions.WeightFiltration.smallSimplices`: the filter of small simplices.
* `FurtherNotions.WeightFiltration.simplexObject`: the simplices of a semi-simplicial space.
* `FurtherNotions.WeightFiltration.nearSetoid`: families of points that get near.
* `FurtherNotions.WeightFiltration.simplexCones`: the cones.
-/

open AlgebraicTopology CategoryTheory Filter Simplicial SingularSimplex TopologicalSpace Topology
open Set (diagonal)

namespace FurtherNotions.WeightFiltration

section Filter

variable (T : Type) [TopologicalSpace T] (q : ℕ)

/-- The filter of the small singular simplices. -/
def smallSimplices : Filter ((TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌) :=
  (𝓝ˢ (diagonal T)).lift' fun V => {σ | ∀ s t, (toMap σ s, toMap σ t) ∈ V}

variable {T q}

/-- A property holds for small simplices if it holds for the simplices whose points are near. -/
theorem eventually_smallSimplices {P : (TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌ → Prop} :
    (∀ᶠ σ in smallSimplices T q, P σ) ↔
      ∃ V ∈ 𝓝ˢ (diagonal T), ∀ σ, (∀ s t, (toMap σ s, toMap σ t) ∈ V) → P σ := by
  have h : Monotone fun V : Set (T × T) => {σ : (TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌ |
      ∀ s t, (toMap σ s, toMap σ t) ∈ V} := fun _ _ h _ hσ s t => h (hσ s t)
  exact mem_lift'_sets h

/-- A family of simplices gets small if its points get near. -/
theorem tendsto_smallSimplices {ι : Type*} {L : Filter ι}
    {f : ι → (TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌} :
    Tendsto f L (smallSimplices T q) ↔
      ∀ V ∈ 𝓝ˢ (diagonal T), ∀ᶠ i in L, ∀ s t, (toMap (f i) s, toMap (f i) t) ∈ V :=
  tendsto_lift'

/-- The singular simplices as a filtered type. -/
abbrev simplices (T : Type) [TopologicalSpace T] (q : ℕ) : FilteredType :=
  ⟨(TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌, smallSimplices T q⟩

/-- The faces of small simplices are small. -/
theorem tendsto_δ (i : Fin (q + 2)) :
    Tendsto ((TopCat.toSSet.obj (TopCat.of T)).δ i) (smallSimplices T (q + 1))
      (smallSimplices T q) :=
  tendsto_smallSimplices.2 fun V hV => eventually_smallSimplices.2 ⟨V, hV, fun σ hσ s t => by
    rw [toMap_δ_apply, toMap_δ_apply]
    exact hσ _ _⟩

/-- The images of small simplices are small. -/
theorem tendsto_singularSimplexMap {T' : Type} [TopologicalSpace T'] (f : C(T, T')) :
    Tendsto (singularSimplexMap q f) (smallSimplices T q) (smallSimplices T' q) :=
  tendsto_smallSimplices.2 fun _ hV => eventually_smallSimplices.2
    ⟨_, tendsto_nhdsSet_diagonal f.continuous hV, fun _ hσ => hσ⟩

end Filter

section Near

variable {ι : Type} (L : Filter ι) (T : Type) [TopologicalSpace T] [MetrizableSpace T]

/-- Two families of points get near along a filter. -/
def nearSetoid : Setoid (ι → T) where
  r u v := ∀ V ∈ 𝓝ˢ (diagonal T), ∀ᶠ i in L, (u i, v i) ∈ V
  iseqv :=
    { refl := fun u V hV => Eventually.of_forall fun i =>
        subset_of_mem_nhdsSet hV (Set.mem_diagonal (u i))
      symm := fun h V hV => h _ (tendsto_swap_nhdsSet_diagonal hV)
      trans := fun {u v w} h h' V hV => by
        obtain ⟨W, hW, hWV⟩ := exists_trans_nhdsSet_diagonal hV
        filter_upwards [h W hW, h' W hW] with i hi hi'
        exact hWV _ _ _ hi hi' }

end Near

section Object

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}

/-- The small singular simplices of an augmented semi-simplicial space. -/
noncomputable def simplexObject (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x)) : BiObject FilteredType where
  obj p q := simplices (Y p) q
  hface p q i := FilteredType.ofFun (singularSimplexMap q (d p i)) (tendsto_singularSimplexMap _)
  vface p q j := FilteredType.ofFun _ (tendsto_δ j)
  hface_hface p q i j hij := by
    rw [FilteredType.ofFun_comp, FilteredType.ofFun_comp, FilteredType.ofFun_eq_iff]
    exact Eventually.of_forall fun σ => ext_toMap fun s => hd p i j hij _
  vface_vface p q i j hij := by
    rw [FilteredType.ofFun_comp, FilteredType.ofFun_comp, FilteredType.ofFun_eq_iff]
    exact Eventually.of_forall fun σ => SSet.δ_comp_δ_apply (S := TopCat.toSSet.obj _) hij σ
  hface_vface p q i j := by
    rw [FilteredType.ofFun_comp, FilteredType.ofFun_comp, FilteredType.ofFun_eq_iff]
    exact Eventually.of_forall fun σ => δ_singularSimplexMap q (d p i) j σ

end Object

section Cones

variable {T : Type} [TopologicalSpace T] [MetrizableSpace T] {q : ℕ} {X : FilteredType}

/-- The class of the families of points near a family of small simplices. -/
noncomputable def nearClass (b : X ⟶ simplices T q) : Quotient (nearSetoid X.filter T) :=
  b.1.liftOn (fun f => ⟦fun i => toMap (f i) (stdSimplex.vertex 0)⟧) fun _ _ h =>
    Quotient.sound fun _ hV => h.mono fun _ hi =>
      subset_of_mem_nhdsSet hV (congrArg (fun σ => toMap σ (stdSimplex.vertex 0)) hi)

/-- A family of points with a given class is near the simplices. -/
theorem eventually_near (f : X.carrier → (simplices T q).carrier)
    (hf : Tendsto f X.filter (smallSimplices T q)) {u : X.carrier → T}
    (hu : ⟦u⟧ = nearClass (FilteredType.ofFun f hf)) {V : Set (T × T)} (hV : V ∈ 𝓝ˢ (diagonal T)) :
    ∀ᶠ i in X.filter, ∀ s, (toMap (f i) s, u i) ∈ V := by
  obtain ⟨W, hW, hWV⟩ := exists_trans_nhdsSet_diagonal hV
  filter_upwards [(nearSetoid X.filter T).symm (Quotient.exact hu) W hW,
    tendsto_smallSimplices.1 hf W hW] with i hi hi' s
  exact hWV _ _ _ (hi' s (stdSimplex.vertex 0)) hi

/-- The class of a family of small simplices is that of any families of their points. -/
theorem nearClass_eq_of_mem {q' : ℕ} (f : X.carrier → (simplices T q).carrier)
    (hf : Tendsto f X.filter (smallSimplices T q)) (g : X.carrier → (simplices T q').carrier)
    (hg : Tendsto g X.filter (smallSimplices T q'))
    (h : ∀ i, ∃ s, toMap (f i) s = toMap (g i) (stdSimplex.vertex 0)) :
    nearClass (FilteredType.ofFun g hg) = nearClass (FilteredType.ofFun f hf) :=
  Quotient.sound fun V hV => by
    filter_upwards [tendsto_smallSimplices.1 hf V hV] with i hi
    obtain ⟨s, hs⟩ := h i
    rw [← hs]
    exact hi _ _

/-- A family of points with a given class. -/
noncomputable def familyVertex (x : Quotient (nearSetoid X.filter T)) : X ⟶ simplices T 0 :=
  FilteredType.ofFun (Y := simplices T 0) (fun i => vertexAt (x.out i))
    (tendsto_smallSimplices.2 fun _ hV => Eventually.of_forall fun _ s t =>
      subset_of_mem_nhdsSet hV (congrArg (toMap _) (Subsingleton.elim s t)))

/-- The class of a family that represents a class. -/
theorem nearClass_familyVertex (x : Quotient (nearSetoid X.filter T)) :
    nearClass (familyVertex x) = x :=
  x.out_eq

variable (K : SmallCones (Set.univ : Set T))

/-- The simplices of a family are near the vertices of their cones. -/
theorem eventually_mem_near (f : X.carrier → (simplices T q).carrier)
    (hf : Tendsto f X.filter (smallSimplices T q)) : ∀ᶠ i in X.filter, ∀ s,
      (toMap (f i) s, (nearClass (FilteredType.ofFun f hf)).out i) ∈ K.near :=
  eventually_near f hf (Quotient.out_eq _)
    (mem_nhdsSet_diagonal_iff.2 fun b => K.near_mem b trivial)

/-- The cone over a family of small simplices. -/
noncomputable def familyCone (b : X ⟶ simplices T q) : X ⟶ simplices T (q + 1) :=
  ⟨Germ.map₂ (K.cone q) ((nearClass b).out : X.carrier → T) b.1, by
    obtain ⟨f, hf, rfl⟩ := FilteredType.exists_ofFun b
    refine tendsto_smallSimplices.2 fun V hV => ?_
    obtain ⟨W, hW, hWV⟩ := exists_trans_nhdsSet_diagonal hV
    obtain ⟨N, hN, h⟩ := K.small (W ∩ Prod.swap ⁻¹' W)
      (mem_nhdsSet_diagonal_iff.1 (inter_mem hW (tendsto_swap_nhdsSet_diagonal hW)))
    filter_upwards [eventually_near f hf (Quotient.out_eq _)
      (mem_nhdsSet_diagonal_iff.2 fun b => hN b trivial)] with i hi s t
    exact hWV _ _ _ (h q _ _ hi s).1 (h q _ _ hi t).2⟩

/-- The cone over the family of a function, as a function. -/
theorem familyCone_ofFun (f : X.carrier → (simplices T q).carrier)
    (hf : Tendsto f X.filter (smallSimplices T q)) :
    ∃ hg, familyCone K (FilteredType.ofFun f hf) = FilteredType.ofFun (Y := simplices T (q + 1))
      (fun i => K.cone q ((nearClass (FilteredType.ofFun f hf)).out i) (f i)) hg :=
  ⟨(familyCone K (FilteredType.ofFun f hf)).2, rfl⟩

/-- The face of a cone opposite its vertex is its base. -/
theorem familyCone_comp_δ_zero (b : X ⟶ simplices T q) :
    familyCone K b ≫ FilteredType.ofFun (Y := simplices T q) _ (tendsto_δ 0) = b := by
  obtain ⟨f, hf, rfl⟩ := FilteredType.exists_ofFun b
  obtain ⟨hg, h⟩ := familyCone_ofFun K f hf
  rw [h, FilteredType.ofFun_comp, FilteredType.ofFun_eq_iff]
  filter_upwards [eventually_mem_near K f hf] with i hi
  exact K.δ_zero q _ _ hi

/-- The other end of the cone over a point is its vertex. -/
theorem familyCone_comp_δ_one (b : X ⟶ simplices T 0) :
    familyCone K b ≫ FilteredType.ofFun (Y := simplices T 0) _ (tendsto_δ 1) =
      familyVertex (nearClass b) := by
  obtain ⟨f, hf, rfl⟩ := FilteredType.exists_ofFun b
  obtain ⟨hg, h⟩ := familyCone_ofFun K f hf
  rw [h, FilteredType.ofFun_comp, familyVertex, FilteredType.ofFun_eq_iff]
  filter_upwards [eventually_mem_near K f hf] with i hi
  exact K.δ_one _ _ hi

/-- The other faces of a cone are the cones over the faces. -/
theorem familyCone_comp_δ_succ (b : X ⟶ simplices T (q + 1)) (j : Fin (q + 2)) :
    familyCone K b ≫ FilteredType.ofFun (Y := simplices T (q + 1)) _ (tendsto_δ j.succ) =
      familyCone K (b ≫ FilteredType.ofFun (Y := simplices T q) _ (tendsto_δ j)) := by
  obtain ⟨f, hf, rfl⟩ := FilteredType.exists_ofFun b
  obtain ⟨hg, h⟩ := familyCone_ofFun K f hf
  obtain ⟨hg', h'⟩ := familyCone_ofFun K _ ((tendsto_δ j).comp hf)
  have hc : nearClass (FilteredType.ofFun (Y := simplices T q) _ ((tendsto_δ j).comp hf)) =
      nearClass (FilteredType.ofFun f hf) :=
    nearClass_eq_of_mem f hf _ _ fun i => ⟨_, (toMap_δ_apply _ _ _).symm⟩
  rw [h, FilteredType.ofFun_comp, FilteredType.ofFun_comp, h', FilteredType.ofFun_eq_iff]
  filter_upwards [eventually_mem_near K f hf] with i hi
  rw [hc]
  exact K.δ_succ q _ _ j hi

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)] [∀ p, MetrizableSpace (Y p)]
  {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}

/-- **Cones over families of small simplices** of the levels of a semi-simplicial space. -/
noncomputable def simplexCones (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    (K : ∀ p, SmallCones (Set.univ : Set (Y p))) (X : FilteredType) :
    (simplexObject hd).Cones X where
  Q p := Quotient (nearSetoid X.filter (Y p))
  face p i := Quotient.map (fun u k => d p i (u k)) fun _ _ h _ hV =>
    h _ (tendsto_nhdsSet_diagonal (d p i).continuous hV)
  cls _ b := nearClass b
  rep p x := familyVertex x
  cone p _ b := familyCone (K p) b
  cls_rep p x := nearClass_familyVertex x
  cls_hface p i b := by
    obtain ⟨f, hf, rfl⟩ := FilteredType.exists_ofFun b
    rfl
  cls_vface p b := by
    obtain ⟨f, hf, rfl⟩ := FilteredType.exists_ofFun b
    refine (nearClass_eq_of_mem f hf _ _ fun i => ⟨_, (toMap_δ_apply _ _ _).symm⟩).trans
      (nearClass_eq_of_mem f hf _ _ fun i => ⟨_, (toMap_δ_apply _ _ _).symm⟩).symm
  cone_vface_zero p _ b := familyCone_comp_δ_zero (K p) b
  cone_vface_one p b := familyCone_comp_δ_one (K p) b
  cone_vface_succ p _ b j := familyCone_comp_δ_succ (K p) b j

end Cones

end FurtherNotions.WeightFiltration
