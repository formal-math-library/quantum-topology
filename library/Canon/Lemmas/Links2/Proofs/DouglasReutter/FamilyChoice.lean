import Canon.Lemmas.DouglasReutter.Locality.FromIdentities
import Canon.Lemmas.DouglasReutter.Moves.Contraction

/-!
# Choices of representatives with given families

The local identities of the state sum of Douglas and Reutter concern complete choices of simple
objects for the edges and of simple 1-morphisms for the triangles, while the identities of the
bistellar moves concern complete families for single edges and triangles.  Given families are part
of a complete choice, and the sum over the labels of an edge or a triangle can be taken along them.

## Main results

* `Published2.Links.BistellarMove.exists_choice`: a complete choice with given families.
* `Published2.Links.BistellarMove.complexSum_insert_edge`, `complexSum_insert_tri`: the sums along
  the families.
-/

open CategoryTheory Bicategory SemistrictMonoidal DouglasReutter DouglasReutter.Locality
open Function Set
open DouglasReutter.Moves (ObjectFamily HomFamily)

universe w' w v u

namespace Published2.Links.BistellarMove

/-- Given values of a family of nonempty types at distinct places extend to the whole family. -/
theorem exists_forall_eq {α ι : Type*} {P : α → Type*} [∀ a, Nonempty (P a)] {φ : ι → α}
    (hφ : Injective φ) (R : ∀ i, P (φ i)) : ∃ F : ∀ a, P a, ∀ i, F (φ i) = R i := by
  classical
  refine ⟨fun a => if h : ∃ i, φ i = a then h.choose_spec ▸ R h.choose else Classical.arbitrary _,
    fun i => ?_⟩
  have key : ∀ j (e : φ j = φ i), e ▸ R j = R i := fun j e => by
    obtain rfl := hφ e
    rfl
  have h : ∃ j, φ j = φ i := ⟨i, rfl⟩
  exact (dif_pos h).trans (key _ _)

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B}

omit [Strict B] [∀ a b : B, Preadditive (a ⟶ b)] in
/-- The objects of a complete family are different. -/
theorem injective_obj (E : ObjectFamily B) : Injective E.obj := fun i j h =>
  E.eq_of_equivalence i j ⟨h ▸ Bicategory.Equivalence.id _⟩

omit [Strict B] in
/-- The 1-morphisms of a complete family are different. -/
theorem injective_hom {A X : B} (R : HomFamily A X) : Injective R.hom := fun i j h =>
  R.eq_of_iso i j ⟨eqToIso h⟩

/-- A simple object is a member of some complete family. -/
theorem exists_objectFamily_obj_eq {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    (h : M.IsPrefusion k) {A : B} (hA : IsSimple A) : ∃ E : ObjectFamily B, A ∈ range E.obj := by
  classical
  obtain ⟨E⟩ := Moves.nonempty_objectFamily h
  obtain ⟨i, hi⟩ := E.exists_equivalence A hA
  have hE (j) : Nonempty (Bicategory.Equivalence (E.obj j) (update E.obj i A j)) := by
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact nonempty_equivalence_symm hi
    · rw [update_of_ne hj]
      exact ⟨Bicategory.Equivalence.id _⟩
  refine ⟨⟨E.card, update E.obj i A, fun j => ?_, fun j l hjl => ?_, fun X hX => ?_⟩, i,
    update_self ..⟩
  · rcases eq_or_ne j i with rfl | hj
    · rwa [update_self]
    · rw [update_of_ne hj]
      exact E.isSimple j
  · exact E.eq_of_equivalence j l (nonempty_equivalence_trans (hE j)
      (nonempty_equivalence_trans hjl (nonempty_equivalence_symm (hE l))))
  · obtain ⟨j, hj⟩ := E.exists_equivalence X hX
    exact ⟨j, nonempty_equivalence_trans hj (hE j)⟩

/-- Complete families of 1-morphisms that are given for different objects are part of families for
all objects. -/
theorem exists_homFamilies {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    (h : M.IsPrefusion k) {I J : Type*} {a x y : I → J → B}
    (R : ∀ i j, HomFamily (M.tensorObj (a i j) (x i j)) (y i j))
    (hR : ∀ i j i' j', a i j = a i' j' → x i j = x i' j' → y i j = y i' j' → i = i' ∧ j = j') :
    ∃ F : ∀ A X Y : B, HomFamily (M.tensorObj A X) Y, ∀ i j, F (a i j) (x i j) (y i j) = R i j := by
  have (p : B × B × B) := Moves.nonempty_homFamily h (M.tensorObj p.1 p.2.1) p.2.2
  obtain ⟨F, hF⟩ := exists_forall_eq (P := fun p : B × B × B =>
    HomFamily (M.tensorObj p.1 p.2.1) p.2.2)
    (φ := fun i : I × J => (a i.1 i.2, x i.1 i.2, y i.1 i.2))
    (fun i j e => Prod.ext_iff.2 (hR _ _ _ _ (congrArg (·.1) e) (congrArg (·.2.1) e)
      (congrArg (·.2.2) e))) fun i => R i.1 i.2
  exact ⟨fun A X Y => F (A, X, Y), fun i j => hF (i, j)⟩

/-- A simple 1-morphism is a member of a family in some choice of complete families for all
objects. -/
theorem exists_homFamilies_mem {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    (h : M.IsPrefusion k) {A X Y : B} (t : M.tensorObj A X ⟶ Y) (ht : Simple t) :
    ∃ F : ∀ A X Y : B, HomFamily (M.tensorObj A X) Y, t ∈ range (F A X Y).hom := by
  obtain ⟨R, i, hi⟩ := Moves.exists_homFamily_hom_eq h t
  obtain ⟨F, hF⟩ := exists_homFamilies h (I := Unit) (J := Unit) (fun _ _ => R)
    fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  exact ⟨F, hF () () ▸ ⟨i, hi⟩⟩

/-- Complete families for all edges and triangles make a complete choice of representatives. -/
theorem exists_choice {V : Type*} [LinearOrder V] [Fintype V] (E : Finset V → ObjectFamily B)
    (F : Finset V → ∀ A X Y : B, HomFamily (M.tensorObj A X) Y) :
    ∃ (ρ : Palette M) (R : Choice ρ V), R.IsComplete ∧ (∀ e, R.obj e = range (E e).obj) ∧
      ∀ t, ∀ A ∈ ρ.obj, ∀ X ∈ ρ.obj, ∀ Y ∈ ρ.obj, R.hom t A X Y = range (F t A X Y).hom := by
  let O : Set B := ⋃ e, range (E e).obj
  let ρ : Palette M :=
    { obj := O
      hom A X Y := {f | (A ∈ O ∧ X ∈ O ∧ Y ∈ O) ∧ ∃ t, f ∈ range (F t A X Y).hom}
      finite_obj := finite_iUnion fun e => finite_range _
      finite_hom A X Y := by
        refine (finite_iUnion fun t => finite_range (F t A X Y).hom).subset ?_
        rintro f ⟨-, t, hf⟩
        exact mem_iUnion.2 ⟨t, hf⟩
      isSimple_of_mem := by
        rintro A hA
        obtain ⟨e, i, rfl⟩ := mem_iUnion.1 hA
        exact (E e).isSimple i
      simple_of_mem := by
        rintro A X Y f ⟨-, t, i, rfl⟩
        exact (F t A X Y).simple i
      mem_obj_of_mem_hom := fun hf => hf.1 }
  let R : Choice ρ V :=
    { obj e := range (E e).obj
      hom t A X Y := {f | (A ∈ O ∧ X ∈ O ∧ Y ∈ O) ∧ f ∈ range (F t A X Y).hom}
      obj_subset e := subset_iUnion (fun e => range (E e).obj) e
      hom_subset t A X Y := fun f hf => ⟨hf.1, t, hf.2⟩ }
  have hR (t) (A) (hA : A ∈ O) (X) (hX : X ∈ O) (Y) (hY : Y ∈ O) :
      R.hom t A X Y = range (F t A X Y).hom :=
    Set.ext fun f => ⟨fun hf => hf.2, fun hf => ⟨⟨hA, hX, hY⟩, hf⟩⟩
  refine ⟨ρ, R, ⟨fun e _ A hA => ?_, fun x y z _ _ A hA X hX Y hY f hf => ?_⟩, fun _ => rfl, hR⟩
  · obtain ⟨i, hi⟩ := (E e).exists_equivalence A hA
    refine ⟨_, ⟨mem_range_self i, hi⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact congrArg _ ((E e).eq_of_equivalence j i (nonempty_equivalence_trans ⟨hj.some.symm⟩ hi))
  · rw [hR _ A (R.obj_subset _ hA) X (R.obj_subset _ hX) Y (R.obj_subset _ hY)]
    obtain ⟨i, hi⟩ := (F {x, y, z} A X Y).exists_iso f hf
    refine ⟨_, ⟨mem_range_self i, hi⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact congrArg _ ((F {x, y, z} A X Y).eq_of_iso j i ⟨hj.some.symm ≪≫ hi.some⟩)

/-- A sum over a set can be taken along any listing of its elements without repetition. -/
theorem sum_eq_sum_of_range_eq {α ι κ N : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid N]
    {u : ι → α} {v : κ → α} (hu : Injective u) (hv : Injective v) {T : Set α} (h : T = range u)
    (h' : T = range v) (G : T → N) :
    ∑ i, G ⟨u i, h ▸ mem_range_self i⟩ = ∑ j, G ⟨v j, h' ▸ mem_range_self j⟩ := by
  let e : ι ≃ T := (Equiv.ofInjective u hu).trans (Equiv.setCongr h.symm)
  let e' : κ ≃ T := (Equiv.ofInjective v hv).trans (Equiv.setCongr h'.symm)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg G ?_)
    (Equiv.sum_comp (e.trans e'.symm) fun j => G (e' j))
  exact (e'.apply_symm_apply (e i)).symm

section Sum

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P) {V : Type*} [LinearOrder V]
  {ρ : Palette M} {R : Choice ρ V} (hR : R.IsComplete) {σ : Finset V → ℤˣ} {D : Finset (Finset V)}
  {f : Finset V → Label ρ k}

include hR

/-- The objects of an edge are summed along any complete family that lists them. -/
theorem complexSum_insert_edge {e : Finset V} (he : e.card = 2) {E : ObjectFamily B}
    (hE : R.obj e = range E.obj) (hD : ∀ t ∈ D, ¬t ⊆ e) :
    complexSum h S R σ (insert e D) f = ∑ i : Fin E.card,
      (h.simpleDim S ⟨E.obj i, E.isSimple i⟩)⁻¹ * complexSum h S R σ D (update f e
        (Label.ofObj R (A := E.obj i) (hE ▸ mem_range_self i))) := by
  refine (Locality.complexSum_insert_edge h S hR he hD).trans ?_
  refine sum_eq_sum_of_range_eq (injective_obj (hR.objFamily he)) (injective_obj E) ?_ hE
    fun A : R.obj e => (h.simpleDim S ⟨A.1, ρ.isSimple_of_mem (R.obj_subset e A.2)⟩)⁻¹ *
      complexSum h S R σ D (update f e (Label.ofObj R A.2))
  exact (Subtype.range_val.symm.trans (EquivLike.range_comp _ (R.objEquiv e)).symm)

/-- The 1-morphisms of a triangle are summed along any complete family that lists them. -/
theorem complexSum_insert_tri {x y z : V} (hxy : x < y) (hyz : y < z) {A X Y : B}
    {hA : A ∈ R.obj {x, y}} {hX : X ∈ R.obj {y, z}} {hY : Y ∈ R.obj {x, z}}
    (ha : f {x, y} = Label.ofObj R hA) (hb : f {y, z} = Label.ofObj R hX)
    (hc : f {x, z} = Label.ofObj R hY) {F : HomFamily (M.tensorObj A X) Y}
    (hF : R.hom {x, y, z} A X Y = range F.hom) (hD : ∀ t ∈ D, ¬t ⊆ {x, y, z}) :
    complexSum h S R σ (insert {x, y, z} D) f = ∑ i : Fin F.card, h.dim S (F.hom i) *
      complexSum h S R σ D (update f {x, y, z} (Label.ofTri (ω := ρ)
        ⟨F.hom i, R.hom_subset {x, y, z} A X Y (hF ▸ mem_range_self i)⟩)) := by
  refine (Locality.complexSum_insert_tri h S hR hxy hyz ha hb hc hD).trans ?_
  refine sum_eq_sum_of_range_eq (injective_hom (hR.homFamily hxy hyz hA hX hY)) (injective_hom F) ?_
    hF fun g : R.hom {x, y, z} A X Y => h.dim S g.1 * complexSum h S R σ D
      (update f {x, y, z} (Label.ofTri (ω := ρ) ⟨g.1, R.hom_subset _ A X Y g.2⟩))
  exact Subtype.range_val.symm.trans (EquivLike.range_comp _ (R.homEquiv _ A X Y)).symm

end Sum

end Published2.Links.BistellarMove
