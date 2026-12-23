import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Data.Multiset.MapFold

/-!
# Products of copies of a balanced element along the edges of a graph

For a commutative algebra `A` and an element `d : A ⊗ A` with `(a ⊗ 1) d = (1 ⊗ a) d` (the value
`Δ 1` of a comultiplication of Frobenius type), the value on a surface of the two-dimensional field
theory of `A` is a merge map followed by the multiplication with a product of copies of `d`, one
along each edge of a graph on the outgoing circles.  The main results say that this product only
depends on the components of the graph and on the number of edges in each of them, and that a
composite of two such maps is the one of the union of the two graphs.
-/

noncomputable section

open scoped TensorProduct

namespace EdgeProduct

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {ι κ μ : Type*}

attribute [-simp] PiTensorProduct.singleAlgHom_apply

variable (R A) in
/-- The algebra map between tensor powers of `A` which puts the factor `i` in the place `f i`,
multiplying the factors that land in the same place. -/
def push [Fintype ι] [DecidableEq κ] (f : ι → κ) : (⨂[R] _ : ι, A) →ₐ[R] ⨂[R] _ : κ, A :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra R ι (⨂[R] _ : κ, A)).compLinearMap fun i =>
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i)).toLinearMap)
    (by simp)
    (fun x y => by simp [Finset.prod_mul_distrib])

/-- `push f` on a pure tensor is the product of the pushed factors. -/
theorem push_tprod [Fintype ι] [DecidableEq κ] (f : ι → κ) (x : ι → A) :
    push R A f (PiTensorProduct.tprod R x) =
      ∏ i, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i) (x i) := by
  refine (PiTensorProduct.lift.tprod x).trans ?_
  simp

/-- `push f` sends a factor at `i` to the same factor at `f i`. -/
@[simp]
theorem push_single [Fintype ι] [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (i : ι) (a : A) :
    push R A f (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : ι => A) i a) =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i) a := by
  rw [PiTensorProduct.singleAlgHom_apply, push_tprod]
  refine (Fintype.prod_eq_single i fun j hj => ?_).trans ?_
  · rw [show (MonoidHom.mulSingle (fun _ : ι => A) i a) j = 1 from Pi.mulSingle_eq_of_ne hj _,
      map_one]
  · rw [show (MonoidHom.mulSingle (fun _ : ι => A) i a) i = a from Pi.mulSingle_eq_same i _]

/-- `push` of an identity is the identity. -/
@[simp]
theorem push_id [Fintype ι] [DecidableEq ι] (x : ⨂[R] _ : ι, A) :
    push R A (id : ι → ι) x = x := by
  have h : push R A (id : ι → ι) = AlgHom.id R _ := by
    ext i a
    simp
  rw [h]; rfl

/-- `push` of a composite is the composite of the two pushes. -/
theorem push_push [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq μ]
    (f : ι → κ) (g : κ → μ) (x : ⨂[R] _ : ι, A) :
    push R A g (push R A f x) = push R A (g ∘ f) x := by
  have h : (push R A g).comp (push R A f) = push R A (g ∘ f) := by
    ext i a
    simp
  exact DFunLike.congr_fun h x

variable [DecidableEq κ] (d : A ⊗[R] A)

/-- `d` is balanced: the two actions of `A` on `d` agree, and `d` is symmetric. -/
structure IsBalanced : Prop where
  left_eq_right : ∀ a : A, (a ⊗ₜ[R] 1) * d = (1 ⊗ₜ[R] a) * d
  comm_eq : TensorProduct.comm R A A d = d

/-- The copy of `d` along the edge `e`: its two factors at the two ends of `e`. -/
def edge (e : κ × κ) : ⨂[R] _ : κ, A :=
  Algebra.TensorProduct.productMap
    (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) e.1)
    (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) e.2) d

/-- The product of the copies of `d` along the edges of a graph. -/
def prod (G : Multiset (κ × κ)) : ⨂[R] _ : κ, A :=
  (G.map (edge d)).prod

/-- Two vertices lie in one component of the graph `G`. -/
def Joined (G : Multiset (κ × κ)) (u v : κ) : Prop :=
  Relation.EqvGen (fun u v => (u, v) ∈ G) u v

open scoped Classical in
/-- The edges of `G` in the component of `u`. -/
def componentEdges (G : Multiset (κ × κ)) (u : κ) : ℕ :=
  G.countP fun e => Joined G e.1 u

/-- The product over the empty graph is `1`. -/
@[simp]
theorem prod_zero : prod (κ := κ) d 0 = 1 := by simp [prod]

/-- One more edge multiplies the product by the copy of `d` along it. -/
@[simp]
theorem prod_cons (e : κ × κ) (G : Multiset (κ × κ)) :
    prod d (e ::ₘ G) = edge d e * prod d G := by simp [prod]

/-- The product of a union of graphs is the product of the products. -/
@[simp]
theorem prod_add (G G' : Multiset (κ × κ)) : prod d (G + G') = prod d G * prod d G' := by
  simp [prod]

variable {d}

/-- `push` carries the copy of `d` along an edge to the copy along the image edge. -/
theorem push_edge [Fintype κ] [DecidableEq μ] (f : κ → μ) (e : κ × κ) :
    push R A f (edge d e) = edge d (f e.1, f e.2) := by
  have h : (push R A f).comp (Algebra.TensorProduct.productMap
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) e.1)
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) e.2)) =
    Algebra.TensorProduct.productMap
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : μ => A) (f e.1))
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : μ => A) (f e.2)) := by
    ext a <;> simp [Algebra.TensorProduct.productMap_apply_tmul]
  exact DFunLike.congr_fun h d

/-- `push` carries the product along a graph to the product along the image graph. -/
theorem push_prod [Fintype κ] [DecidableEq μ] (f : κ → μ) (G : Multiset (κ × κ)) :
    push R A f (prod d G) = prod d (G.map (Prod.map f f)) := by
  rw [prod, prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun e _ => push_edge f e

/-- The copy of `d` along an edge does not depend on the orientation of the edge. -/
theorem edge_swap (hd : IsBalanced d) (u v : κ) : edge d (v, u) = edge d (u, v) := by
  have h : ∀ z : A ⊗[R] A,
      edge (TensorProduct.comm R A A z) (u, v) = edge z (v, u) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp [edge]
    | tmul a b => simp [edge, Algebra.TensorProduct.productMap_apply_tmul, mul_comm]
    | add x y hx hy => simp only [edge, map_add] at hx hy ⊢; rw [hx, hy]
  rw [← h, hd.comm_eq]

/-- A factor slides along an edge. -/
theorem single_mul_edge (hd : IsBalanced d) (u v : κ) (a : A) :
    PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) u a * edge d (u, v) =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) v a * edge d (u, v) := by
  have := congrArg (Algebra.TensorProduct.productMap
    (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) u)
    (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) v)) (hd.left_eq_right a)
  simpa [edge, Algebra.TensorProduct.productMap_apply_tmul] using this

/-- A factor slides inside a component of the graph. -/
theorem single_mul_prod (hd : IsBalanced d) {G : Multiset (κ × κ)} {u v : κ}
    (h : Joined G u v) (a : A) :
    PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) u a * prod d G =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) v a * prod d G := by
  induction h with
  | rel u v hm =>
    obtain ⟨H, rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [prod_cons, ← mul_assoc, single_mul_edge hd, mul_assoc]
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two merge maps that agree up to the components of a graph agree after multiplication with the
product along the graph. -/
theorem push_mul_prod_congr [Fintype ι] (hd : IsBalanced d) {G : Multiset (κ × κ)} {f g : ι → κ}
    (h : ∀ i, Joined G (f i) (g i)) (x : ⨂[R] _ : ι, A) :
    push R A f x * prod d G = push R A g x * prod d G := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul, smul_mul_assoc, push_tprod]
    congr 1
    have key : ∀ s : Finset ι,
        (∏ i ∈ s, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i) (x i)) *
            prod d G =
          (∏ i ∈ s, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (g i) (x i)) *
            prod d G := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert i s his ih =>
        rw [Finset.prod_insert his, Finset.prod_insert his, mul_assoc, ih, mul_left_comm,
          single_mul_prod hd (h i), mul_left_comm, mul_assoc]
    exact key Finset.univ
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- An end of an edge slides inside a component of the rest of the graph. -/
theorem edge_mul_prod_congr (hd : IsBalanced d) {G : Multiset (κ × κ)} {u v u' v' : κ}
    (hu : Joined G u u') (hv : Joined G v v') :
    edge d (u, v) * prod d G = edge d (u', v') * prod d G := by
  have key : ∀ z : A ⊗[R] A,
      edge z (u, v) * prod d G = edge z (u', v') * prod d G := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp [edge]
    | tmul a b =>
      simp only [edge, Algebra.TensorProduct.productMap_apply_tmul]
      rw [mul_assoc, single_mul_prod hd hv, mul_left_comm, single_mul_prod hd hu, mul_left_comm,
        mul_assoc]
    | add x y hx hy => simp only [edge, map_add, add_mul] at hx hy ⊢; rw [hx, hy]
  exact key d

omit [DecidableEq κ] in
/-- Joined vertices stay joined in the image of a graph. -/
theorem Joined.map {G : Multiset (κ × κ)} {u v : κ} (h : Joined G u v) (f : κ → μ) :
    Joined (G.map (Prod.map f f)) (f u) (f v) := by
  induction h with
  | rel u v hm => exact .rel _ _ (Multiset.mem_map.2 ⟨(u, v), hm, rfl⟩)
  | refl u => exact .refl _
  | symm u v _ ih => exact .symm _ _ ih
  | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

omit [DecidableEq κ] in
/-- Joined vertices stay joined in a larger graph. -/
theorem Joined.mono {G G' : Multiset (κ × κ)} {u v : κ} (h : Joined G u v) (hG : G ⊆ G') :
    Joined G' u v :=
  Relation.EqvGen.mono (fun _ _ hm => hG hm) u v h

omit [DecidableEq κ] in
/-- A vertex on which only loops lie is joined to itself alone. -/
theorem Joined.eq_of_loops {G : Multiset (κ × κ)} {w v : κ} (h : Joined G w v)
    (hw : ∀ e ∈ G, e.1 = w ∨ e.2 = w → e.1 = e.2) : v = w := by
  have key : ∀ a b, Joined G a b → (a = w ↔ b = w) := fun a b h => by
    induction h with
    | rel a b hm =>
      constructor <;> intro he
      · exact (hw _ hm (.inl he)).symm.trans he
      · exact (hw _ hm (.inr he)).trans he
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key w v h).1 rfl

/-- The contraction of the edge `(w, x)`: the other edges with `w` replaced by `x`. -/
def contract (w x : κ) (G : Multiset (κ × κ)) : Multiset (κ × κ) :=
  G.map (Prod.map (Function.update id w x) (Function.update id w x))

/-- Contraction does not change the product. -/
theorem prod_cons_eq_contract [Fintype κ] (hd : IsBalanced d) (w x : κ)
    (G : Multiset (κ × κ)) :
    prod d ((w, x) ::ₘ G) = edge d (w, x) * prod d (contract w x G) := by
  have h := push_mul_prod_congr hd (G := {(w, x)}) (f := id)
    (g := Function.update id w x) (fun i => ?_) (prod d G)
  · rw [push_id, push_prod] at h
    simpa [contract, mul_comm, prod] using h
  · rcases eq_or_ne i w with rfl | hi
    · rw [id, Function.update_self]
      exact .rel _ _ (Multiset.mem_singleton_self _)
    · rw [id, Function.update_of_ne hi, id]
      exact .refl _

/-- After contracting `(w, x)` only the images of joined vertices are joined, and conversely. -/
theorem joined_contract_iff {w x : κ} (hwx : x ≠ w) {G : Multiset (κ × κ)} {u v : κ}
    (hu : u ≠ w) (hv : v ≠ w) :
    Joined (contract w x G) u v ↔ Joined ((w, x) ::ₘ G) u v := by
  have hσ : ∀ i, Joined ((w, x) ::ₘ G) (Function.update id w x i) i := fun i => by
    rcases eq_or_ne i w with rfl | hi
    · rw [Function.update_self]
      exact .symm _ _ (.rel _ _ (Multiset.mem_cons_self _ _))
    · rw [Function.update_of_ne hi, id]
      exact .refl _
  constructor
  · intro h
    clear hu hv
    induction h with
    | rel u v hm =>
      obtain ⟨⟨a, b⟩, hab, he⟩ := Multiset.mem_map.1 hm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ((hσ a).trans _ _ _ (.rel _ _ (Multiset.mem_cons_of_mem hab))).trans _ _ _
        ((hσ b).symm _ _)
    | refl u => exact .refl _
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  · intro h
    have key : ∀ a b, Joined ((w, x) ::ₘ G) a b →
        Joined (contract w x G) (Function.update id w x a) (Function.update id w x b) :=
      fun a b h => by
      induction h with
      | rel a b hm =>
        rcases Multiset.mem_cons.1 hm with he | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 he
          rw [Function.update_self, Function.update_of_ne hwx]
          exact .refl _
        · exact .rel _ _ (Multiset.mem_map.2 ⟨(a, b), hm, rfl⟩)
      | refl a => exact .refl _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    simpa [hu, hv] using key u v h

/-- The contracted vertex is an isolated one. -/
theorem joined_contract_self_iff {w x : κ} (hwx : x ≠ w) {G : Multiset (κ × κ)} {v : κ} :
    Joined (contract w x G) w v ↔ v = w := by
  refine ⟨fun h => h.eq_of_loops ?_, fun h => h ▸ .refl _⟩
  intro e he hew
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Multiset.mem_map.1 he
  rcases hew with h | h <;> simp only [Prod.map_apply, Function.update_apply] at h <;>
    split_ifs at h <;> simp_all

open scoped Classical in
/-- Contracting `(w, x)` removes one edge from the component of `w` and none from the others. -/
theorem componentEdges_cons_eq_contract {w x : κ} (hwx : x ≠ w) (G : Multiset (κ × κ)) {u : κ}
    (hu : u ≠ w) :
    componentEdges ((w, x) ::ₘ G) u =
      componentEdges (contract w x G) u + if Joined ((w, x) ::ₘ G) w u then 1 else 0 := by
  have hne : ∀ a, Function.update id w x a ≠ w := fun a => by
    rw [Function.update_apply]; split_ifs with h <;> simp [*]
  have hσ : ∀ a, Joined (contract w x G) (Function.update id w x a) u ↔
      Joined ((w, x) ::ₘ G) a u := fun a => by
    rw [joined_contract_iff hwx (hne a) hu]
    rcases eq_or_ne a w with rfl | ha
    · rw [Function.update_self]
      exact ⟨(Relation.EqvGen.rel _ _ (Multiset.mem_cons_self _ _)).trans _ _ _,
        ((Relation.EqvGen.rel _ _ (Multiset.mem_cons_self _ _)).symm _ _).trans _ _ _⟩
    · rw [Function.update_of_ne ha, id]
  rw [componentEdges, componentEdges, Multiset.countP_cons]
  congr 1
  rw [contract, Multiset.countP_map, Multiset.countP_eq_card_filter]
  congr 1
  exact Multiset.filter_congr fun e _ => (hσ e.1).symm

/-- Reversing an edge changes neither the product, nor the components, nor their edge numbers. -/
theorem cons_swap (hd : IsBalanced d) (u v : κ) (G : Multiset (κ × κ)) :
    prod d ((u, v) ::ₘ G) = prod d ((v, u) ::ₘ G) ∧
      (∀ a b, Joined ((u, v) ::ₘ G) a b ↔ Joined ((v, u) ::ₘ G) a b) ∧
      ∀ a, componentEdges ((u, v) ::ₘ G) a = componentEdges ((v, u) ::ₘ G) a := by
  have hj : ∀ (u v : κ) {a b : κ}, Joined ((u, v) ::ₘ G) a b → Joined ((v, u) ::ₘ G) a b := by
    intro u v a b h
    induction h with
    | rel a b hm =>
      rcases Multiset.mem_cons.1 hm with he | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 he
        exact .symm _ _ (.rel _ _ (Multiset.mem_cons_self _ _))
      · exact .rel _ _ (Multiset.mem_cons_of_mem hm)
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  have hiff : ∀ a b, Joined ((u, v) ::ₘ G) a b ↔ Joined ((v, u) ::ₘ G) a b :=
    fun a b => ⟨hj u v, hj v u⟩
  refine ⟨by simp only [prod_cons, edge_swap hd u v], hiff, fun a => ?_⟩
  classical
  simp only [componentEdges, Multiset.countP_cons, hiff]
  congr 1
  refine if_congr ?_ rfl rfl
  exact ⟨((Relation.EqvGen.rel _ _ (Multiset.mem_cons_self _ _)) : Joined _ v u).trans _ _ _,
    ((Relation.EqvGen.rel _ _ (Multiset.mem_cons_self _ _)).symm _ _ :
      Joined _ u v).trans _ _ _⟩

/-- The product along a graph depends only on its components and on the numbers of their edges. -/
theorem prod_congr [Fintype κ] (hd : IsBalanced d) {G G' : Multiset (κ × κ)}
    (hJ : ∀ u v, Joined G u v ↔ Joined G' u v)
    (hc : ∀ u, componentEdges G u = componentEdges G' u) : prod d G = prod d G' := by
  induction hn : G.card using Nat.strong_induction_on generalizing G G' with
  | _ n IH =>
    by_cases hloop : ∀ e ∈ G, e.1 = e.2
    · have hdisc : ∀ {u v}, Joined G u v → v = u :=
        fun h => h.eq_of_loops fun e he _ => hloop e he
      have hloop' : ∀ e ∈ G', e.1 = e.2 := fun e he =>
        (hdisc ((hJ e.1 e.2).2 (.rel _ _ he))).symm
      suffices G = G' by rw [this]
      classical
      ext ⟨a, b⟩
      rcases eq_or_ne a b with rfl | hab
      · have hcount : ∀ H : Multiset (κ × κ), (∀ e ∈ H, e.1 = e.2) →
            componentEdges H a = H.count (a, a) := fun H hH => by
          rw [componentEdges, Multiset.count]
          refine Multiset.countP_congr rfl fun e he => ?_
          simp only [eq_iff_iff]
          refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
          have h₁ := h.eq_of_loops fun e he _ => hH e he
          exact Prod.ext h₁ (h₁.trans (hH e he))
        rw [← hcount G hloop, ← hcount G' hloop', hc]
      · rw [Multiset.count_eq_zero_of_notMem fun h => hab (hloop _ h),
          Multiset.count_eq_zero_of_notMem fun h => hab (hloop' _ h)]
    · push Not at hloop
      obtain ⟨⟨w, x⟩, hmem, hne⟩ := hloop
      obtain ⟨H, rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hwx : x ≠ w := fun h => hne h.symm
      obtain ⟨x', H', hwx', hp', hJ', hc'⟩ : ∃ x' H', x' ≠ w ∧
          prod d G' = prod d ((w, x') ::ₘ H') ∧
          (∀ a b, Joined G' a b ↔ Joined ((w, x') ::ₘ H') a b) ∧
          ∀ a, componentEdges G' a = componentEdges ((w, x') ::ₘ H') a := by
        by_contra hcon
        push Not at hcon
        refine hwx (((hJ w x).1 (.rel _ _ (Multiset.mem_cons_self _ _))).eq_of_loops ?_)
        rintro ⟨a, b⟩ he hab
        by_contra hab'
        obtain ⟨H', rfl⟩ := Multiset.exists_cons_of_mem he
        obtain ⟨hp, hj, hce⟩ := cons_swap hd a b H'
        rcases hab with rfl | rfl
        · obtain ⟨a₀, ha₀⟩ := hcon b H' (Ne.symm hab') rfl fun _ _ => Iff.rfl
          exact ha₀ rfl
        · obtain ⟨a₀, ha₀⟩ := hcon a H' hab' hp hj
          exact ha₀ (hce a₀)
      rw [hp', prod_cons_eq_contract hd, prod_cons_eq_contract hd]
      have hG : ∀ a b, Joined ((w, x) ::ₘ H) a b ↔ Joined ((w, x') ::ₘ H') a b :=
        fun a b => (hJ a b).trans (hJ' a b)
      have hxx' : Joined ((w, x) ::ₘ H) x x' :=
        ((Relation.EqvGen.rel _ _ (Multiset.mem_cons_self _ _)).symm _ _).trans _ _ _
          ((hG w x').2 (.rel _ _ (Multiset.mem_cons_self _ _)))
      have hIH : prod d (contract w x H) = prod d (contract w x' H') := by
        refine IH _ ?_ (fun a b => ?_) (fun a => ?_) rfl
        · simp [← hn, contract]
        · rcases eq_or_ne a w with rfl | ha
          · rw [joined_contract_self_iff hwx, joined_contract_self_iff hwx']
          · rcases eq_or_ne b w with rfl | hb
            · exact ⟨fun h => absurd ((joined_contract_self_iff hwx).1 h.symm) ha,
                fun h => absurd ((joined_contract_self_iff hwx').1 h.symm) ha⟩
            · rw [joined_contract_iff hwx ha hb, joined_contract_iff hwx' ha hb, hG]
        · rcases eq_or_ne a w with rfl | ha
          · have hzero : ∀ {y : κ} (_ : y ≠ a) (K : Multiset (κ × κ)),
                componentEdges (contract a y K) a = 0 := fun {y} hy K => by
              classical
              rw [componentEdges, Multiset.countP_eq_zero]
              intro e he h
              have h₁ := (joined_contract_self_iff hy).1 h.symm
              obtain ⟨⟨c, c'⟩, -, rfl⟩ := Multiset.mem_map.1 he
              simp only [Prod.map_apply, Function.update_apply] at h₁
              split_ifs at h₁ <;> simp_all
            rw [hzero hwx, hzero hwx']
          · classical
            have e₁ := componentEdges_cons_eq_contract hwx H ha
            have e₂ := componentEdges_cons_eq_contract hwx' H' ha
            have e₃ := (hc a).trans (hc' a)
            rw [e₁, e₂] at e₃
            simp only [hG w a] at e₃
            exact Nat.add_right_cancel e₃
      rw [edge_mul_prod_congr hd (.refl w)
        ((joined_contract_iff hwx hwx hwx').2 hxx'), hIH]

/-- A composite of two merge-and-multiply maps is the merge-and-multiply map of the composite
merge and of the union of the graphs. -/
theorem push_mul_prod_comp [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq μ] (f : ι → κ)
    (g : κ → μ) (G : Multiset (κ × κ)) (G' : Multiset (μ × μ)) (x : ⨂[R] _ : ι, A) :
    push R A g (push R A f x * prod d G) * prod d G' =
      push R A (g ∘ f) x * prod d (G.map (Prod.map g g) + G') := by
  rw [map_mul, push_push, push_prod, prod_add, mul_assoc]

/-- A merge-and-multiply map depends only on the components of its graph, on the numbers of
their edges and on the components into which the factors are merged. -/
theorem push_mul_prod_eq [Fintype ι] [Fintype κ] (hd : IsBalanced d) {f g : ι → κ}
    {G G' : Multiset (κ × κ)} (hJ : ∀ u v, Joined G u v ↔ Joined G' u v)
    (hc : ∀ u, componentEdges G u = componentEdges G' u) (hf : ∀ i, Joined G (f i) (g i))
    (x : ⨂[R] _ : ι, A) : push R A f x * prod d G = push R A g x * prod d G' := by
  rw [push_mul_prod_congr hd hf, prod_congr hd hJ hc]

end EdgeProduct
