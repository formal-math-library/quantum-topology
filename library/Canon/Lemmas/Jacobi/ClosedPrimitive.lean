import Canon.Jacobi.Primitive
import Canon.Jacobi.LegFiltration
import Canon.Lemmas.Jacobi.SplitSumSTU
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Forest.Components
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.CharZero.Defs

/-!
# The primitive elements of the coalgebra of closed diagrams

The coproduct of the space of closed diagrams sends a diagram to the sum, over the splittings of
the set of components of its graph in two, of the tensor products of the two parts, the Wilson
loop being kept in both.  Connected diagrams are primitive for it, and over a field of
characteristic zero every primitive element of degree `n` is a combination of connected diagrams:
the product composed with the coproduct multiplies a diagram with `m` components by `2 ^ m` modulo
diagrams with fewer components, and a primitive element by `2`.

## Main results

* `Jacobi.ClosedSpace.existsUnique_coproduct`: the coproduct of closed diagrams.
* `Jacobi.ClosedSpace.coproduct_eq_of_mem_primitivePart`: connected diagrams are primitive.
* `Jacobi.ClosedSpace.coproduct_eq_iff_mem_primitivePart`: `P_n` is the space of the primitive
  elements of degree `n`.
* `Jacobi.ClosedSpace.coproduct_eq_iff_mem_primitiveFiltration`: the same through the filtration
  by the number of legs.
-/

noncomputable section

namespace Jacobi

open TensorProduct

namespace TangleDiagram

variable {S : Type}

/-- The graph of a diagram is covered by `m` components: every vertex and leg is linked to one of
`m` chosen ones. -/
private def CoveredBy (D : TangleDiagram S) (m : ℕ) : Prop :=
  ∃ f : Fin m → D.V ⊕ D.L, ∀ a, ∃ i, D.graph.Linked (f i) a

/-- Two linked representatives can be replaced by one. -/
private theorem exists_cover_of_linked {V L : Type*} (G : Diagram V L) {m : ℕ}
    (f : Fin (m + 1) → V ⊕ L) (hf : ∀ a, ∃ i, G.Linked (f i) a) {i j : Fin (m + 1)} (hij : i ≠ j)
    (h : G.Linked (f i) (f j)) : ∃ g : Fin m → V ⊕ L, ∀ a, ∃ t, G.Linked (g t) a := by
  refine ⟨fun t => f (j.succAbove t), fun a => ?_⟩
  obtain ⟨u, hu⟩ := hf a
  by_cases huj : u = j
  · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hij
    exact ⟨t, show G.Linked (f (j.succAbove t)) a by rw [ht]; exact h.trans (huj ▸ hu)⟩
  · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq huj
    exact ⟨t, show G.Linked (f (j.succAbove t)) a by rw [ht]; exact hu⟩

/-- Merging two legs of different components leaves one component less. -/
private theorem CoveredBy.fuse {D : TangleDiagram S} {m : ℕ} (hD : D.CoveredBy (m + 1))
    {p q : D.L} (hpq : p ≠ q) (hl : ¬ D.graph.Linked (Sum.inr p) (Sum.inr q)) :
    (D.fuse p q hpq).CoveredBy m := by
  obtain ⟨f, hf⟩ := hD
  obtain ⟨i, hi⟩ := hf (Sum.inr p)
  obtain ⟨j, hj⟩ := hf (Sum.inr q)
  have hij : i ≠ j := by
    rintro rfl
    exact hl (hi.symm.trans hj)
  refine exists_cover_of_linked (D.fuse p q hpq).graph (fun t => D.fuseVertex q (f t))
    (fun a => ?_) hij
    (((linked_fuse D hpq hi).trans (linked_fuseVertex_inr D hpq)).trans
      (linked_fuse D hpq hj).symm)
  obtain ⟨b, rfl⟩ : ∃ b, D.fuseVertex q b = a := by
    rcases a with (_ | v) | ⟨l, hl⟩
    · exact ⟨Sum.inr q, fuseVertex_inr_self D⟩
    · exact ⟨Sum.inl v, rfl⟩
    · exact ⟨Sum.inr l, fuseVertex_inr_of_ne D hl⟩
  obtain ⟨u, hu⟩ := hf b
  exact ⟨u, linked_fuse D hpq hu⟩

/-- Twice the degree is the number of vertices and legs. -/
private theorem two_mul_degree (D : TangleDiagram S) :
    2 * D.degree = Fintype.card (D.V ⊕ D.L) := by
  rw [Fintype.card_sum]
  exact Nat.mul_div_cancel' D.two_dvd_card

end TangleDiagram

namespace ClosedSpace

open TangleDiagram

variable {k : Type*} [CommRing k]

/-- The closed diagrams of degree `n` with at most `m` components span a submodule. -/
private def componentPart (k : Type*) [CommRing k] (n m : ℕ) : Submodule k (ClosedSpace k) :=
  Submodule.span k {x | ∃ (D : TangleDiagram Unit) (m' : ℕ), m' ≤ m ∧ D.CoveredBy m' ∧
    D.degree = n ∧ x = TangleSpace.of k _ D}

private theorem of_mem_componentPart {n m m' : ℕ} {D : TangleDiagram Unit} (hm : m' ≤ m)
    (hD : D.CoveredBy m') (hn : D.degree = n) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) D ∈ componentPart k n m :=
  Submodule.subset_span ⟨D, m', hm, hD, hn, rfl⟩

/-- Exchanging two neighbouring legs of different components changes a diagram by diagrams with
fewer components. -/
private theorem swap_sub_mem {n m : ℕ} {D : TangleDiagram Unit} (hD : D.CoveredBy (m + 1))
    (hn : D.degree = n) {a b : List D.L} {p q : D.L} (h : (a ++ p :: q :: b).Perm (D.legs ()))
    (hl : ¬ D.graph.Linked (Sum.inr p) (Sum.inr q)) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (D.setLegs () (a ++ p :: q :: b)) -
        TangleSpace.of k _ (D.setLegs () (a ++ q :: p :: b)) ∈ componentPart k n m := by
  have hpq : p ≠ q := fun e => hl (e ▸ Diagram.Linked.refl _ _)
  have hstu := TangleSpace.of_stu (k := k) (κ := fun _ : Unit => SiteKind.circle)
    (D.setLegs () (a ++ p :: q :: b)) (s := ()) hpq (Or.inr rfl) (setLegs_legs_self D h)
  rw [setLegs_permLegs_swap D () h] at hstu
  rw [← hstu]
  exact of_mem_componentPart le_rfl
    (CoveredBy.fuse (D := D.setLegs () (a ++ p :: q :: b)) hD hpq hl)
    ((degree_fuse _ hpq).trans hn)

/-- Moving a leg across legs of other components changes a diagram by diagrams with fewer
components. -/
private theorem move_sub_mem {n m : ℕ} {D : TangleDiagram Unit} (hD : D.CoveredBy (m + 1))
    (hn : D.degree = n) (y : D.L) (zs post : List D.L)
    (hz : ∀ z ∈ zs, ¬ D.graph.Linked (Sum.inr y) (Sum.inr z)) :
    ∀ pre : List D.L, (pre ++ y :: (zs ++ post)).Perm (D.legs ()) →
      TangleSpace.of k (fun _ : Unit => SiteKind.circle)
          (D.setLegs () (pre ++ y :: (zs ++ post))) -
        TangleSpace.of k _ (D.setLegs () (pre ++ (zs ++ y :: post))) ∈ componentPart k n m := by
  induction zs with
  | nil => exact fun pre _ => by simp
  | cons z zs ih =>
    intro pre hp
    have h1 := swap_sub_mem (k := k) (a := pre) (b := zs ++ post) hD hn hp
      (hz z List.mem_cons_self)
    have h2 := ih (fun w hw => hz w (List.mem_cons_of_mem _ hw)) (pre ++ [z]) (by
      rw [List.append_assoc]
      exact ((List.Perm.swap y z (zs ++ post)).append_left pre).trans hp)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2 ⊢
    have h3 := Submodule.add_mem _ h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- Listing the legs of one colour before those of the other changes a diagram by diagrams with
fewer components. -/
private theorem sort_sub_mem {n m : ℕ} {D : TangleDiagram Unit} (hD : D.CoveredBy (m + 1))
    (hn : D.degree = n) {c : D.V ⊕ D.L → Fin 2} (hc : D.IsNodeColoring c) (ys : List D.L) :
    ∀ pre : List D.L, (pre ++ ys).Perm (D.legs ()) →
      TangleSpace.of k (fun _ : Unit => SiteKind.circle) (D.setLegs () (pre ++ ys)) -
        TangleSpace.of k _ (D.setLegs () (pre ++ (ys.filter (fun l => c (Sum.inr l) = 0) ++
          ys.filter (fun l => c (Sum.inr l) = 1)))) ∈ componentPart k n m := by
  induction ys with
  | nil => exact fun pre _ => by simp
  | cons y ys ih =>
    intro pre hp
    have h1 := ih (pre ++ [y]) (by simpa using hp)
    rw [List.append_assoc, List.append_assoc] at h1
    rcases (by omega : c (Sum.inr y) = 0 ∨ c (Sum.inr y) = 1) with hy | hy
    · simpa [List.filter_cons, hy] using h1
    · have hperm : (pre ++ y :: (ys.filter (fun l => c (Sum.inr l) = 0) ++
          ys.filter (fun l => c (Sum.inr l) = 1))).Perm (D.legs ()) := by
        refine List.Perm.trans (List.Perm.append_left pre (List.Perm.cons y ?_)) hp
        have e : ys.filter (fun l => c (Sum.inr l) = 1) =
            ys.filter fun l => !decide (c (Sum.inr l) = 0) := by
          refine List.filter_congr fun l _ => ?_
          rcases (by omega : c (Sum.inr l) = 0 ∨ c (Sum.inr l) = 1) with h | h <;> simp [h]
        rw [e]
        exact List.filter_append_perm _ ys
      have h2 := move_sub_mem (k := k) hD hn y _ _ (fun z hz hl => by
        have hz0 : c (Sum.inr z) = 0 := by simpa using (List.mem_filter.1 hz).2
        exact absurd ((hc.eq_of_linked hl).symm.trans hy) (by simp [hz0])) pre hperm
      have h3 := Submodule.add_mem _ h1 h2
      simp only [List.singleton_append, sub_add_sub_cancel] at h3
      simpa [List.filter_cons, hy] using h3

/-- The members of a list in a subtype, with the proof forgotten. -/
private theorem map_val_filterMap {α : Type*} (P : α → Prop) [DecidablePred P] (l : List α) :
    (l.filterMap fun a => if h : P a then some (⟨a, h⟩ : {a // P a}) else none).map Subtype.val =
      l.filter fun a => decide (P a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a
    · rw [List.filterMap_cons, dif_pos h, List.map_cons, ih, List.filter_cons, if_pos (by simpa)]
    · rw [List.filterMap_cons, dif_neg h, ih, List.filter_cons, if_neg (by simpa using h)]

/-- The product of the two parts of a splitting is the diagram with the legs of the first part
listed before those of the second. -/
private theorem iso_unionAt_part (D : TangleDiagram Unit) {c : D.V ⊕ D.L → Fin 2}
    (hc : D.IsNodeColoring c) :
    Iso (fun _ : Unit => SiteKind.circle) (unionAt () (D.part c hc 0) (D.part c hc 1))
      (D.setLegs () ((D.legs ()).filter (fun l => c (Sum.inr l) = 0) ++
        (D.legs ()).filter (fun l => c (Sum.inr l) = 1))) := by
  have hperm : ((D.legs ()).filter (fun l => c (Sum.inr l) = 0) ++
      (D.legs ()).filter (fun l => c (Sum.inr l) = 1)).Perm (D.legs ()) := by
    have e : (D.legs ()).filter (fun l => c (Sum.inr l) = 1) =
        (D.legs ()).filter fun l => !decide (c (Sum.inr l) = 0) := by
      refine List.filter_congr fun l _ => ?_
      rcases (by omega : c (Sum.inr l) = 0 ∨ c (Sum.inr l) = 1) with h | h <;> simp [h]
    rw [e]
    exact List.filter_append_perm _ _
  let sumParts : ∀ (α : Type) (d : α → Fin 2), {a // d a = 0} ⊕ {a // d a = 1} ≃ α := fun α d =>
    Equiv.ofBijective (Sum.elim Subtype.val Subtype.val)
      ⟨fun x y h => by
        rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases y with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
          obtain rfl : a = b := h <;>
          first | rfl | exact absurd (ha.symm.trans hb) (by decide),
      fun a => by
        rcases (by omega : d a = 0 ∨ d a = 1) with h | h
        · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩⟩
  refine Iso.of_pair (D := unionAt () (D.part c hc 0) (D.part c hc 1))
    (E := D.setLegs () _) (sumParts D.V fun v => c (Sum.inl v))
    (sumParts D.L fun l => c (Sum.inr l)) (fun x => ?_) (fun t => ?_)
  · obtain ⟨z | z, rfl⟩ := (Diagram.sumEquiv (D.part c hc 0).V (D.part c hc 1).V
      (D.part c hc 0).L (D.part c hc 1).L).surjective x
    · have key : ∀ y : HalfEdge (D.part c hc 0).V (D.part c hc 0).L,
          halfEdgeEquiv (sumParts D.V fun v => c (Sum.inl v))
              (sumParts D.L fun l => c (Sum.inr l))
            (Diagram.sumEquiv _ (D.part c hc 1).V _ (D.part c hc 1).L (Sum.inl y)) =
            D.partIncl (fun a => c a = 0) y := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg D.graph.pair (key z)).trans
        ((D.partIncl_restrictGraph_pair _ (hc.isPart 0) z).symm.trans ((key _).symm.trans
          (congrArg _ (unionAt_pair_inl () (D.part c hc 0) (D.part c hc 1) z).symm)))
    · have key : ∀ y : HalfEdge (D.part c hc 1).V (D.part c hc 1).L,
          halfEdgeEquiv (sumParts D.V fun v => c (Sum.inl v))
              (sumParts D.L fun l => c (Sum.inr l))
            (Diagram.sumEquiv (D.part c hc 0).V _ (D.part c hc 0).L _ (Sum.inr y)) =
            D.partIncl (fun a => c a = 1) y := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg D.graph.pair (key z)).trans
        ((D.partIncl_restrictGraph_pair _ (hc.isPart 1) z).symm.trans ((key _).symm.trans
          (congrArg _ (unionAt_pair_inr () (D.part c hc 0) (D.part c hc 1) z).symm)))
  · refine SiteKind.SameLegs.of_eq _ ((setLegs_legs_self D hperm).trans ?_)
    refine Eq.trans ?_ (congrArg (List.map _)
      (unionAt_legs_self () (D.part c hc 0) (D.part c hc 1))).symm
    refine Eq.trans ?_ List.map_append.symm
    exact congrArg₂ (· ++ ·)
      ((map_val_filterMap (fun l => c (Sum.inr l) = 0) (D.legs ())).symm.trans
        (List.map_map (g := sumParts D.L fun l => c (Sum.inr l)) (f := Sum.inl)).symm)
      ((map_val_filterMap (fun l => c (Sum.inr l) = 1) (D.legs ())).symm.trans
        (List.map_map (g := sumParts D.L fun l => c (Sum.inr l)) (f := Sum.inr)).symm)

section Product

variable [Invertible (2 : k)]

/-- The product of the two parts of a splitting is the diagram modulo diagrams with fewer
components. -/
private theorem connSum_part_sub_mem {n m : ℕ} {D : TangleDiagram Unit}
    (hD : D.CoveredBy (m + 1)) (hn : D.degree = n) {c : D.V ⊕ D.L → Fin 2}
    (hc : D.IsNodeColoring c) :
    TangleSpace.connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)
        (TangleSpace.of k _ (D.part c hc 0)) (TangleSpace.of k _ (D.part c hc 1)) -
      TangleSpace.of k _ D ∈ componentPart k n m := by
  rw [TangleSpace.connSum_of, TangleSpace.unionAtRight_of,
    ← TangleSpace.of_iso (iso_unionAt_part D hc), ← Submodule.neg_mem_iff, neg_sub]
  have h := sort_sub_mem (k := k) hD hn hc (D.legs ()) [] (List.Perm.refl _)
  simpa [setLegs_self] using h

open Classical in
/-- The product after the coproduct multiplies the diagrams with `m + 1` components by
`2 ^ (m + 1)`, modulo diagrams with fewer components. -/
private theorem splitSum_connSum_sub_mem {n m m' : ℕ} (hm : m' ≤ m + 1) {D : TangleDiagram Unit}
    (hD : D.CoveredBy m') (hn : D.degree = n) (hn0 : 0 < n) :
    splitSum (TangleSpace.connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)) D -
      (2 : k) ^ (m + 1) • TangleSpace.of k _ D ∈ componentPart k n m := by
  obtain _ | m₀ := m'
  · obtain ⟨f, hf⟩ := hD
    have : IsEmpty (D.V ⊕ D.L) := ⟨fun a => (hf a).choose.elim0⟩
    have := Fintype.card_eq_zero (α := D.V ⊕ D.L)
    have := D.two_mul_degree
    omega
  have hm₀ : componentPart k n m₀ ≤ componentPart k n m :=
    Submodule.span_mono fun _ ⟨E, j, hj, h⟩ => ⟨E, j, by omega, h⟩
  have hterms : splitSum (TangleSpace.connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl))
      D - (Finset.univ.filter fun c : D.V ⊕ D.L → Fin 2 => D.IsNodeColoring c).card •
        TangleSpace.of k (fun _ : Unit => SiteKind.circle) D ∈ componentPart k n m := by
    rw [← Finset.sum_const, Finset.sum_filter]
    unfold splitSum
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hc : D.IsNodeColoring c
    · rw [dif_pos hc, if_pos hc]
      exact hm₀ (connSum_part_sub_mem hD hn hc)
    · rw [dif_neg hc, if_neg hc, sub_zero]
      exact Submodule.zero_mem _
  by_cases hsmall : ∃ j ≤ m, D.CoveredBy j
  · obtain ⟨j, hj, hjD⟩ := hsmall
    have hof := of_mem_componentPart (k := k) hj hjD hn
    have h1 := Submodule.sub_mem _ (Submodule.add_mem _ hterms
      (Submodule.smul_mem _ ((Finset.univ.filter fun c : D.V ⊕ D.L → Fin 2 =>
        D.IsNodeColoring c).card : k) hof)) (Submodule.smul_mem _ ((2 : k) ^ (m + 1)) hof)
    rwa [Nat.cast_smul_eq_nsmul, sub_add_cancel] at h1
  obtain rfl : m₀ = m := by
    by_contra hne
    exact hsmall ⟨m₀ + 1, by omega, hD⟩
  obtain ⟨f, hf⟩ := hD
  have hsep : ∀ i j, D.graph.Linked (f i) (f j) → i = j := fun i j h => by
    by_contra hij
    exact hsmall ⟨m₀, le_rfl, exists_cover_of_linked D.graph f hf hij h⟩
  choose idx hidx using hf
  have hidx_eq : ∀ {a b}, D.graph.Linked a b → idx a = idx b := fun {a b} h =>
    hsep _ _ (((hidx a).trans h).trans (hidx b).symm)
  have hidx_f : ∀ i, idx (f i) = i := fun i => hsep _ _ (hidx (f i))
  have hcard : (Finset.univ.filter fun c : D.V ⊕ D.L → Fin 2 => D.IsNodeColoring c) =
      Finset.univ.image fun g : Fin (m₀ + 1) → Fin 2 => g ∘ idx := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hc => ⟨c ∘ f, funext fun a => hc.eq_of_linked (hidx a)⟩, ?_⟩
    rintro ⟨g, rfl⟩ x
    exact congrArg g (hidx_eq (Diagram.linked_pair _ x)).symm
  rw [hcard, Finset.card_image_of_injective _ (fun g g' h => funext fun i => by
    simpa [hidx_f] using congrFun h (f i)), Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul k, Nat.cast_pow, Nat.cast_ofNat] at hterms
  exact hterms

end Product

/-- The coproduct of closed diagrams: the sum over the splittings of the components of the graph
of the tensor products of the two parts is well defined on the space of closed diagrams. -/
theorem existsUnique_coproduct :
    ∃! δ : ClosedSpace k →ₗ[k] ClosedSpace k ⊗[k] ClosedSpace k, ∀ D : TangleDiagram Unit,
      δ (TangleSpace.of k _ D) =
        splitSum (TensorProduct.mk k (ClosedSpace k) (ClosedSpace k)) D := by
  refine ⟨TangleSpace.lift (splitSum (TensorProduct.mk k (ClosedSpace k) (ClosedSpace k)))
      (fun _ _ h => splitSum_iso _ h)
      (fun D v i j hij => splitSum_swapSlots _ D v i j hij)
      (fun D v w hD hvw => splitSum_ihx _ D v w hD hvw)
      (fun D s l₁ l₂ p q hpq hs hl => splitSum_stu _ D s l₁ l₂ p q hpq hs hl)
      (fun _ _ _ hs _ => absurd hs (by decide)), fun D => TangleSpace.lift_of .., ?_⟩
  intro δ hδ
  exact TangleSpace.hom_ext fun D => by rw [hδ D, TangleSpace.lift_of]

variable {δ : ClosedSpace k →ₗ[k] ClosedSpace k ⊗[k] ClosedSpace k}

/-- A combination of connected closed diagrams is primitive. -/
theorem coproduct_eq_of_mem_primitivePart
    (hδ : ∀ D : TangleDiagram Unit, δ (TangleSpace.of k _ D) =
      splitSum (TensorProduct.mk k (ClosedSpace k) (ClosedSpace k)) D)
    {n : ℕ} {x : ClosedSpace k} (hx : x ∈ primitivePart k n) :
    δ x = x ⊗ₜ[k] TangleSpace.of k _ (empty Unit) +
      TangleSpace.of k _ (empty Unit) ⊗ₜ[k] x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, -, rfl⟩ := hx
    rw [hδ, splitSum_of_connected _ D hD]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_tmul, tmul_add]; abel
  | smul a x _ hx => rw [map_smul, hx, smul_add, smul_tmul', tmul_smul]

/-- Every term of the filtration by the number of legs consists of primitive elements. -/
theorem coproduct_eq_of_mem_primitiveFiltration
    (hδ : ∀ D : TangleDiagram Unit, δ (TangleSpace.of k _ D) =
      splitSum (TensorProduct.mk k (ClosedSpace k) (ClosedSpace k)) D)
    {n j : ℕ} {x : ClosedSpace k} (hx : x ∈ primitiveFiltration k n j) :
    δ x = x ⊗ₜ[k] TangleSpace.of k _ (empty Unit) +
      TangleSpace.of k _ (empty Unit) ⊗ₜ[k] x :=
  have hle : primitiveFiltration k n j ≤ primitivePart k n :=
    Submodule.span_mono fun _ ⟨D, hc, hd, _, e⟩ => ⟨D, hc, hd, e⟩
  coproduct_eq_of_mem_primitivePart hδ (hle hx)

/-- The filtration by the number of legs reaches all of `P_n`. -/
theorem primitiveFiltration_two_mul (n : ℕ) :
    primitiveFiltration k n (2 * n) = primitivePart k n := by
  refine le_antisymm (Submodule.span_mono fun _ ⟨D, hc, hd, _, e⟩ => ⟨D, hc, hd, e⟩)
    (Submodule.span_mono ?_)
  rintro _ ⟨D, hc, hd, rfl⟩
  refine ⟨D, hc, hd, ?_, rfl⟩
  have h1 := (D.legs_nodup ()).length_le_card
  have h2 := D.two_mul_degree
  rw [Fintype.card_sum, hd] at h2
  change (D.legs ()).length ≤ 2 * n
  omega

section Field

variable {K : Type*} [Field K] [CharZero K]
  {δ : ClosedSpace K →ₗ[K] ClosedSpace K ⊗[K] ClosedSpace K}

/-- Over a field of characteristic zero, the primitive elements of degree `n` of the space of
closed diagrams are the combinations of connected diagrams of degree `n`. -/
theorem coproduct_eq_iff_mem_primitivePart
    (hδ : ∀ D : TangleDiagram Unit, δ (TangleSpace.of K _ D) =
      splitSum (TensorProduct.mk K (ClosedSpace K) (ClosedSpace K)) D)
    {n : ℕ} {x : ClosedSpace K} (hx : x ∈ TangleSpace.degreePart K _ n) :
    δ x = x ⊗ₜ[K] TangleSpace.of K _ (empty Unit) +
        TangleSpace.of K _ (empty Unit) ⊗ₜ[K] x ↔ x ∈ primitivePart K n := by
  refine ⟨fun hp => ?_, coproduct_eq_of_mem_primitivePart hδ⟩
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let β := TangleSpace.connSum K (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)
  let Ψ : ClosedSpace K →ₗ[K] ClosedSpace K := TensorProduct.lift β ∘ₗ δ
  have hΨ : ∀ D, Ψ (TangleSpace.of K _ D) = splitSum β D := fun D => by
    simp only [Ψ, LinearMap.comp_apply, hδ, splitSum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rfl
    · exact map_zero _
  have hΨx : Ψ x = (2 : K) • x := by
    simp only [Ψ, LinearMap.comp_apply, hp, map_add, TensorProduct.lift.tmul, β,
      TangleSpace.connSum_empty_left, TangleSpace.connSum_empty_right, two_smul]
  obtain rfl | hn := n.eq_zero_or_pos
  · have h0 : TangleSpace.degreePart K (fun _ : Unit => SiteKind.circle) 0 ≤
        LinearMap.ker (Ψ - LinearMap.id) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        ← TangleSpace.of_iso (iso_empty_of_degree_eq_zero D hD).symm, hΨ, splitSum_empty]
      simp only [β, TangleSpace.connSum_empty_left, sub_self]
    have h1 := h0 hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hΨx, LinearMap.id_apply, two_smul,
      add_sub_cancel_right] at h1
    rw [h1]
    exact Submodule.zero_mem _
  have hstep : ∀ m, x ∈ componentPart K n (m + 2) → x ∈ componentPart K n (m + 1) := by
    intro m hm
    have hgen : componentPart K n (m + 2) ≤ (componentPart K n (m + 1)).comap
        (Ψ - (2 : K) ^ (m + 2) • LinearMap.id) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨D, m', hm', hD, hd, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hΨ]
      exact splitSum_connSum_sub_mem hm' hD hd hn
    have h1 := hgen hm
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hΨx,
      ← sub_smul] at h1
    refine (Submodule.smul_mem_iff _ ?_).1 h1
    rw [sub_ne_zero, pow_succ]
    intro h
    have hpow : (2 : K) ^ (m + 1) = 1 := mul_right_cancel₀ two_ne_zero (h.symm.trans (one_mul _).symm)
    have hnat : (2 : ℕ) ^ (m + 1) = 1 := by exact_mod_cast hpow
    simp at hnat
  have htop : x ∈ componentPart K n (2 * n) := by
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨D, hd, rfl⟩
    exact ⟨D, Fintype.card (D.V ⊕ D.L), by rw [← D.two_mul_degree, hd],
      ⟨(Fintype.equivFin _).symm, fun a => ⟨Fintype.equivFin _ a, by
        simp [Diagram.Linked.refl]⟩⟩, hd, rfl⟩
  have hdesc : ∀ j, x ∈ componentPart K n (j + 1) → x ∈ componentPart K n 1 := by
    intro j
    induction j with
    | zero => exact id
    | succ j ih => exact fun h => ih (hstep j h)
  obtain ⟨j, hj⟩ : ∃ j, 2 * n = j + 1 := ⟨2 * n - 1, by omega⟩
  refine Submodule.span_mono ?_ (hdesc j (hj ▸ htop))
  rintro _ ⟨D, m', hm', ⟨f, hf⟩, hd, rfl⟩
  have hpos : 0 < Fintype.card (D.V ⊕ D.L) := by
    rw [← D.two_mul_degree, hd]
    omega
  have hne := Fintype.card_pos_iff.1 hpos
  refine ⟨D, ⟨hne, fun a b => ?_⟩, hd, rfl⟩
  obtain ⟨i, hi⟩ := hf a
  obtain ⟨i', hi'⟩ := hf b
  have : i = i' := Fin.ext (by omega)
  subst this
  exact hi.symm.trans hi'

/-- Over a field of characteristic zero, the last term of the filtration by the number of legs
is the space of primitive elements of degree `n`. -/
theorem coproduct_eq_iff_mem_primitiveFiltration
    (hδ : ∀ D : TangleDiagram Unit, δ (TangleSpace.of K _ D) =
      splitSum (TensorProduct.mk K (ClosedSpace K) (ClosedSpace K)) D)
    {n : ℕ} {x : ClosedSpace K} (hx : x ∈ TangleSpace.degreePart K _ n) :
    δ x = x ⊗ₜ[K] TangleSpace.of K _ (empty Unit) +
        TangleSpace.of K _ (empty Unit) ⊗ₜ[K] x ↔ x ∈ primitiveFiltration K n (2 * n) := by
  rw [primitiveFiltration_two_mul]
  exact coproduct_eq_iff_mem_primitivePart hδ hx

end Field

end ClosedSpace

end Jacobi

end
