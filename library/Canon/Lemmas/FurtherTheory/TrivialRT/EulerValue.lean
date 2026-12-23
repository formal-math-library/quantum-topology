import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.EdgeMatrix
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.StateSum
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.Framings
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.Surfaces

/-!
# The value of a decorated bordism is a state sum

## Main results

* `FurtherTheory.EulerRT.contraction_eq_stateSumMap`: the value of the dual graph of a bordism
  without points is the state sum of each of its decorations.
* `FurtherTheory.EulerRT.value_comp`: the same for the labels of the theory without points.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.GraphChoices
  DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

/-- A sum over pairs with a condition on each component. -/
theorem finsum_subtype_and {A B R : Type*} [Finite A] [Finite B] [AddCommMonoid R] (p : A → Prop)
    [DecidablePred p] (q : B → Prop) (F : A → B → R) :
    ∑ᶠ c : {c : A × B // p c.1 ∧ q c.2}, F c.1.1 c.1.2 =
      ∑ᶠ a, if p a then ∑ᶠ b : {b // q b}, F a b else 0 := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  simp only [finsum_eq_sum_of_fintype]
  rw [← sum_subtype (univ.filter fun c : A × B => p c.1 ∧ q c.2) (by simp) fun c => F c.1 c.2,
    ← univ_product_univ, filter_product, sum_product, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_subtype (univ.filter q) (p := q) (by simp) fun b => F a b]

variable {k : Type u} [Field k] {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N}
  (hW : W.IsDecorated) {μ : EndFraming M.complex} {ν : EndFraming N.complex}
  (d : Framing W.complex W.inMap W.outMap μ ν) (i : EndColouring M.complex)
  (j : EndColouring N.complex) (a : ∀ f : Strand W.complex, Fin f.1.label.rank)

theorem eulerPow_zero (σ : SurfaceLabel k) : eulerPow σ 0 = 1 := by
  rw [eulerPow, zpow_zero]
  rfl

theorem eulerTerm_eq (m : ℕ) (s : Finset ℕ) :
    eulerTerm (ends M.complex N.complex W.inMap W.outMap) m s =
      (-1) ^ (m + 1 - s.card) * simplexWeight M.complex N.complex W.inMap W.outMap s := by
  by_cases h : s ∈ ends M.complex N.complex W.inMap W.outMap
  · exact congrArg _ ((if_pos h).trans (if_pos h).symm)
  · exact congrArg _ ((if_neg h).trans (if_neg h).symm)

/-- The factor of the regions. -/
theorem regionWeight_eq (c : GraphChoices W.complex) :
    c.regionWeight M.complex N.complex W.inMap W.outMap =
      ∏ᶠ s : {p : Finset ℕ × kˣ // W.complex.label p.1 = some (regionLabel p.2)},
        ((s.1.2 ^ eulerTerm (ends M.complex N.complex W.inMap W.outMap) 3 s.1.1 : kˣ) : k) := by
  refine finprod_congr fun s => congrArg (fun n : ℤ => ((s.1.2 ^ n : kˣ) : k)) ?_
  have hs : s.1.1.card ≤ 3 + 1 := W.complex.card_le s.2
  rw [eulerTerm_eq]
  refine congrArg (· * _) ?_
  interval_cases s.1.1.card <;> rfl

/-- The strand of a triangle across the side opposite to its vertex number `n`. -/
def side (t : SurfaceCell W.complex) (n : Fin 3) : Strand W.complex :=
  ⟨t, t.cell.erase (t.cell.orderEmbOfFin t.card_eq n), erase_subset _ _,
    (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans (congrArg (· - 1) t.card_eq)⟩

theorem characteristic_eq (t : SurfaceCell W.complex) :
    characteristic t = ∑ᶠ s : SurfaceFace W t,
      eulerTerm (ends M.complex N.complex W.inMap W.outMap) 2 s.1 :=
  finsum_congr fun s => (eulerTerm_eq 2 s.1).symm

/-- The product of three vectors around a triangle, from a list. -/
theorem counit_ofFn (σ : SurfaceLabel k) (n : ℤ) (p : Prop) [Decidable p] (u : Fin 3 → σ.carrier) :
    σ.frobenius.counit (eulerPow σ n * if p then u 0 * u 1 * u 2 else u 0 * u 2 * u 1) =
      σ.frobenius.counit
        (eulerPow σ n * (if p then List.ofFn u else (List.ofFn u).reverse).prod) := by
  by_cases h : p
  · rw [if_pos h, if_pos h]
    simp [List.ofFn_succ, mul_assoc]
  · rw [if_neg h, if_neg h, mul_assoc, ← mul_assoc, SameStrata.eulerPow_comm σ n, mul_assoc,
      σ.frobenius.counit_mul_comm, mul_assoc]
    simp [List.ofFn_succ, mul_assoc]

open Classical in
/-- The tensors of triangles. -/
theorem triangleWeightWith_eq (t : SurfaceCell W.complex) :
    triangleWeightWith a t (if IsFirst t then characteristic t else 0) =
      let u := List.ofFn fun n => t.label.vec (a (side t n))
      t.label.frobenius.counit (insertion (ends M.complex N.complex W.inMap W.outMap) t *
        (if W.complex.orient t.cell = 1 then u else u.reverse).prod) := by
  have hf : IsFirst t ↔ IsMinOn (fun t' : SurfaceCell W.complex => toColex t'.cell)
      {t' | SurfaceJoined W.complex ∅ t t'} t := by rw [isMinOn_iff]; rfl
  have hn : eulerPow t.label (if IsFirst t then characteristic t else 0) =
      insertion (ends M.complex N.complex W.inMap W.outMap) t := by
    by_cases h : IsFirst t
    · exact (congrArg (eulerPow t.label) ((if_pos h).trans (characteristic_eq t))).trans
        (congrArg Subtype.val (if_pos (hf.1 h))).symm
    · have h' : insertion (ends M.complex N.complex W.inMap W.outMap) t = 1 := if_neg (mt hf.2 h)
      exact (congrArg (eulerPow t.label) (if_neg h)).trans
        ((eulerPow_zero t.label).trans (congrArg Subtype.val h').symm)
  have hu : (fun n : Fin 3 => t.label.vec (flagIndex a t
      (t.cell.erase (t.cell.orderEmbOfFin t.card_eq n)))) = fun n => t.label.vec (a (side t n)) :=
    funext fun n => congrArg t.label.vec (dif_pos (side t n).2.2)
  have h := counit_ofFn t.label (if IsFirst t then characteristic t else 0)
    (W.complex.orient t.cell = 1) fun n => t.label.vec (flagIndex a t
      (t.cell.erase (t.cell.orderEmbOfFin t.card_eq n)))
  exact h.trans (congrArg₂ (fun (x : t.label.carrier) (u : Fin 3 → t.label.carrier) =>
    t.label.frobenius.counit (x * (if W.complex.orient t.cell = 1 then List.ofFn u
      else (List.ofFn u).reverse).prod)) hn hu)

theorem flagIndex_eq (f : Strand W.complex) : flagIndex a f.1 f.2.1 = a f := dif_pos f.2.2

/-- The tensors of edges inside surfaces. -/
theorem finprod_entry_inl :
    ∏ᶠ q : SameStrata.EdgePair W.complex, Link.entry (W := W) i j 0 a (.inl q) =
      ∏ᶠ q : {q : Strand W.complex × Strand W.complex // q.1.2.1 = q.2.2.1 ∧
        (∃ σ, W.complex.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell},
        q.1.1.1.label.coord (a q.1.2) (q.1.1.1.label.copairingVec (a q.1.1)) := by
  have hlt : ∀ {t t' e : Finset ℕ}, e ⊆ t → e ⊆ t' → e.card = 2 → t.card = 3 → t'.card = 3 →
      ((t \ e).sum id < (t' \ e).sum id ↔ toColex t < toColex t') := by
    intro t t' e h h' he ht ht'
    obtain ⟨u, hu⟩ := card_eq_one.1 (by rw [card_sdiff_of_subset h]; omega : (t \ e).card = 1)
    obtain ⟨u', hu'⟩ := card_eq_one.1 (by rw [card_sdiff_of_subset h']; omega : (t' \ e).card = 1)
    rw [← Colex.toColex_sdiff_lt_toColex_sdiff h h', hu, hu', sum_singleton, sum_singleton]
    exact Colex.singleton_lt_singleton.symm
  refine (finprod_eq_of_bijective (fun q => ⟨(q.1.1.1, q.1.2.1, q.1.1.2.1), q.1.1.2.2.2,
    q.1.1.2.2.1, q.2.1 ▸ q.1.2.2.2.1, q.2.2.1, (hlt q.1.1.2.2.1 (q.2.1 ▸ q.1.2.2.2.1) q.1.1.2.2.2
      q.1.1.1.card_eq q.1.2.1.card_eq).2 q.2.2.2⟩)
    ⟨fun ⟨(f, g), h⟩ ⟨(f', g'), h'⟩ hq => ?_, fun ⟨⟨t, t', e⟩, he, h, h', hσ, hs⟩ => ?_⟩
    fun ⟨(f, g), h⟩ => ?_).symm
  · obtain ⟨t, e, he⟩ := f
    obtain ⟨t', e', he'⟩ := g
    obtain ⟨s, r, hr⟩ := f'
    obtain ⟨s', r', hr'⟩ := g'
    obtain rfl : e = e' := h.1
    obtain rfl : r = r' := h'.1
    have hq := Subtype.mk.inj hq
    obtain rfl : t = s := congrArg Prod.fst hq
    obtain rfl : t' = s' := congrArg (fun p => p.2.1) hq
    obtain rfl : e = r := congrArg (fun p => p.2.2) hq
    rfl
  · exact ⟨⟨(⟨t, e, h, he⟩, ⟨t', e, h', he⟩), rfl, hσ, (hlt h h' he t.card_eq t'.card_eq).1 hs⟩,
    rfl⟩
  · have hg : flagIndex a g.1 f.2.1 = a g := h.1 ▸ flagIndex_eq a g
    have := congrArg₂ (fun (p : ℕ × ℕ) (x : f.1.label.carrier) =>
      f.1.label.coord p.1 (x * f.1.label.copairingVec p.2))
      (congrArg₂ Prod.mk hg (flagIndex_eq a f)) (eulerPow_zero f.1.label)
    exact Eq.trans (by rw [one_mul]) this.symm

/-- The triangles at the edges of an end, as strands. -/
theorem strand_bijective {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}
    (hf : Set.InjOn f O.vertices) :
    Function.Bijective fun q : {q : SurfaceCell O × Strand W.complex // q.1.cell.image f = q.2.2.1}
      =>
      (⟨(q.1.1, q.1.2.1), q.2.trans_subset q.1.2.2.2.1⟩ :
        {q : SurfaceCell O × SurfaceCell W.complex // q.1.cell.image f ⊆ q.2.cell}) := by
  refine ⟨fun ⟨⟨s, t, e, he⟩, h⟩ ⟨⟨s', t', e', he'⟩, h'⟩ hq => ?_, fun ⟨⟨s, t⟩, h⟩ => ?_⟩
  · have hq := Subtype.mk.inj hq
    obtain rfl : s = s' := congrArg Prod.fst hq
    obtain rfl : t = t' := congrArg Prod.snd hq
    obtain rfl : e = e' := h.symm.trans h'
    rfl
  · have hcard : (s.cell.image f).card = 2 := by
      rw [card_image_of_injOn (hf.mono fun v hv => mem_vertices_of_mem s.mem_faces hv)]
      exact Nat.add_right_cancel s.card_eq
    exact ⟨⟨(s, ⟨t, s.cell.image f, h, hcard⟩), rfl⟩, rfl⟩

include hW in
/-- The tensors at the edges of the outgoing end. -/
theorem finprod_entry_out :
    ∏ᶠ q, Link.entry (W := W) i j 0 a (.inr (.inr q)) =
      ∏ᶠ q : {q : SurfaceCell N.complex × Strand W.complex // q.1.cell.image W.outMap = q.2.2.1},
        q.1.2.1.label.coord (j.1 q.1.1) (q.1.2.1.label.copairingVec (a q.1.2)) := by
  refine (finprod_eq_of_bijective _ (strand_bijective hW.injOn_out) fun q => ?_).symm
  have hg : flagIndex a q.1.2.1 (q.1.1.cell.image W.outMap) = a q.1.2 := q.2 ▸ flagIndex_eq a q.1.2
  have := congrArg₂ (fun (n : ℕ) (x : q.1.2.1.label.carrier) =>
    q.1.2.1.label.coord (j.1 q.1.1) (x * q.1.2.1.label.copairingVec n)) hg
    (eulerPow_zero q.1.2.1.label)
  exact Eq.trans (by rw [one_mul]) this.symm

theorem coord_vec (A : SurfaceAlgebra k) {n m : ℕ} (hn : n < A.rank) (hm : m < A.rank) :
    A.coord n (A.vec m) = if n = m then 1 else 0 := by
  rw [SurfaceAlgebra.coord, SurfaceAlgebra.vec, dif_pos hn, dif_pos hm]
  simp [Finsupp.single_apply, eq_comm]

open Classical in
include hW in
/-- The tensors at the edges of the incoming end. -/
theorem finprod_entry_in :
    ∏ᶠ q, Link.entry (W := W) i j 0 a (.inr (.inl q)) =
      if ∀ (s : SurfaceCell M.complex) (f : Strand W.complex), s.cell.image W.inMap = f.2.1 →
        (a f : ℕ) = i.1 s then 1 else 0 := by
  have := (finite_cells W.complex M.complex W.inMap).2.2.2
  have := Finite.of_injective _ (strand_bijective (W := W) hW.injOn_in).1
  have := Fintype.ofFinite
    {q : SurfaceCell M.complex × Strand W.complex // q.1.cell.image W.inMap = q.2.2.1}
  refine (finprod_eq_of_bijective (f := fun q => if (a q.1.2 : ℕ) = i.1 q.1.1 then 1 else 0) _
    (strand_bijective hW.injOn_in) fun q => ?_).symm.trans ?_
  · obtain ⟨⟨s, f⟩, hq⟩ := q
    have hl : f.1.label = s.label := (exists_isCoface hW.hasFacets f.2.2.2
      (hq ▸ (hW.label_in s.cell s.mem_faces).trans s.label_eq) f.2.2.1).1
    have hg : flagIndex a f.1 (s.cell.image W.inMap) = a f := hq ▸ flagIndex_eq a f
    have := congrArg₂ (fun (n : ℕ) (x : f.1.label.carrier) =>
      f.1.label.coord n (x * f.1.label.vec (i.1 s))) hg (eulerPow_zero f.1.label)
    refine Eq.trans ?_ this.symm
    dsimp only
    rw [one_mul, coord_vec _ (a f).isLt (by rw [hl]; exact (i.1 s).isLt)]
  · rw [finprod_eq_prod_of_fintype, prod_ite_zero, prod_const_one]
    by_cases h : ∀ (s : SurfaceCell M.complex) (f : Strand W.complex),
        s.cell.image W.inMap = f.2.1 → (a f : ℕ) = i.1 s
    · rw [if_pos h, if_pos fun q _ => h _ _ q.2]
    · rw [if_neg h, if_neg fun h' => h fun s f hf => h' ⟨(s, f), hf⟩ (mem_univ _)]

theorem coord_rotation_eq (x : LineMultimodule k) {r r' r₀ : ℕ} (h : r = r') (h₀ : r₀ = 0)
    (hr : x.IsSymmetry r) (hr' : x.IsSymmetry r') (hr₀ : x.IsSymmetry r₀)
    {T T' : Module.End k x.carrier} (hT : T = T') (m n : ℕ) :
    x.coord m (x.rotation r hr (T (x.rotation r₀ hr₀ (x.vec n)))) =
      x.coord m (x.rotation r' hr' (T' (x.vec n))) := by
  subst h hT h₀
  rw [x.rotation_eq_refl 0 hr₀ (pow_zero _)]
  rfl

variable [IsEmpty (PointVertex W.complex)]

/-- The tensors of edges of lines. -/
theorem edgeMatrix_eq (e : LineCell W.complex) (m n : ℕ) :
    (decoration hW d).1.edgeMatrix a e m n =
      e.label.coord m (e.label.rotation (d.1 e).2 (d.2.1 e)
        ((List.ofFn fun i => e.label.act i ((e.label.sheet i).surface.copairingVec
          (a ⟨((d.1 e).1.number.symm i).1, e.cell, ((d.1 e).1.number.symm i).2,
            e.card_eq⟩))).prod (e.label.vec n))) := by
  have hturn : turn d.1 e (head e) = (d.1 e).2 := if_pos (vertex_one e).symm
  have hturn' : turn d.1 e (tail e) = 0 := if_neg fun h =>
    head_ne_tail e ((h.trans (vertex_one e)).symm)
  have hh := (decoration hW d).turn_isSymmetry e _ (head_mem e)
  have ht := (decoration hW d).turn_isSymmetry e _ (tail_mem e)
  refine (GraphChoices.edgeMatrix_eq _ a e hh ht _ _).trans (coord_rotation_eq e.label hturn
    ((congrArg ((e.label.size - 1) * ·) hturn').trans (mul_zero _)) hh (d.2.1 e) _ ?_ _ _)
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun n => congrArg (fun m : ℕ =>
    e.label.act n ((e.label.sheet n).surface.copairingVec m)) ?_)
  exact flagIndex_eq a ⟨((d.1 e).1.number.symm n).1, e.cell, ((d.1 e).1.number.symm n).2,
    e.card_eq⟩

/-- The value of the dual graph of a bordism without points is the state sum of the choices of its
framing. -/
theorem contraction_eq : value.contraction d = (decoration hW d).stateSumMap := by
  classical
  have := finite_endColouring M.complex
  let _ := Fintype.ofFinite (EndColouring M.complex)
  refine LinearMap.ext fun g => funext fun j => (finsum_eq_sum_of_fintype _).symm.trans
    (finsum_congr fun i => congrArg (· * g i) ?_)
  refine Eq.trans (congrArg₂ (· * ·) (regionWeight_eq (decoration hW d).1).symm ?_)
    (stateSum_eq_finsum_links hW i j _ (decoration hW d).anchor_mem).symm
  have hfin : ∀ K : StratifiedComplex (trivialRTLabel k) 0,
      Finite (∀ f : Strand K, Fin f.1.label.rank) ∧
        Finite (∀ e : LineCell K, Fin 2 → Fin e.label.rank) := fun K =>
    ⟨inferInstance, inferInstance⟩
  have := (hfin W.complex).1
  have := (hfin W.complex).2
  let T (a : ∀ f : Strand W.complex, Fin f.1.label.rank) : k := ∏ᶠ t : SurfaceCell W.complex,
    let u := List.ofFn fun n => t.label.vec (a (side t n))
    t.label.frobenius.counit (insertion (ends M.complex N.complex W.inMap W.outMap) t *
      (if W.complex.orient t.cell = 1 then u else u.reverse).prod)
  let E (a : ∀ f : Strand W.complex, Fin f.1.label.rank) : k :=
    ∏ᶠ q : {q : Strand W.complex × Strand W.complex // q.1.2.1 = q.2.2.1 ∧
      (∃ σ, W.complex.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell},
      q.1.1.1.label.coord (a q.1.2) (q.1.1.1.label.copairingVec (a q.1.1))
  let O (a : ∀ f : Strand W.complex, Fin f.1.label.rank) : k :=
    ∏ᶠ q : {q : SurfaceCell N.complex × Strand W.complex // q.1.cell.image W.outMap = q.2.2.1},
      q.1.2.1.label.coord (j.1 q.1.1) (q.1.2.1.label.copairingVec (a q.1.2))
  let L (a : ∀ f : Strand W.complex, Fin f.1.label.rank)
      (x : ∀ e : LineCell W.complex, Fin 2 → Fin e.label.rank) : k :=
    ∏ᶠ e, (decoration hW d).1.edgeMatrix a e (x e 1) (x e 0)
  let Q (v : LineCell W.complex → Fin 2 → ℕ)
      (x : ∀ e : LineCell W.complex, Fin 2 → Fin e.label.rank) : Prop :=
    (∀ e s (p : LineCell M.complex), p.cell.image W.inMap = {v e s} → (x e s : ℕ) = i.2 p) ∧
    (∀ e s (p : LineCell N.complex), p.cell.image W.outMap = {v e s} → (x e s : ℕ) = j.2 p) ∧
    ∀ e e' s s', v e s = v e' s' → (x e s : ℕ) = x e' s'
  have hQ : ∀ x, IsLineState W i j x ↔ Q vertex x := fun x => and_rotate.trans
    (iff_of_eq (congrArg (Q · x) (funext₂ fun e s => (vertex_eq_lineEnd e s).symm)))
  have h := finsum_subtype_and (fun a : ∀ f : Strand W.complex, Fin f.1.label.rank =>
    ∀ (s : SurfaceCell M.complex) (f : Strand W.complex), s.cell.image W.inMap = f.2.1 →
      (a f : ℕ) = i.1 s) (Q vertex) fun a x => T a * E a * O a * L a x
  refine Eq.trans (finsum_congr fun c => ?_) (h.trans (finsum_congr fun a => ?_))
  · exact congrArg (T c.1.1 * E c.1.1 * O c.1.1 * ·) (finprod_congr fun e =>
      (edgeMatrix_eq hW d c.1.1 e _ _).symm)
  refine Eq.trans ?_ (congrArg₂ (· * ·) (finsum_eq_of_bijective (g := fun x => L a x.1) _
    (Equiv.subtypeEquivRight hQ).bijective fun _ => rfl) (congrArg₂ (· * ·)
      (finprod_congr (triangleWeightWith_eq a)) ((finprod_link _).trans (congrArg₂ (· * ·)
        (finprod_entry_inl i j a) (congrArg₂ (· * ·) (finprod_entry_in hW i j a)
          (finprod_entry_out hW i j a)))))).symm
  by_cases h : ∀ (s : SurfaceCell M.complex) (f : Strand W.complex),
      s.cell.image W.inMap = f.2.1 → (a f : ℕ) = i.1 s
  · rw [if_pos h, if_pos h, one_mul, finsum_mul]
    refine finsum_congr fun q => ?_
    simp only [T, E, O, L]
    ring
  · rw [if_neg h, if_neg h, zero_mul, mul_zero, mul_zero, mul_zero]

/-- **The value of the dual graph of a bordism without points** is the state sum of each of its
decorations. -/
theorem contraction_eq_stateSumMap {W : DefectBordism M N}
    [IsEmpty (PointVertex W.toPrebordism.complex)] (d : Framing W.complex W.inMap W.outMap μ ν)
    (D : Decoration W.complex W.inMap W.outMap μ ν) : value.contraction d = D.stateSumMap :=
  (contraction_eq W.isDecorated d).trans (LinearMap.ext fun g => funext fun y => finsum_congr
    fun x => congrArg (· * g x) (congrFun₂ (Decoration.stateSum_eq W.isDecorated _ D) x y))

/-- The value of a bordism with the labels of the theory without points is a state sum. -/
theorem value_comp {X Y : DefectObj (eulerRTData k)} {W : DefectBordism X Y}
    {μ : EndFraming X.complex} {ν : EndFraming Y.complex}
    (d : Framing W.complex W.inMap W.outMap μ ν)
    (D : Decoration ((TrivialRT.toPointed k).bordism W).complex W.inMap W.outMap
      (endFraming fixesStrata_higherLabel X.complex μ)
      (endFraming fixesStrata_higherLabel Y.complex ν))
    (g : EndColouring (X.complex.mapLabel higherLabel) → k) :
    value d (g ∘ endColouring fixesStrata_higherLabel X.complex) =
      D.stateSumMap g ∘ endColouring fixesStrata_higherLabel Y.complex :=
  funext fun b => (contraction_framing fixesStrata_higherLabel d g b).symm.trans (congrFun
    (LinearMap.congr_fun (contraction_eq_stateSumMap (W := (TrivialRT.toPointed k).bordism W)
      (framing fixesStrata_higherLabel d) D) g) _)

end FurtherTheory.EulerRT
