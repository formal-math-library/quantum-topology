/-
The gluing law of the field theory of a rank two Frobenius algebra on dotted surfaces.
-/
import Canon.Lemmas.BarNatan.CapComp
import Canon.Lemmas.BarNatan.DottedComp
import Canon.Lemmas.BarNatan.KhovanovMatrix
import Canon.Lemmas.Links3.Khovanov.FrobeniusSum
import Canon.Published3.Khovanov.DottedEntry

/-!
# The gluing law for the matrices of dotted surfaces

For the Frobenius algebra `A = R[X]/(X² - hX - t)` the matrix of a composite of two dotted
cobordisms between collections of circles is the product of their matrices, and the matrix of a
product cobordism is the identity.

## Main results

* `Published3.dottedEntry_comp`, `Published3.dottedEntry_id`: the matrices are functorial.
* `Published3.dottedEntry_ofCobordism`: for `h = t = 0` they are those of Khovanov's field theory.
* `Published3.dottedEntry_neck_comp`: the neck-cutting relation.
-/

namespace Published3

open BarNatan Finset KhovanovB
open scoped QuadraticAlgebra

universe u

variable {R : Type u} [CommRing R] (h t : R)

/-- The bases `1`, `X` and `X - h`, `1` of the algebra are dual for the pairing `ε (p q)`. -/
theorem rankTwoCounit_dual (p q : QuadraticAlgebra R t h) :
    rankTwoCounit h t (p * (ω - algebraMap R _ h)) * rankTwoCounit h t q +
      rankTwoCounit h t p * rankTwoCounit h t (q * ω) = rankTwoCounit h t (p * q) := by
  simp only [rankTwoCounit, QuadraticAlgebra.imₗ, LinearMap.coe_mk, AddHom.coe_mk,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]
  ring

variable {O O' O'' : Smoothing 0}

section Glue

variable (C : DottedCobordism O O') (C' : DottedCobordism O' O'')

/-- The number of dots of a piece of the stack of two dotted cobordisms. -/
def pieceDots : Cobordism.Piece O O' O'' → ℕ
  | Sum.inl r => r.sup C.dots
  | Sum.inr r => r.sup C'.dots

/-- The element of the algebra at a piece of the stack of two dotted cobordisms: `X` for each dot
and each incoming circle with the label `X`, the handle element for each handle and `X - h` for each
outgoing circle with the label `1`. -/
def pieceElement (S : Finset O.Loop) (S'' : Finset O''.Loop) (x : Cobordism.Piece O O' O'') :
    QuadraticAlgebra R t h :=
  ω ^ (pieceDots C C' x + Cobordism.pieceMarks O' S univ x) *
    (ω - algebraMap R _ h + ω) ^ C.toCobordism.pieceGenus C'.toCobordism x *
      (ω - algebraMap R _ h) ^ Cobordism.pieceMarks O' ∅ S'' x

theorem componentValue_eq (g n m : ℕ) :
    componentValue h t g n m = rankTwoCounit h t
      (ω ^ n * (ω - algebraMap R _ h + ω) ^ g * (ω - algebraMap R _ h) ^ m) := by
  rw [componentValue, show (2 * ω - algebraMap R _ h : QuadraticAlgebra R t h) =
    ω - algebraMap R _ h + ω by ring]

/-- The factor of a component of the lower cobordism. -/
theorem componentValue_inl (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop)
    {r : Finset (Port O O')} (hr : r ∈ univ.image C.toCobordism.cls) :
    componentValue h t (r.sup C.genus) (r.sup C.dots + #{l ∈ S | Sum.inr (Sum.inl l) ∈ r})
        #{l ∈ S'ᶜ | Sum.inr (Sum.inr l) ∈ r} =
      rankTwoCounit h t (vertexElement (ω - algebraMap R _ h) ω (C.toCobordism.lowEnd O'')
        (C'.toCobordism.upEnd O) (pieceElement h t C C' S S'') univ S' (Sum.inl r)) := by
  obtain ⟨p, -, rfl⟩ := mem_image.1 hr
  have h1 : (univ \ S').filter (fun l => C.toCobordism.lowEnd O'' l =
      Sum.inl (C.toCobordism.cls p)) =
      S'ᶜ.filter fun l => Sum.inr (Sum.inr l) ∈ C.toCobordism.cls p := by
    rw [compl_eq_univ_sdiff]
    refine filter_congr fun l _ => ?_
    rw [Cobordism.lowEnd, Sum.inl.injEq, Cobordism.cls_eq_iff_mem]
  have h2 : S'.filter (fun l => C'.toCobordism.upEnd O l = Sum.inl (C.toCobordism.cls p)) = ∅ :=
    filter_eq_empty_iff.2 fun l _ h => by simp [Cobordism.upEnd] at h
  rw [componentValue_eq, vertexElement, h1, h2, card_empty, pow_zero, mul_one, pieceElement,
    pieceDots, Cobordism.pieceMarks, Cobordism.pieceMarks, filter_empty, card_empty, pow_zero,
    mul_one, Cobordism.pieceGenus]
  rfl

/-- The factor of a component of the upper cobordism. -/
theorem componentValue_inr (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop)
    {r : Finset (Port O' O'')} (hr : r ∈ univ.image C'.toCobordism.cls) :
    componentValue h t (r.sup C'.genus) (r.sup C'.dots + #{l ∈ S' | Sum.inr (Sum.inl l) ∈ r})
        #{l ∈ S''ᶜ | Sum.inr (Sum.inr l) ∈ r} =
      rankTwoCounit h t (vertexElement (ω - algebraMap R _ h) ω (C.toCobordism.lowEnd O'')
        (C'.toCobordism.upEnd O) (pieceElement h t C C' S S'') univ S' (Sum.inr r)) := by
  obtain ⟨p, -, rfl⟩ := mem_image.1 hr
  have h1 : (univ \ S').filter (fun l => C.toCobordism.lowEnd O'' l =
      Sum.inr (C'.toCobordism.cls p)) = ∅ :=
    filter_eq_empty_iff.2 fun l _ h => by simp [Cobordism.lowEnd] at h
  have h2 : S'.filter (fun l => C'.toCobordism.upEnd O l = Sum.inr (C'.toCobordism.cls p)) =
      S'.filter fun l => Sum.inr (Sum.inl l) ∈ C'.toCobordism.cls p := by
    refine filter_congr fun l _ => ?_
    rw [Cobordism.upEnd, Sum.inr.injEq, Cobordism.cls_eq_iff_mem]
  rw [componentValue_eq, vertexElement, h1, h2, card_empty, pow_zero, one_mul, pieceElement,
    pieceDots, Cobordism.pieceMarks, Cobordism.pieceMarks, compl_univ, filter_empty, card_empty,
    add_zero, Cobordism.pieceGenus, pow_add]
  congr 1
  ring_nf
  rfl

/-- The product of two matrix entries, in terms of the pieces of the stack. -/
theorem dottedEntry_mul (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop) :
    dottedEntry h t C S S' * dottedEntry h t C' S' S'' =
      (C.closed.map fun c => componentValue h t c.1 c.2 0).prod *
        (C'.closed.map fun c => componentValue h t c.1 c.2 0).prod *
        ∏ x ∈ C.toCobordism.pieces C'.toCobordism, rankTwoCounit h t
          (vertexElement (ω - algebraMap R _ h) ω (C.toCobordism.lowEnd O'')
            (C'.toCobordism.upEnd O) (pieceElement h t C C' S S'') univ S' x) := by
  rw [dottedEntry, dottedEntry, Cobordism.pieces, prod_disjSum,
    prod_congr rfl fun r hr => componentValue_inl h t C C' S S' S'' hr,
    prod_congr rfl fun r hr => componentValue_inr h t C C' S S' S'' hr]
  ring

/-- The number of dots of a glued component is that of its pieces. -/
theorem sum_pieceDots (z : Cobordism.Mid O O' O'') :
    ∑ x ∈ C.toCobordism.pieces C'.toCobordism with
        C.toCobordism.pieceLabel C'.toCobordism x = C.toCobordism.glueCls C'.toCobordism z,
      pieceDots C C' x = C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) := by
  rw [Cobordism.filter_pieces, sum_disjSum]
  rfl

/-- The incoming circles with the label `X` among the ports in `K` of the stack. -/
def stackIn (S : Finset O.Loop) (K : Finset (Cobordism.Mid O O' O'')) : ℕ :=
  #{l ∈ S | Sum.inr (Sum.inl l) ∈ K}

/-- The outgoing circles with the label `1` among the ports in `K` of the stack. -/
def stackOut (S'' : Finset O''.Loop) (K : Finset (Cobordism.Mid O O' O'')) : ℕ :=
  #{l ∈ S''ᶜ | Sum.inr (Sum.inr (Sum.inr l)) ∈ K}

/-- The sum over the states of the middle circles of the products of two matrix entries, as a
product over the glued components of the stack. -/
theorem sum_dottedEntry_mul (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    ∑ S' : Finset O'.Loop, dottedEntry h t C S S' * dottedEntry h t C' S' S'' =
      (C.closed.map fun c => componentValue h t c.1 c.2 0).prod *
        (C'.closed.map fun c => componentValue h t c.1 c.2 0).prod *
        ∏ K ∈ univ.image (C.toCobordism.glueCls C'.toCobordism),
          componentValue h t (C.toCobordism.glueGenus C'.toCobordism K)
            (C.glueDots C' K + stackIn S K) (stackOut S'' K) := by
  obtain ⟨γ, hγ, hP⟩ := exists_frobeniusSum_eq (rankTwoCounit h t) (ω - algebraMap R _ h) ω
    (rankTwoCounit_dual h t) (C.toCobordism.pieceLabel C'.toCobordism) univ
    (C.toCobordism.pieces C'.toCobordism) (C.toCobordism.lowEnd O'') (C'.toCobordism.upEnd O)
    (fun l _ => ⟨inl_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _)),
      inr_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _))⟩)
    (fun l _ => by
      rw [Cobordism.lowEnd, Cobordism.upEnd, Cobordism.pieceLabel_inl_cls,
        Cobordism.pieceLabel_inr_cls]
      rfl)
    (fun x hx y hy h => by
      obtain ⟨z, hz, hzx⟩ := C.toCobordism.exists_pieceLabel_eq C'.toCobordism hx
      obtain ⟨z', hz', hzy⟩ := C.toCobordism.exists_pieceLabel_eq C'.toCobordism hy
      rw [hz, hz', Cobordism.glueCls_eq_iff] at h
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzx)
        (Relation.EqvGen.trans _ _ _ (C.toCobordism.eqvGen_pieceOf C'.toCobordism h) hzy))
  have hsum := hP (pieceElement h t C C' S S'')
  rw [frobeniusSum, powerset_univ] at hsum
  rw [sum_congr rfl fun S' _ => dottedEntry_mul h t C C' S S' S'', ← mul_sum, hsum,
    Cobordism.image_pieceLabel]
  congr 1
  refine prod_congr rfl fun K hK => ?_
  have hγK := hγ K (by rwa [Cobordism.image_pieceLabel])
  obtain ⟨z, -, rfl⟩ := mem_image.1 hK
  have h1 := C.toCobordism.sum_pieceMarks C'.toCobordism z S univ
  have h2 := C.toCobordism.sum_pieceMarks C'.toCobordism z ∅ S''
  rw [Cobordism.stackMarks, compl_univ, filter_empty, card_empty, add_zero] at h1
  rw [Cobordism.stackMarks, filter_empty, card_empty, zero_add] at h2
  rw [componentValue_eq, C.toCobordism.glueGenus_eq_sum_add C'.toCobordism z _ hγK,
    ← sum_pieceDots, stackIn, stackOut, ← h1, ← h2]
  simp only [pieceElement]
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, sum_add_distrib, pow_add _ (∑ x ∈ _, Cobordism.pieceGenus _ _ x)]
  congr 1
  ring

/-- The number of dots of a component of the composite is that of the glued component. -/
theorem sup_dots_keptPorts {z : Cobordism.Mid O O' O''} {x : Port O O''}
    (hx : Cobordism.keepPort O' x ∈ C.toCobordism.glueCls C'.toCobordism z) :
    (Cobordism.keptPorts O' (C.toCobordism.glueCls C'.toCobordism z)).sup (C.comp C').dots =
      C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) := by
  have hc : ∀ y ∈ Cobordism.keptPorts O' (C.toCobordism.glueCls C'.toCobordism z),
      (C.comp C').dots y = C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) := by
    intro y hy
    rw [Cobordism.keptPorts, mem_filter, Cobordism.mem_glueCls] at hy
    change C.glueDots C' (C.toCobordism.glueCls C'.toCobordism (Cobordism.keepPort O' y)) = _
    rw [(C.toCobordism.glueCls_eq_iff C'.toCobordism).2 hy.2]
  rw [sup_congr rfl hc]
  exact sup_const ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩ _

/-- A matrix entry of a composite, as a product over the glued components of the stack. -/
theorem dottedEntry_comp_eq (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    dottedEntry h t (C.comp C') S S'' =
      (C.closed.map fun c => componentValue h t c.1 c.2 0).prod *
        (C'.closed.map fun c => componentValue h t c.1 c.2 0).prod *
        ∏ K ∈ univ.image (C.toCobordism.glueCls C'.toCobordism),
          componentValue h t (C.toCobordism.glueGenus C'.toCobordism K)
            (C.glueDots C' K + stackIn S K) (stackOut S'' K) := by
  have hcl : ((C.comp C').closed.map fun c => componentValue h t c.1 c.2 0).prod =
      (C.closed.map fun c => componentValue h t c.1 c.2 0).prod *
        (C'.closed.map fun c => componentValue h t c.1 c.2 0).prod *
        ∏ K ∈ (univ.image (C.toCobordism.glueCls C'.toCobordism)).filter
            fun K => ∀ x, Cobordism.keepPort O' x ∉ K,
          componentValue h t (C.toCobordism.glueGenus C'.toCobordism K)
            (C.glueDots C' K + stackIn S K) (stackOut S'' K) := by
    change ((C.closed + C'.closed +
      ((univ.image (C.toCobordism.glueCls C'.toCobordism)).filter
        fun K => ∀ x, Cobordism.keepPort O' x ∉ K).val.map
        fun K => (C.toCobordism.glueGenus C'.toCobordism K, C.glueDots C' K)).map
          fun c => componentValue h t c.1 c.2 0).prod = _
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      Multiset.map_map]
    congr 1
    refine prod_congr rfl fun K hK => ?_
    have hK' := (mem_filter.1 hK).2
    have h1 : S.filter (fun l => (Sum.inr (Sum.inl l) : Cobordism.Mid O O' O'') ∈ K) = ∅ :=
      filter_eq_empty_iff.2 fun l _ => hK' (Sum.inr (Sum.inl l))
    have h2 : S''ᶜ.filter
        (fun l => (Sum.inr (Sum.inr (Sum.inr l)) : Cobordism.Mid O O' O'') ∈ K) = ∅ :=
      filter_eq_empty_iff.2 fun l _ => hK' (Sum.inr (Sum.inr l))
    rw [Function.comp_apply, stackIn, stackOut, h1, h2, card_empty, card_empty, add_zero]
  have hop : ∏ r ∈ univ.image (C.comp C').toCobordism.cls,
      componentValue h t (r.sup (C.comp C').genus)
        (r.sup (C.comp C').dots + #{l ∈ S | Sum.inr (Sum.inl l) ∈ r})
        #{l ∈ S''ᶜ | Sum.inr (Sum.inr l) ∈ r} =
        ∏ K ∈ (univ.image (C.toCobordism.glueCls C'.toCobordism)).filter
            fun K => ¬ ∀ x, Cobordism.keepPort O' x ∉ K,
          componentValue h t (C.toCobordism.glueGenus C'.toCobordism K)
            (C.glueDots C' K + stackIn S K) (stackOut S'' K) := by
    change ∏ r ∈ univ.image (C.toCobordism.comp C'.toCobordism).cls, _ = _
    rw [Cobordism.image_cls_comp, prod_image fun K₁ h₁ K₂ h₂ h =>
      C.toCobordism.keptPorts_injOn C'.toCobordism h₁ h₂ h]
    refine prod_congr rfl fun K hK => ?_
    simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not] at hK
    obtain ⟨⟨z, rfl⟩, x, hx⟩ := hK
    have hg := C.toCobordism.sup_genus_keptPorts C'.toCobordism hx
    rw [sup_dots_keptPorts C C' hx]
    change componentValue h t ((Cobordism.keptPorts O' _).sup
      (C.toCobordism.comp C'.toCobordism).genus) _ _ = _
    have e1 : S.filter (fun l => Sum.inr (Sum.inl l) ∈
        Cobordism.keptPorts O' (C.toCobordism.glueCls C'.toCobordism z)) =
        S.filter fun l => Sum.inr (Sum.inl l) ∈ C.toCobordism.glueCls C'.toCobordism z :=
      filter_congr fun l _ => by
        rw [Cobordism.keptPorts, mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    have e2 : S''ᶜ.filter (fun l => Sum.inr (Sum.inr l) ∈
        Cobordism.keptPorts O' (C.toCobordism.glueCls C'.toCobordism z)) =
        S''ᶜ.filter fun l => Sum.inr (Sum.inr (Sum.inr l)) ∈
          C.toCobordism.glueCls C'.toCobordism z :=
      filter_congr fun l _ => by
        rw [Cobordism.keptPorts, mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [hg, stackIn, stackOut, e1, e2]
  rw [dottedEntry, hcl, hop, ← prod_filter_mul_prod_filter_not
    (univ.image (C.toCobordism.glueCls C'.toCobordism))
    (fun K => ∀ x, Cobordism.keepPort O' x ∉ K)]
  ring

end Glue

/-- **The gluing law**: the matrix of a composite of two dotted cobordisms is the product of their
matrices. -/
theorem dottedEntry_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'')
    (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    dottedEntry h t (C.comp C') S S'' =
      ∑ S' : Finset O'.Loop, dottedEntry h t C S S' * dottedEntry h t C' S' S'' := by
  rw [dottedEntry_comp_eq, sum_dottedEntry_mul]

/-! ### Values of a component -/

theorem componentValue_zero_zero_zero : componentValue h t 0 0 0 = 0 := by
  simp [componentValue, rankTwoCounit]

theorem componentValue_zero_one_zero : componentValue h t 0 1 0 = 1 := by
  simp [componentValue, rankTwoCounit]

theorem componentValue_zero_zero_one : componentValue h t 0 0 1 = 1 := by
  simp [componentValue, rankTwoCounit, QuadraticAlgebra.algebraMap_im]

theorem componentValue_zero_one_one : componentValue h t 0 1 1 = 0 := by
  simp [componentValue, rankTwoCounit, QuadraticAlgebra.algebraMap_im,
    QuadraticAlgebra.algebraMap_re]

theorem componentValue_zero_zero_two : componentValue h t 0 0 2 = -h := by
  simp [componentValue, rankTwoCounit, pow_two, QuadraticAlgebra.algebraMap_im,
    QuadraticAlgebra.algebraMap_re]

/-- The value of a component for `h = t = 0` is the one of Khovanov's field theory. -/
theorem componentValue_zero (g n m : ℕ) :
    componentValue (0 : R) 0 g n m = Cobordism.markFactor g (n + m) := by
  have key : ∀ k : ℕ, ((ω : QuadraticAlgebra R 0 0) ^ k).im = if k = 1 then 1 else 0 := by
    intro k
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [pow_add, pow_two, QuadraticAlgebra.omega_mul_omega_eq_add]
      simp
  have h1 : (ω : QuadraticAlgebra R 0 0) ^ n * (2 * ω - algebraMap R _ 0) ^ g *
      (ω - algebraMap R _ 0) ^ m = (2 ^ g : ℤ) • (ω : QuadraticAlgebra R 0 0) ^ (g + (n + m)) := by
    rw [map_zero, sub_zero, sub_zero, mul_pow, zsmul_eq_mul]
    push_cast
    ring
  rw [componentValue, h1, map_zsmul, Cobordism.markFactor, rankTwoCounit]
  change (2 ^ g : ℤ) • ((ω : QuadraticAlgebra R 0 0) ^ (g + (n + m))).im = _
  rw [key, zsmul_eq_mul, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_zero]

/-- For `h = t = 0` a cobordism without dots has the matrix of Khovanov's field theory. -/
theorem dottedEntry_ofCobordism (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    dottedEntry (0 : R) 0 (DottedCobordism.ofCobordism C) S S' = C.khovanovEntry S S' := by
  rw [dottedEntry, Cobordism.khovanovEntry, Int.cast_mul, Int.cast_prod, Int.cast_multiset_prod,
    Multiset.map_map]
  refine congrArg₂ (· * ·) (prod_congr rfl fun r _ => ?_) ?_
  · rw [componentValue_zero]
    have h0 : (r.sup fun _ => 0 : ℕ) = 0 := sup_bot r
    change (Cobordism.markFactor (r.sup C.genus) ((r.sup fun _ => 0) + _ + _) : R) = _
    rw [h0, zero_add]
    rfl
  · change (Multiset.map _ (C.closed.map _)).prod = _
    rw [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun g _ => componentValue_zero g 0 0)

/-! ### Cobordisms given by a labelling of their ports -/

/-- The matrix entries of a dotted cobordism whose components are the fibres of a labelling `f`
of its ports, the component with label `c` having genus `g c` and `d c` dots. -/
theorem dottedEntry_eq_prod_label {L : Type*} [DecidableEq L] (C : DottedCobordism O O')
    (f : Port O O' → L) (g d : L → ℕ) (hf : ∀ x y, C.rel.r x y ↔ f x = f y)
    (hg : ∀ x, C.genus x = g (f x)) (hd : ∀ x, C.dots x = d (f x)) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    dottedEntry h t C S S' =
      (∏ c ∈ univ.image f, componentValue h t (g c)
        (d c + #{l ∈ S | f (Sum.inr (Sum.inl l)) = c}) #{l ∈ S'ᶜ | f (Sum.inr (Sum.inr l)) = c}) *
        (C.closed.map fun c => componentValue h t c.1 c.2 0).prod := by
  have hcls : ∀ x, C.toCobordism.cls x = univ.filter fun y => f y = f x :=
    Cobordism.cls_eq_filter_of_label C.toCobordism f hf
  have himg : univ.image C.toCobordism.cls =
      (univ.image f).image fun c => univ.filter fun y => f y = c := by
    rw [image_image]
    exact image_congr fun x _ => hcls x
  have hinj : Set.InjOn (fun c => univ.filter fun y => f y = c) (univ.image f : Finset L) := by
    intro c hc c' _ h
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    have hx : x ∈ univ.filter fun y => f y = c' := by
      rw [← show (univ.filter fun y => f y = f x) = univ.filter fun y => f y = c' from h]
      exact mem_filter.2 ⟨mem_univ _, rfl⟩
    exact (mem_filter.1 hx).2
  rw [dottedEntry, himg, prod_image hinj]
  congr 1
  refine prod_congr rfl fun c hc => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hc
  have hsup : (C.toCobordism.cls x).sup C.genus = g (f x) :=
    (C.toCobordism.sup_genus_cls x).trans (hg x)
  have e1 : S.filter (fun l => Sum.inr (Sum.inl l) ∈ C.toCobordism.cls x) =
      S.filter fun l => f (Sum.inr (Sum.inl l)) = f x :=
    filter_congr fun l _ => by
      rw [hcls, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have e2 : S'ᶜ.filter (fun l => Sum.inr (Sum.inr l) ∈ C.toCobordism.cls x) =
      S'ᶜ.filter fun l => f (Sum.inr (Sum.inr l)) = f x :=
    filter_congr fun l _ => by
      rw [hcls, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  rw [← hcls x, C.sup_dots_cls, hd, hsup, e1, e2]

/-- The matrix of the product cobordism is the identity matrix. -/
theorem dottedEntry_id (O : Smoothing 0) (S S' : Finset O.Loop) :
    dottedEntry h t (DottedCobordism.id O) S S' = if S = S' then 1 else 0 := by
  -- the circle of a port names the cylinder over this circle
  let f : Port O O → O.Loop := Sum.elim (fun i => i.elim0) (Sum.elim id id)
  have hf : ∀ x y, (DottedCobordism.id O).rel.r x y ↔ f x = f y := by
    intro x y
    change Cobordism.idLabel O x = Cobordism.idLabel O y ↔ _
    rcases x with i | l | l
    · exact i.elim0
    all_goals
      rcases y with i | m | m
      · exact i.elim0
      all_goals simp [Cobordism.idLabel, f]
  have himg : univ.image f = univ :=
    eq_univ_of_forall fun l => mem_image.2 ⟨Sum.inr (Sum.inl l), mem_univ _, rfl⟩
  have hclosed : (DottedCobordism.id O).closed = 0 := rfl
  rw [dottedEntry_eq_prod_label h t _ f (fun _ => 0) (fun _ => 0) hf (fun _ => rfl) fun _ => rfl,
    himg, hclosed, Multiset.map_zero, Multiset.prod_zero, mul_one]
  have key : ∀ l : O.Loop, componentValue h t 0
      (0 + #{l' ∈ S | f (Sum.inr (Sum.inl l')) = l}) #{l' ∈ S'ᶜ | f (Sum.inr (Sum.inr l')) = l} =
      if (l ∈ S ↔ l ∈ S') then 1 else 0 := by
    intro l
    change componentValue h t 0 (0 + #{l' ∈ S | l' = l}) #{l' ∈ S'ᶜ | l' = l} = _
    by_cases h1 : l ∈ S <;> by_cases h2 : l ∈ S' <;>
      simp [filter_eq', h1, h2, componentValue_zero_zero_zero, componentValue_zero_one_zero,
        componentValue_zero_zero_one, componentValue_zero_one_one]
  rw [prod_congr rfl fun l _ => key l]
  by_cases hS : S = S'
  · rw [if_pos hS, hS]
    exact prod_eq_one fun l _ => if_pos Iff.rfl
  · rw [if_neg hS]
    obtain ⟨l, hl⟩ : ∃ l, ¬ (l ∈ S ↔ l ∈ S') := by
      by_contra hcon
      exact hS (Finset.ext fun l => not_not.1 fun hl => hcon ⟨l, hl⟩)
    exact prod_eq_zero (mem_univ l) (if_neg hl)

/-! ### The local relations -/

/-- One more closed component multiplies the matrix by its value. -/
theorem dottedEntry_addClosed (C : DottedCobordism O O') (g d : ℕ) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    dottedEntry h t (C.addClosed g d) S S' = componentValue h t g d 0 * dottedEntry h t C S S' := by
  have hc : (C.addClosed g d).closed = (g, d) ::ₘ C.closed := rfl
  rw [dottedEntry, hc, Multiset.map_cons, Multiset.prod_cons, dottedEntry, mul_left_comm]
  rfl

/-- The matrix of a dotted cobordism with a sphere without dots is zero. -/
theorem dottedEntry_eq_zero_of_mem_closed (C : DottedCobordism O O') (hC : (0, 0) ∈ C.closed)
    (S : Finset O.Loop) (S' : Finset O'.Loop) : dottedEntry h t C S S' = 0 :=
  mul_eq_zero_of_right _ (Multiset.prod_eq_zero
    (Multiset.mem_map.2 ⟨(0, 0), hC, componentValue_zero_zero_zero h t⟩))

/-- The contribution of `n` further outgoing circles to a matrix entry, when they bound surfaces of
genus `0`, the circle `j` lying on the component named `lab j` with `δ (lab j)` dots, and when `U`
is the set of those with the label `X`. -/
def newFactor {n : ℕ} (lab : Fin n → Fin n) (δ : Fin n → ℕ) (U : Finset (Fin n)) : R :=
  ∏ j ∈ univ.image lab, componentValue h t 0 (δ j) #{j' ∈ Uᶜ | lab j' = j}

/-- The matrix entries of a dotted cobordism from `O` to `O` with `n` further circles, made of the
product `O × I` and of surfaces of genus `0` bounded by the new circles. -/
theorem dottedEntry_cap {n : ℕ} (lab : Fin n → Fin n) (δ : Fin n → ℕ)
    (C : DottedCobordism O (O.addLoops n))
    (hrel : ∀ x y, C.rel.r x y ↔ Cobordism.capLabel O lab x = Cobordism.capLabel O lab y)
    (hgenus : ∀ x, C.genus x = 0)
    (hdots : ∀ x, C.dots x = Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) δ)
      (Cobordism.capLabel O lab x)) (hclosed : C.closed = 0)
    (S : Finset O.Loop) (T : Finset (O.addLoops n).Loop) :
    dottedEntry h t C S T =
      (∏ l : O.Loop, componentValue h t 0 #{l' ∈ S | l' = l} #{m ∈ Tᶜ | m = O.oldLoop n l}) *
        newFactor h t lab δ (univ.filter fun j => O.newLoop j ∈ T) := by
  have himg : univ.image (Cobordism.capLabel O lab) =
      (∅ : Finset (Fin 0)).disjSum ((univ : Finset O.Loop).disjSum (univ.image lab)) := by
    ext c
    rcases c with i | l | j
    · exact i.elim0
    · simp only [mem_image, mem_univ, true_and, inr_mem_disjSum, inl_mem_disjSum, iff_true]
      exact ⟨Sum.inr (Sum.inl l), rfl⟩
    · simp only [mem_image, mem_univ, true_and, inr_mem_disjSum]
      constructor
      · rintro ⟨x, hx⟩
        rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j', rfl⟩
        · exact i.elim0
        · simp at hx
        · simp at hx
        · exact ⟨j', by simpa using hx⟩
      · rintro ⟨j', rfl⟩
        exact ⟨Sum.inr (Sum.inr (O.newLoop j')), by simp⟩
  rw [dottedEntry_eq_prod_label h t C (Cobordism.capLabel O lab) (fun _ => 0) _ hrel hgenus hdots,
    hclosed, Multiset.map_zero, Multiset.prod_zero, mul_one, himg, prod_disjSum, prod_disjSum,
    prod_empty, one_mul, newFactor]
  congr 1
  · refine prod_congr rfl fun l _ => ?_
    have e1 : S.filter (fun l' => Cobordism.capLabel O lab (Sum.inr (Sum.inl l')) =
        Sum.inr (Sum.inl l)) = S.filter fun l' => l' = l :=
      filter_congr fun l' _ => by simp
    have e2 : Tᶜ.filter (fun m => Cobordism.capLabel O lab (Sum.inr (Sum.inr m)) =
        Sum.inr (Sum.inl l)) = Tᶜ.filter fun m => m = O.oldLoop n l :=
      filter_congr fun m _ => by
        rcases O.addLoops_cases m with ⟨l', rfl⟩ | ⟨j, rfl⟩
        · simp [(O.oldLoop_injective (n := n)).eq_iff]
        · simp [(O.oldLoop_ne_newLoop l j).symm]
    rw [e1, e2]
    simp
  · refine prod_congr rfl fun j _ => ?_
    have e1 : S.filter (fun l' => Cobordism.capLabel O lab (Sum.inr (Sum.inl l')) =
        Sum.inr (Sum.inr j)) = ∅ := filter_eq_empty_iff.2 fun l _ h => by simp at h
    have e2 : Tᶜ.filter (fun m => Cobordism.capLabel O lab (Sum.inr (Sum.inr m)) =
        Sum.inr (Sum.inr j)) =
        ((univ.filter fun j => O.newLoop j ∈ T)ᶜ.filter fun j' => lab j' = j).map
          ⟨O.newLoop, O.newLoop_injective⟩ := by
      ext m
      simp only [mem_filter, mem_compl, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hm, h⟩
        rcases O.addLoops_cases m with ⟨l', rfl⟩ | ⟨j', rfl⟩
        · simp at h
        · exact ⟨j', ⟨hm, by simpa using h⟩, rfl⟩
      · rintro ⟨j', ⟨hj', hσ⟩, rfl⟩
        exact ⟨hj', by simpa using hσ⟩
    rw [e1, e2, card_empty, card_map]
    simp

/-- Neck cutting for the contributions of two new circles. -/
theorem newFactor_neck (U : Finset (Fin 2)) :
    newFactor h t (fun _ => 0) (fun _ => 0) U =
      newFactor h t id ![1, 0] U + newFactor h t id ![0, 1] U - h * newFactor h t id ![0, 0] U := by
  have hU : ∀ U : Finset (Fin 2), U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = univ := by decide
  have h0 : univ.image (fun _ : Fin 2 => (0 : Fin 2)) = {0} := by decide
  have h1 : univ.image (id : Fin 2 → Fin 2) = {0, 1} := by decide
  have h2 : #({0}ᶜ : Finset (Fin 2)) = 1 := rfl
  have h3 : #({1}ᶜ : Finset (Fin 2)) = 1 := rfl
  rcases hU U with rfl | rfl | rfl | rfl <;>
    simp [newFactor, h0, h1, h2, h3, filter_eq', componentValue_zero_zero_zero,
      componentValue_zero_one_zero, componentValue_zero_zero_one, componentValue_zero_one_one,
      componentValue_zero_zero_two]

/-- **Neck cutting**: a tube joining two circles is the sum of the two pairs of disks one of which
carries a dot, minus `h` times the pair of disks without dots. -/
theorem dottedEntry_neck_comp (D : DottedCobordism (O.addLoops 2) O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    dottedEntry h t ((DottedCobordism.neck O).comp D) S S' =
      dottedEntry h t ((DottedCobordism.caps O ![1, 0]).comp D) S S' +
        dottedEntry h t ((DottedCobordism.caps O ![0, 1]).comp D) S S' -
        h * dottedEntry h t ((DottedCobordism.caps O ![0, 0]).comp D) S S' := by
  have hcaps : ∀ (d : Fin 2 → ℕ) (x : Port O (O.addLoops 2)), DottedCobordism.capDots O d x =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) d) (Cobordism.capLabel O id x) := by
    intro d x
    rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
    · exact i.elim0
    · rfl
    · rfl
    · rfl
  have hneck : ∀ T, dottedEntry h t (DottedCobordism.neck O) S T =
      dottedEntry h t (DottedCobordism.caps O ![1, 0]) S T +
        dottedEntry h t (DottedCobordism.caps O ![0, 1]) S T -
        h * dottedEntry h t (DottedCobordism.caps O ![0, 0]) S T := by
    intro T
    rw [dottedEntry_cap h t (fun _ => 0) (fun _ => 0) _ (fun _ _ => Iff.rfl)
        (fun x => by
          rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
          · exact i.elim0
          all_goals rfl)
        (fun x => by
          rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
          · exact i.elim0
          all_goals rfl) (Multiset.map_zero _),
      dottedEntry_cap h t id ![1, 0] _ (fun _ _ => Iff.rfl) (fun _ => rfl) (hcaps _) rfl,
      dottedEntry_cap h t id ![0, 1] _ (fun _ _ => Iff.rfl) (fun _ => rfl) (hcaps _) rfl,
      dottedEntry_cap h t id ![0, 0] _ (fun _ _ => Iff.rfl) (fun _ => rfl) (hcaps _) rfl,
      newFactor_neck]
    ring
  rw [dottedEntry_comp, dottedEntry_comp, dottedEntry_comp, dottedEntry_comp, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [hneck]
  ring

end Published3
