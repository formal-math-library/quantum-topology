/-
Sums over tuples as products of series.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Product
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Option

/-!
# Series of tuples

Let finitely many families of weighted classes be finite below for one level.  The series of
their tuples against a series `f` puts at `h` the sum, over a term of `f` and one member of each
family whose classes add up to `h`, of the product of the weights.  When the series of every
family is killed to a monomial by a binomial `g - 1`, the product of the binomials carries the
series of tuples to the product of the monomials times `f`.

## Main definitions

* `GroupRing.tupleSeries`: the series of tuples against a series.

## Main results

* `GroupRing.seriesAction_prod_tupleSeries`: the binomials kill the families.
* `GroupRing.mapSeries_eq_seriesAction_of_tuples`: the distinguished family from the tuples,
  and `GroupRing.seriesAction_prod_eq_of_tuples`: the binomials times the series of all tuples.
* `GroupRing.mapSeries_sum_option_sum`: tuples with two families taken as one.
* `GroupRing.mapSeries_sum_option`: tuples with one family more.
* `GroupRing.seriesAction_single_tuples_apply`: the coefficient as a sum over the tuples of one
  class.
-/

namespace GroupRing

open AddMonoidAlgebra

variable {R G : Type*} [CommRing R] [AddCommGroup G]

/-- Push-forward along an equivalence of the sources. -/
theorem mapSeries_comp_equiv {α β γ : Type*} (e : α ≃ β) (π : β → γ) (f : β → R) :
    mapSeries (π ∘ e) (f ∘ e) = mapSeries π f := by
  funext b
  simp only [mapSeries, finsum_mem_def]
  exact finsum_eq_of_bijective e e.bijective fun a => rfl

/-- A product pushed forward after a push-forward of its first factor. -/
theorem mapSeries_prodSeries_mapSeries {α β : Type*} {p : α → G} {ρ : β → G}
    {φ : G →+ ℤ} {f : α → R} {g : β → R} (hf : IsFiniteBelow (fun a => φ (p a)) f)
    (hg : IsFiniteBelow (fun b => φ (ρ b)) g) :
    mapSeries (fun x : G × β => x.1 + ρ x.2) (prodSeries (mapSeries p f) g) =
      mapSeries (fun x : α × β => p x.1 + ρ x.2) (prodSeries f g) := by
  classical
  have hfg : IsFiniteBelow (fun x : α × β => φ (p x.1 + ρ x.2)) (prodSeries f g) := by
    simpa [map_add] using hf.prodSeries hg
  have hid : ∀ b : β, (Function.support g ∩ id ⁻¹' {b}).Finite := fun b =>
    (Set.finite_singleton b).subset fun x hx => hx.2
  conv_lhs => rw [← mapSeries_id g, ← mapSeries_prodMap
    (fun a => hf.finite_fibre_of_factor (π := p) (ψ := φ) a) hid]
  exact mapSeries_comp fun c =>
    hfg.finite_fibre_of_factor (π := fun x : α × β => p x.1 + ρ x.2) (ψ := φ) c

variable {ι : Type*} [Fintype ι] {Z : ι → Type*}

/-- The series of the tuples of the families `cls`, weighted by `sgn`, against the series `f`. -/
noncomputable def tupleSeries (cls : ∀ a, Z a → G) (sgn : ∀ a, Z a → R) (f : G → R) : G → R :=
  mapSeries (fun p : G × ∀ a, Z a => p.1 + ∑ a, cls a (p.2 a))
    (prodSeries f fun z => ∏ a, sgn a (z a))

variable {φ : G →+ ℤ} {cls : ∀ a, Z a → G} {sgn : ∀ a, Z a → R} {f : G → R}

/-- The tuples of families which are finite below are finite below for the sum of the levels. -/
theorem isFiniteBelow_prod (h : ∀ a, IsFiniteBelow (fun z => φ (cls a z)) (sgn a)) :
    IsFiniteBelow (fun z : ∀ a, Z a => φ (∑ a, cls a (z a))) fun z => ∏ a, sgn a (z a) := by
  classical
  choose B hB using fun a => (h a).exists_lower_bound
  intro k
  refine (Set.Finite.pi fun a => h a (k - ∑ b ∈ Finset.univ.erase a, B b)).subset fun z hz a _ => ?_
  have hne : ∀ b, sgn b (z b) ≠ 0 := fun b hb =>
    hz.1 (Finset.prod_eq_zero (Finset.mem_univ b) hb)
  refine ⟨hne a, ?_⟩
  have h1 : ∑ b, φ (cls b (z b)) ≤ k := (map_sum φ _ _).symm.trans_le hz.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
  have h2 : ∑ b ∈ Finset.univ.erase a, B b ≤ ∑ b ∈ Finset.univ.erase a, φ (cls b (z b)) :=
    Finset.sum_le_sum fun b _ => hB b _ (hne b)
  show φ (cls a (z a)) ≤ _
  linarith

/-- The series of tuples is finite below. -/
theorem isFiniteBelow_tupleSeries (hf : IsFiniteBelow φ f)
    (h : ∀ a, IsFiniteBelow (fun z => φ (cls a z)) (sgn a)) :
    IsFiniteBelow φ (tupleSeries cls sgn f) :=
  IsFiniteBelow.mapSeries (π := fun p : G × ∀ a, Z a => p.1 + ∑ a, cls a (p.2 a)) (ψ := φ)
    (by simpa only [map_add] using hf.prodSeries (isFiniteBelow_prod h))

/-- Without families it is the series. -/
theorem tupleSeries_of_isEmpty [IsEmpty ι] (cls : ∀ a, Z a → G) (sgn : ∀ a, Z a → R)
    (f : G → R) : tupleSeries cls sgn f = f := by
  funext h
  rw [tupleSeries, mapSeries_eq_sum {(h, isEmptyElim)}
    (fun p _ hp => Finset.mem_singleton.2 (Prod.ext (by simpa using hp) (Subsingleton.elim _ _)))
    (fun p hp => by simp [Finset.mem_singleton.1 hp]), Finset.sum_singleton]
  simp

/-- The tuples along an equivalence of the index types. -/
theorem tupleSeries_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (cls : ∀ a, Z a → G)
    (sgn : ∀ a, Z a → R) (f : G → R) :
    tupleSeries (fun k => cls (e k)) (fun k => sgn (e k)) f = tupleSeries cls sgn f := by
  unfold tupleSeries
  rw [← mapSeries_comp_equiv ((Equiv.refl G).prodCongr (Equiv.piCongrLeft Z e))
    (fun p : G × ∀ a, Z a => p.1 + ∑ a, cls a (p.2 a))
    (prodSeries f fun z => ∏ a, sgn a (z a))]
  congr 1 <;> funext p
  · simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.refl_apply]
    rw [← e.sum_comp]
    simp [Equiv.piCongrLeft_apply_apply]
  · simp only [Function.comp_apply, prodSeries_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Prod.map_snd, Equiv.refl_apply]
    rw [← e.prod_comp]
    simp [Equiv.piCongrLeft_apply_apply]

/-- The tuples of one class are finitely many when all weights are units. -/
theorem finite_setOf_sum_eq [Nontrivial R]
    (h : ∀ a, IsFiniteBelow (fun z => φ (cls a z)) (sgn a)) (hne : ∀ a z, IsUnit (sgn a z))
    (y : G) : {z : ∀ a, Z a | ∑ a, cls a (z a) = y}.Finite :=
  (isFiniteBelow_prod h (φ y)).subset fun z hz =>
    ⟨((IsUnit.prod_iff (s := Finset.univ)).2 fun a _ => hne a (z a)).ne_zero, (congrArg φ hz).le⟩

/-- **The coefficient of the shifted series of tuples** is a sum over the tuples of one class. -/
theorem seriesAction_single_tuples_apply (cls : ∀ a, Z a → G) (sgn : ∀ a, Z a → R) (s y : G)
    (r : R) [Fintype {z : ∀ a, Z a // s + ∑ a, cls a (z a) = y}] :
    seriesAction (single s r) (mapSeries (fun z : ∀ a, Z a => ∑ a, cls a (z a))
        fun z => ∏ a, sgn a (z a)) y =
      r * ∑ z : {z : ∀ a, Z a // s + ∑ a, cls a (z a) = y}, ∏ a, sgn a (z.1 a) := by
  rw [seriesAction_single, mapSeries_eq_sum (Finset.univ.map
      (Function.Embedding.subtype fun z : ∀ a, Z a => s + ∑ a, cls a (z a) = y))
    (fun z _ hz => Finset.mem_map.2 ⟨⟨z, by rw [hz, add_sub_cancel]⟩, Finset.mem_univ _, rfl⟩)
    (fun z hz => ?_), Finset.sum_map]
  · rfl
  · obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hz
    exact eq_sub_of_add_eq' w.2

section Option

variable {κ : Type*} [Fintype κ] {W : Option κ → Type*} {cl : ∀ a, W a → G}
  {sg : ∀ a, W a → R}

/-- The tuples with one family more are the tuples against the product with its series. -/
theorem tupleSeries_option (hf : IsFiniteBelow φ f)
    (h : ∀ a, IsFiniteBelow (fun z => φ (cl a z)) (sg a)) :
    tupleSeries cl sg f = tupleSeries (fun a => cl (some a)) (fun a => sg (some a))
      (mapSeries (fun p : G × W none => p.1 + cl none p.2) (prodSeries f (sg none))) := by
  classical
  have hfn : IsFiniteBelow (fun p : G × W none => φ (p.1 + cl none p.2))
      (prodSeries f (sg none)) := by simpa [map_add] using hf.prodSeries (h none)
  unfold tupleSeries
  beta_reduce
  rw [mapSeries_prodSeries_mapSeries (φ := φ)
      (ρ := fun z : ∀ a, W (some a) => ∑ a, cl (some a) (z a)) hfn
      (isFiniteBelow_prod fun a => h (some a)),
    ← mapSeries_comp_equiv (((Equiv.refl G).prodCongr (Equiv.piOptionEquivProd (β := W))).trans
      (Equiv.prodAssoc G (W none) (∀ a, W (some a))).symm)]
  congr 1 <;> funext p
  · simp [Equiv.piOptionEquivProd, Fintype.sum_option, add_assoc]
  · simp [Equiv.piOptionEquivProd, Fintype.prod_option, mul_assoc]

/-- The tuples of a sum of families with a distinguished one. -/
theorem mapSeries_sum_option (h : ∀ a, IsFiniteBelow (fun z => φ (cl a z)) (sg a)) :
    mapSeries (fun z : ∀ a, W a => ∑ a, cl a (z a)) (fun z => ∏ a, sg a (z a)) =
      tupleSeries (fun a => cl (some a)) (fun a => sg (some a))
        (mapSeries (cl none) (sg none)) := by
  classical
  unfold tupleSeries
  beta_reduce
  rw [mapSeries_prodSeries_mapSeries (φ := φ)
      (ρ := fun z : ∀ a, W (some a) => ∑ a, cl (some a) (z a)) (h none)
      (isFiniteBelow_prod fun a => h (some a)),
    ← mapSeries_comp_equiv (Equiv.piOptionEquivProd (β := W))]
  congr 1 <;> funext p
  · simp [Equiv.piOptionEquivProd, Fintype.sum_option]
  · simp [Equiv.piOptionEquivProd, Fintype.prod_option]

/-- The tuples with the first two families taken as one. -/
theorem mapSeries_sum_option_sum {V : Option (Unit ⊕ κ) → Type*} (cv : ∀ a, V a → G)
    (sv : ∀ a, V a → R) :
    let V' : Option κ → Type _ := fun a =>
      a.elim (V none × V (some (.inl ()))) fun j => V (some (.inr j))
    let cv' : ∀ a, V' a → G := fun
      | none => fun z => cv none z.1 + cv _ z.2
      | some j => cv (some (.inr j))
    let sv' : ∀ a, V' a → R := fun
      | none => fun z => sv none z.1 * sv _ z.2
      | some j => sv (some (.inr j))
    mapSeries (fun z : ∀ a, V a => ∑ a, cv a (z a)) (fun z => ∏ a, sv a (z a)) =
      mapSeries (fun z : ∀ a, V' a => ∑ a, cv' a (z a)) fun z => ∏ a, sv' a (z a) := by
  intro V' cv' sv'
  let e : (∀ a, V' a) ≃ ∀ a, V a :=
    { toFun := fun z => fun
        | none => (z none).1
        | some (.inl _) => (z none).2
        | some (.inr j) => z (some j)
      invFun := fun z => fun
        | none => (z none, z (some (.inl ())))
        | some j => z (some (.inr j))
      left_inv := fun z => funext fun a => by cases a <;> rfl
      right_inv := fun z => funext fun a => by rcases a with _ | ⟨⟨⟩⟩ | j <;> rfl }
  rw [← mapSeries_comp_equiv e]
  congr 1 <;> funext z <;>
    simp [Fintype.sum_option, Fintype.prod_option, Fintype.sum_sum_type, Fintype.prod_sum_type,
      e, cv', sv', add_assoc, mul_assoc]

end Option

/-- **The binomials kill the families.** -/
theorem seriesAction_prod_tupleSeries.{v, w} {ι : Type v} [Fintype ι] {Z : ι → Type w}
    {cls : ∀ a, Z a → G} {sgn : ∀ a, Z a → R} (hf : IsFiniteBelow φ f)
    (h : ∀ a, IsFiniteBelow (fun z => φ (cls a z)) (sgn a)) {c t : ι → G} {σ : ι → R}
    (hc : ∀ a, seriesAction (single (c a) 1 - 1) (mapSeries (cls a) (sgn a)) =
      ⇑(single (t a) (σ a)).coeff) :
    seriesAction (∏ a, (single (c a) 1 - 1)) (tupleSeries cls sgn f) =
      seriesAction (∏ a, single (t a) (σ a)) f := by
  classical
  suffices H : ∀ {f : G → R} {Z : ι → Type w} {cls : ∀ a, Z a → G} {sgn : ∀ a, Z a → R},
      IsFiniteBelow φ f → (∀ a, IsFiniteBelow (fun z => φ (cls a z)) (sgn a)) →
      ∀ {c t : ι → G} {σ : ι → R},
      (∀ a, seriesAction (single (c a) 1 - 1) (mapSeries (cls a) (sgn a)) =
        ⇑(single (t a) (σ a)).coeff) →
      seriesAction (∏ a, (single (c a) 1 - 1)) (tupleSeries cls sgn f) =
        seriesAction (∏ a, single (t a) (σ a)) f from H hf h hc
  clear hc h hf
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {f : G → R} {Z : ι → Type w}
    {cls : ∀ a, Z a → G} {sgn : ∀ a, Z a → R}, IsFiniteBelow φ f →
    (∀ a, IsFiniteBelow (fun z => φ (cls a z)) (sgn a)) → ∀ {c t : ι → G} {σ : ι → R},
    (∀ a, seriesAction (single (c a) 1 - 1) (mapSeries (cls a) (sgn a)) =
      ⇑(single (t a) (σ a)).coeff) →
    seriesAction (∏ a, (single (c a) 1 - 1)) (tupleSeries cls sgn f) =
      seriesAction (∏ a, single (t a) (σ a)) f) ?_ ?_ ?_ ι
  · intro α β _ e ih f Z cls sgn hf h c t σ hc
    let := Fintype.ofEquiv β e.symm
    rw [← e.prod_comp, ← e.prod_comp, ← tupleSeries_equiv e cls sgn f]
    exact ih hf (fun a => h (e a)) fun a => hc (e a)
  · intro f Z cls sgn hf h c t σ hc
    simp [tupleSeries_of_isEmpty]
  · intro α _ ih f Z cls sgn hf h c t σ hc
    set g := mapSeries (cls none) (sgn none) with hg
    have hgb : IsFiniteBelow φ g := IsFiniteBelow.mapSeries (π := cls none) (ψ := φ) (h none)
    -- the first binomial on the product with the series of the first family
    have hone : seriesAction (single (c none) 1 - 1)
        (mapSeries (fun p : G × Z none => p.1 + cls none p.2) (prodSeries f (sgn none))) =
        seriesAction (single (t none) (σ none)) f := by
      have hfg : IsFiniteBelow (φ.comp ((AddMonoidHom.id G).coprod (AddMonoidHom.id G)))
          (prodSeries f g) := by
        simpa [map_add, Function.comp_def] using hf.prodSeries hgb
      have e1 : mapSeries (fun p : G × Z none => p.1 + cls none p.2) (prodSeries f (sgn none)) =
          mapSeries ((AddMonoidHom.id G).coprod (AddMonoidHom.id G)) (prodSeries f g) := by
        have hid : ∀ a : G, (Function.support f ∩ id ⁻¹' {a}).Finite := fun a =>
          (Set.finite_singleton a).subset fun x hx => hx.2
        rw [hg]
        conv_rhs => rw [← mapSeries_id f, ← mapSeries_prodMap hid
          (fun a => (h none).finite_fibre_of_factor (π := cls none) (ψ := φ) a)]
        rw [mapSeries_comp fun a => ?_]
        · rfl
        · have hfs : IsFiniteBelow (fun p : G × Z none => φ (p.1 + cls none p.2))
              (prodSeries f (sgn none)) := by simpa [map_add] using hf.prodSeries (h none)
          exact hfs.finite_fibre_of_factor (π := fun p : G × Z none => p.1 + cls none p.2)
            (ψ := φ) a
      have hx : (single (c none) 1 - 1 : AddMonoidAlgebra R G) =
          mapDomain ((AddMonoidHom.id G).coprod (AddMonoidHom.id G))
            (single ((0 : G), c none) 1 - 1) := by
        simp [← mapDomainRingHom_apply, map_sub, mapDomainRingHom]
      have hp : seriesAction (single ((0 : G), c none) 1 - 1) (prodSeries f g) =
          prodSeries f ⇑(single (t none) (σ none)).coeff := by
        funext p
        rw [seriesAction_single_sub_one, prodSeries_apply, prodSeries_apply, prodSeries_apply,
          ← hc none, seriesAction_single_sub_one]
        simp [mul_sub, hg]
      rw [e1, hx, ← mapSeries_seriesAction hfg, hp]
      funext y
      rw [seriesAction_single, mapSeries_eq_sum {(y - t none, t none)} (fun p hp hy => ?_)
        (fun p hp => by simp [Finset.mem_singleton.1 hp]), Finset.sum_singleton, prodSeries_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_comm]
      have h2 : p.2 = t none := by
        by_contra h0
        exact hp (by simp [Ne.symm h0])
      simp only [AddMonoidHom.coprod_apply, AddMonoidHom.id_apply, h2] at hy
      exact Finset.mem_singleton.2 (Prod.ext (eq_sub_of_add_eq hy) h2)
    have hfn : IsFiniteBelow φ
        (mapSeries (fun p : G × Z none => p.1 + cls none p.2) (prodSeries f (sgn none))) :=
      IsFiniteBelow.mapSeries (π := fun p : G × Z none => p.1 + cls none p.2) (ψ := φ)
        (by simpa [map_add] using hf.prodSeries (h none))
    rw [Fintype.prod_option, Fintype.prod_option, tupleSeries_option hf h, map_mul,
      Module.End.mul_apply, ih hfn (fun a => h (some a)) fun a => hc (some a),
      ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hone,
      ← Module.End.mul_apply, ← map_mul, mul_comm]

/-- **The distinguished family from the tuples.**  When the series of every other family is killed
to a monomial with a unit coefficient, the series of the distinguished one is the shifted product
of the binomials times the shifted series of all tuples. -/
theorem mapSeries_eq_seriesAction_of_tuples {κ : Type*} [Fintype κ] {W : Option κ → Type*}
    {cl : ∀ a, W a → G} {sg : ∀ a, W a → R}
    (h : ∀ a, IsFiniteBelow (fun z => φ (cl a z)) (sg a)) {c t : κ → G} {σ : κ → Rˣ}
    (hc : ∀ a, seriesAction (single (c a) 1 - 1) (mapSeries (cl (some a)) (sg (some a))) =
      ⇑(single (t a) (σ a : R)).coeff) (s : G) (ε : Rˣ) {J : G → R}
    (hJ : J = seriesAction (single s (ε : R))
      (mapSeries (fun z : ∀ a, W a => ∑ a, cl a (z a)) fun z => ∏ a, sg a (z a))) :
    mapSeries (cl none) (sg none) =
      seriesAction (single (-(s + ∑ a, t a)) ((ε * ∏ a, σ a)⁻¹ : Rˣ).val *
        ∏ a, (single (c a) 1 - 1)) J := by
  have hprod : ∀ (u : Finset κ), ∏ a ∈ u, single (t a) (σ a : R) =
      single (∑ a ∈ u, t a) ((∏ a ∈ u, σ a : Rˣ) : R) := fun u => by
    classical
    induction u using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
        single_mul_single, Units.val_mul]
  have hb : IsFiniteBelow φ (mapSeries (cl none) (sg none)) :=
    IsFiniteBelow.mapSeries (π := cl none) (ψ := φ) (h none)
  rw [hJ, mapSeries_sum_option h, ← Module.End.mul_apply, ← map_mul, mul_comm, ← mul_assoc,
    single_mul_single, map_mul, Module.End.mul_apply,
    seriesAction_prod_tupleSeries hb (fun a => h (some a)) hc, hprod, ← Module.End.mul_apply,
    ← map_mul, single_mul_single]
  funext y
  have hz : s + -(s + ∑ a, t a) + ∑ a, t a = 0 := by abel
  have hu : ε * (ε * ∏ a, σ a)⁻¹ * ∏ a, σ a = 1 := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel]
  rw [seriesAction_single, hz, sub_zero, ← Units.val_mul, ← Units.val_mul, hu, Units.val_one,
    one_mul]

/-- **The binomials times the series of all tuples.**  When the classes of the distinguished
family come from a group `G'`, they are the shifted push-forward of its series there; both
series are finite below. -/
theorem seriesAction_prod_eq_of_tuples {G' κ : Type*} [AddCommGroup G'] [Fintype κ]
    {W : Option κ → Type*} (incl : G' →+ G) (cls₀ : W none → G') {cl : ∀ a, W a → G}
    (hnone : ∀ z, cl none z = incl (cls₀ z)) {sg : ∀ a, W a → R}
    (h : ∀ a, IsFiniteBelow (fun z => φ (cl a z)) (sg a)) {c t : κ → G} {σ : κ → Rˣ}
    (hc : ∀ a, seriesAction (single (c a) 1 - 1) (mapSeries (cl (some a)) (sg (some a))) =
      ⇑(single (t a) (σ a : R)).coeff) (s : G) (ε : Rˣ) {F : G → R}
    (hF : F = seriesAction (single s (ε : R))
      (mapSeries (fun z : ∀ a, W a => ∑ a, cl a (z a)) fun z => ∏ a, sg a (z a))) :
    IsFiniteBelow φ F ∧ IsFiniteBelow (φ.comp incl) (mapSeries cls₀ (sg none)) ∧
      seriesAction (∏ a, (single (c a) 1 - 1)) F =
        seriesAction (single (s + ∑ a, t a) ((ε * ∏ a, σ a : Rˣ) : R))
          (mapSeries incl (mapSeries cls₀ (sg none))) := by
  have h₀ : IsFiniteBelow (fun z => φ (incl (cls₀ z))) (sg none) := by
    simpa only [hnone] using h none
  refine ⟨hF ▸ (IsFiniteBelow.mapSeries (π := fun z : ∀ a, W a => ∑ a, cl a (z a)) (ψ := φ)
      (isFiniteBelow_prod h)).seriesAction _,
    IsFiniteBelow.mapSeries (π := cls₀) (ψ := φ.comp incl) h₀, ?_⟩
  rw [mapSeries_comp fun y =>
      h₀.finite_fibre_of_factor (π := fun z => incl (cls₀ z)) (ψ := φ) y,
    show (fun z => incl (cls₀ z)) = cl none from (funext hnone).symm,
    mapSeries_eq_seriesAction_of_tuples h hc s ε hF, ← Module.End.mul_apply, ← map_mul,
    ← mul_assoc, single_mul_single, add_neg_cancel, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, ← AddMonoidAlgebra.one_def, one_mul]

end GroupRing
