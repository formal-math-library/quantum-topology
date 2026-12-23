import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Owners
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.Surfaces
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Collar

/-!
# The insertions in the product of an end with an interval

The symmetric Euler characteristic of a stratum that is the product with an interval is zero, and so
the insertions do not enter the state sum.

## Main results

* `FurtherNotions.OrbifoldDatum.regionWeight_eq_one`.
* `FurtherNotions.OrbifoldDatum.prod_surfaceWeights_eq_one`.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory

noncomputable section

universe u

namespace FurtherNotions.OrbifoldDatum

variable {k : Type u} [Field k]

theorem prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (a : G) (n : ι → ℤ) (S : Finset ι) :
    ∏ i ∈ S, a ^ n i = a ^ ∑ i ∈ S, n i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [prod_insert hi, sum_insert hi, zpow_add, ih]

section Strata

variable {K : StratifiedComplex (trivialRTLabel k) 0}
  {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} {x : Σ i, trivialRTLabel k i}
  {A : Type*} {F : Finset ℕ → A}

open Classical in
/-- The simplices of a stratum in an end have the alternating count of the stratum. -/
theorem IsCollar.sum_filter_eq {f : ℕ → ℕ} (h : IsCollar K M f) (hf : Set.InjOn f M.vertices)
    (hF : IsStratal K x F) (p : A → Prop) {S : Finset (Finset ℕ)}
    (hS : ∀ s, s ∈ S ↔ K.label s = some x ∧ p (F s)) :
    ∑ s ∈ S with s ∈ (·.image f) '' M.faces, (-1 : ℤ) ^ (s.card + 1) =
      ∑ s ∈ S, (-1 : ℤ) ^ (s.card + 1) := by
  let T := M.finite_faces.toFinset.filter fun u => M.label u = some x ∧ p (F (u.image f))
  have hT (u) : u ∈ T ↔ M.label u = some x ∧ p (F (u.image f)) := by
    refine mem_filter.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    simp [h.1]
  have hface {u} (hu : u ∈ T) : u ∈ M.faces := mem_faces.2 (by rw [((hT u).1 hu).1]; rfl)
  rw [h.sum_eq hF p hS hT]
  refine (sum_bij (fun u _ => u.image f) (fun u hu => ?_) (fun u hu v hv huv => ?_)
    (fun s hs => ?_) fun u hu => ?_).symm
  · exact mem_filter.2 ⟨(hS _).2 ⟨(h.label_image (hface hu)).trans ((hT u).1 hu).1,
      ((hT u).1 hu).2⟩, u, hface hu, rfl⟩
  · exact Diagonal.eq_of_image_eq hf (hface hu) (hface hv) huv
  · obtain ⟨hs, u, hu, rfl⟩ := mem_filter.1 hs
    exact ⟨u, (hT u).2 ⟨(h.label_image hu).symm.trans ((hS _).1 hs).1, ((hS _).1 hs).2⟩, rfl⟩
  · rw [card_image_of_injOn (hf.mono fun v hv => mem_vertices_of_mem (hface hu) hv)]

variable (hi : IsCollar K M fi) (ho : IsCollar K N fo) (hfi : Set.InjOn fi M.vertices)
  (hfo : Set.InjOn fo N.vertices) (hdisj : Disjoint (fi '' M.vertices) (fo '' N.vertices))
  (hF : IsStratal K x F)
include hi ho hfi hfo hdisj hF

/-- **The symmetric Euler characteristic** of a part of a stratum is zero. -/
theorem sum_simplexWeight_eq_zero (p : A → Prop) {S : Finset (Finset ℕ)}
    (hS : ∀ s, s ∈ S ↔ K.label s = some x ∧ p (F s)) :
    ∑ s ∈ S, (-1 : ℤ) ^ (s.card + 1) * simplexWeight M N fi fo s = 0 := by
  classical
  have hw (s) : simplexWeight M N fi fo s = 2 - (if s ∈ (·.image fi) '' M.faces then 1 else 0) -
      if s ∈ (·.image fo) '' N.faces then 1 else 0 := by
    unfold simplexWeight
    by_cases h1 : s ∈ (·.image fi) '' M.faces <;> by_cases h2 : s ∈ (·.image fo) '' N.faces
    · obtain ⟨u, hu, rfl⟩ := h1
      obtain ⟨v, hv, h⟩ := h2
      exact absurd h.symm (Diagonal.image_ne_image hdisj hu hv)
    all_goals simp [h1, h2]
  simp only [hw, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, ← sum_filter, ← sum_mul]
  rw [hi.sum_filter_eq hfi hF p hS, ho.sum_filter_eq hfo hF p hS]
  ring

/-- The insertions in a stratum, to the powers of the state sum. -/
theorem prod_simplexWeight_eq_one [Fintype A] {G : Type*} [CommGroup G] (g : A → G)
    {S : Finset (Finset ℕ)} (hS : ∀ s, s ∈ S ↔ K.label s = some x) :
    ∏ s ∈ S, g (F s) ^ ((-1) ^ (s.card + 1) * simplexWeight M N fi fo s) = 1 := by
  classical
  rw [← prod_fiberwise S F]
  refine prod_eq_one fun a _ => ?_
  rw [prod_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], prod_zpow_eq_zpow_sum,
    sum_simplexWeight_eq_zero hi ho hfi hfo hdisj hF (· = a) fun s => by rw [mem_filter, hS],
    zpow_zero]

omit hF in
/-- **The insertions in the regions** of a product with an interval do not enter the state sum. -/
theorem regionWeight_eq_one (c : GraphChoices K) : c.regionWeight M N fi fo = 1 := by
  classical
  let P := {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)}
  have hinj : Function.Injective fun p : P => (⟨p.1.1, by rw [p.2]; rfl⟩ :
      {s // (K.label s).isSome}) := by
    rintro ⟨⟨s, r⟩, hs⟩ ⟨⟨s', r'⟩, hs'⟩ h
    obtain rfl : s = s' := congrArg Subtype.val h
    cases hs.symm.trans hs'
    rfl
  have : Finite {s // (K.label s).isSome} := K.finite_faces.to_subtype
  have : Finite P := Finite.of_injective _ hinj
  have : Fintype P := Fintype.ofFinite P
  refine (finprod_eq_prod_of_fintype _).trans ((Units.coe_prod _ _).symm.trans
    (Units.val_eq_one.2 ?_))
  rw [← prod_fiberwise_of_maps_to (g := fun s : P => s.1.2) (t := univ.image fun s : P => s.1.2)
    fun s _ => mem_image_of_mem _ (mem_univ s)]
  refine prod_eq_one fun r _ => ?_
  rw [prod_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], prod_zpow_eq_zpow_sum]
  have hS (s) : s ∈ K.finite_faces.toFinset.filter (K.label · = some (regionLabel r)) ↔
      K.label s = some (regionLabel r) ∧ True :=
    mem_filter.trans ⟨fun h => ⟨h.2, trivial⟩, fun h => ⟨by simp [h.1], h.1⟩⟩
  have h := sum_simplexWeight_eq_zero hi ho hfi hfo hdisj (F := fun _ => ()) (fun _ _ _ _ _ => rfl)
    (fun _ => True) hS
  have h' : ∑ s : P with s.1.2 = r, (-1) ^ s.1.1.card * simplexWeight M N fi fo s.1.1 =
      ∑ s ∈ K.finite_faces.toFinset with K.label s = some (regionLabel r),
        (-1) ^ s.card * simplexWeight M N fi fo s := by
    refine sum_bij (fun s _ => s.1.1) (fun s hs => (hS _).2 ⟨?_, trivial⟩)
      (fun s _ t _ hst => hinj (Subtype.ext hst)) (fun s hs => ?_) fun _ _ => rfl
    · rw [s.2, (mem_filter.1 hs).2]
    · exact ⟨⟨(s, r), ((hS s).1 hs).1⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
  simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, neg_eq_zero] at h
  rw [h', h, zpow_zero]

end Strata

section Bordism

variable {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N} (hW : W.IsDecorated)
  (hi : IsCollar W.complex M.complex W.inMap) (ho : IsCollar W.complex N.complex W.outMap)
include hW hi ho

/-- **The insertions in the surfaces** of a product with an interval do not enter the state sum. -/
theorem prod_surfaceWeights_eq_one {A : Type*} [Fintype A] {F : Finset ℕ → A} {σ : SurfaceLabel k}
    (hσ : ∀ t : SurfaceCell W.complex, t.label = σ) (hF : IsStratal W.complex ⟨2, σ⟩ F)
    {G : Type*} [CommGroup G] (g : A → G) (c : GraphChoices W.complex)
    (hc : ∀ z, z.1.1 ∈ (c.anchor z).cell ∧ (c.anchor z).label = z.1.2)
    [Fintype (SurfaceCell W.complex)] [Fintype (EulerRT.Link W)] :
    (∏ t : SurfaceCell W.complex,
        g (F t.cell) ^ c.triangleExponent M.complex N.complex W.inMap W.outMap t) *
      ∏ l : EulerRT.Link W, g (F l.triangle.cell) ^
        (-simplexWeight M.complex N.complex W.inMap W.outMap l.edge) = 1 := by
  classical
  have := EulerRT.finite_surfaceVertex (k := k) W.complex
  have := Fintype.ofFinite (SurfaceVertex W.complex)
  set w := simplexWeight M.complex N.complex W.inMap W.outMap
  have hlab {s : Finset ℕ} {τ : SurfaceLabel k} (hs : W.complex.label s = some ⟨2, τ⟩)
      {t : SurfaceCell W.complex} (ht : s ⊆ t.cell) : W.complex.label s = some ⟨2, σ⟩ := by
    rcases hW.hasFacets.frontier t.label_eq ht hs with h | h
    · exact hs.trans (congrArg some (hσ t ▸ h))
    · exact absurd h (lt_irrefl _)
  have hcell (t : SurfaceCell W.complex) : W.complex.label t.cell = some ⟨2, σ⟩ := hσ t ▸ t.label_eq
  have hlink (l : EulerRT.Link W) : W.complex.label l.edge = some ⟨2, σ⟩ :=
    let ⟨h1, _, _, h⟩ := l.spec hW
    hlab h h1
  have hvert (z : SurfaceVertex W.complex) : W.complex.label {z.1.1} = some ⟨2, σ⟩ :=
    hlab z.2 (singleton_subset_iff.2 (hc z).1)
  have hS (s) : s ∈ W.complex.finite_faces.toFinset.filter (W.complex.label · = some ⟨2, σ⟩) ↔
      W.complex.label s = some ⟨2, σ⟩ :=
    mem_filter.trans ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
  refine Eq.trans ?_ (prod_simplexWeight_eq_one hi ho hW.injOn_in hW.injOn_out hW.disjoint_ends hF g
    hS)
  let f : SurfaceCell W.complex ⊕ EulerRT.Link W ⊕ SurfaceVertex W.complex → Finset ℕ :=
    Sum.elim (·.cell) (Sum.elim (·.edge) fun z => {z.1.1})
  have hf : Function.Injective f := fun a b h => by
    have hcard := congrArg card h
    rcases a with a | a | a <;> rcases b with b | b | b <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, show ∀ t : SurfaceCell W.complex, t.cell.card = 3
        from fun t => t.card_eq, (EulerRT.Link.spec hW _).2.1, card_singleton] at hcard h <;>
      first
        | omega
        | skip
    · exact congrArg _ (SurfaceCell.ext_cell h)
    · exact congrArg _ (congrArg _ (EulerRT.Link.edge_injective hW h))
    · obtain ⟨⟨v, σ⟩, hσ⟩ := a
      obtain ⟨⟨v', σ'⟩, hσ'⟩ := b
      obtain rfl : v = v' := singleton_injective h
      cases hσ.symm.trans hσ'
      rfl
  have himg : univ.image f = W.complex.finite_faces.toFinset.filter
      (W.complex.label · = some ⟨2, σ⟩) := by
    ext s
    rw [hS, mem_image]
    constructor
    · rintro ⟨t | l | z, -, rfl⟩
      exacts [hcell t, hlink l, hvert z]
    · intro hs
      have hle := W.complex.card_le hs
      have hpos :=
        (nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl) : s ∈ W.complex.faces)).card_pos
      simp only [Fin.isValue, Fin.val_two, add_zero] at hle
      obtain h3 | h2 | h1 : s.card = 3 ∨ s.card = 2 ∨ s.card = 1 := by omega
      · exact ⟨.inl (.mk s σ hs (by rw [h3])), mem_univ _, rfl⟩
      · obtain ⟨l, rfl⟩ := EulerRT.Link.exists_edge_eq hW h2 hs
        exact ⟨.inr (.inl l), mem_univ _, rfl⟩
      · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
        exact ⟨.inr (.inr ⟨(v, σ), hs⟩), mem_univ _, rfl⟩
  rw [← himg, prod_image fun a _ b _ h => hf h]
  simp only [Fintype.prod_sum_type, f, Sum.elim_inl, Sum.elim_inr]
  have htop (t : SurfaceCell W.complex) : w t.cell = 2 := if_neg fun h => by
    have := hW.hasFacets.card_le t.cell h _ t.label_eq
    rw [show t.cell.card = 3 from t.card_eq] at this
    simp at this
  have hanchor : ∏ t : SurfaceCell W.complex, g (F t.cell) ^
      (∑ z : SurfaceVertex W.complex, if c.anchor z = t then w {z.1.1} else 0) =
        ∏ z : SurfaceVertex W.complex, g (F {z.1.1}) ^ w {z.1.1} := by
    simp only [← prod_zpow_eq_zpow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun z _ => ?_
    rw [Fintype.prod_eq_single (c.anchor z) fun t ht => by rw [if_neg ht.symm, zpow_zero],
      if_pos rfl, hF (singleton_subset_iff.2 (hc z).1) (hvert z) (hcell _)]
  simp only [GraphChoices.triangleExponent, finsum_eq_sum_of_fintype, zpow_add, prod_mul_distrib]
  rw [hanchor, mul_assoc, mul_comm (∏ z : SurfaceVertex W.complex, _)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun t _ => ?_)
    (congrArg₂ (· * ·) (prod_congr rfl fun l _ => ?_) (prod_congr rfl fun z _ => ?_))
  · refine congrArg _ (?_ : 2 = (-1) ^ (t.cell.card + 1) * w t.cell)
    rw [htop, show t.cell.card = 3 from t.card_eq]
    norm_num
  · rw [hF (l.spec hW).1 (hlink l) (hcell _)]
    refine congrArg _ (?_ : -w l.edge = (-1) ^ (l.edge.card + 1) * w l.edge)
    rw [(l.spec hW).2.1]
    ring
  · refine congrArg _ (?_ : w {z.1.1} = (-1) ^ (card {z.1.1} + 1) * w {z.1.1})
    rw [card_singleton]
    ring

/-- The insertions in the surfaces as they enter the sum over colours. -/
theorem finprod_surfaceWeights_eq_one {A : Type*} [Fintype A] {F : Finset ℕ → A}
    {σ : SurfaceLabel k} (hσ : ∀ t : SurfaceCell W.complex, t.label = σ)
    (hF : IsStratal W.complex ⟨2, σ⟩ F) {G : Type*} [CommGroup G] (g : A → G)
    (c : GraphChoices W.complex)
    (hc : ∀ z, z.1.1 ∈ (c.anchor z).cell ∧ (c.anchor z).label = z.1.2) :
    (∏ᶠ t : SurfaceCell W.complex,
        g (F t.cell) ^ c.triangleExponent M.complex N.complex W.inMap W.outMap t) *
      (∏ᶠ q : Diagonal.InteriorPair W.complex, g (F q.1.1.cell) ^
        (-simplexWeight M.complex N.complex W.inMap W.outMap q.1.2.2)) *
      ((∏ᶠ q : Diagonal.EndFlag W.complex W.inMap M.complex, g (F q.1.2.cell) ^ (-1 : ℤ)) *
        ∏ᶠ q : Diagonal.EndFlag W.complex W.outMap N.complex, g (F q.1.2.cell) ^ (-1 : ℤ)) = 1 := by
  have hfin := EulerRT.finite_cells W.complex M.complex W.inMap
  let _ := @Fintype.ofFinite _ hfin.1
  let _ := @Fintype.ofFinite _ hfin.2.2.1
  let _ := @Fintype.ofFinite _ hfin.2.2.2
  let _ := @Fintype.ofFinite _ (EulerRT.finite_cells W.complex N.complex W.outMap).2.2.2
  have key := prod_surfaceWeights_eq_one hW hi ho hσ hF g c hc
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc] at key
  refine Eq.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) (finprod_eq_prod_of_fintype _)
    (finprod_eq_prod_of_fintype _)) (congrArg₂ (· * ·) ((finprod_eq_prod_of_fintype _).trans
      (prod_congr rfl fun q _ => congrArg (fun n : ℤ => g (F q.1.2.cell) ^ (-n))
        (if_pos (.inl ⟨_, q.1.1.mem_faces, rfl⟩)).symm))
      ((finprod_eq_prod_of_fintype _).trans (prod_congr rfl fun q _ => congrArg
        (fun n : ℤ => g (F q.1.2.cell) ^ (-n)) (if_pos (.inr ⟨_, q.1.1.mem_faces, rfl⟩)).symm))))
    key

end Bordism

end FurtherNotions.OrbifoldDatum
