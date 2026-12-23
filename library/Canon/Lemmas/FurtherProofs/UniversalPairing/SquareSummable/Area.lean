/-
Square summable cocycles from circle patterns and their pairing.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.TotalArea
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Cocycle
import Canon.Lemmas.FurtherProofs.UniversalPairing.SquareSummable.Packing

/-!
# Areas of circle patterns

The coordinates of the centres of a circle pattern have square summable differences under the group,
as the discs are disjoint and lie in a bounded part of the plane.  So they give two square summable
cocycles.  Their pairing with the cycle of a component of the triangulated surface is the area of
its triangles, which is positive if `∞` lies in a triangle of another component.

## Main results

* `UniversalPairing.CirclePattern.summable_dist`: the centres.
* `UniversalPairing.CirclePattern.exists_cycles`: **positive pairings**.
-/

noncomputable section

namespace UniversalPairing

open Hyperbolic UpperHalfSpace Set

namespace CirclePattern

variable {X : Type} [Group X] {F : Type} [MulAction X F] {D : SimpleGraph F} {κ : F → Bool}
  {v w a b c : F} (C : CirclePattern X D) (hT : IsTriangulation X D κ)
include hT

/-- **Infinity in a triangle**: a pattern can be moved so that `∞` lies in the disc of a given
triangle and outside all other discs. -/
theorem exists_move_a (hw : κ w = true) : ∃ C' : CirclePattern X D,
    (∀ {a b c}, C'.IsPositive κ a b c ↔ C.IsPositive κ a b c) ∧ (C'.wall w).a < 0 ∧
      ∀ u, u ≠ w → 0 < (C'.wall u).a := by
  obtain ⟨x, y, z, hxy, hxz, hyz, h3⟩ := exists_neighbours hT hw
  have hx := (h3 x).2 (Or.inl rfl)
  have hy := (h3 y).2 (Or.inr (Or.inl rfl))
  have hz := (h3 z).2 (Or.inr (Or.inr rfl))
  obtain ⟨p, hp, hpx, hpy, hpz⟩ := exists_idealValue (C.inner_eq hT hw hx hy hxy)
    (C.inner_eq hT hw hy hz hyz) (C.inner_eq hT hw hz hx hxz.symm) (C.inner_eq_zero hx)
    (C.inner_eq_zero hy) (C.inner_eq_zero hz) (C.value_base_pos w) (C.value_base_pos x)
    (C.value_base_pos y) (C.value_base_pos z)
  obtain ⟨g, hg, t, ht, h⟩ := exists_a_eq p
  obtain ⟨C', hC', hpos⟩ := C.exists_move (κ := κ) hg
  refine ⟨C', hpos, ?_, fun u hu => ?_⟩ <;> rw [h _ _ (hC' _)]
  · exact mul_neg_of_pos_of_neg ht hp
  · refine mul_pos ht ?_
    by_cases hadj : D.Adj w u
    · rcases (h3 u).1 hadj with rfl | rfl | rfl <;> assumption
    · have := Wall.idealValue_add_nonneg (C.inner_le hu.symm hadj) (C.add_pos w u) p
      linarith

/-- Only finitely many translates of a vertex are equal or adjacent to a shaded one. -/
theorem finite_setOf_adj (hw : κ w = true) (u : F) :
    {x : X | x • u = w ∨ D.Adj w (x • u)}.Finite := by
  have hfin : {a | D.Adj w a}.Finite :=
    finite_of_ncard_ne_zero (by rw [hT.ncard_neighbours w hw]; norm_num)
  refine (hfin.insert w).preimage (f := fun x : X => x • u) fun x _ y _ hxy => ?_
  refine inv_mul_eq_one.1 (hT.eq_one_of_smul_eq (y⁻¹ * x) u ?_) |>.symm
  rw [mul_smul, inv_smul_eq_iff]
  exact hxy

variable (hw : κ w = true) (h₀ : (C.wall w).a < 0) (hpos : ∀ u, u ≠ w → 0 < (C.wall u).a)
include hw h₀

/-- The radii of the translates of a disc are square summable. -/
theorem summable_radius (u : F) : Summable fun x : X => (C.wall (x • u)).a⁻¹ ^ 2 := by
  rw [← (finite_setOf_adj hT hw u).summable_compl_iff]
  refine summable_radius_sq (w := fun x : ({x : X | x • u = w ∨ D.Adj w (x • u)}ᶜ : Set X) =>
    C.wall (x.1 • u)) h₀ (fun x y hxy => C.inner_le_of_colour hT (fun e => hxy (Subtype.ext ?_)) ?_)
    (fun x => C.inner_le (fun e => x.2 (Or.inl e.symm)) fun e => x.2 (Or.inr e))
    fun x => C.add_pos _ _
  · refine inv_mul_eq_one.1 (hT.eq_one_of_smul_eq (y.1⁻¹ * x.1) u ?_) |>.symm
    rw [mul_smul, inv_smul_eq_iff]
    exact e
  · rw [hT.colour_smul, hT.colour_smul]

include hpos

/-- **The centres of two discs have square summable distances** under the group. -/
theorem summable_dist (u v : F) : Summable fun x : X =>
    dist (centre (C.wall (x • u))) (centre (C.wall (x • v))) ^ 2 := by
  refine .of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_)
    (((C.summable_radius hT hw h₀ u).add (C.summable_radius hT hw h₀ v)).mul_left
      (1 + |(C.wall u).inner (C.wall v)|))
  have hne : ∀ u, (C.wall u).a ≠ 0 := fun u => by
    rcases eq_or_ne u w with rfl | hu
    exacts [h₀.ne, (hpos u hu).ne']
  rw [dist_centre_sq (hne _) (hne _),
    Wall.inner_eq_of_value_apply_eq (C.value_smul x u) (C.value_smul x v)]
  set I := (C.wall u).inner (C.wall v)
  nlinarith [mul_nonneg (sub_nonneg.2 (neg_abs_le I))
      (sq_nonneg ((C.wall (x • u)).a⁻¹ + (C.wall (x • v)).a⁻¹)),
    mul_nonneg (sub_nonneg.2 (le_abs_self I))
      (sq_nonneg ((C.wall (x • u)).a⁻¹ - (C.wall (x • v)).a⁻¹))]

/-- The coordinates of the centres have square summable differences. -/
theorem summable_re_im (u v : F) :
    (Summable fun x : X => ((centre (C.wall (x • u))).re - (centre (C.wall (x • v))).re) ^ 2) ∧
    Summable fun x : X => ((centre (C.wall (x • u))).im - (centre (C.wall (x • v))).im) ^ 2 := by
  have h := C.summable_dist hT hw h₀ hpos u v
  refine ⟨h.of_nonneg_of_le (fun _ => sq_nonneg _) fun x => ?_,
    h.of_nonneg_of_le (fun _ => sq_nonneg _) fun x => ?_⟩
  · rw [Complex.dist_eq, ← Complex.sub_re]
    exact sq_le_sq' (neg_le_of_abs_le (Complex.abs_re_le_norm _)) (Complex.re_le_norm _)
  · rw [Complex.dist_eq, ← Complex.sub_im]
    exact sq_le_sq' (neg_le_of_abs_le (Complex.abs_im_le_norm _)) (Complex.im_le_norm _)

omit h₀ in
/-- **The sign of the area of a triangle.** -/
theorem exists_mul_area_pos (h₀ : (C.wall w).a < 0) (h : C.IsPositive κ a b c) :
    ∃ v, κ v = true ∧ {x | D.Adj v x} = {a, b, c} ∧ 0 < (C.wall v).a *
      area (fun u => (centre (C.wall u)).re) (fun u => (centre (C.wall u)).im) (a, b, c) := by
  obtain ⟨hab, hca, hcb⟩ := h.ne
  obtain ⟨v, hv, hva, hvb, hvc, h⟩ := h
  have key : ∀ {u}, D.Adj v u → 0 < (C.wall u).a := fun {u} hu =>
    hpos u fun e => hT.colour_ne _ _ hu (by rw [hv, e, hw])
  refine ⟨v, hv, setOf_adj_eq hT hv hva hvb hvc hab hca hcb,
    mul_area_centre_pos (C.inner_eq hT hv hva hvb hab)
    (C.inner_eq hT hv hvb hvc hcb.symm) (C.inner_eq hT hv hvc hva hca) (C.inner_eq_zero hva)
    (C.inner_eq_zero hvb) (C.inner_eq_zero hvc) ?_ (key hva) (key hvb) (key hvc) h⟩
  rcases eq_or_ne v w with rfl | hvw
  exacts [h₀.ne, (hpos v hvw).ne']

end CirclePattern

open Canon.ProfiniteBoundary
open scoped Pointwise

variable {X : Type} [Group X] {F : Type} [MulAction X F] {D : SimpleGraph F} {κ : F → Bool}
  {I : Type} [Fintype I] {S : I → Set F} {L : I → Subgroup X}

/-- **Cocycles for a position of infinity.**  The stabilisers of the components of the surface carry
two-cycles such that, for every translate of a component, there are two square summable cocycles
that pair positively with all unions of other translates, and whose total pairing with the whole
surface is not positive. -/
theorem CirclePattern.exists_cocycles (C : CirclePattern X D) (hT : IsTriangulation X D κ)
    (hS : IsComponentSystem D κ S L) :
    ∃ d : ∀ i, L i × L i →₀ ℝ, (∀ i (h : L i → ℝ),
      Finsupp.linearCombination ℝ (fun p => h p.1 + h p.2 - h (p.1 * p.2)) (d i) = 0) ∧
      ∀ (i₀ : I) (x₀ : X), ∃ z : Fin 2 → X → X → ℝ, (∀ k, IsCocycle (MonoidHom.id X) (z k)) ∧
        (∀ k g, Summable fun x => z k g x ^ 2) ∧
        (∀ i (T : Set X), (∀ (x : X) (l : L i), x * l ∈ T ↔ x ∈ T) → T.Nonempty →
          (i = i₀ → x₀ ∉ T) → 0 < Finsupp.linearCombination ℝ (fun p : L i × L i =>
            ∑' x : T, z 0 p.1 x * z 1 p.2 (x * p.1)) (d i)) ∧
        ∑ i, Finsupp.linearCombination ℝ (fun p : L i × L i =>
          ∑' x : (univ : Set X), z 0 p.1 x * z 1 p.2 (x * p.1)) (d i) ≤ 0 := by
  have hfree : ∀ i, IsFreeSurface (C.IsPositive κ) (S i) (L i) := fun i =>
    C.isFreeSurface hT hS.mem_of_adj fun g _ hs => hS.smul_mem_iff g hs
  choose d hd hdA using fun i => (hfree i).exists_cycle
  refine ⟨d, hd, fun i₀ x₀ => ?_⟩
  obtain ⟨a₀, ha₀, v₀, hv₀⟩ := hS.exists_adj i₀
  have hκ : κ (x₀ • v₀) = true := by
    have h := hT.colour_ne _ _ hv₀
    rw [hS.plain ha₀] at h
    rw [hT.colour_smul]
    simpa using h
  obtain ⟨C', hC', h₀, hpos⟩ := C.exists_move_a hT hκ
  have hsum := C'.summable_re_im hT hκ h₀ hpos
  let f : F → ℝ := fun u => (centre (C'.wall u)).re
  let g : F → ℝ := fun u => (centre (C'.wall u)).im
  have harea := fun i => hdA i v₀ f g (fun u v => (hsum u v).1) fun u v => (hsum u v).2
  refine ⟨fun k y x => (![f, g] k) ((x * y) • v₀) - (![f, g] k) (x • v₀), fun k y y' x => ?_,
    Fin.forall_fin_two.2 ⟨fun y => ?_, fun y => ?_⟩, fun i T hTL hTne hx₀ => ?_, ?_⟩
  · simp only [MonoidHom.id_apply, mul_assoc]
    ring
  · exact (hsum (y • v₀) v₀).1.congr fun x => by simp [f, mul_smul]
  · exact (hsum (y • v₀) v₀).2.congr fun x => by simp [g, mul_smul]
  · refine lt_of_lt_of_eq ?_ (harea i T fun x hx l hl => (hTL x ⟨l, hl⟩).2 hx).symm
    -- the triangles of the union are not the one round `∞`
    have hareapos : ∀ t : Triangle fun u v w => C.IsPositive κ u v w ∧ u ∈ T • S i,
        0 < area f g t.1 := fun t => by
      obtain ⟨v, hv, hvt, h⟩ := C'.exists_mul_area_pos hT hκ hpos h₀ (hC'.2 t.2.1)
      refine pos_of_mul_pos_right h (hpos v ?_).le
      rintro rfl
      obtain ⟨x, hx, s, hs, hxs⟩ := t.2.2
      have hadj : D.Adj (x₀ • v₀) t.1.1 :=
        (hvt.symm ▸ mem_insert t.1.1 _ : t.1.1 ∈ {x | D.Adj (x₀ • v₀) x})
      have hadj' : D.Adj v₀ ((x₀⁻¹ * x) • s) := by
        have := hT.invariant x₀⁻¹ hadj
        rwa [inv_smul_smul, ← hxs, smul_smul] at this
      have hmem := hS.mem_of_adj ((hT.colour_smul x₀ v₀).symm.trans hκ) hv₀ hadj' ha₀
      obtain rfl := hS.eq_of_mem hs hmem
      refine hx₀ rfl ?_
      have := (hTL x ⟨_, inv_mem ((hS.smul_mem_iff _ hs).1 hmem)⟩).2 hx
      simpa using this
    obtain ⟨x, hx⟩ := hTne
    obtain ⟨a, ha, v, hv⟩ := hS.exists_adj i
    have hvκ : κ v = true := by
      have h := hT.colour_ne _ _ hv
      rw [hS.plain ha] at h
      simpa using h
    obtain ⟨b, c, -, -, habc⟩ := C.exists_isPositive hT hvκ hv
    have hsummable := (hfree i).summable_area_translates (T := T)
      (fun x hx l hl => (hTL x ⟨l, hl⟩).2 hx) (f := f) (g := g) (fun u v => (hsum u v).1)
      fun u v => (hsum u v).2
    exact div_pos (hsummable.tsum_pos (fun t => (hareapos t).le) ⟨(x • a, x • b, x • c),
      (hfree i).smul x habc, x, hx, a, ha, rfl⟩ (hareapos _)) (by norm_num)
  · have htot : ∑' t : Triangle (C'.IsPositive κ), area f g t.1 ≤ 0 := by
      obtain ⟨b, c, hb, hc, h⟩ := C'.exists_isPositive hT hκ (hT.invariant x₀ hv₀)
      obtain ⟨hab, hca, hcb⟩ := h.ne
      refine (C'.isPattern hT).tsum_area_nonpos
        (fun u => ?_) (fun u => ?_) (C'.isOrientedSurface hT).rotate
        (C'.exists_mul_area_pos hT hκ hpos h₀) hκ
        ⟨_, b, c, h, setOf_adj_eq hT hκ (hT.invariant x₀ hv₀) hb hc hab hca hcb⟩ h₀ hpos
      · simp [f, centre, Complex.div_ofReal_re, neg_div]
      · simp [g, centre, Complex.div_ofReal_im, neg_div]
    rw [show C'.IsPositive κ = C.IsPositive κ from
      funext fun a => funext fun b => funext fun c => propext hC'] at htot
    have hplain : ∀ {v a}, κ v = true → D.Adj v a → κ a = false := fun {v a} hv hva => by
      have h := hT.colour_ne _ _ hva
      rw [hv] at h
      simpa using h.symm
    have hs : Summable fun t : Triangle (C.IsPositive κ) => area f g t.1 := by
      have h := (C.isFreeSurface hT (S := {u | κ u = false}) (L := ⊤)
        (fun hv _ hvb _ => hplain hv hvb) fun x s hs =>
          ⟨fun _ => trivial, fun _ => (hT.colour_smul x s).trans hs⟩).summable_area_translates
        (T := univ) (fun _ _ _ _ => mem_univ _) (f := f) (g := g) (fun u v => (hsum u v).1)
        fun u v => (hsum u v).2
      exact (Equiv.subtypeEquivRight fun t => ⟨And.left, fun ht => ⟨ht, 1, mem_univ _, t.1,
        hplain ht.choose_spec.1 ht.choose_spec.2.1, one_smul _ _⟩⟩).summable_iff.1 h
    -- the triangles of each component
    have hidx : ∀ t : Triangle (C.IsPositive κ), ∃ i, t.1.1 ∈ (univ : Set X) • S i := fun t => by
      obtain ⟨v, hv, hva, -⟩ := t.2
      obtain ⟨i, x, hx⟩ := hS.exists_smul_mem (hplain hv hva)
      exact ⟨i, x⁻¹, mem_univ _, _, hx, inv_smul_smul x _⟩
    choose idx hidx using hidx
    have hmem : ∀ {t i}, idx t = i → t.1.1 ∈ (univ : Set X) • S i := fun h => h ▸ hidx _
    have huniq : ∀ t i, t.1.1 ∈ (univ : Set X) • S i → idx t = i := fun t i ⟨x, _, s, hs, hxs⟩ => by
      obtain ⟨y, -, s', hs', hys⟩ := hidx t
      refine hS.eq_of_mem (g := x⁻¹ * y) hs' ?_
      have : x • s = y • s' := hxs.trans hys.symm
      rwa [mul_smul, ← this, inv_smul_smul]
    have hpart := (hs.hasSum.tsum_fiberwise idx).unique (hasSum_fintype _)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
      ((Finset.sum_div _ _ _).symm.trans_le (div_nonpos_of_nonpos_of_nonneg (hpart ▸ htot)
        (by norm_num : (0 : ℝ) ≤ 6)))
    refine (harea i univ fun _ _ _ _ => mem_univ _).trans (congrArg (· / 6) ?_)
    let e : idx ⁻¹' {i} ≃ Triangle fun u v w => C.IsPositive κ u v w ∧ u ∈ (univ : Set X) • S i :=
      { toFun := fun t => ⟨t.1.1, t.1.2, hmem t.2⟩
        invFun := fun t => ⟨⟨t.1, t.2.1⟩, huniq _ _ t.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (e.tsum_eq fun t => area f g t.1).symm

/-- **Positive pairings.**  Let a group act on a circle pattern whose triangulated surface has the
components `S i` up to the group, with stabilisers `L i`.  The stabilisers carry two-cycles `d i`
such that, for every family of unions `T i` of translates that is not everything, there are two
square summable cocycles of the group that pair positively with `d i` over each non-empty `T i`.
A relation between the pairings over all translates has equal coefficients. -/
theorem CirclePattern.exists_cycles (C : CirclePattern X D) (hT : IsTriangulation X D κ)
    (hS : IsComponentSystem D κ S L) :
    ∃ d : ∀ i, L i × L i →₀ ℝ, (∀ i (h : L i → ℝ),
      Finsupp.linearCombination ℝ (fun p => h p.1 + h p.2 - h (p.1 * p.2)) (d i) = 0) ∧
      (∀ T : I → Set X, (∀ i (x : X) (l : L i), x * l ∈ T i ↔ x ∈ T i) → (∃ i, T i ≠ univ) →
        ∃ z : Fin 2 → X → X → ℝ, (∀ k, IsCocycle (MonoidHom.id X) (z k)) ∧
          (∀ k g, Summable fun x => z k g x ^ 2) ∧
          ∀ i, (T i).Nonempty → 0 < Finsupp.linearCombination ℝ (fun p : L i × L i =>
            ∑' x : T i, z 0 p.1 x * z 1 p.2 (x * p.1)) (d i)) ∧
      ∀ w : I → ℝ, (∀ z : Fin 2 → X → X → ℝ, (∀ k, IsCocycle (MonoidHom.id X) (z k)) →
        (∀ k g, Summable fun x => z k g x ^ 2) →
          ∑ i, w i * Finsupp.linearCombination ℝ (fun p : L i × L i =>
            ∑' x, z 0 p.1 x * z 1 p.2 (x * p.1)) (d i) = 0) → ∀ i j, w i = w j := by
  obtain ⟨d, hd, h⟩ := C.exists_cocycles hT hS
  refine ⟨d, hd, fun T hTL ⟨i₀, hi₀⟩ => ?_, fun w hw i j => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := (ne_univ_iff_exists_notMem _).1 hi₀
    obtain ⟨z, hz, hz2, hpos, -⟩ := h i₀ x₀
    exact ⟨z, hz, hz2, fun i hi => hpos i _ (hTL i) hi fun e => e ▸ hx₀⟩
  · have : Nonempty I := ⟨i⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => |w i|
    obtain ⟨z, hz, hz2, hpos, hle⟩ := h i₀ 1
    have h0 := hw z hz hz2
    simp only [← tsum_univ fun x => z 0 _ x * z 1 _ (x * _)] at h0
    have key := Canon.CirclePattern.eq_of_sum_mul_eq_zero hi₀ (fun i hi =>
      hpos i univ (fun _ _ => Iff.rfl) univ_nonempty fun e => absurd e hi) hle h0
    exact (key i).trans (key j).symm

end UniversalPairing
