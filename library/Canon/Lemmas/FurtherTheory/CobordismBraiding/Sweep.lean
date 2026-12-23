/-
Two rows of handles change places by an isotopy of the square.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.PlanarExchange
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder

/-!
# Two rows of handles change places

An isotopy of the square carries the two rows of handles past each other and deforms no handle.  At
each time it is a homeomorphism of the surface with the surface whose handles are on their way.  So
the product of the surface with an interval is the crossing of two identity cobordisms.

## Main results

* `FurtherTheory.exists_rowExchange`: the isotopy.
* `FurtherTheory.exists_crossedProduct`: the crossing as a cobordism, and its homeomorphism with the
  identity cobordism.
-/

open FiniteTypeFoundations Function Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

/-! ### The isotopy -/

/-- Room for two rows of handles, not both empty: the rows end at the distances `x` and `y` from the
middle between two handles. -/
theorem exists_rowMargins {s t : ℕ} (h : 0 < s + t) :
    ∃ x y : ℝ, -(1 / 2) < x ∧ x ≤ 1 / 12 ∧ 2 * x < s ∧ -(1 / 2) < y ∧ y ≤ 1 / 12 ∧ 2 * y < t ∧
      0 < x + y := by
  rcases s.eq_zero_or_pos with rfl | hs
  · have ht : (1 : ℝ) ≤ t := by exact_mod_cast (zero_add t ▸ h : 0 < t)
    exact ⟨-(1 / 24), 1 / 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith, by norm_num⟩
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rcases t.eq_zero_or_pos with rfl | ht
  · exact ⟨1 / 12, -(1 / 24), by norm_num, by norm_num, by linarith, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  · have ht : (1 : ℝ) ≤ t := by exact_mod_cast ht
    exact ⟨1 / 12, 1 / 12, by norm_num, by norm_num, by linarith, by norm_num, by norm_num,
      by linarith, by norm_num⟩

/-- **Two rows of handles change places**: an isotopy of the plane, constant outside of the open
square, which translates the feet of each handle along its path. -/
theorem exists_rowExchange (s t : ℕ) :
    ∃ Φ : C(I × (ℝ × ℝ), ℝ × ℝ), (∀ τ, Bijective fun p => Φ (τ, p)) ∧ (∀ p, Φ (0, p) = p) ∧
      (∀ τ p, 1 ≤ max |p.1| |p.2| → Φ (τ, p) = p) ∧
      ∀ τ i, ∀ p ∈ footRegion (s + t) i, Φ (τ, p) =
        p + (2 / (((s + t : ℕ) : ℝ) + 1) * (exchangePath s t i τ).1, (exchangePath s t i τ).2) := by
  rcases (s + t).eq_zero_or_pos with h | h
  · exact ⟨⟨Prod.snd, continuous_snd⟩, fun _ => bijective_id, fun _ => rfl, fun _ _ _ => rfl,
      fun _ i => absurd i.isLt (by omega)⟩
  obtain ⟨x, y, hx, hx', hxs, hy, hy', hyt, hxy⟩ := exists_rowMargins h
  rw [Nat.cast_add]
  have hn : (0 : ℝ) < s + t + 1 := by positivity
  -- the interval of the length `r` about `m`, in the stretched coordinate
  let row (m r : ℝ) : C(Unit × ℝ, ℝ) :=
    ⟨fun p => 2 / ((s : ℝ) + t + 1) * (m + r * p.2) - 1, by fun_prop⟩
  have hmono : ∀ m {r : ℝ}, 0 < r → ∀ z, StrictMonoOn (fun w => row m r (z, w))
      (Icc (-(1 / 2)) (1 / 2)) := fun m r hr z w _ w' _ h => by
    have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h hr) (div_pos two_pos hn)
    simp only [row, ContinuousMap.coe_mk]
    linarith
  have hlt : ∀ {u v : ℝ}, u < v → 2 / ((s : ℝ) + t + 1) * u - 1 < 2 / ((s : ℝ) + t + 1) * v - 1 :=
    fun h => sub_lt_sub_right (mul_lt_mul_of_pos_left h (div_pos two_pos hn)) 1
  have hleft : ∀ {u : ℝ}, 0 < u → -1 < 2 / ((s : ℝ) + t + 1) * u - 1 := fun h =>
    (by ring : (-1 : ℝ) = _).trans_lt (hlt h)
  have hright : ∀ {u : ℝ}, u < s + t + 1 → 2 / ((s : ℝ) + t + 1) * u - 1 < 1 := fun h =>
    (hlt h).trans_eq (by field_simp; ring)
  obtain ⟨Φ, hb, h0, h1, hΦ, -⟩ := HandleSlide.exists_planarExchange (Z := Unit) (ℓ := 1 / 2)
    (by norm_num) (by norm_num) (row ((s + 1) / 2) (s - 2 * x)) (row (t + (s + 1) / 2) (s - 2 * x))
    (row (s + (t + 1) / 2) (t - 2 * y)) (row ((t + 1) / 2) (t - 2 * y))
    (hmono _ (by linarith)) (hmono _ (by linarith)) (hmono _ (by linarith)) (hmono _ (by linarith))
    (fun _ => hleft (by linarith)) (fun _ => hlt (by linarith)) (fun _ => hright (by linarith))
    (fun _ => hleft (by linarith)) (fun _ => hlt (by linarith)) (fun _ => hright (by linarith))
  refine ⟨⟨fun q => Φ (q.1, (), q.2), by fun_prop⟩, fun τ => hb τ (), h0 (), fun τ => h1 τ (),
    fun τ i p hp => ?_⟩
  have key : ∀ {m r : ℝ}, 0 < r → |((s : ℝ) + t + 1) / 2 * (p.1 + 1) - m| ≤ r / 2 →
      ∃ w ∈ Icc (-(1 / 2)) (1 / 2), ∀ k,
        row k r ((), w) = p.1 + 2 / ((s : ℝ) + t + 1) * (k - m) := fun {m r} hr h => by
    refine ⟨(((s : ℝ) + t + 1) / 2 * (p.1 + 1) - m) / r, abs_le.1 ?_, fun k => ?_⟩
    · rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      linarith
    · simp only [row, ContinuousMap.coe_mk]
      field_simp
      ring
  have hp0 : |((s + t : ℕ) + 1) / 2 * (p.1 + 1) - ((i : ℕ) + 1)| ≤ 5 / 12 := hp.1
  rw [Nat.cast_add, abs_le] at hp0
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hi1 : ((i : ℕ) : ℝ) + 1 ≤ s + t := by exact_mod_cast i.isLt
  rcases lt_or_ge (i : ℕ) s with hi | hi
  · have his : ((i : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast hi
    obtain ⟨w, hw, e⟩ := key (m := (s + 1) / 2) (r := s - 2 * x) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have := (hΦ τ () w hw p.2 hp.2).1
    rw [e, e, sub_self, mul_zero, add_zero] at this
    refine this.trans (Prod.ext ?_ ?_)
    · simp [exchangePath, hi]
      ring
    · simp [exchangePath, hi]
  · have his : (s : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
    obtain ⟨w, hw, e⟩ := key (m := s + (t + 1) / 2) (r := t - 2 * y) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have := (hΦ τ () w hw p.2 hp.2).2
    rw [e, e, sub_self, mul_zero, add_zero] at this
    refine this.trans (Prod.ext ?_ ?_)
    · simp [exchangePath, hi.not_gt]
      ring
    · simp [exchangePath, hi.not_gt]

/-! ### The surface with its handles on their way -/

/-- A bijection of the plane, applied to the first two coordinates, is one of three-space. -/
theorem bijective_planar {f : ℝ × ℝ → ℝ × ℝ} (hf : Bijective f) :
    Bijective fun q : Space => (!₂[(f (q 0, q 1)).1, (f (q 0, q 1)).2, q 2] : Space) := by
  refine ⟨fun q r h => ?_, fun r => ?_⟩
  · have hj := fun j => congrArg (fun x : Space => x j) h
    have h0 := hf.injective (Prod.ext (hj 0) (hj 1))
    ext j
    fin_cases j
    exacts [congrArg Prod.fst h0, congrArg Prod.snd h0, hj 2]
  · obtain ⟨p, hp⟩ := hf.surjective (r 0, r 1)
    exact ⟨!₂[p.1, p.2, r 2], by ext j; fin_cases j <;> simp [hp]⟩

/-- A map of the square which translates the feet of each handle carries the surface, and nothing
else, to the surface with its handles in the new places. -/
theorem mem_movedSurface_iff {n : ℕ} {d : Fin n → ℝ × ℝ} {f : ℝ × ℝ → ℝ × ℝ} (hb : Bijective f)
    (ho : ∀ p, 1 ≤ max |p.1| |p.2| → f p = p)
    (hf : ∀ i, ∀ p ∈ footRegion n i, f p = p + (2 / ((n : ℝ) + 1) * (d i).1, (d i).2)) (q : Space) :
    (!₂[(f (q 0, q 1)).1, (f (q 0, q 1)).2, q 2] : Space) ∈ movedSurface d ↔
      q ∈ standardSurface n := by
  let F (q : Space) : Space := !₂[(f (q 0, q 1)).1, (f (q 0, q 1)).2, q 2]
  have hv : ∀ i r, coreDistSq n i r ≤ (1 / 12) ^ 2 → F r = r + handleVector n (d i) :=
    fun i r h => by
      have hr := hf i (r 0, r 1) ⟨(abs_handleCoord_le_of_coreDistSq_le h).trans (by norm_num),
        (bounds_of_coreDistSq_le h).2.2.trans (by norm_num)⟩
      ext j
      fin_cases j <;> simp [F, hr, handleVector]
  have hc : ∀ i, coreDistSq n i (F q - handleVector n (d i)) = coreDistSq n i q ∨
      (1 / 12) ^ 2 < coreDistSq n i (F q - handleVector n (d i)) ∧
        (1 / 12) ^ 2 < coreDistSq n i q := fun i => by
    by_contra! h
    rcases le_or_gt (coreDistSq n i (F q - handleVector n (d i))) ((1 / 12) ^ 2) with h' | h'
    · exact h.1 (congrArg _
        ((bijective_planar hb).injective ((hv i _ h').trans (sub_add_cancel _ _))))
    · exact h.1 (congrArg _ (sub_eq_of_eq_add (hv i q (h.2 h'))))
  have hs : ∀ p : ℝ × ℝ, |(f p).1| ≤ 1 ∧ |(f p).2| ≤ 1 ↔ |p.1| ≤ 1 ∧ |p.2| ≤ 1 := fun p => by
    rw [← max_le_iff, ← max_le_iff]
    by_cases h : f p = p
    · rw [h]
    · exact iff_of_true (not_lt.1 fun h' => h (hb.injective (ho _ h'.le)))
        (not_lt.1 fun h' => h (ho _ h'.le))
  have hle : ∀ i, (1 / 12) ^ 2 ≤ coreDistSq n i (F q - handleVector n (d i)) ↔
      (1 / 12) ^ 2 ≤ coreDistSq n i q := fun i =>
    (hc i).elim (fun h => by rw [h]) fun h => iff_of_true h.1.le h.2.le
  have heq : ∀ i, coreDistSq n i (F q - handleVector n (d i)) = (1 / 12) ^ 2 ↔
      coreDistSq n i q = (1 / 12) ^ 2 := fun i =>
    (hc i).elim (fun h => by rw [h]) fun h => iff_of_false h.1.ne' h.2.ne'
  exact and_assoc.symm.trans ((and_congr (hs (q 0, q 1)) (and_congr_right' (or_congr
    (and_congr_right' (forall_congr' hle)) (exists_congr heq)))).trans and_assoc)

/-- When the rows have changed places, the surface is what it was. -/
theorem movedSurface_exchangePath_one (s t : ℕ) :
    (movedSurface fun i => exchangePath s t i 1) = standardSurface (s + t) := by
  let e : Equiv.Perm (Fin (s + t)) := finAddFlip.trans (finCongr (Nat.add_comm t s))
  have h : ∀ i q, coreDistSq (s + t) i (q - handleVector (s + t) (exchangePath s t i 1)) =
      coreDistSq (s + t) (e i) q := fun i q => by
    have hn : (s : ℝ) + t + 1 ≠ 0 := by positivity
    have hp : ∀ k ≤ 2, partTime k 1 = 1 := fun k hk =>
      congrArg Subtype.val (HandleSlide.partTimeI_one hk)
    have hx : handleCoord (s + t) i (q - handleVector (s + t) (exchangePath s t i 1)) =
        handleCoord (s + t) (e i) q := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [handleCoord, handleVector, exchangePath, hp, e]
        field_simp
        ring
      · simp [handleCoord, handleVector, exchangePath, hp, e]
        field_simp
        ring
    have h1 : (exchangePath s t i 1).2 = 0 := by
      unfold exchangePath
      split_ifs <;> simp [hp]
    rw [coreDistSq, hx, coreDistSq]
    simp [handleVector, h1]
  ext q
  simp only [movedSurface, standardSurface, mem_ofPred_eq, h]
  rw [e.forall_congr_right (q := fun i => (1 / 12) ^ 2 ≤ coreDistSq (s + t) i q),
    e.exists_congr_right (q := fun i => coreDistSq (s + t) i q = (1 / 12) ^ 2)]

/-! ### The crossing -/

/-- The product of the surface with an interval is **the crossing of two rows of handles**. -/
theorem exists_homeomorph_handleCrossing (s t : ℕ) :
    ∃ (φ : standardSurface (s + t) ≃ₜ standardSurface (s + t))
      (E : standardSurface (s + t) × Icc (-1 : ℝ) 1 ≃ₜ handleCrossing s t),
      SlidesHandles (exchangePath s t) φ ∧ FixesRim φ ∧
      (∀ x h, (E (x, ⟨-1, h⟩) : Space × ℝ) = (x.1, -1)) ∧
      (∀ x h, (E (x, ⟨1, h⟩) : Space × ℝ) = ((φ x).1, 1)) ∧
      ∀ (x : standardSurface (s + t)) z, max |(x : Space) 0| |(x : Space) 1| = 1 →
        (E (x, z) : Space × ℝ) = (x.1, z.1) := by
  obtain ⟨Φ, hb, h0, ho, hf⟩ := exists_rowExchange s t
  let F (τ : I) (q : Space) : Space := !₂[(Φ (τ, q 0, q 1)).1, (Φ (τ, q 0, q 1)).2, q 2]
  have hF : ∀ τ q, F τ q ∈ (movedSurface fun i => exchangePath s t i τ) ↔
      q ∈ standardSurface (s + t) := fun τ => mem_movedSurface_iff (hb τ) (ho τ) (hf τ)
  have hF1 := fun q => movedSurface_exchangePath_one s t ▸ hF 1 q
  have hFb : ∀ τ, Bijective (F τ) := fun τ => bijective_planar (hb τ)
  have hFc : Continuous fun p : I × Space => F p.1 p.2 := by fun_prop
  have hFr : ∀ τ (x : Space), Φ (τ, x 0, x 1) = (x 0, x 1) → F τ x = x := fun τ x h => by
    ext j
    fin_cases j <;> simp [F, h]
  let f (x : standardSurface (s + t)) : standardSurface (s + t) := ⟨F 1 x, (hF1 x).2 x.2⟩
  have hφ : IsHomeomorph f := isHomeomorph_iff_continuous_bijective.2 ⟨by fun_prop,
    fun x y h => Subtype.ext ((hFb 1).injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := (hFb 1).surjective y
      exact ⟨⟨x, (hF1 x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩
  let time (z : Icc (-1 : ℝ) 1) : I := ⟨(z + 1) / 2, by linarith [z.2.1], by linarith [z.2.2]⟩
  have ht : ∀ (z : Icc (-1 : ℝ) 1) (τ : I), (z : ℝ) = 2 * τ - 1 → time z = τ := fun z τ h =>
    Subtype.ext (by simp only [time, h]; ring)
  let g (p : standardSurface (s + t) × Icc (-1 : ℝ) 1) : handleCrossing s t :=
    ⟨(F (time p.2) p.1, p.2), time p.2, by simp only [time]; ring, (hF _ _).2 p.1.2⟩
  have hE : IsHomeomorph g := by
    refine isHomeomorph_iff_continuous_bijective.2 ⟨by fun_prop, ?_, ?_⟩
    · rintro ⟨x, z⟩ ⟨y, w⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (congrArg Subtype.val h)
      obtain rfl : z = w := Subtype.ext h2
      exact Prod.ext (Subtype.ext ((hFb _).injective h1)) rfl
    · rintro ⟨⟨y, u⟩, τ, hu, hy⟩
      obtain ⟨x, rfl⟩ := (hFb τ).surjective y
      have hu : u = 2 * (τ : ℝ) - 1 := hu
      exact ⟨(⟨x, (hF τ x).1 hy⟩, ⟨u, by linarith [τ.2.1], by linarith [τ.2.2]⟩),
        Subtype.ext (Prod.ext (congrArg (F · x) (ht _ τ hu)) rfl)⟩
  exact ⟨hφ.homeomorph, hE.homeomorph, ⟨Φ, hb, h0, ho, hf, fun _ => rfl⟩,
    fun x hx => Subtype.ext (hFr 1 x (ho 1 _ hx.ge)),
    fun x _ => Prod.ext ((congrArg (F · x) (ht _ 0 (by simp))).trans (hFr 0 x (h0 _))) rfl,
    fun x _ => Prod.ext (congrArg (F · x) (ht _ 1 (by norm_num))) rfl,
    fun x z hx => Prod.ext (hFr _ x (ho _ _ hx.ge)) rfl⟩

/-- **The crossing of two identity cobordisms is a cobordism** `N`, and a homeomorphism of `N` with
the identity cobordism exchanges the two rows of handles at the bottom. -/
theorem exists_crossedProduct (s t : ℕ) :
    ∃ (φ : standardSurface (s + t) ≃ₜ standardSurface (s + t)) (N : Cobordism (t + s) (s + t))
      (H : N.carrier ≃ₜ handleCrossing s t) (K : N.carrier ≃ₜ (Cobordism.identity (t + s)).carrier),
      SlidesHandles (exchangePath s t) φ ∧ (∀ x, (H (N.bottom x) : Space × ℝ) = (x.1, -1)) ∧
      (∀ x, (H (N.top x) : Space × ℝ) = (x.1, 1)) ∧
      (∀ p, (H (N.side p) : Space × ℝ) = (!₂[p.1 0, p.1 1, 0], p.1 2)) ∧
      (∀ x, K (N.top x) = (Cobordism.identity (t + s)).top x) ∧
      (∀ p, K (N.side p) = (Cobordism.identity (t + s)).side p) ∧
      ∀ (x : standardSurface (s + t)) (y : standardSurface (t + s)), (y : Space) = φ x →
        K (N.bottom x) = (Cobordism.identity (t + s)).bottom y := by
  obtain ⟨φ, E, hφ, hr, hb, ht, hs⟩ := exists_homeomorph_handleCrossing s t
  rw [Nat.add_comm t s]
  have top_eq := Cobordism.mappingCylinder_top hr.symm
  have bottom_eq := Cobordism.mappingCylinder_bottom hr.symm
  have side_eq := Cobordism.mappingCylinder_side hr.symm
  refine ⟨φ, Cobordism.mappingCylinder φ.symm hr.symm, E, φ.prodCongr (.refl _), hφ,
    fun x => (congrArg (fun z => (E z : Space × ℝ)) (bottom_eq x)).trans (hb x _),
    fun x => (congrArg (fun z => (E z : Space × ℝ)) (top_eq x)).trans ((ht _ _).trans ?_),
    fun p => (congrArg (fun z => (E z : Space × ℝ)) (side_eq p)).trans
      ((hs _ _ (Cobordism.max_abs_rimPoint p)).trans (Prod.ext ?_ rfl)),
    fun x => (congrArg (φ.prodCongr (.refl _)) (top_eq x)).trans ?_,
    fun p => (congrArg (φ.prodCongr (.refl _)) (side_eq p)).trans ?_,
    fun x y h => (congrArg (φ.prodCongr (.refl _)) (bottom_eq x)).trans ?_⟩
  · rw [φ.apply_symm_apply]
  · ext j
    fin_cases j <;> simp [Cobordism.rimPoint, vertical]
  · exact (congrArg (·, _) (φ.apply_symm_apply x)).trans (productParam_top x).symm
  · exact (congrArg (·, _) (hr _ (Cobordism.max_abs_rimPoint p))).trans ((side_eq p).symm.trans
      ((Cobordism.identity _).reparametrise_side φ.symm hr.symm p))
  · exact (congrArg (·, _) (Subtype.ext h.symm)).trans (productParam_bottom y).symm

end FurtherTheory

end
