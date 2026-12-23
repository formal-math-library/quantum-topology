import Canon.Lemmas.Bordism.Higher.Bend
import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# The product of a bordism with the bend

A bordism with one interval in each direction, seen over the curve `(2 u - 1)^2 = g t` of the bend
in the first direction, is a bordism again.  It is empty over the first interval of the bend, and
over the last it consists of two copies of the given bordism.  So two copies of a bordism together
bound a bordism.

## Main definitions and results

* `HigherBord.bendProduct M`: the product of a set with the bend.
* `HigherBord.PBordSimplex.exists_bendProduct`: for a bordism it is a bordism.
-/

open Set
open scoped ContDiff

namespace HigherBord

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The part of a submanifold on which a function vanishes.  If `p` together with the derivative of
`g` at `x` is submersive on `M`, then `p` is submersive on the part of `M` where `g` vanishes. -/
theorem IsSubmersiveOnAt.inter_level {d : ℕ} {M : Set E} {x : E} {G : Type*} [AddCommGroup G]
    [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hx : g x = 0)
    (h : IsSubmersiveOnAt (d + 1) M (p.prod (fderiv ℝ g x : E →ₗ[ℝ] ℝ)) (T.prod ⊤) x) :
    IsSubmersiveOnAt d (M ∩ {e | g e = 0}) p T x := by
  obtain ⟨hxM, c, F, hc, ⟨hF, hs, U, hU, hxU, hMU⟩, hmaps, hT⟩ := h
  have hcons : ∀ (a : ℝ) (v : Fin c → ℝ), (Fin.cons a v : Fin (c + 1) → ℝ) = 0 ↔ a = 0 ∧ v = 0 :=
    fun _ _ => Matrix.cons_eq_zero_iff
  have hd : fderiv ℝ (fun e => (Fin.cons (g e) (F e) : Fin (c + 1) → ℝ)) x =
      (fderiv ℝ g x).finCons (fderiv ℝ F x) :=
    (HasFDerivAt.finCons (hg.differentiable (by simp) x).hasFDerivAt
      (hF.differentiable (by simp) x).hasFDerivAt).fderiv
  have hker : ∀ e, fderiv ℝ (fun e => (Fin.cons (g e) (F e) : Fin (c + 1) → ℝ)) x e = 0 ↔
      fderiv ℝ g x e = 0 ∧ fderiv ℝ F x e = 0 := fun e => by
    rw [hd]
    exact hcons _ _
  refine ⟨⟨hxM, hx⟩, c + 1, fun e => Fin.cons (g e) (F e), by omega,
    ⟨contDiff_pi.2 (Fin.cases hg (contDiff_pi.1 hF)), fun y => ?_, U, hU, hxU, ?_⟩,
    fun e he => (hmaps e ((hker e).1 he).2).1, fun w hw => ?_⟩
  · obtain ⟨e, he⟩ := hs (Fin.tail y)
    obtain ⟨e', he', hpe'⟩ := hT (0, y 0 - fderiv ℝ g x e) ⟨T.zero_mem, trivial⟩
    have hge' : fderiv ℝ g x e' = y 0 - fderiv ℝ g x e := congrArg Prod.snd hpe'
    refine ⟨e + e', ?_⟩
    rw [hd, ← Fin.cons_self_tail y]
    refine congrArg₂ (Fin.cons (α := fun _ => ℝ)) ?_ ?_
    · simp [hge']
    · simp [he, he']
  · ext z
    have hz := Set.ext_iff.mp hMU z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, hcons] at hz ⊢
    tauto
  · obtain ⟨e, he, hpe⟩ := hT (w, 0) ⟨hw, trivial⟩
    exact ⟨e, (hker e).2 ⟨congrArg Prod.snd hpe, he⟩, congrArg Prod.fst hpe⟩

end Level

variable {r d : ℕ}

/-- The equation of the bend, in the ambient space of its product with a bordism. -/
noncomputable def bendLevel (e : Ambient (r + 1) (d + 1) 0) : ℝ :=
  (2 * e.1 0 - 1) ^ 2 - bendProfile (e.2.1 0)

/-- The equation is smooth. -/
theorem contDiff_bendLevel : ContDiff ℝ ∞ (bendLevel (r := r) (d := d)) :=
  ContDiff.sub (f := fun e : Ambient (r + 1) (d + 1) 0 => (2 * e.1 0 - 1) ^ 2) (by fun_prop)
    (contDiff_bendProfile.comp (by fun_prop))

/-- The derivative of the equation. -/
theorem fderiv_bendLevel (x e : Ambient (r + 1) (d + 1) 0) :
    fderiv ℝ bendLevel x e = 4 * (2 * x.1 0 - 1) * e.1 0 - bendSlope (x.2.1 0) * e.2.1 0 := by
  refine HasDerivAt.unique
    ((contDiff_bendLevel.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt e) ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have ht : HasDerivAt (fun s : ℝ => x.2.1 0 + s * e.2.1 0) (e.2.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 0)).const_add (x.2.1 0)
  have hg : HasDerivAt bendProfile (bendSlope (x.2.1 0)) (x.2.1 0 + 0 * e.2.1 0) := by
    rw [zero_mul, add_zero]
    exact (contDiff_bendProfile.differentiable (by simp) _).hasDerivAt
  exact ((((hv.const_mul 2).sub_const 1).pow 2).sub
    (hg.comp (h₂ := bendProfile) (0 : ℝ) ht)).congr_deriv (by norm_num; ring)

/-- The product of a set with the bend. -/
def bendProduct (M : Set (Total r (d + 1) 0)) : Set (Total (r + 1) (d + 1) 0) :=
  {x | x.tail ∈ M ∧ bendLevel x.toAmbient = 0}

/-- The product with the bend in the ambient space. -/
theorem image_bendProduct (M : Set (Total r (d + 1) 0)) :
    Total.toAmbient '' bendProduct M =
      Ambient.tail r (d + 1) 0 ⁻¹' (Total.toAmbient '' M) ∩ {e | bendLevel e = 0} := by
  ext e
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨⟨x.tail, hx, rfl⟩, hx0⟩
  · rintro ⟨⟨y, hy, hye⟩, he0⟩
    have h1 : y.1 = fun i => e.1 i.succ := congrArg Prod.fst hye
    have h2 : (y.2.1, y.2.2.1) = e.2 := congrArg Prod.snd hye
    have h3 : Total.toAmbient ((e.1, y.2) : Total (r + 1) (d + 1) 0) = e := Prod.ext rfl h2
    exact ⟨(e.1, y.2), ⟨(Prod.ext h1.symm rfl : Total.tail (e.1, y.2) = y) ▸ hy, h3 ▸ he0⟩, h3⟩

/-- A projection of the box coordinates that is onto, and that forgets the first coordinate at the
turning points of the bend, is submersive on the product with the bend. -/
theorem PBordSimplex.isSubmersiveOnAt_bendProduct
    (σ : PBordSimplex r (d + 1) (d + 1) (fun _ => 0) 0) {x : Total (r + 1) (d + 1) 0}
    (hx : x ∈ bendProduct σ.M) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (Q : ({j : Fin (d + 1) // 0 ≤ j} → ℝ) × (Fin (0 + 1) → ℝ) →ₗ[ℝ] G) {T : Submodule ℝ G}
    (hQ : ∀ v ∈ Submodule.prod ⊤ (simplexDirection 0), Q v ∈ T)
    (hQ' : ∀ w ∈ T, ∃ v ∈ Submodule.prod ⊤ (simplexDirection 0), Q v = w)
    (h0 : 2 * x.1 0 = 1 → Q (Pi.single ⟨0, le_rfl⟩ 1, 0) = 0) :
    IsSubmersiveOnAt (d + 1 + 0) (Total.toAmbient '' bendProduct σ.M)
      (Q ∘ₗ cutProj (r + 1) (d + 1) 0 0) T x.toAmbient := by
  have hbox := σ.subset_box _ hx.1 0
  have htail : ∀ (a : ℝ) (e : Ambient r (d + 1) 0),
      Ambient.tail r (d + 1) 0 (Fin.cons a e.1, e.2) = e := fun a e =>
    Prod.ext (funext fun i => by simp [Ambient.tail]) rfl
  have hL : IsSubmersiveOnAt (d + 1 + 0 + 1) (Ambient.tail r (d + 1) 0 ⁻¹' (Total.toAmbient '' σ.M))
      ((Ambient.firstCoord r (d + 1) 0 : Ambient (r + 1) (d + 1) 0 →ₗ[ℝ] ℝ).prod
        (cutProj (r + 1) (d + 1) 0 0))
      (Submodule.prod ⊤ (Submodule.prod ⊤ (simplexDirection 0))) x.toAmbient := by
    refine IsSubmersiveOnAt.preimage_linear (Ambient.tail r (d + 1) 0) ?_
      (σ.cut_submersive 0 0 _ hx.1 hbox.1.le hbox.2.le)
      (fun K _ y => ⟨_, 0, K.zero_mem, by rw [htail 0 y, add_zero]⟩) ?_ fun e he => ⟨trivial, he⟩
    · rw [finrank_ambient, finrank_ambient]
      omega
    · rintro K hK ⟨a, w⟩ ⟨-, hw⟩
      obtain ⟨e, he, hew⟩ := hK w hw
      exact ⟨(Fin.cons a e.1, e.2), (htail a e).symm ▸ he,
        Prod.ext (by simp [Ambient.firstCoord]) hew⟩
  -- the derivative of the equation, in terms of the two projections
  let q := (Q ∘ₗ LinearMap.snd ℝ ℝ _).prod
    ((4 * (2 * x.1 0 - 1)) • LinearMap.fst ℝ ℝ (({j : Fin (d + 1) // 0 ≤ j} → ℝ) × (Fin 1 → ℝ)) -
      bendSlope (x.2.1 0) • (LinearMap.proj ⟨0, le_rfl⟩ ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
        LinearMap.snd ℝ ℝ _))
  have hq : (Q ∘ₗ cutProj (r + 1) (d + 1) 0 0).prod
      (fderiv ℝ bendLevel x.toAmbient : Ambient (r + 1) (d + 1) 0 →ₗ[ℝ] ℝ) =
      q ∘ₗ (Ambient.firstCoord r (d + 1) 0 : Ambient (r + 1) (d + 1) 0 →ₗ[ℝ] ℝ).prod
        (cutProj (r + 1) (d + 1) 0 0) := by
    refine LinearMap.ext fun e => Prod.ext rfl ?_
    exact fderiv_bendLevel x.toAmbient e
  rw [image_bendProduct]
  refine IsSubmersiveOnAt.inter_level contDiff_bendLevel hx.2 ?_
  rw [hq]
  refine hL.mono q ?_ fun v hv => ⟨hQ _ hv.2, trivial⟩
  rintro ⟨w, z⟩ ⟨hw, -⟩
  obtain ⟨v, hv, rfl⟩ := hQ' w hw
  have hqv : ∀ (a : ℝ) (v : ({j : Fin (d + 1) // 0 ≤ j} → ℝ) × (Fin (0 + 1) → ℝ)), q (a, v) =
      (Q v, 4 * (2 * x.1 0 - 1) * a - bendSlope (x.2.1 0) * v.1 ⟨0, le_rfl⟩) := fun _ _ => rfl
  by_cases hu : 2 * x.1 0 = 1
  · have hs : bendSlope (x.2.1 0) ≠ 0 := by
      refine (bendSlope_pos (lt_of_not_ge fun h => ?_)).ne'
      have h1 : (2 * x.1 0 - 1) ^ 2 - bendProfile (x.2.1 0) = 0 := hx.2
      rw [hu, bendProfile_of_nonneg h] at h1
      norm_num at h1
    let c := -z / bendSlope (x.2.1 0) - v.1 ⟨0, le_rfl⟩
    refine ⟨(0, v + c • (Pi.single ⟨0, le_rfl⟩ 1, 0)), ⟨trivial, trivial, ?_⟩, ?_⟩
    · simpa using hv.2
    · rw [hqv, map_add, map_smul, h0 hu, smul_zero, add_zero]
      refine Prod.ext rfl ?_
      simp [c]
      field_simp
  · have hu' : 2 * x.1 0 - 1 ≠ 0 := sub_ne_zero.2 hu
    refine ⟨((z + bendSlope (x.2.1 0) * v.1 ⟨0, le_rfl⟩) / (4 * (2 * x.1 0 - 1)), v),
      ⟨trivial, hv⟩, ?_⟩
    rw [hqv]
    refine Prod.ext rfl ?_
    show 4 * (2 * x.1 0 - 1) * (_ / (4 * (2 * x.1 0 - 1))) - _ = z
    rw [mul_div_cancel₀ _ (by positivity)]
    ring

/-- Two intervals of the first direction that together span the box of one span the same box. -/
theorem mem_boxFamily_cases_iff {I : ∀ _ : Fin (d + 1), IntSimplex 0 0} {J : IntSimplex 1 0}
    (ha : J.a 0 = (I 0).a 0) (hb : J.b 1 = (I 0).b 0) {q : (Fin (d + 1) → ℝ) × ExtSimplex 0} :
    q ∈ boxFamily (k := Fin.cons 1 fun _ => 0) (Fin.cases J fun i => I i.succ) ↔
      q ∈ boxFamily I :=
  have h : (J.a 0 q.2 < q.1 0 ∧ q.1 0 < J.b 1 q.2) ↔
      ((I 0).a 0 q.2 < q.1 0 ∧ q.1 0 < (I 0).b 0 q.2) := by rw [ha, hb]
  ⟨fun hq => Fin.cases (h.1 (hq 0)) fun i => hq i.succ,
    fun hq => Fin.cases (h.2 (hq 0)) fun i => hq i.succ⟩

/-- A bordism with one interval in each direction is a bordism from itself to its part over a
smaller interval of the first direction. -/
theorem PBordSimplex.exists_cases (σ : PBordSimplex r (d + 1) (d + 1) (fun _ => 0) 0)
    {J : IntSimplex 1 0} (ha : J.a 0 = (σ.I 0).a 0) (hb : J.b 1 = (σ.I 0).b 0) :
    ∃ τ : PBordSimplex r (d + 1) (d + 1) (Fin.cons 1 fun _ => 0) 0,
      τ.I = Fin.cases J (fun i => σ.I i.succ) ∧ τ.M = σ.M := by
  refine ⟨{ I := Fin.cases J fun i => σ.I i.succ
            M := σ.M
            subset_box := fun x hx => (mem_boxFamily_cases_iff ha hb).2 (σ.subset_box x hx)
            isBounded := σ.isBounded
            isClosed := fun x hx hb' => σ.isClosed x hx ((mem_boxFamily_cases_iff ha hb).1 hb')
            proper := fun K hK => σ.proper K fun q hq => (mem_boxFamily_cases_iff ha hb).1 (hK hq)
            submersion := σ.submersion
            cut_submersive := Fin.cases (fun j x hx _ _ => ?_) fun i => σ.cut_submersive i.succ },
    rfl, rfl⟩
  have h := σ.subset_box x hx 0
  exact σ.cut_submersive 0 0 x hx h.1.le h.2.le

/-- The product with the bend of a bordism over `(-1, 1)` in the first direction is a bordism with
the intervals of the bend in that direction. -/
theorem PBordSimplex.exists_bendProduct (σ : PBordSimplex r (d + 1) (d + 1) (fun _ => 0) 0)
    (ha : (σ.I 0).a 0 = fun _ => -1) (hb : (σ.I 0).b 0 = fun _ => 1) :
    ∃ τ : PBordSimplex (r + 1) (d + 1) (d + 1) (Fin.cons 1 fun _ => 0) 0,
      τ.I = Fin.cases bendIntervals (fun i => σ.I i.succ) ∧ τ.M = bendProduct σ.M := by
  have hbox : ∀ {x : Total (r + 1) (d + 1) 0}, x.2 ∈ boxFamily (k := Fin.cons 1 fun _ => 0)
      (Fin.cases bendIntervals fun i => σ.I i.succ) ↔ x.2 ∈ boxFamily σ.I :=
    mem_boxFamily_cases_iff ha.symm hb.symm
  have hbdd : Bornology.IsBounded (Prod.fst '' bendProduct σ.M) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨max C 1, ?_⟩
    rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right zero_le_one)).2 (Fin.cases ?_ fun i => ?_)
    · have h1 := bendProfile_le_one (x.2.1 0)
      have h2 : (2 * x.1 0 - 1) ^ 2 - bendProfile (x.2.1 0) = 0 := hx0
      exact le_max_of_le_right (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
    · exact ((norm_le_pi_norm (Total.tail x).1 i).trans (hC _ ⟨_, hx, rfl⟩)).trans
        (le_max_left C 1)
  have hclosed : ∀ x ∈ closure (bendProduct σ.M), x.2 ∈ boxFamily (k := Fin.cons 1 fun _ => 0)
      (Fin.cases bendIntervals fun i => σ.I i.succ) → x ∈ bendProduct σ.M := fun x hx hb =>
    ⟨σ.isClosed _ (Total.continuous_tail.closure_preimage_subset σ.M
      (closure_mono (fun y hy => hy.1) hx)) (hbox.1 hb), closure_minimal (fun y hy => hy.2)
        (isClosed_eq (contDiff_bendLevel.continuous.comp Total.continuous_toAmbient)
          continuous_const) hx⟩
  refine ⟨{ I := Fin.cases bendIntervals fun i => σ.I i.succ
            M := bendProduct σ.M
            subset_box := fun x hx => hbox.2 (σ.subset_box _ hx.1)
            isBounded := hbdd
            isClosed := hclosed
            proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded hbdd hclosed hK hKc
            submersion := fun x hx => ?_
            cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl, rfl⟩
  · exact σ.isSubmersiveOnAt_bendProduct hx (LinearMap.snd ℝ _ _) (fun v hv => hv.2)
      (fun w hw => ⟨(0, w), ⟨trivial, hw⟩, rfl⟩) fun _ => rfl
  · let Q : (({m : Fin (d + 1) // 0 ≤ m} → ℝ) × (Fin (0 + 1) → ℝ)) →ₗ[ℝ]
        ({m : Fin (d + 1) // i ≤ m} → ℝ) × (Fin (0 + 1) → ℝ) :=
      (LinearMap.funLeft ℝ ℝ fun m => ⟨m.1, Fin.zero_le _⟩).prodMap LinearMap.id
    refine σ.isSubmersiveOnAt_bendProduct hx Q (fun v hv => ⟨trivial, hv.2⟩)
      (fun w hw => ⟨(fun m => if h : i ≤ m.1 then w.1 ⟨m.1, h⟩ else 0, w.2), ⟨trivial, hw.2⟩,
        Prod.ext (funext fun m => dif_pos m.2) rfl⟩) fun hu => ?_
    have hi : i ≠ 0 := by
      rintro rfl
      have h3 : (2 * x.1 0 - 1) ^ 2 - bendProfile (x.2.1 0) = 0 := hx.2
      rw [hu] at h3
      obtain hj | hj := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      · subst hj
        have h4 : x.2.1 0 ≤ -1 / 2 := h2
        linarith [bendProfile_neg h4]
      · subst hj
        have h4 : 0 ≤ x.2.1 0 := h1
        linarith [bendProfile_of_nonneg h4]
    exact Prod.ext (funext fun m => Pi.single_eq_of_ne (fun hm => hi (le_antisymm
      (m.2.trans_eq (congrArg Subtype.val hm)) (Fin.zero_le i))) _) rfl

end HigherBord
