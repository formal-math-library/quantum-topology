/-
Cobordisms pass each other when handles are exchanged.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.BlockExchange
import Canon.Lemmas.FurtherTheory.HandleSlide.ExchangeClass
import Canon.Lemmas.FurtherTheory.HandleSlide.PlanarExchange
import Canon.Lemmas.FiniteTypeFoundations.Examples.Reparametrise

/-!
# The exchange of handles is natural

Two relative cobordisms which stand side by side pass each other as a whole.  At the top and at the
bottom this is a slide of the handles of one in front of those of the other.

## Main results

* `FurtherTheory.exists_homeomorph_slide`: the homeomorphism of `M ⊗ N` with `N ⊗ M`.
* `FurtherTheory.IsHandleExchange.naturality`: the exchange of handles is natural.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations StatementNotions Function Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

open HandleSlide RelativeCobordismCat

variable {g f h k : ℕ}

/-- Where the handles of `F_g` stand, its places in two sums differ by a translation. -/
theorem exists_coord {ℓ : ℝ} (hg : IsWide g ℓ) (h : ℕ) {X : ℝ}
    (hX : X ∈ Icc (7 / 12) ((g : ℝ) + 5 / 12)) :
    ∃ x ∈ Icc (-ℓ) ℓ, leftCoord g h x = 2 / ((g : ℝ) + h + 1) * X - 1 ∧
      rightCoord h g x = 2 / ((g : ℝ) + h + 1) * (h + X) - 1 := by
  have hn : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have e : ((g : ℝ) + 1) / 2 * (2 / ((g : ℝ) + 1) * X - 1 + 1) = X := by
    field_simp
    ring
  unfold IsWide at hg
  refine ⟨2 / ((g : ℝ) + 1) * X - 1, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [neg_le_sub_iff_le_add, div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hn]
    linarith [hX.1]
  · rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ hn]
    linarith [hX.2]
  · rw [leftCoord, e, leftStretch_of_le (hX.2.trans (by linarith))]
    ring
  · rw [rightCoord, e, rightStretch_of_ge h (le_trans (by norm_num) hX.1)]
    ring

/-- A map which exchanges the two blocks of `F_(g + h)` moves the handles. -/
theorem movesHandles_exchange {ℓ : ℝ} (hg : IsWide g ℓ) (hh : IsWide h ℓ) {τ : I}
    {f : ℝ × ℝ → ℝ × ℝ} (hb : Bijective f) (ho : ∀ p, 1 ≤ max |p.1| |p.2| → f p = p)
    (hf : ∀ x ∈ Icc (-ℓ) ℓ, ∀ y, |y| ≤ 1 / 6 →
      f (leftCoord g h x, y) =
        (leftCoord g h x + partTime 1 τ * (rightCoord h g x - leftCoord g h x),
          y + (partTime 2 τ - partTime 0 τ) / 2) ∧
      f (rightCoord g h x, y) =
        (rightCoord g h x + partTime 1 τ * (leftCoord h g x - rightCoord g h x), y)) :
    MovesHandles (exchangePlaces (g + h) 0 g h τ) f := by
  refine ⟨hb, ho, fun i p hp => ?_⟩
  have hn : (g : ℝ) + h + 1 ≠ 0 := by positivity
  have hc : ((g + h : ℕ) : ℝ) = g + h := Nat.cast_add g h
  have hp0 : |((g + h : ℕ) + 1) / 2 * (p.1 + 1) - ((i : ℕ) + 1)| ≤ 5 / 12 := hp.1
  rw [hc, abs_le] at hp0
  refine Fin.addCases (fun i hp0 => ?_) (fun i hp0 => ?_) i hp0
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [Fin.val_castAdd] at hp0
    obtain ⟨x, hx, e, e'⟩ := exists_coord hg h (X := ((g : ℝ) + h + 1) / 2 * (p.1 + 1))
      ⟨by linarith, by linarith⟩
    have ep : leftCoord g h x = p.1 := by
      rw [e]
      field_simp
      ring
    have := (hf x hx p.2 hp.2).1
    rw [ep] at this
    refine this.trans (Prod.ext ?_ ?_)
    · simp [exchangePlaces, exchangeAt, footShift, e', hc]
      field_simp
      ring
    · simp [exchangePlaces, exchangeAt, footShift]
      ring
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [Fin.val_natAdd, Nat.cast_add] at hp0
    obtain ⟨x, hx, e, e'⟩ := exists_coord hh g (X := ((g : ℝ) + h + 1) / 2 * (p.1 + 1) - g)
      ⟨by linarith, by linarith⟩
    have ep : rightCoord g h x = p.1 := by
      rw [e', add_comm (h : ℝ)]
      field_simp
      ring
    have := (hf x hx p.2 hp.2).2
    rw [ep] at this
    refine this.trans (Prod.ext ?_ ?_)
    · simp [exchangePlaces, exchangeAt, footShift, e, hc]
      field_simp
      ring
    · simp [exchangePlaces, exchangeAt, footShift]

/-- A family of planar exchanges slides the handles at its ends. -/
theorem slidesAlong_exchange {ℓ : ℝ} (hg : IsWide g ℓ) (hh : IsWide h ℓ) (Φ : C(I × ℝ × ℝ, ℝ × ℝ))
    (hb : ∀ τ, Bijective fun p => Φ (τ, p)) (h0 : ∀ p, Φ (0, p) = p)
    (ho : ∀ τ p, 1 ≤ max |p.1| |p.2| → Φ (τ, p) = p)
    (hf : ∀ τ, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y, |y| ≤ 1 / 6 →
      Φ (τ, leftCoord g h x, y) =
        (leftCoord g h x + partTime 1 τ * (rightCoord h g x - leftCoord g h x),
          y + (partTime 2 τ - partTime 0 τ) / 2) ∧
      Φ (τ, rightCoord g h x, y) =
        (rightCoord g h x + partTime 1 τ * (leftCoord h g x - rightCoord g h x), y)) :
    ∃ φ : standardSurface (g + h) ≃ₜ standardSurface (g + h),
      SlidesAlong (exchangePlaces (g + h) 0 g h) φ ∧
        ∀ q : standardSurface (g + h), (φ q : Space) = onSurface (fun p => Φ (1, p)) q := by
  have hm := fun τ => movesHandles_exchange hg hh (hb τ) (ho τ) (hf τ)
  have h1 := hm 1
  rw [exchangePlaces_one (by omega)] at h1
  obtain ⟨φ, -, hφ⟩ := exists_surfaceHomeomorph ⟨fun p => Φ (1, p), by fun_prop⟩ h1
  exact ⟨φ, ⟨Φ, hm, h0, hφ⟩, hφ⟩

/-- **Two cobordisms side by side pass each other**: there is a homeomorphism of `M ⊗ N` with
`N ⊗ M` which slides the handles of `M` in front of those of `N` at the top and at the bottom. -/
theorem exists_homeomorph_slide {M : Cobordism g f} {N : Cobordism h k}
    {P : Cobordism (g + h) (f + k)} {Q : Cobordism (h + g) (k + f)}
    (hP : Cobordism.IsTensor M N P) (hQ : Cobordism.IsTensor N M Q) :
    ∃ (φ : standardSurface (g + h) ≃ₜ standardSurface (g + h))
      (ψ : standardSurface (f + k) ≃ₜ standardSurface (f + k)) (F : P.carrier ≃ₜ Q.carrier),
      SlidesAlong (exchangePlaces (g + h) 0 g h) φ ∧
      SlidesAlong (exchangePlaces (f + k) 0 f k) ψ ∧ (∀ p, F (P.side p) = Q.side p) ∧
      (∀ (x : standardSurface (g + h)) (y : standardSurface (h + g)),
        (y : Space) = φ x → F (P.top x) = Q.top y) ∧
      ∀ (x : standardSurface (f + k)) (y : standardSurface (k + f)),
        (y : Space) = ψ x → F (P.bottom x) = Q.bottom y := by
  let n : ℝ := g + f + h + k + 2
  have hn : 2 ≤ n := by
    have : (0 : ℝ) ≤ g + f + h + k := by positivity
    linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 1 - 1 / n := ⟨_, rfl⟩
  have h0 : 0 < ℓ := by
    rw [hℓ, sub_pos, div_lt_one (by linarith)]
    linarith
  have h1 : ℓ < 1 := by
    rw [hℓ, sub_lt_self_iff]
    positivity
  have hw : ∀ m : ℕ, (m : ℝ) + 1 ≤ n → IsWide m ℓ := fun m hm => by
    rw [IsWide, hℓ, sub_sub_cancel, div_mul_eq_mul_div, one_mul]
    exact (div_le_one (by linarith)).2 hm
  have hg : IsWide g ℓ := hw g (by simp only [n]; linarith [(by positivity : (0 : ℝ) ≤ f + h + k)])
  have hf : IsWide f ℓ := hw f (by simp only [n]; linarith [(by positivity : (0 : ℝ) ≤ g + h + k)])
  have hh : IsWide h ℓ := hw h (by simp only [n]; linarith [(by positivity : (0 : ℝ) ≤ g + f + k)])
  have hk : IsWide k ℓ := hw k (by simp only [n]; linarith [(by positivity : (0 : ℝ) ≤ g + f + h)])
  have hz : ∀ z : Icc (-1 : ℝ) 1, |(z : ℝ)| ≤ 1 := fun z => abs_le.2 z.2
  let left (g f h k : ℕ) : C(Icc (-1 : ℝ) 1 × ℝ, ℝ) :=
    ⟨fun p => sideLeftCoord g f h k p.2 p.1, by unfold sideLeftCoord; fun_prop⟩
  let right (g f h k : ℕ) : C(Icc (-1 : ℝ) 1 × ℝ, ℝ) :=
    ⟨fun p => sideRightCoord g f h k p.2 p.1, by unfold sideRightCoord; fun_prop⟩
  have hl : ∀ (g f h k : ℕ) z, StrictMono fun x => left g f h k (z, x) :=
    fun g f h k z => strictMono_sideLeftCoord (hz z)
  have hr : ∀ (g f h k : ℕ) z, StrictMono fun x => right g f h k (z, x) :=
    fun g f h k z => strictMono_sideRightCoord (hz z)
  have hll : ∀ (g f h k : ℕ) z, -1 < left g f h k (z, -ℓ) := fun g f h k z =>
    (sideLeftCoord_neg_one (z : ℝ)).symm.trans_lt (hl g f h k z (neg_lt_neg h1))
  have hrr : ∀ (g f h k : ℕ) z, right g f h k (z, ℓ) < 1 := fun g f h k z =>
    (hr g f h k z h1).trans_eq (sideRightCoord_one (z : ℝ))
  have hlr : ∀ (g f h k : ℕ) z, left g f h k (z, ℓ) < right g f h k (z, -ℓ) := fun g f h k z =>
    (hl g f h k z h1).trans ((sideLeftCoord_one_eq (z : ℝ)).trans_lt
      (hr g f h k z (neg_lt_neg h1)))
  obtain ⟨Φ, hb, hΦ0, ho, hp, he⟩ := exists_planarExchange h0.le h1 (left g f h k) (right h k g f)
    (right g f h k) (left h k g f) (fun z => (hl g f h k z).strictMonoOn _)
    (fun z => (hr h k g f z).strictMonoOn _) (fun z => (hr g f h k z).strictMonoOn _)
    (fun z => (hl h k g f z).strictMonoOn _) (hll g f h k) (hlr g f h k) (hrr g f h k)
    (hll h k g f) (hlr h k g f) (hrr h k g f)
  let t : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let b : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  obtain ⟨φ, hφ, eφ⟩ := slidesAlong_exchange hg hh ⟨fun p => Φ (p.1, t, p.2), by fun_prop⟩
    (fun τ => hb τ t) (hΦ0 t) (fun τ => ho τ t) fun τ x hx y hy => by
      simpa [left, right, t, sideLeftCoord, sideRightCoord] using hp τ t x hx y hy
  obtain ⟨ψ, hψ, eψ⟩ := slidesAlong_exchange hf hk ⟨fun p => Φ (p.1, b, p.2), by fun_prop⟩
    (fun τ => hb τ b) (hΦ0 b) (fun τ => ho τ b) fun τ x hx y hy => by
      simpa [left, right, b, sideLeftCoord, sideRightCoord] using hp τ b x hx y hy
  obtain ⟨F, hs, ht, hbot⟩ := exists_homeomorph_of_exchange (Ψ := ⟨fun p => Φ (1, p), by fun_prop⟩)
    hP hQ h0 h1 hg hf hh hk (hb 1) (ho 1) (fun z x hx y hy => (he z x hx y hy).1)
    fun z x hx y hy => (he z x hx y hy).2
  have hlevel : ∀ (z : Icc (-1 : ℝ) 1) (u v : ℝ),
      levelwise ⟨fun p => Φ (1, p), by fun_prop⟩ !₂[u, v, z] =
        !₂[(Φ (1, z, u, v)).1, (Φ (1, z, u, v)).2, z] := fun z u v => by
    have hz : height !₂[u, v, z] = z := projIcc_val _ z
    show !₂[(Φ (1, height !₂[u, v, z], u, v)).1, (Φ (1, height !₂[u, v, z], u, v)).2, (z : ℝ)] = _
    rw [hz]
  refine ⟨φ, ψ, F, hφ, hψ, hs, fun x y e => ht x y ?_ ?_, fun x y e => hbot x y ?_ ?_⟩ <;>
    rw [e]
  · rw [eφ x]
    exact hlevel t _ _
  · rw [eφ x]
    rfl
  · rw [eψ x]
    exact hlevel b _ _
  · rw [eψ x]
    rfl

/-- A homeomorphism of two cobordisms which is `φ` at the top and `ψ` at the bottom, in terms of
mapping cylinders. -/
theorem comp_mk_eq_of_homeomorph {M N : Cobordism g f} {φ : standardSurface g ≃ₜ standardSurface g}
    {ψ : standardSurface f ≃ₜ standardSurface f} (hφ : FixesRim φ) (hψ : FixesRim ψ)
    (F : M.carrier ≃ₜ N.carrier) (hs : ∀ p, F (M.side p) = N.side p)
    (ht : ∀ x, F (M.top x) = N.top (φ x)) (hb : ∀ x, F (M.bottom x) = N.bottom (ψ x)) :
    CobordismClass.comp (CobordismClass.mk (Cobordism.mappingCylinder φ.symm hφ.symm))
        (CobordismClass.mk M) =
      CobordismClass.comp (CobordismClass.mk N)
        (CobordismClass.mk (Cobordism.mappingCylinder ψ.symm hψ.symm)) := by
  obtain ⟨T, hT⟩ := Cobordism.exists_isComposite N (Cobordism.mappingCylinder ψ.symm hψ.symm)
  rw [CobordismClass.comp_mappingCylinder_mk, CobordismClass.comp_mk hT]
  obtain ⟨i, j, hi, hj, hc, hm, tt, tb, s1, s2⟩ := hT
  have h : Cobordism.IsComposite (M.reparametrise φ.symm hφ.symm) (Cobordism.identity f) T := by
    refine ⟨i.comp ⟨F, F.continuous⟩, j, hi.comp F.isEmbedding, hj, ?_, fun a b => ?_, fun x => ?_,
      fun x => ?_, fun p q h0 h1 h2 => ?_, fun p q h0 h1 h2 => ?_⟩
    · exact (congrArg (· ∪ range j) (F.surjective.range_comp i)).trans hc
    · refine (hm (F a) b).trans ⟨?_, ?_⟩
      · rintro ⟨x, e, rfl⟩
        exact ⟨ψ.symm x, F.injective (e.trans ((congrArg N.bottom (ψ.apply_symm_apply x)).symm.trans
          ((hb _).symm.trans (congrArg F (M.reparametrise_bottom φ.symm hφ.symm _).symm)))),
          (Cobordism.identity f).reparametrise_top ψ.symm hψ.symm x⟩
      · rintro ⟨x, rfl, rfl⟩
        exact ⟨ψ x, (congrArg F (M.reparametrise_bottom φ.symm hφ.symm x)).trans (hb x),
          (((Cobordism.identity f).reparametrise_top ψ.symm hψ.symm _).trans
            (congrArg _ (ψ.symm_apply_apply x))).symm⟩
    · exact (tt x).trans (congrArg i ((congrArg F (M.reparametrise_top φ.symm hφ.symm x)).trans
        ((ht _).trans (congrArg N.top (φ.apply_symm_apply x)))).symm)
    · exact (tb x).trans (congrArg j ((Cobordism.identity f).reparametrise_bottom ψ.symm hψ.symm x))
    · exact (s1 p q h0 h1 h2).trans (congrArg i
        ((congrArg F (M.reparametrise_side φ.symm hφ.symm q)).trans (hs q)).symm)
    · exact (s2 p q h0 h1 h2).trans
        (congrArg j ((Cobordism.identity f).reparametrise_side ψ.symm hψ.symm q))
  exact (CobordismClass.comp_identity _).symm.trans (CobordismClass.comp_mk h)

/-- The same for surfaces of equal genera. -/
theorem comp_eqToHom_of_homeomorph {g' f' : ℕ} (eg : g = g') (ef : f = f') {M : Cobordism g f}
    {N : Cobordism g' f'} {φ : standardSurface g ≃ₜ standardSurface g}
    {ψ : standardSurface f ≃ₜ standardSurface f} (hφ : FixesRim φ) (hψ : FixesRim ψ)
    (F : M.carrier ≃ₜ N.carrier) (hs : ∀ p, F (M.side p) = N.side p)
    (ht : ∀ (x : standardSurface g) (y : standardSurface g'),
      (y : Space) = φ x → F (M.top x) = N.top y)
    (hb : ∀ (x : standardSurface f) (y : standardSurface f'),
      (y : Space) = ψ x → F (M.bottom x) = N.bottom y)
    {m : of f ⟶ of g} {n : of f' ⟶ of g'} {c : of g ⟶ of g} {d : of f ⟶ of f}
    (hm : CobordismClass.mk M = m) (hn : CobordismClass.mk N = n)
    (hc : CobordismClass.mk (Cobordism.mappingCylinder φ.symm hφ.symm) = c)
    (hd : CobordismClass.mk (Cobordism.mappingCylinder ψ.symm hψ.symm) = d) :
    m ≫ c ≫ eqToHom (congrArg of eg) = (d ≫ eqToHom (congrArg of ef)) ≫ n := by
  subst eg ef
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
  subst hm hn hc hd
  exact comp_mk_eq_of_homeomorph hφ hψ F hs (fun x => ht x _ rfl) fun x => hb x _ rfl

/-- **The exchange of handles is natural**: a relative cobordism passes another as a whole. -/
theorem IsHandleExchange.naturality {A B C D : RelativeCobordismCat} (u : A ⟶ C) (v : B ⟶ D)
    {β : A ⊗ B ⟶ B ⊗ A} {γ : C ⊗ D ⟶ D ⊗ C} (hβ : IsHandleExchange A B β)
    (hγ : IsHandleExchange C D γ) : (u ⊗ₘ v) ≫ γ = β ≫ (v ⊗ₘ u) := by
  obtain ⟨M, rfl⟩ := Quot.exists_rep u
  obtain ⟨N, rfl⟩ := Quot.exists_rep v
  obtain ⟨d, hd, rfl⟩ := hβ
  obtain ⟨c, hc, rfl⟩ := hγ
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isTensor N M
  obtain ⟨φ, ψ, F, hφ, hψ, hs, ht, hb⟩ := exists_homeomorph_slide hP hQ
  have hn : ∀ x y : ℕ, 0 + x + y ≤ x + y := fun x y => by omega
  exact comp_eqToHom_of_homeomorph (Nat.add_comm C D) (Nat.add_comm A B) hφ.fixesRim hψ.fixesRim F
    hs ht hb (CobordismClass.tensor_mk hP).symm (CobordismClass.tensor_mk hQ).symm
    (IsExchange.unique (hn C D) ⟨φ, hφ, rfl⟩ hc) (IsExchange.unique (hn A B) ⟨ψ, hψ, rfl⟩ hd)

end FurtherTheory

end
