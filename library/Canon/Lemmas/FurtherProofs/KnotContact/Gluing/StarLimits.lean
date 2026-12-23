/-
Convergence of discs to buildings of framed discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AllPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Star

/-!
# Convergence to buildings of framed discs

Let the necks of targets get longer.  Discs for these targets that converge on compact sets to the
discs of a building converge to it at all points.

## Main results

* `KnotContact.Gluing.IsStar.exists_tendstoStar`: the discs converge to the building.
* `KnotContact.Gluing.IsStar.exists_tendstoStar_of_moved`: the same for discs for one target that
  converge in given coordinates.
* `KnotContact.Gluing.IsStar.exists_tendstoStar_of_tendstoNeck`: the same in suitable coordinates.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc TendstoTarget TendstoStar)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type*} {V : Cylinders ν}
  {N : Phase → Phase} {δ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target} {s : ℕ → ℝ}

/-- The punctures of a lower disc among those of a building. -/
theorem bijective_inr (hp : Function.Injective p) (i : ι) : Function.Bijective
    fun x : Fin (k' i) => (⟨.inr ⟨i, x⟩, rfl⟩ : {j : StarIndex p k' // source p k' j = p i}) := by
  refine ⟨fun x y h => ?_, ?_⟩
  · exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg Subtype.val h))).2
  · rintro ⟨j | ⟨i', x⟩, h⟩
    · exact (j.2 ⟨i, h.symm⟩).elim
    · obtain rfl := hp h
      exact ⟨x, rfl⟩

/-- The lower discs of a building have their ends among those of the building. -/
theorem IsStar.isEndDisc_lowerMap (h : IsStar 𝒯 L R V N δ D E p c e e' T) {T' : Fin k → Target}
    (hT' : ∀ i, T' (p i) = (E i).target) : ∀ i ∈ range p, T' i ∈ 𝒯 ∧
      IsEndDisc (T' i) L R V (fun j : {j : StarIndex p k' // source p k' j = i} => starPoint p E j)
        (e i) (fun j => starEnds p e e' j) (lowerMap p E i) := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨h3, h4⟩ := h.isEndDisc_lower i
  rw [hT', show lowerMap p E (p i) = (E i).map from h.injective.extend_apply _ _ i]
  refine ⟨h3, ?_⟩
  have h5 := h4.comp_equiv (Equiv.ofBijective _ (bijective_inr h.injective i)).symm
  have h6 : ∀ j : {j : StarIndex p k' // source p k' j = p i},
      j = (⟨.inr ⟨i, (Equiv.ofBijective _ (bijective_inr h.injective i)).symm j⟩, rfl⟩ :
        {j : StarIndex p k' // source p k' j = p i}) := fun j =>
    ((Equiv.ofBijective _ (bijective_inr h.injective i)).apply_symm_apply j).symm
  convert h5 using 2 with j j
  · exact congrArg (fun j => starPoint p E j.1) (h6 j)
  · exact congrArg (fun j => starEnds p e e' j.1) (h6 j)

/-- **Convergence to buildings of framed discs.**  Discs for targets with longer and longer necks
that converge on compact sets to the discs of a building, and have its ends, converge to it at all
points. -/
theorem IsStar.exists_tendstoStar [Finite ι] (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hV : IsSetting 𝒯 L R V) (hs : Tendsto s atTop atTop) {a : ℕ → StarIndex p k' → ℝ}
    {u : ℕ → ℂ → Phase} (hu : ∀ m, IsEndDisc (T (s m)) L R V (a m) c (starEnds p e e') (u m))
    (ha : ∀ m x y, (source p k' x < source p k' y ∨
      source p k' x = source p k' y ∧ starPoint p E x < starPoint p E y) → a m x < a m y)
    (hconv : TendstoLocallyUniformlyOn u D.map atTop {z | 0 < z.im}) {q t : ℕ → ι → ℝ}
    (ht0 : ∀ m i, 0 < t m i) (ht : ∀ i, Tendsto (fun m => t m i) atTop (𝓝 0))
    (hq : ∀ i, Tendsto (fun m => q m i) atTop (𝓝 (D.point (p i))))
    (hconv' : ∀ i, TendstoLocallyUniformlyOn
      (fun m z => scaleFibre (Real.exp (s m)) (u m (q m i + t m i * z))) (E i).map atTop
      {z | 0 < z.im}) :
    ∃ q' t' r : ℕ → Fin k → ℝ, (∀ m i, q' m (p i) = q m i) ∧ (∀ m i, t' m (p i) = t m i) ∧
      TendstoStar (source p k') (range p) a u D.point D.map (starPoint p E) (lowerMap p E) q' t'
        (fun m _ => Real.exp (s m)) r := by
  obtain ⟨b, -, -, hb⟩ := h.isAbove
  have hp := h.injective
  have hlow : ∀ i, lowerMap p E (p i) = (E i).map := fun i => hp.extend_apply _ _ i
  set q₁ : ℕ → Fin k → ℝ := fun m => Function.extend p (q m) 0 with hq₁
  set t₁ : ℕ → Fin k → ℝ := fun m => Function.extend p (t m) 0 with ht₁
  set T' : Fin k → Target := Function.extend p (fun i => (E i).target) fun _ => D.target with hT'
  have hq₂ : ∀ m i, q₁ m (p i) = q m i := fun m i => hp.extend_apply _ _ i
  have ht₂ : ∀ m i, t₁ m (p i) = t m i := fun m i => hp.extend_apply _ _ i
  have hT₂ : ∀ i, T' (p i) = (E i).target := fun i => hp.extend_apply _ _ i
  have hmono := h.isSpread.2
  have h1 := h.isEndDisc_lowerMap hT₂
  have h2 : ∀ i ∈ range p, TendstoTarget (fun m => (T (s m)).scale (Real.exp (s m))⁻¹) (T' i) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨b', -, -, hb'⟩ := h.isBelow i
    simpa only [hT₂, Real.exp_neg] using hb'.tendstoTarget hs
  have h3 : ∀ i ∉ range p, ∃! j, source p k' j = i := by
    refine fun i hi => ⟨.inl ⟨i, hi⟩, rfl, ?_⟩
    rintro (j | ⟨i', x⟩) h3
    · exact congrArg Sum.inl (Subtype.ext h3)
    · exact (hi ⟨i', h3⟩).elim
  have h4 : ∀ j, source p k' j ∉ range p → starEnds p e e' j = e (source p k' j) := by
    rintro (j | ⟨i, x⟩) h3
    · rfl
    · exact (h3 ⟨i, rfl⟩).elim
  obtain ⟨q', r, h5, h6⟩ := hV.exists_tendstoStar (b' := starPoint p E) (q := q₁) (t := t₁)
    (s := fun m _ => Real.exp (s m)) (fun m => ⟨h.mem _, hu m⟩) h.isEndDisc
    (hb.tendstoTarget hs) h1 h2 h3 h4
    (fun m x y h5 => ha m x y (h5.imp_left hmono.lt_iff_lt.1)) hconv
    (by rintro m _ ⟨i, rfl⟩; exact ⟨(ht₂ m i).symm ▸ ht0 m i, Real.exp_pos _⟩)
    (by rintro _ ⟨i, rfl⟩; simpa only [hq₂] using hq i)
    (by rintro _ ⟨i, rfl⟩; simpa only [ht₂] using ht i)
    (by rintro _ ⟨i, rfl⟩; simpa only [hq₂, ht₂, hlow] using hconv' i)
  exact ⟨q', t₁, r, fun m i => (h5 _ ⟨i, rfl⟩ m).trans (hq₂ m i), ht₂, h6⟩

/-- Discs for one target that converge on compact sets to the discs of a building, in given
coordinates, converge to it at all points. -/
theorem IsStar.exists_tendstoStar_of_moved [Finite ι] (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hV : IsSetting 𝒯 L R V) {S₀ S₁ : Subgroup ℝˣ} {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {v : ℕ → HalfMap} {y : ℕ → Fin K → ℝ} {w : ℕ → ℂ → Phase} (hy : ∀ m, StrictMono (y m))
    (hw : ∀ m, IsEndDisc T₀ L R V (y m) c e₀ (w m)) (hvw : ∀ m, ∀ z : UpperHalfPlane, v m z = w m z)
    {a b c' : ℕ → ℝ} {a' b' : ℕ → ι → ℝ} (hs : Tendsto s atTop atTop)
    (h0 : S₀ = ⊥ → ∀ m, c' m = 0) (h1 : S₁ = ⊥ → ∀ m, c' m + s m = 0)
    (hD : TendstoLocallyUniformlyOn (fun m => (v m).moved (a m) (b m) (c' m)) D.map atTop
      {z | 0 < z.im})
    (hE : ∀ i, Tendsto (fun m => a' m i) atTop atBot ∧
      Tendsto (fun m => b' m i) atTop (𝓝 (D.point (p i))) ∧
        TendstoLocallyUniformlyOn (fun m => (v m).moved (a m + a' m i)
          (Real.exp (a m) * b' m i + b m) (c' m + s m)) (E i).map atTop {z | 0 < z.im}) :
    (∀ m, IsEndDisc (T (s m)) L R V (fun i => (y m i - b m) / Real.exp (a m)) c e₀
      fun z => scaleFibre (Real.exp (c' m)) (w m (b m + Real.exp (a m) * z))) ∧
    ∃ q t r : ℕ → Fin k → ℝ, (∀ m i, q m (p i) = b' m i ∧ t m (p i) = Real.exp (a' m i)) ∧
      TendstoStar (source p k') (range p) (fun m x => (y m (j.symm x) - b m) / Real.exp (a m))
        (fun m z => scaleFibre (Real.exp (c' m)) (w m (b m + Real.exp (a m) * z))) D.point D.map
        (starPoint p E) (lowerMap p E) q t (fun m _ => Real.exp (s m)) r := by
  have hmoved : ∀ m (α β γ : ℝ) (z : ℂ), 0 < z.im →
      (v m).moved α β γ z = scaleFibre (Real.exp γ) (w m (β + Real.exp α * z)) :=
    fun m α β γ z hz => moved_eq (hvw m) α β γ hz
  have hdisc : ∀ m, IsEndDisc (T (s m)) L R V (fun i => (y m i - b m) / Real.exp (a m)) c e₀
      fun z => scaleFibre (Real.exp (c' m)) (w m (b m + Real.exp (a m) * z)) := fun m => by
    refine Target.IsSame.isEndDisc ?_
      ((hw m).comp_affine hV hT₀ (Real.exp_pos (a m)) (b m) (Real.exp_pos (c' m)))
    rw [← Real.exp_neg]
    exact (hT (s m) (c' m) (fun h => h0 h m) fun h => h1 h m).symm
  have hord : ∀ m x x', (source p k' x < source p k' x' ∨
      source p k' x = source p k' x' ∧ starPoint p E x < starPoint p E x') →
        (y m (j.symm x) - b m) / Real.exp (a m) < (y m (j.symm x') - b m) / Real.exp (a m) := by
    intro m x x' hx
    refine div_lt_div_of_pos_right (sub_lt_sub_right (hy m ?_) _) (Real.exp_pos _)
    rcases lt_trichotomy (j.symm x) (j.symm x') with h2 | h2 | h2
    · exact h2
    · obtain rfl := j.symm.injective h2
      exact (hx.elim (lt_irrefl _) fun h3 => lt_irrefl _ h3.2).elim
    · have h3 := hj _ _ h2
      rw [j.apply_symm_apply, j.apply_symm_apply] at h3
      rcases hx with hx | hx <;> rcases h3 with h3 | h3
      · exact (hx.asymm h3).elim
      · exact (hx.ne' h3.1).elim
      · exact (h3.ne' hx.1).elim
      · exact (hx.2.asymm h3.2).elim
  have hends : ∀ m, IsEndDisc (T (s m)) L R V
      (fun x => (y m (j.symm x) - b m) / Real.exp (a m)) c (starEnds p e e')
      fun z => scaleFibre (Real.exp (c' m)) (w m (b m + Real.exp (a m) * z)) := fun m => by
    have h2 := (hdisc m).comp_equiv j.symm
    simp only [he, j.apply_symm_apply] at h2
    exact h2
  have htop : TendstoLocallyUniformlyOn
      (fun m z => scaleFibre (Real.exp (c' m)) (w m (b m + Real.exp (a m) * z))) D.map atTop
      {z | 0 < z.im} := hD.congr fun m z hz => hmoved m _ _ _ z hz
  have hlow : ∀ i, TendstoLocallyUniformlyOn (fun m z => scaleFibre (Real.exp (s m))
      (scaleFibre (Real.exp (c' m)) (w m (b m + Real.exp (a m) *
        ((b' m i : ℝ) + (Real.exp (a' m i) : ℝ) * z : ℂ))))) (E i).map atTop {z | 0 < z.im} :=
    fun i => (hE i).2.2.congr fun m z hz => by
      rw [hmoved m _ _ _ z hz, scaleFibre_scaleFibre, ← Real.exp_add, add_comm (s m)]
      congr 2
      push_cast
      rw [Complex.exp_add]
      ring
  obtain ⟨q, t, r, h2, h3, h4⟩ := h.exists_tendstoStar hV hs hends hord htop
    (t := fun m i => Real.exp (a' m i)) (fun m i => Real.exp_pos _)
    (fun i => Real.tendsto_exp_atBot.comp (hE i).1) (fun i => (hE i).2.1) hlow
  exact ⟨hdisc, q, t, r, fun m i => ⟨h2 m i, h3 m i⟩, h4⟩

/-- **Discs near buildings of framed discs** converge to them at all points, in suitable
coordinates. -/
theorem IsStar.exists_tendstoStar_of_tendstoNeck [Finite ι]
    (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V) {S₀ S₁ : Subgroup ℝˣ}
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {v : ℕ → HalfMap} {y : ℕ → Fin K → ℝ} {w : ℕ → ℂ → Phase} (hy : ∀ m, StrictMono (y m))
    (hw : ∀ m, IsEndDisc T₀ L R V (y m) c e₀ (w m)) (hvw : ∀ m, ∀ z : UpperHalfPlane, v m z = w m z)
    (hv : TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map) v) :
    ∃ (s a b r₀ : ℕ → ℝ) (q t r : ℕ → Fin k → ℝ), Tendsto s atTop atTop ∧
      (∀ m, 0 < a m ∧ 0 < r₀ m) ∧
      (∀ m, IsEndDisc (T (s m)) L R V (fun i => (y m i - b m) / a m) c e₀
        fun z => scaleFibre (r₀ m) (w m (b m + a m * z))) ∧
      TendstoStar (source p k') (range p) (fun m x => (y m (j.symm x) - b m) / a m)
        (fun m z => scaleFibre (r₀ m) (w m (b m + a m * z))) D.point D.map (starPoint p E)
        (lowerMap p E) q t (fun m _ => Real.exp (s m)) r := by
  obtain ⟨s, a, b, c', a', b', hs, h0, h1, hD, hE⟩ := hv
  obtain ⟨h2, q, t, r, -, h3⟩ :=
    h.exists_tendstoStar_of_moved hV hT₀ hT j he hj hy hw hvw hs h0 h1 hD hE
  exact ⟨s, fun m => Real.exp (a m), b, fun m => Real.exp (c' m), q, t, r, hs,
    fun m => ⟨Real.exp_pos _, Real.exp_pos _⟩, h2, h3⟩

end KnotContact.Gluing

end
