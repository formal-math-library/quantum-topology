/-
The square of a differential that counts discs with signs and keeps their domains.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedPairs
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass

/-!
# The square of a twisted differential

In a complex with totally twisted coefficients a generator comes with a level and a function on the
surface, and a disc of index one lowers the level by its multiplicity at the basepoint and adds its
domain less this multiple of the surface.  The square of such a differential adds up the signs of
the broken pairs with one domain, so it is zero when these signs cancel.

## Main definitions

* `FurtherNotions.PlusHomology.shift w φ`: what a class adds to the level and the function.
* `FurtherNotions.PlusHomology.HasBalancedDiscs α β o J w G`: the discs from the generators in `G` are
  finitely many and not negative at `w`, and the signs of the broken pairs with one domain cancel.

## Main results

* `FurtherNotions.PlusHomology.add_shift_eq_iff`: the change of level and function by a class.
* `FurtherNotions.PlusHomology.HasBalancedDiscs.apply_apply_eq_zero`: the square of the differential.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer
open FloerAnalysis FloerAnalysis.Degeneration FarFloer.Signs.Degeneration

noncomputable section

namespace FurtherNotions.PlusHomology

section Algebra

open Finsupp

/-- A finitely supported function is the sum of its values. -/
theorem finsum_single_apply {B : Type*} (v : B →₀ ℤ) : ∑ᶠ b, single b (v b) = v := by
  rw [finsum_eq_sum_of_support_subset _ (s := v.support) fun b hb => ?_]
  · exact v.sum_single
  · exact Finset.mem_coe.2 (mem_support_iff.2 fun h => hb (by
      show single b (v b) = 0
      rw [h, single_zero]))

/-- A finite sum of multiples of basis elements, sorted by the basis elements. -/
theorem finsum_single_fibres {T Q : Type*} [Finite T] (κ : T → Q) (s : T → ℤ) :
    ∑ᶠ q, single q (∑ᶠ t : {t // κ t = q}, s t) = ∑ᶠ t, single (κ t) (s t) := by
  classical
  have := Fintype.ofFinite T
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image κ) fun q hq => ?_,
    finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (g := κ)
      (t := Finset.univ.image κ) fun t _ => Finset.mem_image_of_mem κ (Finset.mem_univ t)]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_subtype (Finset.univ.filter fun t => κ t = q)
      (p := fun t => κ t = q) (by simp) s, ← singleAddHom_apply, map_sum]
    exact Finset.sum_congr rfl fun t ht => by
      rw [(Finset.mem_filter.1 ht).2, singleAddHom_apply]
  · by_contra h
    refine hq ?_
    have : IsEmpty {t // κ t = q} := ⟨fun t => h (by
      rw [Finset.coe_image, Finset.coe_univ, image_univ]
      exact ⟨t, t.2⟩)⟩
    exact (congrArg (single q) (finsum_of_isEmpty _)).trans (single_zero q)

variable {I A : Type*}

/-- A finite sum of multiples of basis elements, sorted by the two entries of these elements. -/
theorem finsum_single_sigma {T : I → Type*} [Finite (Σ i, T i)] (κ : ∀ i, T i → A)
    (s : ∀ i, T i → ℤ) :
    ∑ᶠ q : I × A, single q (∑ᶠ t : {t : T q.1 // κ q.1 t = q.2}, s q.1 t) =
      ∑ᶠ t : Σ i, T i, single (t.1, κ t.1 t.2) (s t.1 t.2) := by
  rw [← finsum_single_fibres (fun t : Σ i, T i => (t.1, κ t.1 t.2)) fun t => s t.1 t.2]
  refine finsum_congr fun ⟨i, a⟩ => congrArg (single (i, a)) ?_
  refine finsum_eq_of_bijective (fun t => ⟨⟨i, t.1⟩, Prod.ext rfl t.2⟩) ⟨fun t u h => ?_, ?_⟩
    fun _ => rfl
  · exact Subtype.ext (eq_of_heq (Sigma.mk.inj (Subtype.mk.inj h)).2)
  · rintro ⟨⟨j, t⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨t, rfl⟩, rfl⟩

variable [AddCommGroup A] {Disc : I → I → Type*} {G : Set I} {δ : Module.End ℤ (I × A →₀ ℤ)}
  {s : ∀ x y, Disc x y → ℤ} {e : ∀ x y, Disc x y → A}

/-- **The square of a differential that translates**: where each disc `t` carries the pair of its
first end and `a` to that of its second end and `a + e t`, with the sign `s t`, the square is zero
as soon as the signs of the broken pairs with one translation cancel. -/
theorem apply_apply_eq_zero (hfin : ∀ x ∈ G, Finite (Σ y, Disc x y))
    (hG : ∀ x ∈ G, ∀ y, Disc x y → y ∈ G)
    (hδ : ∀ x ∈ G, ∀ a, δ (single (x, a) 1) =
      ∑ᶠ u : I × A, single u (∑ᶠ t : {t : Disc x u.1 // a + e x u.1 t = u.2}, s x u.1 t))
    (hs : ∀ x ∈ G, ∀ z a b, ∑ᶠ t : {t : Σ y, Disc x y × Disc y z //
      a + (e x t.1 t.2.1 + e t.1 z t.2.2) = b}, s x t.1.1 t.1.2.1 * s t.1.1 z t.1.2.2 = 0)
    {x : I} (hx : x ∈ G) (a : A) : δ (δ (single (x, a) 1)) = 0 := by
  classical
  have := hfin x hx
  have := Fintype.ofFinite (Σ y, Disc x y)
  have hy : ∀ t : Σ y, Disc x y, t.1 ∈ G := fun t => hG x hx t.1 t.2
  have := fun t : Σ y, Disc x y => hfin t.1 (hy t)
  have := fun t : Σ y, Disc x y => Fintype.ofFinite (Σ z, Disc t.1 z)
  let f : (Σ t : Σ y, Disc x y, Σ z, Disc t.1 z) ≃ Σ z, Σ y, Disc x y × Disc y z :=
    ⟨fun t => ⟨t.2.1, t.1.1, t.1.2, t.2.2⟩, fun t => ⟨⟨t.2.1, t.2.2.1⟩, t.1, t.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have := Finite.of_equiv _ f
  have h1 : δ (δ (single (x, a) 1)) = ∑ᶠ t : Σ t : Σ y, Disc x y, Σ z, Disc t.1 z,
      single (t.2.1, a + (e x t.1.1 t.1.2 + e t.1.1 t.2.1 t.2.2))
        (s x t.1.1 t.1.2 * s t.1.1 t.2.1 t.2.2) := by
    rw [hδ x hx a, finsum_single_sigma (fun y (t : Disc x y) => a + e x y t) fun y t => s x y t,
      finsum_eq_sum_of_fintype, map_sum, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_one (s x t.1 t.2), ← smul_eq_mul, ← smul_single, map_smul, hδ t.1 (hy t),
      finsum_single_sigma (fun z (u : Disc t.1 z) => a + e x t.1 t.2 + e t.1 z u)
        fun z u => s t.1 z u, finsum_eq_sum_of_fintype, Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => by
      rw [smul_single, smul_eq_mul, add_assoc]
  rw [h1]
  refine (finsum_eq_of_bijective f f.bijective fun _ => rfl).trans
    ((finsum_single_sigma (fun z (t : Σ y, Disc x y × Disc y z) =>
      a + (e x t.1 t.2.1 + e t.1 z t.2.2)) fun z t =>
        s x t.1 t.2.1 * s t.1 z t.2.2).symm.trans ?_)
  exact finsum_eq_zero_of_forall_eq_zero fun q => by rw [hs x hx, single_zero]

end Algebra

section Discs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {w : S}

/-- What a class adds to a level and a function on the surface: the level drops by the multiplicity
at `w`, and off the curves the function grows by the domain less this multiplicity. -/
def shift (w : S) {x y : Gen α β} (φ : Cls α β x y) : ℤ × (S → ℤ) :=
  (-(exists_isDomain φ).choose w, (offCurves (range ∘ α) (range ∘ β)).indicator fun p =>
    (exists_isDomain φ).choose p - (exists_isDomain φ).choose w)

/-- What a class adds, by any of its domains. -/
theorem eq_shift_iff (hw : w ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β}
    {φ : Cls α β x y} {f : S → ℤ} (hf : IsDomain (range ∘ α) (range ∘ β) φ f)
    {t : ℤ × (S → ℤ)} :
    t = shift w φ ↔ t.1 = -f w ∧ (∀ p ∈ offCurves (range ∘ α) (range ∘ β), t.2 p = f p - f w) ∧
      ∀ p ∉ offCurves (range ∘ α) (range ∘ β), t.2 p = 0 := by
  set g := (exists_isDomain φ).choose with hg
  have h : EqOn g f (offCurves (range ∘ α) (range ∘ β)) :=
    (exists_isDomain φ).choose_spec.eqOn hf
  have h1 : (shift w φ).1 = -f w := congrArg Neg.neg (h hw)
  have h2 : ∀ p ∈ offCurves (range ∘ α) (range ∘ β), (shift w φ).2 p = f p - f w := fun p hp =>
    (indicator_of_mem hp fun p => g p - g w).trans (congrArg₂ (· - ·) (h hp) (h hw))
  have h3 : ∀ p ∉ offCurves (range ∘ α) (range ∘ β), (shift w φ).2 p = 0 := fun p hp =>
    indicator_of_notMem hp fun p => g p - g w
  refine ⟨fun ht => ht ▸ ⟨h1, h2, h3⟩, fun ht => Prod.ext (ht.1.trans h1.symm) (funext fun p => ?_)⟩
  by_cases hp : p ∈ offCurves (range ∘ α) (range ∘ β)
  · exact (ht.2.1 p hp).trans (h2 p hp).symm
  · exact (ht.2.2 p hp).trans (h3 p hp).symm

/-- Two classes add the same exactly when they have one domain. -/
theorem shift_eq_shift_iff (hw : w ∈ offCurves (range ∘ α) (range ∘ β)) {x y x' y' : Gen α β}
    {φ : Cls α β x y} {ψ : Cls α β x' y'} {f : S → ℤ}
    (hf : IsDomain (range ∘ α) (range ∘ β) ψ f) :
    shift w φ = shift w ψ ↔ IsDomain (range ∘ α) (range ∘ β) φ f := by
  obtain ⟨g, hg⟩ := exists_isDomain φ
  obtain ⟨h1, h2, h3⟩ := (eq_shift_iff hw hg).1 rfl
  rw [eq_shift_iff hw hf, h1, neg_inj]
  refine ⟨fun ⟨h, h', _⟩ p hp n => (hg p hp n).trans (Eq.congr_right ?_), fun h => ?_⟩
  · rw [← sub_left_inj (a := g w), ← h2 p hp, h' p hp, h]
  · have hgf := hg.eqOn h
    exact ⟨hgf hw, fun p hp => by rw [h2 p hp, hgf hp, hgf hw], h3⟩

/-- The class of a broken pair adds what its two discs add. -/
theorem shift_juxtapose (hw : w ∈ offCurves (range ∘ α) (range ∘ β)) {x y z : Gen α β}
    (φ : Cls α β x y) (ψ : Cls α β y z) :
    shift w φ + shift w ψ = shift w (juxtapose φ ψ) := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  have hfg := isDomain_juxtapose x.2 y.2 z.2 hf hg
  obtain ⟨h1, h2, h3⟩ := (eq_shift_iff hw hf).1 rfl
  obtain ⟨h1', h2', h3'⟩ := (eq_shift_iff hw hg).1 rfl
  refine (eq_shift_iff hw hfg).2 ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [Prod.fst_add, h1, h1', Pi.add_apply, neg_add]
  · rw [Prod.snd_add, Pi.add_apply, h2 p hp, h2' p hp, Pi.add_apply, Pi.add_apply,
      add_sub_add_comm]
  · rw [Prod.snd_add, Pi.add_apply, h3 p hp, h3' p hp, add_zero]

/-- The class of a point adds nothing. -/
theorem shift_refl (hw : w ∈ offCurves (range ∘ α) (range ∘ β)) (x : Gen α β) :
    shift w ((WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) : Cls α β x x) =
      0 := by
  have h := shift_juxtapose hw ((WhitneyPath.classEquiv x.2 x.2).symm
    (Path.Homotopic.Quotient.refl _) : Cls α β x x) ((WhitneyPath.classEquiv x.2 x.2).symm
    (Path.Homotopic.Quotient.refl _) : Cls α β x x)
  rw [(juxtapose_refl x.2 x.2 _).1] at h
  exact add_eq_left.1 h

/-- A class has one back that adds the negative. -/
theorem exists_shift_eq_neg (ha : CurveFamily.IsCurveFamily α) (hb : CurveFamily.IsCurveFamily β)
    (hab : CurveFamily.Crosses α β) (hw : w ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β}
    (φ : Cls α β x y) : ∃ ψ : Cls α β y x, shift w ψ = -shift w φ := by
  obtain ⟨ψ, h, -⟩ := exists_inverse_class ha hb hab x.2 y.2 φ
  exact ⟨ψ, eq_neg_of_add_eq_zero_right ((shift_juxtapose hw φ ψ).trans
    ((congrArg (shift w) h).trans (shift_refl hw x)))⟩

/-- A class leads from one level and function to another exactly when its multiplicity at `w` is
the drop of the level and its domain the change of the function plus this drop. -/
theorem add_shift_eq_iff (hw : w ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β}
    {φ : Cls α β x y} {t u : ℤ × (S → ℤ)} :
    t + shift w φ = u ↔ IsClassMultiplicity (range ∘ α) (range ∘ β) w φ (t.1 - u.1) ∧
      (∀ p ∈ offCurves (range ∘ α) (range ∘ β), ∀ n,
        IsClassMultiplicity (range ∘ α) (range ∘ β) p φ n ↔ n = u.2 p - t.2 p + (t.1 - u.1)) ∧
      ∀ p ∉ offCurves (range ∘ α) (range ∘ β), u.2 p = t.2 p := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  rw [← eq_sub_iff_add_eq', eq_comm, eq_shift_iff hw hf, hf w hw, Prod.fst_sub, Prod.snd_sub]
  simp only [Pi.sub_apply, sub_eq_zero]
  rw [← neg_sub t.1 u.1, neg_inj]
  refine and_congr_right fun h => and_congr_left' (forall₂_congr fun p hp => ?_)
  rw [h]
  refine ⟨fun h' n => (hf p hp n).trans (Eq.congr_right ?_), fun h' => ?_⟩
  · rw [h', sub_add_cancel]
  · rw [(h' (f p)).1 ((hf p hp _).2 rfl), add_sub_cancel_right]

variable (α β)
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β)))
  (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- The discs of index one from the generators in `G` are *balanced*: finitely many, to generators
in `G`, with no negative multiplicity at `w`, and the signs of the broken pairs with one domain
cancel. -/
structure HasBalancedDiscs (w : S) (G : Set (Gen α β)) : Prop where
  /-- The basepoint lies off the curves. -/
  notMem : w ∈ offCurves (range ∘ α) (range ∘ β)
  /-- A disc from `G` leads to `G`. -/
  mem : ∀ x ∈ G, ∀ y, Disc α β J x y → y ∈ G
  /-- Each generator in `G` has finitely many discs. -/
  finite : ∀ x ∈ G, Finite (Σ y, Disc α β J x y)
  /-- No multiplicity at the basepoint is negative. -/
  nonneg : ∀ x ∈ G, ∀ y (t : Disc α β J x y) n,
    IsClassMultiplicity (range ∘ α) (range ∘ β) w t.1.1 n → 0 ≤ n
  /-- The signs of the broken pairs with one domain cancel. -/
  cancel : ∀ x ∈ G, ∀ z f,
    ∑ᶠ t : {t : Composable α β J x z // IsDomain (range ∘ α) (range ∘ β) (glue t) f},
      discSign o J t.1.2.1 * discSign o J t.1.2.2 = 0

variable {α β o J} {G : Set (Gen α β)}

/-- A signed count over the classes of index one with a property is the sum of the signs of the
discs with it. -/
theorem signedCount_eq_finsum_disc {x y : Gen α β} [hfin : Finite (Disc α β J x y)]
    {P R : Cls α β x y → Prop}
    (hP : ∀ φ, P φ ↔ IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧ R φ) :
    o.signedCount J x y P = ∑ᶠ r : {r : Disc α β J x y // R r.1.1}, discSign o J r.1 := by
  let f : (Σ φ : {φ // P φ}, ↥(Orbits α β J φ.1)) ≃ {r : Disc α β J x y // R r.1.1} :=
    ⟨fun t => ⟨⟨⟨t.1.1, ((hP _).1 t.1.2).1⟩, t.2⟩, ((hP _).1 t.1.2).2⟩,
      fun r => ⟨⟨r.1.1.1, (hP _).2 ⟨r.1.1.2, r.2⟩⟩, r.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [FarFloer.Signs.signedCount_eq_finsum o (Finite.of_equiv _ f.symm)]
  exact finsum_eq_of_bijective f f.bijective fun _ => rfl

/-- **The square of a twisted differential**: for balanced discs it is zero. -/
theorem HasBalancedDiscs.apply_apply_eq_zero (h : HasBalancedDiscs α β o J w G)
    {δ : Module.End ℤ (Gen α β × ℤ × (S → ℤ) →₀ ℤ)}
    (hδ : ∀ x ∈ G, ∀ t, δ (.single (x, t) 1) = ∑ᶠ u : Gen α β × ℤ × (S → ℤ), .single u
      (∑ᶠ r : {r : Disc α β J x u.1 // t + shift w r.1.1 = u.2}, discSign o J r.1))
    {v : Gen α β × ℤ × (S → ℤ) →₀ ℤ} (hv : v ∈ Finsupp.supported ℤ ℤ {t | t.1 ∈ G}) :
    δ (δ v) = 0 := by
  have hw := h.notMem
  suffices hsub : Finsupp.supported ℤ ℤ {t : Gen α β × ℤ × (S → ℤ) | t.1 ∈ G} ≤
      LinearMap.ker (δ ∘ₗ δ) from hsub hv
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨⟨x, a⟩, hx, rfl⟩
  refine PlusHomology.apply_apply_eq_zero (e := fun x y (r : Disc α β J x y) => shift w r.1.1)
    h.finite h.mem hδ (fun x hx z a b => ?_) hx a
  rcases isEmpty_or_nonempty {t : Composable α β J x z //
    a + (shift w t.2.1.1.1 + shift w t.2.2.1.1) = b} with he | ⟨⟨t₀, h₀⟩⟩
  · exact finsum_of_isEmpty _
  obtain ⟨f, hf⟩ := exists_isDomain (glue t₀)
  have key : ∀ t : Composable α β J x z, a + (shift w t.2.1.1.1 + shift w t.2.2.1.1) = b ↔
      IsDomain (range ∘ α) (range ∘ β) (glue t) f := by
    intro t
    rw [← h₀, add_right_inj, ← shift_eq_shift_iff hw hf]
    exact Eq.congr (shift_juxtapose hw _ _) (shift_juxtapose hw _ _)
  exact (finsum_eq_of_bijective (Equiv.subtypeEquivRight key) (Equiv.bijective _) fun _ =>
    rfl).trans (h.cancel x hx z f)

end Discs

end FurtherNotions.PlusHomology

end
