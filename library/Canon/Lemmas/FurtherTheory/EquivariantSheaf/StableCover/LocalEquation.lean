import Canon.Lemmas.ClassicalLanglands.Mukai.CartierComplement
import Canon.Lemmas.MainEquivalence.Connected.SmoothComponent

/-!
# Local equations of the complement of an affine open

In a smooth affine open, near each of its points, the complement of another affine open is given by
one equation.

## Main results

* `AlgebraicGeometry.exists_localEquation`: the equation generates the ideal near the point.
* `AlgebraicGeometry.basicOpen_map_eq_inf`: the open is cut out by it.
-/

open CategoryTheory Limits TopologicalSpace

universe u

/-- If each element of a finitely generated ideal is a multiple of `f` near a prime, then all are
multiples of `f` on one neighbourhood of it. -/
theorem Ideal.exists_forall_dvd_of_forall_exists {A : Type*} [CommRing A] {J : Ideal A} (hJ : J.FG)
    (q : Ideal A) [q.IsPrime] {f : A} (h : ∀ x ∈ J, ∃ s ∉ q, ∃ c, s * x = c * f) :
    ∃ g ∉ q, ∀ x ∈ J, ∃ c, g * x = c * f := by
  obtain ⟨S, rfl⟩ := hJ
  suffices h' : ∃ g ∉ q, ∀ x ∈ S, ∃ c, g * x = c * f by
    obtain ⟨g, hg, hS⟩ := h'
    refine ⟨g, hg, fun x hx => ?_⟩
    have h₁ : Ideal.span (S : Set A) ≤ Submodule.comap (LinearMap.mulLeft A g) (Ideal.span {f}) :=
      Ideal.span_le.2 fun x hx => by
        obtain ⟨c, hc⟩ := hS x hx
        exact Ideal.mem_span_singleton'.2 ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h₁ hx)
    exact ⟨c, hc.symm⟩
  choose! s hs hc using h
  refine ⟨∏ x ∈ S, s x, fun hq => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, hxq⟩ := (Ideal.IsPrime.prod_mem_iff.1 hq)
    exact hs x (Ideal.subset_span hx) hxq
  · obtain ⟨c, hc⟩ := hc x (Ideal.subset_span hx)
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem s hx
    exact ⟨d * c, by rw [hd, mul_comm (s x), mul_assoc, hc, mul_assoc]⟩

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The ideal of the complement of an open in terms of the loci where functions do not vanish. -/
theorem mem_vanishingIdeal_compl_iff (U : X.Opens) (W : X.affineOpens) (f : Γ(X, W)) :
    f ∈ (Scheme.IdealSheafData.vanishingIdeal ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩).ideal W ↔
      X.basicOpen f ≤ U := by
  have h : f ∈ (Scheme.IdealSheafData.vanishingIdeal
      ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩).ideal W ↔
        f ∈ PrimeSpectrum.vanishingIdeal (W.2.fromSpec ⁻¹' (U : Set X)ᶜ) := Iff.rfl
  rw [h, PrimeSpectrum.mem_vanishingIdeal]
  constructor
  · intro hf x hx
    by_contra hxU
    obtain ⟨p, rfl⟩ : x ∈ Set.range W.2.fromSpec := by
      rw [W.2.range_fromSpec]; exact X.basicOpen_le f hx
    have h₁ : p ∈ W.2.fromSpec ⁻¹ᵁ X.basicOpen f := hx
    rw [W.2.fromSpec_preimage_basicOpen] at h₁
    exact h₁ (hf p hxU)
  · intro hf p hp
    by_contra hpf
    have h₁ : p ∈ W.2.fromSpec ⁻¹ᵁ X.basicOpen f := by
      rw [W.2.fromSpec_preimage_basicOpen]
      exact hpf
    exact hp (hf h₁)

/-- Near a point of a smooth affine open that is integral, the complement of another affine open is
given by one equation. -/
theorem exists_localEquation_of_isDomain {U W : X.Opens} (hW : IsAffineOpen W) [IsDomain Γ(X, W)]
    (k : Type u) [Field k] [Algebra k Γ(X, W)] [Algebra.Smooth k Γ(X, W)]
    (hU : IsAffineOpen (U ⊓ W)) (hne : U ⊓ W ≠ ⊥) (q : Ideal Γ(X, W)) [q.IsPrime] :
    ∃ g ∉ q, ∃ f : Γ(X, W), X.basicOpen f ≤ U ∧
      ∀ x : Γ(X, W), X.basicOpen x ≤ U → ∃ c, g * x = c * f := by
  let i := hW.fromSpec
  let D := Γ(X, W)
  have hle : i ⁻¹ᵁ (U ⊓ W) = i ⁻¹ᵁ U := by
    rw [Scheme.Hom.preimage_inf, hW.fromSpec_preimage_self, inf_top_eq]
  have hV : IsAffineOpen (i ⁻¹ᵁ U) := by
    rw [← hle]
    exact hU.preimage_of_isOpenImmersion i (by rw [hW.opensRange_fromSpec]; exact inf_le_right)
  have hVne : Nonempty (i ⁻¹ᵁ U) := by
    obtain ⟨x, hx⟩ := Opens.ne_bot_iff_nonempty _ |>.1 hne
    obtain ⟨p, rfl⟩ : x ∈ Set.range i := by rw [hW.range_fromSpec]; exact hx.2
    exact ⟨⟨p, hx.1⟩⟩
  let e : Γ(Spec D, ⊤) ≃+* D := (Scheme.ΓSpecIso D).commRingCatIsoToRingEquiv
  let W' : (Spec D).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hbU (x : Γ(Spec D, ⊤)) : (Spec D).basicOpen x ≤ i ⁻¹ᵁ U ↔ X.basicOpen (e x) ≤ U := by
    have hb : (Spec D).basicOpen x = i ⁻¹ᵁ X.basicOpen (e x) := by
      rw [hW.fromSpec_preimage_basicOpen]
      exact basicOpen_eq_of_affine' x
    rw [hb]
    refine ⟨fun h y hy => ?_, fun h y hy => h hy⟩
    obtain ⟨p, rfl⟩ : y ∈ Set.range i := by
      rw [hW.range_fromSpec]; exact X.basicOpen_le _ hy
    exact h hy
  let _ : Algebra k Γ(Spec D, W'.1) := (e.symm.toRingHom.comp (algebraMap k D)).toAlgebra
  have : Algebra.Smooth k Γ(Spec D, W'.1) :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl)
  have : Nonempty W'.1 := ⟨⟨(Classical.arbitrary (PrimeSpectrum D) : PrimeSpectrum D), trivial⟩⟩
  obtain ⟨g, hg, f, hf, -, h⟩ := hV.exists_locally_generator_vanishingIdeal_compl_of_smooth W' k
    (q.comap e)
  refine ⟨e g, hg, e f, (hbU f).1 ((mem_vanishingIdeal_compl_iff _ W' f).1 hf), fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨c, hc⟩ := h x ((mem_vanishingIdeal_compl_iff _ W' x).2 ((hbU x).2 hx))
  exact ⟨e c, by rw [← map_mul, hc, map_mul]⟩

/-- **Local equations.** Near a point of a smooth affine open the complement of another affine open
is given by one equation. -/
theorem exists_localEquation {U W : X.Opens} (hW : IsAffineOpen W) (k : Type u) [Field k]
    [Algebra k Γ(X, W)] [Algebra.Smooth k Γ(X, W)] (hU : IsAffineOpen (U ⊓ W))
    (q : Ideal Γ(X, W)) [q.IsPrime] : ∃ g ∉ q, ∃ f : Γ(X, W), X.basicOpen f ≤ U ∧
      ∀ x : Γ(X, W), X.basicOpen x ≤ U → ∃ c, g * x = c * f := by
  obtain ⟨b, hb, -, hdom⟩ := Algebra.Smooth.exists_isDomain_away k (p₀ := q) (p₁ := q) (p₂ := q)
    (q := q) (q' := q) le_rfl le_rfl le_rfl le_rfl
  let W₀ := X.basicOpen b
  have hloc : IsLocalization.Away b Γ(X, W₀) := hW.isLocalization_basicOpen b
  have hdis : Disjoint (Submonoid.powers b : Set Γ(X, W)) q :=
    (Ideal.disjoint_powers_iff_notMem b ‹q.IsPrime›.isRadical).2 hb
  have : IsDomain Γ(X, W₀) :=
    (IsLocalization.algEquiv (.powers b) (Localization.Away b) Γ(X, W₀)).symm.toMulEquiv.isDomain
  let _ : Algebra k Γ(X, W₀) := ((algebraMap Γ(X, W) Γ(X, W₀)).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k Γ(X, W) Γ(X, W₀) := .of_algebraMap_eq' rfl
  have : Algebra.Smooth Γ(X, W) Γ(X, W₀) := .of_isLocalization_Away b
  have : Algebra.Smooth k Γ(X, W₀) := .comp k Γ(X, W) Γ(X, W₀)
  let q₀ := q.map (algebraMap Γ(X, W) Γ(X, W₀))
  have hq₀ : q₀.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers b) _ q ‹_› hdis
  have hq₀' : q₀.comap (algebraMap Γ(X, W) Γ(X, W₀)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers b) _ ‹_› hdis
  have hU₀ : IsAffineOpen (U ⊓ W₀) := by
    have h := hU.basicOpen (X.presheaf.map (homOfLE (inf_le_right : U ⊓ W ≤ W)).op b)
    rwa [Scheme.basicOpen_res, inf_assoc, inf_eq_right.2 (X.basicOpen_le b)] at h
  -- the equation on the integral neighbourhood
  obtain ⟨g₁, hg₁, f₁, hf₁, h₁⟩ : ∃ g ∉ q₀, ∃ f : Γ(X, W₀), X.basicOpen f ≤ U ∧
      ∀ x : Γ(X, W₀), X.basicOpen x ≤ U → ∃ c, g * x = c * f := by
    by_cases hne : U ⊓ W₀ = ⊥
    · refine ⟨1, (Ideal.ne_top_iff_one _).1 hq₀.ne_top, 0, by simp, fun x hx => ⟨0, ?_⟩⟩
      have h₂ : X.basicOpen x = ⊥ := eq_bot_iff.2 ((le_inf hx (X.basicOpen_le x)).trans hne.le)
      have h₃ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact
        (hW.basicOpen b).isCompact x).2 h₂
      rw [h₃.eq_zero, mul_zero, mul_zero]
    · exact exists_localEquation_of_isDomain (hW.basicOpen b) k hU₀ hne q₀
  let r := algebraMap Γ(X, W) Γ(X, W₀)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj b f₁
  obtain ⟨m, d, hd⟩ := IsLocalization.Away.surj b g₁
  have hbu : IsUnit (r b) := IsLocalization.Away.algebraMap_isUnit b
  have hdq : d ∉ q := fun h => by
    have h₂ : g₁ * r b ^ m ∈ q₀ := hd ▸ Ideal.mem_map_of_mem r h
    exact (hq₀.mem_or_mem h₂).elim hg₁ fun h₃ => hq₀.ne_top (q₀.eq_top_of_isUnit_mem h₃ (hbu.pow m))
  have hbaU : X.basicOpen (b * a) ≤ U := by
    have h₂ : X.basicOpen (r a) = W₀ ⊓ X.basicOpen a := X.basicOpen_res a _
    rw [Scheme.basicOpen_mul, ← h₂, ← ha, Scheme.basicOpen_mul]
    exact inf_le_left.trans hf₁
  let J := (Scheme.IdealSheafData.vanishingIdeal
    ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩).ideal ⟨W, hW⟩
  have : IsNoetherianRing Γ(X, W) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨g, hg, h⟩ := Ideal.exists_forall_dvd_of_forall_exists (J := J)
    (IsNoetherian.noetherian J) q (f := b * a) fun x hx => by
      have hx₁ : X.basicOpen (r x) ≤ U := by
        have h₂ : X.basicOpen (r x) = W₀ ⊓ X.basicOpen x := X.basicOpen_res x _
        rw [h₂]
        exact inf_le_right.trans ((mem_vanishingIdeal_compl_iff U ⟨W, hW⟩ x).1 hx)
      obtain ⟨c₁, hc₁⟩ := h₁ _ hx₁
      obtain ⟨l, c, hc⟩ := IsLocalization.Away.surj b c₁
      have h₂ : r (d * b ^ (n + l + 1) * x) = r (c * b ^ m * (b * a)) := by
        simp only [map_mul, map_pow]
        change algebraMap _ _ d * _ * r x = algebraMap _ _ c * _ * (_ * algebraMap _ _ a)
        rw [← ha, ← hd, ← hc]
        linear_combination (r b ^ m * r b ^ (n + l + 1)) * hc₁
      obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.eq_iff_exists (.powers b) _).1 h₂
      refine ⟨b ^ N * (d * b ^ (n + l + 1)), ?_, b ^ N * (c * b ^ m), ?_⟩
      · exact q.primeCompl.mul_mem (q.primeCompl.pow_mem hb N)
          (q.primeCompl.mul_mem hdq (q.primeCompl.pow_mem hb _))
      · simpa only [mul_assoc] using hN
  exact ⟨g, hg, b * a, hbaU, fun x hx => h x ((mem_vanishingIdeal_compl_iff U ⟨W, hW⟩ x).2 hx)⟩

/-- Where the equation of a complement holds, it cuts out the open. -/
theorem basicOpen_map_eq_inf {U V : X.Opens} (hU : IsAffineOpen U) {b f g : Γ(X, U)} (hb : g ∣ b)
    (hf : X.basicOpen f ≤ V) (h : ∀ x : Γ(X, U), X.basicOpen x ≤ V → ∃ c, g * x = c * f) :
    X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le b)).op f) = X.basicOpen b ⊓ V := by
  rw [Scheme.basicOpen_res]
  refine le_antisymm (inf_le_inf_left _ hf) fun z hz => ⟨hz.1, ?_⟩
  obtain ⟨x, hx, hzx⟩ := hU.exists_basicOpen_le (V := V) ⟨z, hz.2⟩ (X.basicOpen_le _ hz.1)
  obtain ⟨c, hc⟩ := h x hx
  obtain ⟨d, rfl⟩ := hb
  have h₁ : z ∈ X.basicOpen (g * x) := by
    rw [Scheme.basicOpen_mul]
    refine ⟨?_, hzx⟩
    have h₂ := hz.1
    rw [Scheme.basicOpen_mul] at h₂
    exact h₂.1
  rw [hc, Scheme.basicOpen_mul] at h₁
  exact h₁.2

end AlgebraicGeometry
