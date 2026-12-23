import Canon.Lemmas.LanglandsSpectral.HK.SquareRootHom
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts

/-!
# Square roots of a line are étale locally isomorphic

Where `2` is invertible, two square roots of a line over comparable points become isomorphic on
an étale neighbourhood of each prime.

## Main results

* `LanglandsSpectral.exists_etale_hom_squareRootPoint`
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Square roots are étale locally isomorphic**: a morphism of the points below two square roots
lifts to a morphism to an étale neighbourhood of any prime of the second. -/
theorem exists_etale_hom_squareRootPoint (h2 : IsUnit (2 : k)) {P Q : SquareRootPoint L}
    (χ : P.point ⟶ Q.point) (q : PrimeSpectrum (X.p.obj Q.point)) :
    ∃ (Q₂ : SquareRootPoint L) (μ : Q ⟶ Q₂) (n : P ⟶ Q₂), n.point = χ ≫ μ.point ∧
      (X.p.map μ.point).hom.toRingHom.Etale ∧
      q ∈ Set.range (PrimeSpectrum.comap (X.p.map μ.point).hom.toRingHom) := by
  obtain ⟨y, ψ, hψ⟩ := exists_dual_apply_notMem (M := Q.root) q
  obtain ⟨z, φ, hφ⟩ := exists_dual_apply_notMem (M := P.root)
    (PrimeSpectrum.comap (X.p.map χ).hom.toRingHom q)
  let h : X.p.obj Q.point := (X.p.map χ).hom (φ z) * ψ y
  obtain ⟨Q₁, μ₁, e₁, hμ₁⟩ := Q.exists_lift_iso (CommAlgCat.ofHom (IsScalarTower.toAlgHom k
    (X.p.obj Q.point) (Localization.Away h)))
  have hh : IsUnit ((X.p.map μ₁.point).hom h) := by
    rw [hμ₁]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h).map
      e₁.hom.hom.toRingHom
  rw [show (X.p.map μ₁.point).hom h = (X.p.map μ₁.point).hom ((X.p.map χ).hom (φ z)) *
    (X.p.map μ₁.point).hom (ψ y) from map_mul _ _ _, IsUnit.mul_iff] at hh
  let χ₁ : P.point ⟶ Q₁.point := χ ≫ μ₁.point
  have hρ : IsUnit ((X.p.map χ₁).hom (φ z)) := by rw [X.p.map_comp]; exact hh.1
  obtain ⟨u, hu⟩ := hρ.exists_left_inv
  let δ : Q₁.root := μ₁.root y
  have hδ : Submodule.span (X.p.obj Q₁.point) {δ} = ⊤ :=
    LanglandsStatement.span_singleton_eq_top (σ := (X.p.map μ₁.point).hom.toRingHom) _
      μ₁.root_smul μ₁.span_range_root y ψ hh.2
  let ε : L.module Q₁.point := L.map χ₁ (P.square z z)
  have hsq : ∀ a b, L.map χ₁ (P.square a b) =
      (u * (X.p.map χ₁).hom (φ a)) • (u * (X.p.map χ₁).hom (φ b)) • ε := fun a b => by
    have e : (φ z * φ z) • P.square a b = (φ a * φ b) • P.square z z := by
      rw [mul_smul, ← map_smul, ← LinearMap.map_smul₂, apply_smul_swap φ z a,
        apply_smul_swap φ z b, LinearMap.map_smul₂, map_smul, ← mul_smul]
    have e' := congrArg (L.map χ₁) e
    rw [L.map_smul, L.map_smul, map_mul, map_mul] at e'
    change _ = _ • _ • L.map χ₁ (P.square z z)
    rw [smul_smul, mul_mul_mul_comm, mul_smul, ← e', smul_smul, mul_mul_mul_comm, hu, one_mul,
      one_smul]
  have hε : Submodule.span (X.p.obj Q₁.point) {ε} = ⊤ := by
    refine top_unique (L.span_range_map χ₁ ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨w, rfl⟩
    obtain ⟨t, rfl⟩ := P.square_surjective w
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [lift.tmul, hsq, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1
    (hε ▸ Submodule.mem_top (x := Q₁.square δ δ))
  have hvu : IsUnit v := by
    have hmem : ε ∈ Submodule.span (X.p.obj Q₁.point) {Q₁.square δ δ} := by
      obtain ⟨t, ht⟩ := Q₁.square_surjective ε
      rw [← ht]
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := a))
        obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := b))
        exact Submodule.mem_span_singleton.2 ⟨c * d, by simp [smul_smul, mul_comm]⟩
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    refine IsUnit.of_mul_eq_one_right r (smul_left_injective_of_span_eq_top hε ?_)
    rw [mul_smul, hv, hr, one_smul]
  obtain ⟨T, f, hf, hfs, t, ht⟩ := exists_etale_sqrt h2 (X.p.obj Q₁.point) hvu
  obtain ⟨Q₂, μ₂, e₂, hμ₂⟩ := Q₁.exists_lift_iso f
  have ht' : IsUnit (e₂.hom.hom t) := by
    refine IsUnit.map e₂.hom.hom.toRingHom (isUnit_of_mul_isUnit_left (y := t) ?_)
    rw [ht]
    exact hvu.map f.hom.toRingHom
  obtain ⟨s, hs⟩ := ht'.exists_left_inv
  let D : Q₂.root := s • μ₂.root δ
  have hD : Q₂.square D D = L.map μ₂.point ε := by
    have hv' : (X.p.map μ₂.point).hom v = e₂.hom.hom t * e₂.hom.hom t := by
      rw [hμ₂, ← map_mul, ht]; rfl
    rw [LinearMap.map_smul₂, map_smul, ← μ₂.map_square, ← hv, L.map_smul, hv', smul_smul,
      smul_smul, show s * s * (e₂.hom.hom t * e₂.hom.hom t) =
        (s * e₂.hom.hom t) * (s * e₂.hom.hom t) by ring, hs, one_mul, one_smul]
  let c : P.root →+ X.p.obj Q₂.point :=
    (AddMonoidHom.mulLeft ((X.p.map μ₂.point).hom u)).comp
      (((X.p.map (χ₁ ≫ μ₂.point)).hom.toRingHom.toAddMonoidHom).comp φ.toAddMonoidHom)
  have hc : ∀ a, c a = (X.p.map μ₂.point).hom (u * (X.p.map χ₁).hom (φ a)) := fun a => by
    rw [map_mul]
    change _ * (X.p.map (χ₁ ≫ μ₂.point)).hom (φ a) = _
    rw [X.p.map_comp]
    rfl
  let root : P.root →+ Q₂.root :=
    { toFun := fun a => c a • D
      map_zero' := by rw [map_zero, zero_smul]
      map_add' := fun a b => by rw [map_add, add_smul] }
  obtain ⟨n, hn, -⟩ := exists_squareRootPoint_hom (χ₁ ≫ μ₂.point) root (fun r a => by
      change c (r • a) • D = _ • c a • D
      refine (congrArg (· • D) (?_ : c (r • a) = (X.p.map (χ₁ ≫ μ₂.point)).hom r * c a)).trans
        (mul_smul _ _ _)
      rw [hc, hc, map_smul, smul_eq_mul, map_mul (X.p.map χ₁).hom, mul_left_comm, map_mul,
        X.p.map_comp χ₁ μ₂.point]
      rfl) fun a b => by
      change L.map (χ₁ ≫ μ₂.point) (P.square a b) = Q₂.square (c a • D) (c b • D)
      rw [L.map_comp, hsq, L.map_smul, L.map_smul, LinearMap.map_smul₂, map_smul, hD, hc, hc]
  refine ⟨Q₂, μ₁ ≫ μ₂, n, ?_, ?_, ?_⟩
  · rw [hn]
    exact Category.assoc _ _ _
  · rw [SquareRootPoint.comp_point, X.p.map_comp, hμ₁, hμ₂]
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.stableUnderComposition _ _
        (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway h))
        (RingHom.Etale.of_bijective (CommAlgCat.algEquivOfIso e₁).bijective))
      (RingHom.Etale.stableUnderComposition _ _ hf
        (RingHom.Etale.of_bijective (CommAlgCat.algEquivOfIso e₂).bijective))
  · have hsurj : ∀ {S T : CommAlgCat.{u} k} (e : S ≅ T),
        Function.Surjective (PrimeSpectrum.comap e.hom.hom.toRingHom) := fun e =>
      (PrimeSpectrum.comapEquiv (CommAlgCat.algEquivOfIso e).toRingEquiv).symm.surjective
    obtain ⟨q₁', hq₁'⟩ : q ∈ Set.range
        (PrimeSpectrum.comap (algebraMap (X.p.obj Q.point) (Localization.Away h))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ h]
      exact fun hmem => (q.isPrime.mem_or_mem hmem).elim hφ hψ
    obtain ⟨q₁, hq₁⟩ := hsurj e₁ q₁'
    obtain ⟨q₂', hq₂'⟩ := hfs q₁
    obtain ⟨q₂, hq₂⟩ := hsurj e₂ q₂'
    refine ⟨q₂, ?_⟩
    rw [SquareRootPoint.comp_point, X.p.map_comp, hμ₁, hμ₂, ← hq₁', ← hq₁, ← hq₂', ← hq₂]
    rfl

end LanglandsSpectral
