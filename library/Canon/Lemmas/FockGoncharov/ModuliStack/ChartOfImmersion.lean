/-
The birational chart of an open immersion into the moduli stack of framed local systems.
-/
import Canon.FockGoncharov.HigherTeichmuller.BirationalChart
import Canon.Lemmas.FockGoncharov.ModuliStack.ChartMatrices
import Canon.Lemmas.FockGoncharov.ModuliStack.ComplexPoints
import Canon.Lemmas.FockGoncharov.ModuliStack.Convergence
import Canon.Lemmas.FockGoncharov.ModuliStack.ImageAway
import Canon.Lemmas.FockGoncharov.ModuliStack.OpenMatrices
import Canon.Lemmas.FockGoncharov.ModuliStack.RationalSection

/-!
# Charts from open immersions

An isomorphism of an open part of a torus with a dense open part of the moduli stack of framed
`PGL_m`-local systems gives a birational chart.

## Main statement

* `FockGoncharov.isBirationalChartOverRat_of_openImmersion`
-/

open AlgebraicGeometry AlgebraicGeometry.FunctorOfPoints CategoryTheory Filter MvPolynomial Topology

namespace FockGoncharov

universe u

open FramedMatrices in
/-- Let the image of a torsor over a domain be open and dense in the scheme of framed
representations.  Then every complex framed representation is a limit of members of the image above
`d ≠ 0`. -/
theorem exists_tendsto_mem_imageAway {m g n : ℕ} [NeZero m] [NeZero n] {B : CommAlgCat.{0} ℚ}
    [IsDomain B]
    {a : Prestack.QuotientStack (projectiveLinear m) (framedPoints m g n) B}
    (hinj : ∀ R : CommAlgCat.{0} ℚ, Function.Injective (a.map.app R))
    (hopen : ∀ (R : CommAlgCat.{0} ℚ) (r : (framedPoints m g n).obj R), ∃ J : Ideal R,
      ∀ (R' : CommAlgCat.{0} ℚ) (f : R ⟶ R'),
        (framedPoints m g n).map f r ∈ Set.range (a.map.app R') ↔ J.map f.hom = ⊤)
    (hdense : Dense (geometricSet (Subfunctor.range a.map))) {d : B} (hd : d ≠ 0)
    (w : Ring m g n →ₐ[ℚ] ℂ) : ∃ w' : ℕ → Ring m g n →ₐ[ℚ] ℂ,
      (∀ k, framedPoint ((universal m g n).map (w' k).toRingHom).representation ∈
        (a.imageAway d).obj (.of ℚ ℂ)) ∧ ∀ x, Tendsto (fun k => w' k x) atTop (𝓝 (w x)) := by
  let J : Set (Ring m g n) := {j | ∀ v : Ring m g n →ₐ[ℚ] ℂ, v j ≠ 0 →
    framedPoint ((universal m g n).map v.toRingHom).representation ∈ (a.imageAway d).obj (.of ℚ ℂ)}
  obtain ⟨w', hw', hlim⟩ := exists_tendsto_of_dense (J := J) (fun h p hp => by
    obtain ⟨K, _, _, f, hf, hfV⟩ := exists_universal_map_mem_of_dense
      (fun _ b _ => Prestack.QuotientStack.smul_mem_imageAway b)
      (Prestack.QuotientStack.dense_imageAway hdense hd) (h := h) fun ⟨N, hN⟩ =>
        hp (p.2.mem_of_pow_mem N (hN ▸ p.asIdeal.zero_mem))
    obtain ⟨I, hI⟩ := hopen (.of ℚ (Ring m g n)) (framedPoint (universal m g n).representation)
    obtain ⟨j, hj, hjV⟩ := Prestack.QuotientStack.exists_forall_mem_imageAway hinj hI
      (K := .of ℚ K) (Field.toIsField K) (f := CommAlgCat.ofHom f) (d := d) (by
        rwa [map_framedPoint])
    refine ⟨⟨RingHom.ker f, RingHom.ker_isPrime _⟩, hf, j, fun v hv => ?_, hj⟩
    rw [← map_framedPoint]
    exact hjV (.of ℚ ℂ) (CommAlgCat.ofHom v) hv.isUnit) w
  exact ⟨w', fun k => let ⟨j, hj, hk⟩ := hw' k; hj _ hk, hlim⟩

/-- A polynomial that is not zero is divisible by finitely many variables only. -/
theorem finite_of_forall_X_dvd {I : Type*} {Δ : MvPolynomial I ℚ} (hΔ : Δ ≠ 0) (h : ∀ i, X i ∣ Δ) :
    Finite I := by
  classical
  have hv : ∀ i, i ∈ Δ.vars := fun i => by
    by_contra hi
    have h1 : aeval (Function.update X i 0) Δ = Δ := hom_congr_vars
      (f₁ := (aeval (Function.update X i 0) : MvPolynomial I ℚ →ₐ[ℚ] MvPolynomial I ℚ).toRingHom)
      (f₂ := RingHom.id _) (Subsingleton.elim _ _) (fun j hj _ => by
        have : j ≠ i := fun e => hi (e ▸ hj)
        simp [this]) rfl
    obtain ⟨q, hq⟩ := h i
    rw [hq, map_mul, aeval_X, Function.update_self, zero_mul, ← hq] at h1
    exact hΔ h1.symm
  exact Set.finite_univ_iff.1 (Δ.vars.finite_toSet.subset fun i _ => hv i)

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n m : ℕ}
  {I : Type} {ψ : ∀ (K : Type) [Field K], FramedLocalSystem K m P → (I → K) → Prop}

/-- **Open immersions of open parts of a torus into the moduli stack give birational charts.** -/
theorem isBirationalChartOverRat_of_openImmersion [PathConnectedSpace ↥((P : Set M)ᶜ)]
    [NeZero m] [NeZero n] (S : PunctureGenerators P x₀ g n)
    (hmap : ∀ (K K' : Type) [Field K] [CharZero K] [Field K'] [CharZero K'] (φ : K →+* K')
      L L' A B x, L.IsGivenByMatrices A B →
      L'.IsGivenByMatrices (fun _ _ γ => (A γ).map φ) (fun p z => (B p z).map φ) →
      ψ K L x → ψ K' L' (φ ∘ x))
    (hclass : ∀ (K : Type) [Field K] [CharZero K] L x, ψ K L x → (∀ i, x i ≠ 0) ∧
      (∀ L', ψ K L' x ↔ L.IsIsomorphic L') ∧ (∀ x', ψ K L x' → x' = x) ∧
      ∀ η, L.IsIsomorphism L η → η = 1)
    {Δ : MvPolynomial I ℚ} {a : Prestack.QuotientStack (projectiveLinear m) (framedPoints m g n)
      (.of ℚ (Localization.Away Δ))} (hΔ : Δ ≠ 0) (hX : ∀ i, X i ∣ Δ)
    (hinj : ∀ R : CommAlgCat.{0} ℚ, Function.Injective (a.map.app R))
    (hopen : ∀ (R : CommAlgCat.{0} ℚ) (r : (framedPoints m g n).obj R), ∃ J : Ideal R,
      ∀ (R' : CommAlgCat.{0} ℚ) (f : R ⟶ R'),
        (framedPoints m g n).map f r ∈ Set.range (a.map.app R') ↔ J.map f.hom = ⊤)
    (hdense : Dense (geometricSet (Subfunctor.range a.map)))
    (hgraph : ∀ (K : Type) [Field K] [CharZero K] (L : FramedLocalSystem K m P) (x : I → K),
      ψ K L x ∧ aeval x Δ ≠ 0 ↔ ∃ r e, S.Represents L r ∧
        a.map.app (.of ℚ K) e = framedPoint r ∧
        ∀ i, (a.proj.app (.of ℚ K) e).hom (algebraMap (MvPolynomial I ℚ) _ (X i)) = x i) :
    IsBirationalChartOverRat ψ where
  injective_classes K _ _ := by
    refine ⟨fun L x h => (hclass K L x h).1, fun L L' x x' h h' => ⟨fun e => ?_, ?_⟩,
      fun L L' x h e => ((hclass K L x h).2.1 L').2 e⟩
    · exact (hclass K L' x' h').2.2.1 x (((hclass K L x h).2.1 L').2 e)
    · rintro rfl
      exact ((hclass K L x h).2.1 L').1 h'
  eq_one K _ _ L x h := (hclass K L x h).2.2.2
  map K K' _ _ _ _ φ L L' A B x := hmap K K' φ L L' A B x
  exists_matrices := by
    obtain ⟨Δ', hΔ', hdvd, y, e, he, hproj⟩ := exists_rationalSection hΔ (NeZero.pos n) a hinj hopen
    obtain ⟨A, B, hAB⟩ := S.exists_chartMatrices y
    refine ⟨?_, A, B, Δ', hΔ', fun K _ _ x hx hxΔ => ?_, fun L => ?_⟩
    · exact finite_of_forall_X_dvd hΔ hX
    · obtain ⟨f, hf⟩ := exists_ringHom_away hxΔ
      obtain ⟨L, hL, hLAB⟩ := hAB K x f fun i => (hf _).trans (aeval_X x i)
      refine ⟨L, ((hgraph K L x).2 ⟨_, a.tot.map (CommAlgCat.ofHom f.toRatAlgHom) e, hL, ?_, ?_⟩).1,
        hLAB⟩
      · rw [NatTrans.naturality_apply, he]
        exact FramedMatrices.map_framedPoint _ _
      · intro i
        rw [NatTrans.naturality_apply]
        exact (congrArg f (hproj (X i))).trans ((hf _).trans (aeval_X x i))
    · have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hΔ
      have : IsDomain (CommAlgCat.of ℚ (Localization.Away Δ)) :=
        IsLocalization.isDomain_localization hle
      obtain ⟨r, hr, -⟩ := S.existsUnique_represents L
      obtain ⟨y₀, rfl⟩ := FramedMatrices.exists_representation_eq r
      obtain ⟨w, rfl⟩ := y₀.exists_map_universal_eq
      obtain ⟨w', hw', hlim⟩ := exists_tendsto_mem_imageAway hinj hopen hdense
        (d := algebraMap (MvPolynomial I ℚ) (Localization.Away Δ) Δ')
        ((map_ne_zero_iff _ (IsLocalization.injective _ hle)).2 hΔ') w
      choose e' he' hd' using hw'
      choose L' hL' using fun k => S.exists_represents
        ((FramedMatrices.universal m g n).map (w' k).toRingHom).representation
      refine ⟨L', S.isLimit (FramedMatrices.universal m g n) hlim hL' hr, fun k =>
        ⟨_, ((hgraph ℂ (L' k) _).2 ⟨_, e' k, hL' k, he' k, fun i => rfl⟩).1, ?_⟩⟩
      have h := apply_algebraMap_eq (f := (a.proj.app (.of ℚ ℂ) (e' k)).hom.toRingHom)
        (fun i => rfl) Δ'
      exact h ▸ (hd' k).ne_zero

end FockGoncharov
