/-
The open immersion of a torus into the moduli stack given by a birational chart.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.ChartFamily
import Canon.Lemmas.FockGoncharov.ModuliStack.DenseOrbit
import Canon.Lemmas.FockGoncharov.ModuliStack.Limits
import Canon.Lemmas.FockGoncharov.ModuliStack.OpenImmersion

/-!
# The open immersion of a birational chart

A birational chart gives matrices of a framed representation over the coordinate ring of an open
part of the torus.  Over a smaller open part the map to the moduli stack given by these matrices is
an isomorphism with a dense open part of the stack, and the chart is its graph.

## Main statements

* `FockGoncharov.exists_isOpenSub_range`: injective families of matrices over a torus that come near
  every system are open immersions over a smaller open part.
* `FockGoncharov.IsBirationalChartOverRat.exists_openImmersion`: the open immersion of a chart.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Prestack MvPolynomial Matrix
  Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n m : ℕ}
  {I : Type} {ψ : ∀ (K : Type) [Field K], FramedLocalSystem K m P → (I → K) → Prop}
  [PathConnectedSpace ↥((P : Set M)ᶜ)] (h : IsBirationalChartOverRat ψ)
  (S : PunctureGenerators P x₀ g n)

namespace IsBirationalChartOverRat

variable {K : Type} [Field K] [CharZero K] {L L' : FramedLocalSystem K m P} {x x' : I → K}
  {r r' : FramedRepresentation (MatrixAut m K) (MatrixAut.borel m K) g n
    (some : Fin n → Option (Fin n))} {b : MatrixAut m K}

include h

/-- Systems whose framed representations lie in one orbit have the same coordinates. -/
theorem eq_of_smul_eq (hx : ψ K L x) (hx' : ψ K L' x') (hr : S.Represents L r)
    (hr' : S.Represents L' r') (hb : b • r = r') : x = x' :=
  ((h.injective_classes K).2.1 L L' x x' hx hx').1 ((S.isIsomorphic_iff hr hr').2 ⟨b, hb⟩)

/-- The framed representation of a system with coordinates has no automorphisms. -/
theorem eq_one_of_smul_eq (hx : ψ K L x) (hr : S.Represents L r) (hb : b • r = r) : b = 1 := by
  obtain ⟨r, hL, rfl⟩ := S.represents_iff.1 hr
  obtain ⟨a, rfl⟩ := MatrixAut.bijective_ofProj.2 b
  rw [← S.toPoint_smul, S.bijective_toPoint.1.eq_iff] at hb
  obtain ⟨η, hη, rfl⟩ := PunctureRepresentation.exists_isIsomorphism hL (L' := L) (hb.symm ▸ hL)
  rw [h.eq_one K L x hx η hη, Pi.one_apply, map_one]

end IsBirationalChartOverRat

/-- Where a function on the locus `Δ ≠ 0` does not vanish is again the locus of one function. -/
theorem exists_away_mul {R : Type*} [CommRing R] {Δ : R} (δ : Localization.Away Δ) :
    ∃ (p : R) (j : Localization.Away Δ →+* Localization.Away (Δ * p)), (δ ≠ 0 → p ≠ 0) ∧
      j.comp (algebraMap R _) = algebraMap R _ ∧ IsUnit (j δ) ∧
      ∀ (A : Type) [CommRing A] (v : Localization.Away Δ →+* A), IsUnit (v δ) →
        ∃ v' : Localization.Away (Δ * p) →+* A, v'.comp j = v := by
  obtain ⟨N, p, hp⟩ := IsLocalization.Away.surj Δ δ
  have hΔ : IsUnit (algebraMap R (Localization.Away Δ) Δ) := IsLocalization.Away.algebraMap_isUnit Δ
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Δ * p)) (Δ * p)
  rw [map_mul, IsUnit.mul_iff] at hu
  let j : Localization.Away Δ →+* Localization.Away (Δ * p) := IsLocalization.Away.lift Δ hu.1
  have hj : j.comp (algebraMap R _) = algebraMap R _ := IsLocalization.Away.lift_comp Δ hu.1
  refine ⟨p, j, ?_, hj, ?_, fun A _ v hv => ?_⟩
  · rintro hδ rfl
    rw [map_zero] at hp
    exact hδ ((hΔ.pow N).mul_left_eq_zero.1 hp)
  · refine isUnit_of_mul_isUnit_left (y := j (algebraMap R _ Δ ^ N)) ?_
    rw [← map_mul, hp]
    exact (RingHom.congr_fun hj p).symm ▸ hu.2
  · have hv' : IsUnit (v.comp (algebraMap R _) (Δ * p)) := by
      rw [map_mul]
      refine (hΔ.map v).mul ?_
      rw [RingHom.comp_apply, ← hp, map_mul]
      exact hv.mul ((hΔ.pow N).map v)
    refine ⟨IsLocalization.Away.lift (Δ * p) hv', IsLocalization.ringHom_ext (.powers Δ) ?_⟩
    rw [RingHom.comp_assoc, hj]
    exact IsLocalization.Away.lift_comp (Δ * p) hv'

/-- The limits of a chart are limits of members of its family. -/
theorem IsBirationalChartOverRat.exists_tendsto_orbit (h : IsBirationalChartOverRat ψ)
    {Δ : MvPolynomial I ℚ} {s : FramedMatrices m g n (Localization.Away Δ)}
    (hs : ∀ (K : Type) [Field K] [CharZero K] (v : Localization.Away Δ →+* K),
      ∃ L : FramedLocalSystem K m P, ψ K L (fun i => v (algebraMap (MvPolynomial I ℚ) _ (X i))) ∧
        S.Represents L (s.map v).representation)
    (hlim : ∀ L : FramedLocalSystem ℂ m P, ∃ Lseq : ℕ → FramedLocalSystem ℂ m P,
      FramedLocalSystem.IsLimit Lseq L ∧ ∀ k, ∃ x, ψ ℂ (Lseq k) x ∧ aeval x Δ ≠ 0)
    (y : FramedMatrices m g n ℂ) : ∃ z : ℕ → FramedMatrices m g n ℂ,
      (∀ q, Tendsto (fun k => ((z k).family q : Matrix (Fin m) (Fin m) ℂ)) atTop
        (𝓝 (y.family q))) ∧
      ∀ k, ∃ (v : Localization.Away Δ →+* ℂ) (b : MatrixAut m ℂ),
        b • (s.map v).representation = (z k).representation := by
  refine S.exists_tendsto_orbit (fun L => ?_) y
  obtain ⟨Lseq, hL, hx⟩ := hlim L
  refine ⟨Lseq, hL, fun k => ?_⟩
  obtain ⟨x, hψ, hx⟩ := hx k
  let v : Localization.Away Δ →+* ℂ := IsLocalization.Away.lift Δ
    (g := (aeval x : MvPolynomial I ℚ →ₐ[ℚ] ℂ).toRingHom) (IsUnit.mk0 _ hx)
  obtain ⟨L', hψ', hL'⟩ := hs ℂ v
  refine ⟨L', v, ((h.injective_classes ℂ).2.1 _ _ _ _ hψ hψ').2 (funext fun i => ?_), hL'⟩
  exact ((IsLocalization.Away.lift_eq Δ (IsUnit.mk0 _ hx) (X i)).trans (aeval_X x i)).symm

/-- **The open immersion of a family.**  A family of framed representations over an open part of a
torus that is injective modulo `PGL_m` and comes near every complex framed representation gives,
over a smaller open part, an isomorphism with a dense open part of the moduli stack. -/
theorem exists_isOpenSub_range [NeZero m] [NeZero n] [Finite I] {Δ : MvPolynomial I ℚ}
    (hΔ : Δ ≠ 0) {s : FramedMatrices m g n (Localization.Away Δ)}
    (hinj : ∀ (K : Type) [Field K] (v v' : Localization.Away Δ →+* K) (b : MatrixAut m K),
      b • (s.map v).representation = (s.map v').representation → v' = v ∧ b = 1)
    (hlim : ∀ y : FramedMatrices m g n ℂ, ∃ z : ℕ → FramedMatrices m g n ℂ,
      (∀ q, Tendsto (fun k => ((z k).family q : Matrix (Fin m) (Fin m) ℂ)) atTop
        (𝓝 (y.family q))) ∧
      ∀ k, ∃ (v : Localization.Away Δ →+* ℂ) (b : MatrixAut m ℂ),
        b • (s.map v).representation = (z k).representation) :
    ∃ (p : MvPolynomial I ℚ) (j : Localization.Away Δ →+* Localization.Away (Δ * p)), p ≠ 0 ∧
      j.comp (algebraMap (MvPolynomial I ℚ) _) = algebraMap _ _ ∧
      let a := toQuotientStack (A := .of ℚ (Localization.Away (Δ * p))) (s.map j).representation
      (∀ R, Function.Injective (a.map.app R)) ∧
      ComplementaryLemmas.GeometricSpace.IsOpenSub (Subfunctor.range a.map) ∧
      Dense (FunctorOfPoints.geometricSet (Subfunctor.range a.map)) := by
  have : IsDomain (Localization.Away Δ) := Localization.Away.isDomain hΔ
  obtain ⟨δ, hδ, h1, h2⟩ := exists_open_orbit hinj (inClosure_of_tendsto hlim)
  obtain ⟨p, j, hp, hj, hjδ, hfac⟩ := exists_away_mul δ
  let A : CommAlgCat.{0} ℚ := .of ℚ (Localization.Away (Δ * p))
  have hmap {R : CommAlgCat.{0} ℚ} (v : A ⟶ R) :
      (framedReps m g n).map v (s.map j).representation =
        (s.map (v.hom.toRingHom.comp j)).representation :=
    FramedMatrices.framedReps_map_representation v (s.map j)
  have hu {R : CommAlgCat.{0} ℚ} (v : A ⟶ R) : IsUnit (v.hom.toRingHom.comp j δ) :=
    hjδ.map v.hom.toRingHom
  have H (R : CommAlgCat.{0} ℚ) : Function.Injective
      ((toQuotientStack (A := A) (s.map j).representation).map.app R) :=
    injective_toQuotientStack_map fun R _ v v' b hb => by
      rw [hmap, hmap] at hb
      obtain ⟨hv, hb⟩ := h1 R _ _ b (hu v') hb
      refine ⟨CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
        (IsLocalization.ringHom_ext (.powers (Δ * p)) ?_)), hb⟩
      rw [← hj, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
      exact congrArg (RingHom.comp · _) hv.symm
  refine ⟨p, j, hp hδ, hj, H, isOpenSub_range_toQuotientStack_map H fun R K f r hK hr => ?_,
    dense_range_toQuotientStack hlim hδ j fun K _ v hv => hfac K v (IsUnit.mk0 _ hv)⟩
  obtain ⟨⟨b, v⟩, hb⟩ := hr
  let _ := hK.toField
  obtain ⟨c, hc, v', b', hv', hb'⟩ := h2 R r K f (v.hom.toRingHom.comp j) b (hu v).ne_zero (by
    rw [← hmap]
    exact hb)
  obtain ⟨v'', rfl⟩ := hfac _ v' hv'
  let β : (projectiveLinear m).obj (.of ℚ (Localization.Away c)) := b'
  exact ⟨c, hc, (β, CommAlgCat.ofHom v''.toRatAlgHom),
    (congrArg (β • ·) (hmap (CommAlgCat.ofHom v''.toRatAlgHom))).trans hb'⟩

/-- The points over a field of the map to the moduli stack given by matrices. -/
theorem toQuotientStack_map_app_eq_iff {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B]
    {s : FramedMatrices m g n B} {j : B →+* A} {K : Type} [Field K] [Algebra ℚ K]
    {b : MatrixAut m K} {v : CommAlgCat.of ℚ A ⟶ .of ℚ K} {r : FramedRepresentation
      (MatrixAut m K) (MatrixAut.borel m K) g n (some : Fin n → Option (Fin n))} :
    (toQuotientStack (A := .of ℚ A) (s.map j).representation).map.app (.of ℚ K) (b, v) =
      framedPoint r ↔ b • (s.map (v.hom.toRingHom.comp j)).representation = r := by
  have h : (framedReps m g n).map v (s.map j).representation =
      (s.map (v.hom.toRingHom.comp j)).representation :=
    FramedMatrices.framedReps_map_representation v (s.map j)
  rw [← h]
  exact (ComplementaryLemmas.ZariskiSection.injective_app (R := .of ℚ K) (framedReps m g n)).eq_iff

/-- **A chart is the graph of the map to the moduli stack given by its family.** -/
theorem IsBirationalChartOverRat.graph_iff (h : IsBirationalChartOverRat ψ)
    (S : PunctureGenerators P x₀ g n) {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B]
    {s : FramedMatrices m g n B} {w : MvPolynomial I ℚ →+* B} {w' : MvPolynomial I ℚ →+* A}
    {j : B →+* A} {Δ : MvPolynomial I ℚ} (hj : j.comp w = w')
    (hs : ∀ (K : Type) [Field K] [CharZero K] (v : B →+* K), ∃ L : FramedLocalSystem K m P,
      ψ K L (fun i => v (w (X i))) ∧ S.Represents L (s.map v).representation)
    (hΔ : IsUnit (w' Δ))
    (hA : ∀ (K : Type) [Field K] (f : MvPolynomial I ℚ →+* K), f Δ ≠ 0 →
      ∃ v : A →+* K, v.comp w' = f)
    (K : Type) [Field K] [CharZero K] (L : FramedLocalSystem K m P) (x : I → K) :
    ψ K L x ∧ aeval x Δ ≠ 0 ↔ ∃ r e, S.Represents L r ∧
      (toQuotientStack (A := .of ℚ A) (s.map j).representation).map.app (.of ℚ K) e =
        framedPoint r ∧
      ∀ i, ((toQuotientStack (A := .of ℚ A) (s.map j).representation).proj.app (.of ℚ K) e).hom
        (w' (X i)) = x i := by
  subst hj
  constructor
  · rintro ⟨hψ, hx⟩
    obtain ⟨v, hv⟩ := hA K (aeval x : MvPolynomial I ℚ →ₐ[ℚ] K).toRingHom hx
    have hv (i) : v (j (w (X i))) = x i := (RingHom.congr_fun hv (X i)).trans (aeval_X x i)
    obtain ⟨L', hψ', hL'⟩ := hs K (v.comp j)
    obtain ⟨r, hr, -⟩ := S.existsUnique_represents L
    obtain ⟨b, hb⟩ := (S.isIsomorphic_iff hL' hr).1 <|
      ((h.injective_classes K).2.1 _ _ _ _ hψ' hψ).2 <| funext hv
    exact ⟨r, (b, CommAlgCat.ofHom v.toRatAlgHom), hr, toQuotientStack_map_app_eq_iff.2 hb, hv⟩
  · rintro ⟨r, ⟨b, v⟩, hr, he, hx⟩
    obtain ⟨L', hψ', hL'⟩ := hs K (v.hom.toRingHom.comp j)
    have hL : L'.IsIsomorphic L :=
      (S.isIsomorphic_iff hL' hr).2 ⟨b, toQuotientStack_map_app_eq_iff.1 he⟩
    obtain rfl : (fun i => v.hom (j (w (X i)))) = x := funext hx
    refine ⟨(h.injective_classes K).2.2 _ _ _ hψ' hL, ?_⟩
    exact (DFunLike.congr_fun (aeval_unique (v.hom.toRingHom.comp (j.comp w)).toRatAlgHom) Δ).symm
      |>.trans_ne (hΔ.map v.hom.toRingHom).ne_zero

/-- **The open immersion of a chart.**  Above an open part of the torus a birational chart is the
graph of an isomorphism of this part with a dense open part of the moduli stack. -/
theorem IsBirationalChartOverRat.exists_openImmersion (h : IsBirationalChartOverRat ψ)
    (S : PunctureGenerators P x₀ g n) (hn : 0 < n) (hm : 0 < m) :
    ∃ (Δ : MvPolynomial I ℚ) (a : QuotientStack (projectiveLinear m) (framedPoints m g n)
        (.of ℚ (Localization.Away Δ))), Δ ≠ 0 ∧ (∀ i, X i ∣ Δ) ∧
      (∀ R : CommAlgCat.{0} ℚ, Function.Injective (a.map.app R)) ∧
      ComplementaryLemmas.GeometricSpace.IsOpenSub (Subfunctor.range a.map) ∧
      Dense (FunctorOfPoints.geometricSet (Subfunctor.range a.map)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (L : FramedLocalSystem K m P) (x : I → K),
        ψ K L x ∧ aeval x Δ ≠ 0 ↔ ∃ r e, S.Represents L r ∧
          a.map.app (.of ℚ K) e = framedPoint r ∧
          ∀ i, (a.proj.app (.of ℚ K) e).hom (algebraMap (MvPolynomial I ℚ) _ (X i)) = x i := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite I := h.exists_matrices.1
  obtain ⟨Δ, s, hΔ, hX, hs, hlim⟩ := h.exists_framedMatrices S
  have hinj (K : Type) [Field K] (v v' : Localization.Away Δ →+* K) (b : MatrixAut m K)
      (hb : b • (s.map v).representation = (s.map v').representation) : v' = v ∧ b = 1 := by
    have : CharZero K := charZero_of_injective_ringHom (v.comp (algebraMap ℚ _)).injective
    obtain ⟨L, hψ, hL⟩ := hs K v
    obtain ⟨L', hψ', hL'⟩ := hs K v'
    obtain rfl : v' = v := by
      refine IsLocalization.ringHom_ext (.powers Δ)
        (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_)
      · exact DFunLike.congr_fun (Subsingleton.elim ((v'.comp (algebraMap _ _)).comp C)
          ((v.comp (algebraMap _ _)).comp C)) c
      · exact (congrFun (h.eq_of_smul_eq S hψ hψ' hL hL' hb) i).symm
    exact ⟨rfl, h.eq_one_of_smul_eq S hψ hL hb⟩
  obtain ⟨p, j, hp, hj, hinj', hopen, hdense⟩ :=
    exists_isOpenSub_range hΔ hinj (h.exists_tendsto_orbit S hs hlim)
  exact ⟨Δ * p, toQuotientStack (s.map j).representation, mul_ne_zero hΔ hp,
    fun i => (hX i).mul_right p, hinj', hopen, hdense,
    h.graph_iff S hj hs (IsLocalization.Away.algebraMap_isUnit _) fun K _ f hf =>
      ⟨IsLocalization.Away.lift (Δ * p) (IsUnit.mk0 _ hf), IsLocalization.Away.lift_comp _ _⟩⟩

end FockGoncharov
