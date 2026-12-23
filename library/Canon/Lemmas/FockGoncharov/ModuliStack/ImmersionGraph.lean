/-
The graph of an open immersion into the moduli stack of framed local systems.
-/
import Canon.Lemmas.FockGoncharov.Atlas.BaseChange
import Canon.Lemmas.FockGoncharov.ModuliStack.ChartOfImmersion

/-!
# Graphs of birational isomorphisms

An isomorphism over `ℚ` of an open part of a torus with a dense open part of the moduli stack of
framed `PGL_m`-local systems gives coordinates to the systems whose points lie in this part.  They
form a birational chart.

## Main statement

* `FockGoncharov.isBirationalChartOverRat_of_graph`
-/

open AlgebraicGeometry ComplementaryLemmas CategoryTheory Filter Matrix MvPolynomial Topology
open scoped MatrixGroups

namespace FockGoncharov

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n m : ℕ}

/-- If matrices give a framed local system, and their images under a homomorphism of fields another,
then the homomorphism carries the framed representation of the first to that of the second. -/
theorem PunctureGenerators.Represents.map {S : PunctureGenerators P x₀ g n} {K K' : Type} [Field K]
    [Field K'] (φ : K →+* K') {L : FramedLocalSystem K m P} {L' : FramedLocalSystem K' m P}
    {A : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄, Path a b → Matrix (Fin m) (Fin m) K}
    {B : P → ↥((P : Set M)ᶜ) → Matrix (Fin m) (Fin m) K} (hL : L.IsGivenByMatrices A B)
    (hL' : L'.IsGivenByMatrices (fun _ _ γ => (A γ).map φ) fun p z => (B p z).map φ)
    {y : FramedMatrices m g n K} (h : S.Represents L y.representation) :
    S.Represents L' (y.map φ).representation := by
  have hmk {u v : GL (Fin m) K} (e : ProjGenLinGroup.mk u = ProjGenLinGroup.mk v) :
      ProjGenLinGroup.mk (GeneralLinearGroup.map φ u) =
        ProjGenLinGroup.mk (GeneralLinearGroup.map φ v) := by
    rw [← MatrixAut.conj_eq_conj_iff, ← MatrixAut.map_conj, ← MatrixAut.map_conj,
      MatrixAut.conj_eq_conj_iff.2 e]
  have hmap {u : GL (Fin m) K} {v : GL (Fin m) K'} {N : Matrix (Fin m) (Fin m) K}
      (hu : (u : Matrix (Fin m) (Fin m) K) = N) (hv : (v : Matrix (Fin m) (Fin m) K') = N.map φ) :
      v = GeneralLinearGroup.map φ u :=
    Units.ext (hv.trans (congrArg (fun N => Matrix.map N φ) hu.symm))
  have htr ⦃a b : ↥((P : Set M)ᶜ)⦄ (γ : Path a b) {u : GL (Fin m) K}
      (e : transport L.localSystem γ = ProjGenLinGroup.mk u) :
      transport L'.localSystem γ = ProjGenLinGroup.mk (GeneralLinearGroup.map φ u) := by
    obtain ⟨v, hv, e'⟩ := hL.1 γ
    obtain ⟨v', hv', e''⟩ := hL'.1 γ
    rw [e'', hmap hv hv', hmk (e'.symm.trans e)]
  have hfl (p z) {u : GL (Fin m) K} (e : L.flag p z = (u : Flag K m)) :
      L'.flag p z = (GeneralLinearGroup.map φ u : Flag K' m) := by
    obtain ⟨v, hv, e'⟩ := hL.2 p z
    obtain ⟨v', hv', e''⟩ := hL'.2 p z
    rw [e'', hmap hv hv', flag_map_congr φ (e'.symm.trans e)]
  have hmon (c) {v : GL (Fin m) K} (e : ∃ u, L.monodromy x₀ c = ProjGenLinGroup.mk u ∧
      MatrixAut.conj v = MatrixAut.conj u) :
      L'.monodromy x₀ c = ProjGenLinGroup.mk (GeneralLinearGroup.map φ v) := by
    obtain ⟨u, hu, e⟩ := e
    rw [MatrixAut.conj_eq_conj_iff.1 e.symm] at hu
    exact Quotient.inductionOn c (fun γ h => htr γ h) hu
  refine ⟨fun i => ⟨_, hmon _ (h.α i), rfl⟩, fun i => ⟨_, hmon _ (h.β i), rfl⟩,
    fun k => ⟨_, hmon _ (h.γ k), ?_⟩, fun k => ⟨_, rfl, ?_⟩⟩
  · simp only [map_mul, map_inv]
    simp only [FramedMatrices.representation, FramedMatrices.map, map_mul, map_inv]
  · obtain ⟨u, hu, e⟩ := h.flag k
    filter_upwards [e] with z hz c hc
    obtain ⟨v, hv⟩ := ProjGenLinGroup.mk_surjective (transport L.localSystem ((S.arc k).trans c))
    have h1 := hz c hc
    rw [← hv, ← MatrixAut.conj_rel_iff.1 hu] at h1
    rw [htr _ hv.symm, hfl _ _ (u := v * y.h k) h1, map_mul]
    rfl

variable {I : Type} {ψ : ∀ (K : Type) [Field K], FramedLocalSystem K m P → (I → K) → Prop}

/-- **Birational isomorphisms of a torus with the moduli stack are birational charts.**  Let `a` be
an isomorphism over `ℚ` of an open part `V` of the torus `G_m^I`, where `Δ ≠ 0`, with a dense open
part of the moduli stack `[X̃/PGL_m]`.  Let `L` have coordinates `x` when the framed representation
of `L` is the image of a point of the torsor of `a` above the point `x` of `V`.  Then this relation
is a birational chart. -/
theorem isBirationalChartOverRat_of_graph [PathConnectedSpace ↥((P : Set M)ᶜ)]
    (S : PunctureGenerators P x₀ g n) (hn : 0 < n) (hm : 0 < m) {Δ : MvPolynomial I ℚ}
    {a : Prestack.QuotientStack (projectiveLinear m) (framedPoints m g n)
      (.of ℚ (Localization.Away Δ))} (hΔ : Δ ≠ 0) (hX : ∀ i, X i ∣ Δ)
    (hinj : ∀ R : CommAlgCat.{0} ℚ, Function.Injective (a.map.app R))
    (hopen : ∀ (R : CommAlgCat.{0} ℚ) (r : (framedPoints m g n).obj R), ∃ J : Ideal R,
      ∀ (R' : CommAlgCat.{0} ℚ) (f : R ⟶ R'),
        (framedPoints m g n).map f r ∈ Set.range (a.map.app R') ↔ J.map f.hom = ⊤)
    (hdense : Dense (FunctorOfPoints.geometricSet (Subfunctor.range a.map)))
    (hψ : ∀ (K : Type) [Field K] [CharZero K] (L : FramedLocalSystem K m P) (x : I → K),
      ψ K L x ↔ ∃ r e, S.Represents L r ∧ a.map.app (.of ℚ K) e = framedPoint r ∧
        ∀ i, (a.proj.app (.of ℚ K) e).hom (algebraMap (MvPolynomial I ℚ) _ (X i)) = x i) :
    IsBirationalChartOverRat ψ := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have := a.isTorsor
  have hunit {K : Type} [Field K] [CharZero K] {e : a.tot.obj (.of ℚ K)} {x : I → K}
      (hx : ∀ i, (a.proj.app (.of ℚ K) e).hom (algebraMap (MvPolynomial I ℚ) _ (X i)) = x i) :
      aeval x Δ ≠ 0 := by
    rw [← apply_algebraMap_eq (f := (a.proj.app (.of ℚ K) e).hom.toRingHom) hx Δ]
    exact ((IsLocalization.Away.algebraMap_isUnit Δ).map _).ne_zero
  have hsmul {K : Type} [Field K] [CharZero K] {e : a.tot.obj (.of ℚ K)} {r : FramedRepresentation
      (MatrixAut m K) (MatrixAut.borel m K) g n (some : Fin n → Option (Fin n))}
      (he : a.map.app (.of ℚ K) e = framedPoint r) (b : MatrixAut m K) :
      let b' : (projectiveLinear m).obj (.of ℚ K) := b
      a.map.app (.of ℚ K) (b' • e) = framedPoint (b • r) :=
    let b' : (projectiveLinear m).obj (.of ℚ K) := b
    (a.map_smul _ b' e).trans ((congrArg (b' • ·) he).trans (smul_framedPoint b' r))
  have hinj' (K : Type) [Field K] [CharZero K] : Function.Injective
      (framedPoint : FramedRepresentation (MatrixAut m K) (MatrixAut.borel m K) g n
        (some : Fin n → Option (Fin n)) → _) :=
    ZariskiSection.injective_app (R := .of ℚ K) (framedReps m g n)
  refine isBirationalChartOverRat_of_openImmersion S (fun K K' _ _ _ _ φ L L' A B x hL hL' h => ?_)
    (fun K _ _ L x h => ?_) hΔ hX hinj hopen hdense fun K _ _ L x =>
      ⟨fun h => (hψ K L x).1 h.1, fun h => ⟨(hψ K L x).2 h, let ⟨_, _, _, _, hx⟩ := h; hunit hx⟩⟩
  · obtain ⟨r, e, hr, he, hx⟩ := (hψ K L x).1 h
    obtain ⟨y, rfl⟩ := FramedMatrices.exists_representation_eq r
    refine (hψ K' L' _).2 ⟨_, a.tot.map (CommAlgCat.ofHom φ.toRatAlgHom) e, hr.map φ hL hL', ?_,
      fun i => ?_⟩
    · rw [NatTrans.naturality_apply, he]
      exact FramedMatrices.map_framedPoint _ _
    · rw [NatTrans.naturality_apply]
      exact congrArg φ (hx i)
  · obtain ⟨r, e, hr, he, hx⟩ := (hψ K L x).1 h
    refine ⟨fun i => ?_, fun L' => ⟨fun h' => ?_, fun h' => ?_⟩, fun x' h' => ?_, fun η hη => ?_⟩
    · obtain ⟨q, hq⟩ := hX i
      have h1 := hunit hx
      rw [hq, map_mul, aeval_X] at h1
      exact left_ne_zero_of_mul h1
    · obtain ⟨r', e', hr', he', hx'⟩ := (hψ K L' x).1 h'
      have hp : a.proj.app (.of ℚ K) e = a.proj.app (.of ℚ K) e' :=
        CommAlgCat.hom_ext <| AlgHom.coe_ringHom_injective <|
          IsLocalization.ringHom_ext (.powers Δ) <| RingHom.ext fun q =>
            (apply_algebraMap_eq (f := (a.proj.app (.of ℚ K) e).hom.toRingHom) hx q).trans
              (apply_algebraMap_eq (f := (a.proj.app (.of ℚ K) e').hom.toRingHom) hx' q).symm
      obtain ⟨b, rfl, -⟩ := Torsor.existsUnique_smul_eq (gluesPoints_projectiveLinear m) hp
      exact (S.isIsomorphic_iff hr hr').2 ⟨b, hinj' K ((hsmul he b).symm.trans he')⟩
    · obtain ⟨r', hr', -⟩ := S.existsUnique_represents L'
      obtain ⟨b, rfl⟩ := (S.isIsomorphic_iff hr hr').1 h'
      let b' : (projectiveLinear m).obj (.of ℚ K) := b
      refine (hψ K L' x).2 ⟨_, b' • e, hr', hsmul he b, fun i => ?_⟩
      rw [a.isTorsor.app_smul, hx]
    · obtain ⟨r', e', hr', he', hx'⟩ := (hψ K L x').1 h'
      obtain rfl := (S.existsUnique_represents L).unique hr hr'
      obtain rfl : e = e' := hinj (.of ℚ K) (he.trans he'.symm)
      funext i
      rw [← hx' i, ← hx i]
    · obtain ⟨r, hr₀, rfl⟩ := S.represents_iff.1 hr
      let b : (projectiveLinear m).obj (.of ℚ K) := MatrixAut.ofProj (η x₀)
      have hb : MatrixAut.ofProj (η x₀) • S.toPoint r = S.toPoint r :=
        (S.toPoint_smul _ r).symm.trans (congrArg S.toPoint ((hr₀.smul hη).eq hr₀))
      have he' : b • e = e :=
        hinj (.of ℚ K) ((hsmul he _).trans ((congrArg framedPoint hb).trans he.symm))
      have hb1 : b = 1 := (Torsor.existsUnique_smul_eq (π := a.proj)
        (gluesPoints_projectiveLinear m) rfl).unique he' (one_smul _ e)
      exact PunctureRepresentation.eq_one_of_apply_eq_one hη
        (MatrixAut.bijective_ofProj.1 (hb1.trans (map_one _).symm))

end FockGoncharov
