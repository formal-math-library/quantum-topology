import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.Presentation.KoszulResolution
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Localisation

/-!
# Maps out of a finite presentation lift to animated algebras

Let `P ⟶ B` be a map to `π₀` of an animated algebra that kills a list of polynomials.  The values
of the variables lift to cycles and the values of the polynomials bound, so the map comes from an
edge out of the Koszul algebra of the list.

## Main results

* `LanglandsSpectral.exists_algebraEdge_koszul`: the statement for semifree models.
* `LanglandsSpectral.exists_edge_koszul`: the statement for animated algebras.
-/

universe u

open CategoryTheory Simplicial Opposite MvPolynomial InfinityCat CommDGAlgCat DerivedGeometry
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {ι : Type} (l : List (MvPolynomial ι k))

/-- The animated algebra of the Koszul algebra of a list. -/
abbrev koszulVertex : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
  (toAnimated k).app _ (algebraVertex ⟨koszul l, isSemifree_koszul l⟩)

/-- The values of the variables in `π₀` of the Koszul algebra. -/
abbrev koszulClasses :
    MvPolynomial ι k →ₐ[k] pointRing (animatedAlgebras.piZero k) (𝟙 _) (koszulVertex l) :=
  (piZeroClass (algebraVertex ⟨koszul l, isSemifree_koszul l⟩) (0 : Fin 1)).comp (koszulPoint l)

/-- The class of a polynomial. -/
theorem koszulClasses_apply (p : MvPolynomial ι k) : koszulClasses l p =
    piZeroClass (algebraVertex ⟨koszul l, isSemifree_koszul l⟩) (0 : Fin 1) (koszulPoint l p) :=
  rfl

omit [Algebra ℚ k] in
/-- The composite of a map on `π₀` with a map into `π₀`. -/
theorem hom_comp_apply {M : Type u} [CommRing M] [Algebra k M] {P Q : CommAlgCat.{u} k}
    (f : P ⟶ Q) (g : M →ₐ[k] P) (m : M) : (f.hom.comp g) m = f.hom (g m) :=
  rfl

/-- The polynomials of the list vanish in `π₀` of the Koszul algebra. -/
theorem koszulClasses_eq_zero {p : MvPolynomial ι k} (hp : p ∈ l) : koszulClasses l p = 0 := by
  obtain ⟨j, rfl⟩ := List.get_of_mem hp
  exact (piZeroClass_eq_zero_iff _ _ _).2
    ⟨_, (koszulCells l).gen_mem ⟨Sum.inr j⟩, d_koszulGen l j⟩

omit [Algebra ℚ k] in
/-- The map of an edge on `π₀` is that of its image. -/
theorem edgeMap_hom_eq {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) {a b : B _⦋0⦌}
    (e : SSet.Edge a b) : edgeMap π e = nerve.homEquiv (e.map π) :=
  rfl

omit [Algebra ℚ k] in
/-- The edge of a map of semifree algebras takes classes of cycles to those of their images. -/
theorem edgeMap_algebraEdge_piZeroClass {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (F : R.1 ⟶ S.1) (a : zeroCycles R.1) :
    (edgeMap (animatedAlgebras.piZero k) ((algebraEdge F).map (toAnimated k))).hom
        (piZeroClass (algebraVertex R) (0 : Fin 1) a) =
      piZeroClass (algebraVertex S) (0 : Fin 1) (zeroCyclesMap F a) := by
  rw [edgeMap_hom_eq]
  exact animatedAlgebras.homEquiv_piZeroClass_algebraEdge F a

/-- A map of a presentation into `π₀` of a semifree algebra is that of a map of the Koszul
algebra on cycles. -/
theorem exists_koszul_hom_piZeroClass (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (φ : MvPolynomial ι k →ₐ[k]
      pointRing (animatedAlgebras.piZero k) (𝟙 _) ((toAnimated k).app _ (algebraVertex S)))
    (hφ : ∀ p ∈ l, φ p = 0) :
    ∃ F : koszul l ⟶ S.1, ∀ i, piZeroClass (algebraVertex S) (0 : Fin 1)
      (zeroCyclesMap F (koszulPoint l (X i))) = φ (X i) := by
  choose c hc using fun i => surjective_piZeroClass (algebraVertex S) (0 : Fin 1) (φ (X i))
  let a : MvPolynomial ι k →ₐ[k] zeroCycles S.1 := aeval c
  have ha : (piZeroClass (algebraVertex S) (0 : Fin 1)).comp a = φ :=
    algHom_ext fun i => (congrArg _ (aeval_X c i)).trans (hc i)
  have hb : ∀ j : Fin l.length, ∃ b ∈ S.1.obj.deg 1, S.1.obj.d b = (a (l.get j)).1 := fun j =>
    (piZeroClass_eq_zero_iff (algebraVertex S) (0 : Fin 1) (a (l.get j))).1
      ((AlgHom.congr_fun ha _).trans (hφ _ (l.get_mem j)))
  choose b hb₁ hb₂ using hb
  obtain ⟨F, hF⟩ := exists_koszul_hom l a (fun j => ⟨b j, hb₁ j⟩) hb₂
  refine ⟨F, fun i => Eq.trans ?_ (hc i)⟩
  exact congrArg (piZeroClass (algebraVertex S) (0 : Fin 1)) (Subtype.ext
    ((congrArg F.hom.toAlgHom (koszulPoint_X l i)).trans
      ((hF ⟨Sum.inl i⟩).trans (congrArg Subtype.val (aeval_X c i)))))

/-- **A map of a presentation into `π₀` of a semifree algebra comes from a map of the Koszul
algebra.** -/
theorem exists_algebraEdge_koszul (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (φ : MvPolynomial ι k →ₐ[k]
      pointRing (animatedAlgebras.piZero k) (𝟙 _) ((toAnimated k).app _ (algebraVertex S)))
    (hφ : ∀ p ∈ l, φ p = 0) :
    ∃ e : SSet.Edge (koszulVertex l) ((toAnimated k).app _ (algebraVertex S)),
      (edgeMap (animatedAlgebras.piZero k) e).hom.comp (koszulClasses l) = φ := by
  obtain ⟨F, hF⟩ := exists_koszul_hom_piZeroClass l S φ hφ
  let K : {R : CommDGAlgCat.{u} k // IsSemifree R} := ⟨koszul l, isSemifree_koszul l⟩
  refine ⟨(algebraEdge (R := K) (S := S) F).map (toAnimated k), algHom_ext fun i => ?_⟩
  rw [hom_comp_apply, koszulClasses_apply]
  rw [edgeMap_algebraEdge_piZeroClass]
  exact hF i

/-- **A map of a presentation into `π₀` of an animated algebra comes from an edge out of the
Koszul algebra.** -/
theorem exists_edge_koszul (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (φ : MvPolynomial ι k →ₐ[k] pointRing (animatedAlgebras.piZero k) (𝟙 _) A)
    (hφ : ∀ p ∈ l, φ p = 0) :
    ∃ e : SSet.Edge (koszulVertex l) A,
      (edgeMap (animatedAlgebras.piZero k) e).hom.comp (koszulClasses l) = φ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨G, ε, hε, -⟩ := animatedAlgebras.exists_edge_toAnimated hT
  obtain ⟨S, hS⟩ : ∃ S, G.app _ A = algebraVertex S :=
    ⟨_, CoherentNerve.eq_vertexOf_obj (G.app _ A)⟩
  obtain ⟨i, hi⟩ : ∃ i : SSet.Edge ((toAnimated k).app _ (algebraVertex S)) A,
      InfinityCat.IsInvertibleEdge i := by
    rw [← hS]
    exact ⟨ε A, hε A⟩
  have : IsIso (edgeMap (animatedAlgebras.piZero k) i) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (hi.map _)
  let ψ := (inv (edgeMap (animatedAlgebras.piZero k) i)).hom.comp φ
  obtain ⟨e, he⟩ := exists_algebraEdge_koszul l S ψ fun p hp => by
    simp only [ψ, AlgHom.comp_apply, hφ p hp, map_zero]
  obtain ⟨e', ⟨t⟩⟩ := InfinityCat.exists_compStruct e i
  refine ⟨e', AlgHom.ext fun p => ?_⟩
  rw [← edgeMap_comp _ t]
  refine (congrArg (edgeMap (animatedAlgebras.piZero k) i).hom (AlgHom.congr_fun he p)).trans ?_
  exact ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (edgeMap (animatedAlgebras.piZero k) i)) (φ p)

end LanglandsSpectral

end
