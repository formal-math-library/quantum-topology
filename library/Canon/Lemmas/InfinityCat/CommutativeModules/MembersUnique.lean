import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalOver
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Objects of modules with the same members are equivalent

An object of `Mod_A(C)^⊗` over `⟨n⟩` is determined by its `n` members up to equivalence.

## Main results

* `InfinityCat.commutativeModulesOver.nonempty_iso_of_members`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- CoCartesian edges of an inner fibration with one source over one edge have equivalent ends. -/
theorem IsCoCartesianEdge.nonempty_fibre_iso {D : Type u} [Category.{0} D] {X : SSet.{u}}
    {p : X ⟶ nerve D} (hp : InnerFibration p) [Quasicategory X] {a : X _⦋0⦌} {t : (nerve D) _⦋0⦌}
    {b c : (fibre p t : SSet.{u}) _⦋0⦌} {e : Edge a b.1} (he : IsCoCartesianEdge p e.edge)
    {e' : Edge a c.1} (he' : IsCoCartesianEdge p e'.edge) (h : p.app _ e.edge = p.app _ e'.edge) :
    Nonempty (SSet.hoObj b ≅ SSet.hoObj c) := by
  have := quasicategory_fibre p t
  obtain ⟨hb, s, hs, -, hiso⟩ := he.exists_comparison he' h
  have key : ∀ {a b : (nerve D) _⦋0⦌} (f : Edge a b) (hab : b = a),
      nerve.homEquiv f = eqToHom (congrArg nerveEquiv hab.symm) → f.edge = (nerve D).σ 0 a := by
    rintro a b f rfl hf
    rw [show f = Edge.id _ from nerve.homEquiv.injective (hf.trans (nerve.homEquiv_id _).symm)]
    rfl
  obtain ⟨v, hv⟩ := exists_fibre_edge_of_app_eq (x := b) (y := c) s.edge s.src_eq s.tgt_eq
    ((key (s.map p) hb hs).trans
      (congrArg ((nerve D).σ 0) ((vertex_mem_fibre_iff p _ _).1 b.2)))
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (p := p) v
    ((congrArg (IsCoCartesianEdge p) hv).mpr (isCoCartesianEdge_of_isInvertibleEdge hp s
      ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hiso)))
  exact ⟨@asIso _ _ _ _ (HomotopyCategory.homMk v.toTruncated)
    ((SSet.isInvertibleEdge_iff_isIso_homMk v).1 ⟨I.ofEq rfl⟩)⟩

namespace commutativeModulesOver

open SemiInertFrom commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
  {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {n : ℕ}

variable (q A) in
omit [IsSymmetricMonoidal q] in
/-- The projection of the modules over one algebra is an inner fibration. -/
theorem innerFibration_proj [InnerFibration q] : InnerFibration (commutativeModulesOver.proj q A) :=
  (innerFibration_iff _).2 (MorphismProperty.of_isPullback (isPullback_proj q A)
    (commutativeModules.innerFibration_proj q).mem)

/-- **Objects with the same members are equivalent.** -/
theorem nonempty_iso_of_members {X X' : (fibreAt q A n) _⦋0⦌} {M : Fin n → (fibreAt q A 1) _⦋0⦌}
    (e : ∀ i, Edge X.1 (M i).1) (e' : ∀ i, Edge X'.1 (M i).1)
    (he : ∀ i, (commutativeModulesOver.proj q A).app _ (e i).edge = (NFin.rho n i).edge ∧
      IsCoCartesianEdge (commutativeModulesOver.proj q A) (e i).edge)
    (he' : ∀ i, (commutativeModulesOver.proj q A).app _ (e' i).edge = (NFin.rho n i).edge ∧
      IsCoCartesianEdge (commutativeModulesOver.proj q A) (e' i).edge) :
    Nonempty (SSet.hoObj X ≅ SSet.hoObj X') := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have hp := innerFibration_proj q A
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (commutativeModulesOver q A : SSet.{u}) :=
    quasicategory_of_innerFibration (commutativeModulesOver.proj q A)
  have : ∀ m, Quasicategory (fibreAt q A m : SSet.{u}) := fun m ↦ quasicategory_fibre _ _
  choose F hassoc hF using fun i ↦
    exists_isAssociatedFunctor_of_isInert (q := q) (A := A) (isInert_rho_point.{u} (n := n) i)
  have hT := isEquivalence_of_trivialFibration _ (hasLiftingProperty_pi_lift hF)
  have := hT.2.1
  have member : ∀ {Z : (fibreAt q A n) _⦋0⦌} (e : ∀ i, Edge Z.1 (M i).1),
      (∀ i, (commutativeModulesOver.proj q A).app _ (e i).edge = (NFin.rho n i).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) (e i).edge) → ∀ i,
        Nonempty (SSet.hoObj ((F i).app _ Z) ≅ SSet.hoObj (M i)) := fun {Z} e he i => by
    obtain ⟨a, h₁, h₀, ha, hc⟩ := (hassoc i).exists_isCoCartesianEdge Z
    exact IsCoCartesianEdge.nonempty_fibre_iso (D := FinPtd.{u}) hp (e := Edge.mk a h₁ h₀) hc
      (he i).2 (ha.trans (he i).1.symm)
  choose w hw using fun i => TwoCells.exists_homMk_eq
    ((member e he i).some ≪≫ (member e' he' i).some.symm).hom
  let T : fibreAt q A n ⟶ ∏ᶜ fun _ : Fin n => fibreAt q A 1 := Pi.lift F
  let b : (∏ᶜ fun _ : Fin n => fibreAt q A 1) _⦋1⦌ :=
    SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (w i).edge)
  let π (i : Fin n) := Pi.π (fun _ : Fin n => fibreAt q A 1) i
  have hb : ∀ i, (π i).app _ b = (w i).edge := fun i => by
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  have hπ : ∀ (i : Fin n) (Z : (fibreAt q A n) _⦋0⦌), (π i).app _ (T.app _ Z) = (F i).app _ Z :=
    fun i Z => congrArg (fun φ : fibreAt q A n ⟶ fibreAt q A 1 => φ.app _ Z) (Pi.lift_π F i)
  let E : Edge (T.app _ X) (T.app _ X') := Edge.mk b
    (piSimplex_ext fun i => by rw [δ_naturality_apply, hb, hπ]; exact (w i).src_eq)
    (piSimplex_ext fun i => by rw [δ_naturality_apply, hb, hπ]; exact (w i).tgt_eq)
  have hE : IsIso (HomotopyCategory.homMk E.toTruncated) := isIso_homMk_pi E fun i =>
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((congrArg (SSet.IsInvertibleEdge _) (hb i)).mpr
      ((SSet.isInvertibleEdge_iff_isIso_homMk (w i)).2 (by rw [hw]; exact Iso.isIso_hom _)))
  obtain ⟨-, -, G, hG, -⟩ := hT
  have hX := nonempty_hoObj_iso_of_areNaturallyEquivalent hG
  exact ⟨(hX X).some ≪≫ @asIso _ _ _ _ (HomotopyCategory.homMk (E.map G).toTruncated)
    (isIso_homMk_map G E) ≪≫ (hX X').some.symm⟩

end commutativeModulesOver

end InfinityCat
