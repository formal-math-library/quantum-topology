import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion

/-!
# Ends of coCartesian homotopies

For a coCartesian fibration over a quasicategory, two homotopies with coCartesian components over
one homotopy of the base and with the same start have ends that differ by an invertible homotopy
over the constant one: a transport on the cylinder that restricts to the two homotopies at its
ends restricts to such a homotopy at the end of the transport.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_homotopy_between_ends`
* `InfinityCat.IsCoCartesianFibration.exists_invertible_between_ends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K : SSet.{u}} {p : X ⟶ S}

/-- The ends of two homotopies with coCartesian components over one homotopy of the base, with
one start, are the ends of an invertible homotopy over the constant one, which is the end of a
homotopy of homotopies between the two. -/
theorem IsCoCartesianFibration.exists_homotopy_between_ends [Quasicategory S]
    (hp : IsCoCartesianFibration p) (h h' : K ⊗ Δ[1] ⟶ X) (hhp : h' ≫ p = h ≫ p)
    (h₀ : ι₀ ≫ h' = ι₀ ≫ h)
    (hh : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (hh' : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h'))) :
    ∃ (c : K ⊗ Δ[1] ⟶ X) (L : (Δ[1] ⊗ K) ⊗ Δ[1] ⟶ X),
      (ι₀ ≫ L = snd Δ[1] K ≫ ι₀ ≫ h ∧ endIncl 0 K ▷ Δ[1] ≫ L = h ∧
        endIncl 1 K ▷ Δ[1] ≫ L = h' ∧ c = (β_ K Δ[1]).hom ≫ ι₁ ≫ L) ∧
      ι₀ ≫ c = ι₁ ≫ h ∧ ι₁ ≫ c = ι₁ ≫ h' ∧
      c ≫ p = fst _ _ ≫ ι₁ ≫ h ≫ p ∧ IsInvertibleTransformation c := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  let i := (⊥ : K.Subcomplex).ι
  let w : Fin 2 → (K ⊗ Δ[1] ⟶ X) := ![h, h']
  have hw : ∀ ε, w ε ≫ p = h ≫ p ∧ ι₀ ≫ w ε = ι₀ ≫ h ∧ ∀ k,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ w ε)) := fun ε => by
    fin_cases ε
    exacts [⟨rfl, rfl, hh⟩, ⟨hhp, h₀, hh'⟩]
  have botExt : ∀ {Z : SSet.{u}} (a b : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ Z), a = b :=
    fun a b => by ext n z; exact z.2.elim
  obtain ⟨φ, hφ, -⟩ := endsUnion.exists_desc i
    (fun ε => MonoidalClosed.curry ((β_ _ _).hom ≫ w ε))
    (snd _ _ ≫ i ≫ MonoidalClosed.curry ((β_ _ _).hom ≫ h)) (fun ε => botExt _ _)
  let g : (endsUnion i : SSet.{u}) ⊗ Δ[1] ⟶ X := (β_ _ _).hom ≫ MonoidalClosed.uncurry φ
  have hg : ∀ ε, endsUnion.ofEnd i ε ▷ Δ[1] ≫ g = w ε := fun ε => by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hφ, MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp]
  obtain ⟨L, hLp, hLi, hL₀, hLe⟩ := hp.exists_coCartesian_homotopy_of_mono (endsUnion i).ι
    (snd Δ[1] K ≫ ι₀ ≫ h) (snd Δ[1] K ▷ Δ[1] ≫ h ≫ p) g
    (by
      ext d x
      rfl)
    (by
      ext d ⟨z, t⟩
      rcases endsUnion.cases _ z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact congrArg (fun o : K ⊗ Δ[1] ⟶ S => o.app d (c, t))
          ((congrArg (· ≫ p) (hg 0)).trans (hw 0).1)
      · exact congrArg (fun o : K ⊗ Δ[1] ⟶ S => o.app d (c, t))
          ((congrArg (· ≫ p) (hg 1)).trans (hw 1).1)
      · exact c.2.2.elim)
    (endsUnion.hom_ext _ (fun ε => by
      rw [← ι₀_comp_assoc, hg, (hw ε).2.1]
      ext d x
      rfl) (MonoidalClosed.curry_injective (botExt _ _)))
    (fun k => by
      obtain ⟨ε, c, rfl⟩ | ⟨c, -⟩ := endsUnion.vertex_cases (k := k)
      · rw [← const_comp (X := (Δ[1] : SSet.{u})), ← lift_whiskerRight_assoc, hg]
        exact (hw ε).2.2 c
      · exact c.2.2.elim)
  have hend : ∀ ε, endIncl ε K ▷ Δ[1] ≫ L = w ε := fun ε => by
    rw [← endsUnion.ofEnd_ι i ε, comp_whiskerRight_assoc, hLi, hg]
  have hcp : ((β_ K Δ[1]).hom ≫ ι₁ ≫ L) ≫ p = fst _ _ ≫ ι₁ ≫ h ≫ p := by
    rw [Category.assoc, Category.assoc, hLp]
    ext d x
    rfl
  refine ⟨(β_ K Δ[1]).hom ≫ ι₁ ≫ L, L, ⟨hL₀, hend 0, hend 1, rfl⟩, ?_, ?_, hcp, fun k => ?_⟩
  · rw [← Category.assoc ι₀, show ι₀ ≫ (β_ K Δ[1]).hom = endIncl 0 K from rfl, ← ι₁_comp_assoc,
      hend]
    rfl
  · rw [← Category.assoc ι₁, show ι₁ ≫ (β_ K Δ[1]).hom = endIncl 1 K from rfl, ← ι₁_comp_assoc,
      hend]
    rfl
  · let e : (Δ[1] ⊗ K : SSet.{u}) _⦋1⦌ :=
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ (β_ K Δ[1]).hom)
    have hsnd : (snd Δ[1] K).app _ e = K.σ 0 k :=
      congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)
    have key : IsCoCartesianEdge p ((ι₁ ≫ L).app _ e) := by
      refine isCoCartesianEdge_app_end hp.1 L e ?_ hLe
      rw [hL₀]
      refine cast (congrArg (IsCoCartesianEdge p) ?_)
        (isCoCartesianEdge_σ (p := p) hp.1 ((ι₀ ≫ h).app _ k))
      exact ((σ_naturality_apply (ι₀ ≫ h) 0 k).symm.trans
        (congrArg ((ι₀ ≫ h).app _) hsnd.symm))
    have hdeg : p.app _ ((ι₁ ≫ L).app _ e) = S.σ 0 ((ι₁ ≫ h ≫ p).app _ k) := by
      refine Eq.trans ?_ (component_fst_comp (ι₁ ≫ h ≫ p) k)
      rw [← hcp]
      rfl
    obtain ⟨I⟩ := key.invStruct_of_degenerate hdeg
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The ends of two homotopies with coCartesian components over one homotopy of the base, with
one start, are joined by an invertible homotopy over the constant one. -/
theorem IsCoCartesianFibration.exists_invertible_between_ends [Quasicategory S]
    (hp : IsCoCartesianFibration p) (h h' : K ⊗ Δ[1] ⟶ X) (hhp : h' ≫ p = h ≫ p)
    (h₀ : ι₀ ≫ h' = ι₀ ≫ h)
    (hh : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (hh' : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h'))) :
    ∃ c : K ⊗ Δ[1] ⟶ X, ι₀ ≫ c = ι₁ ≫ h ∧ ι₁ ≫ c = ι₁ ≫ h' ∧
      c ≫ p = fst _ _ ≫ ι₁ ≫ h ≫ p ∧ IsInvertibleTransformation c :=
  let ⟨c, _, _, hc⟩ := hp.exists_homotopy_between_ends h h' hhp h₀ hh hh'
  ⟨c, hc⟩

end InfinityCat
