import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Stable.TruncationArrow

/-!
# Transport of truncation arrows

In a coCartesian fibration with t-structures on its fibres, a transport along an edge whose
associated functor is exact and whose coCartesian edges respect both parts carries truncation
arrows to truncation arrows.

## Main results

* `InfinityCat.IsTruncationArrow.isFibreCoreflection`: truncation arrows of a fibre are
  coreflections in the fibres.
* `InfinityCat.IsCoCartesianFibration.exists_isTruncationArrow_transport`: the transport.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S} {P Q : Set (X _⦋0⦌)}

/-- A truncation arrow of a fibre is a coreflection in that fibre. -/
theorem IsTruncationArrow.isFibreCoreflection {s : S _⦋0⦌}
    (ht : IsTStructure (fibre p s : SSet.{u}) (fibreMembers p P s) (fibreMembers p Q s))
    {η : (Δ[1] : SSet.{u}) ⟶ (fibre p s : SSet.{u})}
    (hη : IsTruncationArrow (fibreMembers p P s) (fibreMembers p Q s) η) :
    IsFibreCoreflection p P (η ≫ (fibre p s).ι) := by
  obtain ⟨y, e, he, rfl⟩ := hη.exists_coreflection ht
  exact ⟨s, y, e, he, by simp only [Category.assoc]⟩

/-- **Transport carries truncation arrows to truncation arrows.** -/
theorem IsCoCartesianFibration.exists_isTruncationArrow_transport [Quasicategory S]
    (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} (f : Edge s t)
    (hs : IsTStructure (fibre p s : SSet.{u}) (fibreMembers p P s) (fibreMembers p Q s))
    (ht : IsTStructure (fibre p t : SSet.{u}) (fibreMembers p P t) (fibreMembers p Q t))
    (hF : ∃ F, IsAssociatedFunctor p f F ∧ PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧
      ∀ v, IsZeroVertex (fibre p s : SSet.{u}) v → IsZeroVertex (fibre p t : SSet.{u}) (F.app _ v))
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → p.app _ e = f.edge → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (hQ : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → p.app _ e = f.edge → X.δ 1 e ∈ Q → X.δ 0 e ∈ Q)
    (Φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (hΦp : Φ ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (hΦ₀ : IsCoCartesianEdge p (SSet.yonedaEquiv (squareTop Φ 0)))
    (hΦ₁ : IsCoCartesianEdge p (SSet.yonedaEquiv (squareTop Φ 1)))
    {η' : (Δ[1] : SSet.{u}) ⟶ (fibre p s : SSet.{u})}
    (hη' : IsTruncationArrow (fibreMembers p P s) (fibreMembers p Q s) η')
    (hηι : squareSide Φ 0 = η' ≫ (fibre p s).ι) :
    ∃ η'' : (Δ[1] : SSet.{u}) ⟶ (fibre p t : SSet.{u}),
      IsTruncationArrow (fibreMembers p P t) (fibreMembers p Q t) η'' ∧
      squareSide Φ 1 = η'' ≫ (fibre p t).ι := by
  have := hp.1
  obtain ⟨F, ⟨h, ⟨hhp, hhc⟩, h₀, h₁⟩, hFc, hFz⟩ := hF
  have := hs.isStableCategory.quasicategory
  have := ht.isStableCategory.quasicategory
  have hcomp : ∀ v, ∃ e : X _⦋1⦌, IsCoCartesianEdge p e ∧ p.app _ e = f.edge ∧
      X.δ 1 e = v.1 ∧ X.δ 0 e = (F.app _ v).1 := fun v => by
    refine ⟨_, hhc v, ?_, ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hhp, lift_snd_assoc, Category.id_comp,
        Equiv.apply_symm_apply]
    · rw [δ_yonedaEquiv_eq_app]
      refine Eq.trans ?_ (congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ X => φ.app _ v) h₀)
      exact congrArg (h.app (op ⦋0⦌)) (Prod.ext ((congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
        (fibre p s : SSet.{u}).map ψ.op v) (Subsingleton.elim _ (𝟙 _))).trans
          ((fibre p s : SSet.{u}).map_id_apply _ v))
        (SSet.stdSimplex.ext _ _ fun _ => rfl))
    · rw [δ_yonedaEquiv_eq_app]
      refine Eq.trans ?_ (congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ X => φ.app _ v) h₁)
      exact congrArg (h.app (op ⦋0⦌)) (Prod.ext ((congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
        (fibre p s : SSet.{u}).map ψ.op v) (Subsingleton.elim _ (𝟙 _))).trans
          ((fibre p s : SSet.{u}).map_id_apply _ v))
        (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have hPF : ∀ v ∈ fibreMembers p P s, F.app _ v ∈ fibreMembers p P t := fun v hv => by
    obtain ⟨e, he, hef, e₁, e₀⟩ := hcomp v
    exact (congrArg (· ∈ P) e₀).mp (hP e he hef (e₁ ▸ hv))
  have hQF : ∀ v, (∃ q ∈ fibreMembers p Q s, IsSuspension (fibre p s : SSet.{u}) v q) →
      ∃ q ∈ fibreMembers p Q t, IsSuspension (fibre p t : SSet.{u}) (F.app _ v) q := by
    rintro v ⟨q, hq, G, hG, rfl, rfl⟩
    obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hG
    refine ⟨_, ?_, isSuspension_of_square (homOfVertex G ≫ F) (hFz _ h₀₁) (hFz _ h₁₀) ?_⟩
    · obtain ⟨e, he, hef, e₁, e₀⟩ := hcomp (squareCorner _ G 1 1)
      exact (congrArg (· ∈ Q) e₀).mp (hQ e he hef (e₁ ▸ hq))
    · rw [isPushoutSquare_iff_isColimitCocone] at hpo ⊢
      have := hFc _ _ hpo
      rwa [Category.assoc] at this
  -- the two transformations over the edge
  let h₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := (β_ _ _).hom ≫ Φ
  -- the ends of the exchanged square, named so that they are not decided by evaluation
  have hswap : ∀ a : (Δ[1] : SSet.{u}) _⦋0⦌,
      lift (SSet.const a) (𝟙 Δ[1]) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        lift (𝟙 Δ[1]) (SSet.const a) := fun a => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hswap₀ : ι₀ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hswap₁ : ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hh₂p : h₂ ≫ p = (η' ▷ Δ[1] ≫ h) ≫ p := by
    rw [Category.assoc, Category.assoc, hΦp, hhp, whiskerRight_snd_assoc]
    ext d a
    rfl
  obtain ⟨c, -, -, c₀, c₁, cp, hc⟩ := hp.exists_homotopy_between_ends (η' ▷ Δ[1] ≫ h) h₂ hh₂p
    (by
      rw [ι₀_comp_assoc, h₀, ← hηι]
      simp only [h₂, ← Category.assoc, hswap₀])
    (fun k => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hhc _)
    (fun k => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · rw [← Category.assoc, hswap]; exact hΦ₀
      · rw [← Category.assoc, hswap]; exact hΦ₁)
  have hcp : c ≫ p = SSet.const t := by
    rw [cp, Category.assoc, hhp, whiskerRight_snd_assoc, ι₁_snd_assoc, const_comp, comp_const,
      Edge.yonedaEquiv_symm_app_one]
  let m : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ fibre p t := Subcomplex.lift c (range_le_fibre p t _ hcp)
  have hm : m ≫ (fibre p t).ι = c := Subcomplex.lift_ι _ _
  refine ⟨ι₁ ≫ m, (hη'.map (P' := fibreMembers p P t) (Q' := fibreMembers p Q t) hFc hFz hPF
    hQF).of_invertible ht m ?_ rfl fun k => ?_, ?_⟩
  · rw [← cancel_mono (fibre p t).ι, Category.assoc, hm, c₀, ι₁_comp_assoc, h₁, Category.assoc]
  · obtain ⟨w, hw, hwi⟩ := exists_invertible_fibre_edge (q := p) (s := t) (hc k)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hcp _) _).trans (const_app_one t
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1])))))
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' w) (Subtype.ext (hw.trans ?_)) hwi
    change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c) =
      (fibre p t).ι.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ m))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hm]
  · rw [Category.assoc, hm, c₁]
    simp only [h₂, ← Category.assoc, hswap₁]

end InfinityCat
