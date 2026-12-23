import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Extension
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Transport

/-!
# Transport in a chart with an étale coordinate

In characteristic zero, over a chart with an étale coordinate, first order data on an affine
morphism extend to a transport along all close points, and maps that commute with two transports
to first order commute with them.

## Main results

* `DeRhamCrystal.Transport.map_comp_of_firstOrder`: rigidity in a chart.
* `DeRhamCrystal.FirstTransport.exists_transport`: existence in a chart.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag
  firstDiag_firstFst firstDiag_firstSnd firstOver_hom_ext)

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Z Z' : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] {π : Z ⟶ X} {π' : Z' ⟶ X}
  {S : Type u} [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  [Algebra.FiniteType k S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion j.left]

/-- **A map commuting with two transports in a chart to first order commutes with them.** -/
theorem Transport.map_comp_of_firstOrder [IsAffineHom π.left] [IsAffineHom π'.left]
    (τ : Transport π (IsCloseIn j)) (τ' : Transport π' (IsCloseIn j)) (f : Z ⟶ Z')
    (hf : f ≫ π' = π)
    (h₁ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X) (p),
      p ≫ π = c ≫ firstSnd X → ∀ h h', τ'.map (p ≫ f) (c ≫ firstFst X) h' =
        τ.map p (c ≫ firstFst X) h ≫ f)
    {T : Type u} [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) (b)
    (h : IsCloseIn j T (p ≫ π) b) (h') :
    τ'.map (p ≫ f) b h' = τ.map p b h ≫ f := by
  obtain ⟨A, _, _, _, _, q, hA⟩ := exists_affine_model j π
  obtain ⟨A', _, _, _, _, q', hA'⟩ := exists_affine_model j π'
  obtain ⟨c, hc⟩ := τ.exists_crystal hA
  obtain ⟨c', hc'⟩ := τ'.exists_crystal hA'
  obtain ⟨φ, hφq, hφ⟩ := exists_model_point hA' (q ≫ f) (IsScalarTower.toAlgHom k S A)
    (by rw [Category.assoc, hf, hA.w])
  have hcomp : ∀ {T : Type u} [CommRing T] [Algebra k T] (F : A →ₐ[k] T),
      algHomEquivSpec (F.comp φ) ≫ q' = (algHomEquivSpec F ≫ q) ≫ f := fun F => by
    rw [algHomEquivSpec_comp_assoc, hφq, Category.assoc]
  obtain ⟨hclose, g₀, hg₀⟩ := h
  obtain ⟨g, rfl⟩ := hclose.exists_comp_eq j ⟨g₀, hg₀⟩
  obtain ⟨F, rfl, rfl⟩ := exists_model_point hA p g₀ hg₀.symm
  rw [← hg₀, isClose_comp_iff] at hclose
  have hclose' : IsNilClose (base k S A' (F.comp φ)) g := by rwa [base_comp hφ]
  refine (τ'.map_congr (hcomp F).symm rfl).trans ((hc' _ g hclose').symm.trans ?_)
  rw [← hc F g hclose, ← hcomp]
  refine congrArg (algHomEquivSpec · ≫ q') (Crystal.map_comp_of_firstOrder c c' φ hφ
    (fun {T} _ _ F g h h' hfirst => model_ext hA' ?_ ?_) F g hclose hclose')
  · obtain ⟨l, hl₁, hl₂⟩ := hfirst.exists_firstOver j
    have hp : (algHomEquivSpec F ≫ q) ≫ π = l ≫ firstSnd X := by rw [model_proj hA, hl₂]
    have h₂ : IsCloseIn j _ ((algHomEquivSpec F ≫ q) ≫ π) (l ≫ firstFst X) :=
      hl₁ ▸ isCloseIn_model hA h
    have h₃ : IsCloseIn j _ (((algHomEquivSpec F ≫ q) ≫ f) ≫ π') (l ≫ firstFst X) := by
      rwa [Category.assoc _ f, hf]
    refine (hc' ..).trans (Eq.trans ?_ (hcomp _).symm)
    refine ((τ'.map_congr (hcomp F) hl₁.symm (h' := h₃)).trans (h₁ l _ hp h₂ h₃)).trans ?_
    exact congrArg (· ≫ f) ((τ.map_congr rfl hl₁ (h' := isCloseIn_model hA h)).trans
      (hc F g h).symm)
  · rw [c'.base_map, base_comp hφ, c.base_map]

/-- **First order data extend to a transport in a chart.** -/
theorem FirstTransport.exists_transport [IsAffineHom π.left] (τ₁ : FirstTransport π) :
    ∃ τ : Transport π (IsCloseIn j), τ.Extends τ₁ := by
  obtain ⟨A, _, _, _, _, q, hA⟩ := exists_affine_model j π
  have key : ∀ (T : Type u) [CommRing T] [Algebra k T] (F : A →ₐ[k] T) (g : S →ₐ[k] T)
      (_ : IsFirstOrderClose (base k S A F) g), ∃ (G : A →ₐ[k] T)
        (l : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X)
        (hp : (algHomEquivSpec F ≫ q) ≫ π = l ≫ firstSnd X),
        algHomEquivSpec G ≫ q = τ₁.map l _ hp ∧ base k S A G = g ∧
          l ≫ firstFst X = algHomEquivSpec g ≫ j := fun T _ _ F g h => by
    obtain ⟨l, hl₁, hl₂⟩ := h.exists_firstOver j
    have hp : (algHomEquivSpec F ≫ q) ≫ π = l ≫ firstSnd X := by rw [model_proj hA, hl₂]
    obtain ⟨G, hG, hGb⟩ := exists_model_point hA (τ₁.map l _ hp) g (by rw [τ₁.map_proj, hl₁])
    exact ⟨G, l, hp, hG, hGb, hl₁⟩
  choose G l hp hG hGb hl using key
  have congr₁ : ∀ {T : Type u} [CommRing T] [Algebra k T] {l l'}
      {p p' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z} (_ : l = l') (_ : p = p') {h h'},
      τ₁.map l p h = τ₁.map l' p' h' := fun hl hp => by subst hl hp; intro _ _; rfl
  let c₁ : FirstOrder k S A := {
    map := fun {T} _ _ F g h => G T F g h
    base_map := fun {T} _ _ F g h => hGb T F g h
    comp_map := fun {T T'} _ _ _ _ φ F g h h' => model_ext hA (by
        rw [algHomEquivSpec_comp_assoc, hG, hG, τ₁.comp_map φ _ _ _ (by
          rw [Category.assoc (algHomEquivSpec φ) (l T F g h), ← hp, Category.assoc])]
        refine congr₁ (firstOver_hom_ext ?_ ?_) (algHomEquivSpec_comp_assoc _ _ _).symm
        · rw [Category.assoc, hl, hl, algHomEquivSpec_comp_assoc]
        · rw [Category.assoc, ← hp, ← hp, algHomEquivSpec_comp_assoc]
          simp only [Category.assoc]) (by
        rw [hGb, base, AlgHom.comp_assoc]
        exact congrArg φ.comp (hGb T F g h))
    map_self := fun {T} _ _ F h => model_ext hA (by
      rw [hG]
      refine (congr₁ (firstOver_hom_ext ?_ ?_) rfl (h' := ?_)).trans
        (τ₁.map_diag ((algHomEquivSpec F ≫ q) ≫ π) _ ?_)
      · rw [hl, Category.assoc, firstDiag_firstFst, Category.comp_id, model_proj hA]
      · simp [← hp]
      all_goals simp) (hGb ..) }
  obtain ⟨c, hc, -⟩ := c₁.existsUnique_crystal
  obtain ⟨τ, hτ⟩ := c.exists_transport hA
  refine ⟨τ, fun {T} _ _ d p hd h => ?_⟩
  obtain ⟨hclose, f, hf⟩ := h
  obtain ⟨g, hg⟩ := hclose.exists_comp_eq j ⟨f, hf⟩
  obtain ⟨F, rfl, rfl⟩ := exists_model_point hA p f hf.symm
  have hfirst : IsFirstOrderClose (base k S A F) g :=
    isFirstOrderClose_of_firstOver j d hg.symm (by rw [← hd, hf])
  refine (τ.map_congr rfl hg.symm (h' := isCloseIn_model hA hfirst.isNilClose)).trans ?_
  rw [hτ F g hfirst.isNilClose, hc F g hfirst]
  change algHomEquivSpec (G T F g hfirst) ≫ q = _
  rw [hG]
  exact congr₁ (firstOver_hom_ext ((hl ..).trans hg) ((hp ..).symm.trans hd)) rfl

end DeRhamCrystal
