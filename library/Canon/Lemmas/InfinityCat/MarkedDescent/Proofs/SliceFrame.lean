import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.MarkedDescent.SliceTransport
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutArrows
import Canon.Lemmas.InfinityCat.Proofs.SectionsAtPoint
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Sections with prescribed values on the slice under a vertex

Let `v : B ⟶ S` be a left fibration, `A` the full simplicial subset on a set of vertices closed
under leaving edges, `P` a family of sets of objects that contains everything over `A`, and `x` a
vertex with an edge `β` into `A`.  Suppose that every section at the end of `β` has a universal
arrow from the sections over `β` that starts in `P`, and that every edge out of `x` is the bottom
of a stable pushout square of `S` with `β` on the left, along whose right side transport is
conservative on `P`.  Then, on the slice under `x`, sections over the part over `A` are the
sections with values in `P`.

## Main results

* `InfinityCat.MarkedPair.extend_and_fullyFaithfulOut_slice`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S B : SSet.{u}} {q : E ⟶ S} {v : B ⟶ S}


/-- Universal arrows to the ends of sections depend only on the edge of the base. -/
theorem universalArrows_congr_base {w w' : (Δ[1] : SSet.{u}) ⟶ S} (h : w = w') {R : Set (E _⦋0⦌)}
    (hex : ∀ m : (sectionsOver q (edgeEnd ≫ w)) _⦋0⦌, ∃ a : (sectionsOver q w) _⦋0⦌,
      (∀ b : (sectionsOver q w) _⦋0⦌, Nonempty (hoObj b ≅ hoObj a) →
        (InfinityCat.sectionsAt.value q _ _ b).app _ (stdSimplex.obj₀Equiv.symm 0) ∈ R) ∧
      ∃ e : Edge m ((restriction q edgeEnd (rfl : edgeEnd ≫ w = _)).app _ a),
        IsUniversalArrow (restriction q edgeEnd (rfl : edgeEnd ≫ w = _)) e)
    (m : (sectionsOver q (edgeEnd ≫ w')) _⦋0⦌) : ∃ a : (sectionsOver q w') _⦋0⦌,
      (∀ b : (sectionsOver q w') _⦋0⦌, Nonempty (hoObj b ≅ hoObj a) →
        (InfinityCat.sectionsAt.value q _ _ b).app _ (stdSimplex.obj₀Equiv.symm 0) ∈ R) ∧
      ∃ e : Edge m ((restriction q edgeEnd (rfl : edgeEnd ≫ w' = _)).app _ a),
        IsUniversalArrow (restriction q edgeEnd (rfl : edgeEnd ≫ w' = _)) e := by
  subst h
  exact hex m

variable [Quasicategory S] [Quasicategory B]

/-- **Sections over the part over `A` of the slice under `x` are those with values in `P`.** -/
theorem extend_and_fullyFaithfulOut_slice (hq : IsCoCartesianFibration q)
    (hv : SSet.leftFibrations v) {A : B.Subcomplex} {Z₀ : Set (B _⦋0⦌)}
    (hA : A = fullSubcomplex B Z₀) (hclosed : ∀ a b, Edge a b → a ∈ Z₀ → b ∈ Z₀)
    {P : B _⦋0⦌ → Set (E _⦋0⦌)}
    (hP : ∀ (h : B _⦋1⦌) (e : E _⦋1⦌), IsCoCartesianEdge q e → q.app _ e = v.app _ h →
      E.δ 1 e ∈ P (B.δ 1 h) → E.δ 0 e ∈ P (B.δ 0 h))
    (hcol : ∀ s, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (fibre q s : SSet.{u}) ∧
      HasColimitsOfShape natNerve.{u} (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧ PreservesColimitsOfShape natNerve.{u} F)
    (hPcolim : ∀ (c : B _⦋0⦌),
      (∀ (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q (v.app _ c) : SSet.{u})) y,
        IsColimitCocone h y → (∀ l, ((ι₀ ≫ h).app _ l).1 ∈ P c) → y.1 ∈ P c) ∧
      ∀ (h : natNerve.{u} ⊗ Δ[1] ⟶ (fibre q (v.app _ c) : SSet.{u})) y,
        IsColimitCocone h y → (∀ l, ((ι₀ ≫ h).app _ l).1 ∈ P c) → y.1 ∈ P c)
    (hPA : ∀ c ∈ Z₀, ∀ p : (fibre q (v.app _ c) : SSet.{u}) _⦋0⦌, p.1 ∈ P c)
    (x : B _⦋0⦌) (β : (Δ[1] : SSet.{u}) ⟶ B) (hβ₀ : edgeStart ≫ β = SSet.const x)
    (hβ₁ : β.app _ (stdSimplex.obj₀Equiv.symm 1) ∈ Z₀)
    (hex : ∀ m : (sectionsOver q (edgeEnd ≫ β ≫ v)) _⦋0⦌,
      ∃ a : (sectionsOver q (β ≫ v)) _⦋0⦌,
        (∀ b : (sectionsOver q (β ≫ v)) _⦋0⦌, Nonempty (hoObj b ≅ hoObj a) →
          (InfinityCat.sectionsAt.value q _ _ b).app _ (stdSimplex.obj₀Equiv.symm 0) ∈ P x) ∧
        ∃ e : Edge m ((restriction q edgeEnd (rfl : edgeEnd ≫ β ≫ v = _)).app _ a),
          IsUniversalArrow (restriction q edgeEnd (rfl : edgeEnd ≫ β ≫ v = _)) e)
    (hsq : ∀ γ : (Δ[1] : SSet.{u}) ⟶ B, edgeStart ≫ γ = SSet.const x →
      ∃ u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S, ι₀ ≫ u = β ≫ v ∧
        InfinityCat.endIncl 0 (Δ[1] : SSet.{u}) ≫ u = γ ≫ v ∧
        IsColimitCocone (spanCollapse ≫ u)
          (u.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) ∧
        IsStableSquare q u ∧
        ∀ {y y' : B _⦋0⦌} (α : Edge y y'), y = γ.app _ (stdSimplex.obj₀Equiv.symm 1) →
          v.app _ α.edge = SSet.yonedaEquiv (ι₁ ≫ u) →
          ∀ F, IsAssociatedFunctor q (α.map v) F →
            ∀ {p p' : (fibre q (v.app _ y) : SSet.{u}) _⦋0⦌} (l : Edge p p'),
              p.1 ∈ P y → p'.1 ∈ P y → IsInvertibleEdge (l.map F) → IsInvertibleEdge l) :
    (∀ s : (sectionsOver q (MappingFamily.toBase A.ι (altSlice.forget (const x : Δ[0] ⟶ B)) ≫
        altSlice.forget (const x : Δ[0] ⟶ B) ≫ v)) _⦋0⦌,
      ∃ t ∈ valuesIn q P (altSlice.forget (const x : Δ[0] ⟶ B)) (altSlice.forget _ ≫ v),
        ∃ e : Edge ((restriction q (MappingFamily.toBase A.ι (altSlice.forget (const x : Δ[0] ⟶ B))) rfl).app _ t)
          s, IsInvertibleEdge e) ∧
      ∀ t ∈ valuesIn q P (altSlice.forget (const x : Δ[0] ⟶ B)) (altSlice.forget _ ≫ v), ∀ M,
        InfinityFoundations.IsHomotopyEquivalence
          (mapSpaceMap (restriction q (MappingFamily.toBase A.ι (altSlice.forget (const x : Δ[0] ⟶ B))) rfl)
            t M) := by
  let y := altSlice.forget (const x : Δ[0] ⟶ B)
  have hy : SSet.leftFibrations y := altSlice.leftFibrations_forget _
  have : Quasicategory (altSlice (const x : Δ[0] ⟶ B)) :=
    DerivedGeometry.quasicategory_of_leftFibrations hy
  let s : (altSlice (const x : Δ[0] ⟶ B)) _⦋0⦌ :=
    altSlice.coconeVertexOf (const x) x (comp_const _ _) (comp_const _ _)
  have hs : IsStronglyInitial s := HomInitial.isStronglyInitial_identity x
  have hys : y.app _ s = x := LeftClass.forget_coconeVertexOf _ _ _ _
  have hyv : SSet.leftFibrations (y ≫ v) :=
    MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _ hy hv
  -- the part over `A`
  let z := MappingFamily.toBase A.ι y
  have hpb := MappingFamily.isPullback_toFamily_toBase A.ι y
  have : Mono z := MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u})
    hpb (inferInstanceAs (Mono A.ι))
  have hAι : SSet.leftFibrations A.ι := by
    subst hA
    exact leftFibrations_fullSubcomplex_ι _ fun a b e => hclosed a b e
  have hz : SSet.leftFibrations z :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) hpb hAι
  have : Quasicategory (MappingFamily.family A.ι y : SSet.{u}) :=
    DerivedGeometry.quasicategory_of_leftFibrations hz
  have hmem : ∀ k, y.app _ k ∈ Z₀ → ∃ w, z.app _ w = k := fun k hk =>
    ⟨⟨(⟨y.app _ k, hA ▸ (vertex_mem_fullSubcomplex_iff _).2 hk⟩, k), rfl⟩, rfl⟩
  -- the edge to the part over `A`, and the objects under its end
  have sq : CommSq (SSet.const s : Δ[0] ⟶ _) edgeStart y β := ⟨by
    rw [const_comp, hys]
    exact hβ₀.symm⟩
  have := leftAnodyne_start y hy
  let β' := sq.lift
  have hβ' : β' ≫ y = β := sq.fac_right
  obtain ⟨a, ha⟩ := hmem (β'.app _ (stdSimplex.obj₀Equiv.symm 1)) (by
    rw [← NatTrans.comp_app_apply, hβ']
    exact hβ₁)
  let t : (altSlice (const a : Δ[0] ⟶ (MappingFamily.family A.ι y : SSet.{u}))) _⦋0⦌ :=
    altSlice.coconeVertexOf (const a) a (comp_const _ _) (comp_const _ _)
  have ht : IsStronglyInitial t := HomInitial.isStronglyInitial_identity a
  let z₀ := altSlice.forget (const a : Δ[0] ⟶ (MappingFamily.family A.ι y : SSet.{u}))
  have hz₀ : SSet.leftFibrations z₀ := altSlice.leftFibrations_forget _
  have hzt : z₀.app _ t = a := LeftClass.forget_coconeVertexOf _ _ _ _
  have hβ'₁ : edgeEnd ≫ β' = SSet.const t ≫ z₀ ≫ z := by
    simp only [const_comp, NatTrans.comp_app_apply, hzt, ha]
  have hT : SSet.leftFibrations ((z₀ ≫ z) ≫ y ≫ v) :=
    MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _
      (MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _ hz₀ hz) hyv
  -- the squares out of `s`, with their conservative right sides
  have key : ∀ k, ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ altSlice (const x : Δ[0] ⟶ B))
      (τ : (Δ[1] : SSet.{u}) ⟶ altSlice (const a : Δ[0] ⟶ _)),
      endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z₀ ≫ z ∧ ι₀ ≫ σ = β' ∧
      edgeStart ≫ τ = SSet.const t ∧ IsStableSquare q (σ ≫ y ≫ v) ∧
      (∃ (g : Δ[0] ⟶ (ihom Δ[1]).obj (altSlice (const x : Δ[0] ⟶ B)))
        (hg : SSet.const k = g ≫ source _) (hw : g ≫ target _ = (edgeEnd ≫ τ) ≫ z₀ ≫ z),
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ toHomotopy g = ι₁ ≫ σ ∧
        SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg))
          (edgeEnd ≫ τ) ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
            Δ[0] ⟶ pullback (outArrows (SSet.const k : Δ[0] ⟶ _)).hom (z₀ ≫ z))) ∧
      ∃ α : Edge k ((z₀ ≫ z).app _ (τ.app _ (stdSimplex.obj₀Equiv.symm 1))),
        α.edge = SSet.yonedaEquiv (ι₁ ≫ σ) ∧
        ∀ F, IsAssociatedFunctor q (α.map (y ≫ v)) F →
          ∀ {p p' : (fibre q ((y ≫ v).app _ k) : SSet.{u}) _⦋0⦌} (l : Edge p p'),
            p.1 ∈ P (y.app _ k) → p'.1 ∈ P (y.app _ k) → IsInvertibleEdge (l.map F) →
              IsInvertibleEdge l := by
    intro k
    obtain ⟨f, hf₀, hf₁⟩ := exists_edge_of_isStronglyInitial hs (SSet.const k : Δ[0] ⟶ _)
    have hf₀' : edgeStart ≫ f = SSet.const s := hf₀
    have hf₁' : edgeEnd ≫ f = SSet.const k := hf₁
    obtain ⟨u, hu₀, hu₁, hu, hst, hcons⟩ := hsq (f ≫ y)
      (by rw [reassoc_of% hf₀', const_comp, hys])
    obtain ⟨σ, τ, hσu, hσ, hτ, hτ₀, g, hg, hw, hgσ, hl⟩ :=
      exists_initialArrow_of_pushoutSquare hyv hs hT ht β' sq.fac_left hβ'₁ k f hf₀' hf₁' u
        (by rw [reassoc_of% hβ', hu₀]) (by rw [hu₁, Category.assoc]) hu
    have hk : (ι₁ ≫ σ).app _ (stdSimplex.obj₀Equiv.symm 0) = k := by
      refine app_eq_of_const_comp ?_
      rw [hg, comp_source, ← hgσ, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      simp
    have hw' : (ι₁ ≫ σ).app _ (stdSimplex.obj₀Equiv.symm 1) =
        (z₀ ≫ z).app _ (τ.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
      refine app_eq_of_const_comp ?_
      rw [← NatTrans.comp_app_apply, ← const_comp, ← hτ, reassoc_of% edgeEnd_endIncl_one]
    let α := (edgeOfHom (ι₁ ≫ σ)).ofEq hk hw'
    refine ⟨σ, τ, hτ, hσ, hτ₀, by rwa [hσu], ⟨g, hg, hw, hgσ, hl⟩, α, rfl, fun F hF p p' l => ?_⟩
    refine hcons (α.map y) ?_ ?_ F hF l
    · rw [NatTrans.comp_app_apply, app_eq_of_const_comp hf₁']
    · rw [← hσu, ← Category.assoc ι₁]
      exact (SSet.yonedaEquiv_comp _ (y ≫ v)).symm
  refine extend_and_fullyFaithfulOut_at_point (v := y ≫ v) hq y hz z₀ (fun h e he hh hs' => ?_)
    hcol hF (fun c => (hPcolim _).1) (fun c => (hPcolim _).2) hs ht sq.fac_left hβ'₁
    (universalArrows_congr_base (by rw [reassoc_of% hβ']) (R := P (y.app _ s)) (by rwa [hys]))
    (fun k => ?_) (fun k => ?_) fun k => ?_
  · rw [δ_naturality_apply] at hs' ⊢
    exact hP _ e he hh hs'
  · obtain ⟨σ, τ, hτ, hσ, hτ₀, hst, hg, -⟩ := key k
    exact ⟨σ, τ, hτ, hσ, hτ₀, hst, hg⟩
  · obtain ⟨σ, τ, -, -, -, -, -, α, -, hα⟩ := key k
    exact ⟨_, α, hα⟩
  · obtain ⟨σ, τ, hτ, -, -, -, -, α, hαe, hα⟩ := key (z.app _ k)
    have hστ : edgeStart ≫ ι₁ ≫ σ = SSet.const (z.app _ k) := by
      rw [const_comp, ← δ_one_yonedaEquiv, ← hαe, α.src_eq]
    have sq' : CommSq (SSet.const k : Δ[0] ⟶ _) edgeStart z (ι₁ ≫ σ) :=
      ⟨by rw [const_comp, hστ]⟩
    have := leftAnodyne_start z hz
    let l' := sq'.lift
    have hl' : l' ≫ z = ι₁ ≫ σ := sq'.fac_right
    have hl₁ : l'.app _ (stdSimplex.obj₀Equiv.symm 1) =
        z₀.app _ (τ.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
      refine app_eq_of_const_comp ((cancel_mono z).1 ?_)
      rw [Category.assoc, hl', ← reassoc_of% edgeEnd_endIncl_one, hτ]
      simp only [const_comp, NatTrans.comp_app_apply]
    let α' := (edgeOfHom l').ofEq (app_eq_of_const_comp sq'.fac_left) hl₁
    have hk : y.app _ (z.app _ k) ∈ Z₀ := by
      subst hA
      exact (vertex_mem_fullSubcomplex_iff _).1
        ((show y.app _ (z.app _ k) = k.1.1.1 from k.2.symm) ▸ k.1.1.2)
    refine ⟨_, α', fun F hF p p' l => hα F ?_ l (hPA _ hk p) (hPA _ hk p')⟩
    have h : α.map (y ≫ v) = α'.map (z ≫ y ≫ v) := by
      refine Edge.ext ?_
      change (y ≫ v).app _ α.edge = (z ≫ y ≫ v).app _ (SSet.yonedaEquiv l')
      rw [hαe, ← hl', SSet.yonedaEquiv_comp]
      rfl
    exact h ▸ hF

end InfinityCat.MarkedPair
